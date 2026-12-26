//! Symbolic L4 Epistemic Fulfillment Conservation & CEGAR Implicit Hitting Set Engine
//! powered by pure-Rust `oxidd 0.13` BCDD (validated in PoC-1 up to N=256 / 5.76e75 worlds).
//!
//! Key guarantees:
//! - Exact candidate-world representation W (exact-k DP cardinality + retained ledger facts)
//! - Zero-enumeration two-world collision detection via existential quantification:
//!   `P1 = exists(hidden).(W & x_j)`, `P0 = exists(hidden).(W & !x_j)`, `C = P1 & P0 != false`
//! - Exact `#SAT` information lower bounds (`ceil(log2(|ReqProfiles(C)|))`) via `BigUint`
//! - CEGAR Implicit Hitting Set synthesis reusing exact Branch-and-Bound on discovered separator edges
//! - Deterministic `max_bdd_nodes` & `MAX_CEGAR_ROUNDS` budgets returning `BudgetExceeded -> PIN`
//!   instead of OOM or silent degradation.

use crate::ir::{FutureCommitment, Program};
use crate::verify::{EpistemicContext, PreFetchQuery, TwoWorldWitness};
use num_bigint::BigUint;
use oxidd::bcdd::BCDDFunction;
use oxidd::util::{AllocResult, OptBool, SatCountCache};
use oxidd::{BooleanFunction, BooleanFunctionQuant, Function, Manager, ManagerRef};
use std::collections::{BTreeMap, BTreeSet};
use std::collections::hash_map::RandomState;

pub const MAX_SYMBOLIC_ITEMS: usize = 256;
pub const DEFAULT_MAX_BDD_NODES: usize = 300_000;
pub const MAX_SAFE_BDD_NODES: usize = 10_000_000;
const MAX_CEGAR_ROUNDS: usize = 256;
const MAX_CEGAR_BNB_NODES: usize = 200_000;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SymbolicL4Outcome {
    SufficientExact {
        worlds_checked_display: String,
    },
    MigrateWithPreFetch {
        plan: Vec<PreFetchQuery>,
        is_minimal: bool,
        worlds_checked_display: String,
    },
    CollisionUnresolvable {
        witness: TwoWorldWitness,
    },
    Inconsistent {
        reason: String,
    },
    BudgetExceeded {
        reason: String,
    },
}

fn ceil_log2_biguint(n: &BigUint) -> u32 {
    if n <= &BigUint::from(1u32) {
        return 0;
    }
    let minus_one: BigUint = n - BigUint::from(1u32);
    minus_one.bits() as u32
}

fn biguint_to_usize_sat(n: &BigUint) -> usize {
    usize::try_from(n).unwrap_or(usize::MAX)
}

fn binomial_biguint(n: usize, k: usize) -> BigUint {
    if k > n {
        return BigUint::from(0u32);
    }
    let k = k.min(n - k);
    let mut res = BigUint::from(1u32);
    for i in 1..=k {
        res = (res * BigUint::from((n - k + i) as u64)) / BigUint::from(i as u64);
    }
    res
}

/// Exact information-theoretic lower bound `ceil(log2(max_C |ReqProfiles(C)|))`
/// over ALL observation equivalence classes `C` for `W` (exact for N <= 256; closes P1-2!).
/// - Handles `!agg_is_fixed && require_agg`: `|ReqProfiles(C)| = 2^r * (u + 1)`
/// - Handles `!agg_is_fixed && !require_agg`: `|ReqProfiles(C)| = 2^r`
/// - Handles `agg_is_fixed` (`exact_k`): maximizes `sum_{t=max(0,m-u)}^{min(r,m)} C(r, t)` over all feasible observed weights!
fn compute_exact_max_class_bits(
    n: usize,
    fixed_idxs: &BTreeMap<usize, bool>,
    obs_bits: &[usize],
    rel_idxs: &[usize],
    require_agg: bool,
    fixed_agg_k: Option<usize>,
) -> u32 {
    let obs_set: BTreeSet<usize> = obs_bits.iter().copied().collect();
    let rel_set: BTreeSet<usize> = rel_idxs.iter().copied().collect();

    let mut obs_unfixed = 0usize;
    let mut hidden_rel = 0usize;
    let mut hidden_nonrel = 0usize;

    for i in 0..n {
        if fixed_idxs.contains_key(&i) {
            continue;
        }
        if obs_set.contains(&i) {
            obs_unfixed += 1;
        } else if rel_set.contains(&i) {
            hidden_rel += 1;
        } else {
            hidden_nonrel += 1;
        }
    }

    let max_profiles: BigUint = match fixed_agg_k {
        None => {
            let base = BigUint::from(1u32) << hidden_rel;
            if require_agg {
                base * BigUint::from(hidden_nonrel + 1)
            } else {
                base
            }
        }
        Some(k) => {
            let fixed_ones = fixed_idxs.values().filter(|&&b| b).count();
            if k < fixed_ones {
                return 0;
            }
            let k_rem = k - fixed_ones;
            let total_hidden = hidden_rel + hidden_nonrel;
            if k_rem > obs_unfixed + total_hidden {
                return 0;
            }
            let s_min = k_rem.saturating_sub(total_hidden);
            let s_max = obs_unfixed.min(k_rem);
            let mut best = BigUint::from(1u32);
            for s in s_min..=s_max {
                let m = k_rem - s;
                let t_min = m.saturating_sub(hidden_nonrel);
                let t_max = hidden_rel.min(m);
                let mut profs = BigUint::from(0u32);
                for t in t_min..=t_max {
                    profs += binomial_biguint(hidden_rel, t);
                }
                if profs > best {
                    best = profs;
                }
            }
            best
        }
    };

    ceil_log2_biguint(&max_profiles)
}

fn cube_from_indices(
    vars: &[BCDDFunction],
    indices: &[usize],
) -> AllocResult<BCDDFunction> {
    let mgr_ref = vars[0].manager_ref();
    let mut cube = mgr_ref.with_manager_shared(|m| BCDDFunction::t(m));
    for &i in indices {
        cube = cube.and(&vars[i])?;
    }
    Ok(cube)
}

fn build_exact_k_bdd(vars: &[BCDDFunction], k: usize) -> AllocResult<BCDDFunction> {
    let n = vars.len();
    let mgr_ref = vars[0].manager_ref();
    let f_true = mgr_ref.with_manager_shared(|m| BCDDFunction::t(m));
    let f_false = mgr_ref.with_manager_shared(|m| BCDDFunction::f(m));

    if k > n {
        return Ok(f_false);
    }

    let mut dp = vec![f_false.clone(); k + 1];
    dp[0] = f_true;

    for (idx, x) in vars.iter().enumerate() {
        let remaining_after = n - idx - 1;
        let mut next = vec![f_false.clone(); k + 1];
        let min_j = k.saturating_sub(remaining_after);
        let max_j = (idx + 1).min(k);
        for j in min_j..=max_j {
            let keep = dp[j].clone();
            let take = if j > 0 {
                dp[j - 1].clone()
            } else {
                f_false.clone()
            };
            next[j] = x.ite(&take, &keep)?;
        }
        dp = next;
    }
    Ok(dp[k].clone())
}

fn pick_concrete_world(f: &BCDDFunction, n: usize) -> Option<Vec<bool>> {
    let cube = f.pick_cube(|_, _, _| false)?;
    let mut out = vec![false; n];
    for (i, slot) in out.iter_mut().enumerate().take(n) {
        if let Some(opt) = cube.get(i) {
            *slot = matches!(opt, OptBool::True);
        }
    }
    Some(out)
}

fn vec_to_map(bits: &[bool], keys: &[String]) -> BTreeMap<String, bool> {
    keys.iter()
        .enumerate()
        .map(|(i, k)| (k.clone(), bits[i]))
        .collect()
}

fn relevant_indices(ctx: &EpistemicContext, commitments: &[FutureCommitment]) -> Vec<usize> {
    let mut set = BTreeSet::new();
    for comm in commitments {
        match comm {
            FutureCommitment::CancelAnyItem { item_keys, .. } => {
                for k in item_keys {
                    if let Some(i) = ctx.item_keys.iter().position(|x| x == k) {
                        set.insert(i);
                    }
                }
            }
            FutureCommitment::CancelSpecificItems { allowed_keys, .. } => {
                for k in allowed_keys {
                    if let Some(i) = ctx.item_keys.iter().position(|x| x == k) {
                        set.insert(i);
                    }
                }
            }
            FutureCommitment::AggregateOnly { .. } => {}
        }
    }
    set.into_iter().collect()
}

fn has_aggregate_commitment(commitments: &[FutureCommitment]) -> bool {
    commitments
        .iter()
        .any(|c| matches!(c, FutureCommitment::AggregateOnly { .. }))
}

struct CollisionDetail {
    witness: TwoWorldWitness,
    w1_bits: Vec<bool>,
    w2_bits: Vec<bool>,
}

#[allow(clippy::too_many_arguments)]
fn find_symbolic_collision(
    w: &BCDDFunction,
    vars: &[BCDDFunction],
    ctx: &EpistemicContext,
    commitments: &[FutureCommitment],
    fixed_idxs: &BTreeMap<usize, bool>,
    obs_bits: &[usize],
    rel_idxs: &[usize],
    require_agg: bool,
    fixed_agg_k: Option<usize>,
    total_bits: u32,
) -> AllocResult<Option<CollisionDetail>> {
    let n = vars.len();
    let obs_set: BTreeSet<usize> = obs_bits.iter().copied().collect();
    let hidden_idxs: Vec<usize> = (0..n).filter(|i| !obs_set.contains(i)).collect();
    let hidden_cube = cube_from_indices(vars, &hidden_idxs)?;

    let mgr_ref = vars[0].manager_ref();
    let mut cache = SatCountCache::<BigUint, RandomState>::default();
    let exact_additional_bits = compute_exact_max_class_bits(
        n,
        fixed_idxs,
        obs_bits,
        rel_idxs,
        require_agg,
        fixed_agg_k,
    );

    for &idx in rel_idxs {
        let w_t = w.and(&vars[idx])?;
        let not_x = vars[idx].not()?;
        let w_f = w.and(&not_x)?;

        let p1 = w_t.exists(&hidden_cube)?;
        let p0 = w_f.exists(&hidden_cube)?;
        let coll = p1.and(&p0)?;
        if !coll.satisfiable() {
            continue;
        }

        let Some(obs_assign) = pick_concrete_world(&coll, n) else {
            continue;
        };
        let mut obs_cube = mgr_ref.with_manager_shared(|m| BCDDFunction::t(m));
        for &oi in obs_bits {
            if obs_assign[oi] {
                obs_cube = obs_cube.and(&vars[oi])?;
            } else {
                let nx = vars[oi].not()?;
                obs_cube = obs_cube.and(&nx)?;
            }
        }

        let w_class = w.and(&obs_cube)?;
        let w1_bdd = w_t.and(&obs_cube)?;
        let w2_bdd = w_f.and(&obs_cube)?;

        let Some(w1_bits) = pick_concrete_world(&w1_bdd, n) else {
            continue;
        };
        let Some(w2_bits) = pick_concrete_world(&w2_bdd, n) else {
            continue;
        };

        let class_worlds_big: BigUint = w_class.sat_count(n as u32, &mut cache);
        let additional_bits = exact_additional_bits.max(1);

        let target_key = &ctx.item_keys[idx];
        let witness = TwoWorldWitness {
            future_event: format!("cancel({target_key})"),
            world_1: vec_to_map(&w1_bits, &ctx.item_keys),
            world_2: vec_to_map(&w2_bits, &ctx.item_keys),
            required_action_w1: format!("REFUND({target_key})"),
            required_action_w2: format!("NO_REFUND({target_key})"),
            indistinguishable_world_count: biguint_to_usize_sat(&class_worlds_big),
            indistinguishable_world_count_exact: Some(class_worlds_big.to_string()),
            additional_bits_required: additional_bits,
            total_bits_required: total_bits,
        };
        return Ok(Some(CollisionDetail {
            witness,
            w1_bits,
            w2_bits,
        }));
    }

    // Handle AggregateOnly collision whenever total count is NOT fixed in W (`fixed_agg_k.is_none()`,
    // i.e., either no persisted aggregate count OR `new_prog` dropped `retains_aggregate_summary`! Closes P0-1 & P0-2!)
    if require_agg && fixed_agg_k.is_none() {
        for j in 0..n {
            if obs_set.contains(&j) || fixed_idxs.contains_key(&j) {
                continue;
            }
            let w_t = w.and(&vars[j])?;
            let Some(w1_bits) = pick_concrete_world(&w_t, n) else {
                continue;
            };
            // Since `fixed_agg_k.is_none()`, W has no cardinality constraint and `j` is unconstrained,
            // so flipping ONLY bit `j` stays in W, shares identical `obs_bits`, and changes total count by 1!
            let mut w2_bits = w1_bits.clone();
            w2_bits[j] = false;

            let mut obs_cube = mgr_ref.with_manager_shared(|m| BCDDFunction::t(m));
            for &oi in obs_bits {
                if w1_bits[oi] {
                    obs_cube = obs_cube.and(&vars[oi])?;
                } else {
                    let nx = vars[oi].not()?;
                    obs_cube = obs_cube.and(&nx)?;
                }
            }
            let w_class = w.and(&obs_cube)?;
            let class_worlds_big: BigUint = w_class.sat_count(n as u32, &mut cache);
            let c1 = w1_bits.iter().filter(|&&b| b).count();
            let c2 = w2_bits.iter().filter(|&&b| b).count();
            let witness = TwoWorldWitness {
                future_event: format!("aggregate_query({})", ctx.target_effect.0),
                world_1: vec_to_map(&w1_bits, &ctx.item_keys),
                world_2: vec_to_map(&w2_bits, &ctx.item_keys),
                required_action_w1: format!("REPORT_COUNT({c1})"),
                required_action_w2: format!("REPORT_COUNT({c2})"),
                indistinguishable_world_count: biguint_to_usize_sat(&class_worlds_big),
                indistinguishable_world_count_exact: Some(class_worlds_big.to_string()),
                additional_bits_required: exact_additional_bits.max(1),
                total_bits_required: total_bits.max(1),
            };
            return Ok(Some(CollisionDetail {
                witness,
                w1_bits,
                w2_bits,
            }));
        }
    }

    let _ = commitments;
    Ok(None)
}

/// Run symbolic L4 Epistemic Fulfillment Conservation + CEGAR Implicit Hitting Set
/// for domains up to `MAX_SYMBOLIC_ITEMS` (256 items, up to 2^256 worlds!).
pub fn check_l4_symbolic(
    old_prog: &Program,
    new_prog: &Program,
    commitments: &[FutureCommitment],
    ctx: &EpistemicContext,
    new_has_valid_query: bool,
    old_has_valid_query: bool,
    max_bdd_nodes: usize,
) -> SymbolicL4Outcome {
    let n = ctx.item_keys.len();
    if n == 0 {
        return SymbolicL4Outcome::Inconsistent {
            reason: "L4_EMPTY_DOMAIN".to_string(),
        };
    }
    if n > MAX_SYMBOLIC_ITEMS {
        return SymbolicL4Outcome::BudgetExceeded {
            reason: format!(
                "L4_DOMAIN_TOO_LARGE: {n} items exceeds symbolic BCDD cap ({MAX_SYMBOLIC_ITEMS}) -> PIN"
            ),
        };
    }
    if let Some(cnt) = ctx.exact_committed_count
        && cnt > n
    {
        return SymbolicL4Outcome::Inconsistent {
            reason: format!(
                "L4_INCONSISTENT_COUNT: exact_committed_count={cnt} > item_keys.len()={n}"
            ),
        };
    }

    // Enforce strict lower & upper node budget bounds (closes P1-3: never silently bump tiny budgets,
    // and never pass >= 2^32 into oxidd's u32 capacity assertion!).
    if max_bdd_nodes == 0 || max_bdd_nodes > MAX_SAFE_BDD_NODES {
        return SymbolicL4Outcome::BudgetExceeded {
            reason: format!(
                "L4_INVALID_BDD_BUDGET: max_bdd_nodes={max_bdd_nodes} outside safe range [1, {MAX_SAFE_BDD_NODES}] -> PIN"
            ),
        };
    }
    if max_bdd_nodes < n.saturating_mul(2).max(64) {
        return SymbolicL4Outcome::BudgetExceeded {
            reason: format!(
                "L4_BDD_NODE_BUDGET_EXCEEDED: max_bdd_nodes={max_bdd_nodes} below minimum hard budget for {n} variables -> PIN"
            ),
        };
    }

    let alloc_cap = max_bdd_nodes;
    let cache_cap = (alloc_cap / 2).clamp(64, 65_536);
    let mgr_ref = oxidd::bcdd::new_manager(alloc_cap, cache_cap, 1);
    let vars_res: AllocResult<Vec<BCDDFunction>> = mgr_ref.with_manager_exclusive(|m| {
        let var_ids = m.add_vars(n as u32);
        var_ids
            .map(|v| BCDDFunction::var(m, v))
            .collect::<AllocResult<Vec<_>>>()
    });
    let vars = match vars_res {
        Ok(v) => v,
        Err(_) => {
            return SymbolicL4Outcome::BudgetExceeded {
                reason: format!("L4_BDD_NODE_BUDGET_EXCEEDED: failed allocating {n} variables"),
            };
        }
    };

    let fixed_agg_k = if new_prog.retains_aggregate_summary {
        ctx.exact_committed_count
    } else {
        None
    };
    let mut fixed_idxs: BTreeMap<usize, bool> = BTreeMap::new();
    for (i, key) in ctx.item_keys.iter().enumerate() {
        if new_prog.retained_evidence_keys.contains(key)
            && let Some(&known) = ctx.ledger_item_facts.get(key)
        {
            fixed_idxs.insert(i, known);
        }
    }

    let build_world = || -> AllocResult<BCDDFunction> {
        let mut w = if let Some(target_cnt) = fixed_agg_k {
            build_exact_k_bdd(&vars, target_cnt)?
        } else {
            mgr_ref.with_manager_shared(|m| BCDDFunction::t(m))
        };
        for (&i, &known) in &fixed_idxs {
            if known {
                w = w.and(&vars[i])?;
            } else {
                let nx = vars[i].not()?;
                w = w.and(&nx)?;
            }
        }
        Ok(w)
    };

    let w = match build_world() {
        Ok(bdd) => bdd,
        Err(_) => {
            return SymbolicL4Outcome::BudgetExceeded {
                reason: format!(
                    "L4_BDD_NODE_BUDGET_EXCEEDED: building candidate world set W exceeded {max_bdd_nodes} nodes -> PIN"
                ),
            };
        }
    };

    let used_nodes = mgr_ref.with_manager_shared(|m| m.num_inner_nodes());
    if used_nodes > max_bdd_nodes {
        return SymbolicL4Outcome::BudgetExceeded {
            reason: format!(
                "L4_BDD_NODE_BUDGET_EXCEEDED: W used {used_nodes} inner nodes > budget {max_bdd_nodes} -> PIN"
            ),
        };
    }

    if !w.satisfiable() {
        return SymbolicL4Outcome::Inconsistent {
            reason: "L4_EMPTY_WORLD_SET: 0 candidate worlds satisfy constraints (contradictory ledger/context)".to_string(),
        };
    }

    let mut cache = SatCountCache::<BigUint, RandomState>::default();
    let total_worlds: BigUint = w.sat_count(n as u32, &mut cache);
    let worlds_display = total_worlds.to_string();

    let rel_idxs = relevant_indices(ctx, commitments);
    let require_agg = has_aggregate_commitment(commitments);
    let total_bits = compute_exact_max_class_bits(
        n,
        &fixed_idxs,
        &[],
        &rel_idxs,
        require_agg,
        fixed_agg_k,
    );

    // Direct observation indices available to `new_prog`
    let mut direct_obs_bits = Vec::new();
    for (idx, key) in ctx.item_keys.iter().enumerate() {
        if new_has_valid_query
            || (ctx.ledger_item_facts.contains_key(key)
                && new_prog.retained_evidence_keys.contains(key))
        {
            direct_obs_bits.push(idx);
        }
    }

    let direct_coll = match find_symbolic_collision(
        &w,
        &vars,
        ctx,
        commitments,
        &fixed_idxs,
        &direct_obs_bits,
        &rel_idxs,
        require_agg,
        fixed_agg_k,
        total_bits,
    ) {
        Ok(c) => {
            let cur_nodes = mgr_ref.with_manager_shared(|m| m.num_inner_nodes());
            if cur_nodes > max_bdd_nodes {
                return SymbolicL4Outcome::BudgetExceeded {
                    reason: format!(
                        "L4_BDD_NODE_BUDGET_EXCEEDED: collision check used {cur_nodes} > {max_bdd_nodes} -> PIN"
                    ),
                };
            }
            c
        }
        Err(_) => {
            return SymbolicL4Outcome::BudgetExceeded {
                reason: "L4_BDD_NODE_BUDGET_EXCEEDED during collision check -> PIN".to_string(),
            };
        }
    };

    let Some(first_coll) = direct_coll else {
        return SymbolicL4Outcome::SufficientExact {
            worlds_checked_display: worlds_display,
        };
    };

    // Try CEGAR Implicit Hitting Set pre-fetch synthesis using `old_prog`'s query!
    let _ = old_prog;
    if old_has_valid_query {
        let fetchable: Vec<usize> = ctx
            .item_keys
            .iter()
            .enumerate()
            .filter(|(idx, key)| {
                !direct_obs_bits.contains(idx) && new_prog.retained_evidence_keys.contains(*key)
            })
            .map(|(idx, _)| idx)
            .collect();

        if !fetchable.is_empty() {
            // Quick feasibility check with ALL fetchable indices included
            let mut full_obs = direct_obs_bits.clone();
            full_obs.extend(&fetchable);
            let full_coll = match find_symbolic_collision(
                &w,
                &vars,
                ctx,
                commitments,
                &fixed_idxs,
                &full_obs,
                &rel_idxs,
                require_agg,
                fixed_agg_k,
                total_bits,
            ) {
                Ok(c) => {
                    let cur_nodes = mgr_ref.with_manager_shared(|m| m.num_inner_nodes());
                    if cur_nodes > max_bdd_nodes {
                        return SymbolicL4Outcome::BudgetExceeded {
                            reason: format!(
                                "L4_BDD_NODE_BUDGET_EXCEEDED: feasibility check used {cur_nodes} > {max_bdd_nodes} -> PIN"
                            ),
                        };
                    }
                    c
                }
                Err(_) => {
                    return SymbolicL4Outcome::BudgetExceeded {
                        reason: "L4_BDD_NODE_BUDGET_EXCEEDED during feasibility check -> PIN"
                            .to_string(),
                    };
                }
            };

            if let Some(residual) = full_coll {
                return SymbolicL4Outcome::CollisionUnresolvable {
                    witness: residual.witness,
                };
            }

            // Feasible! Run CEGAR Implicit Hitting Set loop to find the GLOBAL MINIMAL pre-fetch subset!
            let mut edges: Vec<Vec<usize>> = Vec::new();
            let mut chosen_pos: Vec<usize> = Vec::new();
            let mut is_minimal = true;
            let mut pending_coll = Some(first_coll);

            for _round in 0..=MAX_CEGAR_ROUNDS {
                let coll = match pending_coll.take() {
                    Some(c) => Some(c),
                    None => {
                        let mut cur_obs = direct_obs_bits.clone();
                        cur_obs.extend(chosen_pos.iter().map(|&p| fetchable[p]));
                        match find_symbolic_collision(
                            &w,
                            &vars,
                            ctx,
                            commitments,
                            &fixed_idxs,
                            &cur_obs,
                            &rel_idxs,
                            require_agg,
                            fixed_agg_k,
                            total_bits,
                        ) {
                            Ok(c) => {
                                let cur_nodes = mgr_ref.with_manager_shared(|m| m.num_inner_nodes());
                                if cur_nodes > max_bdd_nodes {
                                    return SymbolicL4Outcome::BudgetExceeded {
                                        reason: format!(
                                            "L4_BDD_NODE_BUDGET_EXCEEDED: CEGAR used {cur_nodes} > {max_bdd_nodes} -> PIN"
                                        ),
                                    };
                                }
                                c
                            }
                            Err(_) => {
                                return SymbolicL4Outcome::BudgetExceeded {
                                    reason: "L4_BDD_NODE_BUDGET_EXCEEDED during CEGAR -> PIN"
                                        .to_string(),
                                };
                            }
                        }
                    }
                };

                let Some(c) = coll else {
                    let plan = chosen_pos
                        .into_iter()
                        .map(|p| PreFetchQuery {
                            query_effect: ctx.query_effect.clone(),
                            target_effect: ctx.target_effect.clone(),
                            item_key: ctx.item_keys[fetchable[p]].clone(),
                        })
                        .collect();
                    return SymbolicL4Outcome::MigrateWithPreFetch {
                        plan,
                        is_minimal,
                        worlds_checked_display: worlds_display,
                    };
                };

                if _round == MAX_CEGAR_ROUNDS {
                    break;
                }

                let sep: Vec<usize> = fetchable
                    .iter()
                    .enumerate()
                    .filter(|&(_, &item_idx)| c.w1_bits[item_idx] != c.w2_bits[item_idx])
                    .map(|(pos, _)| pos)
                    .collect();
                if sep.is_empty() {
                    return SymbolicL4Outcome::CollisionUnresolvable { witness: c.witness };
                }

                // Maintain minimal-hyperedge set (drop supersets)
                if !edges.iter().any(|small| is_subset(small, &sep)) {
                    edges.retain(|existing| !is_subset(&sep, existing));
                    edges.push(sep);
                    edges.sort_by_key(Vec::len);
                }

                let (next_sol, exact_sol) = solve_edges_bnb(&edges);
                if !exact_sol {
                    is_minimal = false;
                }
                chosen_pos = next_sol;
            }

            return SymbolicL4Outcome::BudgetExceeded {
                reason: format!(
                    "L4_CEGAR_ROUND_BUDGET_EXCEEDED: exceeded {MAX_CEGAR_ROUNDS} CEGAR rounds -> PIN"
                ),
            };
        }
    }

    SymbolicL4Outcome::CollisionUnresolvable {
        witness: first_coll.witness,
    }
}

fn is_subset(small: &[usize], large: &[usize]) -> bool {
    small.iter().all(|x| large.binary_search(x).is_ok())
}

fn solve_edges_bnb(edges: &[Vec<usize>]) -> (Vec<usize>, bool) {
    // Greedy upper bound by highest frequency
    let mut uncovered: Vec<usize> = (0..edges.len()).collect();
    let mut best = Vec::new();
    while !uncovered.is_empty() {
        let mut freq: BTreeMap<usize, usize> = BTreeMap::new();
        for &ei in &uncovered {
            for &v in &edges[ei] {
                *freq.entry(v).or_insert(0) += 1;
            }
        }
        let best_v = freq
            .into_iter()
            .max_by(|a, b| a.1.cmp(&b.1).then_with(|| b.0.cmp(&a.0)))
            .map(|(v, _)| v)
            .expect("non-empty uncovered");
        best.push(best_v);
        uncovered.retain(|&ei| edges[ei].binary_search(&best_v).is_err());
    }

    let mut current = Vec::new();
    let mut nodes = 0usize;
    let mut budget_hit = false;
    bnb_rec(edges, &mut current, &mut best, &mut nodes, &mut budget_hit);
    (best, !budget_hit)
}

fn bnb_rec(
    edges: &[Vec<usize>],
    current: &mut Vec<usize>,
    best: &mut Vec<usize>,
    nodes: &mut usize,
    budget_hit: &mut bool,
) {
    *nodes += 1;
    if *nodes > MAX_CEGAR_BNB_NODES {
        *budget_hit = true;
        return;
    }
    if current.len() >= best.len() {
        return;
    }
    let Some(edge) = edges
        .iter()
        .find(|e| !e.iter().any(|v| current.contains(v)))
    else {
        *best = current.clone();
        return;
    };
    let mut scored: Vec<(usize, usize)> = edge
        .iter()
        .map(|&v| {
            let count = edges
                .iter()
                .filter(|e| !e.iter().any(|c| current.contains(c)) && e.binary_search(&v).is_ok())
                .count();
            (v, count)
        })
        .collect();
    scored.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));

    for (cand, _) in scored {
        current.push(cand);
        bnb_rec(edges, current, best, nodes, budget_hit);
        current.pop();
        if *budget_hit {
            return;
        }
    }
}
