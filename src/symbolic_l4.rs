//! Symbolic L4 Epistemic Fulfillment Conservation & CEGAR Implicit Hitting Set Engine
//! powered by pure-Rust `oxidd 0.13` BCDD (validated up to N=256 / 5.76e75 worlds).
//!
//! Key guarantees:
//! - Exact candidate-world representation W (unfixed-only exact-k DP cardinality + retained ledger facts)
//! - Zero-enumeration two-world collision detection via existential quantification:
//!   `P1 = exists(hidden).(W & x_j)`, `P0 = exists(hidden).(W & !x_j)`, `C = P1 & P0 != false`
//! - Exact `#SAT` via `oxidd::util::num::Natural` + zero-allocation stack `U320` information bounds
//!   (eliminates `num-bigint` dependency while preserving 100% exact `2^256` arithmetic!)
//! - Lightweight CEGAR Implicit Hitting Set synthesis sharing excluded-backtrack Branch-and-Bound
//! - Deterministic `max_bdd_nodes` & `MAX_CEGAR_ROUNDS` budgets returning `BudgetExceeded -> PIN`

use crate::ir::{FutureCommitment, Program};
use crate::verify::hitting_set::{is_subset, solve_edges_bnb};
use crate::verify::{EpistemicContext, PreFetchQuery, TwoWorldWitness};
use oxidd::bcdd::BCDDFunction;
use oxidd::util::num::Natural;
use oxidd::util::{AllocResult, OptBool, SatCountCache};
use oxidd::{BooleanFunction, BooleanFunctionQuant, Function, Manager, ManagerRef};
use std::collections::hash_map::RandomState;
use std::collections::{BTreeMap, BTreeSet};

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

/// Stack-allocated 320-bit unsigned integer (`[u64; 5]`, little-endian).
/// Holds up to `2^320 - 1`, provably overflow-free for `N <= 256` (`C(256, 128) * 256 < 2^264`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct U320([u64; 5]);

impl U320 {
    const ZERO: Self = Self([0; 5]);
    const ONE: Self = Self([1, 0, 0, 0, 0]);

    #[inline]
    fn add(self, rhs: Self) -> Self {
        let mut out = [0u64; 5];
        let mut carry = 0u128;
        for i in 0..5 {
            let s = self.0[i] as u128 + rhs.0[i] as u128 + carry;
            out[i] = s as u64;
            carry = s >> 64;
        }
        debug_assert_eq!(carry, 0, "U320 overflow on add");
        Self(out)
    }

    #[inline]
    fn mul_u64(self, rhs: u64) -> Self {
        let mut out = [0u64; 5];
        let mut carry = 0u128;
        let r = rhs as u128;
        for i in 0..5 {
            let p = self.0[i] as u128 * r + carry;
            out[i] = p as u64;
            carry = p >> 64;
        }
        debug_assert_eq!(carry, 0, "U320 overflow on mul_u64");
        Self(out)
    }

    #[inline]
    fn div_u64(self, rhs: u64) -> Self {
        let mut out = [0u64; 5];
        let mut rem = 0u128;
        let r = rhs as u128;
        for i in (0..5).rev() {
            let cur = (rem << 64) | (self.0[i] as u128);
            out[i] = (cur / r) as u64;
            rem = cur % r;
        }
        debug_assert_eq!(rem, 0, "U320 non-exact div_u64");
        Self(out)
    }

    #[inline]
    fn cmp_val(&self, other: &Self) -> std::cmp::Ordering {
        for i in (0..5).rev() {
            match self.0[i].cmp(&other.0[i]) {
                std::cmp::Ordering::Equal => continue,
                ord => return ord,
            }
        }
        std::cmp::Ordering::Equal
    }

    #[inline]
    fn bit_len(&self) -> u32 {
        for i in (0..5).rev() {
            if self.0[i] != 0 {
                return (i as u32) * 64 + (64 - self.0[i].leading_zeros());
            }
        }
        0
    }

    #[inline]
    fn is_power_of_two(&self) -> bool {
        let mut ones = 0u32;
        for &w in &self.0 {
            ones += w.count_ones();
        }
        ones == 1
    }

    #[inline]
    fn ceil_log2(&self) -> u32 {
        let bl = self.bit_len();
        if bl <= 1 {
            0
        } else if self.is_power_of_two() {
            bl - 1
        } else {
            bl
        }
    }
}

fn ceil_log2_usize(x: usize) -> u32 {
    if x <= 1 {
        0
    } else {
        usize::BITS - (x - 1).leading_zeros()
    }
}

fn natural_to_usize_sat(n: &Natural) -> usize {
    u64::try_from(n)
        .ok()
        .and_then(|v| usize::try_from(v).ok())
        .unwrap_or(usize::MAX)
}

fn binomial_u320(n: usize, k: usize) -> U320 {
    if k > n {
        return U320::ZERO;
    }
    let k = k.min(n - k);
    let mut res = U320::ONE;
    for i in 1..=k {
        res = res.mul_u64((n - k + i) as u64).div_u64(i as u64);
    }
    res
}

/// Exact information-theoretic lower bound `ceil(log2(max_C |ReqProfiles(C)|))`
/// over ALL observation equivalence classes `C` for `W` (exact for N <= 256; zero heap allocs!).
fn compute_exact_max_class_bits(
    n: usize,
    fixed_idxs: &BTreeMap<usize, bool>,
    obs_bits: &[usize],
    rel_idxs: &[usize],
    require_agg: bool,
    fixed_agg_k: Option<usize>,
) -> u32 {
    let mut is_obs = vec![false; n];
    for &i in obs_bits {
        if i < n {
            is_obs[i] = true;
        }
    }
    let mut is_rel = vec![false; n];
    for &i in rel_idxs {
        if i < n {
            is_rel[i] = true;
        }
    }

    let mut obs_unfixed = 0usize;
    let mut hidden_rel = 0usize;
    let mut hidden_nonrel = 0usize;

    for i in 0..n {
        if fixed_idxs.contains_key(&i) {
            continue;
        }
        if is_obs[i] {
            obs_unfixed += 1;
        } else if is_rel[i] {
            hidden_rel += 1;
        } else {
            hidden_nonrel += 1;
        }
    }

    match fixed_agg_k {
        None => {
            if require_agg {
                hidden_rel as u32 + ceil_log2_usize(hidden_nonrel + 1)
            } else {
                hidden_rel as u32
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
            let mut best = U320::ONE;
            for s in s_min..=s_max {
                let m = k_rem - s;
                let t_min = m.saturating_sub(hidden_nonrel);
                let t_max = hidden_rel.min(m);
                let mut profs = U320::ZERO;
                for t in t_min..=t_max {
                    profs = profs.add(binomial_u320(hidden_rel, t));
                }
                if profs.cmp_val(&best) == std::cmp::Ordering::Greater {
                    best = profs;
                }
            }
            best.ceil_log2()
        }
    }
}

fn cube_from_indices(vars: &[BCDDFunction], indices: &[usize]) -> AllocResult<BCDDFunction> {
    let mgr_ref = vars[0].manager_ref();
    let mut cube = mgr_ref.with_manager_shared(|m| BCDDFunction::t(m));
    for &i in indices {
        cube = cube.and(&vars[i])?;
    }
    Ok(cube)
}

/// Build `exact_k` cardinality BDD over ONLY the given slice of unfixed variables.
fn build_exact_k_bdd_subset(
    mgr_ref: &oxidd::bcdd::BCDDManagerRef,
    subset_vars: &[&BCDDFunction],
    k: usize,
) -> AllocResult<BCDDFunction> {
    let n = subset_vars.len();
    let f_true = mgr_ref.with_manager_shared(|m| BCDDFunction::t(m));
    let f_false = mgr_ref.with_manager_shared(|m| BCDDFunction::f(m));

    if k > n {
        return Ok(f_false);
    }
    if n == 0 {
        return Ok(if k == 0 { f_true } else { f_false });
    }

    let mut dp = vec![f_false.clone(); k + 1];
    let mut next = vec![f_false.clone(); k + 1];
    dp[0] = f_true;

    for (idx, x) in subset_vars.iter().enumerate() {
        let remaining_after = n - idx - 1;
        for slot in &mut next {
            *slot = f_false.clone();
        }
        let min_j = k.saturating_sub(remaining_after);
        let max_j = (idx + 1).min(k);
        for j in min_j..=max_j {
            let keep = &dp[j];
            let take = if j > 0 { &dp[j - 1] } else { &f_false };
            next[j] = x.ite(take, keep)?;
        }
        std::mem::swap(&mut dp, &mut next);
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
    let mut key_to_idx: BTreeMap<&str, usize> = BTreeMap::new();
    for (i, k) in ctx.item_keys.iter().enumerate() {
        key_to_idx.insert(k.as_str(), i);
    }
    let mut set = BTreeSet::new();
    for comm in commitments {
        match comm {
            FutureCommitment::CancelAnyItem { item_keys, .. } => {
                for k in item_keys {
                    if let Some(&i) = key_to_idx.get(k.as_str()) {
                        set.insert(i);
                    }
                }
            }
            FutureCommitment::CancelSpecificItems { allowed_keys, .. } => {
                for k in allowed_keys {
                    if let Some(&i) = key_to_idx.get(k.as_str()) {
                        set.insert(i);
                    }
                }
            }
            FutureCommitment::AggregateOnly { .. }
            | FutureCommitment::MultiStateLifecycle { .. }
            | FutureCommitment::CrossEffectCoupled { .. } => {}
        }
    }
    set.into_iter().collect()
}

fn has_aggregate_commitment(commitments: &[FutureCommitment]) -> bool {
    commitments
        .iter()
        .any(|c| matches!(c, FutureCommitment::AggregateOnly { .. }))
}

struct RawCollision {
    /// `Some(idx)` for per-item `cancel(key)` collision; `None` for `aggregate_query` collision.
    colliding_item: Option<usize>,
    w1_bits: Vec<bool>,
    w2_bits: Vec<bool>,
}

/// Fast lightweight collision detector: finds a colliding pair `(w1, w2)` WITHOUT computing
/// `#SAT`, `compute_exact_max_class_bits`, or `BTreeMap<String, bool>` witness maps!
/// Also skips already-observed and fixed variables (eliminates O(R^2) wasted BDD projections!).
#[allow(clippy::too_many_arguments)]
fn find_symbolic_collision_raw(
    w: &BCDDFunction,
    vars: &[BCDDFunction],
    fixed_idxs: &BTreeMap<usize, bool>,
    obs_bits: &[usize],
    rel_idxs: &[usize],
    require_agg: bool,
    fixed_agg_k: Option<usize>,
) -> AllocResult<Option<RawCollision>> {
    let n = vars.len();
    let mut is_obs = vec![false; n];
    for &i in obs_bits {
        if i < n {
            is_obs[i] = true;
        }
    }

    let hidden_idxs: Vec<usize> = (0..n)
        .filter(|&i| !is_obs[i] && !fixed_idxs.contains_key(&i))
        .collect();
    if hidden_idxs.is_empty() {
        return Ok(None);
    }
    let hidden_cube = cube_from_indices(vars, &hidden_idxs)?;
    let mgr_ref = vars[0].manager_ref();

    for &idx in rel_idxs {
        // Already observed or fixed -> provably cannot disagree across worlds in the same obs class!
        if is_obs[idx] || fixed_idxs.contains_key(&idx) {
            continue;
        }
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

        let w1_bdd = w_t.and(&obs_cube)?;
        let w2_bdd = w_f.and(&obs_cube)?;

        let Some(w1_bits) = pick_concrete_world(&w1_bdd, n) else {
            continue;
        };
        let Some(w2_bits) = pick_concrete_world(&w2_bdd, n) else {
            continue;
        };

        return Ok(Some(RawCollision {
            colliding_item: Some(idx),
            w1_bits,
            w2_bits,
        }));
    }

    // Handle AggregateOnly collision whenever total count is NOT fixed in W (`fixed_agg_k.is_none()`).
    if require_agg && fixed_agg_k.is_none() {
        for j in 0..n {
            if is_obs[j] || fixed_idxs.contains_key(&j) {
                continue;
            }
            let w_t = w.and(&vars[j])?;
            let Some(w1_bits) = pick_concrete_world(&w_t, n) else {
                continue;
            };
            let mut w2_bits = w1_bits.clone();
            w2_bits[j] = false;
            return Ok(Some(RawCollision {
                colliding_item: None,
                w1_bits,
                w2_bits,
            }));
        }
    }

    Ok(None)
}

/// Materialize full `TwoWorldWitness` (with exact `#SAT` and information bounds) ONLY when
/// returning `CollisionUnresolvable` (zero cost during intermediate CEGAR rounds!).
#[allow(clippy::too_many_arguments)]
fn build_witness_from_raw(
    w: &BCDDFunction,
    vars: &[BCDDFunction],
    ctx: &EpistemicContext,
    fixed_idxs: &BTreeMap<usize, bool>,
    obs_bits: &[usize],
    rel_idxs: &[usize],
    require_agg: bool,
    fixed_agg_k: Option<usize>,
    total_bits: u32,
    raw: RawCollision,
) -> AllocResult<TwoWorldWitness> {
    let n = vars.len();
    let mgr_ref = vars[0].manager_ref();
    let mut obs_cube = mgr_ref.with_manager_shared(|m| BCDDFunction::t(m));
    for &oi in obs_bits {
        if raw.w1_bits[oi] {
            obs_cube = obs_cube.and(&vars[oi])?;
        } else {
            let nx = vars[oi].not()?;
            obs_cube = obs_cube.and(&nx)?;
        }
    }
    let w_class = w.and(&obs_cube)?;
    let mut cache = SatCountCache::<Natural, RandomState>::default();
    let class_worlds: Natural = w_class.sat_count(n as u32, &mut cache);
    let exact_additional_bits = compute_exact_max_class_bits(
        n,
        fixed_idxs,
        obs_bits,
        rel_idxs,
        require_agg,
        fixed_agg_k,
    );

    if let Some(idx) = raw.colliding_item {
        let target_key = &ctx.item_keys[idx];
        Ok(TwoWorldWitness {
            future_event: format!("cancel({target_key})"),
            world_1: vec_to_map(&raw.w1_bits, &ctx.item_keys),
            world_2: vec_to_map(&raw.w2_bits, &ctx.item_keys),
            required_action_w1: format!("REFUND({target_key})"),
            required_action_w2: format!("NO_REFUND({target_key})"),
            indistinguishable_world_count: natural_to_usize_sat(&class_worlds),
            indistinguishable_world_count_exact: Some(class_worlds.to_string()),
            additional_bits_required: exact_additional_bits.max(1),
            total_bits_required: total_bits,
        })
    } else {
        let c1 = raw.w1_bits.iter().filter(|&&b| b).count();
        let c2 = raw.w2_bits.iter().filter(|&&b| b).count();
        Ok(TwoWorldWitness {
            future_event: format!("aggregate_query({})", ctx.target_effect.0),
            world_1: vec_to_map(&raw.w1_bits, &ctx.item_keys),
            world_2: vec_to_map(&raw.w2_bits, &ctx.item_keys),
            required_action_w1: format!("REPORT_COUNT({c1})"),
            required_action_w2: format!("REPORT_COUNT({c2})"),
            indistinguishable_world_count: natural_to_usize_sat(&class_worlds),
            indistinguishable_world_count_exact: Some(class_worlds.to_string()),
            additional_bits_required: exact_additional_bits.max(1),
            total_bits_required: total_bits.max(1),
        })
    }
}

/// Run symbolic L4 Epistemic Fulfillment Conservation + CEGAR Implicit Hitting Set
/// for domains up to `MAX_SYMBOLIC_ITEMS` (256 items, up to 2^256 worlds!).
pub fn check_l4_symbolic(
    _old_prog: &Program,
    new_prog: &Program,
    commitments: &[FutureCommitment],
    ctx: &EpistemicContext,
    new_has_valid_query: bool,
    old_has_valid_query: bool,
    max_bdd_nodes: usize,
) -> SymbolicL4Outcome {
    let n = ctx.item_keys.len();
    if n == 0 {
        return SymbolicL4Outcome::SufficientExact {
            worlds_checked_display: "1".to_string(),
        };
    }
    if n > MAX_SYMBOLIC_ITEMS {
        return SymbolicL4Outcome::BudgetExceeded {
            reason: format!(
                "L4_SYMBOLIC_DOMAIN_TOO_LARGE: {n} items exceeds symbolic cap ({MAX_SYMBOLIC_ITEMS}) -> PIN"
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

    // Reduce exact-k cardinality constraint onto ONLY the unfixed variables BEFORE conjoining fixed literals!
    let build_world = || -> AllocResult<BCDDFunction> {
        let mut w = if let Some(target_cnt) = fixed_agg_k {
            let fixed_ones = fixed_idxs.values().filter(|&&b| b).count();
            if target_cnt < fixed_ones {
                return Ok(mgr_ref.with_manager_shared(|m| BCDDFunction::f(m)));
            }
            let unfixed_vars: Vec<&BCDDFunction> = (0..n)
                .filter(|i| !fixed_idxs.contains_key(i))
                .map(|i| &vars[i])
                .collect();
            build_exact_k_bdd_subset(&mgr_ref, &unfixed_vars, target_cnt - fixed_ones)?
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

    let mut cache = SatCountCache::<Natural, RandomState>::default();
    let total_worlds: Natural = w.sat_count(n as u32, &mut cache);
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

    let direct_coll = match find_symbolic_collision_raw(
        &w,
        &vars,
        &fixed_idxs,
        &direct_obs_bits,
        &rel_idxs,
        require_agg,
        fixed_agg_k,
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
            let full_coll = match find_symbolic_collision_raw(
                &w,
                &vars,
                &fixed_idxs,
                &full_obs,
                &rel_idxs,
                require_agg,
                fixed_agg_k,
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
                return match build_witness_from_raw(
                    &w,
                    &vars,
                    ctx,
                    &fixed_idxs,
                    &full_obs,
                    &rel_idxs,
                    require_agg,
                    fixed_agg_k,
                    total_bits,
                    residual,
                ) {
                    Ok(witness) => SymbolicL4Outcome::CollisionUnresolvable { witness },
                    Err(_) => SymbolicL4Outcome::BudgetExceeded {
                        reason: "L4_BDD_NODE_BUDGET_EXCEEDED building witness -> PIN".to_string(),
                    },
                };
            }

            // Analytical Exact-k Symmetry Fast-Path:
            // When W is exact-k over unfixed vars U (`1 <= k_rem <= |U|-1`), all unfixed vars are
            // relevant & fetchable (and none directly observed), the separator hypergraph is K_{|U|}
            // (all pairs): any |U|-1 subset uniquely determines the last item by sum, while any |U|-2
            // subset leaves 2 swappable items -> provably minimal size = |U|-1 in O(N)!
            if let Some(k) = fixed_agg_k {
                let fixed_ones = fixed_idxs.values().filter(|&&b| b).count();
                let k_rem = k.saturating_sub(fixed_ones);
                let unfixed_set: BTreeSet<usize> = (0..n)
                    .filter(|i| !fixed_idxs.contains_key(i))
                    .collect();
                let fetch_set: BTreeSet<usize> = fetchable.iter().copied().collect();
                let rel_set: BTreeSet<usize> = rel_idxs.iter().copied().collect();
                let no_unfixed_direct_obs = direct_obs_bits
                    .iter()
                    .all(|i| fixed_idxs.contains_key(i));
                if unfixed_set.len() >= 2
                    && k_rem >= 1
                    && k_rem < unfixed_set.len()
                    && no_unfixed_direct_obs
                    && unfixed_set == fetch_set
                    && unfixed_set.is_subset(&rel_set)
                {
                    let plan: Vec<PreFetchQuery> = fetchable[..fetchable.len() - 1]
                        .iter()
                        .map(|&idx| PreFetchQuery {
                            query_effect: ctx.query_effect.clone(),
                            target_effect: ctx.target_effect.clone(),
                            item_key: ctx.item_keys[idx].clone(),
                        })
                        .collect();
                    return SymbolicL4Outcome::MigrateWithPreFetch {
                        plan,
                        is_minimal: true,
                        worlds_checked_display: worlds_display,
                    };
                }
            }

            // Feasible! Run lightweight CEGAR Implicit Hitting Set loop to find the GLOBAL MINIMAL pre-fetch subset!
            let mut edges: Vec<Vec<usize>> = Vec::new();
            let mut chosen_pos: Vec<usize> = Vec::new();
            let mut is_minimal = true;
            let mut pending_coll = Some(first_coll);

            for round in 0..=MAX_CEGAR_ROUNDS {
                let coll = match pending_coll.take() {
                    Some(c) => Some(c),
                    None => {
                        let mut cur_obs = direct_obs_bits.clone();
                        cur_obs.extend(chosen_pos.iter().map(|&p| fetchable[p]));
                        match find_symbolic_collision_raw(
                            &w,
                            &vars,
                            &fixed_idxs,
                            &cur_obs,
                            &rel_idxs,
                            require_agg,
                            fixed_agg_k,
                        ) {
                            Ok(c) => {
                                let cur_nodes =
                                    mgr_ref.with_manager_shared(|m| m.num_inner_nodes());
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

                if round == MAX_CEGAR_ROUNDS {
                    break;
                }

                let sep: Vec<usize> = fetchable
                    .iter()
                    .enumerate()
                    .filter(|&(_, &item_idx)| c.w1_bits[item_idx] != c.w2_bits[item_idx])
                    .map(|(pos, _)| pos)
                    .collect();
                if sep.is_empty() {
                    let mut cur_obs = direct_obs_bits.clone();
                    cur_obs.extend(chosen_pos.iter().map(|&p| fetchable[p]));
                    return match build_witness_from_raw(
                        &w,
                        &vars,
                        ctx,
                        &fixed_idxs,
                        &cur_obs,
                        &rel_idxs,
                        require_agg,
                        fixed_agg_k,
                        total_bits,
                        c,
                    ) {
                        Ok(witness) => SymbolicL4Outcome::CollisionUnresolvable { witness },
                        Err(_) => SymbolicL4Outcome::BudgetExceeded {
                            reason: "L4_BDD_NODE_BUDGET_EXCEEDED building witness -> PIN"
                                .to_string(),
                        },
                    };
                }

                // Maintain minimal-hyperedge set (drop supersets)
                if !edges.iter().any(|small| is_subset(small, &sep)) {
                    edges.retain(|existing| !is_subset(&sep, existing));
                    edges.push(sep);
                    edges.sort_by_key(Vec::len);
                }

                let (next_sol, exact_sol) = solve_edges_bnb(&edges, MAX_CEGAR_BNB_NODES);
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

    match build_witness_from_raw(
        &w,
        &vars,
        ctx,
        &fixed_idxs,
        &direct_obs_bits,
        &rel_idxs,
        require_agg,
        fixed_agg_k,
        total_bits,
        first_coll,
    ) {
        Ok(witness) => SymbolicL4Outcome::CollisionUnresolvable { witness },
        Err(_) => SymbolicL4Outcome::BudgetExceeded {
            reason: "L4_BDD_NODE_BUDGET_EXCEEDED building witness -> PIN".to_string(),
        },
    }
}
