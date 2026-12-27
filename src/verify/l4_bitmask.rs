//! L4 Epistemic Fulfillment Conservation: dual-engine routing (N<=16 bitmask + N<=256 oxidd BCDD)
//! and budgeted exact Branch-and-Bound Hitting-Set solver.

use crate::ir::{EffectKind, FrozenVow, FutureCommitment, Program};
use crate::ledger::{SnapshotBundle, persisted_epistemic_facts_with_total_from_events};
use crate::verify::types::{EpistemicContext, PreFetchQuery, TwoWorldWitness};
use std::collections::{BTreeMap, BTreeSet};

const MAX_EXACT_ITEMS: usize = 16;
const MAX_BNB_NODES: usize = 200_000;
const MAX_HITTING_PAIR_CHECKS: usize = 500_000;
const MAX_HITTING_EDGES: usize = 50_000;

pub(super) enum L4Outcome {
    SufficientExact {
        worlds_checked: String,
    },
    TruncatedNoCollision {
        worlds_checked: usize,
    },
    MigrateWithPreFetch {
        plan: Vec<PreFetchQuery>,
        is_minimal: bool,
        worlds_checked: String,
    },
    CollisionUnresolvable {
        witness: TwoWorldWitness,
    },
    InconsistentContext {
        reason: String,
    },
    UnknownDomain {
        reason: String,
    },
}

/// Public result of the exact Branch-and-Bound hitting-set solver (closes P1-6!).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HittingSetOutcome {
    Solved {
        chosen: Vec<usize>,
        is_minimal: bool,
    },
    /// At least one colliding world pair has ZERO distinguishing candidate queries.
    Unsolvable,
    /// Pair-check or hyperedge construction hit the deterministic safety budget.
    BudgetExceeded,
}

/// World bitmask (safe up to 64 items; exact enumeration capped at `MAX_EXACT_ITEMS = 16`).
type WorldMask = u64;

/// Zero-allocation compact observation signature (`MAX_EXACT_ITEMS <= 16` fits in `u64`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct ObsSignature {
    bits: u64,
    aggregate_count: Option<u32>,
}

/// Zero-allocation compact required future action profile (`MAX_EXACT_ITEMS <= 16` fits in `u64`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct ActionProfile {
    item_bits: u64,
    aggregate_count: Option<u32>,
}

enum EnumerationResult {
    Exact(Vec<WorldMask>),
    Truncated(Vec<WorldMask>),
    Inconsistent(String),
    UnsupportedDomain(String),
}

pub(super) fn check_l4_epistemic(
    old_prog: &Program,
    new_prog: &Program,
    effective_vow: &FrozenVow,
    bundle: &SnapshotBundle,
    ctx: &EpistemicContext,
) -> L4Outcome {
    let mut unique_keys = BTreeSet::new();
    for k in &ctx.item_keys {
        if !unique_keys.insert(k.clone()) {
            return L4Outcome::InconsistentContext {
                reason: format!("L4_DUPLICATE_ITEM_KEY: `{k}`"),
            };
        }
    }

    // P0-6 FIXED: Derive ground-truth obligations & facts directly from the atomic `SnapshotBundle`!
    // Caller CANNOT forge a shrunk domain `[A]` when the ledger actually holds `[A, B]`!
    for ob in &bundle.obligations {
        if ob.effect_id == ctx.target_effect && !unique_keys.contains(&ob.operation_id.business_key)
        {
            return L4Outcome::InconsistentContext {
                reason: format!(
                    "L4_HIDDEN_LEDGER_OBLIGATION: ledger obligation `{}` for `{}` is missing from epistemic context item_keys",
                    ob.operation_id.business_key, ctx.target_effect.0
                ),
            };
        }
    }

    // P0-6 FIXED: Strictly bind L4 facts & aggregate counts to persisted ledger events!
    // Caller CANNOT inject unpersisted `exact_committed_count` or unpersisted `ledger_item_facts`!
    let (persisted_facts, persisted_agg, persisted_total_items) =
        persisted_epistemic_facts_with_total_from_events(&bundle.events, &ctx.target_effect);
    for k in persisted_facts.keys() {
        if !unique_keys.contains(k) {
            return L4Outcome::InconsistentContext {
                reason: format!(
                    "L4_HIDDEN_PERSISTED_FACT: ledger persisted fact `{k}` for `{}` is missing from epistemic context item_keys",
                    ctx.target_effect.0
                ),
            };
        }
    }
    if ctx.exact_committed_count.is_some() && persisted_agg != ctx.exact_committed_count {
        return L4Outcome::InconsistentContext {
            reason: format!(
                "L4_UNPERSISTED_OR_MISMATCHED_AGGREGATE: ledger persisted succeeded_count={persisted_agg:?}, context supplied {:?}",
                ctx.exact_committed_count
            ),
        };
    }
    if let Some(tot) = persisted_total_items
        && tot != ctx.item_keys.len()
    {
        return L4Outcome::InconsistentContext {
            reason: format!(
                "L4_TOTAL_ITEMS_MISMATCH: ledger AggregateObservation total_items={tot}, context item_keys.len()={}",
                ctx.item_keys.len()
            ),
        };
    }
    for (k, &c_val) in &ctx.ledger_item_facts {
        match persisted_facts.get(k) {
            Some(&p_val) if p_val == c_val => {}
            Some(&p_val) => {
                return L4Outcome::InconsistentContext {
                    reason: format!(
                        "L4_FACT_CONTRADICTION: ledger recorded `{k}`={p_val}, but context supplied {c_val}"
                    ),
                };
            }
            None => {
                return L4Outcome::InconsistentContext {
                    reason: format!(
                        "L4_UNPERSISTED_ITEM_FACT: context supplied `{k}`={c_val} without persisted ledger evidence"
                    ),
                };
            }
        }
    }

    // Complete ALL persisted ledger facts & aggregate counts into the effective epistemic context
    // so callers passing an empty `ledger_item_facts` cannot hide persisted facts and falsely certify
    // `is_minimal = true` on a non-minimal plan (closes M3 P1-1!).
    let mut effective_ctx = ctx.clone();
    for k in &ctx.item_keys {
        if let Some(&p_val) = persisted_facts.get(k) {
            effective_ctx.ledger_item_facts.insert(k.clone(), p_val);
        }
    }
    if effective_ctx.exact_committed_count.is_none()
        && let Some(p_agg) = persisted_agg
    {
        effective_ctx.exact_committed_count = Some(p_agg);
    }
    // Reject any stale or contradicted aggregate count against ALL persisted ledger item facts
    // (even when `new_prog` drops per-item facts and retains aggregate! Closes P0!)
    if let Some(k) = effective_ctx.exact_committed_count {
        let confirmed_ones = effective_ctx.ledger_item_facts.values().filter(|&&v| v).count();
        let confirmed_zeros = effective_ctx.ledger_item_facts.values().filter(|&&v| !v).count();
        if confirmed_ones > k || k > effective_ctx.item_keys.len().saturating_sub(confirmed_zeros) {
            return L4Outcome::InconsistentContext {
                reason: format!(
                    "L4_STALE_OR_CONTRADICTED_AGGREGATE: exact_committed_count={k} contradicts persisted ledger facts (ones={confirmed_ones}, zeros={confirmed_zeros}, n={})",
                    effective_ctx.item_keys.len()
                ),
            };
        }
    }
    let ctx = &effective_ctx;

    // Require BOTH retained ReadOnly contract AND explicit `target_effect.reconcile == Some(query_effect)` binding (closes P0-6!)
    let new_has_valid_query = new_prog.retained_queries.contains(&ctx.query_effect)
        && new_prog
            .contracts
            .get(&ctx.query_effect)
            .is_some_and(|c| c.kind == EffectKind::ReadOnly)
        && new_prog
            .contracts
            .get(&ctx.target_effect)
            .and_then(|c| c.reconcile.as_ref())
            == Some(&ctx.query_effect);

    for comm in &effective_vow.future_commitments {
        match comm {
            FutureCommitment::CancelAnyItem {
                item_keys,
                charge_effect,
                refund_effect,
            } => {
                if *charge_effect != ctx.target_effect {
                    return L4Outcome::UnknownDomain {
                        reason: format!(
                            "L4_EFFECT_MISMATCH: commitment targets `{}`, context has `{}`",
                            charge_effect.0, ctx.target_effect.0
                        ),
                    };
                }
                if !new_prog
                    .contracts
                    .get(refund_effect)
                    .is_some_and(|c| c.kind == EffectKind::ExternalWrite)
                {
                    return L4Outcome::InconsistentContext {
                        reason: format!(
                            "L4_MISSING_REFUND_CONTRACT: new release lacks ExternalWrite refund contract `{}` required by CancelAnyItem",
                            refund_effect.0
                        ),
                    };
                }
                for k in item_keys {
                    if !unique_keys.contains(k) {
                        return L4Outcome::UnknownDomain {
                            reason: format!(
                                "L4_MISSING_COMMITMENT_KEY: commitment key `{k}` missing from epistemic context"
                            ),
                        };
                    }
                }
            }
            FutureCommitment::CancelSpecificItems {
                allowed_keys,
                charge_effect,
                refund_effect,
            } => {
                if *charge_effect != ctx.target_effect {
                    return L4Outcome::UnknownDomain {
                        reason: format!(
                            "L4_EFFECT_MISMATCH: commitment targets `{}`, context has `{}`",
                            charge_effect.0, ctx.target_effect.0
                        ),
                    };
                }
                if !new_prog
                    .contracts
                    .get(refund_effect)
                    .is_some_and(|c| c.kind == EffectKind::ExternalWrite)
                {
                    return L4Outcome::InconsistentContext {
                        reason: format!(
                            "L4_MISSING_REFUND_CONTRACT: new release lacks ExternalWrite refund contract `{}` required by CancelSpecificItems",
                            refund_effect.0
                        ),
                    };
                }
                for k in allowed_keys {
                    if !unique_keys.contains(k) {
                        return L4Outcome::UnknownDomain {
                            reason: format!(
                                "L4_MISSING_COMMITMENT_KEY: allowed key `{k}` missing from epistemic context"
                            ),
                        };
                    }
                }
            }
            FutureCommitment::AggregateOnly { charge_effect } => {
                if *charge_effect != ctx.target_effect {
                    return L4Outcome::UnknownDomain {
                        reason: format!(
                            "L4_EFFECT_MISMATCH: AggregateOnly targets `{}`, context has `{}`",
                            charge_effect.0, ctx.target_effect.0
                        ),
                    };
                }
            }
            FutureCommitment::MultiStateLifecycle { .. }
            | FutureCommitment::CrossEffectCoupled { .. } => {
                // Handled by `l4_multivalue::verify_multivalued_from_vow`
            }
        }
    }

    if ctx.item_keys.is_empty() {
        return L4Outcome::UnknownDomain {
            reason: "L4_EMPTY_DOMAIN: non-empty future commitments with empty item_keys".to_string(),
        };
    }

    let old_has_valid_query = old_prog.retained_queries.contains(&ctx.query_effect)
        && old_prog
            .contracts
            .get(&ctx.query_effect)
            .is_some_and(|c| c.kind == EffectKind::ReadOnly)
        && old_prog
            .contracts
            .get(&ctx.target_effect)
            .and_then(|c| c.reconcile.as_ref())
            == Some(&ctx.query_effect);

    // Dual-engine L4 routing (M3):
    // - N <= 16: microsecond bitmask exact enumerator (also honors explicit `max_exact_worlds` truncation!)
    // - 17 <= N <= 256: pure-Rust `oxidd 0.13` symbolic BCDD + CEGAR Implicit Hitting Set (when `symbolic-l4` feature enabled)
    // - N > 256 (or `symbolic-l4` disabled): honest `UnknownDomain -> PIN`.
    if ctx.item_keys.len() > MAX_EXACT_ITEMS {
        #[cfg(feature = "symbolic-l4")]
        {
            return match crate::symbolic_l4::check_l4_symbolic(
                old_prog,
                new_prog,
                &effective_vow.future_commitments,
                ctx,
                new_has_valid_query,
                old_has_valid_query,
                crate::symbolic_l4::DEFAULT_MAX_BDD_NODES,
            ) {
                crate::symbolic_l4::SymbolicL4Outcome::SufficientExact {
                    worlds_checked_display,
                } => L4Outcome::SufficientExact {
                    worlds_checked: worlds_checked_display,
                },
                crate::symbolic_l4::SymbolicL4Outcome::MigrateWithPreFetch {
                    plan,
                    is_minimal,
                    worlds_checked_display,
                } => L4Outcome::MigrateWithPreFetch {
                    plan,
                    is_minimal,
                    worlds_checked: worlds_checked_display,
                },
                crate::symbolic_l4::SymbolicL4Outcome::CollisionUnresolvable { witness } => {
                    L4Outcome::CollisionUnresolvable { witness }
                }
                crate::symbolic_l4::SymbolicL4Outcome::Inconsistent { reason } => {
                    L4Outcome::InconsistentContext { reason }
                }
                crate::symbolic_l4::SymbolicL4Outcome::BudgetExceeded { reason } => {
                    L4Outcome::UnknownDomain { reason }
                }
            };
        }
        #[cfg(not(feature = "symbolic-l4"))]
        {
            return L4Outcome::UnknownDomain {
                reason: format!(
                    "L4_SYMBOLIC_DISABLED: {} items exceeds exact bitmask cap ({MAX_EXACT_ITEMS}) and `symbolic-l4` feature is disabled -> PIN",
                    ctx.item_keys.len()
                ),
            };
        }
    }

    let enum_res = enumerate_candidate_worlds(ctx, new_prog);
    let (worlds, is_exact) = match enum_res {
        EnumerationResult::Exact(w) => (w, true),
        EnumerationResult::Truncated(w) => (w, false),
        EnumerationResult::Inconsistent(reason) => {
            return L4Outcome::InconsistentContext { reason };
        }
        EnumerationResult::UnsupportedDomain(reason) => {
            return L4Outcome::UnknownDomain { reason };
        }
    };

    let mut direct_obs_bits: Vec<usize> = Vec::new();
    for (idx, key) in ctx.item_keys.iter().enumerate() {
        if new_has_valid_query
            || (ctx.ledger_item_facts.contains_key(key)
                && new_prog.retained_evidence_keys.contains(key))
        {
            direct_obs_bits.push(idx);
        }
    }

    let direct_collision = find_first_collision(
        &worlds,
        ctx,
        &effective_vow.future_commitments,
        &direct_obs_bits,
        new_prog.retains_aggregate_summary,
    );

    if direct_collision.is_none() {
        return if is_exact {
            L4Outcome::SufficientExact {
                worlds_checked: worlds.len().to_string(),
            }
        } else {
            L4Outcome::TruncatedNoCollision {
                worlds_checked: worlds.len(),
            }
        };
    }

    if !is_exact {
        // Sound truncated semantics:
        // Only certify `CollisionUnresolvable` if a genuine two-world collision persists even
        // AFTER applying ALL available pre-fetch queries! Otherwise return `UnknownDomain` (-> PIN)
        // because migration sufficiency cannot be proven on a truncated world sample.
        let mut full_obs = direct_obs_bits.clone();
        if old_has_valid_query {
            for (idx, key) in ctx.item_keys.iter().enumerate() {
                if !direct_obs_bits.contains(&idx) && new_prog.retained_evidence_keys.contains(key)
                {
                    full_obs.push(idx);
                }
            }
        }
        if let Some(residual) = find_first_collision(
            &worlds,
            ctx,
            &effective_vow.future_commitments,
            &full_obs,
            new_prog.retains_aggregate_summary,
        ) {
            return L4Outcome::CollisionUnresolvable { witness: residual };
        }
        return L4Outcome::UnknownDomain {
            reason: format!(
                "L4_TRUNCATED_PREFETCH_UNVERIFIED: direct collision detected within truncated sample ({} worlds), but full pre-fetch sufficiency could not be proven across full domain -> PIN",
                worlds.len()
            ),
        };
    }

    let mut full_obs = direct_obs_bits.clone();
    let mut full_obs_witness: Option<TwoWorldWitness> = None;
    if old_has_valid_query {
        let fetchable_indices: Vec<usize> = ctx
            .item_keys
            .iter()
            .enumerate()
            .filter(|(idx, key)| {
                !direct_obs_bits.contains(idx) && new_prog.retained_evidence_keys.contains(*key)
            })
            .map(|(idx, _)| idx)
            .collect();

        if !fetchable_indices.is_empty() {
            full_obs.extend(&fetchable_indices);
            full_obs_witness = find_first_collision(
                &worlds,
                ctx,
                &effective_vow.future_commitments,
                &full_obs,
                new_prog.retains_aggregate_summary,
            );
            if full_obs_witness.is_none() {
                match solve_minimal_prefetch_hitting_set(
                    &worlds,
                    ctx,
                    &effective_vow.future_commitments,
                    &direct_obs_bits,
                    &fetchable_indices,
                    new_prog.retains_aggregate_summary,
                ) {
                    HittingSetOutcome::Solved { chosen, is_minimal } => {
                        let plan = chosen
                            .into_iter()
                            .map(|idx| PreFetchQuery {
                                query_effect: ctx.query_effect.clone(),
                                target_effect: ctx.target_effect.clone(),
                                item_key: ctx.item_keys[idx].clone(),
                            })
                            .collect();
                        return L4Outcome::MigrateWithPreFetch {
                            plan,
                            is_minimal,
                            worlds_checked: worlds.len().to_string(),
                        };
                    }
                    HittingSetOutcome::BudgetExceeded => {
                        return L4Outcome::UnknownDomain {
                            reason: "L4_HITTING_SET_BUDGET_EXCEEDED: pairwise hitting-set construction exceeded budget -> PIN".to_string(),
                        };
                    }
                    HittingSetOutcome::Unsolvable => {}
                }
            }
        }
    }

    let residual_witness = full_obs_witness
        .or(direct_collision)
        .expect("collision confirmed");

    L4Outcome::CollisionUnresolvable {
        witness: residual_witness,
    }
}

fn enumerate_candidate_worlds(ctx: &EpistemicContext, new_prog: &Program) -> EnumerationResult {
    let n = ctx.item_keys.len();
    if ctx.max_exact_worlds == 0 {
        return EnumerationResult::Inconsistent(
            "L4_INVALID_BUDGET: max_exact_worlds must be >= 1".to_string(),
        );
    }
    if n > MAX_EXACT_ITEMS {
        return EnumerationResult::UnsupportedDomain(format!(
            "L4_DOMAIN_TOO_LARGE: {n} items exceeds exact bitmask cap ({MAX_EXACT_ITEMS}) -> PIN"
        ));
    }
    if let Some(cnt) = ctx.exact_committed_count
        && cnt > n
    {
        return EnumerationResult::Inconsistent(format!(
            "L4_INCONSISTENT_COUNT: exact_committed_count={cnt} > item_keys.len()={n}"
        ));
    }

    let mut fixed_mask = 0u64;
    let mut fixed_vals = 0u64;
    for (i, key) in ctx.item_keys.iter().enumerate() {
        if new_prog.retained_evidence_keys.contains(key)
            && let Some(&known) = ctx.ledger_item_facts.get(key)
        {
            fixed_mask |= 1u64 << i;
            if known {
                fixed_vals |= 1u64 << i;
            }
        }
    }
    let exact_cnt_filter = if new_prog.retains_aggregate_summary {
        ctx.exact_committed_count
    } else {
        None
    };

    let total_masks = 1u64 << n;
    let mut worlds = Vec::new();
    let mut truncated = false;

    for mask in 0..total_masks {
        if (mask & fixed_mask) != fixed_vals {
            continue;
        }
        if let Some(target_cnt) = exact_cnt_filter
            && (mask.count_ones() as usize) != target_cnt
        {
            continue;
        }
        if worlds.len() == ctx.max_exact_worlds {
            truncated = true;
            break;
        }
        worlds.push(mask);
    }

    if worlds.is_empty() {
        return EnumerationResult::Inconsistent(
            "L4_EMPTY_WORLD_SET: 0 candidate worlds satisfy constraints (contradictory ledger/context)".to_string(),
        );
    }

    if truncated {
        EnumerationResult::Truncated(worlds)
    } else {
        EnumerationResult::Exact(worlds)
    }
}

#[inline]
fn indices_to_mask(indices: &[usize]) -> Option<u64> {
    let mut m = 0u64;
    for &i in indices {
        let bit = 1u64.checked_shl(u32::try_from(i).ok()?)?;
        m |= bit;
    }
    Some(m)
}

#[inline]
fn obs_signature(world: WorldMask, obs_mask: u64, include_count: bool) -> ObsSignature {
    ObsSignature {
        bits: world & obs_mask,
        aggregate_count: include_count.then(|| world.count_ones()),
    }
}

fn has_aggregate_commitment(commitments: &[FutureCommitment]) -> bool {
    commitments
        .iter()
        .any(|c| matches!(c, FutureCommitment::AggregateOnly { .. }))
}

fn relevant_commitment_indices(
    ctx: &EpistemicContext,
    commitments: &[FutureCommitment],
) -> Vec<usize> {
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
            FutureCommitment::AggregateOnly { .. }
            | FutureCommitment::MultiStateLifecycle { .. }
            | FutureCommitment::CrossEffectCoupled { .. } => {}
        }
    }
    set.into_iter().collect()
}

#[inline]
fn action_profile(
    world: WorldMask,
    rel_mask: u64,
    require_aggregate: bool,
) -> ActionProfile {
    ActionProfile {
        item_bits: world & rel_mask,
        aggregate_count: require_aggregate.then(|| world.count_ones()),
    }
}

fn ceil_log2(n: usize) -> u32 {
    if n <= 1 {
        0
    } else {
        (n - 1).ilog2() + 1
    }
}

fn find_first_collision(
    worlds: &[WorldMask],
    ctx: &EpistemicContext,
    commitments: &[FutureCommitment],
    obs_bits: &[usize],
    retains_aggregate: bool,
) -> Option<TwoWorldWitness> {
    let include_count = retains_aggregate && ctx.exact_committed_count.is_some();
    let require_agg = has_aggregate_commitment(commitments);
    let obs_mask = indices_to_mask(obs_bits)?;
    let rel_idxs = relevant_commitment_indices(ctx, commitments);
    let rel_mask = indices_to_mask(&rel_idxs)?;

    let mut classes: BTreeMap<ObsSignature, Vec<WorldMask>> = BTreeMap::new();
    for &w in worlds {
        let sig = obs_signature(w, obs_mask, include_count);
        classes.entry(sig).or_default().push(w);
    }

    // Fast path: locate first colliding pair BEFORE computing global/per-class bit bounds
    // so non-colliding calls skip all ActionProfile BTreeSet passes!
    let mut found: Option<(&Vec<WorldMask>, Option<usize>, WorldMask, WorldMask)> = None;
    'outer: for class_worlds in classes.values() {
        if class_worlds.len() < 2 {
            continue;
        }
        for &idx in &rel_idxs {
            let mut w_true = None;
            let mut w_false = None;
            for &w in class_worlds {
                if ((w >> idx) & 1) == 1 {
                    if w_true.is_none() {
                        w_true = Some(w);
                    }
                } else if w_false.is_none() {
                    w_false = Some(w);
                }
                if let (Some(w1), Some(w2)) = (w_true, w_false) {
                    found = Some((class_worlds, Some(idx), w1, w2));
                    break 'outer;
                }
            }
        }
        if require_agg {
            let first = class_worlds[0];
            let c1 = first.count_ones();
            if let Some(&second) = class_worlds.iter().find(|&&w| w.count_ones() != c1) {
                found = Some((class_worlds, None, first, second));
                break 'outer;
            }
        }
    }

    let (class_worlds, colliding_idx, w1, w2) = found?;

    let mut global_profiles = BTreeSet::new();
    for &w in worlds {
        global_profiles.insert(action_profile(w, rel_mask, require_agg));
    }
    let total_bits = ceil_log2(global_profiles.len());

    let mut max_class_profiles = 1usize;
    for cw in classes.values() {
        let mut profs = BTreeSet::new();
        for &w in cw {
            profs.insert(action_profile(w, rel_mask, require_agg));
        }
        if profs.len() > max_class_profiles {
            max_class_profiles = profs.len();
        }
    }
    let additional_bits = ceil_log2(max_class_profiles);

    if let Some(idx) = colliding_idx {
        let target_key = &ctx.item_keys[idx];
        Some(TwoWorldWitness {
            future_event: format!("cancel({target_key})"),
            world_1: mask_to_map(w1, &ctx.item_keys),
            world_2: mask_to_map(w2, &ctx.item_keys),
            required_action_w1: format!("REFUND({target_key})"),
            required_action_w2: format!("NO_REFUND({target_key})"),
            indistinguishable_world_count: class_worlds.len(),
            indistinguishable_world_count_exact: Some(class_worlds.len().to_string()),
            additional_bits_required: additional_bits,
            total_bits_required: total_bits,
        })
    } else {
        let c1 = w1.count_ones();
        let c2 = w2.count_ones();
        Some(TwoWorldWitness {
            future_event: format!("aggregate_query({})", ctx.target_effect.0),
            world_1: mask_to_map(w1, &ctx.item_keys),
            world_2: mask_to_map(w2, &ctx.item_keys),
            required_action_w1: format!("REPORT_COUNT({c1})"),
            required_action_w2: format!("REPORT_COUNT({c2})"),
            indistinguishable_world_count: class_worlds.len(),
            indistinguishable_world_count_exact: Some(class_worlds.len().to_string()),
            additional_bits_required: additional_bits,
            total_bits_required: total_bits,
        })
    }
}

/// Budgeted Exact Branch-and-Bound Hitting-Set Solver for Minimal Pre-Fetch Subset (closes P1-6!).
/// Explicitly returns `Unsolvable` on empty separator edges and `BudgetExceeded` on pairwise blowup.
pub fn solve_minimal_prefetch_hitting_set(
    worlds: &[WorldMask],
    ctx: &EpistemicContext,
    commitments: &[FutureCommitment],
    base_obs: &[usize],
    candidates: &[usize],
    retains_aggregate: bool,
) -> HittingSetOutcome {
    let bit_limit = u64::BITS as usize;
    if ctx.item_keys.len() > bit_limit
        || candidates.len() > bit_limit
        || base_obs.iter().any(|&i| i >= bit_limit)
        || candidates.iter().any(|&i| i >= bit_limit)
    {
        return HittingSetOutcome::BudgetExceeded;
    }
    let include_count = retains_aggregate && ctx.exact_committed_count.is_some();
    let require_agg = has_aggregate_commitment(commitments);
    let rel_idxs = relevant_commitment_indices(ctx, commitments);
    let Some(obs_mask) = indices_to_mask(base_obs) else {
        return HittingSetOutcome::BudgetExceeded;
    };
    let Some(rel_mask) = indices_to_mask(&rel_idxs) else {
        return HittingSetOutcome::BudgetExceeded;
    };

    let mut classes: BTreeMap<ObsSignature, Vec<WorldMask>> = BTreeMap::new();
    for &w in worlds {
        classes
            .entry(obs_signature(w, obs_mask, include_count))
            .or_default()
            .push(w);
    }

    // Use u64 bitmask hyperedges when candidates.len() <= 64 (zero heap Vec allocs in inner loop!)
    let mut edge_masks: BTreeSet<u64> = BTreeSet::new();
    let mut pair_checks = 0usize;

    for cw in classes.values() {
        let mut by_profile: BTreeMap<ActionProfile, Vec<WorldMask>> = BTreeMap::new();
        for &w in cw {
            by_profile
                .entry(action_profile(w, rel_mask, require_agg))
                .or_default()
                .push(w);
        }
        let groups: Vec<&Vec<WorldMask>> = by_profile.values().collect();
        for i in 0..groups.len() {
            for j in (i + 1)..groups.len() {
                for &w1 in groups[i] {
                    for &w2 in groups[j] {
                        pair_checks += 1;
                        if pair_checks > MAX_HITTING_PAIR_CHECKS {
                            return HittingSetOutcome::BudgetExceeded;
                        }
                        let diff = w1 ^ w2;
                        let mut sep_mask = 0u64;
                        for (pos, &cidx) in candidates.iter().enumerate() {
                            if ((diff >> cidx) & 1) == 1 {
                                sep_mask |= 1u64 << pos;
                            }
                        }
                        if sep_mask == 0 {
                            // P1-6 FIXED: Colliding pair has ZERO separating candidate -> strictly Unsolvable!
                            return HittingSetOutcome::Unsolvable;
                        }
                        edge_masks.insert(sep_mask);
                        if edge_masks.len() > MAX_HITTING_EDGES {
                            return HittingSetOutcome::BudgetExceeded;
                        }
                    }
                }
            }
        }
    }

    if edge_masks.is_empty() {
        return HittingSetOutcome::Solved {
            chosen: Vec::new(),
            is_minimal: true,
        };
    }

    // Subsumption reduction in 1 bitwise op: `(small & large) == small`
    let mut sorted_masks: Vec<u64> = edge_masks.into_iter().collect();
    sorted_masks.sort_by_key(|m| (m.count_ones(), *m));
    let mut reduced_masks: Vec<u64> = Vec::new();
    for m in sorted_masks {
        if !reduced_masks.iter().any(|&small| (small & m) == small) {
            reduced_masks.push(m);
        }
    }

    let reduced: Vec<Vec<usize>> = reduced_masks
        .into_iter()
        .map(|mut m| {
            let mut v = Vec::with_capacity(m.count_ones() as usize);
            while m != 0 {
                let pos = m.trailing_zeros() as usize;
                v.push(pos);
                m &= m - 1;
            }
            v
        })
        .collect();

    let (best, is_minimal) = crate::verify::hitting_set::solve_edges_bnb(&reduced, MAX_BNB_NODES);
    let chosen_indices = best.into_iter().map(|pos| candidates[pos]).collect();
    HittingSetOutcome::Solved {
        chosen: chosen_indices,
        is_minimal,
    }
}

fn mask_to_map(mask: WorldMask, keys: &[String]) -> BTreeMap<String, bool> {
    let mut map = BTreeMap::new();
    for (i, k) in keys.iter().enumerate() {
        map.insert(k.clone(), ((mask >> i) & 1) == 1);
    }
    map
}
