//! Dual-mode exact bounded-horizon minimax solver + Two-Pass Bellman static tie-breaker:
//!
//! 1. **Fast Path** (`solve_fast_obs_determined`): exact when EVERY effect has
//!    observation-determined residuals `r = r(eff, obs)`. Memoizes `(StateSet, rem_tail_caps, rem_steps)`.
//! 2. **Exact Joint `K ⊆ S × R` Path** (`solve_joint_k`): exact for arbitrary hidden /
//!    edge-dependent residuals (fixes B2, B3, B4, B5). Maintains canonical per-state maximal
//!    antichains and prunes self-loops ONLY on full `K' == K`.
//! 3. **Two-Pass Bellman Static Solver** (`solve_static_two_pass`): Pass 1 locks exact
//!    minimax `W*`, Pass 2 minimizes weighted expected cost under remaining `w_rem` (fixes B6).
//!
//! ALL additions use `checked_add` (zero silent overflow, fixing B8).

use crate::model::{
    KernelModel, KernelVerdict, ModelError, Objective, ObsId, ResidualVec, StateId, StateSet,
    StrategyNode, UnsolvableReason,
};
use crate::quotient::{StaticQueryModel, static_observational_atom_quotient};
use std::collections::{BTreeMap, BTreeSet};

/// Unified exact solver: automatically selects Fast Path if `model.is_obs_determined()`,
/// otherwise seamlessly runs Exact Joint `K ⊆ S × R` with maximal antichains!
pub fn solve<const D: usize>(
    model: &KernelModel<D>,
    objective: &Objective<D>,
) -> Result<KernelVerdict<D>, ModelError> {
    model.validate_with_objective(objective)?;
    if objective.initial_belief.is_subset_of(&model.goal) {
        return Ok(KernelVerdict::SafeDirect);
    }
    if model.is_obs_determined() {
        solve_fast_obs_determined(model, objective)
    } else {
        solve_joint_k(model, objective)
    }
}

// ============================================================================
// Mode 1: Fast Path (Exact when residuals are observation-determined: r = r(eff, obs))
// ============================================================================

#[derive(Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug)]
struct FastKey<const D: usize> {
    belief: StateSet,
    /// Remaining secondary residual budgets (coord 0 is intentionally set to 0 because
    /// coord 0 is the exact minimax scalar objective being minimized!).
    rem_tail_caps: [u64; D],
    rem_steps: u16,
}

#[derive(Clone, Debug)]
enum FastMemo {
    Solved { worst_c0: u64, tree: StrategyNode },
    Unsolvable,
}

/// Fast exact solver for models where every effect satisfies `is_obs_determined()`.
/// Enforces runtime `is_obs_determined()` check (never unsound in release builds!).
pub fn solve_fast_obs_determined<const D: usize>(
    model: &KernelModel<D>,
    objective: &Objective<D>,
) -> Result<KernelVerdict<D>, ModelError> {
    model.validate_with_objective(objective)?;
    if !model.is_obs_determined() {
        return Err(ModelError::NotObsDetermined);
    }
    if objective.initial_belief.is_subset_of(&model.goal) {
        return Ok(KernelVerdict::SafeDirect);
    }

    let mut init_tail = objective.residual_caps.0;
    init_tail[0] = 0;

    let mut init_belief = objective.initial_belief.clone();
    init_belief.normalize();

    let mut memo: BTreeMap<FastKey<D>, FastMemo> = BTreeMap::new();
    let mut expanded: usize = 0;

    fn rec<const D: usize>(
        model: &KernelModel<D>,
        belief: StateSet,
        rem_tail: [u64; D],
        rem_steps: u16,
        memo: &mut BTreeMap<FastKey<D>, FastMemo>,
        expanded: &mut usize,
        limit: usize,
    ) -> Result<FastMemo, usize> {
        if belief.is_subset_of(&model.goal) {
            return Ok(FastMemo::Solved {
                worst_c0: 0,
                tree: StrategyNode::Done,
            });
        }
        if rem_steps == 0 {
            return Ok(FastMemo::Unsolvable);
        }
        let key = FastKey {
            belief: belief.clone(),
            rem_tail_caps: rem_tail,
            rem_steps,
        };
        if let Some(cached) = memo.get(&key) {
            return Ok(cached.clone());
        }
        *expanded += 1;
        if *expanded > limit {
            return Err(*expanded);
        }

        let mut best: Option<(u64, StrategyNode)> = None;
        let active_states = belief.iter();

        for eff in &model.effects {
            if !belief.is_subset_of(&eff.pre) {
                continue;
            }
            // Group successors by observation; since obs-determined, dr is unique per obs!
            let mut by_obs: BTreeMap<ObsId, (ResidualVec<D>, StateSet)> = BTreeMap::new();
            for &s in &active_states {
                for &(obs, dr, ns) in &eff.transitions[s.0 as usize] {
                    let entry = by_obs
                        .entry(obs)
                        .or_insert_with(|| (dr, StateSet::empty(model.num_states)));
                    entry.1.insert(ns);
                }
            }
            if by_obs.is_empty() {
                continue;
            }

            let mut worst_branch_c0: u64 = 0;
            let mut branches: BTreeMap<ObsId, StrategyNode> = BTreeMap::new();
            let mut all_ok = true;

            for (obs, (dr, mut next_b)) in by_obs {
                next_b.normalize();
                // Check secondary residual caps strictly.
                let mut next_tail = [0u64; D];
                let mut cap_ok = true;
                for i in 1..D {
                    match rem_tail[i].checked_sub(dr.0[i]) {
                        Some(r) => next_tail[i] = r,
                        None => {
                            cap_ok = false;
                            break;
                        }
                    }
                }
                if !cap_ok {
                    all_ok = false;
                    break;
                }
                // Self-loop pruning ONLY when BOTH belief AND secondary budgets are unchanged.
                if next_b == belief && next_tail == rem_tail {
                    all_ok = false;
                    break;
                }
                match rec(model, next_b, next_tail, rem_steps - 1, memo, expanded, limit)? {
                    FastMemo::Solved { worst_c0, tree } => {
                        match dr.0[0].checked_add(worst_c0) {
                            Some(total) => {
                                if total > worst_branch_c0 {
                                    worst_branch_c0 = total;
                                }
                                branches.insert(obs, tree);
                            }
                            None => {
                                // Overflow on primary cost -> strictly inadmissible!
                                all_ok = false;
                                break;
                            }
                        }
                    }
                    FastMemo::Unsolvable => {
                        all_ok = false;
                        break;
                    }
                }
            }

            if all_ok {
                let better = match &best {
                    None => true,
                    Some((bc, _)) => worst_branch_c0 < *bc,
                };
                if better {
                    best = Some((
                        worst_branch_c0,
                        StrategyNode::Effect {
                            effect_id: eff.id,
                            branches,
                        },
                    ));
                }
            }
        }

        let res = match best {
            Some((worst_c0, tree)) => FastMemo::Solved { worst_c0, tree },
            None => FastMemo::Unsolvable,
        };
        memo.insert(key, res.clone());
        Ok(res)
    }

    match rec(
        model,
        init_belief,
        init_tail,
        objective.max_steps,
        &mut memo,
        &mut expanded,
        objective.max_expanded_states,
    ) {
        Err(count) => Ok(KernelVerdict::SolverBudgetExceeded {
            expanded: count,
            limit: objective.max_expanded_states,
        }),
        Ok(FastMemo::Unsolvable) => Ok(KernelVerdict::Unsolvable {
            reason: UnsolvableReason::NoWinningStrategyWithinHorizon,
            witness_states: objective.initial_belief.iter(),
        }),
        Ok(FastMemo::Solved { worst_c0, tree }) => {
            if worst_c0 <= objective.residual_caps.0[0] {
                Ok(KernelVerdict::SafeWithPlan {
                    worst_primary_cost: worst_c0,
                    plan: tree,
                })
            } else {
                Ok(KernelVerdict::OverBudget {
                    min_required_primary_cost: worst_c0,
                    cap: objective.residual_caps.0[0],
                })
            }
        }
    }
}

// ============================================================================
// Mode 2: Exact Joint `K ⊆ S × R` Path (handles arbitrary hidden / edge residuals!)
// ============================================================================

/// Canonical normalized joint information state `K ⊆ S × R`.
/// Each reachable `StateId` maps to its sorted **maximal antichain** of accumulated residuals:
/// under downward-closed rectangular caps, if `r1 <= r2`, then `r1` is strictly dominated by `r2`
/// (any continuation admissible for `r2` is automatically admissible for `r1`) so dropping `r1`
/// is 100% lossless!
#[derive(Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug)]
struct JointInfoState<const D: usize>(Vec<(StateId, Vec<ResidualVec<D>>)>);

impl<const D: usize> JointInfoState<D> {
    fn from_raw(raw: BTreeMap<StateId, BTreeSet<ResidualVec<D>>>) -> Self {
        let mut entries = Vec::with_capacity(raw.len());
        for (s, vecs) in raw {
            let antichain = maximal_antichain(vecs);
            entries.push((s, antichain));
        }
        Self(entries)
    }

    fn all_in_goal(&self, goal: &StateSet) -> bool {
        self.0.iter().all(|(s, _)| goal.contains(*s))
    }

    fn all_in_pre(&self, pre: &StateSet) -> bool {
        self.0.iter().all(|(s, _)| pre.contains(*s))
    }

    fn max_primary_cost(&self) -> u64 {
        let mut m = 0u64;
        for (_, vecs) in &self.0 {
            for v in vecs {
                if v.0[0] > m {
                    m = v.0[0];
                }
            }
        }
        m
    }
}

/// Keep ONLY maximal elements under componentwise `<=` (sorted descending for canonical key).
fn maximal_antichain<const D: usize>(vecs: BTreeSet<ResidualVec<D>>) -> Vec<ResidualVec<D>> {
    let mut kept: Vec<ResidualVec<D>> = Vec::with_capacity(vecs.len());
    for v in vecs.into_iter().rev() {
        if !kept.iter().any(|u| v.leq(u)) {
            kept.push(v);
        }
    }
    kept
}

#[derive(Clone, Debug)]
enum JointMemo {
    Solved { worst_c0: u64, tree: StrategyNode },
    Unsolvable,
}

/// Exact solver over joint `(StateId, ResidualVec<D>)` information states with maximal antichains.
/// Handles arbitrary hidden / edge-dependent residuals (fixes B2, B3, B4, B5).
pub fn solve_joint_k<const D: usize>(
    model: &KernelModel<D>,
    objective: &Objective<D>,
) -> Result<KernelVerdict<D>, ModelError> {
    model.validate_with_objective(objective)?;
    if objective.initial_belief.is_subset_of(&model.goal) {
        return Ok(KernelVerdict::SafeDirect);
    }

    let mut init_raw: BTreeMap<StateId, BTreeSet<ResidualVec<D>>> = BTreeMap::new();
    for s in objective.initial_belief.iter() {
        let mut set = BTreeSet::new();
        set.insert(ResidualVec::zero());
        init_raw.insert(s, set);
    }
    let init_k = JointInfoState::from_raw(init_raw);

    // Share single expansion counter across Pass 1 and Pass 2 so total expansions never exceed limit!
    let mut expanded: usize = 0;

    // Pass 1: solve strictly within `objective.residual_caps`.
    match solve_joint_k_with_cap(
        model,
        &init_k,
        &objective.residual_caps,
        objective.max_steps,
        &mut expanded,
        objective.max_expanded_states,
    ) {
        Err(count) => Ok(KernelVerdict::SolverBudgetExceeded {
            expanded: count,
            limit: objective.max_expanded_states,
        }),
        Ok(Some((worst_c0, plan))) => Ok(KernelVerdict::SafeWithPlan {
            worst_primary_cost: worst_c0,
            plan,
        }),
        Ok(None) => {
            // Pass 2 (honest OverBudget vs Unsolvable distinction):
            // Relax ONLY primary cost coord 0 to `u64::MAX` while keeping secondary caps fixed.
            if objective.residual_caps.0[0] == u64::MAX {
                return Ok(KernelVerdict::Unsolvable {
                    reason: UnsolvableReason::NoWinningStrategyWithinHorizon,
                    witness_states: objective.initial_belief.iter(),
                });
            }
            let mut relaxed_cap = objective.residual_caps;
            relaxed_cap.0[0] = u64::MAX;
            match solve_joint_k_with_cap(
                model,
                &init_k,
                &relaxed_cap,
                objective.max_steps,
                &mut expanded,
                objective.max_expanded_states,
            ) {
                Err(count) => Ok(KernelVerdict::SolverBudgetExceeded {
                    expanded: count,
                    limit: objective.max_expanded_states,
                }),
                Ok(Some((min_req, _))) => Ok(KernelVerdict::OverBudget {
                    min_required_primary_cost: min_req,
                    cap: objective.residual_caps.0[0],
                }),
                Ok(None) => Ok(KernelVerdict::Unsolvable {
                    reason: UnsolvableReason::NoWinningStrategyWithinHorizon,
                    witness_states: objective.initial_belief.iter(),
                }),
            }
        }
    }
}

fn solve_joint_k_with_cap<const D: usize>(
    model: &KernelModel<D>,
    init_k: &JointInfoState<D>,
    cap: &ResidualVec<D>,
    max_steps: u16,
    expanded: &mut usize,
    limit: usize,
) -> Result<Option<(u64, StrategyNode)>, usize> {
    let mut memo: BTreeMap<(JointInfoState<D>, u16), JointMemo> = BTreeMap::new();

    fn rec<const D: usize>(
        model: &KernelModel<D>,
        k: JointInfoState<D>,
        cap: &ResidualVec<D>,
        rem_steps: u16,
        memo: &mut BTreeMap<(JointInfoState<D>, u16), JointMemo>,
        expanded: &mut usize,
        limit: usize,
    ) -> Result<JointMemo, usize> {
        if k.all_in_goal(&model.goal) {
            return Ok(JointMemo::Solved {
                worst_c0: k.max_primary_cost(),
                tree: StrategyNode::Done,
            });
        }
        if rem_steps == 0 {
            return Ok(JointMemo::Unsolvable);
        }
        let key = (k.clone(), rem_steps);
        if let Some(cached) = memo.get(&key) {
            return Ok(cached.clone());
        }
        *expanded += 1;
        if *expanded > limit {
            return Err(*expanded);
        }

        let mut best: Option<(u64, StrategyNode)> = None;

        for eff in &model.effects {
            if !k.all_in_pre(&eff.pre) {
                continue;
            }
            let mut by_obs: BTreeMap<ObsId, BTreeMap<StateId, BTreeSet<ResidualVec<D>>>> =
                BTreeMap::new();
            let mut overflow_or_cap_hit = false;

            'outer: for (s, r_vecs) in &k.0 {
                let edges = &eff.transitions[s.0 as usize];
                for &cur_r in r_vecs {
                    for &(obs, dr, ns) in edges {
                        let Some(nr) = cur_r.checked_add(dr) else {
                            overflow_or_cap_hit = true;
                            break 'outer;
                        };
                        if !nr.leq(cap) {
                            overflow_or_cap_hit = true;
                            break 'outer;
                        }
                        by_obs
                            .entry(obs)
                            .or_default()
                            .entry(ns)
                            .or_default()
                            .insert(nr);
                    }
                }
            }
            if overflow_or_cap_hit || by_obs.is_empty() {
                continue;
            }

            // Build normalized successor information states; prune self-loop ONLY on exact `nK == k` (fixes B4!).
            let mut branch_ks: Vec<(ObsId, JointInfoState<D>)> = Vec::with_capacity(by_obs.len());
            let mut stalled = false;
            for (obs, raw_map) in by_obs {
                let nk = JointInfoState::from_raw(raw_map);
                if nk == k {
                    stalled = true;
                    break;
                }
                branch_ks.push((obs, nk));
            }
            if stalled {
                continue;
            }

            let mut worst_c0 = 0u64;
            let mut sub_trees: BTreeMap<ObsId, StrategyNode> = BTreeMap::new();
            let mut all_ok = true;

            for (obs, nk) in branch_ks {
                match rec(model, nk, cap, rem_steps - 1, memo, expanded, limit)? {
                    JointMemo::Solved {
                        worst_c0: sub_w,
                        tree,
                    } => {
                        if sub_w > worst_c0 {
                            worst_c0 = sub_w;
                        }
                        sub_trees.insert(obs, tree);
                    }
                    JointMemo::Unsolvable => {
                        all_ok = false;
                        break;
                    }
                }
            }

            if all_ok {
                let better = match &best {
                    None => true,
                    Some((bc, _)) => worst_c0 < *bc,
                };
                if better {
                    best = Some((
                        worst_c0,
                        StrategyNode::Effect {
                            effect_id: eff.id,
                            branches: sub_trees,
                        },
                    ));
                }
            }
        }

        let res = match best {
            Some((worst_c0, tree)) => JointMemo::Solved { worst_c0, tree },
            None => JointMemo::Unsolvable,
        };
        memo.insert(key, res.clone());
        Ok(res)
    }

    match rec(
        model,
        init_k.clone(),
        cap,
        max_steps,
        &mut memo,
        expanded,
        limit,
    )? {
        JointMemo::Solved { worst_c0, tree } => Ok(Some((worst_c0, tree))),
        JointMemo::Unsolvable => Ok(None),
    }
}

// ============================================================================
// Mode 3: Exact Two-Pass Bellman Static Solver (fixes B6 expected-cost bug!)
// ============================================================================

#[derive(Clone, Eq, PartialEq, Debug)]
pub struct StaticTwoPassResult {
    pub worst_cost: u64,
    pub total_weighted_cost: u128,
    pub total_weight: u128,
}

/// Exact Two-Pass Bellman solver for deterministic static query models (with Pass A atom quotient!):
/// - Pass 1 locks exact minimax worst-case cost `W*` (with `checked_add`).
/// - Pass 2 minimizes exact weighted expected cost in `u128` subject to remaining `w_rem`!
/// - Rejects overlapping non-deterministic queries in Pass 2 (preventing multi-branch overcounting).
///
/// Recovers `(6, 26)` on Codex's 5-world witness where Gate-0's single-pass lex DP returned `(6, 27)`.
pub fn solve_static_two_pass(
    model: &StaticQueryModel,
    initial_belief: &StateSet,
    horizon: u16,
) -> Result<Option<StaticTwoPassResult>, ModelError> {
    let quot = static_observational_atom_quotient(model, initial_belief)?;
    if quot.instant_unsolvable_atom.is_some() {
        return Ok(None);
    }
    let rm = &quot.reduced_model;
    // Expected-cost Pass 2 requires deterministic partitioning (each atom maps to exactly 1 obs per query)
    // so worlds are NEVER overcounted across overlapping observation branches!
    for (qid, _, obs_by_w) in &rm.queries {
        if obs_by_w.iter().any(|s| s.len() != 1) {
            return Err(ModelError::NonDeterministicQueryInExpectedPass {
                query_id: qid.clone(),
            });
        }
    }
    let init_b = StateSet::full(rm.num_worlds);
    let weights = rm
        .weights
        .clone()
        .unwrap_or_else(|| vec![1u64; rm.num_worlds]);
    let mut total_weight: u128 = 0;
    for &w in &weights {
        total_weight = total_weight
            .checked_add(u128::from(w))
            .ok_or_else(|| ModelError::ArithmeticOverflow("total_weight".into()))?;
    }

    fn has_uniform_action(rm: &StaticQueryModel, b: &StateSet) -> bool {
        let mut iter = b.iter().into_iter();
        let Some(first) = iter.next() else {
            return false;
        };
        let mut inter = rm.legal_actions[first.0 as usize].clone();
        for w in iter {
            inter.retain(|a| rm.legal_actions[w.0 as usize].contains(a));
            if inter.is_empty() {
                return false;
            }
        }
        !inter.is_empty()
    }

    fn partition_static(
        rm: &StaticQueryModel,
        qi: usize,
        b: &StateSet,
    ) -> BTreeMap<ObsId, StateSet> {
        let mut parts: BTreeMap<ObsId, StateSet> = BTreeMap::new();
        for w in b.iter() {
            for &obs in &rm.queries[qi].2[w.0 as usize] {
                parts
                    .entry(obs)
                    .or_insert_with(|| StateSet::empty(rm.num_worlds))
                    .insert(w);
            }
        }
        for sub in parts.values_mut() {
            sub.normalize();
        }
        parts
    }

    // Pass 1: exact minimax worst-case cost W*(b, rem)
    let mut w_memo: BTreeMap<(StateSet, u16), Option<u64>> = BTreeMap::new();
    fn worst_rec(
        rm: &StaticQueryModel,
        b: StateSet,
        rem: u16,
        memo: &mut BTreeMap<(StateSet, u16), Option<u64>>,
    ) -> Option<u64> {
        if has_uniform_action(rm, &b) {
            return Some(0);
        }
        if rem == 0 {
            return None;
        }
        let key = (b.clone(), rem);
        if let Some(&cached) = memo.get(&key) {
            return cached;
        }
        let mut best: Option<u64> = None;
        for qi in 0..rm.queries.len() {
            let cost = rm.queries[qi].1;
            let parts = partition_static(rm, qi, &b);
            if parts.values().any(|sub| sub == &b) {
                continue;
            }
            let mut max_sub = 0u64;
            let mut ok = true;
            for sub in parts.into_values() {
                match worst_rec(rm, sub, rem - 1, memo) {
                    Some(sw) => {
                        if sw > max_sub {
                            max_sub = sw;
                        }
                    }
                    None => {
                        ok = false;
                        break;
                    }
                }
            }
            if ok && let Some(cand) = cost.checked_add(max_sub) {
                best = Some(match best {
                    None => cand,
                    Some(prev) => prev.min(cand),
                });
            }
        }
        memo.insert(key, best);
        best
    }

    let Some(w_star) = worst_rec(rm, init_b.clone(), horizon, &mut w_memo) else {
        return Ok(None);
    };

    // Pass 2: exact minimum weighted expected cost in `u128` under remaining worst-case budget `w_rem`!
    let mut e_memo: BTreeMap<(StateSet, u64, u16), Option<u128>> = BTreeMap::new();
    fn exp_rec(
        rm: &StaticQueryModel,
        weights: &[u64],
        b: StateSet,
        w_rem: u64,
        rem: u16,
        memo: &mut BTreeMap<(StateSet, u64, u16), Option<u128>>,
    ) -> Result<Option<u128>, ModelError> {
        if has_uniform_action(rm, &b) {
            return Ok(Some(0));
        }
        if rem == 0 {
            return Ok(None);
        }
        let key = (b.clone(), w_rem, rem);
        if let Some(&cached) = memo.get(&key) {
            return Ok(cached);
        }
        let mut b_weight: u128 = 0;
        for w in b.iter() {
            b_weight = b_weight
                .checked_add(u128::from(weights[w.0 as usize]))
                .ok_or_else(|| ModelError::ArithmeticOverflow("b_weight".into()))?;
        }
        let mut best: Option<u128> = None;
        for qi in 0..rm.queries.len() {
            let cost = rm.queries[qi].1;
            let Some(next_w_rem) = w_rem.checked_sub(cost) else {
                continue;
            };
            let parts = partition_static(rm, qi, &b);
            if parts.values().any(|sub| sub == &b) {
                continue;
            }
            let mut acc = u128::from(cost)
                .checked_mul(b_weight)
                .ok_or_else(|| ModelError::ArithmeticOverflow("cost * b_weight".into()))?;
            let mut ok = true;
            for sub in parts.into_values() {
                match exp_rec(rm, weights, sub, next_w_rem, rem - 1, memo)? {
                    Some(se) => {
                        acc = acc
                            .checked_add(se)
                            .ok_or_else(|| ModelError::ArithmeticOverflow("expected cost sum".into()))?;
                    }
                    None => {
                        ok = false;
                        break;
                    }
                }
            }
            if ok {
                best = Some(match best {
                    None => acc,
                    Some(prev) => prev.min(acc),
                });
            }
        }
        memo.insert(key, best);
        Ok(best)
    }

    let Some(e_star) = exp_rec(rm, &weights, init_b, w_star, horizon, &mut e_memo)? else {
        return Ok(None);
    };

    Ok(Some(StaticTwoPassResult {
        worst_cost: w_star,
        total_weighted_cost: e_star,
        total_weight,
    }))
}
