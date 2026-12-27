//! Unified N1 Max-Plus Residual Envelope Solver, F11 Receiver-Uniform Handoff Solver,
//! Last Safe Exit Gatekeeper (`viable_first_effects`), and Exact Catalog Minimizer.
//!
//! Key mathematical & engineering guarantees:
//! 1. **N1 Max-Plus Envelope + Primary-Cost Shift Normalization**: replaces per-state Pareto
//!    antichains completely (`O(|S| · D)` state representation) and solves `SafeWithPlan` vs
//!    `OverBudget` vs `Unsolvable` in a single pass with strictly `checked_add`.
//! 2. **Arena-Indexed DAG Policy Construction**: memoizes `NodeId` (`u32`) rather than cloning
//!    strategy trees, eliminating the `O(2^H)` policy blowup on diamond observation chains.
//! 3. **F11 Receiver-Uniformity by Construction**: `solve()` rejects models containing
//!    `handoff_boundary` (forcing `solve_handoff_*`), which merges ALL sender histories sharing
//!    `(BoundaryId, ViewId)` (including per-state `steps_used` and residuals) into ONE uniform
//!    receiver sub-DAG in `Policy::receiver_roots`.

use crate::model::{
    BoundaryId, EffectId, KernelModel, KernelVerdict, ModelError, NodeId, Objective, ObsId, Policy,
    PolicyNode, ResidualVec, StateId, UnsolvableReason, ViewId,
};
use crate::verifier::{N3Certificate, verify_policy_n3};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, HashMap};

// ============================================================================
// N1 Max-Plus Residual Envelope (with per-state elapsed steps for F11 merging)
// ============================================================================

/// Compact N1 Max-Plus state-indexed residual + step envelope:
/// sorted by unique `StateId`, each carrying `(steps_used, ResidualVec<D>)`.
///
/// Under rectangular caps `R_max`, explicit horizon `H`, and residual-independent transitions,
/// per-state componentwise maximum over all histories reaching `s` is 100% lossless!
#[derive(Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug)]
pub struct ResidualEnvelope<const D: usize>(pub Vec<(StateId, u16, ResidualVec<D>)>);

impl<const D: usize> ResidualEnvelope<D> {
    pub fn from_initial_belief(states: &[StateId]) -> Self {
        let mut v: Vec<(StateId, u16, ResidualVec<D>)> = states
            .iter()
            .copied()
            .map(|s| (s, 0u16, ResidualVec::zero()))
            .collect();
        v.sort_by_key(|(s, _, _)| *s);
        v.dedup_by_key(|(s, _, _)| *s);
        Self(v)
    }

    pub fn from_merged_map(map: BTreeMap<StateId, (u16, ResidualVec<D>)>) -> Self {
        Self(map.into_iter().map(|(s, (st, r))| (s, st, r)).collect())
    }

    /// Primary-cost shift normalization:
    /// subtracts `shift = min_s D(s)_0` from coordinate 0 ONLY, preserving `steps_used` and
    /// secondary coordinates `1..D` verbatim!
    pub fn normalize_primary_shift(&self) -> (u64, Self) {
        if self.0.is_empty() || D == 0 {
            return (0, self.clone());
        }
        let shift = self.0.iter().map(|(_, _, r)| r.0[0]).min().unwrap_or(0);
        if shift == 0 {
            return (0, self.clone());
        }
        let norm = self
            .0
            .iter()
            .map(|&(s, st, mut r)| {
                r.0[0] -= shift;
                (s, st, r)
            })
            .collect();
        (shift, Self(norm))
    }

    pub fn all_in_goal(&self, model: &KernelModel<D>) -> bool {
        self.0.iter().all(|(s, _, _)| model.goal.contains(*s))
    }

    pub fn all_in_pre(&self, pre: &crate::model::StateSet) -> bool {
        self.0.iter().all(|(s, _, _)| pre.contains(*s))
    }

    pub fn max_primary_cost(&self) -> u64 {
        if D == 0 {
            return 0;
        }
        self.0.iter().map(|(_, _, r)| r.0[0]).max().unwrap_or(0)
    }

    /// True iff `next` (already primary-shift-normalized) has the EXACT same `(StateId, norm_c0, tail)`
    /// as `self` AND `next_steps >= self_steps` for every state -> strictly dominated self-loop!
    fn dominates_self_loop(&self, next: &Self) -> bool {
        if self.0.len() != next.0.len() {
            return false;
        }
        for ((s1, st1, r1), (s2, st2, r2)) in self.0.iter().zip(next.0.iter()) {
            if s1 != s2 || r1 != r2 || st2 < st1 {
                return false;
            }
        }
        true
    }
}

// ============================================================================
// Arena-Indexed DAG Builder (prevents O(2^H) policy tree cloning)
// ============================================================================

struct PolicyArena {
    nodes: Vec<PolicyNode>,
    done_id: Option<NodeId>,
}

impl PolicyArena {
    fn new() -> Self {
        Self {
            nodes: Vec::new(),
            done_id: None,
        }
    }

    fn alloc_done(&mut self) -> NodeId {
        if let Some(id) = self.done_id {
            return id;
        }
        let id = NodeId(self.nodes.len() as u32);
        self.nodes.push(PolicyNode::Done);
        self.done_id = Some(id);
        id
    }

    fn alloc(&mut self, node: PolicyNode) -> NodeId {
        let id = NodeId(self.nodes.len() as u32);
        self.nodes.push(node);
        id
    }

    /// Compact DAG so only nodes reachable from `root` (and `receiver_roots`) are emitted.
    fn compact(
        &self,
        root: NodeId,
        receiver_roots: &BTreeMap<(BoundaryId, ViewId), NodeId>,
    ) -> Policy {
        let mut remap: HashMap<NodeId, NodeId> = HashMap::new();
        let mut new_nodes: Vec<PolicyNode> = Vec::new();

        fn copy_node(
            old_nodes: &[PolicyNode],
            old_id: NodeId,
            remap: &mut HashMap<NodeId, NodeId>,
            new_nodes: &mut Vec<PolicyNode>,
        ) -> NodeId {
            if let Some(&mapped) = remap.get(&old_id) {
                return mapped;
            }
            let copied = match &old_nodes[old_id.0 as usize] {
                PolicyNode::Done => PolicyNode::Done,
                PolicyNode::Effect {
                    effect_id,
                    branches,
                } => {
                    let mut new_br = BTreeMap::new();
                    for (&obs, &child) in branches {
                        let mapped_child = copy_node(old_nodes, child, remap, new_nodes);
                        new_br.insert(obs, mapped_child);
                    }
                    PolicyNode::Effect {
                        effect_id: *effect_id,
                        branches: new_br,
                    }
                }
                PolicyNode::Handoff {
                    effect_id,
                    boundary,
                } => PolicyNode::Handoff {
                    effect_id: *effect_id,
                    boundary: *boundary,
                },
            };
            let new_id = NodeId(new_nodes.len() as u32);
            new_nodes.push(copied);
            remap.insert(old_id, new_id);
            new_id
        }

        let mut new_recv = BTreeMap::new();
        for (&k, &old_r) in receiver_roots {
            let nr = copy_node(&self.nodes, old_r, &mut remap, &mut new_nodes);
            new_recv.insert(k, nr);
        }
        let new_root = copy_node(&self.nodes, root, &mut remap, &mut new_nodes);

        Policy {
            root: new_root,
            nodes: new_nodes,
            receiver_roots: new_recv,
        }
    }
}

// ============================================================================
// Core Unified N1 Shift-Normalized Envelope Solver (Single-Phase / Receiver)
// ============================================================================

#[derive(Copy, Clone, Debug)]
enum EnvMemo {
    Solved { worst_c0: u64, node: NodeId },
    Unsolvable,
}

/// Unified exact N1 Max-Plus envelope solver for single-phase models (no handoff boundaries).
///
/// Refuses models with `handoff_boundary.is_some()` to prevent silent F11 violations
/// (use `solve_handoff_fixed_sender` or `solve_handoff_exact` for handoff models).
pub fn solve<const D: usize>(
    model: &KernelModel<D>,
    objective: &Objective<D>,
) -> Result<KernelVerdict, ModelError> {
    model.validate_with_objective(objective)?;
    for eff in &model.effects {
        if let Some(boundary) = eff.handoff_boundary {
            return Err(ModelError::HandoffRequiresF11Solver {
                effect_id: eff.id,
                boundary,
            });
        }
    }
    if objective.initial_belief.is_subset_of(&model.goal) {
        return Ok(KernelVerdict::SafeDirect {
            assumptions: model.assumptions.clone(),
        });
    }

    let init_env = ResidualEnvelope::from_initial_belief(&objective.initial_belief.iter());
    let mut arena = PolicyArena::new();
    let mut memo: HashMap<ResidualEnvelope<D>, EnvMemo> = HashMap::new();
    let mut expanded: usize = 0;

    match solve_envelope_inner(
        model,
        &init_env,
        &objective.residual_caps,
        objective.max_steps,
        false, // disallow handoff effects
        &mut arena,
        &mut memo,
        &mut expanded,
        objective.max_expanded_states,
    ) {
        Err(count) => Ok(KernelVerdict::SolverBudgetExceeded {
            expanded: count,
            limit: objective.max_expanded_states,
            assumptions: model.assumptions.clone(),
        }),
        Ok(EnvMemo::Unsolvable) => Ok(KernelVerdict::Unsolvable {
            reason: UnsolvableReason::NoWinningStrategyWithinHorizon,
            witness_states: objective.initial_belief.iter(),
            assumptions: model.assumptions.clone(),
        }),
        Ok(EnvMemo::Solved { worst_c0, node }) => {
            if worst_c0 <= objective.residual_caps.0[0] {
                let policy = arena.compact(node, &BTreeMap::new());
                Ok(KernelVerdict::SafeWithPlan {
                    worst_primary_cost: worst_c0,
                    policy,
                    assumptions: model.assumptions.clone(),
                })
            } else {
                Ok(KernelVerdict::OverBudget {
                    min_required_primary_cost: worst_c0,
                    cap: objective.residual_caps.0[0],
                    assumptions: model.assumptions.clone(),
                })
            }
        }
    }
}

/// Core single-pass shift-normalized N1 Max-Plus DP returning `(worst_c0, NodeId)`.
///
/// Strictly enforces all 5 normalization invariants:
/// 1. Secondary caps `cap[1..D]` and horizon `max_steps` are enforced per state at every step.
/// 2. Primary cap `cap[0]` is NEVER used to prune inside DP (checked at root for exact 1-pass OverBudget).
/// 3. Child shift restoration uses `checked_add` (overflow invalidates candidate action).
/// 4. Goal leaves return `max_s env(s)[0]` (NOT 0!).
/// 5. Memo stores `NodeId` (4 bytes), never cloning subtrees!
#[allow(clippy::too_many_arguments)]
fn solve_envelope_inner<const D: usize>(
    model: &KernelModel<D>,
    raw_env: &ResidualEnvelope<D>,
    caps: &ResidualVec<D>,
    max_steps: u16,
    allow_handoff_effects: bool,
    arena: &mut PolicyArena,
    memo: &mut HashMap<ResidualEnvelope<D>, EnvMemo>,
    expanded: &mut usize,
    limit: usize,
) -> Result<EnvMemo, usize> {
    // Check incoming secondary caps & horizon
    for &(_, st, r) in &raw_env.0 {
        if st > max_steps {
            return Ok(EnvMemo::Unsolvable);
        }
        for j in 1..D {
            if r.0[j] > caps.0[j] {
                return Ok(EnvMemo::Unsolvable);
            }
        }
    }

    let (root_shift, norm_env) = raw_env.normalize_primary_shift();

    let res = solve_norm_rec(
        model,
        norm_env,
        caps,
        max_steps,
        allow_handoff_effects,
        arena,
        memo,
        expanded,
        limit,
    )?;

    match res {
        EnvMemo::Unsolvable => Ok(EnvMemo::Unsolvable),
        EnvMemo::Solved { worst_c0, node } => match root_shift.checked_add(worst_c0) {
            Some(total) => Ok(EnvMemo::Solved {
                worst_c0: total,
                node,
            }),
            None => Ok(EnvMemo::Unsolvable),
        },
    }
}

#[allow(clippy::too_many_arguments)]
fn solve_norm_rec<const D: usize>(
    model: &KernelModel<D>,
    env: ResidualEnvelope<D>,
    caps: &ResidualVec<D>,
    max_steps: u16,
    allow_handoff_effects: bool,
    arena: &mut PolicyArena,
    memo: &mut HashMap<ResidualEnvelope<D>, EnvMemo>,
    expanded: &mut usize,
    limit: usize,
) -> Result<EnvMemo, usize> {
    if env.all_in_goal(model) {
        let done = arena.alloc_done();
        return Ok(EnvMemo::Solved {
            worst_c0: env.max_primary_cost(),
            node: done,
        });
    }
    if let Some(&cached) = memo.get(&env) {
        return Ok(cached);
    }
    *expanded += 1;
    if *expanded > limit {
        return Err(*expanded);
    }

    let mut best: Option<(u64, EffectId, BTreeMap<ObsId, NodeId>)> = None;

    for eff in &model.effects {
        if eff.handoff_boundary.is_some() && !allow_handoff_effects {
            continue;
        }
        if !env.all_in_pre(&eff.pre) {
            continue;
        }

        // Sparse Max-Plus update grouped by observation `ObsId`
        let mut by_obs: BTreeMap<ObsId, BTreeMap<StateId, (u16, ResidualVec<D>)>> =
            BTreeMap::new();
        let mut infeasible = false;

        'step: for &(s, cur_st, cur_r) in &env.0 {
            let Some(next_st) = cur_st.checked_add(1) else {
                infeasible = true;
                break 'step;
            };
            if next_st > max_steps {
                infeasible = true;
                break 'step;
            }
            let edges = &eff.transitions[s.0 as usize];
            if edges.is_empty() {
                infeasible = true;
                break 'step;
            }
            for &(obs, dr, ns) in edges {
                let Some(nr) = cur_r.checked_add(dr) else {
                    infeasible = true;
                    break 'step;
                };
                for j in 1..D {
                    if nr.0[j] > caps.0[j] {
                        infeasible = true;
                        break 'step;
                    }
                }
                let map = by_obs.entry(obs).or_default();
                map.entry(ns)
                    .and_modify(|(old_st, old_r)| {
                        if next_st > *old_st {
                            *old_st = next_st;
                        }
                        *old_r = old_r.max_componentwise(nr);
                    })
                    .or_insert((next_st, nr));
            }
        }

        if infeasible || by_obs.is_empty() {
            continue;
        }

        let mut worst_c0: u64 = 0;
        let mut branches: BTreeMap<ObsId, NodeId> = BTreeMap::new();
        let mut all_ok = true;

        for (obs, state_map) in by_obs {
            let child_raw = ResidualEnvelope::from_merged_map(state_map);
            let (child_shift, child_norm) = child_raw.normalize_primary_shift();
            if env.dominates_self_loop(&child_norm) {
                all_ok = false;
                break;
            }
            match solve_norm_rec(
                model,
                child_norm,
                caps,
                max_steps,
                allow_handoff_effects,
                arena,
                memo,
                expanded,
                limit,
            )? {
                EnvMemo::Solved {
                    worst_c0: sub_w,
                    node: sub_node,
                } => match child_shift.checked_add(sub_w) {
                    Some(total) => {
                        if total > worst_c0 {
                            worst_c0 = total;
                        }
                        branches.insert(obs, sub_node);
                    }
                    None => {
                        all_ok = false;
                        break;
                    }
                },
                EnvMemo::Unsolvable => {
                    all_ok = false;
                    break;
                }
            }
        }

        if all_ok {
            let better = match &best {
                None => true,
                Some((bc, _, _)) => worst_c0 < *bc,
            };
            if better {
                best = Some((worst_c0, eff.id, branches));
            }
        }
    }

    let result = match best {
        Some((worst_c0, effect_id, branches)) => {
            let node = arena.alloc(PolicyNode::Effect {
                effect_id,
                branches,
            });
            EnvMemo::Solved { worst_c0, node }
        }
        None => EnvMemo::Unsolvable,
    };

    memo.insert(env, result);
    Ok(result)
}

// ============================================================================
// F11-Exact Handoff Solver (Frontier Merging + Uniform Receiver Synthesis)
// ============================================================================

/// Evaluate a fixed sender policy (whose leaves are `Done` or `Handoff { effect_id, boundary }`),
/// merge ALL concrete sender histories sharing `(BoundaryId, ViewId)` into ONE N1 Max-Plus envelope
/// (preserving per-state `steps_used` AND residuals!), and synthesize ONE uniform receiver DAG
/// per `(BoundaryId, ViewId)`.
pub fn solve_handoff_fixed_sender<const D: usize>(
    model: &KernelModel<D>,
    objective: &Objective<D>,
    sender_policy: &Policy,
) -> Result<KernelVerdict, ModelError> {
    model.validate_with_objective(objective)?;

    let eff_map: BTreeMap<EffectId, usize> = model
        .effects
        .iter()
        .enumerate()
        .map(|(i, e)| (e.id, i))
        .collect();

    // Step 1: Push initial belief through `sender_policy` to collect:
    // - `sender_done_worst_c0`: worst primary cost of histories finishing in `Done` before handoff
    // - `frontiers[(boundary, view)]`: merged N1 envelope `(state -> (max_steps_used, max_res))`
    //   across ALL sender histories hitting `(boundary, view)`!
    let mut frontiers: BTreeMap<(BoundaryId, ViewId), BTreeMap<StateId, (u16, ResidualVec<D>)>> =
        BTreeMap::new();
    let mut sender_done_worst_c0: u64 = 0;

    let mut stack: Vec<(StateId, u16, ResidualVec<D>, NodeId)> = objective
        .initial_belief
        .iter()
        .into_iter()
        .map(|s| (s, 0u16, ResidualVec::zero(), sender_policy.root))
        .collect();

    while let Some((s, steps, cur_r, nid)) = stack.pop() {
        let Some(node) = sender_policy.node(nid) else {
            return Ok(KernelVerdict::Unsolvable {
                reason: UnsolvableReason::HandoffReceiverUniformityInfeasible,
                witness_states: vec![s],
                assumptions: model.assumptions.clone(),
            });
        };
        if steps > objective.max_steps {
            return Ok(KernelVerdict::Unsolvable {
                reason: UnsolvableReason::NoWinningStrategyWithinHorizon,
                witness_states: vec![s],
                assumptions: model.assumptions.clone(),
            });
        }
        for j in 1..D {
            if cur_r.0[j] > objective.residual_caps.0[j] {
                return Ok(KernelVerdict::Unsolvable {
                    reason: UnsolvableReason::SecondaryResidualCapInfeasible,
                    witness_states: vec![s],
                    assumptions: model.assumptions.clone(),
                });
            }
        }

        match node {
            PolicyNode::Done => {
                if !model.goal.contains(s) {
                    return Ok(KernelVerdict::Unsolvable {
                        reason: UnsolvableReason::NoWinningStrategyWithinHorizon,
                        witness_states: vec![s],
                        assumptions: model.assumptions.clone(),
                    });
                }
                sender_done_worst_c0 = sender_done_worst_c0.max(cur_r.primary());
            }
            PolicyNode::Effect {
                effect_id,
                branches,
            } => {
                let Some(&eidx) = eff_map.get(effect_id) else {
                    return Ok(KernelVerdict::Unsolvable {
                        reason: UnsolvableReason::NoWinningStrategyWithinHorizon,
                        witness_states: vec![s],
                        assumptions: model.assumptions.clone(),
                    });
                };
                let eff = &model.effects[eidx];
                if eff.handoff_boundary.is_some() || !eff.pre.contains(s) {
                    return Ok(KernelVerdict::Unsolvable {
                        reason: UnsolvableReason::HandoffReceiverUniformityInfeasible,
                        witness_states: vec![s],
                        assumptions: model.assumptions.clone(),
                    });
                }
                let Some(next_steps) = steps.checked_add(1) else {
                    return Ok(KernelVerdict::Unsolvable {
                        reason: UnsolvableReason::NoWinningStrategyWithinHorizon,
                        witness_states: vec![s],
                        assumptions: model.assumptions.clone(),
                    });
                };
                if next_steps > objective.max_steps {
                    return Ok(KernelVerdict::Unsolvable {
                        reason: UnsolvableReason::NoWinningStrategyWithinHorizon,
                        witness_states: vec![s],
                        assumptions: model.assumptions.clone(),
                    });
                }
                for &(obs, dr, ns) in &eff.transitions[s.0 as usize] {
                    let Some(&child) = branches.get(&obs) else {
                        return Ok(KernelVerdict::Unsolvable {
                            reason: UnsolvableReason::NoWinningStrategyWithinHorizon,
                            witness_states: vec![s],
                            assumptions: model.assumptions.clone(),
                        });
                    };
                    let Some(nr) = cur_r.checked_add(dr) else {
                        return Ok(KernelVerdict::Unsolvable {
                            reason: UnsolvableReason::NoWinningStrategyWithinHorizon,
                            witness_states: vec![s],
                            assumptions: model.assumptions.clone(),
                        });
                    };
                    stack.push((ns, next_steps, nr, child));
                }
            }
            PolicyNode::Handoff {
                effect_id,
                boundary,
            } => {
                let Some(&eidx) = eff_map.get(effect_id) else {
                    return Ok(KernelVerdict::Unsolvable {
                        reason: UnsolvableReason::HandoffReceiverUniformityInfeasible,
                        witness_states: vec![s],
                        assumptions: model.assumptions.clone(),
                    });
                };
                let eff = &model.effects[eidx];
                if eff.handoff_boundary != Some(*boundary) || !eff.pre.contains(s) {
                    return Ok(KernelVerdict::Unsolvable {
                        reason: UnsolvableReason::HandoffReceiverUniformityInfeasible,
                        witness_states: vec![s],
                        assumptions: model.assumptions.clone(),
                    });
                }
                let Some(next_steps) = steps.checked_add(1) else {
                    return Ok(KernelVerdict::Unsolvable {
                        reason: UnsolvableReason::NoWinningStrategyWithinHorizon,
                        witness_states: vec![s],
                        assumptions: model.assumptions.clone(),
                    });
                };
                if next_steps > objective.max_steps {
                    return Ok(KernelVerdict::Unsolvable {
                        reason: UnsolvableReason::NoWinningStrategyWithinHorizon,
                        witness_states: vec![s],
                        assumptions: model.assumptions.clone(),
                    });
                }
                for &(obs, dr, ns) in &eff.transitions[s.0 as usize] {
                    let Some(nr) = cur_r.checked_add(dr) else {
                        return Ok(KernelVerdict::Unsolvable {
                            reason: UnsolvableReason::NoWinningStrategyWithinHorizon,
                            witness_states: vec![s],
                            assumptions: model.assumptions.clone(),
                        });
                    };
                    for j in 1..D {
                        if nr.0[j] > objective.residual_caps.0[j] {
                            return Ok(KernelVerdict::Unsolvable {
                                reason: UnsolvableReason::SecondaryResidualCapInfeasible,
                                witness_states: vec![ns],
                                assumptions: model.assumptions.clone(),
                            });
                        }
                    }
                    let view = ViewId(obs.0);
                    let entry = frontiers.entry((*boundary, view)).or_default();
                    entry
                        .entry(ns)
                        .and_modify(|(old_st, old_r)| {
                            if next_steps > *old_st {
                                *old_st = next_steps;
                            }
                            *old_r = old_r.max_componentwise(nr);
                        })
                        .or_insert((next_steps, nr));
                }
            }
        }
    }

    // Step 2: Solve ONE uniform receiver continuation per merged `(BoundaryId, ViewId)` frontier!
    let mut arena = PolicyArena::new();
    // Copy sender policy nodes into arena first so sender `NodeId`s stay valid.
    for node in &sender_policy.nodes {
        arena.alloc(node.clone());
    }
    let mut memo: HashMap<ResidualEnvelope<D>, EnvMemo> = HashMap::new();
    let mut expanded: usize = 0;
    let mut receiver_roots: BTreeMap<(BoundaryId, ViewId), NodeId> = BTreeMap::new();
    let mut overall_worst_c0 = sender_done_worst_c0;

    for ((boundary, view), merged_map) in frontiers {
        let merged_env = ResidualEnvelope::from_merged_map(merged_map);
        match solve_envelope_inner(
            model,
            &merged_env,
            &objective.residual_caps,
            objective.max_steps,
            false, // single-stage receiver uses non-handoff effects
            &mut arena,
            &mut memo,
            &mut expanded,
            objective.max_expanded_states,
        ) {
            Err(count) => {
                return Ok(KernelVerdict::SolverBudgetExceeded {
                    expanded: count,
                    limit: objective.max_expanded_states,
                    assumptions: model.assumptions.clone(),
                });
            }
            Ok(EnvMemo::Unsolvable) => {
                let witness = merged_env.0.iter().map(|(s, _, _)| *s).collect();
                return Ok(KernelVerdict::Unsolvable {
                    reason: UnsolvableReason::HandoffReceiverUniformityInfeasible,
                    witness_states: witness,
                    assumptions: model.assumptions.clone(),
                });
            }
            Ok(EnvMemo::Solved { worst_c0, node }) => {
                overall_worst_c0 = overall_worst_c0.max(worst_c0);
                receiver_roots.insert((boundary, view), node);
            }
        }
    }

    if overall_worst_c0 <= objective.residual_caps.0[0] {
        let policy = arena.compact(sender_policy.root, &receiver_roots);
        Ok(KernelVerdict::SafeWithPlan {
            worst_primary_cost: overall_worst_c0,
            policy,
            assumptions: model.assumptions.clone(),
        })
    } else {
        Ok(KernelVerdict::OverBudget {
            min_required_primary_cost: overall_worst_c0,
            cap: objective.residual_caps.0[0],
            assumptions: model.assumptions.clone(),
        })
    }
}

/// Configuration for exact bounded sender-policy search under F11 Receiver-Uniformity.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub struct HandoffSearchConfig {
    /// Max number of sender steps before `Done` or `Handoff` (including the `Handoff` step).
    pub max_sender_steps: u16,
    /// Hard upper limit on distinct candidate sender policies evaluated.
    pub max_sender_policies: usize,
}

impl Default for HandoffSearchConfig {
    fn default() -> Self {
        Self {
            max_sender_steps: 3,
            max_sender_policies: 256,
        }
    }
}

/// Exact bounded F11 handoff synthesizer: enumerates valid sender policies up to `cfg`,
/// enforces F11 frontier merging on every candidate, and returns the exact minimum worst-case
/// primary cost F11-uniform `Policy` (or `OverBudget` / `Unsolvable` / `SolverBudgetExceeded`).
pub fn solve_handoff_exact<const D: usize>(
    model: &KernelModel<D>,
    objective: &Objective<D>,
    cfg: HandoffSearchConfig,
) -> Result<KernelVerdict, ModelError> {
    model.validate_with_objective(objective)?;
    if !model.has_handoff_boundaries() {
        return solve(model, objective);
    }
    if objective.initial_belief.is_subset_of(&model.goal) {
        return Ok(KernelVerdict::SafeDirect {
            assumptions: model.assumptions.clone(),
        });
    }

    // P0-3 monotonicity: also evaluate pure non-handoff strategies over full `objective.max_steps`
    // so enabling an optional handoff effect can NEVER shrink the existing non-handoff strategy space!
    let mut best_win: Option<(u64, Policy)> = None;
    let mut best_over: Option<u64> = None;
    let mut any_budget_hit = false;

    {
        let init_env = ResidualEnvelope::from_initial_belief(&objective.initial_belief.iter());
        let mut arena = PolicyArena::new();
        let mut memo: HashMap<ResidualEnvelope<D>, EnvMemo> = HashMap::new();
        let mut expanded = 0usize;
        match solve_envelope_inner(
            model,
            &init_env,
            &objective.residual_caps,
            objective.max_steps,
            false,
            &mut arena,
            &mut memo,
            &mut expanded,
            objective.max_expanded_states,
        ) {
            Err(_) => any_budget_hit = true,
            Ok(EnvMemo::Unsolvable) => {}
            Ok(EnvMemo::Solved { worst_c0, node }) => {
                if worst_c0 <= objective.residual_caps.0[0] {
                    best_win = Some((worst_c0, arena.compact(node, &BTreeMap::new())));
                } else {
                    best_over = Some(worst_c0);
                }
            }
        }
    }

    let sender_limit = cfg.max_sender_steps.min(objective.max_steps);
    let mut candidates: Vec<Policy> = Vec::new();
    let mut truncated = false;

    enumerate_sender_policies(
        model,
        &objective.initial_belief,
        sender_limit,
        cfg.max_sender_policies,
        &mut candidates,
        &mut truncated,
    );

    for cand in &candidates {
        match solve_handoff_fixed_sender(model, objective, cand)? {
            KernelVerdict::SafeDirect { .. } => {
                return Ok(KernelVerdict::SafeDirect {
                    assumptions: model.assumptions.clone(),
                });
            }
            KernelVerdict::SafeWithPlan {
                worst_primary_cost,
                policy,
                ..
            } => {
                if best_win
                    .as_ref()
                    .is_none_or(|(bc, _)| worst_primary_cost < *bc)
                {
                    best_win = Some((worst_primary_cost, policy));
                }
            }
            KernelVerdict::OverBudget {
                min_required_primary_cost,
                ..
            } => {
                best_over = Some(
                    best_over.map_or(min_required_primary_cost, |p| {
                        p.min(min_required_primary_cost)
                    }),
                );
            }
            KernelVerdict::SolverBudgetExceeded { .. } => {
                any_budget_hit = true;
            }
            KernelVerdict::Unsolvable { .. } => {}
        }
    }

    // P0-2: Never claim optimal `SafeWithPlan` when search was truncated or hit budget!
    if truncated || any_budget_hit {
        Ok(KernelVerdict::SolverBudgetExceeded {
            expanded: candidates.len(),
            limit: cfg.max_sender_policies,
            assumptions: model.assumptions.clone(),
        })
    } else if let Some((worst_primary_cost, policy)) = best_win {
        Ok(KernelVerdict::SafeWithPlan {
            worst_primary_cost,
            policy,
            assumptions: model.assumptions.clone(),
        })
    } else if let Some(min_req) = best_over {
        Ok(KernelVerdict::OverBudget {
            min_required_primary_cost: min_req,
            cap: objective.residual_caps.0[0],
            assumptions: model.assumptions.clone(),
        })
    } else {
        Ok(KernelVerdict::Unsolvable {
            reason: UnsolvableReason::HandoffReceiverUniformityInfeasible,
            witness_states: objective.initial_belief.iter(),
            assumptions: model.assumptions.clone(),
        })
    }
}

fn enumerate_sender_policies<const D: usize>(
    model: &KernelModel<D>,
    belief: &crate::model::StateSet,
    rem_steps: u16,
    max_policies: usize,
    out: &mut Vec<Policy>,
    truncated: &mut bool,
) {
    // Bound recursive work even when subtrees yield zero policies (fixes Regression #2).
    let max_work = max_policies.saturating_mul(64).max(1024);
    let mut work: usize = 0;

    fn try_push(results: &mut Vec<Policy>, pol: Policy, max_policies: usize, truncated: &mut bool) -> bool {
        // Fixes Regression #1: set truncated ONLY when an extra candidate would EXCEED max_policies!
        if results.len() >= max_policies {
            *truncated = true;
            return false;
        }
        results.push(pol);
        true
    }

    fn generate_sender_trees<const D: usize>(
        model: &KernelModel<D>,
        belief: &crate::model::StateSet,
        rem_steps: u16,
        max_policies: usize,
        work: &mut usize,
        max_work: usize,
        truncated: &mut bool,
    ) -> Vec<Policy> {
        *work += 1;
        if *work > max_work {
            *truncated = true;
            return Vec::new();
        }
        let mut results: Vec<Policy> = Vec::new();
        if belief.is_subset_of(&model.goal)
            && !try_push(&mut results, Policy::done(), max_policies, truncated)
        {
            return results;
        }
        if rem_steps == 0 {
            return results;
        }

        let states = belief.iter();
        for eff in &model.effects {
            if !belief.is_subset_of(&eff.pre) {
                continue;
            }
            if let Some(boundary) = eff.handoff_boundary {
                if !try_push(
                    &mut results,
                    Policy {
                        root: NodeId(0),
                        nodes: vec![PolicyNode::Handoff {
                            effect_id: eff.id,
                            boundary,
                        }],
                        receiver_roots: BTreeMap::new(),
                    },
                    max_policies,
                    truncated,
                ) {
                    return results;
                }
                continue;
            }

            // Non-handoff sender effect: partition belief by observation.
            let mut by_obs: BTreeMap<ObsId, crate::model::StateSet> = BTreeMap::new();
            for &s in &states {
                for &(obs, _, ns) in &eff.transitions[s.0 as usize] {
                    by_obs
                        .entry(obs)
                        .or_insert_with(|| crate::model::StateSet::empty(model.num_states))
                        .insert(ns);
                }
            }
            if by_obs.is_empty() {
                continue;
            }
            // Note (P0-1): Do NOT prune single-observation belief-preserving transitions here!
            // Hidden-cost permutations (like F5 free swap) preserve the physical belief set while
            // strictly lowering minimax cost. Horizon `rem_steps` and `max_work` bound exploration.

            let mut obs_choices: Vec<(ObsId, Vec<Policy>)> = Vec::with_capacity(by_obs.len());
            let mut all_nonempty = true;
            for (obs, mut next_b) in by_obs {
                next_b.normalize();
                let sub = generate_sender_trees(
                    model,
                    &next_b,
                    rem_steps - 1,
                    max_policies,
                    work,
                    max_work,
                    truncated,
                );
                if *truncated {
                    return results;
                }
                if sub.is_empty() {
                    all_nonempty = false;
                    break;
                }
                obs_choices.push((obs, sub));
            }
            if !all_nonempty {
                continue;
            }

            // Cartesian product over observation sub-policies, capped strictly at `max_policies`.
            let remaining_cap = max_policies.saturating_sub(results.len());
            let mut combos: Vec<Vec<(ObsId, Policy)>> = vec![Vec::new()];
            for (obs, sub_list) in obs_choices {
                let mut next_combos = Vec::new();
                'outer: for base in &combos {
                    for sub in &sub_list {
                        if next_combos.len() >= remaining_cap {
                            *truncated = true;
                            break 'outer;
                        }
                        let mut c = base.clone();
                        c.push((obs, sub.clone()));
                        next_combos.push(c);
                    }
                }
                combos = next_combos;
                if combos.is_empty() || *truncated {
                    break;
                }
            }

            for combo in combos {
                let mut nodes: Vec<PolicyNode> = Vec::new();
                let mut branches: BTreeMap<ObsId, NodeId> = BTreeMap::new();
                for (obs, sub_pol) in combo {
                    let offset = nodes.len() as u32;
                    for n in sub_pol.nodes {
                        let shifted = match n {
                            PolicyNode::Done => PolicyNode::Done,
                            PolicyNode::Handoff {
                                effect_id,
                                boundary,
                            } => PolicyNode::Handoff {
                                effect_id,
                                boundary,
                            },
                            PolicyNode::Effect {
                                effect_id,
                                branches: br,
                            } => PolicyNode::Effect {
                                effect_id,
                                branches: br
                                    .into_iter()
                                    .map(|(o, id)| (o, NodeId(id.0 + offset)))
                                    .collect(),
                            },
                        };
                        nodes.push(shifted);
                    }
                    branches.insert(obs, NodeId(sub_pol.root.0 + offset));
                }
                let root = NodeId(nodes.len() as u32);
                nodes.push(PolicyNode::Effect {
                    effect_id: eff.id,
                    branches,
                });
                if !try_push(
                    &mut results,
                    Policy {
                        root,
                        nodes,
                        receiver_roots: BTreeMap::new(),
                    },
                    max_policies,
                    truncated,
                ) {
                    return results;
                }
            }
        }
        results
    }

    let generated = generate_sender_trees(
        model,
        belief,
        rem_steps,
        max_policies,
        &mut work,
        max_work,
        truncated,
    );
    out.extend(generated);
}

// ============================================================================
// Last Safe Exit / High-Risk Gatekeeper (`viable_first_effects`)
// ============================================================================

#[derive(Clone, Eq, PartialEq, Debug, Serialize, Deserialize)]
pub enum EffectViability {
    /// Taking this action preserves at least one winning continuation within `(R_max, H)`.
    Safe { worst_primary_cost: u64 },
    /// Universal guard does not hold on `initial_belief`.
    GuardViolated,
    /// Recoverable within secondary caps & horizon, but exceeds `cap[0]`.
    OverBudget {
        min_required_primary_cost: u64,
        cap: u64,
    },
    /// Guard holds right now, yet taking this action destroys EVERY winning continuation!
    LastSafeExitViolation,
    /// Solver expansion budget exhausted (fail closed).
    SolverBudgetExceeded,
}

#[derive(Clone, Eq, PartialEq, Debug, Serialize, Deserialize)]
pub struct EffectGateReport {
    pub effect_id: EffectId,
    pub label: String,
    pub is_handoff: bool,
    pub viability: EffectViability,
}

/// Evaluate EVERY effect in `model.effects` as a candidate first action from `objective.initial_belief`
/// (Last Safe Exit / High-Risk Gatekeeper).
pub fn viable_first_effects<const D: usize>(
    model: &KernelModel<D>,
    objective: &Objective<D>,
    handoff_cfg: HandoffSearchConfig,
) -> Result<Vec<EffectGateReport>, ModelError> {
    model.validate_with_objective(objective)?;
    let init_states = objective.initial_belief.iter();
    let has_handoff = model.has_handoff_boundaries();
    let mut reports = Vec::with_capacity(model.effects.len());

    for eff in &model.effects {
        if !objective.initial_belief.is_subset_of(&eff.pre) {
            reports.push(EffectGateReport {
                effect_id: eff.id,
                label: eff.label.clone(),
                is_handoff: eff.handoff_boundary.is_some(),
                viability: EffectViability::GuardViolated,
            });
            continue;
        }
        if objective.max_steps == 0 {
            reports.push(EffectGateReport {
                effect_id: eff.id,
                label: eff.label.clone(),
                is_handoff: eff.handoff_boundary.is_some(),
                viability: EffectViability::LastSafeExitViolation,
            });
            continue;
        }

        // Direct handoff first action -> exact F11 frontier merge!
        if let Some(boundary) = eff.handoff_boundary {
            let sender = Policy {
                root: NodeId(0),
                nodes: vec![PolicyNode::Handoff {
                    effect_id: eff.id,
                    boundary,
                }],
                receiver_roots: BTreeMap::new(),
            };
            let viability = match solve_handoff_fixed_sender(model, objective, &sender)? {
                KernelVerdict::SafeDirect { .. } => EffectViability::Safe {
                    worst_primary_cost: 0,
                },
                KernelVerdict::SafeWithPlan {
                    worst_primary_cost, ..
                } => EffectViability::Safe { worst_primary_cost },
                KernelVerdict::OverBudget {
                    min_required_primary_cost,
                    cap,
                    ..
                } => EffectViability::OverBudget {
                    min_required_primary_cost,
                    cap,
                },
                KernelVerdict::SolverBudgetExceeded { .. } => EffectViability::SolverBudgetExceeded,
                KernelVerdict::Unsolvable { .. } => EffectViability::LastSafeExitViolation,
            };
            reports.push(EffectGateReport {
                effect_id: eff.id,
                label: eff.label.clone(),
                is_handoff: true,
                viability,
            });
            continue;
        }

        // Non-handoff first action: step 1 step and evaluate all observation branches.
        if !has_handoff {
            let mut by_obs: BTreeMap<ObsId, BTreeMap<StateId, (u16, ResidualVec<D>)>> =
                BTreeMap::new();
            let mut step_bad = false;
            'outer: for &s in &init_states {
                for &(obs, dr, ns) in &eff.transitions[s.0 as usize] {
                    for j in 1..D {
                        if dr.0[j] > objective.residual_caps.0[j] {
                            step_bad = true;
                            break 'outer;
                        }
                    }
                    let m = by_obs.entry(obs).or_default();
                    m.entry(ns)
                        .and_modify(|(st, r)| {
                            *st = (*st).max(1);
                            *r = r.max_componentwise(dr);
                        })
                        .or_insert((1, dr));
                }
            }
            if step_bad || by_obs.is_empty() {
                reports.push(EffectGateReport {
                    effect_id: eff.id,
                    label: eff.label.clone(),
                    is_handoff: false,
                    viability: EffectViability::LastSafeExitViolation,
                });
                continue;
            }
            let mut arena = PolicyArena::new();
            let mut memo: HashMap<ResidualEnvelope<D>, EnvMemo> = HashMap::new();
            let mut expanded = 0usize;
            let mut worst_c0 = 0u64;
            let mut viability: Option<EffectViability> = None;

            for (_obs, state_map) in by_obs {
                let env = ResidualEnvelope::from_merged_map(state_map);
                match solve_envelope_inner(
                    model,
                    &env,
                    &objective.residual_caps,
                    objective.max_steps,
                    false,
                    &mut arena,
                    &mut memo,
                    &mut expanded,
                    objective.max_expanded_states,
                ) {
                    Err(_) => {
                        viability = Some(EffectViability::SolverBudgetExceeded);
                        break;
                    }
                    Ok(EnvMemo::Unsolvable) => {
                        viability = Some(EffectViability::LastSafeExitViolation);
                        break;
                    }
                    Ok(EnvMemo::Solved { worst_c0: w, .. }) => {
                        worst_c0 = worst_c0.max(w);
                    }
                }
            }
            let final_v = viability.unwrap_or_else(|| {
                if worst_c0 <= objective.residual_caps.0[0] {
                    EffectViability::Safe {
                        worst_primary_cost: worst_c0,
                    }
                } else {
                    EffectViability::OverBudget {
                        min_required_primary_cost: worst_c0,
                        cap: objective.residual_caps.0[0],
                    }
                }
            });
            reports.push(EffectGateReport {
                effect_id: eff.id,
                label: eff.label.clone(),
                is_handoff: false,
                viability: final_v,
            });
        } else {
            // Model has downstream handoff boundaries: filter sender policies starting with `eff.id`!
            let sender_limit = handoff_cfg.max_sender_steps.min(objective.max_steps);
            let mut all_cands = Vec::new();
            let mut truncated = false;
            enumerate_sender_policies(
                model,
                &objective.initial_belief,
                sender_limit,
                handoff_cfg.max_sender_policies,
                &mut all_cands,
                &mut truncated,
            );
            let mut best_win: Option<u64> = None;
            let mut best_over: Option<u64> = None;
            let mut any_budget = false;
            for cand in &all_cands {
                let starts_with_eff = matches!(
                    cand.node(cand.root),
                    Some(PolicyNode::Effect { effect_id, .. }) if *effect_id == eff.id
                );
                if !starts_with_eff {
                    continue;
                }
                match solve_handoff_fixed_sender(model, objective, cand)? {
                    KernelVerdict::SafeDirect { .. } => {
                        best_win = Some(0);
                    }
                    KernelVerdict::SafeWithPlan {
                        worst_primary_cost, ..
                    } => {
                        best_win = Some(
                            best_win.map_or(worst_primary_cost, |p| p.min(worst_primary_cost)),
                        );
                    }
                    KernelVerdict::OverBudget {
                        min_required_primary_cost,
                        ..
                    } => {
                        best_over = Some(best_over.map_or(min_required_primary_cost, |p| {
                            p.min(min_required_primary_cost)
                        }));
                    }
                    KernelVerdict::SolverBudgetExceeded { .. } => {
                        any_budget = true;
                    }
                    KernelVerdict::Unsolvable { .. } => {}
                }
            }
            // P0-2: Never claim Safe when candidate enumeration or receiver solve hit budget!
            let final_v = if truncated || any_budget {
                EffectViability::SolverBudgetExceeded
            } else if let Some(w) = best_win {
                EffectViability::Safe {
                    worst_primary_cost: w,
                }
            } else if let Some(min_req) = best_over {
                EffectViability::OverBudget {
                    min_required_primary_cost: min_req,
                    cap: objective.residual_caps.0[0],
                }
            } else {
                EffectViability::LastSafeExitViolation
            };
            reports.push(EffectGateReport {
                effect_id: eff.id,
                label: eff.label.clone(),
                is_handoff: false,
                viability: final_v,
            });
        }
    }

    Ok(reports)
}

// ============================================================================
// Pure-Rust Exact Minimal Sufficient Handoff Catalog Minimizer (Small Catalogs)
// ============================================================================

#[derive(Clone, Eq, PartialEq, Debug, Serialize, Deserialize)]
pub struct TransferCatalogItem {
    pub id: String,
    pub cost: u64,
    pub description: String,
}

#[derive(Clone, Eq, PartialEq, Debug, Serialize, Deserialize)]
pub struct MinimalHandoffResult<const D: usize> {
    pub chosen_indices: Vec<usize>,
    pub chosen_ids: Vec<String>,
    pub total_catalog_cost: u64,
    pub worst_recovery_cost: u64,
    pub policy: Policy,
    pub certificate: N3Certificate<D>,
    /// Number of strictly cheaper or equal-cost subsets refuted before finding the global minimum.
    pub subsets_refuted: usize,
}

/// Honest 3-way outcome of native exact catalog minimization (never conflates budget exhaustion with infeasibility!).
#[derive(Clone, Eq, PartialEq, Debug, Serialize, Deserialize)]
pub enum MinimizeOutcome<const D: usize> {
    Optimal(MinimalHandoffResult<D>),
    ProvenInfeasible { subsets_refuted: usize },
    BudgetExceeded { subsets_checked: usize },
}

/// Exact native Rust minimal sufficient handoff search over a small catalog (`items.len() <= 16`).
/// Evaluates subsets in non-decreasing total catalog cost order; the first verified F11-uniform
/// solution is provably globally optimal (Sufficiency + Necessity + Executability).
/// Callers return `Result<KernelModel<D>, E>` so compilation errors propagate honestly (never swallowed!).
pub fn minimize_handoff_catalog<const D: usize, E, F>(
    items: &[TransferCatalogItem],
    objective: &Objective<D>,
    handoff_cfg: HandoffSearchConfig,
    mut build_model: F,
) -> Result<MinimizeOutcome<D>, E>
where
    E: From<ModelError>,
    F: FnMut(&[bool]) -> Result<KernelModel<D>, E>,
{
    let n = items.len();
    if n > 16 {
        return Err(ModelError::ArithmeticOverflow(format!(
            "native catalog minimizer supports at most 16 items (got {n}); use offline PySAT RC2"
        ))
        .into());
    }
    let total_masks = 1usize << n;
    let mut ordered: Vec<(u64, usize, usize)> = Vec::with_capacity(total_masks);
    for mask in 0..total_masks {
        let mut cost = 0u64;
        for (i, item) in items.iter().enumerate() {
            if (mask & (1 << i)) != 0 {
                cost = cost
                    .checked_add(item.cost)
                    .ok_or_else(|| ModelError::ArithmeticOverflow("catalog subset cost".into()))?;
            }
        }
        ordered.push((cost, mask.count_ones() as usize, mask));
    }
    ordered.sort();

    let mut refuted = 0usize;
    let mut selection = vec![false; n];

    for (cat_cost, _pop, mask) in ordered {
        for (i, slot) in selection.iter_mut().enumerate() {
            *slot = (mask & (1 << i)) != 0;
        }
        let model = build_model(&selection)?;
        let verdict = solve_handoff_exact(&model, objective, handoff_cfg)?;
        match verdict {
            KernelVerdict::SafeDirect { .. } => {
                let policy = Policy::done();
                let cert = verify_policy_n3(&model, objective, &policy, Some(0))
                    .map_err(|e| ModelError::ArithmeticOverflow(format!("N3 internal: {e}")))?;
                let chosen_indices: Vec<usize> = (0..n).filter(|&i| selection[i]).collect();
                let chosen_ids = chosen_indices
                    .iter()
                    .map(|&i| items[i].id.clone())
                    .collect();
                return Ok(MinimizeOutcome::Optimal(MinimalHandoffResult {
                    chosen_indices,
                    chosen_ids,
                    total_catalog_cost: cat_cost,
                    worst_recovery_cost: 0,
                    policy,
                    certificate: cert,
                    subsets_refuted: refuted,
                }));
            }
            KernelVerdict::SafeWithPlan {
                worst_primary_cost,
                policy,
                ..
            } => {
                let cert =
                    verify_policy_n3(&model, objective, &policy, Some(worst_primary_cost))
                        .map_err(|e| ModelError::ArithmeticOverflow(format!("N3 internal: {e}")))?;
                let chosen_indices: Vec<usize> = (0..n).filter(|&i| selection[i]).collect();
                let chosen_ids = chosen_indices
                    .iter()
                    .map(|&i| items[i].id.clone())
                    .collect();
                return Ok(MinimizeOutcome::Optimal(MinimalHandoffResult {
                    chosen_indices,
                    chosen_ids,
                    total_catalog_cost: cat_cost,
                    worst_recovery_cost: worst_primary_cost,
                    policy,
                    certificate: cert,
                    subsets_refuted: refuted,
                }));
            }
            KernelVerdict::SolverBudgetExceeded { .. } => {
                return Ok(MinimizeOutcome::BudgetExceeded {
                    subsets_checked: refuted + 1,
                });
            }
            KernelVerdict::OverBudget { .. } | KernelVerdict::Unsolvable { .. } => {
                refuted += 1;
            }
        }
    }

    Ok(MinimizeOutcome::ProvenInfeasible {
        subsets_refuted: refuted,
    })
}
