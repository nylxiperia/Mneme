//! Tiny Trusted Computing Base (TCB) Dual Verifier:
//!
//! 1. **N3 Max-Plus Backward DAG Certificate Verifier** (`verify_policy_n3`):
//!    - Acyclicity + structural F11 receiver-uniformity enforcement via iterative postorder DFS.
//!    - Computes exact per-node, per-state remaining requirement `(F_steps(v, s), F_res(v, s))`
//!      in `O(|reachable DAG × model transitions| · D)` time using strictly `checked_add`.
//!    - Checks F12 explicit horizon `H`, universal guards, total observation coverage, goal
//!      membership, rectangular caps `R_max`, and optional solver `claimed_worst_primary_cost`.
//!    - Produces a reusable `N3Certificate<D>` that directly validates arbitrary incoming
//!      takeover envelopes `D(s) + F_root(s) <= R_max` & `steps_used(s) + H_root(s) <= H`!
//!
//! 2. **Independent Concrete Pathwise Oracle** (`verify_policy_pathwise`):
//!    - Shares ZERO DP/N3/solver code; explicitly walks every concrete path on an iterative stack
//!      and independently audits F11 receiver-uniformity, F12 horizon, guards, and checked caps.

use crate::model::{
    BoundaryId, EffectId, KernelModel, ModelError, NodeId, Objective, ObsId, Policy, PolicyNode,
    ResidualVec, StateId, ViewId,
};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fmt;

#[derive(Clone, Eq, PartialEq, Debug)]
pub enum VerifyError {
    InvalidModel(ModelError),
    NodeOutOfBounds { node: NodeId, len: usize },
    CycleInPolicyDag { node: NodeId },
    UnknownEffect { effect_id: EffectId },
    HandoffEffectMustUseHandoffNode { node: NodeId, effect_id: EffectId, boundary: BoundaryId },
    InvalidHandoffBoundary {
        node: NodeId,
        effect_id: EffectId,
        declared: BoundaryId,
        actual: Option<BoundaryId>,
    },
    MissingReceiverRoot { boundary: BoundaryId, view: ViewId },
    F11ReceiverUniformityViolated {
        boundary: BoundaryId,
        view: ViewId,
        first_root: NodeId,
        conflicting_root: NodeId,
    },
    StepHorizonExceeded { state: StateId, required_steps: u32, max_steps: u16 },
    ResidualOverflow { state: StateId, effect_id: EffectId },
    ResidualCapExceeded { state: StateId, actual: Vec<u64>, cap: Vec<u64> },
    LeafNotInGoal { state: StateId },
    GuardViolated { state: StateId, effect_id: EffectId },
    MissingOutgoingEdges { state: StateId, effect_id: EffectId },
    MissingObservationBranch { state: StateId, effect_id: EffectId, obs: ObsId },
    InfeasibleAtState { state: StateId },
    ClaimedCostMismatch { claimed: u64, actual: u64 },
}

impl fmt::Display for VerifyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for VerifyError {}

/// Exact per-state remaining requirement `(max_steps_needed, max_future_residuals)` at a DAG node.
#[derive(Copy, Clone, Eq, PartialEq, Debug, Serialize, Deserialize)]
pub struct StateRequirement<const D: usize> {
    pub steps_needed: u16,
    pub residuals_needed: ResidualVec<D>,
}

/// Reusable N3 Max-Plus Backward Strategy Certificate.
///
/// For any incoming envelope `(s -> (steps_used, accumulated_res))`, this policy is guaranteed
/// safe iff for every active state `s`:
///   `root_requirements[s]` is `Some(req)`,
///   `steps_used + req.steps_needed <= max_steps`, and
///   `accumulated_res + req.residuals_needed <= residual_caps`.
#[derive(Clone, Eq, PartialEq, Debug, Serialize, Deserialize)]
pub struct N3Certificate<const D: usize> {
    pub worst_primary_cost: u64,
    pub max_residuals: ResidualVec<D>,
    pub max_steps_used: u16,
    pub nodes_verified: usize,
    pub root_requirements: Vec<Option<StateRequirement<D>>>,
}

impl<const D: usize> N3Certificate<D> {
    /// Zero-trust check whether an independently reconstructed incoming envelope
    /// `(state -> (steps_used, accumulated_residuals))` is admissible under this certificate!
    pub fn admits_envelope(
        &self,
        incoming: &[(StateId, u16, ResidualVec<D>)],
        caps: &ResidualVec<D>,
        max_steps: u16,
    ) -> Result<(u64, ResidualVec<D>, u16), VerifyError> {
        let mut worst_res = [0u64; D];
        let mut worst_steps = 0u16;
        for &(s, used_steps, acc_res) in incoming {
            let req = self
                .root_requirements
                .get(s.0 as usize)
                .and_then(|o| *o)
                .ok_or(VerifyError::InfeasibleAtState { state: s })?;
            let total_steps = u32::from(used_steps) + u32::from(req.steps_needed);
            if total_steps > u32::from(max_steps) {
                return Err(VerifyError::StepHorizonExceeded {
                    state: s,
                    required_steps: total_steps,
                    max_steps,
                });
            }
            let total_res = acc_res.checked_add(req.residuals_needed).ok_or(
                VerifyError::ResidualOverflow {
                    state: s,
                    effect_id: EffectId(0),
                },
            )?;
            if !total_res.leq(caps) {
                return Err(VerifyError::ResidualCapExceeded {
                    state: s,
                    actual: total_res.0.to_vec(),
                    cap: caps.0.to_vec(),
                });
            }
            worst_steps = worst_steps.max(total_steps as u16);
            for j in 0..D {
                worst_res[j] = worst_res[j].max(total_res.0[j]);
            }
        }
        let worst_c0 = if D == 0 { 0 } else { worst_res[0] };
        Ok((worst_c0, ResidualVec(worst_res), worst_steps))
    }
}

/// N3 Max-Plus Backward DAG Verifier (stack-safe, linear in reachable `|DAG × model| · D`).
pub fn verify_policy_n3<const D: usize>(
    model: &KernelModel<D>,
    objective: &Objective<D>,
    policy: &Policy,
    claimed_worst_primary_cost: Option<u64>,
) -> Result<N3Certificate<D>, VerifyError> {
    model
        .validate_with_objective(objective)
        .map_err(VerifyError::InvalidModel)?;

    let eff_map: BTreeMap<EffectId, usize> = model
        .effects
        .iter()
        .enumerate()
        .map(|(i, e)| (e.id, i))
        .collect();

    let n_nodes = policy.nodes.len();
    if (policy.root.0 as usize) >= n_nodes {
        return Err(VerifyError::NodeOutOfBounds {
            node: policy.root,
            len: n_nodes,
        });
    }

    // P1-9: Iterative DFS strictly over reachable `(NodeId, StateId)` product pairs starting from
    // `{(policy.root, s) : s ∈ objective.initial_belief}`!
    // Guarantees exact reachability & acyclicity consistency with both concrete pathwise execution
    // and Lean's `n3Req`, while running in strictly linear time `O(|reachable product edges| · D)`!
    let mut color: BTreeMap<(NodeId, StateId), u8> = BTreeMap::new();
    let mut postorder: Vec<(NodeId, StateId)> = Vec::new();
    let mut visited_nodes: std::collections::BTreeSet<NodeId> = std::collections::BTreeSet::new();
    let mut stack: Vec<((NodeId, StateId), bool)> = objective
        .initial_belief
        .iter()
        .into_iter()
        .map(|s| ((policy.root, s), false))
        .collect();

    while let Some(((u, s), expanded)) = stack.pop() {
        let ui = u.0 as usize;
        if ui >= n_nodes {
            return Err(VerifyError::NodeOutOfBounds {
                node: u,
                len: n_nodes,
            });
        }
        if expanded {
            color.insert((u, s), 2);
            postorder.push((u, s));
            continue;
        }
        match color.get(&(u, s)).copied().unwrap_or(0) {
            2 => continue,
            1 => return Err(VerifyError::CycleInPolicyDag { node: u }),
            _ => {}
        }
        color.insert((u, s), 1);
        visited_nodes.insert(u);
        stack.push(((u, s), true));

        match &policy.nodes[ui] {
            PolicyNode::Done => {}
            PolicyNode::Effect {
                effect_id,
                branches,
            } => {
                let &eidx = eff_map
                    .get(effect_id)
                    .ok_or(VerifyError::UnknownEffect {
                        effect_id: *effect_id,
                    })?;
                let eff = &model.effects[eidx];
                if let Some(boundary) = eff.handoff_boundary {
                    return Err(VerifyError::HandoffEffectMustUseHandoffNode {
                        node: u,
                        effect_id: *effect_id,
                        boundary,
                    });
                }
                if !eff.pre.contains(s) {
                    return Err(VerifyError::GuardViolated {
                        state: s,
                        effect_id: *effect_id,
                    });
                }
                let edges = &eff.transitions[s.0 as usize];
                if edges.is_empty() {
                    return Err(VerifyError::MissingOutgoingEdges {
                        state: s,
                        effect_id: *effect_id,
                    });
                }
                for &(obs, _, ns) in edges {
                    let &child =
                        branches
                            .get(&obs)
                            .ok_or(VerifyError::MissingObservationBranch {
                                state: s,
                                effect_id: *effect_id,
                                obs,
                            })?;
                    let ci = child.0 as usize;
                    if ci >= n_nodes {
                        return Err(VerifyError::NodeOutOfBounds {
                            node: child,
                            len: n_nodes,
                        });
                    }
                    match color.get(&(child, ns)).copied().unwrap_or(0) {
                        1 => return Err(VerifyError::CycleInPolicyDag { node: child }),
                        0 => stack.push(((child, ns), false)),
                        _ => {}
                    }
                }
            }
            PolicyNode::Handoff {
                effect_id,
                boundary,
            } => {
                let &eidx = eff_map
                    .get(effect_id)
                    .ok_or(VerifyError::UnknownEffect {
                        effect_id: *effect_id,
                    })?;
                let eff = &model.effects[eidx];
                if eff.handoff_boundary != Some(*boundary) {
                    return Err(VerifyError::InvalidHandoffBoundary {
                        node: u,
                        effect_id: *effect_id,
                        declared: *boundary,
                        actual: eff.handoff_boundary,
                    });
                }
                if !eff.pre.contains(s) {
                    return Err(VerifyError::GuardViolated {
                        state: s,
                        effect_id: *effect_id,
                    });
                }
                let edges = &eff.transitions[s.0 as usize];
                if edges.is_empty() {
                    return Err(VerifyError::MissingOutgoingEdges {
                        state: s,
                        effect_id: *effect_id,
                    });
                }
                for &(obs, _, ns) in edges {
                    let view = ViewId(obs.0);
                    let &child = policy
                        .receiver_roots
                        .get(&(*boundary, view))
                        .ok_or(VerifyError::MissingReceiverRoot {
                            boundary: *boundary,
                            view,
                        })?;
                    let ci = child.0 as usize;
                    if ci >= n_nodes {
                        return Err(VerifyError::NodeOutOfBounds {
                            node: child,
                            len: n_nodes,
                        });
                    }
                    match color.get(&(child, ns)).copied().unwrap_or(0) {
                        1 => return Err(VerifyError::CycleInPolicyDag { node: child }),
                        0 => stack.push(((child, ns), false)),
                        _ => {}
                    }
                }
            }
        }
    }

    // Bottom-up N3 Max-Plus backward DP strictly over reachable `(node, state)` pairs:
    let mut table: BTreeMap<(NodeId, StateId), StateRequirement<D>> = BTreeMap::new();

    for &(u, s) in &postorder {
        let ui = u.0 as usize;
        match &policy.nodes[ui] {
            PolicyNode::Done => {
                if !model.goal.contains(s) {
                    return Err(VerifyError::LeafNotInGoal { state: s });
                }
                table.insert(
                    (u, s),
                    StateRequirement {
                        steps_needed: 0,
                        residuals_needed: ResidualVec::zero(),
                    },
                );
            }
            PolicyNode::Effect {
                effect_id,
                branches,
            } => {
                let eff = &model.effects[eff_map[effect_id]];
                let mut worst_steps: u16 = 0;
                let mut worst_res = ResidualVec::zero();
                for &(obs, dr, ns) in &eff.transitions[s.0 as usize] {
                    let child = branches[&obs];
                    let child_req = table[&(child, ns)];
                    let steps_cand =
                        child_req
                            .steps_needed
                            .checked_add(1)
                            .ok_or(VerifyError::StepHorizonExceeded {
                                state: s,
                                required_steps: u32::from(u16::MAX) + 1,
                                max_steps: objective.max_steps,
                            })?;
                    let res_cand = dr.checked_add(child_req.residuals_needed).ok_or(
                        VerifyError::ResidualOverflow {
                            state: s,
                            effect_id: *effect_id,
                        },
                    )?;
                    worst_steps = worst_steps.max(steps_cand);
                    worst_res = worst_res.max_componentwise(res_cand);
                }
                table.insert(
                    (u, s),
                    StateRequirement {
                        steps_needed: worst_steps,
                        residuals_needed: worst_res,
                    },
                );
            }
            PolicyNode::Handoff {
                effect_id,
                boundary,
            } => {
                let eff = &model.effects[eff_map[effect_id]];
                let mut worst_steps: u16 = 0;
                let mut worst_res = ResidualVec::zero();
                for &(obs, dr, ns) in &eff.transitions[s.0 as usize] {
                    let child = policy.receiver_roots[&(*boundary, ViewId(obs.0))];
                    let child_req = table[&(child, ns)];
                    let steps_cand =
                        child_req
                            .steps_needed
                            .checked_add(1)
                            .ok_or(VerifyError::StepHorizonExceeded {
                                state: s,
                                required_steps: u32::from(u16::MAX) + 1,
                                max_steps: objective.max_steps,
                            })?;
                    let res_cand = dr.checked_add(child_req.residuals_needed).ok_or(
                        VerifyError::ResidualOverflow {
                            state: s,
                            effect_id: *effect_id,
                        },
                    )?;
                    worst_steps = worst_steps.max(steps_cand);
                    worst_res = worst_res.max_componentwise(res_cand);
                }
                table.insert(
                    (u, s),
                    StateRequirement {
                        steps_needed: worst_steps,
                        residuals_needed: worst_res,
                    },
                );
            }
        }
    }

    let mut root_reqs = vec![None; model.num_states];
    for s in objective.initial_belief.iter() {
        root_reqs[s.0 as usize] = table.get(&(policy.root, s)).copied();
    }
    let incoming: Vec<(StateId, u16, ResidualVec<D>)> = objective
        .initial_belief
        .iter()
        .into_iter()
        .map(|s| (s, 0u16, ResidualVec::zero()))
        .collect();

    let cert = N3Certificate {
        worst_primary_cost: 0,
        max_residuals: ResidualVec::zero(),
        max_steps_used: 0,
        nodes_verified: visited_nodes.len(),
        root_requirements: root_reqs,
    };

    let (worst_c0, max_res, max_steps_used) =
        cert.admits_envelope(&incoming, &objective.residual_caps, objective.max_steps)?;

    if let Some(claimed) = claimed_worst_primary_cost
        && claimed != worst_c0
    {
        return Err(VerifyError::ClaimedCostMismatch {
            claimed,
            actual: worst_c0,
        });
    }

    Ok(N3Certificate {
        worst_primary_cost: worst_c0,
        max_residuals: max_res,
        max_steps_used,
        nodes_verified: visited_nodes.len(),
        root_requirements: cert.root_requirements,
    })
}

#[derive(Clone, Eq, PartialEq, Debug)]
pub struct PathwiseReport<const D: usize> {
    pub worst_primary_cost: u64,
    pub max_residuals: ResidualVec<D>,
    pub max_steps_used: u16,
    pub terminal_paths_checked: usize,
}

/// Independent concrete pathwise oracle (shares ZERO code with DP or N3 backward verifier!).
/// Walks all concrete execution histories on an explicit stack and checks F11, F12, guards,
/// total support, checked caps, and terminal goal membership.
pub fn verify_policy_pathwise<const D: usize>(
    model: &KernelModel<D>,
    objective: &Objective<D>,
    policy: &Policy,
    claimed_worst_primary_cost: Option<u64>,
) -> Result<PathwiseReport<D>, VerifyError> {
    model
        .validate_with_objective(objective)
        .map_err(VerifyError::InvalidModel)?;

    let eff_map: BTreeMap<EffectId, usize> = model
        .effects
        .iter()
        .enumerate()
        .map(|(i, e)| (e.id, i))
        .collect();

    let n_nodes = policy.nodes.len();
    if (policy.root.0 as usize) >= n_nodes {
        return Err(VerifyError::NodeOutOfBounds {
            node: policy.root,
            len: n_nodes,
        });
    }

    let mut max_res = [0u64; D];
    let mut max_steps_used: u16 = 0;
    let mut terminal_paths_checked: usize = 0;
    // Independent F11 witness map observed across all concrete paths:
    let mut seen_handoff_targets: BTreeMap<(BoundaryId, ViewId), NodeId> = BTreeMap::new();

    // Explicit iterative stack: `(state, acc_residual, steps_used, node_id)`
    let mut stack: Vec<(StateId, ResidualVec<D>, u16, NodeId)> = objective
        .initial_belief
        .iter()
        .into_iter()
        .map(|s| (s, ResidualVec::zero(), 0u16, policy.root))
        .collect();

    while let Some((state, cur_r, steps_used, node_id)) = stack.pop() {
        if !cur_r.leq(&objective.residual_caps) {
            return Err(VerifyError::ResidualCapExceeded {
                state,
                actual: cur_r.0.to_vec(),
                cap: objective.residual_caps.0.to_vec(),
            });
        }
        let node = policy
            .node(node_id)
            .ok_or(VerifyError::NodeOutOfBounds {
                node: node_id,
                len: n_nodes,
            })?;

        match node {
            PolicyNode::Done => {
                if !model.goal.contains(state) {
                    return Err(VerifyError::LeafNotInGoal { state });
                }
                for (slot, &v) in max_res.iter_mut().zip(cur_r.0.iter()) {
                    if v > *slot {
                        *slot = v;
                    }
                }
                if steps_used > max_steps_used {
                    max_steps_used = steps_used;
                }
                terminal_paths_checked += 1;
            }
            PolicyNode::Effect {
                effect_id,
                branches,
            } => {
                if steps_used >= objective.max_steps {
                    return Err(VerifyError::StepHorizonExceeded {
                        state,
                        required_steps: u32::from(steps_used) + 1,
                        max_steps: objective.max_steps,
                    });
                }
                let &eff_idx = eff_map
                    .get(effect_id)
                    .ok_or(VerifyError::UnknownEffect {
                        effect_id: *effect_id,
                    })?;
                let eff = &model.effects[eff_idx];
                if let Some(boundary) = eff.handoff_boundary {
                    return Err(VerifyError::HandoffEffectMustUseHandoffNode {
                        node: node_id,
                        effect_id: *effect_id,
                        boundary,
                    });
                }
                if !eff.pre.contains(state) {
                    return Err(VerifyError::GuardViolated {
                        state,
                        effect_id: *effect_id,
                    });
                }
                let edges = &eff.transitions[state.0 as usize];
                if edges.is_empty() {
                    return Err(VerifyError::MissingOutgoingEdges {
                        state,
                        effect_id: *effect_id,
                    });
                }
                for &(obs, dr, next_s) in edges {
                    let &sub_node =
                        branches
                            .get(&obs)
                            .ok_or(VerifyError::MissingObservationBranch {
                                state,
                                effect_id: *effect_id,
                                obs,
                            })?;
                    let next_r = cur_r.checked_add(dr).ok_or(VerifyError::ResidualOverflow {
                        state,
                        effect_id: *effect_id,
                    })?;
                    stack.push((next_s, next_r, steps_used + 1, sub_node));
                }
            }
            PolicyNode::Handoff {
                effect_id,
                boundary,
            } => {
                if steps_used >= objective.max_steps {
                    return Err(VerifyError::StepHorizonExceeded {
                        state,
                        required_steps: u32::from(steps_used) + 1,
                        max_steps: objective.max_steps,
                    });
                }
                let &eff_idx = eff_map
                    .get(effect_id)
                    .ok_or(VerifyError::UnknownEffect {
                        effect_id: *effect_id,
                    })?;
                let eff = &model.effects[eff_idx];
                if eff.handoff_boundary != Some(*boundary) {
                    return Err(VerifyError::InvalidHandoffBoundary {
                        node: node_id,
                        effect_id: *effect_id,
                        declared: *boundary,
                        actual: eff.handoff_boundary,
                    });
                }
                if !eff.pre.contains(state) {
                    return Err(VerifyError::GuardViolated {
                        state,
                        effect_id: *effect_id,
                    });
                }
                let edges = &eff.transitions[state.0 as usize];
                if edges.is_empty() {
                    return Err(VerifyError::MissingOutgoingEdges {
                        state,
                        effect_id: *effect_id,
                    });
                }
                for &(obs, dr, next_s) in edges {
                    let view = ViewId(obs.0);
                    let &recv_root = policy
                        .receiver_roots
                        .get(&(*boundary, view))
                        .ok_or(VerifyError::MissingReceiverRoot {
                            boundary: *boundary,
                            view,
                        })?;
                    if let Some(&prev) = seen_handoff_targets.get(&(*boundary, view))
                        && prev != recv_root
                    {
                        return Err(VerifyError::F11ReceiverUniformityViolated {
                            boundary: *boundary,
                            view,
                            first_root: prev,
                            conflicting_root: recv_root,
                        });
                    }
                    seen_handoff_targets.insert((*boundary, view), recv_root);
                    let next_r = cur_r.checked_add(dr).ok_or(VerifyError::ResidualOverflow {
                        state,
                        effect_id: *effect_id,
                    })?;
                    stack.push((next_s, next_r, steps_used + 1, recv_root));
                }
            }
        }
    }

    let worst_primary_cost = if D == 0 { 0 } else { max_res[0] };
    if let Some(claimed) = claimed_worst_primary_cost
        && claimed != worst_primary_cost
    {
        return Err(VerifyError::ClaimedCostMismatch {
            claimed,
            actual: worst_primary_cost,
        });
    }

    Ok(PathwiseReport {
        worst_primary_cost,
        max_residuals: ResidualVec(max_res),
        max_steps_used,
        terminal_paths_checked,
    })
}
