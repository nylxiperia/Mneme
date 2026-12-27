//! High-Fidelity Adversarial Simulation Range (`mneme sim`).
//!
//! Operationally executes a synthesized `Policy` DAG against an exhaustive adversarial environment:
//! - Explores EVERY nondeterministic adversarial transition outcome (including `__crash_uncertain`
//!   `kill -9` branches when compiled with `--crash-cuts`).
//! - At every `PolicyNode::Handoff`, **destroys** the sender runner's memory and instantiates an
//!   isolated `ReceiverRunner` holding ONLY `(BoundaryId, ViewId)` + `Policy::receiver_roots`,
//!   operationally proving F11 zero-leakage executability!
//! - Checks every universal guard, rectangular residual cap (`checked_add`), explicit horizon `H`,
//!   and terminal goal membership across all concrete adversarial executions.

use crate::contract::{CONTRACT_DIM, CompiledContract};
use mneme_kernel::{BoundaryId, EffectId, NodeId, Policy, PolicyNode, ResidualVec, StateId, ViewId};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Clone, Eq, PartialEq, Debug, Serialize, Deserialize)]
pub struct SimulationReport {
    pub contract_name: String,
    pub passed: bool,
    pub total_executions_checked: usize,
    pub handoffs_executed: usize,
    pub crash_cuts_survived: usize,
    pub worst_primary_cost_observed: u64,
    pub max_steps_observed: u16,
    pub failure_trace: Option<String>,
}

/// Exhaustive adversarial simulator proving operational safety & F11 receiver isolation.
pub fn simulate_adversarial(
    compiled: &CompiledContract,
    policy: &Policy,
) -> SimulationReport {
    let model = &compiled.model;
    let obj = &compiled.objective;
    // P1-15: Validate model & objective up front (never return `passed: true` on invalid/empty models!)
    if let Err(e) = model.validate_with_objective(obj) {
        return SimulationReport {
            contract_name: compiled.name.clone(),
            passed: false,
            total_executions_checked: 0,
            handoffs_executed: 0,
            crash_cuts_survived: 0,
            worst_primary_cost_observed: 0,
            max_steps_observed: 0,
            failure_trace: Some(format!("invalid model/objective: {e}")),
        };
    }
    let eff_map: BTreeMap<EffectId, usize> = model
        .effects
        .iter()
        .enumerate()
        .map(|(i, e)| (e.id, i))
        .collect();
    let crash_obs_id = compiled.obs_to_id.get("__crash_uncertain").copied();

    #[derive(Clone)]
    enum RunnerState {
        Sender { node: NodeId },
        /// Isolated receiver: holds ZERO sender history—only `(BoundaryId, ViewId)` dispatched node!
        Receiver {
            _boundary: BoundaryId,
            _view: ViewId,
            node: NodeId,
        },
    }

    impl RunnerState {
        fn node_id(&self) -> NodeId {
            match *self {
                RunnerState::Sender { node } | RunnerState::Receiver { node, .. } => node,
            }
        }
    }

    let mut stack: Vec<(StateId, ResidualVec<CONTRACT_DIM>, u16, RunnerState, bool)> = obj
        .initial_belief
        .iter()
        .into_iter()
        .map(|s| {
            (
                s,
                ResidualVec::zero(),
                0u16,
                RunnerState::Sender { node: policy.root },
                false,
            )
        })
        .collect();

    let mut total_executions = 0usize;
    let mut handoffs_executed = 0usize;
    let mut crash_cuts_survived = 0usize;
    let mut worst_c0 = 0u64;
    let mut max_steps_obs = 0u16;

    while let Some((state, cur_r, steps, runner, saw_crash)) = stack.pop() {
        let s_name = &compiled.id_to_state[state.0 as usize];
        if !cur_r.leq(&obj.residual_caps) {
            return SimulationReport {
                contract_name: compiled.name.clone(),
                passed: false,
                total_executions_checked: total_executions,
                handoffs_executed,
                crash_cuts_survived,
                worst_primary_cost_observed: worst_c0,
                max_steps_observed: max_steps_obs,
                failure_trace: Some(format!(
                    "residual cap exceeded at state '{s_name}': {:?} > {:?}",
                    &cur_r.0[..compiled.dim],
                    &obj.residual_caps.0[..compiled.dim]
                )),
            };
        }
        let Some(node) = policy.node(runner.node_id()) else {
            return SimulationReport {
                contract_name: compiled.name.clone(),
                passed: false,
                total_executions_checked: total_executions,
                handoffs_executed,
                crash_cuts_survived,
                worst_primary_cost_observed: worst_c0,
                max_steps_observed: max_steps_obs,
                failure_trace: Some(format!("invalid DAG node {:?}", runner.node_id())),
            };
        };

        match node {
            PolicyNode::Done => {
                if !model.goal.contains(state) {
                    return SimulationReport {
                        contract_name: compiled.name.clone(),
                        passed: false,
                        total_executions_checked: total_executions,
                        handoffs_executed,
                        crash_cuts_survived,
                        worst_primary_cost_observed: worst_c0,
                        max_steps_observed: max_steps_obs,
                        failure_trace: Some(format!(
                            "terminated in non-goal state '{s_name}' after {steps} steps"
                        )),
                    };
                }
                total_executions += 1;
                if saw_crash {
                    crash_cuts_survived += 1;
                }
                worst_c0 = worst_c0.max(cur_r.primary());
                max_steps_obs = max_steps_obs.max(steps);
            }
            PolicyNode::Effect {
                effect_id,
                branches,
            } => {
                if steps >= obj.max_steps {
                    return SimulationReport {
                        contract_name: compiled.name.clone(),
                        passed: false,
                        total_executions_checked: total_executions,
                        handoffs_executed,
                        crash_cuts_survived,
                        worst_primary_cost_observed: worst_c0,
                        max_steps_observed: max_steps_obs,
                        failure_trace: Some(format!(
                            "horizon exceeded at state '{s_name}' (max_steps={})",
                            obj.max_steps
                        )),
                    };
                }
                let Some(&eidx) = eff_map.get(effect_id) else {
                    return SimulationReport {
                        contract_name: compiled.name.clone(),
                        passed: false,
                        total_executions_checked: total_executions,
                        handoffs_executed,
                        crash_cuts_survived,
                        worst_primary_cost_observed: worst_c0,
                        max_steps_observed: max_steps_obs,
                        failure_trace: Some(format!("unknown effect_id {effect_id:?}")),
                    };
                };
                let eff = &model.effects[eidx];
                if !eff.pre.contains(state) {
                    return SimulationReport {
                        contract_name: compiled.name.clone(),
                        passed: false,
                        total_executions_checked: total_executions,
                        handoffs_executed,
                        crash_cuts_survived,
                        worst_primary_cost_observed: worst_c0,
                        max_steps_observed: max_steps_obs,
                        failure_trace: Some(format!(
                            "guard violated: effect '{}' illegal in state '{s_name}'",
                            eff.label
                        )),
                    };
                }
                for &(obs, dr, ns) in &eff.transitions[state.0 as usize] {
                    let Some(&next_node) = branches.get(&obs) else {
                        return SimulationReport {
                            contract_name: compiled.name.clone(),
                            passed: false,
                            total_executions_checked: total_executions,
                            handoffs_executed,
                            crash_cuts_survived,
                            worst_primary_cost_observed: worst_c0,
                            max_steps_observed: max_steps_obs,
                            failure_trace: Some(format!(
                                "missing branch for obs '{}' on effect '{}'",
                                compiled.id_to_obs[obs.0 as usize], eff.label
                            )),
                        };
                    };
                    let Some(nr) = cur_r.checked_add(dr) else {
                        return SimulationReport {
                            contract_name: compiled.name.clone(),
                            passed: false,
                            total_executions_checked: total_executions,
                            handoffs_executed,
                            crash_cuts_survived,
                            worst_primary_cost_observed: worst_c0,
                            max_steps_observed: max_steps_obs,
                            failure_trace: Some("residual overflow".into()),
                        };
                    };
                    let next_runner = match runner {
                        RunnerState::Sender { .. } => RunnerState::Sender { node: next_node },
                        RunnerState::Receiver {
                            _boundary, _view, ..
                        } => RunnerState::Receiver {
                            _boundary,
                            _view,
                            node: next_node,
                        },
                    };
                    let is_crash = saw_crash || (crash_obs_id == Some(obs));
                    stack.push((ns, nr, steps + 1, next_runner, is_crash));
                }
            }
            PolicyNode::Handoff {
                effect_id,
                boundary,
            } => {
                if steps >= obj.max_steps {
                    return SimulationReport {
                        contract_name: compiled.name.clone(),
                        passed: false,
                        total_executions_checked: total_executions,
                        handoffs_executed,
                        crash_cuts_survived,
                        worst_primary_cost_observed: worst_c0,
                        max_steps_observed: max_steps_obs,
                        failure_trace: Some(format!(
                            "horizon exceeded at handoff in state '{s_name}'"
                        )),
                    };
                }
                let Some(&eidx) = eff_map.get(effect_id) else {
                    return SimulationReport {
                        contract_name: compiled.name.clone(),
                        passed: false,
                        total_executions_checked: total_executions,
                        handoffs_executed,
                        crash_cuts_survived,
                        worst_primary_cost_observed: worst_c0,
                        max_steps_observed: max_steps_obs,
                        failure_trace: Some(format!("unknown handoff effect_id {effect_id:?}")),
                    };
                };
                let eff = &model.effects[eidx];
                if !eff.pre.contains(state) {
                    return SimulationReport {
                        contract_name: compiled.name.clone(),
                        passed: false,
                        total_executions_checked: total_executions,
                        handoffs_executed,
                        crash_cuts_survived,
                        worst_primary_cost_observed: worst_c0,
                        max_steps_observed: max_steps_obs,
                        failure_trace: Some(format!(
                            "handoff guard violated: '{}' in state '{s_name}'",
                            eff.label
                        )),
                    };
                }
                for &(obs, dr, ns) in &eff.transitions[state.0 as usize] {
                    let view = ViewId(obs.0);
                    let Some(&recv_node) = policy.receiver_roots.get(&(*boundary, view)) else {
                        return SimulationReport {
                            contract_name: compiled.name.clone(),
                            passed: false,
                            total_executions_checked: total_executions,
                            handoffs_executed,
                            crash_cuts_survived,
                            worst_primary_cost_observed: worst_c0,
                            max_steps_observed: max_steps_obs,
                            failure_trace: Some(format!(
                                "missing F11 receiver root for view '{}'",
                                compiled.id_to_obs[obs.0 as usize]
                            )),
                        };
                    };
                    let Some(nr) = cur_r.checked_add(dr) else {
                        return SimulationReport {
                            contract_name: compiled.name.clone(),
                            passed: false,
                            total_executions_checked: total_executions,
                            handoffs_executed,
                            crash_cuts_survived,
                            worst_primary_cost_observed: worst_c0,
                            max_steps_observed: max_steps_obs,
                            failure_trace: Some("residual overflow at handoff".into()),
                        };
                    };
                    handoffs_executed += 1;
                    let is_crash = saw_crash || (crash_obs_id == Some(obs));
                    // Sender context is destroyed; isolated ReceiverRunner starts from `recv_node`!
                    stack.push((
                        ns,
                        nr,
                        steps + 1,
                        RunnerState::Receiver {
                            _boundary: *boundary,
                            _view: view,
                            node: recv_node,
                        },
                        is_crash,
                    ));
                }
            }
        }
    }

    if total_executions == 0 {
        return SimulationReport {
            contract_name: compiled.name.clone(),
            passed: false,
            total_executions_checked: 0,
            handoffs_executed,
            crash_cuts_survived,
            worst_primary_cost_observed: worst_c0,
            max_steps_observed: max_steps_obs,
            failure_trace: Some("simulation terminated with zero concrete executions".into()),
        };
    }

    SimulationReport {
        contract_name: compiled.name.clone(),
        passed: true,
        total_executions_checked: total_executions,
        handoffs_executed,
        crash_cuts_survived,
        worst_primary_cost_observed: worst_c0,
        max_steps_observed: max_steps_obs,
        failure_trace: None,
    }
}
