//! Independent Pathwise Strategy Verifier (M9 Release Blocker).
//!
//! Shares ZERO code with DP belief reduction, maximal antichains, or bisimulation quotients.
//! Enumerates every concrete execution path `(s_0 -> s_1 -> ... -> s_k)` along `StrategyNode`
//! using checked arithmetic and verifies:
//! 1. Universal guard safety (`s ∈ pre` at every step)
//! 2. Total observation support and complete branch coverage
//! 3. Exact rectangular cap admissibility (`cur_r <= cap` with `checked_add`, zero overflow)
//! 4. Terminal goal membership (`s ∈ goal` at every `Done` leaf)
//! 5. Exact worst-case primary cost `max_path r_0(path)` matching solver claims 100%!

use crate::model::{
    EffectId, KernelModel, ModelError, Objective, ObsId, ResidualVec, StateId, StrategyNode,
};
use std::collections::BTreeMap;
use std::fmt;

#[derive(Clone, Eq, PartialEq, Debug)]
pub enum PathwiseError {
    InvalidModel(ModelError),
    StepHorizonExceeded { state: StateId, steps: u32, max_steps: u16 },
    ResidualOverflow { state: StateId, effect_id: EffectId },
    ResidualCapExceeded { state: StateId, actual: Vec<u64>, cap: Vec<u64> },
    LeafNotInGoal { state: StateId },
    UnknownEffect { effect_id: EffectId },
    GuardViolated { state: StateId, effect_id: EffectId },
    MissingOutgoingEdges { state: StateId, effect_id: EffectId },
    MissingObservationBranch { state: StateId, effect_id: EffectId, obs: ObsId },
}

impl fmt::Display for PathwiseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for PathwiseError {}

#[derive(Clone, Eq, PartialEq, Debug)]
pub struct PathwiseReport<const D: usize> {
    pub worst_primary_cost: u64,
    pub max_residuals: ResidualVec<D>,
    pub terminal_paths_checked: usize,
}

/// Independently audit a `StrategyNode` along ALL concrete histories starting from
/// `objective.initial_belief`. Returns `Ok(PathwiseReport)` iff EVERY reachable path
/// is safe, terminates in `Goal` within `max_steps`, and respects `residual_caps`.
pub fn verify_strategy_pathwise<const D: usize>(
    model: &KernelModel<D>,
    objective: &Objective<D>,
    strategy: &StrategyNode,
) -> Result<PathwiseReport<D>, PathwiseError> {
    model
        .validate_with_objective(objective)
        .map_err(PathwiseError::InvalidModel)?;

    let eff_map: BTreeMap<EffectId, usize> = model
        .effects
        .iter()
        .enumerate()
        .map(|(i, e)| (e.id, i))
        .collect();

    let mut max_res = [0u64; D];
    let mut terminal_paths_checked: usize = 0;

    #[allow(clippy::too_many_arguments)]
    fn trace<const D: usize>(
        model: &KernelModel<D>,
        eff_map: &BTreeMap<EffectId, usize>,
        cap: &ResidualVec<D>,
        max_steps: u16,
        state: StateId,
        cur_r: ResidualVec<D>,
        steps_used: u16,
        node: &StrategyNode,
        max_res: &mut [u64; D],
        terminal_paths_checked: &mut usize,
    ) -> Result<(), PathwiseError> {
        if !cur_r.leq(cap) {
            return Err(PathwiseError::ResidualCapExceeded {
                state,
                actual: cur_r.0.to_vec(),
                cap: cap.0.to_vec(),
            });
        }
        match node {
            StrategyNode::Done => {
                if !model.goal.contains(state) {
                    return Err(PathwiseError::LeafNotInGoal { state });
                }
                for i in 0..D {
                    if cur_r.0[i] > max_res[i] {
                        max_res[i] = cur_r.0[i];
                    }
                }
                *terminal_paths_checked += 1;
                Ok(())
            }
            StrategyNode::Effect {
                effect_id,
                branches,
            } => {
                if steps_used >= max_steps {
                    return Err(PathwiseError::StepHorizonExceeded {
                        state,
                        steps: u32::from(steps_used) + 1,
                        max_steps,
                    });
                }
                let &eff_idx = eff_map
                    .get(effect_id)
                    .ok_or(PathwiseError::UnknownEffect {
                        effect_id: *effect_id,
                    })?;
                let eff = &model.effects[eff_idx];
                if !eff.pre.contains(state) {
                    return Err(PathwiseError::GuardViolated {
                        state,
                        effect_id: *effect_id,
                    });
                }
                let edges = &eff.transitions[state.0 as usize];
                if edges.is_empty() {
                    return Err(PathwiseError::MissingOutgoingEdges {
                        state,
                        effect_id: *effect_id,
                    });
                }
                for &(obs, dr, next_s) in edges {
                    let sub_node =
                        branches
                            .get(&obs)
                            .ok_or(PathwiseError::MissingObservationBranch {
                                state,
                                effect_id: *effect_id,
                                obs,
                            })?;
                    let next_r = cur_r
                        .checked_add(dr)
                        .ok_or(PathwiseError::ResidualOverflow {
                            state,
                            effect_id: *effect_id,
                        })?;
                    trace(
                        model,
                        eff_map,
                        cap,
                        max_steps,
                        next_s,
                        next_r,
                        steps_used + 1,
                        sub_node,
                        max_res,
                        terminal_paths_checked,
                    )?;
                }
                Ok(())
            }
        }
    }

    for s in objective.initial_belief.iter() {
        trace(
            model,
            &eff_map,
            &objective.residual_caps,
            objective.max_steps,
            s,
            ResidualVec::zero(),
            0,
            strategy,
            &mut max_res,
            &mut terminal_paths_checked,
        )?;
    }

    Ok(PathwiseReport {
        worst_primary_cost: if D == 0 { 0 } else { max_res[0] },
        max_residuals: ResidualVec(max_res),
        terminal_paths_checked,
    })
}
