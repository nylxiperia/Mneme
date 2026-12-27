//! Pass B: Repaired Paired-Signature Multi-Step Bisimulation Quotient (fixes B1 / F3).
//!
//! Preserves the exact joint triple `(ObsId, ResidualVec<D>, BlockId)` AND handoff boundaries
//! so residual-successor correlations and F11 boundaries are NEVER destroyed!

use crate::model::{
    GuardedEffect, KernelModel, ModelError, ObsId, ResidualVec, StateId, StateSet,
};
use std::collections::{BTreeMap, BTreeSet};

/// Result of Pass B (Repaired Paired-Signature Multi-Step Bisimulation Quotient).
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct BisimulationResult<const D: usize> {
    pub quotient_model: KernelModel<D>,
    /// Mapping `old_state -> quotient_block_state`.
    pub state_to_block: Vec<StateId>,
}

/// Pass B: Repaired Paired-Signature Multi-Step Bisimulation Quotient (fixes B1 / F3).
///
/// Initial partition respects `(s ∈ goal, (s ∈ eff.pre)_{eff ∈ E})`.
/// Refinement preserves the EXACT joint triple `(ObsId, ResidualVec<D>, block[next_s])`.
/// Because `handoff_boundary` is attached per effect `eff ∈ E` and `ObsId` encodes the
/// receiver view `ViewId(obs.0)`, states with different handoff views are separated automatically.
pub fn bisimulation_quotient<const D: usize>(
    model: &KernelModel<D>,
) -> Result<BisimulationResult<D>, ModelError> {
    model.validate()?;
    let n = model.num_states;

    let init_sigs: Vec<(bool, Vec<bool>)> = (0..n)
        .map(|s| {
            let sid = StateId(s as u16);
            (
                model.goal.contains(sid),
                model.effects.iter().map(|e| e.pre.contains(sid)).collect(),
            )
        })
        .collect();

    let mut block = assign_canonical_blocks(&init_sigs);

    loop {
        let mut new_sigs = Vec::with_capacity(n);
        for s in 0..n {
            let sid = StateId(s as u16);
            let mut eff_sigs: Vec<Option<BTreeSet<(ObsId, ResidualVec<D>, usize)>>> =
                Vec::with_capacity(model.effects.len());
            for eff in &model.effects {
                if !eff.pre.contains(sid) {
                    eff_sigs.push(None);
                } else {
                    let triples: BTreeSet<(ObsId, ResidualVec<D>, usize)> = eff.transitions[s]
                        .iter()
                        .map(|&(obs, res, ns)| (obs, res, block[ns.0 as usize]))
                        .collect();
                    eff_sigs.push(Some(triples));
                }
            }
            new_sigs.push((block[s], eff_sigs));
        }
        let next_block = assign_canonical_blocks(&new_sigs);
        if next_block == block {
            break;
        }
        block = next_block;
    }

    let num_blocks = block.iter().copied().max().map(|m| m + 1).unwrap_or(0);
    let mut reps = vec![0usize; num_blocks];
    let mut seen_rep = vec![false; num_blocks];
    for (s, &b) in block.iter().enumerate() {
        if !seen_rep[b] {
            reps[b] = s;
            seen_rep[b] = true;
        }
    }

    let q_labels: Vec<String> = (0..num_blocks).map(|b| format!("Q{b}")).collect();
    let mut q_goal = StateSet::empty(num_blocks);
    for (b, &rep) in reps.iter().enumerate() {
        if model.goal.contains(StateId(rep as u16)) {
            q_goal.insert(StateId(b as u16));
        }
    }

    let mut q_effects = Vec::with_capacity(model.effects.len());
    for eff in &model.effects {
        let mut q_pre = StateSet::empty(num_blocks);
        let mut q_trans: Vec<Vec<(ObsId, ResidualVec<D>, StateId)>> =
            vec![Vec::new(); num_blocks];
        for (b, &rep) in reps.iter().enumerate() {
            let rep_sid = StateId(rep as u16);
            if eff.pre.contains(rep_sid) {
                q_pre.insert(StateId(b as u16));
                let dedup: BTreeSet<(ObsId, ResidualVec<D>, StateId)> = eff.transitions[rep]
                    .iter()
                    .map(|&(obs, res, ns)| (obs, res, StateId(block[ns.0 as usize] as u16)))
                    .collect();
                q_trans[b] = dedup.into_iter().collect();
            }
        }
        q_effects.push(GuardedEffect {
            id: eff.id,
            label: eff.label.clone(),
            pre: q_pre,
            transitions: q_trans,
            handoff_boundary: eff.handoff_boundary,
        });
    }

    let quotient_model = KernelModel {
        num_states: num_blocks,
        state_labels: q_labels,
        goal: q_goal,
        effects: q_effects,
        assumptions: model.assumptions.clone(),
    };
    let state_to_block = block.into_iter().map(|b| StateId(b as u16)).collect();

    Ok(BisimulationResult {
        quotient_model,
        state_to_block,
    })
}

fn assign_canonical_blocks<T: Ord>(sigs: &[T]) -> Vec<usize> {
    let mut uniq: BTreeMap<&T, usize> = BTreeMap::new();
    for s in sigs {
        uniq.entry(s).or_insert(0);
    }
    for (idx, val) in uniq.values_mut().enumerate() {
        *val = idx;
    }
    sigs.iter().map(|s| uniq[s]).collect()
}
