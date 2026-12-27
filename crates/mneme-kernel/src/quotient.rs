//! Two verified lossless epistemic quotient passes:
//! 1. Pass A: Static Observational Atom Quotient (scoped strictly to `initial_belief` +
//!    total-support check + instant `Unsolvable` witness, fixing B7).
//! 2. Pass B: Repaired Paired-Signature Multi-Step Bisimulation Quotient (preserving joint
//!    `(ObsId, ResidualVec<D>, BlockId)` triples, fixing B1/F3).

use crate::model::{
    EffectId, GuardedEffect, KernelModel, ModelError, ObsId, ResidualVec, StateId, StateSet,
};
use std::collections::{BTreeMap, BTreeSet};

/// Static pure-observation problem (supports deterministic AND bounded overlapping noisy queries).
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct StaticQueryModel {
    pub num_worlds: usize,
    /// Non-deterministic legal terminal actions `A(w)` for each world `w`.
    pub legal_actions: Vec<BTreeSet<String>>,
    /// Optional prior weight per world (defaults to 1 each when `None`).
    pub weights: Option<Vec<u64>>,
    /// Queries: `(query_id, cost, possible_outcomes_by_world)`.
    /// Every world in the active `initial_belief` MUST have a non-empty outcome set (total support!).
    pub queries: Vec<(String, u64, Vec<BTreeSet<ObsId>>)>,
}

/// Result of Pass A (Static Observational Atom Quotient) strictly over `initial_belief`.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct StaticAtomQuotient {
    pub reduced_model: StaticQueryModel,
    /// Original worlds grouped into each quotient atom `0..reduced_model.num_worlds`.
    pub atom_members: Vec<Vec<StateId>>,
    /// If `Some(atom_idx)`, that non-empty atom has empty legal action intersection `⋂ A(w) = ∅`
    /// -> O(|B|·|Q|) instant `Unsolvable` certificate!
    pub instant_unsolvable_atom: Option<usize>,
}

/// Pass A: Static Observational Atom Quotient (fixes B7!).
/// - Enforces non-empty `initial_belief` and total observation support for every `w ∈ initial_belief`.
/// - Partitions ONLY `initial_belief` (never merges excluded bad worlds back into the quotient!).
pub fn static_observational_atom_quotient(
    model: &StaticQueryModel,
    initial_belief: &StateSet,
) -> Result<StaticAtomQuotient, ModelError> {
    if model.num_worlds == 0 {
        return Err(ModelError::ZeroStates);
    }
    if model.num_worlds > u16::MAX as usize {
        return Err(ModelError::TooManyStates(model.num_worlds));
    }
    if model.legal_actions.len() != model.num_worlds {
        return Err(ModelError::LegalActionsLenMismatch {
            expected: model.num_worlds,
            got: model.legal_actions.len(),
        });
    }
    if let Some(ws) = &model.weights
        && ws.len() != model.num_worlds
    {
        return Err(ModelError::WeightsLenMismatch {
            expected: model.num_worlds,
            got: ws.len(),
        });
    }
    if initial_belief.is_empty() {
        return Err(ModelError::EmptyInitialBelief);
    }
    if initial_belief.has_bit_at_or_above(model.num_worlds) {
        return Err(ModelError::StateSetHighBitsOutOfBounds {
            context: "static initial_belief".into(),
            num_states: model.num_worlds,
        });
    }
    let active_worlds = initial_belief.iter();
    // Check total observation support on active worlds (fixes B7!).
    for (qi, (_qid, _cost, obs_by_w)) in model.queries.iter().enumerate() {
        if obs_by_w.len() != model.num_worlds {
            return Err(ModelError::TransitionsLenMismatch {
                effect_id: EffectId(qi as u16),
                expected: model.num_worlds,
                got: obs_by_w.len(),
            });
        }
        for &w in &active_worlds {
            if obs_by_w[w.0 as usize].is_empty() {
                return Err(ModelError::PartialSupport {
                    effect_id: EffectId(qi as u16),
                    state: w,
                });
            }
        }
    }

    // Group active worlds by identical full observation signature across all queries.
    let mut groups: BTreeMap<Vec<Vec<ObsId>>, Vec<StateId>> = BTreeMap::new();
    for &w in &active_worlds {
        let sig: Vec<Vec<ObsId>> = model
            .queries
            .iter()
            .map(|(_, _, obs_by_w)| obs_by_w[w.0 as usize].iter().copied().collect())
            .collect();
        groups.entry(sig).or_default().push(w);
    }

    let mut atom_members = Vec::with_capacity(groups.len());
    let mut atom_actions = Vec::with_capacity(groups.len());
    let mut atom_weights = Vec::with_capacity(groups.len());
    let mut instant_unsolvable_atom = None;

    for (atom_idx, (_sig, members)) in groups.into_iter().enumerate() {
        let mut inter: Option<BTreeSet<String>> = None;
        let mut w_sum: u64 = 0;
        for &w in &members {
            let acts = &model.legal_actions[w.0 as usize];
            inter = Some(match inter {
                None => acts.clone(),
                Some(prev) => prev.intersection(acts).cloned().collect(),
            });
            let wt = model
                .weights
                .as_ref()
                .map(|ws| ws[w.0 as usize])
                .unwrap_or(1);
            w_sum = w_sum
                .checked_add(wt)
                .ok_or_else(|| ModelError::ArithmeticOverflow("static atom weight sum".into()))?;
        }
        let acts = inter.unwrap_or_default();
        if acts.is_empty() && instant_unsolvable_atom.is_none() {
            instant_unsolvable_atom = Some(atom_idx);
        }
        atom_members.push(members);
        atom_actions.push(acts);
        atom_weights.push(w_sum);
    }

    let reduced_queries: Vec<(String, u64, Vec<BTreeSet<ObsId>>)> = model
        .queries
        .iter()
        .map(|(qid, cost, obs_by_w)| {
            let reduced_obs = atom_members
                .iter()
                .map(|members| obs_by_w[members[0].0 as usize].clone())
                .collect();
            (qid.clone(), *cost, reduced_obs)
        })
        .collect();

    Ok(StaticAtomQuotient {
        reduced_model: StaticQueryModel {
            num_worlds: atom_members.len(),
            legal_actions: atom_actions,
            weights: Some(atom_weights),
            queries: reduced_queries,
        },
        atom_members,
        instant_unsolvable_atom,
    })
}

/// Result of Pass B (Repaired Paired-Signature Multi-Step Bisimulation Quotient).
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct BisimulationResult<const D: usize> {
    pub quotient_model: KernelModel<D>,
    /// Mapping `old_state -> quotient_block_state`.
    pub state_to_block: Vec<StateId>,
}

/// Pass B: Repaired Paired-Signature Multi-Step Bisimulation Quotient (fixes B1 / F3!).
///
/// Initial partition respects `(s ∈ goal, (s ∈ eff.pre)_{eff ∈ E})`.
/// Refinement preserves the EXACT joint triple `(ObsId, ResidualVec<D>, block[next_s])`
/// so residual-successor correlations (like Codex's swapped-fee witness) are NEVER destroyed!
pub fn bisimulation_quotient<const D: usize>(
    model: &KernelModel<D>,
) -> Result<BisimulationResult<D>, ModelError> {
    model.validate()?;
    let n = model.num_states;

    // Initial signature: (in_goal, pre_membership_vec).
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

    // Partition refinement loop until fixpoint.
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
