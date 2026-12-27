//! Isolated Static Observational Query Module:
//! - Pass A: Static Observational Atom Quotient (strictly scoped to `initial_belief` +
//!   total observation support + O(|B|·|Q|) instant `Unsolvable` witness, fixing B7).
//! - Exact Two-Pass Bellman Static Solver (Pass 1 locks minimax `W*`, Pass 2 minimizes
//!   weighted expected cost under `w_rem`, fixing B6).
//!
//! Deliberately isolated from `KernelModel` / `ModelError` because static terminal-action
//! intersections and world prior weights have distinct semantics from the dynamic 3-primitive kernel.

use crate::model::{MAX_SAFE_HORIZON, ObsId, StateId, StateSet};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

#[derive(Clone, Eq, PartialEq, Debug)]
pub enum StaticQueryError {
    ZeroWorlds,
    TooManyWorlds(usize),
    HorizonExceedsLimit { horizon: u16, limit: u16 },
    LegalActionsLenMismatch { expected: usize, got: usize },
    WeightsLenMismatch { expected: usize, got: usize },
    ZeroTotalWeight,
    EmptyInitialBelief,
    InitialBeliefOutOfBounds { num_worlds: usize },
    DuplicateQueryId(String),
    QueryOutcomesLenMismatch { query_id: String, expected: usize, got: usize },
    PartialSupport { query_id: String, world: StateId },
    NonDeterministicQueryInExpectedPass { query_id: String },
    ArithmeticOverflow(String),
}

impl fmt::Display for StaticQueryError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for StaticQueryError {}

/// Static pure-observation problem (supports deterministic AND bounded overlapping noisy queries).
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct StaticQueryModel {
    pub num_worlds: usize,
    pub legal_actions: Vec<BTreeSet<String>>,
    pub weights: Option<Vec<u64>>,
    /// Queries: `(query_id, cost, possible_outcomes_by_world)`.
    pub queries: Vec<(String, u64, Vec<BTreeSet<ObsId>>)>,
}

/// Result of Pass A (Static Observational Atom Quotient) strictly over `initial_belief`.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct StaticAtomQuotient {
    pub reduced_model: StaticQueryModel,
    pub atom_members: Vec<Vec<StateId>>,
    pub instant_unsolvable_atom: Option<usize>,
}

/// Pass A: Static Observational Atom Quotient (fixes B7 + enforces unique query IDs!).
pub fn static_observational_atom_quotient(
    model: &StaticQueryModel,
    initial_belief: &StateSet,
) -> Result<StaticAtomQuotient, StaticQueryError> {
    if model.num_worlds == 0 {
        return Err(StaticQueryError::ZeroWorlds);
    }
    if model.num_worlds > u16::MAX as usize {
        return Err(StaticQueryError::TooManyWorlds(model.num_worlds));
    }
    if model.legal_actions.len() != model.num_worlds {
        return Err(StaticQueryError::LegalActionsLenMismatch {
            expected: model.num_worlds,
            got: model.legal_actions.len(),
        });
    }
    if let Some(ws) = &model.weights
        && ws.len() != model.num_worlds
    {
        return Err(StaticQueryError::WeightsLenMismatch {
            expected: model.num_worlds,
            got: ws.len(),
        });
    }
    if initial_belief.is_empty() {
        return Err(StaticQueryError::EmptyInitialBelief);
    }
    if initial_belief.has_bit_at_or_above(model.num_worlds) {
        return Err(StaticQueryError::InitialBeliefOutOfBounds {
            num_worlds: model.num_worlds,
        });
    }

    let active_worlds = initial_belief.iter();
    let mut seen_qids = BTreeSet::new();
    for (qid, _cost, obs_by_w) in &model.queries {
        if !seen_qids.insert(qid.as_str()) {
            return Err(StaticQueryError::DuplicateQueryId(qid.clone()));
        }
        if obs_by_w.len() != model.num_worlds {
            return Err(StaticQueryError::QueryOutcomesLenMismatch {
                query_id: qid.clone(),
                expected: model.num_worlds,
                got: obs_by_w.len(),
            });
        }
        for &w in &active_worlds {
            if obs_by_w[w.0 as usize].is_empty() {
                return Err(StaticQueryError::PartialSupport {
                    query_id: qid.clone(),
                    world: w,
                });
            }
        }
    }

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
            w_sum = w_sum.checked_add(wt).ok_or_else(|| {
                StaticQueryError::ArithmeticOverflow("static atom weight sum".into())
            })?;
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

#[derive(Clone, Eq, PartialEq, Debug)]
pub struct StaticTwoPassResult {
    pub worst_cost: u64,
    pub total_weighted_cost: u128,
    pub total_weight: u128,
}

/// Exact Two-Pass Bellman solver for deterministic static query models (fixes B6).
pub fn solve_static_two_pass(
    model: &StaticQueryModel,
    initial_belief: &StateSet,
    horizon: u16,
) -> Result<Option<StaticTwoPassResult>, StaticQueryError> {
    if horizon > MAX_SAFE_HORIZON {
        return Err(StaticQueryError::HorizonExceedsLimit {
            horizon,
            limit: MAX_SAFE_HORIZON,
        });
    }
    let quot = static_observational_atom_quotient(model, initial_belief)?;
    if quot.instant_unsolvable_atom.is_some() {
        return Ok(None);
    }
    let rm = &quot.reduced_model;
    for (qid, _, obs_by_w) in &rm.queries {
        if obs_by_w.iter().any(|s| s.len() != 1) {
            return Err(StaticQueryError::NonDeterministicQueryInExpectedPass {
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
            .ok_or_else(|| StaticQueryError::ArithmeticOverflow("total_weight".into()))?;
    }
    if total_weight == 0 {
        return Err(StaticQueryError::ZeroTotalWeight);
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

    let mut e_memo: BTreeMap<(StateSet, u64, u16), Option<u128>> = BTreeMap::new();
    fn exp_rec(
        rm: &StaticQueryModel,
        weights: &[u64],
        b: StateSet,
        w_rem: u64,
        rem: u16,
        memo: &mut BTreeMap<(StateSet, u64, u16), Option<u128>>,
    ) -> Result<Option<u128>, StaticQueryError> {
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
                .ok_or_else(|| StaticQueryError::ArithmeticOverflow("b_weight".into()))?;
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
            let Some(mut acc) = u128::from(cost).checked_mul(b_weight) else {
                continue;
            };
            let mut ok = true;
            for sub in parts.into_values() {
                match exp_rec(rm, weights, sub, next_w_rem, rem - 1, memo)? {
                    Some(se) => match acc.checked_add(se) {
                        Some(sum) => acc = sum,
                        None => {
                            ok = false;
                            break;
                        }
                    },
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
