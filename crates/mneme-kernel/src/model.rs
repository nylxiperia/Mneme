//! Core 3-primitive data model `K = (S, E, Φ)` with strict validation and checked arithmetic.

use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

/// Compact state index in augmented finite state space `S`.
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug, Serialize, Deserialize)]
pub struct StateId(pub u16);

/// Compact unique effect index in `E`.
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug, Serialize, Deserialize)]
pub struct EffectId(pub u16);

/// Compact observation symbol index in `Σ`.
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug, Serialize, Deserialize)]
pub struct ObsId(pub u16);

/// Compact set of `StateId`s: zero-allocation `u64` fast path for `num_states <= 64`,
/// seamless `Vec<u64>` backing for larger state spaces (always canonicalized on semantic ops).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum StateSet {
    Small(u64),
    Large(Vec<u64>),
}

impl StateSet {
    fn canonical_words(&self) -> &[u64] {
        match self {
            StateSet::Small(b) => std::slice::from_ref(b),
            StateSet::Large(w) => {
                let mut end = w.len();
                while end > 0 && w[end - 1] == 0 {
                    end -= 1;
                }
                &w[..end]
            }
        }
    }

    fn effective_words(&self) -> &[u64] {
        match self {
            StateSet::Small(b) if *b == 0 => &[],
            StateSet::Small(b) => std::slice::from_ref(b),
            StateSet::Large(_) => self.canonical_words(),
        }
    }
}

impl PartialEq for StateSet {
    fn eq(&self, other: &Self) -> bool {
        self.effective_words() == other.effective_words()
    }
}

impl Eq for StateSet {}

impl PartialOrd for StateSet {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for StateSet {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.effective_words().cmp(other.effective_words())
    }
}

impl std::hash::Hash for StateSet {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.effective_words().hash(state);
    }
}

impl StateSet {
    pub fn empty(num_states: usize) -> Self {
        if num_states <= 64 {
            StateSet::Small(0)
        } else {
            StateSet::Large(vec![0; num_states.div_ceil(64)])
        }
    }

    pub fn full(num_states: usize) -> Self {
        let mut s = Self::empty(num_states);
        for i in 0..num_states {
            s.insert(StateId(i as u16));
        }
        s
    }

    pub fn from_states(num_states: usize, states: impl IntoIterator<Item = StateId>) -> Self {
        let mut s = Self::empty(num_states);
        for st in states {
            s.insert(st);
        }
        s
    }

    pub fn insert(&mut self, state: StateId) {
        let idx = state.0 as usize;
        match self {
            StateSet::Small(bits) if idx < 64 => {
                *bits |= 1u64 << idx;
            }
            StateSet::Small(bits) => {
                let mut words = vec![0u64; (idx + 1).div_ceil(64)];
                words[0] = *bits;
                words[idx / 64] |= 1u64 << (idx % 64);
                *self = StateSet::Large(words);
            }
            StateSet::Large(words) => {
                let word = idx / 64;
                if word >= words.len() {
                    words.resize(word + 1, 0);
                }
                words[word] |= 1u64 << (idx % 64);
            }
        }
    }

    pub fn contains(&self, state: StateId) -> bool {
        let idx = state.0 as usize;
        match self {
            StateSet::Small(bits) => idx < 64 && ((*bits & (1u64 << idx)) != 0),
            StateSet::Large(words) => words
                .get(idx / 64)
                .is_some_and(|w| (*w & (1u64 << (idx % 64))) != 0),
        }
    }

    pub fn is_empty(&self) -> bool {
        match self {
            StateSet::Small(bits) => *bits == 0,
            StateSet::Large(words) => words.iter().all(|&w| w == 0),
        }
    }

    pub fn len(&self) -> usize {
        match self {
            StateSet::Small(bits) => bits.count_ones() as usize,
            StateSet::Large(words) => words.iter().map(|w| w.count_ones() as usize).sum(),
        }
    }

    pub fn is_subset_of(&self, other: &Self) -> bool {
        match (self, other) {
            (StateSet::Small(a), StateSet::Small(b)) => (*a & !*b) == 0,
            (StateSet::Small(a), StateSet::Large(b)) => {
                let b0 = b.first().copied().unwrap_or(0);
                (*a & !b0) == 0
            }
            (StateSet::Large(a), StateSet::Small(b)) => {
                if a.iter().skip(1).any(|&w| w != 0) {
                    return false;
                }
                let a0 = a.first().copied().unwrap_or(0);
                (a0 & !*b) == 0
            }
            (StateSet::Large(a), StateSet::Large(b)) => {
                for (i, &aw) in a.iter().enumerate() {
                    let bw = b.get(i).copied().unwrap_or(0);
                    if (aw & !bw) != 0 {
                        return false;
                    }
                }
                true
            }
        }
    }

    pub fn iter(&self) -> Vec<StateId> {
        let mut out = Vec::with_capacity(self.len());
        match self {
            &StateSet::Small(mut bits) => {
                while bits != 0 {
                    let tz = bits.trailing_zeros() as u16;
                    out.push(StateId(tz));
                    bits &= bits - 1;
                }
            }
            StateSet::Large(words) => {
                for (wi, &word) in words.iter().enumerate() {
                    let mut w = word;
                    let base = wi.saturating_mul(64);
                    while w != 0 {
                        let tz = w.trailing_zeros() as usize;
                        if let Ok(id) = u16::try_from(base.saturating_add(tz)) {
                            out.push(StateId(id));
                        }
                        w &= w - 1;
                    }
                }
            }
        }
        out
    }

    /// True if any bit is set at index >= `num_states` (catches crafted `Large` words >= 65536!).
    pub fn has_bit_at_or_above(&self, num_states: usize) -> bool {
        match self {
            &StateSet::Small(bits) => {
                if num_states >= 64 {
                    false
                } else {
                    (bits >> num_states) != 0
                }
            }
            StateSet::Large(words) => {
                for (wi, &word) in words.iter().enumerate() {
                    if word == 0 {
                        continue;
                    }
                    let word_start = wi.saturating_mul(64);
                    if word_start >= num_states {
                        return true;
                    }
                    let limit_in_word = num_states - word_start;
                    if limit_in_word < 64 && (word >> limit_in_word) != 0 {
                        return true;
                    }
                }
                false
            }
        }
    }

    /// Normalize canonical representation (trim trailing zero words in `Large`).
    pub fn normalize(&mut self) {
        if let StateSet::Large(words) = self {
            while words.len() > 1 && words.last() == Some(&0) {
                words.pop();
            }
            if words.len() <= 1 {
                let w0 = words.first().copied().unwrap_or(0);
                *self = StateSet::Small(w0);
            }
        }
    }
}

/// Fixed-dimension non-negative residual vector (`R = N^D`, coord 0 = primary scalar cost).
/// ALL additions use `checked_add` — saturating arithmetic is strictly forbidden (fixes B8).
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug)]
pub struct ResidualVec<const D: usize>(pub [u64; D]);

impl<const D: usize> ResidualVec<D> {
    pub const fn zero() -> Self {
        Self([0; D])
    }

    pub const fn primary(&self) -> u64 {
        if D == 0 { 0 } else { self.0[0] }
    }

    pub fn checked_add(self, rhs: Self) -> Option<Self> {
        let mut out = [0u64; D];
        for i in 0..D {
            out[i] = self.0[i].checked_add(rhs.0[i])?;
        }
        Some(Self(out))
    }

    pub fn checked_sub(self, rhs: Self) -> Option<Self> {
        let mut out = [0u64; D];
        for i in 0..D {
            out[i] = self.0[i].checked_sub(rhs.0[i])?;
        }
        Some(Self(out))
    }

    /// Componentwise partial order `self <= rhs` (rectangular box admissibility).
    pub fn leq(&self, rhs: &Self) -> bool {
        for i in 0..D {
            if self.0[i] > rhs.0[i] {
                return false;
            }
        }
        true
    }
}

/// Explicit external premise attached to a kernel model and transparently echoed in verdicts.
#[derive(Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug, Serialize, Deserialize)]
pub struct AssumptionRef {
    pub id: String,
    pub description: String,
}

/// Primitive 2: Guarded observation-labelled effect `α = (Pre_α, T_α)`.
/// `transitions[s]` stores all `(ObsId, ResidualVec<D>, next_state)` edges from `StateId(s)`.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct GuardedEffect<const D: usize> {
    pub id: EffectId,
    /// Diagnostic label ONLY; execution and validation strictly dispatch by `EffectId` (fixes B8).
    pub label: String,
    pub pre: StateSet,
    pub transitions: Vec<Vec<(ObsId, ResidualVec<D>, StateId)>>,
}

impl<const D: usize> GuardedEffect<D> {
    /// Returns true iff every transition sharing the same `ObsId` across ALL `s ∈ pre`
    /// incurs the exact same `ResidualVec<D>` (sufficient condition for lossless Fast Path).
    pub fn is_obs_determined(&self) -> bool {
        let mut seen: BTreeMap<ObsId, ResidualVec<D>> = BTreeMap::new();
        for s in self.pre.iter() {
            if let Some(edges) = self.transitions.get(s.0 as usize) {
                for &(obs, res, _) in edges {
                    if let Some(&prev) = seen.get(&obs) {
                        if prev != res {
                            return false;
                        }
                    } else {
                        seen.insert(obs, res);
                    }
                }
            }
        }
        true
    }
}

/// Complete 3-primitive kernel instance `K = (S, E, Φ_goal)`.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct KernelModel<const D: usize> {
    pub num_states: usize,
    pub state_labels: Vec<String>,
    pub goal: StateSet,
    pub effects: Vec<GuardedEffect<D>>,
    pub assumptions: Vec<AssumptionRef>,
}

/// Bounded adversarial winning objective `Φ = (G, R_max, H)`.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct Objective<const D: usize> {
    pub initial_belief: StateSet,
    pub residual_caps: ResidualVec<D>,
    pub max_steps: u16,
    pub max_expanded_states: usize,
}

/// Executable strategy tree returned by the solver and audited by the pathwise verifier.
#[derive(Clone, Eq, PartialEq, Debug, Serialize, Deserialize)]
pub enum StrategyNode {
    /// All active states lie in `Goal` within rectangular caps `R_max`.
    Done,
    /// Execute guarded effect `effect_id` and branch strictly on observed `ObsId`.
    Effect {
        effect_id: EffectId,
        branches: BTreeMap<ObsId, StrategyNode>,
    },
}

#[derive(Clone, Eq, PartialEq, Debug, Serialize, Deserialize)]
pub enum UnsolvableReason {
    NoWinningStrategyWithinHorizon,
    StaticAtomEmptyIntersection,
    SecondaryResidualCapInfeasible,
}

/// Honest 5-way kernel verdict (zero silent degradation).
#[derive(Clone, Eq, PartialEq, Debug)]
pub enum KernelVerdict<const D: usize> {
    /// Initial belief is already a subset of `Goal` (cost 0).
    SafeDirect,
    /// Exact minimax winning strategy within `residual_caps` and `max_steps`.
    SafeWithPlan {
        worst_primary_cost: u64,
        plan: StrategyNode,
    },
    /// A winning strategy exists respecting secondary caps `cap[1..]`, but its exact
    /// minimum worst-case primary cost exceeds `cap[0]`.
    OverBudget {
        min_required_primary_cost: u64,
        cap: u64,
    },
    /// No winning strategy exists within `max_steps` and secondary caps.
    Unsolvable {
        reason: UnsolvableReason,
        witness_states: Vec<StateId>,
    },
    /// Deterministic DP state expansion budget exhausted (fail closed).
    SolverBudgetExceeded { expanded: usize, limit: usize },
}

#[derive(Clone, Eq, PartialEq, Debug)]
pub enum ModelError {
    ZeroDimension,
    ZeroStates,
    TooManyStates(usize),
    StateLabelsLenMismatch { expected: usize, got: usize },
    StateOutOfBounds { context: String, state: StateId, num_states: usize },
    StateSetHighBitsOutOfBounds { context: String, num_states: usize },
    EmptyInitialBelief,
    DuplicateEffectId(EffectId),
    TransitionsLenMismatch { effect_id: EffectId, expected: usize, got: usize },
    PartialSupport { effect_id: EffectId, state: StateId },
    NotObsDetermined,
    LegalActionsLenMismatch { expected: usize, got: usize },
    WeightsLenMismatch { expected: usize, got: usize },
    ArithmeticOverflow(String),
    NonDeterministicQueryInExpectedPass { query_id: String },
}

impl fmt::Display for ModelError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for ModelError {}

impl<const D: usize> KernelModel<D> {
    /// Strict model validator enforcing ALL M8.5 input contracts (fixes B7 & B8!).
    pub fn validate(&self) -> Result<(), ModelError> {
        if D == 0 {
            return Err(ModelError::ZeroDimension);
        }
        if self.num_states == 0 {
            return Err(ModelError::ZeroStates);
        }
        if self.num_states > u16::MAX as usize {
            return Err(ModelError::TooManyStates(self.num_states));
        }
        if !self.state_labels.is_empty() && self.state_labels.len() != self.num_states {
            return Err(ModelError::StateLabelsLenMismatch {
                expected: self.num_states,
                got: self.state_labels.len(),
            });
        }
        if self.goal.has_bit_at_or_above(self.num_states) {
            return Err(ModelError::StateSetHighBitsOutOfBounds {
                context: "goal".into(),
                num_states: self.num_states,
            });
        }
        let mut seen_ids = BTreeSet::new();
        for eff in &self.effects {
            if !seen_ids.insert(eff.id) {
                return Err(ModelError::DuplicateEffectId(eff.id));
            }
            if eff.transitions.len() != self.num_states {
                return Err(ModelError::TransitionsLenMismatch {
                    effect_id: eff.id,
                    expected: self.num_states,
                    got: eff.transitions.len(),
                });
            }
            if eff.pre.has_bit_at_or_above(self.num_states) {
                return Err(ModelError::StateSetHighBitsOutOfBounds {
                    context: format!("effect {:?} pre", eff.id),
                    num_states: self.num_states,
                });
            }
            for s in eff.pre.iter() {
                if eff.transitions[s.0 as usize].is_empty() {
                    return Err(ModelError::PartialSupport {
                        effect_id: eff.id,
                        state: s,
                    });
                }
            }
            for (src, edges) in eff.transitions.iter().enumerate() {
                for &(_, _, next_s) in edges {
                    if (next_s.0 as usize) >= self.num_states {
                        return Err(ModelError::StateOutOfBounds {
                            context: format!("effect {:?} transition from {src}", eff.id),
                            state: next_s,
                            num_states: self.num_states,
                        });
                    }
                }
            }
        }
        Ok(())
    }

    pub fn validate_with_objective(&self, obj: &Objective<D>) -> Result<(), ModelError> {
        self.validate()?;
        if obj.initial_belief.is_empty() {
            return Err(ModelError::EmptyInitialBelief);
        }
        if obj.initial_belief.has_bit_at_or_above(self.num_states) {
            return Err(ModelError::StateSetHighBitsOutOfBounds {
                context: "initial_belief".into(),
                num_states: self.num_states,
            });
        }
        Ok(())
    }

    /// True iff EVERY effect in this model has observation-determined residuals `r = r(eff, obs)`.
    /// Computed strictly from transitions (never relies on an unverified caller flag!).
    pub fn is_obs_determined(&self) -> bool {
        self.effects.iter().all(GuardedEffect::is_obs_determined)
    }

    pub fn effect_by_id(&self, id: EffectId) -> Option<&GuardedEffect<D>> {
        self.effects.iter().find(|e| e.id == id)
    }
}
