//! Core 3-primitive data model `K = (S, E, Φ)` with explicit F11 handoff boundaries,
//! arena-indexed DAG `Policy`, strict validation, checked arithmetic, and canonical digest.

use crate::digest::{ModelDigest, sha256};
use serde::de::{SeqAccess, Visitor};
use serde::ser::SerializeTuple;
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

/// Hard safety limit on horizon depth to guarantee bounded stack/memory usage.
pub const MAX_SAFE_HORIZON: u16 = 256;

/// Compact state index in augmented finite state space `S`.
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug, Serialize, Deserialize)]
pub struct StateId(pub u16);

/// Compact unique effect index in `E`.
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug, Serialize, Deserialize)]
pub struct EffectId(pub u16);

/// Compact observation symbol index in `Σ`.
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug, Serialize, Deserialize)]
pub struct ObsId(pub u16);

/// Arena index of a node inside a `Policy` DAG (prevents O(2^H) strategy-tree cloning blowup).
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug, Serialize, Deserialize)]
pub struct NodeId(pub u32);

/// Explicit capability-handoff boundary identifier (enforces F11 Receiver-Uniformity).
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug, Serialize, Deserialize)]
pub struct BoundaryId(pub u16);

/// Receiver-visible view identifier produced across a `BoundaryId` handoff.
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug, Serialize, Deserialize)]
pub struct ViewId(pub u16);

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

    /// True if any bit is set at index >= `num_states` (catches crafted `Large` words >= 65536).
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

impl<const D: usize> Serialize for ResidualVec<D> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut tup = serializer.serialize_tuple(D)?;
        for &v in &self.0 {
            tup.serialize_element(&v)?;
        }
        tup.end()
    }
}

impl<'de, const D: usize> Deserialize<'de> for ResidualVec<D> {
    fn deserialize<De: Deserializer<'de>>(deserializer: De) -> Result<Self, De::Error> {
        struct ArrVisitor<const N: usize>;
        impl<'de, const N: usize> Visitor<'de> for ArrVisitor<N> {
            type Value = [u64; N];
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(f, "a sequence of {N} u64 residuals")
            }
            fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Self::Value, A::Error> {
                let mut arr = [0u64; N];
                for (i, slot) in arr.iter_mut().enumerate() {
                    *slot = seq
                        .next_element()?
                        .ok_or_else(|| serde::de::Error::invalid_length(i, &self))?;
                }
                if seq.next_element::<u64>()?.is_some() {
                    return Err(serde::de::Error::invalid_length(N + 1, &self));
                }
                Ok(arr)
            }
        }
        deserializer
            .deserialize_tuple(D, ArrVisitor::<D>)
            .map(ResidualVec)
    }
}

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

    /// Componentwise maximum (Max-Plus addition in N1 residual envelopes).
    pub fn max_componentwise(self, rhs: Self) -> Self {
        let mut out = [0u64; D];
        for i in 0..D {
            out[i] = self.0[i].max(rhs.0[i]);
        }
        Self(out)
    }
}

/// Explicit external premise attached to a kernel model and transparently echoed in every verdict.
#[derive(Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug, Serialize, Deserialize)]
pub struct AssumptionRef {
    pub id: String,
    pub description: String,
}

/// Primitive 2: Guarded observation-labelled effect `α = (Pre_α, T_α)`.
/// `transitions[s]` stores all `(ObsId, ResidualVec<D>, next_state)` edges from `StateId(s)`.
///
/// When `handoff_boundary` is `Some(b)`, this effect crosses capability-handoff boundary `b`,
/// and every emitted `ObsId(v)` denotes receiver-visible view `ViewId(v)`. Under F11, all
/// concrete histories arriving at `(b, ViewId(v))` MUST invoke the exact same receiver continuation.
#[derive(Clone, Eq, PartialEq, Debug, Serialize, Deserialize)]
pub struct GuardedEffect<const D: usize> {
    pub id: EffectId,
    /// Diagnostic label ONLY; execution and validation strictly dispatch by `EffectId` (fixes B8).
    pub label: String,
    pub pre: StateSet,
    pub transitions: Vec<Vec<(ObsId, ResidualVec<D>, StateId)>>,
    #[serde(default)]
    pub handoff_boundary: Option<BoundaryId>,
}

impl<const D: usize> GuardedEffect<D> {
    /// Returns true iff every transition sharing the same `ObsId` across ALL `s ∈ pre`
    /// incurs the exact same `ResidualVec<D>`.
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
#[derive(Clone, Eq, PartialEq, Debug, Serialize, Deserialize)]
pub struct KernelModel<const D: usize> {
    pub num_states: usize,
    pub state_labels: Vec<String>,
    pub goal: StateSet,
    pub effects: Vec<GuardedEffect<D>>,
    pub assumptions: Vec<AssumptionRef>,
}

/// Bounded adversarial winning objective `Φ = (G, R_max, H)`.
#[derive(Clone, Eq, PartialEq, Debug, Serialize, Deserialize)]
pub struct Objective<const D: usize> {
    pub initial_belief: StateSet,
    pub residual_caps: ResidualVec<D>,
    pub max_steps: u16,
    pub max_expanded_states: usize,
}

/// Node inside an arena-indexed acyclic `Policy` DAG.
///
/// Crucially, `Handoff` carries NO sender-local `branches` map: receiver continuations MUST
/// dispatch solely through `Policy::receiver_roots[&(boundary, ViewId(obs.0))]`, making
/// F11 strategy-tree history smuggling impossible by construction!
#[derive(Clone, Eq, PartialEq, Debug, Serialize, Deserialize)]
pub enum PolicyNode {
    /// All active states lie in `Goal` within rectangular caps `R_max` and horizon `H`.
    Done,
    /// Execute non-handoff guarded effect `effect_id` and branch strictly on `ObsId`.
    Effect {
        effect_id: EffectId,
        branches: BTreeMap<ObsId, NodeId>,
    },
    /// Cross explicit F11 handoff boundary `boundary` via `effect_id`.
    /// Receiver continuation for emitted `ObsId(v)` is looked up in `Policy::receiver_roots`.
    Handoff {
        effect_id: EffectId,
        boundary: BoundaryId,
    },
}

/// Acyclic strategy DAG with explicit F11 receiver-uniformity dispatch table.
#[derive(Clone, Eq, PartialEq, Debug, Serialize, Deserialize)]
pub struct Policy {
    pub root: NodeId,
    pub nodes: Vec<PolicyNode>,
    #[serde(with = "receiver_roots_serde")]
    pub receiver_roots: BTreeMap<(BoundaryId, ViewId), NodeId>,
}

mod receiver_roots_serde {
    use super::{BoundaryId, NodeId, ViewId};
    use serde::{Deserialize, Deserializer, Serialize, Serializer};
    use std::collections::BTreeMap;

    #[derive(Serialize, Deserialize)]
    struct Entry {
        boundary: BoundaryId,
        view: ViewId,
        node: NodeId,
    }

    pub fn serialize<S: Serializer>(
        map: &BTreeMap<(BoundaryId, ViewId), NodeId>,
        serializer: S,
    ) -> Result<S::Ok, S::Error> {
        let entries: Vec<Entry> = map
            .iter()
            .map(|(&(boundary, view), &node)| Entry {
                boundary,
                view,
                node,
            })
            .collect();
        entries.serialize(serializer)
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(
        deserializer: D,
    ) -> Result<BTreeMap<(BoundaryId, ViewId), NodeId>, D::Error> {
        let entries = Vec::<Entry>::deserialize(deserializer)?;
        let mut map = BTreeMap::new();
        for e in entries {
            map.insert((e.boundary, e.view), e.node);
        }
        Ok(map)
    }
}

impl Policy {
    /// Construct a trivial 1-node `Done` policy.
    pub fn done() -> Self {
        Self {
            root: NodeId(0),
            nodes: vec![PolicyNode::Done],
            receiver_roots: BTreeMap::new(),
        }
    }

    pub fn node(&self, id: NodeId) -> Option<&PolicyNode> {
        self.nodes.get(id.0 as usize)
    }
}

#[derive(Clone, Eq, PartialEq, Debug, Serialize, Deserialize)]
pub enum UnsolvableReason {
    NoWinningStrategyWithinHorizon,
    SecondaryResidualCapInfeasible,
    HandoffReceiverUniformityInfeasible,
}

/// Honest 5-way kernel verdict (zero silent degradation; faithfully echoes `assumptions`).
#[derive(Clone, Eq, PartialEq, Debug, Serialize, Deserialize)]
pub enum KernelVerdict {
    /// Initial belief is already a subset of `Goal` (cost 0).
    SafeDirect { assumptions: Vec<AssumptionRef> },
    /// Exact minimax winning DAG policy within `residual_caps` and `max_steps`.
    SafeWithPlan {
        worst_primary_cost: u64,
        policy: Policy,
        assumptions: Vec<AssumptionRef>,
    },
    /// A winning policy exists respecting secondary caps `cap[1..]`, but its exact
    /// minimum worst-case primary cost exceeds `cap[0]`.
    OverBudget {
        min_required_primary_cost: u64,
        cap: u64,
        assumptions: Vec<AssumptionRef>,
    },
    /// No winning policy exists within `max_steps`, secondary caps, and F11 constraints.
    Unsolvable {
        reason: UnsolvableReason,
        witness_states: Vec<StateId>,
        assumptions: Vec<AssumptionRef>,
    },
    /// Deterministic DP state expansion budget exhausted (fail closed).
    SolverBudgetExceeded {
        expanded: usize,
        limit: usize,
        assumptions: Vec<AssumptionRef>,
    },
}

#[derive(Clone, Eq, PartialEq, Debug)]
pub enum ModelError {
    ZeroDimension,
    ZeroStates,
    TooManyStates(usize),
    HorizonExceedsLimit { horizon: u16, limit: u16 },
    StateLabelsLenMismatch { expected: usize, got: usize },
    StateOutOfBounds { context: String, state: StateId, num_states: usize },
    StateSetHighBitsOutOfBounds { context: String, num_states: usize },
    EmptyInitialBelief,
    DuplicateEffectId(EffectId),
    TransitionsLenMismatch { effect_id: EffectId, expected: usize, got: usize },
    PartialSupport { effect_id: EffectId, state: StateId },
    HandoffRequiresF11Solver { effect_id: EffectId, boundary: BoundaryId },
    ArithmeticOverflow(String),
}

impl fmt::Display for ModelError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for ModelError {}

impl<const D: usize> KernelModel<D> {
    /// Strict model validator enforcing ALL M8.5/M9 input contracts (fixes B7, B8, stack safety).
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
        if obj.max_steps > MAX_SAFE_HORIZON {
            return Err(ModelError::HorizonExceedsLimit {
                horizon: obj.max_steps,
                limit: MAX_SAFE_HORIZON,
            });
        }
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

    pub fn has_handoff_boundaries(&self) -> bool {
        self.effects.iter().any(|e| e.handoff_boundary.is_some())
    }

    pub fn is_obs_determined(&self) -> bool {
        self.effects.iter().all(GuardedEffect::is_obs_determined)
    }

    pub fn effect_by_id(&self, id: EffectId) -> Option<&GuardedEffect<D>> {
        self.effects.iter().find(|e| e.id == id)
    }

    /// Canonical deterministic byte encoding of the semantic model (independent of effect/edge ordering,
    /// diagnostic labels excluded so pure renames don't alter semantic identity while assumptions are bound).
    pub fn canonical_semantic_bytes(&self) -> Vec<u8> {
        let mut buf = Vec::new();
        buf.extend_from_slice(b"MNEME-KERNEL-V2\0");
        buf.extend_from_slice(&(D as u32).to_le_bytes());
        buf.extend_from_slice(&(self.num_states as u32).to_le_bytes());

        let goal_states = self.goal.iter();
        buf.extend_from_slice(&(goal_states.len() as u32).to_le_bytes());
        for s in goal_states {
            buf.extend_from_slice(&s.0.to_le_bytes());
        }

        let mut effects_sorted: Vec<&GuardedEffect<D>> = self.effects.iter().collect();
        effects_sorted.sort_by_key(|e| e.id);
        buf.extend_from_slice(&(effects_sorted.len() as u32).to_le_bytes());
        for eff in effects_sorted {
            buf.extend_from_slice(&eff.id.0.to_le_bytes());
            match eff.handoff_boundary {
                None => buf.push(0),
                Some(b) => {
                    buf.push(1);
                    buf.extend_from_slice(&b.0.to_le_bytes());
                }
            }
            let pre_states = eff.pre.iter();
            buf.extend_from_slice(&(pre_states.len() as u32).to_le_bytes());
            for s in pre_states {
                buf.extend_from_slice(&s.0.to_le_bytes());
                let mut edges = eff.transitions[s.0 as usize].clone();
                edges.sort();
                edges.dedup();
                buf.extend_from_slice(&(edges.len() as u32).to_le_bytes());
                for (obs, res, ns) in edges {
                    buf.extend_from_slice(&obs.0.to_le_bytes());
                    for &v in &res.0 {
                        buf.extend_from_slice(&v.to_le_bytes());
                    }
                    buf.extend_from_slice(&ns.0.to_le_bytes());
                }
            }
        }

        let mut assumptions_sorted = self.assumptions.clone();
        assumptions_sorted.sort();
        buf.extend_from_slice(&(assumptions_sorted.len() as u32).to_le_bytes());
        for a in assumptions_sorted {
            buf.extend_from_slice(&(a.id.len() as u32).to_le_bytes());
            buf.extend_from_slice(a.id.as_bytes());
            buf.extend_from_slice(&(a.description.len() as u32).to_le_bytes());
            buf.extend_from_slice(a.description.as_bytes());
        }
        buf
    }

    /// Cryptographic SHA-256 semantic digest of this model (F13 zero-trust binding).
    pub fn digest(&self) -> ModelDigest {
        ModelDigest(sha256(&self.canonical_semantic_bytes()))
    }
}
