//! M7 Generalized Multi-Valued & Cross-Effect L4 Epistemic Fulfillment Conservation Engine.
//!
//! Extends Mneme's 2-World Observational Indistinguishability theory beyond single-effect
//! binary `{NotApplied, Committed}` domains to:
//! - Finite multi-stage lifecycles per item (e.g., `NotApplied / Authorized / Captured / Refunded`)
//! - Cross-effect coupled invariants (`lhs_effect[k] == S_a => rhs_effect[k] == S_b`, mutual exclusion)
//! - Exact multi-bit information lower bounds (`ceil(log2(|ReqProfiles|))`)
//! - Minimal cross-effect pre-fetch witness synthesis via shared excluded-backtrack Branch-and-Bound
//! - Optional `oxidd` BCDD bit-blasted symbolic solver (`#[cfg(feature = "symbolic-l4")]`) for
//!   large multi-valued state spaces exceeding explicit enumeration budgets.

use crate::ir::{EffectId, EffectKind, FrozenVow, FutureCommitment, Program, Val};
use crate::ledger::{JournalEvent, JournalEventType, SnapshotBundle};
use crate::verify::hitting_set::solve_edges_bnb;
use crate::verify::types::PreFetchQuery;
use schemars::JsonSchema;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

pub const DEFAULT_MAX_MULTIVALUED_WORLDS: usize = 65_536;
const MAX_MV_HITTING_PAIRS: usize = 250_000;
const MAX_MV_BNB_NODES: usize = 200_000;

/// Single finite-domain state variable `(effect, item_key)` with ordered domain `states` (`2 <= states.len() <= 16`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub struct StateVarSpec {
    pub effect: EffectId,
    pub item_key: String,
    pub states: Vec<String>,
    pub query_effect: Option<EffectId>,
}

impl StateVarSpec {
    pub fn label(&self) -> String {
        format!("{}:{}", self.effect.0, self.item_key)
    }

    pub fn state_index(&self, name: &str) -> Option<usize> {
        self.states.iter().position(|s| s == name)
    }
}

/// Structural, persisted-fact, aggregate, or cross-effect constraint on candidate worlds.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum DomainConstraint {
    FixedState {
        var_idx: usize,
        state_idx: usize,
    },
    ExactStateCount {
        var_indices: Vec<usize>,
        state_idx: usize,
        count: usize,
    },
    /// Cross-effect or intra-effect implication: `w[lhs_var] == lhs_state => w[rhs_var] == rhs_state`.
    ImpliesState {
        lhs_var: usize,
        lhs_state: usize,
        rhs_var: usize,
        rhs_state: usize,
    },
    /// Mutual exclusion: `!(w[var_a] == state_a && w[var_b] == state_b)`.
    ForbidPair {
        var_a: usize,
        state_a: usize,
        var_b: usize,
        state_b: usize,
    },
}

/// Future fulfillment requirement mapping a world's state to a required action name.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum MultiValuedFutureEvent {
    /// Action depends on one multi-state variable (e.g. `cancel(ord-3)` -> `NO_OP | VOID_AUTH | REFUND | ALREADY_REFUNDED`).
    PerVarAction {
        event_name: String,
        var_idx: usize,
        action_by_state: Vec<String>,
    },
    /// Action depends jointly on two variables across effects (e.g. `fulfill(ord-3)` on `(payment, inventory)`).
    CoupledPairAction {
        event_name: String,
        var_a: usize,
        var_b: usize,
        action_by_pair: BTreeMap<(usize, usize), String>,
        default_action: String,
    },
}

impl MultiValuedFutureEvent {
    fn required_action(&self, world: &[u8]) -> &str {
        match self {
            MultiValuedFutureEvent::PerVarAction {
                var_idx,
                action_by_state,
                ..
            } => {
                let s = world[*var_idx] as usize;
                action_by_state
                    .get(s)
                    .map(String::as_str)
                    .unwrap_or("UNKNOWN_ACTION")
            }
            MultiValuedFutureEvent::CoupledPairAction {
                var_a,
                var_b,
                action_by_pair,
                default_action,
                ..
            } => {
                let pair = (world[*var_a] as usize, world[*var_b] as usize);
                action_by_pair
                    .get(&pair)
                    .map(String::as_str)
                    .unwrap_or(default_action.as_str())
            }
        }
    }

    fn event_name(&self) -> &str {
        match self {
            MultiValuedFutureEvent::PerVarAction { event_name, .. }
            | MultiValuedFutureEvent::CoupledPairAction { event_name, .. } => event_name,
        }
    }
}

/// Multi-valued 2-world observational indistinguishability counterexample.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub struct MultiValuedWitness {
    pub future_event: String,
    pub world_1: BTreeMap<String, String>,
    pub world_2: BTreeMap<String, String>,
    pub required_action_w1: String,
    pub required_action_w2: String,
    pub indistinguishable_world_count: usize,
    pub additional_bits_required: u32,
    pub total_bits_required: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MultiValuedL4Outcome {
    SufficientExact {
        worlds_checked: usize,
        engine: &'static str,
    },
    MigrateWithPreFetch {
        plan: Vec<PreFetchQuery>,
        is_minimal: bool,
        worlds_checked: usize,
        engine: &'static str,
    },
    CollisionUnresolvable {
        witness: MultiValuedWitness,
    },
    Inconsistent {
        reason: String,
    },
    BudgetExceeded {
        reason: String,
    },
}

fn ceil_log2(n: usize) -> u32 {
    if n <= 1 {
        0
    } else {
        usize::BITS - (n - 1).leading_zeros()
    }
}

fn validate_model(
    vars: &[StateVarSpec],
    constraints: &[DomainConstraint],
    events: &[MultiValuedFutureEvent],
    retained_obs_vars: &[usize],
    old_queryable_vars: &[usize],
) -> Result<(), String> {
    if vars.is_empty() {
        return Err("L4_MV_EMPTY_VARS: no state variables specified".to_string());
    }
    for (i, v) in vars.iter().enumerate() {
        if v.states.len() < 2 || v.states.len() > 16 {
            return Err(format!(
                "L4_MV_INVALID_DOMAIN: var #{i} `{}` domain size {} must be in 2..=16",
                v.label(),
                v.states.len()
            ));
        }
        let mut uniq = BTreeSet::new();
        for s in &v.states {
            if s.is_empty() || !uniq.insert(s.as_str()) {
                return Err(format!(
                    "L4_MV_DUPLICATE_OR_EMPTY_STATE: var #{i} `{}` has duplicate or empty state `{s}`",
                    v.label()
                ));
            }
        }
    }
    for &vi in retained_obs_vars {
        if vi >= vars.len() {
            return Err(format!(
                "L4_MV_INVALID_OBS_VAR: retained_obs_vars index {vi} out of bounds (vars={})",
                vars.len()
            ));
        }
    }
    for &vi in old_queryable_vars {
        if vi >= vars.len() {
            return Err(format!(
                "L4_MV_INVALID_QUERY_VAR: old_queryable_vars index {vi} out of bounds (vars={})",
                vars.len()
            ));
        }
    }
    for c in constraints {
        match c {
            DomainConstraint::FixedState { var_idx, state_idx } => {
                if *var_idx >= vars.len() || *state_idx >= vars[*var_idx].states.len() {
                    return Err(format!("L4_MV_INVALID_CONSTRAINT: FixedState({var_idx}, {state_idx}) out of bounds"));
                }
            }
            DomainConstraint::ExactStateCount {
                var_indices,
                state_idx,
                count,
            } => {
                if *count > var_indices.len() {
                    return Err(format!(
                        "L4_MV_INCONSISTENT_COUNT: count={count} exceeds {} variables",
                        var_indices.len()
                    ));
                }
                for &vi in var_indices {
                    if vi >= vars.len() || *state_idx >= vars[vi].states.len() {
                        return Err(format!("L4_MV_INVALID_CONSTRAINT: ExactStateCount var {vi} state {state_idx} out of bounds"));
                    }
                }
            }
            DomainConstraint::ImpliesState {
                lhs_var,
                lhs_state,
                rhs_var,
                rhs_state,
            } => {
                if *lhs_var >= vars.len()
                    || *lhs_state >= vars[*lhs_var].states.len()
                    || *rhs_var >= vars.len()
                    || *rhs_state >= vars[*rhs_var].states.len()
                {
                    return Err("L4_MV_INVALID_CONSTRAINT: ImpliesState out of bounds".to_string());
                }
            }
            DomainConstraint::ForbidPair {
                var_a,
                state_a,
                var_b,
                state_b,
            } => {
                if *var_a >= vars.len()
                    || *state_a >= vars[*var_a].states.len()
                    || *var_b >= vars.len()
                    || *state_b >= vars[*var_b].states.len()
                {
                    return Err("L4_MV_INVALID_CONSTRAINT: ForbidPair out of bounds".to_string());
                }
            }
        }
    }
    for ev in events {
        match ev {
            MultiValuedFutureEvent::PerVarAction {
                var_idx,
                action_by_state,
                ..
            } => {
                if *var_idx >= vars.len() || action_by_state.len() != vars[*var_idx].states.len() {
                    return Err(format!(
                        "L4_MV_INVALID_EVENT: `{}` var/action length mismatch",
                        ev.event_name()
                    ));
                }
            }
            MultiValuedFutureEvent::CoupledPairAction { var_a, var_b, .. } => {
                if *var_a >= vars.len() || *var_b >= vars.len() {
                    return Err(format!(
                        "L4_MV_INVALID_EVENT: `{}` var index out of bounds",
                        ev.event_name()
                    ));
                }
            }
        }
    }
    Ok(())
}

/// Propagate deterministic unit constraints (`FixedState`, `ImpliesState`, `ForbidPair`) to tighten
/// per-variable domains BEFORE enumeration so cross-effect implications collapse redundant states
/// immediately without explosion!
fn tighten_domains(
    vars: &[StateVarSpec],
    constraints: &[DomainConstraint],
) -> Result<Vec<Vec<u8>>, String> {
    let mut allowed: Vec<u16> = vars
        .iter()
        .map(|v| ((1u32 << v.states.len()) - 1) as u16)
        .collect();

    for c in constraints {
        if let DomainConstraint::FixedState { var_idx, state_idx } = c {
            let bit = 1u16 << *state_idx;
            allowed[*var_idx] &= bit;
            if allowed[*var_idx] == 0 {
                return Err(format!(
                    "L4_MV_INCONSISTENT_FACTS: conflicting FixedState on `{}`",
                    vars[*var_idx].label()
                ));
            }
        }
    }

    // Fixed-point unit propagation over ImpliesState and ForbidPair
    loop {
        let mut changed = false;
        for c in constraints {
            match c {
                DomainConstraint::ImpliesState {
                    lhs_var,
                    lhs_state,
                    rhs_var,
                    rhs_state,
                } => {
                    let lhs_bit = 1u16 << *lhs_state;
                    let rhs_bit = 1u16 << *rhs_state;
                    // If lhs is forced to lhs_state, force rhs to rhs_state
                    if allowed[*lhs_var] == lhs_bit {
                        let next = allowed[*rhs_var] & rhs_bit;
                        if next == 0 {
                            return Err(format!(
                                "L4_MV_INCONSISTENT_IMPLICATION: `{}`={} contradicts `{}`={}",
                                vars[*lhs_var].label(),
                                vars[*lhs_var].states[*lhs_state],
                                vars[*rhs_var].label(),
                                vars[*rhs_var].states[*rhs_state]
                            ));
                        }
                        if next != allowed[*rhs_var] {
                            allowed[*rhs_var] = next;
                            changed = true;
                        }
                    }
                    // Contrapositive: if rhs_state is forbidden, forbid lhs_state
                    if (allowed[*rhs_var] & rhs_bit) == 0 && (allowed[*lhs_var] & lhs_bit) != 0 {
                        let next = allowed[*lhs_var] & !lhs_bit;
                        if next == 0 {
                            return Err(format!(
                                "L4_MV_INCONSISTENT_CONTRAPOSITIVE: `{}` has no valid state",
                                vars[*lhs_var].label()
                            ));
                        }
                        allowed[*lhs_var] = next;
                        changed = true;
                    }
                }
                DomainConstraint::ForbidPair {
                    var_a,
                    state_a,
                    var_b,
                    state_b,
                } => {
                    let bit_a = 1u16 << *state_a;
                    let bit_b = 1u16 << *state_b;
                    if allowed[*var_a] == bit_a && (allowed[*var_b] & bit_b) != 0 {
                        let next = allowed[*var_b] & !bit_b;
                        if next == 0 {
                            return Err(format!(
                                "L4_MV_INCONSISTENT_FORBID: `{}` has no valid state",
                                vars[*var_b].label()
                            ));
                        }
                        allowed[*var_b] = next;
                        changed = true;
                    }
                    if allowed[*var_b] == bit_b && (allowed[*var_a] & bit_a) != 0 {
                        let next = allowed[*var_a] & !bit_a;
                        if next == 0 {
                            return Err(format!(
                                "L4_MV_INCONSISTENT_FORBID: `{}` has no valid state",
                                vars[*var_a].label()
                            ));
                        }
                        allowed[*var_a] = next;
                        changed = true;
                    }
                }
                _ => {}
            }
        }
        if !changed {
            break;
        }
    }

    Ok(allowed
        .into_iter()
        .map(|mask| {
            (0..16u8)
                .filter(|&b| ((mask >> b) & 1) == 1)
                .collect::<Vec<u8>>()
        })
        .collect())
}

fn satisfies_partial_constraints(
    assigned_len: usize,
    cur: &[u8],
    constraints: &[DomainConstraint],
) -> bool {
    for c in constraints {
        match c {
            DomainConstraint::FixedState { var_idx, state_idx } => {
                if *var_idx < assigned_len && cur[*var_idx] as usize != *state_idx {
                    return false;
                }
            }
            DomainConstraint::ImpliesState {
                lhs_var,
                lhs_state,
                rhs_var,
                rhs_state,
            } => {
                if *lhs_var < assigned_len
                    && *rhs_var < assigned_len
                    && cur[*lhs_var] as usize == *lhs_state
                    && cur[*rhs_var] as usize != *rhs_state
                {
                    return false;
                }
            }
            DomainConstraint::ForbidPair {
                var_a,
                state_a,
                var_b,
                state_b,
            } => {
                if *var_a < assigned_len
                    && *var_b < assigned_len
                    && cur[*var_a] as usize == *state_a
                    && cur[*var_b] as usize == *state_b
                {
                    return false;
                }
            }
            DomainConstraint::ExactStateCount {
                var_indices,
                state_idx,
                count,
            } => {
                let mut seen = 0usize;
                let mut remaining = 0usize;
                for &vi in var_indices {
                    if vi < assigned_len {
                        if cur[vi] as usize == *state_idx {
                            seen += 1;
                        }
                    } else {
                        remaining += 1;
                    }
                }
                if seen > *count || seen + remaining < *count {
                    return false;
                }
            }
        }
    }
    true
}

fn enumerate_valid_worlds(
    domains: &[Vec<u8>],
    constraints: &[DomainConstraint],
    max_worlds: usize,
) -> Result<Vec<Vec<u8>>, ()> {
    let n = domains.len();
    let mut worlds = Vec::new();
    let mut cur = vec![0u8; n];

    fn dfs(
        pos: usize,
        domains: &[Vec<u8>],
        constraints: &[DomainConstraint],
        max_worlds: usize,
        cur: &mut [u8],
        worlds: &mut Vec<Vec<u8>>,
    ) -> Result<(), ()> {
        if pos == domains.len() {
            if worlds.len() >= max_worlds {
                return Err(());
            }
            worlds.push(cur.to_vec());
            return Ok(());
        }
        for &val in &domains[pos] {
            cur[pos] = val;
            if satisfies_partial_constraints(pos + 1, cur, constraints) {
                dfs(pos + 1, domains, constraints, max_worlds, cur, worlds)?;
            }
        }
        Ok(())
    }

    dfs(0, domains, constraints, max_worlds, &mut cur, &mut worlds)?;
    Ok(worlds)
}

fn world_to_named_map(world: &[u8], vars: &[StateVarSpec]) -> BTreeMap<String, String> {
    vars.iter()
        .enumerate()
        .map(|(i, v)| {
            let s_name = v
                .states
                .get(world[i] as usize)
                .cloned()
                .unwrap_or_else(|| format!("state#{}", world[i]));
            (v.label(), s_name)
        })
        .collect()
}

fn find_mv_collision(
    worlds: &[Vec<u8>],
    vars: &[StateVarSpec],
    events: &[MultiValuedFutureEvent],
    obs_vars: &[usize],
) -> Option<MultiValuedWitness> {
    let mut classes: BTreeMap<Vec<u8>, Vec<usize>> = BTreeMap::new();
    for (wi, w) in worlds.iter().enumerate() {
        let sig: Vec<u8> = obs_vars.iter().map(|&vi| w[vi]).collect();
        classes.entry(sig).or_default().push(wi);
    }

    let mut found: Option<(usize, usize, usize, usize)> = None;
    'outer: for idxs in classes.values() {
        if idxs.len() < 2 {
            continue;
        }
        for (ei, ev) in events.iter().enumerate() {
            let first_wi = idxs[0];
            let a1 = ev.required_action(&worlds[first_wi]);
            if let Some(&second_wi) = idxs[1..]
                .iter()
                .find(|&&wi| ev.required_action(&worlds[wi]) != a1)
            {
                found = Some((idxs.len(), ei, first_wi, second_wi));
                break 'outer;
            }
        }
    }

    let (class_size, ei, wi1, wi2) = found?;
    let ev = &events[ei];

    let mut global_profiles: BTreeSet<Vec<&str>> = BTreeSet::new();
    for w in worlds {
        global_profiles.insert(events.iter().map(|e| e.required_action(w)).collect());
    }
    let total_bits = ceil_log2(global_profiles.len());

    let mut max_class_profiles = 1usize;
    for idxs in classes.values() {
        let mut profs: BTreeSet<Vec<&str>> = BTreeSet::new();
        for &wi in idxs {
            profs.insert(events.iter().map(|e| e.required_action(&worlds[wi])).collect());
        }
        if profs.len() > max_class_profiles {
            max_class_profiles = profs.len();
        }
    }
    let additional_bits = ceil_log2(max_class_profiles);

    Some(MultiValuedWitness {
        future_event: ev.event_name().to_string(),
        world_1: world_to_named_map(&worlds[wi1], vars),
        world_2: world_to_named_map(&worlds[wi2], vars),
        required_action_w1: ev.required_action(&worlds[wi1]).to_string(),
        required_action_w2: ev.required_action(&worlds[wi2]).to_string(),
        indistinguishable_world_count: class_size,
        additional_bits_required: additional_bits,
        total_bits_required: total_bits,
    })
}

/// Exact Multi-Valued & Cross-Effect Epistemic Conservation Verifier + Minimal Pre-Fetch Synthesizer.
///
/// - `retained_obs_vars`: variable indices directly observable by the NEW release (via retained queries or retained ledger facts).
/// - `old_queryable_vars`: variable indices NOT observable in the new release, but queryable via the OLD release before retirement.
pub fn check_l4_multivalued(
    vars: &[StateVarSpec],
    constraints: &[DomainConstraint],
    events: &[MultiValuedFutureEvent],
    retained_obs_vars: &[usize],
    old_queryable_vars: &[usize],
    max_worlds: usize,
) -> MultiValuedL4Outcome {
    if let Err(reason) = validate_model(
        vars,
        constraints,
        events,
        retained_obs_vars,
        old_queryable_vars,
    ) {
        return MultiValuedL4Outcome::Inconsistent { reason };
    }
    let domains = match tighten_domains(vars, constraints) {
        Ok(d) => d,
        Err(reason) => return MultiValuedL4Outcome::Inconsistent { reason },
    };

    let worlds = match enumerate_valid_worlds(&domains, constraints, max_worlds) {
        Ok(w) => w,
        Err(()) => {
            #[cfg(feature = "symbolic-l4")]
            {
                return check_l4_multivalued_symbolic(
                    vars,
                    &domains,
                    constraints,
                    events,
                    retained_obs_vars,
                    old_queryable_vars,
                );
            }
            #[cfg(not(feature = "symbolic-l4"))]
            {
                return MultiValuedL4Outcome::BudgetExceeded {
                    reason: format!(
                        "L4_MV_BUDGET_EXCEEDED: candidate worlds exceeded exact cap ({max_worlds}) and `symbolic-l4` feature is disabled"
                    ),
                };
            }
        }
    };

    if worlds.is_empty() {
        return MultiValuedL4Outcome::Inconsistent {
            reason: "L4_MV_EMPTY_WORLD_SET: constraints admit 0 candidate worlds".to_string(),
        };
    }

    let Some(base_witness) = find_mv_collision(&worlds, vars, events, retained_obs_vars) else {
        return MultiValuedL4Outcome::SufficientExact {
            worlds_checked: worlds.len(),
            engine: "multivalued-exact",
        };
    };

    // Check if adding ALL old_queryable_vars eliminates every collision;
    // if a residual collision remains, return THAT residual witness (closes B-P2-02!).
    let mut full_obs: Vec<usize> = retained_obs_vars.to_vec();
    full_obs.extend(old_queryable_vars.iter().copied());
    full_obs.sort_unstable();
    full_obs.dedup();

    if let Some(residual_witness) = find_mv_collision(&worlds, vars, events, &full_obs) {
        return MultiValuedL4Outcome::CollisionUnresolvable {
            witness: residual_witness,
        };
    }

    // Minimal pre-fetch hitting-set synthesis over old_queryable_vars using shared B&B solver!
    let candidates: Vec<usize> = old_queryable_vars
        .iter()
        .copied()
        .filter(|vi| !retained_obs_vars.contains(vi))
        .collect();
    if candidates.len() > 64 {
        return MultiValuedL4Outcome::BudgetExceeded {
            reason: format!(
                "L4_MV_CANDIDATE_LIMIT: {} queryable variables exceed 64-bit hitting-set limit",
                candidates.len()
            ),
        };
    }

    let mut classes: BTreeMap<Vec<u8>, Vec<usize>> = BTreeMap::new();
    for (wi, w) in worlds.iter().enumerate() {
        let sig: Vec<u8> = retained_obs_vars.iter().map(|&vi| w[vi]).collect();
        classes.entry(sig).or_default().push(wi);
    }

    let mut edge_masks: BTreeSet<u64> = BTreeSet::new();
    let mut pair_checks = 0usize;
    for idxs in classes.values() {
        let mut by_prof: BTreeMap<Vec<&str>, Vec<usize>> = BTreeMap::new();
        for &wi in idxs {
            let prof: Vec<&str> = events.iter().map(|e| e.required_action(&worlds[wi])).collect();
            by_prof.entry(prof).or_default().push(wi);
        }
        let groups: Vec<&Vec<usize>> = by_prof.values().collect();
        for i in 0..groups.len() {
            for j in (i + 1)..groups.len() {
                for &w1 in groups[i] {
                    for &w2 in groups[j] {
                        pair_checks += 1;
                        if pair_checks > MAX_MV_HITTING_PAIRS {
                            return MultiValuedL4Outcome::BudgetExceeded {
                                reason: "L4_MV_HITTING_PAIR_BUDGET_EXCEEDED".to_string(),
                            };
                        }
                        let mut sep = 0u64;
                        for (bit, &ci) in candidates.iter().enumerate() {
                            if worlds[w1][ci] != worlds[w2][ci] {
                                sep |= 1u64 << bit;
                            }
                        }
                        if sep == 0 {
                            return MultiValuedL4Outcome::CollisionUnresolvable {
                                witness: base_witness,
                            };
                        }
                        edge_masks.insert(sep);
                    }
                }
            }
        }
    }

    let edges: Vec<Vec<usize>> = edge_masks
        .into_iter()
        .map(|m| (0..candidates.len()).filter(|&b| ((m >> b) & 1) == 1).collect())
        .collect();
    let (chosen_bits, is_minimal) = solve_edges_bnb(&edges, MAX_MV_BNB_NODES);

    let mut plan = Vec::with_capacity(chosen_bits.len());
    for bit in chosen_bits {
        let vi = candidates[bit];
        let v = &vars[vi];
        let Some(ref q_eff) = v.query_effect else {
            return MultiValuedL4Outcome::CollisionUnresolvable {
                witness: base_witness,
            };
        };
        plan.push(PreFetchQuery {
            query_effect: q_eff.clone(),
            target_effect: v.effect.clone(),
            item_key: v.item_key.clone(),
        });
    }
    plan.sort();
    MultiValuedL4Outcome::MigrateWithPreFetch {
        plan,
        is_minimal,
        worlds_checked: worlds.len(),
        engine: "multivalued-exact",
    }
}

/// Bit-blasted `oxidd` BCDD symbolic fallback when the multi-valued state space exceeds explicit
/// enumeration (`max_worlds`). Proves zero-collision sufficiency or detects exact 2-world
/// counterexamples via existential quantification without enumerating all worlds!
#[cfg(feature = "symbolic-l4")]
fn check_l4_multivalued_symbolic(
    vars: &[StateVarSpec],
    domains: &[Vec<u8>],
    constraints: &[DomainConstraint],
    events: &[MultiValuedFutureEvent],
    retained_obs_vars: &[usize],
    old_queryable_vars: &[usize],
) -> MultiValuedL4Outcome {
    use oxidd::bcdd::BCDDFunction;
    use oxidd::{BooleanFunction, BooleanFunctionQuant, Manager, ManagerRef};

    let mut bit_offsets: Vec<(usize, usize)> = Vec::with_capacity(vars.len());
    let mut total_bits = 0usize;
    for v in vars {
        let bits = ceil_log2(v.states.len()).max(1) as usize;
        bit_offsets.push((total_bits, bits));
        total_bits += bits;
    }
    if total_bits > 256 {
        return MultiValuedL4Outcome::BudgetExceeded {
            reason: format!("L4_MV_SYMBOLIC_BITS_EXCEEDED: {total_bits} > 256 BDD variables"),
        };
    }

    let mgr_ref = oxidd::bcdd::new_manager(200_000, 32_768, 1);
    let bdd_vars: Vec<BCDDFunction> = mgr_ref.with_manager_exclusive(|mgr| {
        let _ = mgr.add_vars(total_bits as u32);
        (0..total_bits as u32)
            .map(|i| BCDDFunction::var(mgr, i).expect("bdd var"))
            .collect()
    });

    let encode_eq = |mgr_ref: &oxidd::bcdd::BCDDManagerRef,
                     var_idx: usize,
                     state_val: usize|
     -> Result<BCDDFunction, ()> {
        let (off, width) = bit_offsets[var_idx];
        let mut f = mgr_ref.with_manager_shared(BCDDFunction::t);
        for b in 0..width {
            let lit = if ((state_val >> b) & 1) == 1 {
                bdd_vars[off + b].clone()
            } else {
                bdd_vars[off + b].not().map_err(|_| ())?
            };
            f = f.and(&lit).map_err(|_| ())?;
        }
        Ok(f)
    };

    let mut world_bdd = mgr_ref.with_manager_shared(BCDDFunction::t);
    // Restrict each variable to its tightened valid domain states
    for (vi, allowed) in domains.iter().enumerate() {
        let mut dom_bdd = mgr_ref.with_manager_shared(BCDDFunction::f);
        for &s in allowed {
            let eq = match encode_eq(&mgr_ref, vi, s as usize) {
                Ok(f) => f,
                Err(()) => {
                    return MultiValuedL4Outcome::BudgetExceeded {
                        reason: "L4_MV_BDD_OOM".to_string(),
                    };
                }
            };
            dom_bdd = match dom_bdd.or(&eq) {
                Ok(f) => f,
                Err(_) => {
                    return MultiValuedL4Outcome::BudgetExceeded {
                        reason: "L4_MV_BDD_OOM".to_string(),
                    };
                }
            };
        }
        world_bdd = match world_bdd.and(&dom_bdd) {
            Ok(f) => f,
            Err(_) => {
                return MultiValuedL4Outcome::BudgetExceeded {
                    reason: "L4_MV_BDD_OOM".to_string(),
                };
            }
        };
    }

    // Encode all cross-effect & count constraints
    for c in constraints {
        match c {
            DomainConstraint::FixedState { var_idx, state_idx } => {
                let eq = match encode_eq(&mgr_ref, *var_idx, *state_idx) {
                    Ok(f) => f,
                    Err(()) => {
                        return MultiValuedL4Outcome::BudgetExceeded {
                            reason: "L4_MV_BDD_OOM".to_string(),
                        };
                    }
                };
                world_bdd = match world_bdd.and(&eq) {
                    Ok(f) => f,
                    Err(_) => {
                        return MultiValuedL4Outcome::BudgetExceeded {
                            reason: "L4_MV_BDD_OOM".to_string(),
                        };
                    }
                };
            }
            DomainConstraint::ImpliesState {
                lhs_var,
                lhs_state,
                rhs_var,
                rhs_state,
            } => {
                let Ok(lhs) = encode_eq(&mgr_ref, *lhs_var, *lhs_state) else {
                    return MultiValuedL4Outcome::BudgetExceeded {
                        reason: "L4_MV_BDD_OOM".to_string(),
                    };
                };
                let Ok(rhs) = encode_eq(&mgr_ref, *rhs_var, *rhs_state) else {
                    return MultiValuedL4Outcome::BudgetExceeded {
                        reason: "L4_MV_BDD_OOM".to_string(),
                    };
                };
                let Ok(imp) = lhs.imp(&rhs) else {
                    return MultiValuedL4Outcome::BudgetExceeded {
                        reason: "L4_MV_BDD_OOM".to_string(),
                    };
                };
                world_bdd = match world_bdd.and(&imp) {
                    Ok(f) => f,
                    Err(_) => {
                        return MultiValuedL4Outcome::BudgetExceeded {
                            reason: "L4_MV_BDD_OOM".to_string(),
                        };
                    }
                };
            }
            DomainConstraint::ForbidPair {
                var_a,
                state_a,
                var_b,
                state_b,
            } => {
                let Ok(a) = encode_eq(&mgr_ref, *var_a, *state_a) else {
                    return MultiValuedL4Outcome::BudgetExceeded {
                        reason: "L4_MV_BDD_OOM".to_string(),
                    };
                };
                let Ok(b) = encode_eq(&mgr_ref, *var_b, *state_b) else {
                    return MultiValuedL4Outcome::BudgetExceeded {
                        reason: "L4_MV_BDD_OOM".to_string(),
                    };
                };
                let Ok(both) = a.and(&b) else {
                    return MultiValuedL4Outcome::BudgetExceeded {
                        reason: "L4_MV_BDD_OOM".to_string(),
                    };
                };
                let Ok(not_both) = both.not() else {
                    return MultiValuedL4Outcome::BudgetExceeded {
                        reason: "L4_MV_BDD_OOM".to_string(),
                    };
                };
                world_bdd = match world_bdd.and(&not_both) {
                    Ok(f) => f,
                    Err(_) => {
                        return MultiValuedL4Outcome::BudgetExceeded {
                            reason: "L4_MV_BDD_OOM".to_string(),
                        };
                    }
                };
            }
            DomainConstraint::ExactStateCount {
                var_indices,
                state_idx,
                count,
            } => {
                // DP exact-k BDD over indicators I_j = (var_j == state_idx)
                let k = *count;
                let mut dp: Vec<BCDDFunction> = (0..=k)
                    .map(|j| {
                        mgr_ref.with_manager_shared(|m| {
                            if j == 0 {
                                BCDDFunction::t(m)
                            } else {
                                BCDDFunction::f(m)
                            }
                        })
                    })
                    .collect();
                for &vi in var_indices {
                    let Ok(ind) = encode_eq(&mgr_ref, vi, *state_idx) else {
                        return MultiValuedL4Outcome::BudgetExceeded {
                            reason: "L4_MV_BDD_OOM".to_string(),
                        };
                    };
                    let Ok(not_ind) = ind.not() else {
                        return MultiValuedL4Outcome::BudgetExceeded {
                            reason: "L4_MV_BDD_OOM".to_string(),
                        };
                    };
                    let mut next_dp = Vec::with_capacity(k + 1);
                    for j in 0..=k {
                        let Ok(stay) = dp[j].and(&not_ind) else {
                            return MultiValuedL4Outcome::BudgetExceeded {
                                reason: "L4_MV_BDD_OOM".to_string(),
                            };
                        };
                        let cell = if j > 0 {
                            let Ok(inc) = dp[j - 1].and(&ind) else {
                                return MultiValuedL4Outcome::BudgetExceeded {
                                    reason: "L4_MV_BDD_OOM".to_string(),
                                };
                            };
                            match stay.or(&inc) {
                                Ok(f) => f,
                                Err(_) => {
                                    return MultiValuedL4Outcome::BudgetExceeded {
                                        reason: "L4_MV_BDD_OOM".to_string(),
                                    };
                                }
                            }
                        } else {
                            stay
                        };
                        next_dp.push(cell);
                    }
                    dp = next_dp;
                }
                world_bdd = match world_bdd.and(&dp[k]) {
                    Ok(f) => f,
                    Err(_) => {
                        return MultiValuedL4Outcome::BudgetExceeded {
                            reason: "L4_MV_BDD_OOM".to_string(),
                        };
                    }
                };
            }
        }
    }

    if !world_bdd.satisfiable() {
        return MultiValuedL4Outcome::Inconsistent {
            reason: "L4_MV_SYMBOLIC_UNSAT: constraints admit 0 worlds".to_string(),
        };
    }

    // Build hidden-variable conjunction for existential projection over unobserved variables
    let obs_set: BTreeSet<usize> = retained_obs_vars.iter().copied().collect();
    let mut hidden_vars_bdd = mgr_ref.with_manager_shared(BCDDFunction::t);
    for (vi, &(off, width)) in bit_offsets.iter().enumerate() {
        if !obs_set.contains(&vi) {
            for b in 0..width {
                hidden_vars_bdd = match hidden_vars_bdd.and(&bdd_vars[off + b]) {
                    Ok(f) => f,
                    Err(_) => {
                        return MultiValuedL4Outcome::BudgetExceeded {
                            reason: "L4_MV_BDD_OOM".to_string(),
                        };
                    }
                };
            }
        }
    }

    // Check every future event for two-world collision:
    // For each distinct required action `a`, build `P_a = exists(hidden).(W & action == a)`.
    // If any two distinct actions `a != b` have `P_a & P_b != false`, extract exact 2-world witness!
    for ev in events {
        let mut by_action: BTreeMap<&str, BCDDFunction> = BTreeMap::new();
        match ev {
            MultiValuedFutureEvent::PerVarAction {
                var_idx,
                action_by_state,
                ..
            } => {
                for (s, act) in action_by_state.iter().enumerate() {
                    let Ok(eq) = encode_eq(&mgr_ref, *var_idx, s) else {
                        return MultiValuedL4Outcome::BudgetExceeded {
                            reason: "L4_MV_BDD_OOM".to_string(),
                        };
                    };
                    let entry = by_action
                        .entry(act.as_str())
                        .or_insert_with(|| mgr_ref.with_manager_shared(BCDDFunction::f));
                    *entry = match entry.or(&eq) {
                        Ok(f) => f,
                        Err(_) => {
                            return MultiValuedL4Outcome::BudgetExceeded {
                                reason: "L4_MV_BDD_OOM".to_string(),
                            };
                        }
                    };
                }
            }
            MultiValuedFutureEvent::CoupledPairAction {
                var_a,
                var_b,
                action_by_pair,
                default_action,
                ..
            } => {
                for sa in 0..vars[*var_a].states.len() {
                    for sb in 0..vars[*var_b].states.len() {
                        let act = action_by_pair
                            .get(&(sa, sb))
                            .map(String::as_str)
                            .unwrap_or(default_action.as_str());
                        let Ok(ea) = encode_eq(&mgr_ref, *var_a, sa) else {
                            return MultiValuedL4Outcome::BudgetExceeded {
                                reason: "L4_MV_BDD_OOM".to_string(),
                            };
                        };
                        let Ok(eb) = encode_eq(&mgr_ref, *var_b, sb) else {
                            return MultiValuedL4Outcome::BudgetExceeded {
                                reason: "L4_MV_BDD_OOM".to_string(),
                            };
                        };
                        let Ok(pair_f) = ea.and(&eb) else {
                            return MultiValuedL4Outcome::BudgetExceeded {
                                reason: "L4_MV_BDD_OOM".to_string(),
                            };
                        };
                        let entry = by_action
                            .entry(act)
                            .or_insert_with(|| mgr_ref.with_manager_shared(BCDDFunction::f));
                        *entry = match entry.or(&pair_f) {
                            Ok(f) => f,
                            Err(_) => {
                                return MultiValuedL4Outcome::BudgetExceeded {
                                    reason: "L4_MV_BDD_OOM".to_string(),
                                };
                            }
                        };
                    }
                }
            }
        }

        let actions: Vec<(&str, BCDDFunction)> = by_action.into_iter().collect();
        let mut projs: Vec<(&str, BCDDFunction, BCDDFunction)> = Vec::with_capacity(actions.len());
        for (act, act_bdd) in actions {
            let Ok(wa) = world_bdd.and(&act_bdd) else {
                return MultiValuedL4Outcome::BudgetExceeded {
                    reason: "L4_MV_BDD_OOM".to_string(),
                };
            };
            if !wa.satisfiable() {
                continue;
            }
            let Ok(proj) = wa.exists(&hidden_vars_bdd) else {
                return MultiValuedL4Outcome::BudgetExceeded {
                    reason: "L4_MV_BDD_OOM".to_string(),
                };
            };
            projs.push((act, wa, proj));
        }

        for i in 0..projs.len() {
            for j in (i + 1)..projs.len() {
                let Ok(col) = projs[i].2.and(&projs[j].2) else {
                    return MultiValuedL4Outcome::BudgetExceeded {
                        reason: "L4_MV_BDD_OOM".to_string(),
                    };
                };
                if col.satisfiable() {
                    // Extract concrete witness pair (w1, w2) sharing identical observable projection!
                    let decode_cube = |cube: &[oxidd::util::OptBool]| -> Vec<u8> {
                        let mut out = vec![0u8; vars.len()];
                        for (vi, &(off, width)) in bit_offsets.iter().enumerate() {
                            let mut val = 0u8;
                            for b in 0..width {
                                if matches!(cube.get(off + b), Some(oxidd::util::OptBool::True)) {
                                    val |= 1u8 << b;
                                }
                            }
                            out[vi] = val;
                        }
                        out
                    };
                    let Some(obs_cube) = col.pick_cube(|_, _, _| false) else {
                        return MultiValuedL4Outcome::BudgetExceeded {
                            reason: "L4_MV_CUBE_EXTRACTION_FAILED".to_string(),
                        };
                    };
                    let mut obs_fix = mgr_ref.with_manager_shared(BCDDFunction::t);
                    for &vi in retained_obs_vars {
                        let (off, width) = bit_offsets[vi];
                        for b in 0..width {
                            let lit = if matches!(obs_cube.get(off + b), Some(oxidd::util::OptBool::True)) {
                                bdd_vars[off + b].clone()
                            } else {
                                match bdd_vars[off + b].not() {
                                    Ok(n) => n,
                                    Err(_) => {
                                        return MultiValuedL4Outcome::BudgetExceeded {
                                            reason: "L4_MV_BDD_OOM".to_string(),
                                        };
                                    }
                                }
                            };
                            obs_fix = match obs_fix.and(&lit) {
                                Ok(f) => f,
                                Err(_) => {
                                    return MultiValuedL4Outcome::BudgetExceeded {
                                        reason: "L4_MV_BDD_OOM".to_string(),
                                    };
                                }
                            };
                        }
                    }
                    let Ok(f1) = projs[i].1.and(&obs_fix) else {
                        return MultiValuedL4Outcome::BudgetExceeded {
                            reason: "L4_MV_BDD_OOM".to_string(),
                        };
                    };
                    let Ok(f2) = projs[j].1.and(&obs_fix) else {
                        return MultiValuedL4Outcome::BudgetExceeded {
                            reason: "L4_MV_BDD_OOM".to_string(),
                        };
                    };
                    let Some(c1) = f1.pick_cube(|_, _, _| false) else {
                        return MultiValuedL4Outcome::BudgetExceeded {
                            reason: "L4_MV_WITNESS_CUBE_FAILED".to_string(),
                        };
                    };
                    let Some(c2) = f2.pick_cube(|_, _, _| false) else {
                        return MultiValuedL4Outcome::BudgetExceeded {
                            reason: "L4_MV_WITNESS_CUBE_FAILED".to_string(),
                        };
                    };
                    let w1 = decode_cube(&c1);
                    let w2 = decode_cube(&c2);
                    // Compute exact #SAT class world count and exact distinct actions within `obs_fix` (closes B-P2-01!).
                    let Ok(class_bdd) = world_bdd.and(&obs_fix) else {
                        return MultiValuedL4Outcome::BudgetExceeded {
                            reason: "L4_MV_BDD_OOM".to_string(),
                        };
                    };
                    let mut sat_cache = oxidd::util::SatCountCache::<
                        oxidd::util::num::Natural,
                        std::collections::hash_map::RandomState,
                    >::default();
                    let class_count_nat = class_bdd.sat_count(total_bits as u32, &mut sat_cache);
                    let class_count = u64::try_from(&class_count_nat)
                        .ok()
                        .and_then(|v| usize::try_from(v).ok())
                        .unwrap_or(usize::MAX);
                    let mut class_actions = 0usize;
                    for (_, wa_bdd, _) in &projs {
                        if let Ok(in_class) = wa_bdd.and(&obs_fix)
                            && in_class.satisfiable()
                        {
                            class_actions += 1;
                        }
                    }
                    let add_bits = ceil_log2(class_actions.max(2));
                    let total_act_bits = ceil_log2(projs.len().max(2));
                    // If old release can still query variables to resolve collisions, return BudgetExceeded -> PIN
                    // (or if no old queryable vars exist, collision is provably unresolvable -> REJECT!)
                    if old_queryable_vars.is_empty() {
                        return MultiValuedL4Outcome::CollisionUnresolvable {
                            witness: MultiValuedWitness {
                                future_event: ev.event_name().to_string(),
                                world_1: world_to_named_map(&w1, vars),
                                world_2: world_to_named_map(&w2, vars),
                                required_action_w1: projs[i].0.to_string(),
                                required_action_w2: projs[j].0.to_string(),
                                indistinguishable_world_count: class_count,
                                additional_bits_required: add_bits,
                                total_bits_required: total_act_bits,
                            },
                        };
                    }
                    return MultiValuedL4Outcome::BudgetExceeded {
                        reason: "L4_MV_SYMBOLIC_COLLISION_SYNTHESIS_BUDGET: collision found in large multi-valued domain; use smaller domain or retain query".to_string(),
                    };
                }
            }
        }
    }

    let mut sat_cache = oxidd::util::SatCountCache::<
        oxidd::util::num::Natural,
        std::collections::hash_map::RandomState,
    >::default();
    let total_worlds_nat = world_bdd.sat_count(total_bits as u32, &mut sat_cache);
    let total_worlds = u64::try_from(&total_worlds_nat)
        .ok()
        .and_then(|v| usize::try_from(v).ok())
        .unwrap_or(usize::MAX);

    MultiValuedL4Outcome::SufficientExact {
        worlds_checked: total_worlds,
        engine: "multivalued-oxidd-bcdd",
    }
}

/// Shared strict query capability check matching binary `l4_bitmask.rs` (closes B-P0-02!):
/// requires (1) query retained in `prog.retained_queries`, (2) query declared `ReadOnly`,
/// and (3) `target_eff`'s contract explicitly binds `reconcile == Some(query_eff)`.
fn has_bound_query(prog: &Program, target_eff: &EffectId, query_eff: &EffectId) -> bool {
    prog.retained_queries.contains(query_eff)
        && prog
            .contracts
            .get(query_eff)
            .is_some_and(|c| c.kind == EffectKind::ReadOnly)
        && prog
            .contracts
            .get(target_eff)
            .and_then(|c| c.reconcile.as_ref())
            == Some(query_eff)
}

/// Extract persisted multi-state facts honoring `ReceiptConflict` invalidation identically to
/// binary `persisted_epistemic_facts_with_total_from_events` (closes B-P1-02!).
fn persisted_multistate_facts(
    events: &[JournalEvent],
    vars: &[StateVarSpec],
) -> BTreeMap<usize, usize> {
    let mut facts: BTreeMap<usize, usize> = BTreeMap::new();
    let mut conflicted: BTreeSet<usize> = BTreeSet::new();
    for ev in events {
        match ev.event_type {
            JournalEventType::PreFetchedEvidence => {
                let Some(eff) = ev
                    .effect_id
                    .as_ref()
                    .map(|e| e.0.as_str())
                    .or_else(|| ev.operation_id.as_ref().map(|o| o.namespace.as_str()))
                else {
                    continue;
                };
                let Some(item_key) = ev
                    .payload
                    .get_field("item_key")
                    .and_then(Val::as_str)
                    .or_else(|| ev.operation_id.as_ref().map(|o| o.business_key.as_str()))
                else {
                    continue;
                };
                if let Some((vi, v)) = vars
                    .iter()
                    .enumerate()
                    .find(|(_, v)| v.effect.0 == eff && v.item_key == item_key)
                {
                    if let Some(st_name) = ev.payload.get_field("state").and_then(Val::as_str)
                        && let Some(si) = v.state_index(st_name)
                    {
                        conflicted.remove(&vi);
                        facts.insert(vi, si);
                    } else if v.states.len() == 2
                        && let Some(committed) =
                            ev.payload.get_field("committed").and_then(Val::as_bool)
                    {
                        conflicted.remove(&vi);
                        facts.insert(vi, usize::from(committed));
                    }
                }
            }
            JournalEventType::ReceiptConflict => {
                if let Some(op) = &ev.operation_id
                    && let Some((vi, _)) = vars
                        .iter()
                        .enumerate()
                        .find(|(_, v)| v.effect.0 == op.namespace && v.item_key == op.business_key)
                {
                    conflicted.insert(vi);
                    facts.remove(&vi);
                }
            }
            JournalEventType::ReceiptCommitted => {
                if let Some(op) = &ev.operation_id
                    && let Some((vi, v)) = vars
                        .iter()
                        .enumerate()
                        .find(|(_, v)| v.effect.0 == op.namespace && v.item_key == op.business_key)
                {
                    if conflicted.contains(&vi) {
                        continue;
                    }
                    if let Some(st_name) = ev.payload.get_field("state").and_then(Val::as_str)
                        && let Some(si) = v.state_index(st_name)
                    {
                        facts.insert(vi, si);
                    } else if v.states.len() == 2 {
                        facts.insert(vi, 1);
                    }
                }
            }
            _ => {}
        }
    }
    facts
}

/// Automatically build and verify all `MultiStateLifecycle` and `CrossEffectCoupled` commitments
/// declared inside a release's cumulative `FrozenVow` (zero CLI flags required!).
pub fn verify_multivalued_from_vow(
    old_prog: &Program,
    new_prog: &Program,
    effective_vow: &FrozenVow,
    bundle: &SnapshotBundle,
) -> Option<MultiValuedL4Outcome> {
    let mut domains_by_eff: BTreeMap<EffectId, Vec<String>> = BTreeMap::new();
    let mut keys_by_eff: BTreeMap<EffectId, BTreeSet<String>> = BTreeMap::new();

    for c in &effective_vow.future_commitments {
        if let FutureCommitment::MultiStateLifecycle {
            effect,
            states,
            item_keys,
        } = c
        {
            if let Some(existing) = domains_by_eff.get(effect) {
                if existing != states {
                    return Some(MultiValuedL4Outcome::Inconsistent {
                        reason: format!(
                            "L4_MV_CONFLICTING_DOMAINS: `{}` has conflicting state domains {existing:?} vs {states:?}",
                            effect.0
                        ),
                    });
                }
            } else {
                domains_by_eff.insert(effect.clone(), states.clone());
            }
            keys_by_eff
                .entry(effect.clone())
                .or_default()
                .extend(item_keys.iter().cloned());
        }
    }
    for c in &effective_vow.future_commitments {
        if let FutureCommitment::CrossEffectCoupled {
            lhs_effect,
            lhs_state,
            rhs_effect,
            rhs_state,
            item_keys,
        } = c
        {
            domains_by_eff
                .entry(lhs_effect.clone())
                .or_insert_with(|| vec!["NotApplied".to_string(), lhs_state.clone()]);
            domains_by_eff
                .entry(rhs_effect.clone())
                .or_insert_with(|| vec!["NotApplied".to_string(), rhs_state.clone()]);
            keys_by_eff
                .entry(lhs_effect.clone())
                .or_default()
                .extend(item_keys.iter().cloned());
            keys_by_eff
                .entry(rhs_effect.clone())
                .or_default()
                .extend(item_keys.iter().cloned());
        }
    }

    if domains_by_eff.is_empty() {
        return None;
    }

    let mut vars: Vec<StateVarSpec> = Vec::new();
    let mut var_index: BTreeMap<(EffectId, String), usize> = BTreeMap::new();
    for (eff, states) in &domains_by_eff {
        let q_eff = old_prog
            .contracts
            .get(eff)
            .and_then(|c| c.reconcile.clone())
            .or_else(|| new_prog.contracts.get(eff).and_then(|c| c.reconcile.clone()));
        if let Some(keys) = keys_by_eff.get(eff) {
            for k in keys {
                let idx = vars.len();
                var_index.insert((eff.clone(), k.clone()), idx);
                vars.push(StateVarSpec {
                    effect: eff.clone(),
                    item_key: k.clone(),
                    states: states.clone(),
                    query_effect: q_eff.clone(),
                });
            }
        }
    }

    // B-P0-01 FIXED: ONLY facts whose `item_key` is in `new_prog.retained_evidence_keys` may
    // constrain the candidate world set `W`! Persisted facts dropped by `new_prog` MUST NEVER
    // shrink `W` or let `new_prog` pass on information it refuses to read!
    let mut constraints: Vec<DomainConstraint> = Vec::new();
    let persisted = persisted_multistate_facts(&bundle.events, &vars);
    let mut retained_persisted_vars = BTreeSet::new();
    for (&vi, &si) in &persisted {
        if new_prog.retained_evidence_keys.contains(&vars[vi].item_key) {
            constraints.push(DomainConstraint::FixedState {
                var_idx: vi,
                state_idx: si,
            });
            retained_persisted_vars.insert(vi);
        }
    }

    let mut events: Vec<MultiValuedFutureEvent> = Vec::new();
    for c in &effective_vow.future_commitments {
        match c {
            FutureCommitment::MultiStateLifecycle {
                effect,
                states,
                item_keys,
            } => {
                for k in item_keys {
                    if let Some(&vi) = var_index.get(&(effect.clone(), k.clone())) {
                        // Preserve exact case-sensitive state names in actions (closes B-P1-03!).
                        let actions: Vec<String> = states
                            .iter()
                            .map(|st| format!("HANDLE[{st}]({k})"))
                            .collect();
                        events.push(MultiValuedFutureEvent::PerVarAction {
                            event_name: format!("reconcile_lifecycle({}:{k})", effect.0),
                            var_idx: vi,
                            action_by_state: actions,
                        });
                    }
                }
            }
            FutureCommitment::CrossEffectCoupled {
                lhs_effect,
                lhs_state,
                rhs_effect,
                rhs_state,
                item_keys,
            } => {
                for k in item_keys {
                    if let (Some(&li), Some(&ri)) = (
                        var_index.get(&(lhs_effect.clone(), k.clone())),
                        var_index.get(&(rhs_effect.clone(), k.clone())),
                    ) {
                        let Some(ls) = vars[li].state_index(lhs_state) else {
                            return Some(MultiValuedL4Outcome::Inconsistent {
                                reason: format!(
                                    "L4_MV_UNKNOWN_STATE: `{lhs_state}` not in domain of `{}`",
                                    lhs_effect.0
                                ),
                            });
                        };
                        let Some(rs) = vars[ri].state_index(rhs_state) else {
                            return Some(MultiValuedL4Outcome::Inconsistent {
                                reason: format!(
                                    "L4_MV_UNKNOWN_STATE: `{rhs_state}` not in domain of `{}`",
                                    rhs_effect.0
                                ),
                            });
                        };
                        constraints.push(DomainConstraint::ImpliesState {
                            lhs_var: li,
                            lhs_state: ls,
                            rhs_var: ri,
                            rhs_state: rs,
                        });
                    }
                }
            }
            _ => {}
        }
    }

    let mut retained_obs = Vec::new();
    let mut old_queryable = Vec::new();
    for (vi, v) in vars.iter().enumerate() {
        // B-P0-02 FIXED: Require full 3-part bound query verification per release!
        let new_has_query = v
            .query_effect
            .as_ref()
            .is_some_and(|q| has_bound_query(new_prog, &v.effect, q));
        let new_retains_fact = retained_persisted_vars.contains(&vi);
        let old_has_query = v
            .query_effect
            .as_ref()
            .is_some_and(|q| has_bound_query(old_prog, &v.effect, q));
        let new_accepts_prefetch = new_prog.retained_evidence_keys.contains(&v.item_key);
        if new_has_query || new_retains_fact {
            retained_obs.push(vi);
        } else if old_has_query && new_accepts_prefetch {
            old_queryable.push(vi);
        }
    }

    Some(check_l4_multivalued(
        &vars,
        &constraints,
        &events,
        &retained_obs,
        &old_queryable,
        DEFAULT_MAX_MULTIVALUED_WORLDS,
    ))
}
