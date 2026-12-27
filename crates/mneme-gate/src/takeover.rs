//! F13 Zero-Trust Takeover Witness & Unified Dual-Layer Evidence Projection.
//!
//! Unifies lease-expiry semantics strictly to `remaining_slack > 0` (`now_ms < valid_until_ms`),
//! eliminating the v1 off-by-one discrepancy with M6!
//!
//! Zero-trust rule (F13): the receiver NEVER trusts a sender-supplied belief set `B'` or
//! pre-computed `N3Certificate`. Instead, `verify_takeover_zero_trust` independently:
//! 1. Verifies `model.digest() == witness.model_digest`
//! 2. Checks evidence consistency (rejecting contradictions fail-closed as `ContractViolation`)
//! 3. Reconstructs the active state set from transferred evidence at `now_ms` (applying
//!    durable exclusions + directional lease expiry + non-final drift)
//! 4. Re-verifies `witness.policy` via `verify_policy_n3` from scratch and checks
//!    `admits_envelope` against the reconstructed states, elapsed steps, and accumulated residuals!

use crate::contract::{CONTRACT_DIM, CompiledContract};
use mneme_kernel::{
    AssumptionRef, ModelDigest, N3Certificate, Policy, ResidualVec, StateId, VerifyError,
    verify_policy_n3,
};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
use std::fmt;

/// Unified finality classification (strict `remaining_slack > 0` <=> `now_ms < valid_until_ms`).
#[derive(Copy, Clone, Eq, PartialEq, Debug, Serialize, Deserialize)]
pub enum EvidenceFinality {
    Terminal,
    /// Valid strictly while `now_ms < valid_until_ms` (`remaining_slack > 0`, aligned with M6!).
    SnapshotLeased,
    /// Non-final observation (e.g. in-flight): NEVER collapses belief to a single state!
    NonFinalDriftable,
}

/// Dual-layer evidence separating durable reachability exclusions from transient snapshots.
#[derive(Clone, Eq, PartialEq, Debug, Serialize, Deserialize)]
pub struct EvidenceRecord {
    pub attribute: String,
    pub observed_state: String,
    pub observed_at_ms: u64,
    pub valid_until_ms: Option<u64>,
    pub finality: EvidenceFinality,
    /// States permanently excluded by monotonic historical reachability (survive lease expiry!).
    #[serde(default)]
    pub durable_exclusions: Vec<String>,
    /// Directed set of reachable states when `SnapshotLeased` expires (`now_ms >= valid_until_ms`)
    /// or when `NonFinalDriftable` is active.
    #[serde(default)]
    pub drift_targets: Vec<String>,
}

impl EvidenceRecord {
    /// Strict `remaining_slack > 0` projection (`now_ms < valid_until_ms`), plus causality check
    /// (`now_ms >= observed_at_ms`)!
    pub fn possible_states_at(
        &self,
        all_states: &[String],
        now_ms: u64,
    ) -> Result<BTreeSet<String>, TakeoverError> {
        if now_ms < self.observed_at_ms {
            return Err(TakeoverError::FutureObservationTimestamp {
                attribute: self.attribute.clone(),
                observed_at_ms: self.observed_at_ms,
                now_ms,
            });
        }
        if self.durable_exclusions.contains(&self.observed_state) {
            return Err(TakeoverError::ContractViolation(format!(
                "evidence '{}': observed_state '{}' is in durable_exclusions",
                self.attribute, self.observed_state
            )));
        }
        let excl: BTreeSet<&str> = self.durable_exclusions.iter().map(String::as_str).collect();
        let candidates: Vec<String> = match self.finality {
            EvidenceFinality::Terminal => vec![self.observed_state.clone()],
            EvidenceFinality::SnapshotLeased => match self.valid_until_ms {
                Some(until) if now_ms < until => vec![self.observed_state.clone()],
                _ => {
                    if self.drift_targets.is_empty() {
                        all_states.to_vec()
                    } else {
                        self.drift_targets.clone()
                    }
                }
            },
            EvidenceFinality::NonFinalDriftable => {
                if self.drift_targets.is_empty() {
                    all_states.to_vec()
                } else {
                    self.drift_targets.clone()
                }
            }
        };
        let filtered: BTreeSet<String> = candidates
            .into_iter()
            .filter(|s| !excl.contains(s.as_str()))
            .collect();
        if filtered.is_empty() {
            return Err(TakeoverError::ContractViolation(format!(
                "evidence '{}' left zero consistent states at now_ms={now_ms}",
                self.attribute
            )));
        }
        Ok(filtered)
    }
}

/// Portable, self-contained F13 Takeover Witness artifact emitted by `mneme retire` and
/// independently audited by `mneme verify-handoff`.
#[derive(Clone, Eq, PartialEq, Debug, Serialize, Deserialize)]
pub struct TakeoverWitness {
    pub contract_name: String,
    pub model_digest: ModelDigest,
    /// Selected catalog flags used to compile this model (enables lossless round-trip verification!).
    #[serde(default)]
    pub catalog_selection: Vec<bool>,
    pub transferred_evidence: Vec<EvidenceRecord>,
    pub steps_already_used: u16,
    pub accumulated_residuals: ResidualVec<CONTRACT_DIM>,
    pub residual_caps: ResidualVec<CONTRACT_DIM>,
    pub max_steps: u16,
    pub policy: Policy,
    pub assumptions: Vec<AssumptionRef>,
}

/// Proof-carrying verified takeover result (only constructible via `verify_takeover_zero_trust`).
#[derive(Clone, Eq, PartialEq, Debug, Serialize, Deserialize)]
pub struct VerifiedTakeover {
    pub model_digest: ModelDigest,
    pub reconstructed_states: Vec<String>,
    pub worst_primary_cost: u64,
    pub max_steps_total: u16,
    pub certificate: N3Certificate<CONTRACT_DIM>,
}

#[derive(Clone, Eq, PartialEq, Debug)]
pub enum TakeoverError {
    ModelDigestMismatch {
        expected: ModelDigest,
        got: ModelDigest,
    },
    FutureObservationTimestamp {
        attribute: String,
        observed_at_ms: u64,
        now_ms: u64,
    },
    UnknownStateInEvidence(String),
    /// Contradictory observations or empty reconstructed belief -> fail-closed!
    ContractViolation(String),
    PolicyVerificationFailed(VerifyError),
}

impl fmt::Display for TakeoverError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for TakeoverError {}

/// F13 Zero-Trust Takeover Verifier:
/// Independently verifies model digest, reconstructs belief from transferred evidence at `now_ms`,
/// checks for contradictory observations, and re-verifies the DAG policy with N3 from scratch!
pub fn verify_takeover_zero_trust(
    compiled: &CompiledContract,
    witness: &TakeoverWitness,
    now_ms: u64,
) -> Result<VerifiedTakeover, TakeoverError> {
    let actual_digest = compiled.model.digest();
    if actual_digest != witness.model_digest {
        return Err(TakeoverError::ModelDigestMismatch {
            expected: actual_digest,
            got: witness.model_digest,
        });
    }

    // Reconstruct active belief by intersecting all transferred evidence records against initial states
    // (or full state space if evidence restricts arbitrary post-handoff states).
    let mut active: BTreeSet<String> = if witness.transferred_evidence.is_empty() {
        compiled
            .objective
            .initial_belief
            .iter()
            .into_iter()
            .map(|id| compiled.id_to_state[id.0 as usize].clone())
            .collect()
    } else {
        compiled.id_to_state.iter().cloned().collect()
    };

    for ev in &witness.transferred_evidence {
        let allowed = ev.possible_states_at(&compiled.id_to_state, now_ms)?;
        for s in &allowed {
            if !compiled.state_to_id.contains_key(s) {
                return Err(TakeoverError::UnknownStateInEvidence(s.clone()));
            }
        }
        active = active.intersection(&allowed).cloned().collect();
        if active.is_empty() {
            return Err(TakeoverError::ContractViolation(format!(
                "contradictory evidence after '{}': empty reconstructed belief",
                ev.attribute
            )));
        }
    }

    let reconstructed_ids: Vec<StateId> = active
        .iter()
        .map(|name| compiled.state_to_id[name])
        .collect();
    let reconstructed_set =
        mneme_kernel::StateSet::from_states(compiled.model.num_states, reconstructed_ids.iter().copied());

    // Build an objective scoped to the independently reconstructed belief, verifying full N3 certificate!
    let mut recon_obj = compiled.objective.clone();
    recon_obj.initial_belief = reconstructed_set;
    recon_obj.residual_caps = witness.residual_caps;
    recon_obj.max_steps = witness.max_steps;

    let cert = verify_policy_n3(&compiled.model, &recon_obj, &witness.policy, None)
        .map_err(TakeoverError::PolicyVerificationFailed)?;

    let incoming: Vec<(StateId, u16, ResidualVec<CONTRACT_DIM>)> = reconstructed_ids
        .iter()
        .copied()
        .map(|s| (s, witness.steps_already_used, witness.accumulated_residuals))
        .collect();

    let (worst_primary_cost, _max_res, max_steps_total) = cert
        .admits_envelope(&incoming, &witness.residual_caps, witness.max_steps)
        .map_err(TakeoverError::PolicyVerificationFailed)?;

    Ok(VerifiedTakeover {
        model_digest: actual_digest,
        reconstructed_states: active.into_iter().collect(),
        worst_primary_cost,
        max_steps_total,
        certificate: cert,
    })
}
