//! Public types & reports for Mneme L0-L4 Cross-Version Takeover Verification.

use crate::ir::EffectId;
use crate::ledger::{Ledger, LedgerError, TakeoverTicket, VerificationSnapshot};
use crate::verify::l4_multivalue::MultiValuedWitness;
use schemars::JsonSchema;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub enum EvidenceLevel {
    Proved,
    Bounded { worlds: usize, fault_scenarios: usize },
    Replayed { histories: usize },
    Incompatible { reason: String },
    Unknown { reason: String },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub enum RolloutDecision {
    Upgrade,
    Migrate {
        prefetch_plan: Vec<PreFetchQuery>,
        is_minimal: bool,
    },
    Pin { reason: String },
    Reject { violations: Vec<String> },
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize, JsonSchema)]
pub struct PreFetchQuery {
    pub query_effect: EffectId,
    pub target_effect: EffectId,
    pub item_key: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub struct LayerVerdict {
    pub layer: String,
    pub evidence: EvidenceLevel,
    pub details: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub struct TwoWorldWitness {
    pub future_event: String,
    pub world_1: BTreeMap<String, bool>,
    pub world_2: BTreeMap<String, bool>,
    pub required_action_w1: String,
    pub required_action_w2: String,
    pub indistinguishable_world_count: usize,
    /// Exact arbitrary-precision world count string (never saturates even for N=256 / 2^256 worlds!).
    #[serde(default)]
    pub indistinguishable_world_count_exact: Option<String>,
    /// Additional information lower bound: ceil(log2(max_C |ReqProfiles(C)|)).
    pub additional_bits_required: u32,
    /// Global information lower bound across all candidate worlds.
    pub total_bits_required: u32,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EpistemicContext {
    pub target_effect: EffectId,
    pub query_effect: EffectId,
    pub item_keys: Vec<String>,
    /// External aggregate count persisted in ledger (e.g. Some(4) of 8).
    pub exact_committed_count: Option<usize>,
    /// Per-item facts recorded in the ledger (accessible to `new_prog` ONLY for keys in `new_prog.retained_evidence_keys`!).
    pub ledger_item_facts: BTreeMap<String, bool>,
    pub max_exact_worlds: usize,
}

impl EpistemicContext {
    pub const DEFAULT_MAX_EXACT_WORLDS: usize = 65_536;

    /// Construct a snapshot-bound `EpistemicContext` with unified default budget (`65_536`).
    /// Persisted ledger facts & aggregate counts are completed atomically inside `verify_takeover`
    /// from the single `SnapshotBundle` (zero TOCTOU race and identical CLI/LSP behavior).
    pub fn for_snapshot(
        target_effect: EffectId,
        query_effect: EffectId,
        item_keys: Vec<String>,
    ) -> Self {
        Self {
            target_effect,
            query_effect,
            item_keys,
            exact_committed_count: None,
            ledger_item_facts: BTreeMap::new(),
            max_exact_worlds: Self::DEFAULT_MAX_EXACT_WORLDS,
        }
    }

    /// Build an `EpistemicContext` directly from persisted ledger events & obligations.
    pub fn from_ledger(
        ledger: &Ledger,
        instance_id: &str,
        target_effect: EffectId,
        query_effect: EffectId,
        item_keys: Vec<String>,
    ) -> Result<Self, LedgerError> {
        let (ledger_item_facts, exact_committed_count) =
            ledger.persisted_epistemic_facts(instance_id, &target_effect)?;
        Ok(Self {
            target_effect,
            query_effect,
            item_keys,
            exact_committed_count,
            ledger_item_facts,
            max_exact_worlds: Self::DEFAULT_MAX_EXACT_WORLDS,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub struct TrustBoundaryReport {
    pub proved: Vec<String>,
    pub bounded: Vec<String>,
    pub replayed: Vec<String>,
    pub assumed: Vec<String>,
    pub out_of_model: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub struct VerificationReport {
    pub snapshot: Option<VerificationSnapshot>,
    /// Unforgeable CAS upgrade capability: `Some` ONLY when `decision == RolloutDecision::Upgrade`!
    #[serde(skip)]
    pub takeover_ticket: Option<TakeoverTicket>,
    pub old_artifact: String,
    pub new_artifact: String,
    pub instance_id: String,
    pub decision: RolloutDecision,
    pub layers: Vec<LayerVerdict>,
    pub counterexample_trace: Vec<String>,
    pub epistemic_witness: Option<TwoWorldWitness>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub multivalued_witness: Option<MultiValuedWitness>,
    pub l1_replayed_ops: usize,
    pub l2_unsettled_obligations: usize,
    pub l3_fault_scenarios_run: usize,
    pub trust_report: TrustBoundaryReport,
}

