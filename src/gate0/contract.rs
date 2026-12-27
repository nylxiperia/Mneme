//! Three-layer contracts and four-way semantic separation for Gate-0:
//! - Layer 1: Single-tool algebraic contract (`ToolContract`)
//! - Layer 2: Cross-tool domain policy & obligations (`DomainPolicy`, `ObligationSpec`)
//! - Layer 3: Resource scope & non-commuting conflict map (`ResourceConflictMap`)
//!
//! Enforces strict four-way separation:
//! 1. `Assumption` (explicitly disclosed; never silently prunes worlds)
//! 2. `Evidence` (typed, sourced, timestamped, with `valid_until_ms` & `Finality`)
//! 3. `Obligation` (multi-action legal set `A(w, e)` with explicit fulfillment liveness)
//! 4. `GuaranteeVerdict` (honest 5-way report distinguishing direct, adaptive, over-budget,
//!    unsolvable, and stale/non-final states)

use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// Explicit external environment assumption. Every guarantee lists the assumptions it relies on.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Assumption {
    pub id: String,
    pub description: String,
    /// Whether this assumption has been actively checked or remains an external trust premise.
    pub external_premise: bool,
}

/// Stability / finality guarantee on an observed external state.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Finality {
    /// Permanent terminal fact (e.g., irreversible commit or settled refund receipt).
    Terminal,
    /// Stable only until `valid_until_ms` (e.g., leased reservation or hold).
    SnapshotLeased,
    /// Non-final observation where an in-flight/late external mutation can still land
    /// (e.g., `NotApplied` seen while an earlier un-deadlined write might still commit).
    NonFinalDriftable,
}

/// Typed, provenance-carrying external observation (`Evidence<T>` specialized to string domain values).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Evidence {
    pub subject: String,
    pub attribute: String,
    pub value: String,
    pub source: String,
    pub observed_at_ms: u64,
    pub valid_until_ms: Option<u64>,
    pub finality: Finality,
}

impl Evidence {
    /// Returns true ONLY when this evidence is sound to shrink the active belief set at `now_ms`.
    /// Expired snapshots and `NonFinalDriftable` observations NEVER shrink candidate worlds!
    pub fn is_valid_for_belief_collapse(&self, now_ms: u64) -> bool {
        match self.finality {
            Finality::Terminal => true,
            Finality::SnapshotLeased => match self.valid_until_ms {
                Some(until) => now_ms <= until,
                None => false,
            },
            Finality::NonFinalDriftable => false,
        }
    }
}

/// Layer 1: Single-tool algebraic contract (5 axes split cleanly without bloated DSL).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ToolContract {
    pub tool_name: String,
    /// Axis 1: idempotency key field & retry safety.
    pub idempotency_key_field: Option<String>,
    pub auto_retry_safe: bool,
    /// Axis 2: finite external state domain + read-only reconciliation tool & cost.
    pub state_domain: Vec<String>,
    pub reconcile_tool: Option<String>,
    pub reconcile_cost: u32,
    pub reconcile_retiring: bool,
    pub evidence_ttl_ms: Option<u64>,
    /// Axis 3: state -> legal quasi-inverse actions + allowed residual notes.
    pub quasi_inverses: BTreeMap<String, Vec<String>>,
    pub allowed_residuals: BTreeMap<String, String>,
    /// Axis 4: resource scope field used to extract conflict keys (e.g., `order_id`, `sku`).
    pub resource_scope_fields: Vec<String>,
    /// Axis 5: irreversible egress marker (must satisfy domain policy precondition before dispatch).
    pub is_irreversible_egress: bool,
    /// Explicit assumptions required by this tool contract.
    pub assumptions: Vec<Assumption>,
}

/// Layer 2: Cross-tool domain policy (egress preconditions & obligation rules).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DomainPolicy {
    pub policy_id: String,
    /// For each irreversible egress tool, required `(tool_state_attr, expected_value)` pairs
    /// that must hold uniformly across ALL worlds in the cluster belief set `B_c`.
    pub egress_preconditions: BTreeMap<String, Vec<(String, String)>>,
    pub assumptions: Vec<Assumption>,
}

/// Layer 3: Non-commuting conflict pairs over shared resource scopes (including cross-order SKU).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ResourceConflictMap {
    /// Resource types (e.g., `"order_id"`, `"sku"`) that require serialized exclusive access.
    pub serialized_scopes: BTreeSet<String>,
}

/// Discrete world index in a bounded cluster model (`0..worlds.len()`, capped at 64 for bitmask DP).
pub type WorldId = usize;

/// Named action in a bounded cluster epistemic problem.
pub type ActionId = String;

/// Named read-only query/observation in a bounded cluster epistemic problem.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct QuerySpec {
    pub id: String,
    pub cost: u32,
    /// Whether this query capability is scheduled to retire (available to old agent, absent to new).
    pub retiring: bool,
    /// Deterministic observation outcome produced by this query in each world `w`.
    /// Length MUST equal `ClusterEpistemicModel::worlds.len()`.
    pub outcomes_by_world: Vec<String>,
    /// Finality of the evidence returned by this query.
    pub finality: Finality,
}

/// Explicit finite-horizon cluster epistemic model for bounded-horizon `∃∀` strategy synthesis.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ClusterEpistemicModel {
    pub cluster_id: String,
    /// Human-readable labels for each candidate world `0..W`.
    pub worlds: Vec<String>,
    /// Non-deterministic legal fulfilling actions `A(w)` for each world `w` under the target obligation.
    /// An action `a` fulfills the obligation in belief set `B` iff `a ∈ ⋂_{w ∈ B} A(w)`.
    pub legal_actions_by_world: Vec<BTreeSet<ActionId>>,
    /// Available read-only queries (some may be retiring).
    pub queries: Vec<QuerySpec>,
    /// Explicit assumptions relied on by this model.
    pub assumptions: Vec<Assumption>,
    /// Hard budget cap on solver state expansions to guarantee bounded sub-millisecond latency.
    pub max_belief_states_budget: usize,
}

impl ClusterEpistemicModel {
    pub fn validate(&self) -> Result<(), String> {
        let w = self.worlds.len();
        if w == 0 {
            return Err("cluster model must have at least 1 world".to_string());
        }
        if w > 64 {
            return Err(format!(
                "cluster model has {w} worlds (> 64 bitmask cap); split cluster or fall back conservatively"
            ));
        }
        if self.legal_actions_by_world.len() != w {
            return Err(format!(
                "legal_actions_by_world len {} != worlds len {w}",
                self.legal_actions_by_world.len()
            ));
        }
        for q in &self.queries {
            if q.outcomes_by_world.len() != w {
                return Err(format!(
                    "query `{}` outcomes len {} != worlds len {w}",
                    q.id,
                    q.outcomes_by_world.len()
                ));
            }
        }
        Ok(())
    }
}

/// Honest 5-way guarantee verdict with explicit assumption exposure.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum GuaranteeVerdict {
    /// A single uniform fulfilling action already exists without any queries.
    SafeDirect { action: ActionId },
    /// An adaptive query/prefetch strategy guarantees safe fulfillment within budget.
    SafeWithPlan {
        worst_case_cost: u32,
        expected_cost_num: u64,
        expected_cost_den: u64,
        plan: StrategyTree,
    },
    /// A winning strategy exists in principle, but exceeds the given query/latency budget.
    OverBudget {
        min_required_cost: u32,
        budget: u32,
    },
    /// Informationally unsolvable with currently available (non-retired, final) observations.
    Unsolvable {
        unresolvable_worlds: Vec<String>,
        reason: String,
    },
    /// Solver state budget exceeded -> fail-closed conservative refusal.
    SolverBudgetExceeded { expanded_states: usize, limit: usize },
}

/// Executable adaptive strategy tree synthesized by the `∃∀` solver.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum StrategyTree {
    /// Execute a uniformly legal fulfilling action (guaranteed in `⋂_{w ∈ B} A(w)`).
    Act { action: ActionId },
    /// Execute read-only query `query_id`, then branch on the observed outcome.
    Query {
        query_id: String,
        cost: u32,
        branches: BTreeMap<String, StrategyTree>,
    },
}

/// Explicit experimental handoff verdict record (decoupled from frozen `.mn` `TakeoverTicket`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HandoffVerdictRecord {
    pub cluster_id: String,
    pub from_agent: String,
    pub to_agent: String,
    pub old_epoch: u64,
    pub new_epoch: Option<u64>,
    pub old_winning: bool,
    pub new_winning_without_prefetch: bool,
    pub new_winning_with_prefetch: bool,
    pub verdict: GuaranteeVerdict,
    pub assumptions_relied_upon: Vec<Assumption>,
    pub stale_or_nonfinal_evidence_ignored: Vec<String>,
}

/// Default 3-tool contracts + domain policy + conflict map for Gate-0 benchmark.
/// Notice single-tool contracts remain concise while cross-tool policy and resource conflicts
/// live in their own explicit layers (preventing 5th-axis DSL bloat).
pub fn default_gate0_contracts() -> (Vec<ToolContract>, DomainPolicy, ResourceConflictMap) {
    let pay = ToolContract {
        tool_name: "pay.charge".to_string(),
        idempotency_key_field: Some("idempotency_key".to_string()),
        auto_retry_safe: false,
        state_domain: vec![
            "NotApplied".into(),
            "Authorized".into(),
            "Captured".into(),
            "Refunded".into(),
        ],
        reconcile_tool: Some("pay.query".into()),
        reconcile_cost: 2,
        reconcile_retiring: true,
        evidence_ttl_ms: Some(30_000),
        quasi_inverses: BTreeMap::from([
            ("NotApplied".into(), vec!["noop".into()]),
            ("Authorized".into(), vec!["pay.void".into()]),
            ("Captured".into(), vec!["pay.refund".into()]),
            ("Refunded".into(), vec!["noop".into()]),
        ]),
        allowed_residuals: BTreeMap::from([(
            "pay.refund".into(),
            "processing_fee_nonrefundable_audit_entry".into(),
        )]),
        resource_scope_fields: vec!["order_id".into()],
        is_irreversible_egress: false,
        assumptions: vec![
            Assumption {
                id: "pay.idempotent_by_key".into(),
                description: "pay.charge deduplicates retries sharing identical idempotency_key within TTL".into(),
                external_premise: true,
            },
            Assumption {
                id: "pay.query_final_when_settled".into(),
                description: "pay.query returning Captured/Refunded is terminal; NotApplied is non-final while attempt is in-flight without deadline".into(),
                external_premise: true,
            },
        ],
    };

    let inv = ToolContract {
        tool_name: "inv.reserve".to_string(),
        idempotency_key_field: Some("idempotency_key".to_string()),
        auto_retry_safe: false,
        state_domain: vec!["Released".into(), "Reserved".into(), "Backordered".into()],
        reconcile_tool: Some("inv.query".into()),
        reconcile_cost: 2,
        reconcile_retiring: true,
        evidence_ttl_ms: Some(15_000),
        quasi_inverses: BTreeMap::from([
            ("Released".into(), vec!["noop".into()]),
            ("Reserved".into(), vec!["inv.release".into()]),
            ("Backordered".into(), vec!["inv.cancel_backorder".into()]),
        ]),
        allowed_residuals: BTreeMap::new(),
        resource_scope_fields: vec!["order_id".into(), "sku".into()],
        is_irreversible_egress: false,
        assumptions: vec![Assumption {
            id: "inv.lease_window".into(),
            description: "Reserved inventory remains held until evidence_ttl_ms unless explicitly released".into(),
            external_premise: true,
        }],
    };

    let notify = ToolContract {
        tool_name: "notify.send".to_string(),
        idempotency_key_field: Some("idempotency_key".to_string()),
        auto_retry_safe: false,
        state_domain: vec!["NotSent".into(), "Sent".into()],
        reconcile_tool: None,
        reconcile_cost: 0,
        reconcile_retiring: false,
        evidence_ttl_ms: None,
        quasi_inverses: BTreeMap::new(), // Irreversible!
        allowed_residuals: BTreeMap::new(),
        resource_scope_fields: vec!["order_id".into()],
        is_irreversible_egress: true,
        assumptions: vec![Assumption {
            id: "notify.irreversible".into(),
            description: "External customer notification cannot be undone once dispatched".into(),
            external_premise: true,
        }],
    };

    let policy = DomainPolicy {
        policy_id: "order_fulfillment_v1".into(),
        egress_preconditions: BTreeMap::from([(
            "notify.send".into(),
            vec![
                ("pay.state".into(), "Captured".into()),
                ("inv.state".into(), "Reserved".into()),
            ],
        )]),
        assumptions: vec![Assumption {
            id: "policy.no_exogenous_bypass".into(),
            description: "All managed mutations route through the gateway unless an exogenous drift event invalidates snapshots".into(),
            external_premise: true,
        }],
    };

    let conflicts = ResourceConflictMap {
        serialized_scopes: BTreeSet::from(["order_id".into(), "sku".into()]),
    };

    (vec![pay, inv, notify], policy, conflicts)
}
