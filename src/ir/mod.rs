//! Typed ANF Core IR, deterministic values, 3-ID identity model,
//! 4-axis orthogonal external effect contracts, frozen vows, and modular static analysis.

mod reachability;
mod validate;
use validate::ValShape;

use schemars::JsonSchema;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

/// Immutable content-addressed release artifact identifier.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize, JsonSchema)]
pub struct ArtifactId(pub String);

/// Source-code anchor ONLY. Never participates in runtime ledger identity.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize, JsonSchema)]
pub struct SiteId(pub String);

/// Named external effect contract identifier (e.g., "billing.charge").
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize, JsonSchema)]
pub struct EffectId(pub String);

/// Stable business operation identity: (instance_id, namespace, business_key).
/// Uses injective JSON-tuple canonical encoding (zero delimiter collision).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize, JsonSchema)]
pub struct OperationId {
    pub instance_id: String,
    pub namespace: String,
    pub business_key: String,
}

impl OperationId {
    pub fn new(
        instance_id: impl Into<String>,
        namespace: impl Into<String>,
        business_key: impl Into<String>,
    ) -> Self {
        Self {
            instance_id: instance_id.into(),
            namespace: namespace.into(),
            business_key: business_key.into(),
        }
    }

    /// Collision-free injective canonical key used in SQLite primary keys and digests.
    pub fn canonical_key(&self) -> String {
        serde_json::to_string(&(&self.instance_id, &self.namespace, &self.business_key))
            .unwrap_or_else(|_| {
                format!(
                    "{}:{}:{}:{}:{}:{}",
                    self.instance_id.len(),
                    self.instance_id,
                    self.namespace.len(),
                    self.namespace,
                    self.business_key.len(),
                    self.business_key
                )
            })
    }
}

impl fmt::Display for OperationId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{}/{}/{}",
            self.instance_id, self.namespace, self.business_key
        )
    }
}

/// Unique identifier for a single network/worker delivery attempt.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize, JsonSchema)]
pub struct AttemptId(pub String);

/// Pure, deterministic, Codec-serializable value domain.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize, JsonSchema)]
pub enum Val {
    Unit,
    Bool(bool),
    Int(i64),
    Str(String),
    List(Vec<Val>),
    Record(BTreeMap<String, Val>),
    Variant { tag: String, payload: Box<Val> },
    /// Binary domain result (pure / known domain error; NEVER carries External Unknown).
    ResultOk(Box<Val>),
    ResultErr(Box<Val>),
    /// Unforgeable ledger-issued reference to a persistent obligation (literal construction forbidden statically).
    OpRef(Box<OperationId>),
    /// Dedicated 3-way external write result; `?` is statically & dynamically forbidden from swallowing Unknown.
    Outcome(OutcomeVal),
}

/// Dedicated 3-way result for external write / indeterminate interactions.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize, JsonSchema)]
pub enum OutcomeVal {
    Committed(Box<Val>),
    Failed(Box<Val>),
    Unknown(Box<OperationId>),
}

impl Val {
    pub fn record(entries: impl IntoIterator<Item = (impl Into<String>, Val)>) -> Self {
        let mut map = BTreeMap::new();
        for (k, v) in entries {
            map.insert(k.into(), v);
        }
        Val::Record(map)
    }

    pub fn variant(tag: impl Into<String>, payload: Val) -> Self {
        Val::Variant {
            tag: tag.into(),
            payload: Box::new(payload),
        }
    }

    /// Computes a canonical, collision-free BLAKE3 hex digest of this deterministic value.
    pub fn canonical_digest(&self) -> String {
        let mut hasher = blake3::Hasher::new();
        self.write_canonical(&mut hasher);
        hasher.finalize().to_hex().to_string()
    }

    fn write_canonical(&self, h: &mut blake3::Hasher) {
        match self {
            Val::Unit => {
                h.update(&[0x00]);
            }
            Val::Bool(b) => {
                h.update(&[0x01, u8::from(*b)]);
            }
            Val::Int(n) => {
                h.update(&[0x02]);
                h.update(&n.to_le_bytes());
            }
            Val::Str(s) => {
                h.update(&[0x03]);
                h.update(&(s.len() as u64).to_le_bytes());
                h.update(s.as_bytes());
            }
            Val::List(items) => {
                h.update(&[0x04]);
                h.update(&(items.len() as u64).to_le_bytes());
                for item in items {
                    item.write_canonical(h);
                }
            }
            Val::Record(map) => {
                h.update(&[0x05]);
                h.update(&(map.len() as u64).to_le_bytes());
                for (k, v) in map {
                    h.update(&(k.len() as u64).to_le_bytes());
                    h.update(k.as_bytes());
                    v.write_canonical(h);
                }
            }
            Val::Variant { tag, payload } => {
                h.update(&[0x06]);
                h.update(&(tag.len() as u64).to_le_bytes());
                h.update(tag.as_bytes());
                payload.write_canonical(h);
            }
            Val::ResultOk(v) => {
                h.update(&[0x07]);
                v.write_canonical(h);
            }
            Val::ResultErr(e) => {
                h.update(&[0x08]);
                e.write_canonical(h);
            }
            Val::OpRef(op) => {
                h.update(&[0x09]);
                let key = op.canonical_key();
                h.update(&(key.len() as u64).to_le_bytes());
                h.update(key.as_bytes());
            }
            Val::Outcome(out) => match out {
                OutcomeVal::Committed(v) => {
                    h.update(&[0x0A]);
                    v.write_canonical(h);
                }
                OutcomeVal::Failed(e) => {
                    h.update(&[0x0B]);
                    e.write_canonical(h);
                }
                OutcomeVal::Unknown(op) => {
                    h.update(&[0x0C]);
                    let key = op.canonical_key();
                    h.update(&(key.len() as u64).to_le_bytes());
                    h.update(key.as_bytes());
                }
            },
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        if let Val::Str(s) = self {
            Some(s.as_str())
        } else {
            None
        }
    }

    pub fn as_int(&self) -> Option<i64> {
        if let Val::Int(n) = self {
            Some(*n)
        } else {
            None
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        if let Val::Bool(b) = self {
            Some(*b)
        } else {
            None
        }
    }

    pub fn get_field(&self, field: &str) -> Option<&Val> {
        if let Val::Record(m) = self {
            m.get(field)
        } else {
            None
        }
    }

    /// Recursively checks whether a literal embeds a forged `OpRef` or `Outcome`.
    pub fn contains_forged_handle(&self) -> bool {
        match self {
            Val::OpRef(_) | Val::Outcome(_) => true,
            Val::List(xs) => xs.iter().any(Val::contains_forged_handle),
            Val::Record(m) => m.values().any(Val::contains_forged_handle),
            Val::Variant { payload, .. } | Val::ResultOk(payload) | Val::ResultErr(payload) => {
                payload.contains_forged_handle()
            }
            Val::Unit | Val::Bool(_) | Val::Int(_) | Val::Str(_) => false,
        }
    }
}

/// Kind of external effect.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub enum EffectKind {
    ReadOnly,
    ExternalWrite,
    ExternalWait,
}

/// Delivery policy decoupled from deduplication & reconciliation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub enum DeliveryPolicy {
    NoAutoRetry,
    AutoRetry { max_attempts: u32, backoff_ms: u64 },
}

/// Deduplication guarantee offered by the external service.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub enum DedupGuarantee {
    None,
    IdempotentBy { key_field: String, ttl_ms: u64 },
    Transactional { domain: String },
}

/// Payload persistence strategy for large objects / streams.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub enum PayloadMode {
    InlineJson,
    BlobRef {
        max_inline_bytes: usize,
        retention_ms: u64,
    },
}

/// Four-axis orthogonal contract for an external effect.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub struct EffectContract {
    pub id: EffectId,
    pub version: u32,
    pub kind: EffectKind,
    pub delivery: DeliveryPolicy,
    pub dedup: DedupGuarantee,
    pub reconcile: Option<EffectId>,
    pub compensate: Option<EffectId>,
    pub payload_mode: PayloadMode,
}

/// Pure deterministic expressions (no external side effects).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub enum PureExpr {
    Lit(Val),
    Var(String),
    Field(Box<PureExpr>, String),
    MakeRecord(Vec<(String, PureExpr)>),
    MakeList(Vec<PureExpr>),
    MakeVariant { tag: String, payload: Box<PureExpr> },
    MakeOk(Box<PureExpr>),
    MakeErr(Box<PureExpr>),
    Add(Box<PureExpr>, Box<PureExpr>),
    Sub(Box<PureExpr>, Box<PureExpr>),
    Eq(Box<PureExpr>, Box<PureExpr>),
    Ne(Box<PureExpr>, Box<PureExpr>),
    Gt(Box<PureExpr>, Box<PureExpr>),
    Lt(Box<PureExpr>, Box<PureExpr>),
    And(Box<PureExpr>, Box<PureExpr>),
    Or(Box<PureExpr>, Box<PureExpr>),
    Not(Box<PureExpr>),
    ConcatStr(Vec<PureExpr>),
    ListLen(Box<PureExpr>),
    PureCall { func: String, args: Vec<PureExpr> },
}

impl PureExpr {
    pub fn references_any(&self, vars: &BTreeSet<String>) -> bool {
        match self {
            PureExpr::Lit(_) => false,
            PureExpr::Var(v) => vars.contains(v),
            PureExpr::Field(b, _)
            | PureExpr::MakeVariant { payload: b, .. }
            | PureExpr::MakeOk(b)
            | PureExpr::MakeErr(b)
            | PureExpr::Not(b)
            | PureExpr::ListLen(b) => b.references_any(vars),
            PureExpr::MakeRecord(fs) => fs.iter().any(|(_, e)| e.references_any(vars)),
            PureExpr::MakeList(xs) | PureExpr::ConcatStr(xs) => {
                xs.iter().any(|e| e.references_any(vars))
            }
            PureExpr::Add(a, b)
            | PureExpr::Sub(a, b)
            | PureExpr::Eq(a, b)
            | PureExpr::Ne(a, b)
            | PureExpr::Gt(a, b)
            | PureExpr::Lt(a, b)
            | PureExpr::And(a, b)
            | PureExpr::Or(a, b) => a.references_any(vars) || b.references_any(vars),
            PureExpr::PureCall { args, .. } => args.iter().any(|e| e.references_any(vars)),
        }
    }

    pub fn has_forged_handle_literal(&self) -> bool {
        match self {
            PureExpr::Lit(v) => v.contains_forged_handle(),
            PureExpr::Var(_) => false,
            PureExpr::Field(b, _)
            | PureExpr::MakeVariant { payload: b, .. }
            | PureExpr::MakeOk(b)
            | PureExpr::MakeErr(b)
            | PureExpr::Not(b)
            | PureExpr::ListLen(b) => b.has_forged_handle_literal(),
            PureExpr::MakeRecord(fs) => fs.iter().any(|(_, e)| e.has_forged_handle_literal()),
            PureExpr::MakeList(xs) | PureExpr::ConcatStr(xs) => {
                xs.iter().any(PureExpr::has_forged_handle_literal)
            }
            PureExpr::Add(a, b)
            | PureExpr::Sub(a, b)
            | PureExpr::Eq(a, b)
            | PureExpr::Ne(a, b)
            | PureExpr::Gt(a, b)
            | PureExpr::Lt(a, b)
            | PureExpr::And(a, b)
            | PureExpr::Or(a, b) => a.has_forged_handle_literal() || b.has_forged_handle_literal(),
            PureExpr::PureCall { args, .. } => {
                args.iter().any(PureExpr::has_forged_handle_literal)
            }
        }
    }

    /// True if evaluating this pure expression can NEVER yield a `Val::OpRef`.
    pub fn definitely_not_opref(&self, non_opref_vars: &BTreeSet<String>) -> bool {
        match self {
            PureExpr::Lit(v) => !matches!(v, Val::OpRef(_)),
            PureExpr::Var(name) => non_opref_vars.contains(name),
            PureExpr::MakeVariant { .. }
            | PureExpr::MakeOk(_)
            | PureExpr::MakeErr(_)
            | PureExpr::Not(_)
            | PureExpr::ListLen(_)
            | PureExpr::MakeRecord(_)
            | PureExpr::MakeList(_)
            | PureExpr::ConcatStr(_)
            | PureExpr::Add(_, _)
            | PureExpr::Sub(_, _)
            | PureExpr::Eq(_, _)
            | PureExpr::Ne(_, _)
            | PureExpr::Gt(_, _)
            | PureExpr::Lt(_, _)
            | PureExpr::And(_, _)
            | PureExpr::Or(_, _) => true,
            PureExpr::Field(_, _) | PureExpr::PureCall { .. } => false,
        }
    }
}

/// Exhaustive pattern for Core `Match`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub enum Pat {
    Wild,
    Var(String),
    Lit(Val),
    Variant { tag: String, bind: String },
    ResultOk(String),
    ResultErr(String),
    OutcomeCommitted(String),
    OutcomeFailed(String),
    OutcomeUnknown(String),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub struct MatchArm {
    pub pat: Pat,
    pub body: CoreExpr,
}

/// Explicit ledger obligation disposition action.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub enum ObligationAction {
    Reconcile { query_effect: EffectId },
    Compensate {
        comp_effect: EffectId,
        comp_business_key: PureExpr,
        comp_input: PureExpr,
    },
    Escalate { queue: String, reason: PureExpr },
    Settle,
}

impl ObligationAction {
    /// Canonical BLAKE3 digest binding action variant, target effect/queue, compensation key, and payload.
    /// Used to verify exact `ObligationOp` replay integrity (fixes P0-2!).
    pub fn canonical_digest(&self, comp_key: Option<&str>, payload: Option<&Val>) -> String {
        let mut h = blake3::Hasher::new();
        let tag_and_meta: (&str, &str) = match self {
            ObligationAction::Reconcile { query_effect } => ("Reconcile", &query_effect.0),
            ObligationAction::Compensate { comp_effect, .. } => ("Compensate", &comp_effect.0),
            ObligationAction::Escalate { queue, .. } => ("Escalate", queue.as_str()),
            ObligationAction::Settle => ("Settle", ""),
        };
        h.update(tag_and_meta.0.as_bytes());
        h.update(&[0]);
        h.update(tag_and_meta.1.as_bytes());
        h.update(&[0]);
        if let Some(ck) = comp_key {
            h.update(&[1]);
            h.update(ck.as_bytes());
        } else {
            h.update(&[0]);
        }
        h.update(&[0]);
        if let Some(p) = payload {
            h.update(&[1]);
            h.update(p.canonical_digest().as_bytes());
        } else {
            h.update(&[0]);
        }
        h.finalize().to_hex().to_string()
    }
}

/// Shared structural nesting depth budget for CoreExpr (blocks, if, match, race).
/// 20 levels * max 5 JSON nesting levels per nested Race = 100 < 128 serde_json limit AND
/// safe on Windows 1MB debug stacks — guarantees every checked program reloads cleanly!
pub const MAX_IR_DEPTH: usize = 20;

/// Shared structural nesting depth budget for PureExpr (binary/unary/record/list/call trees).
pub const MAX_PURE_DEPTH: usize = 28;

/// Non-branching sequential step inside a flat `CoreExpr::Block`.
/// Prevents O(N) AST nesting / stack overflow / serde_json recursion limit on long workflows!
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub enum CoreStep {
    Let {
        name: String,
        expr: PureExpr,
    },
    TryResult {
        expr: PureExpr,
        bind_ok: String,
    },
    Perform {
        site_id: SiteId,
        effect: EffectId,
        business_key: PureExpr,
        input: PureExpr,
        bind: String,
    },
    Race {
        site_id: SiteId,
        left: Box<CoreExpr>,
        right: Box<CoreExpr>,
        bind_winner: String,
        bind_pending_refs: String,
    },
    ObligationOp {
        site_id: SiteId,
        target_ref: PureExpr,
        action: ObligationAction,
        bind: String,
    },
}

/// Typed ANF Core Expression: pure computation separated cleanly from explicit `Perform` / `Race`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub enum CoreExpr {
    Return(PureExpr),
    /// Flat sequence of sequential steps ending in `tail` (O(1) stack & JSON nesting for arbitrary workflow lengths!).
    Block {
        steps: Vec<CoreStep>,
        tail: Box<CoreExpr>,
    },
    Let {
        name: String,
        expr: PureExpr,
        next: Box<CoreExpr>,
    },
    If {
        cond: PureExpr,
        then_branch: Box<CoreExpr>,
        else_branch: Box<CoreExpr>,
    },
    Match {
        scrutinee: PureExpr,
        arms: Vec<MatchArm>,
    },
    /// Explicit `?` propagation ONLY on binary ResultOk/ResultErr.
    /// Statically and dynamically FORBIDDEN on `Val::Outcome`.
    TryResult {
        expr: PureExpr,
        bind_ok: String,
        next: Box<CoreExpr>,
    },
    /// Single durable interaction primitive.
    Perform {
        site_id: SiteId,
        effect: EffectId,
        business_key: PureExpr,
        input: PureExpr,
        bind: String,
        next: Box<CoreExpr>,
    },
    /// Structured race (out-of-model in M1 replay until completion ordering is persisted in M2).
    Race {
        site_id: SiteId,
        left: Box<CoreExpr>,
        right: Box<CoreExpr>,
        bind_winner: String,
        bind_pending_refs: String,
        next: Box<CoreExpr>,
    },
    /// Explicit ledger obligation state transition.
    ObligationOp {
        site_id: SiteId,
        target_ref: PureExpr,
        action: ObligationAction,
        bind: String,
        next: Box<CoreExpr>,
    },
}


/// Pure deterministic helper function (cannot `Perform`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub struct PureFnDef {
    pub name: String,
    pub params: Vec<String>,
    pub body: PureExpr,
}

/// Durable workflow entry definition.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub struct WorkflowDef {
    pub name: String,
    pub params: Vec<String>,
    pub body: CoreExpr,
    /// Continuation handler for late external events or post-crash obligation recovery.
    pub on_late_event: Option<LateEventHandler>,
    /// Optional recovery handler invoked when an Unknown external write must be recovered after crash/TTL.
    pub on_unknown_recovery: Option<LateEventHandler>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub struct LateEventHandler {
    pub event_param: String,
    pub op_ref_param: String,
    pub body: CoreExpr,
}

impl LateEventHandler {
    /// Strict handler-aware L2 reachability: requires a reachable `ObligationOp` whose target
    /// resolves to `self.op_ref_param` (or a live alias of it) with a valid contract.
    /// Rejects definitely non-OpRef targets (like `settle(unit)`) and unrelated external writes.
    pub fn has_reachable_actionable_disposition(
        &self,
        contracts: &BTreeMap<EffectId, EffectContract>,
    ) -> bool {
        let env = BTreeMap::new();
        let mut shapes = BTreeMap::new();
        shapes.insert(self.op_ref_param.clone(), ValShape::OpRefAlias);
        self.body
            .has_reachable_actionable_with_env(&env, Some(contracts), true, &shapes)
    }
}

/// Built-in monitorable safety property templates (log-projected).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub enum SafetyTemplate {
    AtMostOnceCommit { effect: EffectId },
    NoUnsettledChargeAfterCancel {
        charge_effect: EffectId,
        refund_effect: EffectId,
    },
    RefundAtMostOncePerCharge { refund_effect: EffectId },
    NoBlindRetryAfterDedupExpiry { effect: EffectId },
}

/// A future commitment allowed by the frozen old release, used by L4 Epistemic Conservation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub enum FutureCommitment {
    CancelAnyItem {
        item_keys: Vec<String>,
        charge_effect: EffectId,
        refund_effect: EffectId,
    },
    CancelSpecificItems {
        allowed_keys: Vec<String>,
        charge_effect: EffectId,
        refund_effect: EffectId,
    },
    AggregateOnly { charge_effect: EffectId },
    /// M7 Multi-valued finite lifecycle commitment (e.g. `NotApplied / Authorized / Captured / Refunded`).
    MultiStateLifecycle {
        effect: EffectId,
        states: Vec<String>,
        item_keys: Vec<String>,
    },
    /// M7 Cross-effect coupled invariant: `lhs_effect[k] == lhs_state => rhs_effect[k] == rhs_state`.
    CrossEffectCoupled {
        lhs_effect: EffectId,
        lhs_state: String,
        rhs_effect: EffectId,
        rhs_state: String,
        item_keys: Vec<String>,
    },
}

/// Independently frozen commitment artifact attached to a release.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub struct FrozenVow {
    pub vow_id: String,
    pub safety_templates: Vec<SafetyTemplate>,
    pub future_commitments: Vec<FutureCommitment>,
}

impl FrozenVow {
    pub fn empty() -> Self {
        Self {
            vow_id: "vow:empty".to_string(),
            safety_templates: Vec::new(),
            future_commitments: Vec::new(),
        }
    }

    /// Monotonic union of two vows so chained upgrades can NEVER drop prior commitments (fixes P0-1!).
    pub fn merge(&self, other: &Self) -> Self {
        let mut safety_templates = self.safety_templates.clone();
        for s in &other.safety_templates {
            if !safety_templates.contains(s) {
                safety_templates.push(s.clone());
            }
        }
        let mut future_commitments = self.future_commitments.clone();
        for c in &other.future_commitments {
            if !future_commitments.contains(c) {
                future_commitments.push(c.clone());
            }
        }
        let vow_id = if self.vow_id == other.vow_id {
            self.vow_id.clone()
        } else if self.safety_templates.is_empty() && self.future_commitments.is_empty() {
            other.vow_id.clone()
        } else if other.safety_templates.is_empty() && other.future_commitments.is_empty() {
            self.vow_id.clone()
        } else {
            format!("{}+{}", self.vow_id, other.vow_id)
        };
        Self {
            vow_id,
            safety_templates,
            future_commitments,
        }
    }

    pub fn content_hash(&self) -> String {
        let mut hasher = blake3::Hasher::new();
        let _ = serde_json::to_writer(&mut hasher, self);
        hasher.finalize().to_hex().to_string()
    }
}

/// Complete typed Mneme program artifact.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub struct Program {
    pub artifact_id: ArtifactId,
    pub core_semantics_ver: u32,
    pub contracts: BTreeMap<EffectId, EffectContract>,
    /// Retained read-only reconciliation/query capabilities available in this release.
    pub retained_queries: BTreeSet<EffectId>,
    /// Per-item evidence keys this release's ledger/state schema can retain and read.
    pub retained_evidence_keys: BTreeSet<String>,
    /// Whether this release retains aggregate count observability (needed for `AggregateOnly`).
    pub retains_aggregate_summary: bool,
    pub pure_fns: BTreeMap<String, PureFnDef>,
    pub workflow: WorkflowDef,
    pub frozen_vow: FrozenVow,
    /// Deterministic pure-step fuel limit.
    pub fuel_limit: u64,
}


impl Program {
    /// Content hash over the full immutable release artifact (binds code + contracts + frozen vow).
    pub fn content_hash(&self) -> String {
        let mut hasher = blake3::Hasher::new();
        let _ = serde_json::to_writer(&mut hasher, self);
        hasher.finalize().to_hex().to_string()
    }

}
