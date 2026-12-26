//! Typed ANF Core IR, deterministic values, 3-ID identity model,
//! 4-axis orthogonal external effect contracts, frozen vows, and flow-sensitive static validation.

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

impl CoreExpr {
    /// Constant-propagating reachability check for actionable external/obligation handling (closes P0-4!).
    /// Rejects dead branches such as `let x = false; if x { Settle }`, `if false { Perform }`,
    /// `TryResult(MakeErr(Var(event))) -> Settle`, and constant-folded dead match arms.
    pub fn has_reachable_actionable_disposition(&self) -> bool {
        let env = BTreeMap::new();
        let shapes = BTreeMap::new();
        self.has_reachable_actionable_with_env(&env, None, false, &shapes)
    }

    /// Contract-aware reachability check: only `ObligationOp` or `ExternalWrite` `Perform`
    /// count directly as actionable dispositions; `ReadOnly` queries must lead to a reachable
    /// disposition in `next` (closes P0-4!).
    pub fn has_reachable_actionable_disposition_for(
        &self,
        contracts: &BTreeMap<EffectId, EffectContract>,
    ) -> bool {
        let env = BTreeMap::new();
        let shapes = BTreeMap::new();
        self.has_reachable_actionable_with_env(&env, Some(contracts), false, &shapes)
    }

    fn obligation_op_actionable(
        target_ref: &PureExpr,
        action: &ObligationAction,
        contracts: Option<&BTreeMap<EffectId, EffectContract>>,
        require_tracked_opref: bool,
        shapes: &BTreeMap<String, ValShape>,
    ) -> Option<bool> {
        let shape = eval_val_shape(target_ref, shapes);
        if shape.is_definitely_not_opref() {
            return Some(false);
        }
        if let Some(cmap) = contracts {
            match action {
                ObligationAction::Reconcile { query_effect } => {
                    if !cmap
                        .get(query_effect)
                        .is_some_and(|c| c.kind == EffectKind::ReadOnly)
                    {
                        return Some(false);
                    }
                }
                ObligationAction::Compensate { comp_effect, .. } => {
                    if !cmap
                        .get(comp_effect)
                        .is_some_and(|c| c.kind == EffectKind::ExternalWrite)
                    {
                        return Some(false);
                    }
                }
                ObligationAction::Settle | ObligationAction::Escalate { .. } => {}
            }
        }
        if require_tracked_opref {
            if matches!(shape, ValShape::OpRefAlias) {
                return Some(true);
            }
            return None;
        }
        Some(true)
    }

    fn has_reachable_actionable_with_env(
        &self,
        env: &BTreeMap<String, ConstAbs>,
        contracts: Option<&BTreeMap<EffectId, EffectContract>>,
        require_tracked_opref: bool,
        shapes: &BTreeMap<String, ValShape>,
    ) -> bool {
        match self {
            CoreExpr::Return(_) => false,
            CoreExpr::Block { steps, tail } => {
                let mut cur_env = env.clone();
                let mut cur_shapes = shapes.clone();
                for step in steps {
                    match step {
                        CoreStep::Let { name, expr } => {
                            if let Some(v) = eval_const_abs(expr, &cur_env) {
                                cur_env.insert(name.clone(), v);
                            } else {
                                cur_env.remove(name);
                            }
                            let shape = eval_val_shape(expr, &cur_shapes);
                            set_val_shape(&mut cur_shapes, name, shape);
                        }
                        CoreStep::TryResult { expr, bind_ok } => {
                            let shape = eval_val_shape(expr, &cur_shapes);
                            if matches!(shape, ValShape::Err(_)) || shape.is_definitely_not_result() {
                                return false;
                            }
                            match eval_const_abs(expr, &cur_env) {
                                Some(ConstAbs::Exact(Val::ResultErr(_)))
                                | Some(ConstAbs::KnownErr) => return false,
                                Some(ConstAbs::Exact(Val::ResultOk(inner))) => {
                                    let inner_shape = val_shape_of_val(&inner);
                                    cur_env.insert(bind_ok.clone(), ConstAbs::Exact(*inner));
                                    set_val_shape(&mut cur_shapes, bind_ok, inner_shape);
                                }
                                _ => {
                                    cur_env.remove(bind_ok);
                                    let inner_shape = shape.ok_payload();
                                    set_val_shape(&mut cur_shapes, bind_ok, inner_shape);
                                }
                            }
                        }
                        CoreStep::ObligationOp {
                            target_ref,
                            action,
                            bind,
                            ..
                        } => {
                            if let Some(res) = Self::obligation_op_actionable(
                                target_ref,
                                action,
                                contracts,
                                require_tracked_opref,
                                &cur_shapes,
                            ) {
                                return res;
                            }
                            cur_env.remove(bind);
                            set_val_shape(
                                &mut cur_shapes,
                                bind,
                                obligation_action_result_shape(action),
                            );
                        }
                        CoreStep::Perform { effect, bind, .. } => {
                            if !require_tracked_opref
                                && let Some(cmap) = contracts
                                && cmap
                                    .get(effect)
                                    .is_some_and(|c| c.kind == EffectKind::ExternalWrite)
                            {
                                return true;
                            }
                            cur_env.remove(bind);
                            if contracts
                                .and_then(|c| c.get(effect))
                                .is_some_and(|c| c.kind == EffectKind::ExternalWrite)
                            {
                                set_val_shape(&mut cur_shapes, bind, ValShape::NonOpRef);
                            } else {
                                cur_shapes.remove(bind);
                            }
                        }
                        CoreStep::Race {
                            left,
                            right,
                            bind_winner,
                            bind_pending_refs,
                            ..
                        } => {
                            if left.has_reachable_actionable_with_env(
                                &cur_env,
                                contracts,
                                require_tracked_opref,
                                &cur_shapes,
                            ) || right.has_reachable_actionable_with_env(
                                &cur_env,
                                contracts,
                                require_tracked_opref,
                                &cur_shapes,
                            ) {
                                return true;
                            }
                            cur_env.remove(bind_winner);
                            cur_env.remove(bind_pending_refs);
                            cur_shapes.remove(bind_winner);
                            set_val_shape(&mut cur_shapes, bind_pending_refs, ValShape::NonOpRef);
                        }
                    }
                }
                tail.has_reachable_actionable_with_env(
                    &cur_env,
                    contracts,
                    require_tracked_opref,
                    &cur_shapes,
                )
            }
            CoreExpr::Let { name, expr, next } => {
                let mut child = env.clone();
                if let Some(v) = eval_const_abs(expr, env) {
                    child.insert(name.clone(), v);
                } else {
                    child.remove(name);
                }
                let mut child_shapes = shapes.clone();
                set_val_shape(&mut child_shapes, name, eval_val_shape(expr, shapes));
                next.has_reachable_actionable_with_env(
                    &child,
                    contracts,
                    require_tracked_opref,
                    &child_shapes,
                )
            }
            CoreExpr::TryResult {
                expr,
                bind_ok,
                next,
            } => {
                let shape = eval_val_shape(expr, shapes);
                if matches!(shape, ValShape::Err(_)) || shape.is_definitely_not_result() {
                    return false;
                }
                match eval_const_abs(expr, env) {
                    // `MakeErr(anything)` ALWAYS early-returns Err regardless of dynamic payload!
                    Some(ConstAbs::Exact(Val::ResultErr(_))) | Some(ConstAbs::KnownErr) => false,
                    Some(ConstAbs::Exact(Val::ResultOk(inner))) => {
                        let mut child = env.clone();
                        let mut child_shapes = shapes.clone();
                        let inner_shape = val_shape_of_val(&inner);
                        child.insert(bind_ok.clone(), ConstAbs::Exact(*inner));
                        set_val_shape(&mut child_shapes, bind_ok, inner_shape);
                        next.has_reachable_actionable_with_env(
                            &child,
                            contracts,
                            require_tracked_opref,
                            &child_shapes,
                        )
                    }
                    _ => {
                        let mut child = env.clone();
                        child.remove(bind_ok);
                        let mut child_shapes = shapes.clone();
                        let inner_shape = shape.ok_payload();
                        set_val_shape(&mut child_shapes, bind_ok, inner_shape);
                        next.has_reachable_actionable_with_env(
                            &child,
                            contracts,
                            require_tracked_opref,
                            &child_shapes,
                        )
                    }
                }
            }
            CoreExpr::If {
                cond,
                then_branch,
                else_branch,
            } => match eval_const_abs(cond, env) {
                Some(ConstAbs::Exact(Val::Bool(true))) => then_branch
                    .has_reachable_actionable_with_env(env, contracts, require_tracked_opref, shapes),
                Some(ConstAbs::Exact(Val::Bool(false))) => else_branch
                    .has_reachable_actionable_with_env(env, contracts, require_tracked_opref, shapes),
                _ => {
                    then_branch.has_reachable_actionable_with_env(
                        env,
                        contracts,
                        require_tracked_opref,
                        shapes,
                    ) || else_branch.has_reachable_actionable_with_env(
                        env,
                        contracts,
                        require_tracked_opref,
                        shapes,
                    )
                }
            },
            CoreExpr::Match { scrutinee, arms } => {
                let scr_shape = eval_val_shape(scrutinee, shapes);
                match eval_const_abs(scrutinee, env) {
                    Some(ConstAbs::Exact(sv)) => {
                        for arm in arms {
                            if let Some(binding) = match_const_pat(&arm.pat, &sv) {
                                let mut child = env.clone();
                                let mut child_shapes = shapes.clone();
                                if let Some((k, v)) = binding {
                                    let s = val_shape_of_val(&v);
                                    set_val_shape(&mut child_shapes, &k, s);
                                    child.insert(k, ConstAbs::Exact(v));
                                }
                                return arm.body.has_reachable_actionable_with_env(
                                    &child,
                                    contracts,
                                    require_tracked_opref,
                                    &child_shapes,
                                );
                            }
                        }
                        false
                    }
                    Some(ConstAbs::KnownErr) => {
                        for arm in arms {
                            match &arm.pat {
                                Pat::ResultErr(bind) => {
                                    let mut child = env.clone();
                                    child.remove(bind);
                                    let mut child_shapes = shapes.clone();
                                    let inner = scr_shape.err_payload();
                                    set_val_shape(&mut child_shapes, bind, inner);
                                    return arm.body.has_reachable_actionable_with_env(
                                        &child,
                                        contracts,
                                        require_tracked_opref,
                                        &child_shapes,
                                    );
                                }
                                Pat::Wild => {
                                    return arm.body.has_reachable_actionable_with_env(
                                        env,
                                        contracts,
                                        require_tracked_opref,
                                        shapes,
                                    );
                                }
                                Pat::Var(bind) => {
                                    let mut child = env.clone();
                                    child.insert(bind.clone(), ConstAbs::KnownErr);
                                    let mut child_shapes = shapes.clone();
                                    set_val_shape(&mut child_shapes, bind, scr_shape.clone());
                                    return arm.body.has_reachable_actionable_with_env(
                                        &child,
                                        contracts,
                                        require_tracked_opref,
                                        &child_shapes,
                                    );
                                }
                                _ => {}
                            }
                        }
                        false
                    }
                    Some(ConstAbs::KnownOk) => {
                        for arm in arms {
                            match &arm.pat {
                                Pat::ResultOk(bind) => {
                                    let mut child = env.clone();
                                    child.remove(bind);
                                    let mut child_shapes = shapes.clone();
                                    let inner = scr_shape.ok_payload();
                                    set_val_shape(&mut child_shapes, bind, inner);
                                    return arm.body.has_reachable_actionable_with_env(
                                        &child,
                                        contracts,
                                        require_tracked_opref,
                                        &child_shapes,
                                    );
                                }
                                Pat::Wild => {
                                    return arm.body.has_reachable_actionable_with_env(
                                        env,
                                        contracts,
                                        require_tracked_opref,
                                        shapes,
                                    );
                                }
                                Pat::Var(bind) => {
                                    let mut child = env.clone();
                                    child.insert(bind.clone(), ConstAbs::KnownOk);
                                    let mut child_shapes = shapes.clone();
                                    set_val_shape(&mut child_shapes, bind, scr_shape.clone());
                                    return arm.body.has_reachable_actionable_with_env(
                                        &child,
                                        contracts,
                                        require_tracked_opref,
                                        &child_shapes,
                                    );
                                }
                                _ => {}
                            }
                        }
                        false
                    }
                    Some(ConstAbs::KnownVariant(ref tag)) => {
                        for arm in arms {
                            match &arm.pat {
                                Pat::Variant { tag: pt, bind } if pt == tag => {
                                    let mut child = env.clone();
                                    child.remove(bind);
                                    let mut child_shapes = shapes.clone();
                                    child_shapes.remove(bind);
                                    return arm.body.has_reachable_actionable_with_env(
                                        &child,
                                        contracts,
                                        require_tracked_opref,
                                        &child_shapes,
                                    );
                                }
                                Pat::Wild => {
                                    return arm.body.has_reachable_actionable_with_env(
                                        env,
                                        contracts,
                                        require_tracked_opref,
                                        shapes,
                                    );
                                }
                                Pat::Var(bind) => {
                                    let mut child = env.clone();
                                    child.insert(bind.clone(), ConstAbs::KnownVariant(tag.clone()));
                                    let mut child_shapes = shapes.clone();
                                    set_val_shape(&mut child_shapes, bind, ValShape::NonOpRef);
                                    return arm.body.has_reachable_actionable_with_env(
                                        &child,
                                        contracts,
                                        require_tracked_opref,
                                        &child_shapes,
                                    );
                                }
                                _ => {}
                            }
                        }
                        false
                    }
                    None => {
                        let scrutinee_is_opref = matches!(scr_shape, ValShape::OpRefAlias);
                        let mut seen_pats: Vec<&Pat> = Vec::new();
                        for arm in arms {
                            let is_irrefutable = matches!(arm.pat, Pat::Wild | Pat::Var(_))
                                || (matches!(scr_shape, ValShape::Ok(_))
                                    && matches!(arm.pat, Pat::ResultOk(_)))
                                || (matches!(scr_shape, ValShape::Err(_))
                                    && matches!(arm.pat, Pat::ResultErr(_)));
                            let impossible_for_shape = (scrutinee_is_opref
                                && !matches!(arm.pat, Pat::Wild | Pat::Var(_) | Pat::Lit(Val::OpRef(_))))
                                || (matches!(scr_shape, ValShape::Ok(_))
                                    && !matches!(arm.pat, Pat::Wild | Pat::Var(_) | Pat::ResultOk(_)))
                                || (matches!(scr_shape, ValShape::Err(_))
                                    && !matches!(arm.pat, Pat::Wild | Pat::Var(_) | Pat::ResultErr(_)))
                                || (matches!(scr_shape, ValShape::ResultOf { .. })
                                    && !matches!(
                                        arm.pat,
                                        Pat::Wild | Pat::Var(_) | Pat::ResultOk(_) | Pat::ResultErr(_)
                                    ));
                            let shadowed = matches!(
                                &arm.pat,
                                Pat::Lit(_)
                                    | Pat::Variant { .. }
                                    | Pat::ResultOk(_)
                                    | Pat::ResultErr(_)
                                    | Pat::OutcomeCommitted(_)
                                    | Pat::OutcomeFailed(_)
                                    | Pat::OutcomeUnknown(_)
                            ) && seen_pats.iter().any(|p| match (p, &arm.pat) {
                                (Pat::Lit(a), Pat::Lit(b)) => a == b,
                                (Pat::Variant { tag: a, .. }, Pat::Variant { tag: b, .. }) => a == b,
                                (Pat::ResultOk(_), Pat::ResultOk(_)) => true,
                                (Pat::ResultErr(_), Pat::ResultErr(_)) => true,
                                (Pat::OutcomeCommitted(_), Pat::OutcomeCommitted(_)) => true,
                                (Pat::OutcomeFailed(_), Pat::OutcomeFailed(_)) => true,
                                (Pat::OutcomeUnknown(_), Pat::OutcomeUnknown(_)) => true,
                                _ => false,
                            });
                            if !shadowed && !impossible_for_shape {
                                let mut child = env.clone();
                                let mut child_shapes = shapes.clone();
                                if let Some(bind) = pat_binding_name(&arm.pat) {
                                    child.remove(bind);
                                    let bound_shape = match &arm.pat {
                                        Pat::Var(_) => scr_shape.clone(),
                                        Pat::ResultOk(_) => scr_shape.ok_payload(),
                                        Pat::ResultErr(_) => scr_shape.err_payload(),
                                        _ => ValShape::Unknown,
                                    };
                                    set_val_shape(&mut child_shapes, bind, bound_shape);
                                }
                                if arm.body.has_reachable_actionable_with_env(
                                    &child,
                                    contracts,
                                    require_tracked_opref,
                                    &child_shapes,
                                ) {
                                    return true;
                                }
                                seen_pats.push(&arm.pat);
                            }
                            let result_exhausted = matches!(scr_shape, ValShape::ResultOf { .. })
                                && seen_pats.iter().any(|p| matches!(p, Pat::ResultOk(_)))
                                && seen_pats.iter().any(|p| matches!(p, Pat::ResultErr(_)));
                            if is_irrefutable || result_exhausted {
                                break;
                            }
                        }
                        false
                    }
                }
            }
            CoreExpr::ObligationOp {
                target_ref,
                action,
                bind,
                next,
                ..
            } => {
                if let Some(res) = Self::obligation_op_actionable(
                    target_ref,
                    action,
                    contracts,
                    require_tracked_opref,
                    shapes,
                ) {
                    return res;
                }
                let mut child = env.clone();
                child.remove(bind);
                let mut child_shapes = shapes.clone();
                set_val_shape(
                    &mut child_shapes,
                    bind,
                    obligation_action_result_shape(action),
                );
                next.has_reachable_actionable_with_env(
                    &child,
                    contracts,
                    require_tracked_opref,
                    &child_shapes,
                )
            }
            CoreExpr::Perform {
                effect, bind, next, ..
            } => {
                if !require_tracked_opref
                    && let Some(cmap) = contracts
                    && cmap
                        .get(effect)
                        .is_some_and(|c| c.kind == EffectKind::ExternalWrite)
                {
                    return true;
                }
                let mut child = env.clone();
                child.remove(bind);
                let mut child_shapes = shapes.clone();
                if contracts
                    .and_then(|c| c.get(effect))
                    .is_some_and(|c| c.kind == EffectKind::ExternalWrite)
                {
                    set_val_shape(&mut child_shapes, bind, ValShape::NonOpRef);
                } else {
                    child_shapes.remove(bind);
                }
                next.has_reachable_actionable_with_env(
                    &child,
                    contracts,
                    require_tracked_opref,
                    &child_shapes,
                )
            }
            CoreExpr::Race {
                left,
                right,
                bind_winner,
                bind_pending_refs,
                next,
                ..
            } => {
                if left.has_reachable_actionable_with_env(
                    env,
                    contracts,
                    require_tracked_opref,
                    shapes,
                ) || right.has_reachable_actionable_with_env(
                    env,
                    contracts,
                    require_tracked_opref,
                    shapes,
                ) {
                    return true;
                }
                let mut child = env.clone();
                child.remove(bind_winner);
                child.remove(bind_pending_refs);
                let mut child_shapes = shapes.clone();
                child_shapes.remove(bind_winner);
                set_val_shape(&mut child_shapes, bind_pending_refs, ValShape::NonOpRef);
                next.has_reachable_actionable_with_env(
                    &child,
                    contracts,
                    require_tracked_opref,
                    &child_shapes,
                )
            }
        }
    }

    pub fn contains_race(&self) -> bool {
        match self {
            CoreExpr::Race { .. } => true,
            CoreExpr::Return(_) => false,
            CoreExpr::Block { steps, tail } => {
                steps.iter().any(|s| matches!(s, CoreStep::Race { .. })) || tail.contains_race()
            }
            CoreExpr::Let { next, .. }
            | CoreExpr::TryResult { next, .. }
            | CoreExpr::Perform { next, .. }
            | CoreExpr::ObligationOp { next, .. } => next.contains_race(),
            CoreExpr::If {
                then_branch,
                else_branch,
                ..
            } => then_branch.contains_race() || else_branch.contains_race(),
            CoreExpr::Match { arms, .. } => arms.iter().any(|a| a.body.contains_race()),
        }
    }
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

    /// Flow-sensitive static structural & Outcome-exhaustiveness validation (fixes P0-06, P0-12, P0-13, P1-06, P1-07):
    /// - Enforces shared nesting depth budget (`MAX_IR_DEPTH`) across CoreExpr and PureExpr.
    /// - Rejects forged `Val::OpRef` / `Val::Outcome` literals, empty matches, duplicate record keys,
    ///   unresolved/wrong-arity pure calls, and unbound lexical variables.
    /// - Enforces contract kinds on `reconcile`, `compensate`, `retained_queries`, and `ObligationOp`.
    /// - Tracks every ExternalWrite Outcome by binding identity (only bare `PureExpr::Var` aliases propagate it).
    /// - Rejects shadowing ANY live unhandled Outcome (including `let x = x == x`) and rejects dropping/returning
    ///   unhandled Outcomes without an explicit 3-arm `OutcomeCommitted`/`OutcomeFailed`/`OutcomeUnknown` match.
    pub fn static_validate(&self) -> Result<(), Vec<String>> {
        let mut errors = Vec::new();
        for pfn in self.pure_fns.values() {
            let mut param_scope = BTreeSet::new();
            for p in &pfn.params {
                if !param_scope.insert(p.clone()) {
                    errors.push(format!(
                        "Pure fn `{}` has duplicate parameter `{p}`",
                        pfn.name
                    ));
                }
            }
            self.validate_pure_expr(
                &pfn.body,
                &param_scope,
                0,
                &format!("Pure fn `{}`", pfn.name),
                &mut errors,
            );
        }
        // Validate contract metadata references (`reconcile` / `compensate`) point to declared contracts!
        for c in self.contracts.values() {
            if let Some(ref rec_id) = c.reconcile {
                match self.contracts.get(rec_id) {
                    Some(rc) if rc.kind == EffectKind::ReadOnly => {}
                    Some(_) => errors.push(format!(
                        "Contract `{}` reconcile `{}` must be a ReadOnly contract",
                        c.id.0, rec_id.0
                    )),
                    None => errors.push(format!(
                        "Contract `{}` reconcile references undeclared contract `{}`",
                        c.id.0, rec_id.0
                    )),
                }
            }
            if let Some(ref comp_id) = c.compensate {
                match self.contracts.get(comp_id) {
                    Some(cc) if cc.kind == EffectKind::ExternalWrite => {}
                    Some(_) => errors.push(format!(
                        "Contract `{}` compensate `{}` must be an ExternalWrite contract",
                        c.id.0, comp_id.0
                    )),
                    None => errors.push(format!(
                        "Contract `{}` compensate references undeclared contract `{}`",
                        c.id.0, comp_id.0
                    )),
                }
            }
        }
        // Validate retained_queries reference declared ReadOnly contracts (closes P1-07!).
        for q in &self.retained_queries {
            match self.contracts.get(q) {
                Some(qc) if qc.kind == EffectKind::ReadOnly => {}
                Some(_) => errors.push(format!(
                    "Retained query `{}` must be a ReadOnly contract",
                    q.0
                )),
                None => errors.push(format!(
                    "Retained query `{}` references undeclared contract",
                    q.0
                )),
            }
        }
        let mut wf_scope = BTreeSet::new();
        for p in &self.workflow.params {
            if !wf_scope.insert(p.clone()) {
                errors.push(format!(
                    "Workflow `{}` has duplicate parameter `{p}`",
                    self.workflow.name
                ));
            }
        }
        let mut next_oid = 0usize;
        self.validate_expr(
            &self.workflow.body,
            &OutcomeTracker::default(),
            &wf_scope,
            0,
            &mut next_oid,
            &mut errors,
        );
        if let Some(h) = &self.workflow.on_late_event {
            let mut h_scope = BTreeSet::new();
            h_scope.insert(h.event_param.clone());
            if !h_scope.insert(h.op_ref_param.clone()) {
                errors.push(format!(
                    "on_late_event has duplicate parameter `{}`",
                    h.op_ref_param
                ));
            }
            let mut h_tracker = OutcomeTracker::default();
            set_val_shape(&mut h_tracker.shapes, &h.op_ref_param, ValShape::OpRefAlias);
            self.validate_expr(
                &h.body,
                &h_tracker,
                &h_scope,
                0,
                &mut next_oid,
                &mut errors,
            );
        }
        if let Some(h) = &self.workflow.on_unknown_recovery {
            let mut h_scope = BTreeSet::new();
            h_scope.insert(h.event_param.clone());
            if !h_scope.insert(h.op_ref_param.clone()) {
                errors.push(format!(
                    "on_unknown_recovery has duplicate parameter `{}`",
                    h.op_ref_param
                ));
            }
            let mut h_tracker = OutcomeTracker::default();
            set_val_shape(&mut h_tracker.shapes, &h.op_ref_param, ValShape::OpRefAlias);
            self.validate_expr(
                &h.body,
                &h_tracker,
                &h_scope,
                0,
                &mut next_oid,
                &mut errors,
            );
        }
        // Guarantee EVERY statically valid Program reloads cleanly through the exact public JSON
        // deserializer (closes combined CoreExpr + PureExpr JSON nesting divergence between check & emit-ir!).
        // Fast path: serde_json's recursion limit is 128; programs with max combined AST/Val nesting
        // < 16 are mathematically guaranteed (< 4 + 16*4 = 68 < 128) to deserialize without hitting it.
        if errors.is_empty() && max_program_nesting_depth(self) >= 16 {
            match serde_json::to_vec(self) {
                Ok(raw) => {
                    if let Err(e) = serde_json::from_slice::<Program>(&raw) {
                        errors.push(format!(
                            "Program exceeds serializable IR nesting limit (cannot reload emitted JSON): {e}"
                        ));
                    }
                }
                Err(e) => {
                    errors.push(format!("Program failed IR serialization check: {e}"));
                }
            }
        }
        if errors.is_empty() {
            Ok(())
        } else {
            Err(errors)
        }
    }

    fn validate_pure_expr(
        &self,
        expr: &PureExpr,
        scope: &BTreeSet<String>,
        depth: usize,
        ctx: &str,
        errors: &mut Vec<String>,
    ) {
        if depth > MAX_PURE_DEPTH {
            errors.push(format!(
                "{ctx} exceeds maximum pure expression nesting depth ({MAX_PURE_DEPTH})"
            ));
            return;
        }
        match expr {
            PureExpr::Lit(v) => {
                if v.contains_forged_handle() {
                    errors.push(format!("{ctx} contains forged OpRef/Outcome literal"));
                }
            }
            PureExpr::Var(v) => {
                if !scope.contains(v) {
                    errors.push(format!("{ctx} references unbound variable `{v}`"));
                }
            }
            PureExpr::Field(b, _)
            | PureExpr::MakeVariant { payload: b, .. }
            | PureExpr::MakeOk(b)
            | PureExpr::MakeErr(b)
            | PureExpr::Not(b)
            | PureExpr::ListLen(b) => {
                self.validate_pure_expr(b, scope, depth + 1, ctx, errors);
            }
            PureExpr::MakeRecord(fs) => {
                let mut seen_keys = BTreeSet::new();
                for (k, e) in fs {
                    if !seen_keys.insert(k.as_str()) {
                        errors.push(format!("{ctx} record contains duplicate key `{k}`"));
                    }
                    self.validate_pure_expr(e, scope, depth + 1, ctx, errors);
                }
            }
            PureExpr::MakeList(xs) | PureExpr::ConcatStr(xs) => {
                for e in xs {
                    self.validate_pure_expr(e, scope, depth + 1, ctx, errors);
                }
            }
            PureExpr::Add(a, b)
            | PureExpr::Sub(a, b)
            | PureExpr::Eq(a, b)
            | PureExpr::Ne(a, b)
            | PureExpr::Gt(a, b)
            | PureExpr::Lt(a, b)
            | PureExpr::And(a, b)
            | PureExpr::Or(a, b) => {
                self.validate_pure_expr(a, scope, depth + 1, ctx, errors);
                self.validate_pure_expr(b, scope, depth + 1, ctx, errors);
            }
            PureExpr::PureCall { func, args } => {
                match self.pure_fns.get(func) {
                    Some(pfn) => {
                        if args.len() != pfn.params.len() {
                            errors.push(format!(
                                "{ctx} calls pure fn `{func}` with {} arg(s), expected {}",
                                args.len(),
                                pfn.params.len()
                            ));
                        }
                    }
                    None => {
                        errors.push(format!("{ctx} calls undeclared pure fn `{func}`"));
                    }
                }
                for a in args {
                    self.validate_pure_expr(a, scope, depth + 1, ctx, errors);
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn validate_step(
        &self,
        step: &CoreStep,
        tracker: &mut OutcomeTracker,
        scope: &mut BTreeSet<String>,
        depth: usize,
        next_oid: &mut usize,
        errors: &mut Vec<String>,
    ) {
        match step {
            CoreStep::Let { name, expr } => {
                self.validate_pure_expr(expr, scope, 0, &format!("Let `{name}`"), errors);
                // NEVER allow shadowing any live unhandled Outcome (even `let x = x == x`! Closes P0-06!).
                if tracker.var_to_id.contains_key(name) {
                    errors.push(format!(
                        "Variable `{name}` shadows an unhandled Outcome without matching it"
                    ));
                } else if let PureExpr::Var(src) = expr
                    && let Some(&oid) = tracker.var_to_id.get(src)
                {
                    // ONLY a bare variable alias propagates an Outcome identity!
                    tracker.var_to_id.insert(name.clone(), oid);
                }
                let shape = eval_val_shape(expr, &tracker.shapes);
                set_val_shape(&mut tracker.shapes, name, shape);
                scope.insert(name.clone());
            }
            CoreStep::TryResult { expr, bind_ok } => {
                self.validate_pure_expr(expr, scope, 0, "TryResult", errors);
                let outcome_vars: BTreeSet<String> = tracker.var_to_id.keys().cloned().collect();
                if expr.references_any(&outcome_vars) {
                    errors.push(
                        "Static error: TryResult (`?`) cannot operate on or wrap an external Outcome (cannot swallow Unknown)".to_string(),
                    );
                }
                if !tracker.live_ids.is_empty() {
                    errors.push(format!(
                        "Static error: TryResult (`?`) early-return edge would drop unhandled Outcome variable(s): {:?}",
                        outcome_vars
                    ));
                }
                if tracker.var_to_id.contains_key(bind_ok) {
                    errors.push(format!(
                        "TryResult binding `{bind_ok}` shadows an unhandled Outcome"
                    ));
                }
                let operand_shape = eval_val_shape(expr, &tracker.shapes);
                if operand_shape.is_definitely_not_result() {
                    errors.push(
                        "Static error: TryResult (`?`) operand is statically not a Result"
                            .to_string(),
                    );
                }
                let inner_shape = operand_shape.ok_payload();
                set_val_shape(&mut tracker.shapes, bind_ok, inner_shape);
                scope.insert(bind_ok.clone());
            }
            CoreStep::Perform {
                site_id,
                effect,
                business_key,
                input,
                bind,
            } => {
                let ctx = format!("Site `{}` Perform", site_id.0);
                self.validate_pure_expr(business_key, scope, 0, &ctx, errors);
                self.validate_pure_expr(input, scope, 0, &ctx, errors);
                if tracker.var_to_id.contains_key(bind) {
                    errors.push(format!(
                        "Site `{}` shadows unhandled Outcome `{bind}`",
                        site_id.0
                    ));
                }
                match self.contracts.get(effect) {
                    Some(c) => {
                        if c.kind == EffectKind::ExternalWrite {
                            let oid = *next_oid;
                            *next_oid += 1;
                            tracker.live_ids.insert(oid);
                            tracker.var_to_id.insert(bind.clone(), oid);
                            set_val_shape(&mut tracker.shapes, bind, ValShape::NonOpRef);
                        } else {
                            tracker.shapes.remove(bind);
                        }
                    }
                    None => {
                        errors.push(format!(
                            "Site `{}` references undeclared effect `{}`",
                            site_id.0, effect.0
                        ));
                    }
                }
                scope.insert(bind.clone());
            }
            CoreStep::Race {
                site_id,
                left,
                right,
                bind_winner,
                bind_pending_refs,
            } => {
                if bind_winner == bind_pending_refs {
                    errors.push(format!(
                        "Site `{}` Race uses duplicate binding name `{bind_winner}` for winner and pending refs",
                        site_id.0
                    ));
                }
                if tracker.var_to_id.contains_key(bind_winner) {
                    errors.push(format!(
                        "Site `{}` Race binding `{bind_winner}` shadows an unhandled Outcome",
                        site_id.0
                    ));
                }
                if tracker.var_to_id.contains_key(bind_pending_refs) {
                    errors.push(format!(
                        "Site `{}` Race binding `{bind_pending_refs}` shadows an unhandled Outcome",
                        site_id.0
                    ));
                }
                self.validate_expr(left, tracker, scope, depth + 1, next_oid, errors);
                self.validate_expr(right, tracker, scope, depth + 1, next_oid, errors);
                tracker.shapes.remove(bind_winner);
                set_val_shape(&mut tracker.shapes, bind_pending_refs, ValShape::NonOpRef);
                scope.insert(bind_winner.clone());
                scope.insert(bind_pending_refs.clone());
            }
            CoreStep::ObligationOp {
                site_id,
                target_ref,
                action,
                bind,
            } => {
                let ctx = format!("Site `{}` ObligationOp", site_id.0);
                self.validate_pure_expr(target_ref, scope, 0, &ctx, errors);
                if eval_val_shape(target_ref, &tracker.shapes).is_definitely_not_opref() {
                    errors.push(format!(
                        "Site `{}` ObligationOp target is statically not an OpRef",
                        site_id.0
                    ));
                }
                if tracker.var_to_id.contains_key(bind) {
                    errors.push(format!(
                        "Site `{}` ObligationOp binding `{bind}` shadows an unhandled Outcome",
                        site_id.0
                    ));
                }
                match action {
                    ObligationAction::Reconcile { query_effect } => match self.contracts.get(query_effect) {
                        Some(c) if c.kind == EffectKind::ReadOnly => {}
                        Some(_) => errors.push(format!(
                            "Site `{}` Reconcile query `{}` must be a ReadOnly contract",
                            site_id.0, query_effect.0
                        )),
                        None => errors.push(format!(
                            "Site `{}` Reconcile references undeclared query `{}`",
                            site_id.0, query_effect.0
                        )),
                    },
                    ObligationAction::Compensate {
                        comp_effect,
                        comp_business_key,
                        comp_input,
                    } => {
                        self.validate_pure_expr(comp_business_key, scope, 0, &ctx, errors);
                        self.validate_pure_expr(comp_input, scope, 0, &ctx, errors);
                        match self.contracts.get(comp_effect) {
                            Some(c) if c.kind == EffectKind::ExternalWrite => {}
                            Some(_) => errors.push(format!(
                                "Site `{}` Compensate effect `{}` must be an ExternalWrite contract",
                                site_id.0, comp_effect.0
                            )),
                            None => errors.push(format!(
                                "Site `{}` Compensate references undeclared effect `{}`",
                                site_id.0, comp_effect.0
                            )),
                        }
                    }
                    ObligationAction::Escalate { reason, .. } => {
                        self.validate_pure_expr(reason, scope, 0, &ctx, errors);
                    }
                    ObligationAction::Settle => {}
                }
                set_val_shape(
                    &mut tracker.shapes,
                    bind,
                    obligation_action_result_shape(action),
                );
                scope.insert(bind.clone());
            }
        }
    }

    fn validate_expr(
        &self,
        expr: &CoreExpr,
        tracker: &OutcomeTracker,
        scope: &BTreeSet<String>,
        depth: usize,
        next_oid: &mut usize,
        errors: &mut Vec<String>,
    ) {
        if depth > MAX_IR_DEPTH {
            errors.push(format!(
                "Core expression exceeds maximum structural nesting depth ({MAX_IR_DEPTH})"
            ));
            return;
        }
        match expr {
            CoreExpr::Return(p) => {
                self.validate_pure_expr(p, scope, 0, "Return", errors);
                if !tracker.live_ids.is_empty() {
                    let vars: BTreeSet<&String> = tracker.var_to_id.keys().collect();
                    errors.push(format!(
                        "Unhandled external Outcome variable(s) dropped/returned without exhaustive 3-way match: {vars:?}"
                    ));
                }
            }
            CoreExpr::Block { steps, tail } => {
                let mut cur_tracker = tracker.clone();
                let mut cur_scope = scope.clone();
                for step in steps {
                    self.validate_step(
                        step,
                        &mut cur_tracker,
                        &mut cur_scope,
                        depth,
                        next_oid,
                        errors,
                    );
                }
                self.validate_expr(tail, &cur_tracker, &cur_scope, depth + 1, next_oid, errors);
            }
            CoreExpr::Let { name, expr, next } => {
                let mut cur_tracker = tracker.clone();
                let mut cur_scope = scope.clone();
                let step = CoreStep::Let {
                    name: name.clone(),
                    expr: expr.clone(),
                };
                self.validate_step(&step, &mut cur_tracker, &mut cur_scope, depth, next_oid, errors);
                self.validate_expr(next, &cur_tracker, &cur_scope, depth + 1, next_oid, errors);
            }
            CoreExpr::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.validate_pure_expr(cond, scope, 0, "If condition", errors);
                self.validate_expr(then_branch, tracker, scope, depth + 1, next_oid, errors);
                self.validate_expr(else_branch, tracker, scope, depth + 1, next_oid, errors);
            }
            CoreExpr::Match { scrutinee, arms } => {
                self.validate_pure_expr(scrutinee, scope, 0, "Match scrutinee", errors);
                if arms.is_empty() {
                    errors.push("Match expression must have at least one arm".to_string());
                    return;
                }
                let scrutinee_outcome_id = match scrutinee {
                    PureExpr::Var(v) => tracker.var_to_id.get(v).copied(),
                    _ => None,
                };
                let mut has_committed = false;
                let mut has_failed = false;
                let mut has_unknown = false;
                let mut touches_outcome = scrutinee_outcome_id.is_some();
                let mut catchall_before_complete = false;

                for arm in arms {
                    match &arm.pat {
                        Pat::OutcomeCommitted(_) => {
                            touches_outcome = true;
                            has_committed = true;
                        }
                        Pat::OutcomeFailed(_) => {
                            touches_outcome = true;
                            has_failed = true;
                        }
                        Pat::OutcomeUnknown(_) => {
                            touches_outcome = true;
                            has_unknown = true;
                        }
                        Pat::Wild | Pat::Var(_) => {
                            if touches_outcome && !(has_committed && has_failed && has_unknown) {
                                catchall_before_complete = true;
                            }
                        }
                        Pat::Lit(v) if v.contains_forged_handle() => {
                            errors.push("Match pattern contains forged OpRef/Outcome literal".to_string());
                        }
                        _ => {}
                    }
                }

                if touches_outcome {
                    if catchall_before_complete {
                        errors.push(
                            "Wildcard/Var arm precedes complete 3-way Outcome match (cannot swallow Outcome::Unknown)".to_string(),
                        );
                    }
                    if !(has_committed && has_failed && has_unknown) {
                        errors.push(
                            "Non-exhaustive Outcome match: Committed, Failed, and Unknown must all be explicitly handled".to_string(),
                        );
                    }
                }

                let mut arm_tracker = tracker.clone();
                if let Some(oid) = scrutinee_outcome_id
                    && has_committed
                    && has_failed
                    && has_unknown
                    && !catchall_before_complete
                {
                    arm_tracker.live_ids.remove(&oid);
                    arm_tracker.var_to_id.retain(|_, id| *id != oid);
                }
                let scr_shape = eval_val_shape(scrutinee, &arm_tracker.shapes);
                let is_result_of = matches!(scr_shape, ValShape::ResultOf { .. });
                let mut seen_res_ok = false;
                let mut seen_res_err = false;
                let mut seen_res_catchall = false;
                for arm in arms {
                    if is_result_of {
                        if seen_res_catchall || (seen_res_ok && seen_res_err) {
                            errors.push(
                                "Static error: Unreachable match arm after exhaustive Result match"
                                    .to_string(),
                            );
                        } else {
                            match &arm.pat {
                                Pat::ResultOk(_) => {
                                    if seen_res_ok {
                                        errors.push(
                                            "Static error: Duplicate Ok arm in Result match"
                                                .to_string(),
                                        );
                                    }
                                    seen_res_ok = true;
                                }
                                Pat::ResultErr(_) => {
                                    if seen_res_err {
                                        errors.push(
                                            "Static error: Duplicate Err arm in Result match"
                                                .to_string(),
                                        );
                                    }
                                    seen_res_err = true;
                                }
                                Pat::Wild | Pat::Var(_) => {
                                    seen_res_catchall = true;
                                }
                                _ => {
                                    errors.push(
                                        "Static error: Match arm pattern is incompatible with Result scrutinee"
                                            .to_string(),
                                    );
                                }
                            }
                        }
                    }
                    let mut arm_scope = scope.clone();
                    let mut this_arm_tracker = arm_tracker.clone();
                    if let Some(bind) = pat_binding_name(&arm.pat) {
                        if this_arm_tracker.var_to_id.contains_key(bind) {
                            errors.push(format!(
                                "Match arm binding `{bind}` shadows an unhandled Outcome"
                            ));
                        }
                        let bound_shape = match &arm.pat {
                            Pat::Var(_) => scr_shape.clone(),
                            Pat::ResultOk(_) => scr_shape.ok_payload(),
                            Pat::ResultErr(_) => scr_shape.err_payload(),
                            Pat::OutcomeUnknown(_) => ValShape::OpRefAlias,
                            _ => ValShape::Unknown,
                        };
                        set_val_shape(&mut this_arm_tracker.shapes, bind, bound_shape);
                        arm_scope.insert(bind.to_string());
                    }
                    self.validate_expr(
                        &arm.body,
                        &this_arm_tracker,
                        &arm_scope,
                        depth + 1,
                        next_oid,
                        errors,
                    );
                }
                if is_result_of && !seen_res_catchall && !(seen_res_ok && seen_res_err) {
                    errors.push(
                        "Static error: Non-exhaustive Result match (must handle both Ok and Err)"
                            .to_string(),
                    );
                }
            }
            CoreExpr::TryResult {
                expr,
                bind_ok,
                next,
            } => {
                let mut cur_tracker = tracker.clone();
                let mut cur_scope = scope.clone();
                let step = CoreStep::TryResult {
                    expr: expr.clone(),
                    bind_ok: bind_ok.clone(),
                };
                self.validate_step(&step, &mut cur_tracker, &mut cur_scope, depth, next_oid, errors);
                self.validate_expr(next, &cur_tracker, &cur_scope, depth + 1, next_oid, errors);
            }
            CoreExpr::Perform {
                site_id,
                effect,
                business_key,
                input,
                bind,
                next,
            } => {
                let mut cur_tracker = tracker.clone();
                let mut cur_scope = scope.clone();
                let step = CoreStep::Perform {
                    site_id: site_id.clone(),
                    effect: effect.clone(),
                    business_key: business_key.clone(),
                    input: input.clone(),
                    bind: bind.clone(),
                };
                self.validate_step(&step, &mut cur_tracker, &mut cur_scope, depth, next_oid, errors);
                self.validate_expr(next, &cur_tracker, &cur_scope, depth + 1, next_oid, errors);
            }
            CoreExpr::Race {
                site_id,
                left,
                right,
                bind_winner,
                bind_pending_refs,
                next,
            } => {
                let mut cur_tracker = tracker.clone();
                let mut cur_scope = scope.clone();
                let step = CoreStep::Race {
                    site_id: site_id.clone(),
                    left: left.clone(),
                    right: right.clone(),
                    bind_winner: bind_winner.clone(),
                    bind_pending_refs: bind_pending_refs.clone(),
                };
                self.validate_step(&step, &mut cur_tracker, &mut cur_scope, depth, next_oid, errors);
                self.validate_expr(next, &cur_tracker, &cur_scope, depth + 1, next_oid, errors);
            }
            CoreExpr::ObligationOp {
                site_id,
                target_ref,
                action,
                bind,
                next,
            } => {
                let mut cur_tracker = tracker.clone();
                let mut cur_scope = scope.clone();
                let step = CoreStep::ObligationOp {
                    site_id: site_id.clone(),
                    target_ref: target_ref.clone(),
                    action: action.clone(),
                    bind: bind.clone(),
                };
                self.validate_step(&step, &mut cur_tracker, &mut cur_scope, depth, next_oid, errors);
                self.validate_expr(next, &cur_tracker, &cur_scope, depth + 1, next_oid, errors);
            }
        }
    }
}

/// Recursive value-shape abstract domain preserving arbitrary nesting of `Ok(...)` / `Err(...)`,
/// `OpRef` provenance, and non-Result discrimination across `let`, `try`, and `match` (closes P0-06!).
#[derive(Debug, Clone, PartialEq, Eq)]
enum ValShape {
    Unknown,
    OpRefAlias,
    OtherOpRef,
    NonOpRef,
    ResultOf {
        ok: Box<ValShape>,
        err: Box<ValShape>,
    },
    Ok(Box<ValShape>),
    Err(Box<ValShape>),
}

impl ValShape {
    fn is_definitely_not_opref(&self) -> bool {
        !matches!(
            self,
            ValShape::Unknown | ValShape::OpRefAlias | ValShape::OtherOpRef
        )
    }

    fn is_definitely_not_result(&self) -> bool {
        matches!(
            self,
            ValShape::OpRefAlias | ValShape::OtherOpRef | ValShape::NonOpRef
        )
    }

    fn ok_payload(&self) -> ValShape {
        match self {
            ValShape::Ok(inner) | ValShape::ResultOf { ok: inner, .. } => (**inner).clone(),
            _ => ValShape::Unknown,
        }
    }

    fn err_payload(&self) -> ValShape {
        match self {
            ValShape::Err(inner) | ValShape::ResultOf { err: inner, .. } => (**inner).clone(),
            _ => ValShape::Unknown,
        }
    }
}

/// Exact runtime return shape of `ObligationAction` matching `src/ledger/obligations.rs` & `src/sim.rs`:
/// - `Settle` -> `Val::Bool` (`NonOpRef`, NOT a Result)
/// - `Escalate` / `Compensate` -> `Val::OpRef` (`OtherOpRef`, valid OpRef, NOT a Result)
/// - `Reconcile` -> query `Result<Bool, Str>` (`ResultOf { ok: NonOpRef, err: NonOpRef }`, NOT an OpRef)
fn obligation_action_result_shape(action: &ObligationAction) -> ValShape {
    match action {
        ObligationAction::Settle => ValShape::NonOpRef,
        ObligationAction::Escalate { .. } | ObligationAction::Compensate { .. } => {
            ValShape::OtherOpRef
        }
        ObligationAction::Reconcile { .. } => ValShape::ResultOf {
            ok: Box::new(ValShape::NonOpRef),
            err: Box::new(ValShape::NonOpRef),
        },
    }
}

fn val_shape_of_val(v: &Val) -> ValShape {
    match v {
        Val::OpRef(_) => ValShape::OpRefAlias,
        Val::ResultOk(inner) => ValShape::Ok(Box::new(val_shape_of_val(inner))),
        Val::ResultErr(inner) => ValShape::Err(Box::new(val_shape_of_val(inner))),
        _ => ValShape::NonOpRef,
    }
}

fn eval_val_shape(expr: &PureExpr, shapes: &BTreeMap<String, ValShape>) -> ValShape {
    match expr {
        PureExpr::Lit(v) => val_shape_of_val(v),
        PureExpr::Var(name) => shapes.get(name).cloned().unwrap_or(ValShape::Unknown),
        PureExpr::MakeOk(inner) => ValShape::Ok(Box::new(eval_val_shape(inner, shapes))),
        PureExpr::MakeErr(inner) => ValShape::Err(Box::new(eval_val_shape(inner, shapes))),
        PureExpr::Field(_, _) | PureExpr::PureCall { .. } => ValShape::Unknown,
        PureExpr::MakeVariant { .. }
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
        | PureExpr::Or(_, _) => ValShape::NonOpRef,
    }
}

fn set_val_shape(shapes: &mut BTreeMap<String, ValShape>, name: &str, shape: ValShape) {
    if matches!(shape, ValShape::Unknown) {
        shapes.remove(name);
    } else {
        shapes.insert(name.to_string(), shape);
    }
}

#[derive(Debug, Clone, Default)]
struct OutcomeTracker {
    var_to_id: BTreeMap<String, usize>,
    live_ids: BTreeSet<usize>,
    shapes: BTreeMap<String, ValShape>,
}

fn pat_binding_name(pat: &Pat) -> Option<&str> {
    match pat {
        Pat::Var(b)
        | Pat::Variant { bind: b, .. }
        | Pat::ResultOk(b)
        | Pat::ResultErr(b)
        | Pat::OutcomeCommitted(b)
        | Pat::OutcomeFailed(b)
        | Pat::OutcomeUnknown(b) => Some(b.as_str()),
        Pat::Wild | Pat::Lit(_) => None,
    }
}

#[derive(Debug, Clone)]
enum ConstAbs {
    Exact(Val),
    KnownOk,
    KnownErr,
    KnownVariant(String),
}

fn eval_const_abs(expr: &PureExpr, env: &BTreeMap<String, ConstAbs>) -> Option<ConstAbs> {
    match expr {
        PureExpr::Lit(v) => Some(ConstAbs::Exact(v.clone())),
        PureExpr::Var(name) => env.get(name).cloned(),
        PureExpr::Field(base, field) => match eval_const_abs(base, env)? {
            ConstAbs::Exact(v) => v.get_field(field).cloned().map(ConstAbs::Exact),
            _ => None,
        },
        PureExpr::MakeOk(inner) => match eval_const_abs(inner, env) {
            Some(ConstAbs::Exact(v)) => Some(ConstAbs::Exact(Val::ResultOk(Box::new(v)))),
            _ => Some(ConstAbs::KnownOk),
        },
        PureExpr::MakeErr(inner) => match eval_const_abs(inner, env) {
            Some(ConstAbs::Exact(v)) => Some(ConstAbs::Exact(Val::ResultErr(Box::new(v)))),
            _ => Some(ConstAbs::KnownErr),
        },
        PureExpr::MakeVariant { tag, payload } => match eval_const_abs(payload, env) {
            Some(ConstAbs::Exact(v)) => Some(ConstAbs::Exact(Val::Variant {
                tag: tag.clone(),
                payload: Box::new(v),
            })),
            _ => Some(ConstAbs::KnownVariant(tag.clone())),
        },
        PureExpr::Not(a) => match eval_const_abs(a, env)? {
            ConstAbs::Exact(v) => Some(ConstAbs::Exact(Val::Bool(!v.as_bool()?))),
            _ => None,
        },
        PureExpr::And(a, b) => {
            let ConstAbs::Exact(va_v) = eval_const_abs(a, env)? else {
                return None;
            };
            let va = va_v.as_bool()?;
            if !va {
                return Some(ConstAbs::Exact(Val::Bool(false)));
            }
            let ConstAbs::Exact(vb_v) = eval_const_abs(b, env)? else {
                return None;
            };
            Some(ConstAbs::Exact(Val::Bool(vb_v.as_bool()?)))
        }
        PureExpr::Or(a, b) => {
            let ConstAbs::Exact(va_v) = eval_const_abs(a, env)? else {
                return None;
            };
            let va = va_v.as_bool()?;
            if va {
                return Some(ConstAbs::Exact(Val::Bool(true)));
            }
            let ConstAbs::Exact(vb_v) = eval_const_abs(b, env)? else {
                return None;
            };
            Some(ConstAbs::Exact(Val::Bool(vb_v.as_bool()?)))
        }
        PureExpr::Eq(a, b) => match (eval_const_abs(a, env)?, eval_const_abs(b, env)?) {
            (ConstAbs::Exact(x), ConstAbs::Exact(y)) => Some(ConstAbs::Exact(Val::Bool(x == y))),
            _ => None,
        },
        PureExpr::Ne(a, b) => match (eval_const_abs(a, env)?, eval_const_abs(b, env)?) {
            (ConstAbs::Exact(x), ConstAbs::Exact(y)) => Some(ConstAbs::Exact(Val::Bool(x != y))),
            _ => None,
        },
        PureExpr::Gt(a, b) => match (eval_const_abs(a, env)?, eval_const_abs(b, env)?) {
            (ConstAbs::Exact(x), ConstAbs::Exact(y)) => {
                Some(ConstAbs::Exact(Val::Bool(x.as_int()? > y.as_int()?)))
            }
            _ => None,
        },
        PureExpr::Lt(a, b) => match (eval_const_abs(a, env)?, eval_const_abs(b, env)?) {
            (ConstAbs::Exact(x), ConstAbs::Exact(y)) => {
                Some(ConstAbs::Exact(Val::Bool(x.as_int()? < y.as_int()?)))
            }
            _ => None,
        },
        PureExpr::Add(a, b) => match (eval_const_abs(a, env)?, eval_const_abs(b, env)?) {
            (ConstAbs::Exact(x), ConstAbs::Exact(y)) => x
                .as_int()?
                .checked_add(y.as_int()?)
                .map(|n| ConstAbs::Exact(Val::Int(n))),
            _ => None,
        },
        PureExpr::Sub(a, b) => match (eval_const_abs(a, env)?, eval_const_abs(b, env)?) {
            (ConstAbs::Exact(x), ConstAbs::Exact(y)) => x
                .as_int()?
                .checked_sub(y.as_int()?)
                .map(|n| ConstAbs::Exact(Val::Int(n))),
            _ => None,
        },
        _ => None,
    }
}

fn match_const_pat(pat: &Pat, val: &Val) -> Option<Option<(String, Val)>> {
    match pat {
        Pat::Wild => Some(None),
        Pat::Var(name) => Some(Some((name.clone(), val.clone()))),
        Pat::Lit(lit) => (lit == val).then_some(None),
        Pat::Variant { tag, bind } => match val {
            Val::Variant { tag: vt, payload } if vt == tag => {
                Some(Some((bind.clone(), (**payload).clone())))
            }
            _ => None,
        },
        Pat::ResultOk(bind) => match val {
            Val::ResultOk(inner) => Some(Some((bind.clone(), (**inner).clone()))),
            _ => None,
        },
        Pat::ResultErr(bind) => match val {
            Val::ResultErr(inner) => Some(Some((bind.clone(), (**inner).clone()))),
            _ => None,
        },
        _ => None,
    }
}

fn max_val_depth(v: &Val) -> usize {
    match v {
        Val::Unit | Val::Bool(_) | Val::Int(_) | Val::Str(_) | Val::OpRef(_) => 1,
        Val::List(xs) => 1 + xs.iter().map(max_val_depth).max().unwrap_or(0),
        Val::Record(m) => 1 + m.values().map(max_val_depth).max().unwrap_or(0),
        Val::Variant { payload, .. } | Val::ResultOk(payload) | Val::ResultErr(payload) => {
            1 + max_val_depth(payload)
        }
        Val::Outcome(OutcomeVal::Committed(p) | OutcomeVal::Failed(p)) => 1 + max_val_depth(p),
        Val::Outcome(OutcomeVal::Unknown(_)) => 2,
    }
}

fn max_pure_depth(e: &PureExpr) -> usize {
    match e {
        PureExpr::Lit(v) => 1 + max_val_depth(v),
        PureExpr::Var(_) => 1,
        PureExpr::Field(b, _)
        | PureExpr::MakeVariant { payload: b, .. }
        | PureExpr::MakeOk(b)
        | PureExpr::MakeErr(b)
        | PureExpr::Not(b)
        | PureExpr::ListLen(b) => 1 + max_pure_depth(b),
        PureExpr::MakeRecord(fs) => 1 + fs.iter().map(|(_, x)| max_pure_depth(x)).max().unwrap_or(0),
        PureExpr::MakeList(xs) | PureExpr::ConcatStr(xs) => {
            1 + xs.iter().map(max_pure_depth).max().unwrap_or(0)
        }
        PureExpr::Add(a, b)
        | PureExpr::Sub(a, b)
        | PureExpr::Eq(a, b)
        | PureExpr::Ne(a, b)
        | PureExpr::Gt(a, b)
        | PureExpr::Lt(a, b)
        | PureExpr::And(a, b)
        | PureExpr::Or(a, b) => 1 + max_pure_depth(a).max(max_pure_depth(b)),
        PureExpr::PureCall { args, .. } => 1 + args.iter().map(max_pure_depth).max().unwrap_or(0),
    }
}

fn max_obligation_action_depth(a: &ObligationAction) -> usize {
    match a {
        ObligationAction::Settle | ObligationAction::Reconcile { .. } => 1,
        ObligationAction::Escalate { reason, .. } => 1 + max_pure_depth(reason),
        ObligationAction::Compensate {
            comp_business_key,
            comp_input,
            ..
        } => 1 + max_pure_depth(comp_business_key).max(max_pure_depth(comp_input)),
    }
}

fn max_step_depth(s: &CoreStep) -> usize {
    match s {
        CoreStep::Let { expr, .. } | CoreStep::TryResult { expr, .. } => 1 + max_pure_depth(expr),
        CoreStep::Perform {
            business_key,
            input,
            ..
        } => 1 + max_pure_depth(business_key).max(max_pure_depth(input)),
        CoreStep::Race { left, right, .. } => 1 + max_core_depth(left).max(max_core_depth(right)),
        CoreStep::ObligationOp {
            target_ref, action, ..
        } => 1 + max_pure_depth(target_ref).max(max_obligation_action_depth(action)),
    }
}

fn max_core_depth(e: &CoreExpr) -> usize {
    match e {
        CoreExpr::Return(p) => 1 + max_pure_depth(p),
        CoreExpr::Block { steps, tail } => {
            let sd = steps.iter().map(max_step_depth).max().unwrap_or(0);
            1 + sd.max(max_core_depth(tail))
        }
        CoreExpr::Let { expr, next, .. } | CoreExpr::TryResult { expr, next, .. } => {
            1 + max_pure_depth(expr).max(max_core_depth(next))
        }
        CoreExpr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            1 + max_pure_depth(cond)
                .max(max_core_depth(then_branch))
                .max(max_core_depth(else_branch))
        }
        CoreExpr::Match { scrutinee, arms } => {
            let ad = arms
                .iter()
                .map(|a| {
                    let pd = match &a.pat {
                        Pat::Lit(v) => max_val_depth(v),
                        _ => 1,
                    };
                    pd.max(max_core_depth(&a.body))
                })
                .max()
                .unwrap_or(0);
            1 + max_pure_depth(scrutinee).max(ad)
        }
        CoreExpr::Perform {
            business_key,
            input,
            next,
            ..
        } => {
            1 + max_pure_depth(business_key)
                .max(max_pure_depth(input))
                .max(max_core_depth(next))
        }
        CoreExpr::Race {
            left, right, next, ..
        } => {
            1 + max_core_depth(left)
                .max(max_core_depth(right))
                .max(max_core_depth(next))
        }
        CoreExpr::ObligationOp {
            target_ref,
            action,
            next,
            ..
        } => {
            1 + max_pure_depth(target_ref)
                .max(max_obligation_action_depth(action))
                .max(max_core_depth(next))
        }
    }
}

fn max_program_nesting_depth(prog: &Program) -> usize {
    let mut d = max_core_depth(&prog.workflow.body);
    if let Some(h) = &prog.workflow.on_late_event {
        d = d.max(max_core_depth(&h.body));
    }
    if let Some(h) = &prog.workflow.on_unknown_recovery {
        d = d.max(max_core_depth(&h.body));
    }
    for pfn in prog.pure_fns.values() {
        d = d.max(max_pure_depth(&pfn.body));
    }
    d
}
