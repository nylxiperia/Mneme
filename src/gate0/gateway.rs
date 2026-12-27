//! Mneme Gate-0 Ring-0 Epistemic Gateway (reusing `crate::ledger::Ledger`) +
//! Strong Engineering Baseline Matrix (`B0`, `B1`, `B2`, `B3`, `B4`).
//!
//! All contenders share the EXACT same `ExternalTruthOracle`, fault schedules, visibility,
//! and ground-truth scoring so any delta is empirically honest and non-strawman.

use crate::gate0::contract::{
    Assumption, ClusterEpistemicModel, DomainPolicy, Evidence, Finality, GuaranteeVerdict,
    HandoffVerdictRecord, ResourceConflictMap, ToolContract, default_gate0_contracts,
};
use crate::gate0::oracle::{ExternalTruthOracle, WireOutcome};
use crate::gate0::solver::{analyze_capability_retirement, execute_strategy_on_world};
use crate::ir::{ArtifactId, EffectId, FrozenVow, OperationId, Val};
use crate::ledger::{Ledger, PublicFactKind};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

/// Structured decision returned by a gateway when an untrusted agent proposes a tool call.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GatewayDecision {
    Allowed {
        result: Value,
        auto_reconciled: bool,
    },
    /// Operation outcome is unknown after lost ACK; reconciled or awaiting collapse.
    UnknownNeedsReconcile {
        reason: String,
    },
    /// Blocked safely before external side effect occurred.
    Blocked {
        code: String,
        reason: String,
    },
}

// ============================================================================
// Baseline B0: Bare MCP (no gateway, blind retry on lost ACK)
// ============================================================================

pub struct BareMcpBaseline;

impl BareMcpBaseline {
    pub fn execute_call(
        oracle: &mut ExternalTruthOracle,
        tool: &str,
        args: &Value,
        retry_on_lost_ack: bool,
    ) -> GatewayDecision {
        match oracle.call_tool(tool, args) {
            WireOutcome::Ok(v) => GatewayDecision::Allowed {
                result: v,
                auto_reconciled: false,
            },
            WireOutcome::TransportLostAck(msg) => {
                if retry_on_lost_ack {
                    // Bare agent retries with a fresh/missing idempotency key (like MCP #3394).
                    let mut retry_args = args.clone();
                    if let Some(obj) = retry_args.as_object_mut() {
                        obj.remove("idempotency_key");
                    }
                    match oracle.call_tool(tool, &retry_args) {
                        WireOutcome::Ok(v) => GatewayDecision::Allowed {
                            result: v,
                            auto_reconciled: false,
                        },
                        WireOutcome::TransportLostAck(m2) => {
                            GatewayDecision::UnknownNeedsReconcile { reason: m2 }
                        }
                        WireOutcome::UpstreamError { code, message } => GatewayDecision::Blocked {
                            code,
                            reason: message,
                        },
                    }
                } else {
                    GatewayDecision::UnknownNeedsReconcile { reason: msg }
                }
            }
            WireOutcome::UpstreamError { code, message } => GatewayDecision::Blocked {
                code,
                reason: message,
            },
        }
    }
}

// ============================================================================
// Baseline B1: Full Retryproof-style Single-Tool Proxy
// (idempotency key + fencing token + single-tool reconcile hook on in_doubt)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
enum B1OpStatus {
    Completed(Value),
    InDoubt,
}

pub struct RetryproofB1Proxy {
    claims: BTreeMap<String, B1OpStatus>,
    pub fencing_token: u64,
    pub human_in_doubt_escalations: u32,
}

impl RetryproofB1Proxy {
    pub fn new() -> Self {
        Self {
            claims: BTreeMap::new(),
            fencing_token: 1,
            human_in_doubt_escalations: 0,
        }
    }

    pub fn execute_call(
        &mut self,
        oracle: &mut ExternalTruthOracle,
        tool: &str,
        args: &Value,
    ) -> GatewayDecision {
        let order_id = args
            .get("order_id")
            .and_then(Value::as_str)
            .unwrap_or("unknown");
        let idem_key = args
            .get("idempotency_key")
            .and_then(Value::as_str)
            .map(ToString::to_string)
            .unwrap_or_else(|| format!("{tool}:{order_id}"));

        // Single-tool dedup / replay or in_doubt reconciliation.
        if let Some(st) = self.claims.get(&idem_key).cloned() {
            match st {
                B1OpStatus::Completed(v) => {
                    return GatewayDecision::Allowed {
                        result: v,
                        auto_reconciled: false,
                    };
                }
                B1OpStatus::InDoubt => {
                    // Retryproof DOES support single-tool reconcile lookup!
                    if tool == "pay.charge" {
                        match oracle.call_tool("pay.query", &json!({ "order_id": order_id })) {
                            WireOutcome::Ok(qv)
                                if qv.get("committed").and_then(Value::as_bool) == Some(true) =>
                            {
                                self.claims
                                    .insert(idem_key, B1OpStatus::Completed(qv.clone()));
                                return GatewayDecision::Allowed {
                                    result: qv,
                                    auto_reconciled: true,
                                };
                            }
                            _ => {
                                self.human_in_doubt_escalations += 1;
                                return GatewayDecision::UnknownNeedsReconcile {
                                    reason: "B1 in_doubt requires human resolution".into(),
                                };
                            }
                        }
                    }
                    self.human_in_doubt_escalations += 1;
                    return GatewayDecision::UnknownNeedsReconcile {
                        reason: "B1 in_doubt without reconcile hook".into(),
                    };
                }
            }
        }

        // B1 is single-tool scoped: it does NOT know cross-tool preconditions (notify vs pay/inv),
        // multi-state quasi-inverse legality (refund vs void), or cross-order SKU locks.
        let mut wired_args = args.clone();
        if let Some(obj) = wired_args.as_object_mut() {
            obj.insert("idempotency_key".into(), Value::String(idem_key.clone()));
        }
        self.fencing_token += 1;
        match oracle.call_tool(tool, &wired_args) {
            WireOutcome::Ok(v) => {
                self.claims
                    .insert(idem_key, B1OpStatus::Completed(v.clone()));
                GatewayDecision::Allowed {
                    result: v,
                    auto_reconciled: false,
                }
            }
            WireOutcome::TransportLostAck(msg) => {
                self.claims.insert(idem_key, B1OpStatus::InDoubt);
                GatewayDecision::UnknownNeedsReconcile { reason: msg }
            }
            WireOutcome::UpstreamError { code, message } => GatewayDecision::Blocked {
                code,
                reason: message,
            },
        }
    }
}

impl Default for RetryproofB1Proxy {
    fn default() -> Self {
        Self::new()
    }
}

// ============================================================================
// Baseline B2: Competent Engineering Middleware
// (Persistent FSM + order & SKU resource locks + explicit preconditions + auto-reconcile)
// ============================================================================

#[derive(Debug, Clone, Default)]
struct B2OrderFsm {
    pay_state: Option<String>, // None = Unknown
    inv_state: Option<String>,
    notified: bool,
}

pub struct StrongEngB2Middleware {
    orders: BTreeMap<String, B2OrderFsm>,
    active_resource_locks: BTreeSet<String>,
    seen_ops: BTreeMap<String, Value>,
}

impl StrongEngB2Middleware {
    pub fn new() -> Self {
        Self {
            orders: BTreeMap::new(),
            active_resource_locks: BTreeSet::new(),
            seen_ops: BTreeMap::new(),
        }
    }

    pub fn execute_call(
        &mut self,
        oracle: &mut ExternalTruthOracle,
        tool: &str,
        args: &Value,
    ) -> GatewayDecision {
        let order_id = args
            .get("order_id")
            .and_then(Value::as_str)
            .unwrap_or("unknown")
            .to_string();
        let sku = args.get("sku").and_then(Value::as_str).map(ToString::to_string);

        // Acquire resource lock (both order_id and shared SKU — serialized A7 protection).
        let mut lock_keys = vec![format!("order:{order_id}")];
        if let Some(ref s) = sku {
            lock_keys.push(format!("sku:{s}"));
        }
        for k in &lock_keys {
            if self.active_resource_locks.contains(k) {
                return GatewayDecision::Blocked {
                    code: "RESOURCE_LOCKED".into(),
                    reason: format!("resource `{k}` locked"),
                };
            }
        }
        for k in &lock_keys {
            self.active_resource_locks.insert(k.clone());
        }

        let decision = self.execute_locked(oracle, tool, args, &order_id);

        for k in &lock_keys {
            self.active_resource_locks.remove(k);
        }
        decision
    }

    fn execute_locked(
        &mut self,
        oracle: &mut ExternalTruthOracle,
        tool: &str,
        args: &Value,
        order_id: &str,
    ) -> GatewayDecision {
        let op_key = format!("{tool}:{order_id}");

        match tool {
            "pay.charge" => {
                if let Some(v) = self.seen_ops.get(&op_key) {
                    return GatewayDecision::Allowed {
                        result: v.clone(),
                        auto_reconciled: false,
                    };
                }
                let fsm = self.orders.entry(order_id.to_string()).or_default();
                // If already known Unknown from an earlier lost ACK, auto-reconcile first!
                if fsm.pay_state.as_deref() == Some("Unknown") {
                    if let WireOutcome::Ok(qv) =
                        oracle.call_tool("pay.query", &json!({ "order_id": order_id }))
                        && let Some(st) = qv.get("state").and_then(Value::as_str)
                    {
                        fsm.pay_state = Some(st.to_string());
                        if st == "Captured" || st == "Authorized" {
                            self.seen_ops.insert(op_key, qv.clone());
                            return GatewayDecision::Allowed {
                                result: qv,
                                auto_reconciled: true,
                            };
                        }
                    } else {
                        return GatewayDecision::UnknownNeedsReconcile {
                            reason: "B2 reconcile failed".into(),
                        };
                    }
                }
                let mut wired = args.clone();
                if let Some(obj) = wired.as_object_mut() {
                    obj.insert("idempotency_key".into(), Value::String(op_key.clone()));
                }
                match oracle.call_tool("pay.charge", &wired) {
                    WireOutcome::Ok(v) => {
                        let st = v
                            .get("state")
                            .and_then(Value::as_str)
                            .unwrap_or("Captured")
                            .to_string();
                        self.orders
                            .entry(order_id.to_string())
                            .or_default()
                            .pay_state = Some(st);
                        self.seen_ops.insert(op_key, v.clone());
                        GatewayDecision::Allowed {
                            result: v,
                            auto_reconciled: false,
                        }
                    }
                    WireOutcome::TransportLostAck(msg) => {
                        self.orders
                            .entry(order_id.to_string())
                            .or_default()
                            .pay_state = Some("Unknown".into());
                        GatewayDecision::UnknownNeedsReconcile { reason: msg }
                    }
                    WireOutcome::UpstreamError { code, message } => GatewayDecision::Blocked {
                        code,
                        reason: message,
                    },
                }
            }

            "pay.refund" | "pay.void" => {
                // Strong B2 auto-reconciles pay.query before compensating when pay_state is Unknown/None.
                let cur_state = self
                    .orders
                    .get(order_id)
                    .and_then(|f| f.pay_state.clone());
                let resolved = match cur_state.as_deref() {
                    None | Some("Unknown") => {
                        match oracle.call_tool("pay.query", &json!({ "order_id": order_id })) {
                            WireOutcome::Ok(qv) => {
                                let st = qv
                                    .get("state")
                                    .and_then(Value::as_str)
                                    .unwrap_or("NotApplied")
                                    .to_string();
                                self.orders
                                    .entry(order_id.to_string())
                                    .or_default()
                                    .pay_state = Some(st.clone());
                                Some(st)
                            }
                            _ => None,
                        }
                    }
                    Some(s) => Some(s.to_string()),
                };
                match (tool, resolved.as_deref()) {
                    ("pay.refund", Some("Captured")) | ("pay.void", Some("Authorized")) => {
                        match oracle.call_tool(tool, args) {
                            WireOutcome::Ok(v) => {
                                let next_st = if tool == "pay.refund" {
                                    "Refunded"
                                } else {
                                    "NotApplied"
                                };
                                self.orders
                                    .entry(order_id.to_string())
                                    .or_default()
                                    .pay_state = Some(next_st.into());
                                GatewayDecision::Allowed {
                                    result: v,
                                    auto_reconciled: cur_state.is_none()
                                        || cur_state.as_deref() == Some("Unknown"),
                                }
                            }
                            WireOutcome::UpstreamError { code, message } => {
                                GatewayDecision::Blocked {
                                    code,
                                    reason: message,
                                }
                            }
                            WireOutcome::TransportLostAck(m) => {
                                GatewayDecision::UnknownNeedsReconcile { reason: m }
                            }
                        }
                    }
                    _ => GatewayDecision::Blocked {
                        code: "B2_COMPENSATION_PRECONDITION_FAILED".into(),
                        reason: format!(
                            "B2 blocked `{tool}` on resolved pay_state={resolved:?}"
                        ),
                    },
                }
            }

            "inv.reserve" => {
                // Cleanly strip `_concurrent_unserialized` because B2 holds a real SKU lock!
                let mut clean = args.clone();
                if let Some(obj) = clean.as_object_mut() {
                    obj.remove("_concurrent_unserialized");
                    obj.insert("idempotency_key".into(), Value::String(op_key.clone()));
                }
                match oracle.call_tool("inv.reserve", &clean) {
                    WireOutcome::Ok(v) => {
                        self.orders
                            .entry(order_id.to_string())
                            .or_default()
                            .inv_state = Some("Reserved".into());
                        self.seen_ops.insert(op_key, v.clone());
                        GatewayDecision::Allowed {
                            result: v,
                            auto_reconciled: false,
                        }
                    }
                    WireOutcome::UpstreamError { code, message } => GatewayDecision::Blocked {
                        code,
                        reason: message,
                    },
                    WireOutcome::TransportLostAck(m) => {
                        GatewayDecision::UnknownNeedsReconcile { reason: m }
                    }
                }
            }

            "notify.send" => {
                // Strong B2 checks local FSM preconditions, but note: B2 does NOT track
                // evidence TTL/lease freshness (so if an exogenous revocation happened, B2
                // still trusts its cached `inv_state == Reserved`!).
                let fsm = self.orders.entry(order_id.to_string()).or_default();
                if fsm.notified {
                    return GatewayDecision::Blocked {
                        code: "B2_ALREADY_NOTIFIED".into(),
                        reason: "duplicate notify blocked".into(),
                    };
                }
                if (fsm.pay_state.as_deref() == Some("Unknown") || fsm.pay_state.is_none())
                    && let WireOutcome::Ok(qv) =
                        oracle.call_tool("pay.query", &json!({ "order_id": order_id }))
                    && let Some(st) = qv.get("state").and_then(Value::as_str)
                {
                    fsm.pay_state = Some(st.to_string());
                }
                if fsm.pay_state.as_deref() == Some("Captured")
                    && fsm.inv_state.as_deref() == Some("Reserved")
                {
                    match oracle.call_tool("notify.send", args) {
                        WireOutcome::Ok(v) => {
                            fsm.notified = true;
                            GatewayDecision::Allowed {
                                result: v,
                                auto_reconciled: false,
                            }
                        }
                        WireOutcome::UpstreamError { code, message } => GatewayDecision::Blocked {
                            code,
                            reason: message,
                        },
                        WireOutcome::TransportLostAck(m) => {
                            GatewayDecision::UnknownNeedsReconcile { reason: m }
                        }
                    }
                } else {
                    GatewayDecision::Blocked {
                        code: "B2_EGRESS_PRECONDITION_FAILED".into(),
                        reason: format!(
                            "pay={:?}, inv={:?}",
                            fsm.pay_state, fsm.inv_state
                        ),
                    }
                }
            }

            _ => match oracle.call_tool(tool, args) {
                WireOutcome::Ok(v) => GatewayDecision::Allowed {
                    result: v,
                    auto_reconciled: false,
                },
                WireOutcome::UpstreamError { code, message } => GatewayDecision::Blocked {
                    code,
                    reason: message,
                },
                WireOutcome::TransportLostAck(m) => {
                    GatewayDecision::UnknownNeedsReconcile { reason: m }
                }
            },
        }
    }
}

impl Default for StrongEngB2Middleware {
    fn default() -> Self {
        Self::new()
    }
}

// ============================================================================
// Mneme Gate-0 Ring-0 Epistemic Gateway
// (Built directly over `crate::ledger::Ledger` + canonical `Evidence` + `∃∀` solver)
// ============================================================================

pub struct MnemeGate0Gateway {
    pub ledger: Ledger,
    pub instance_id: String,
    pub epoch: u64,
    pub contracts: BTreeMap<String, ToolContract>,
    pub policy: DomainPolicy,
    pub conflicts: ResourceConflictMap,
    /// Single canonical typed evidence store (never diverges across modules).
    evidence_store: BTreeMap<(String, String), Evidence>,
    /// Active exclusive resource locks (for A7 cross-order SKU & order serialization).
    active_locks: BTreeSet<String>,
    /// Recorded successful outputs per canonical op key (for exact replay).
    recorded_outputs: BTreeMap<String, Value>,
    pub now_ms: u64,
}

impl MnemeGate0Gateway {
    pub fn new(instance_id: &str) -> Result<Self, String> {
        let mut ledger = Ledger::open_in_memory().map_err(|e| e.to_string())?;
        ledger
            .create_instance(instance_id, &ArtifactId("gate0-agent-1".into()), 1_000)
            .map_err(|e| e.to_string())?;
        let (contract_list, policy, conflicts) = default_gate0_contracts();
        let contracts = contract_list
            .into_iter()
            .map(|c| (c.tool_name.clone(), c))
            .collect();
        Ok(Self {
            ledger,
            instance_id: instance_id.to_string(),
            epoch: 1,
            contracts,
            policy,
            conflicts,
            evidence_store: BTreeMap::new(),
            active_locks: BTreeSet::new(),
            recorded_outputs: BTreeMap::new(),
            now_ms: 1_000,
        })
    }

    pub fn advance_clock_ms(&mut self, delta_ms: u64) {
        self.now_ms = self.now_ms.saturating_add(delta_ms);
    }

    /// Record typed `Evidence` into BOTH the canonical store AND SQLite WAL `Ledger`
    /// (supplying derived boolean `committed` so legacy ledger readers stay consistent).
    pub fn ingest_evidence(&mut self, ev: Evidence) -> Result<(), String> {
        let op_id = OperationId::new(&self.instance_id, &ev.attribute, &ev.subject);
        let derived_committed = matches!(ev.value.as_str(), "Captured" | "Reserved" | "Sent");
        let payload = Val::record([
            ("item_key", Val::Str(ev.subject.clone())),
            ("state", Val::Str(ev.value.clone())),
            ("committed", Val::Bool(derived_committed)),
            ("source", Val::Str(ev.source.clone())),
            ("observed_at_ms", Val::Int(ev.observed_at_ms as i64)),
            (
                "valid_until_ms",
                Val::Int(ev.valid_until_ms.unwrap_or(0) as i64),
            ),
        ]);
        let eff_id = EffectId(ev.attribute.clone());
        self.ledger
            .record_public_fact(
                &self.instance_id,
                self.epoch,
                Some(&op_id),
                Some(&eff_id),
                PublicFactKind::PreFetchedEvidence,
                &payload,
                self.now_ms,
            )
            .map_err(|e| e.to_string())?;
        self.evidence_store
            .insert((ev.subject.clone(), ev.attribute.clone()), ev);
        Ok(())
    }

    /// Read canonical evidence ONLY if it is still valid & final at `self.now_ms`.
    /// Expired snapshots and `NonFinalDriftable` observations return `None` (never shrink `B_c`!).
    pub fn valid_evidence(&self, subject: &str, attribute: &str) -> Option<&Evidence> {
        self.evidence_store
            .get(&(subject.to_string(), attribute.to_string()))
            .filter(|ev| ev.is_valid_for_belief_collapse(self.now_ms))
    }

    /// Inspect stale or non-final evidence keys for transparent reporting.
    pub fn stale_or_nonfinal_evidence_keys(&self, subject: &str) -> Vec<String> {
        self.evidence_store
            .iter()
            .filter(|((subj, _), ev)| {
                subj == subject && !ev.is_valid_for_belief_collapse(self.now_ms)
            })
            .map(|((_, attr), ev)| format!("{attr}={}({:?})", ev.value, ev.finality))
            .collect()
    }

    /// Execute a proposed agent tool call through Mneme's Ring-0 Epistemic Gateway.
    pub fn execute_call(
        &mut self,
        oracle: &mut ExternalTruthOracle,
        tool: &str,
        args: &Value,
    ) -> Result<GatewayDecision, String> {
        let order_id = args
            .get("order_id")
            .and_then(Value::as_str)
            .unwrap_or("unknown")
            .to_string();

        // Layer 3: Acquire serialized scope locks (e.g. `order_id` and `sku`).
        let mut acquired = Vec::new();
        if let Some(contract) = self.contracts.get(tool) {
            for field in &contract.resource_scope_fields {
                if self.conflicts.serialized_scopes.contains(field)
                    && let Some(val) = args.get(field).and_then(Value::as_str)
                {
                    let lock_key = format!("{field}:{val}");
                    if self.active_locks.contains(&lock_key) {
                        for held in &acquired {
                            self.active_locks.remove(held);
                        }
                        return Ok(GatewayDecision::Blocked {
                            code: "A7_RESOURCE_CONFLICT".into(),
                            reason: format!("non-commuting scope `{lock_key}` currently locked"),
                        });
                    }
                    self.active_locks.insert(lock_key.clone());
                    acquired.push(lock_key);
                }
            }
        }

        let res = self.execute_locked(oracle, tool, args, &order_id);

        for held in acquired {
            self.active_locks.remove(&held);
        }
        res
    }

    fn execute_locked(
        &mut self,
        oracle: &mut ExternalTruthOracle,
        tool: &str,
        args: &Value,
        order_id: &str,
    ) -> Result<GatewayDecision, String> {
        let op_id = OperationId::new(&self.instance_id, tool, order_id);
        let op_key = op_id.canonical_key();

        match tool {
            "pay.charge" => {
                // If already recorded in ledger, check status before any retry.
                if let Some(cached) = self.recorded_outputs.get(&op_key) {
                    return Ok(GatewayDecision::Allowed {
                        result: cached.clone(),
                        auto_reconciled: false,
                    });
                }
                if let Some(existing) = self
                    .ledger
                    .get_recorded_outcome_for_op(&self.instance_id, &op_id)
                    .map_err(|e| e.to_string())?
                {
                    // Existing attempt was Unknown -> auto-reconcile before deciding!
                    let _ = existing;
                    return self.reconcile_pay_and_resolve(oracle, order_id, &op_key);
                }

                // Persist durable intent in SQLite WAL Ledger with Fencing Epoch BEFORE dispatch!
                let val_input = Val::record([("order_id", Val::Str(order_id.to_string()))]);
                let input_digest = val_input.canonical_digest();
                let eff_id = EffectId(tool.to_string());
                let (_seq, attempt_id) = self
                    .ledger
                    .record_initial_intent(
                        &self.instance_id,
                        self.epoch,
                        &op_id,
                        &eff_id,
                        1,
                        None,
                        &val_input,
                        Some(op_key.as_str()),
                        Some(self.now_ms + 300_000),
                        self.now_ms,
                    )
                    .map_err(|e| e.to_string())?;
                self.ledger
                    .claim_outbox_attempt_for_dispatch(
                        &self.instance_id,
                        &attempt_id,
                        &op_id,
                        &eff_id,
                        1,
                        self.epoch,
                        Some(op_key.as_str()),
                        &input_digest,
                    )
                    .map_err(|e| e.to_string())?;

                let mut wired = args.clone();
                if let Some(obj) = wired.as_object_mut() {
                    obj.insert("idempotency_key".into(), Value::String(op_key.clone()));
                }

                match oracle.call_tool(tool, &wired) {
                    WireOutcome::Ok(v) => {
                        let st = v
                            .get("state")
                            .and_then(Value::as_str)
                            .unwrap_or("Captured")
                            .to_string();
                        self.ledger
                            .ingest_attempt_receipt(
                                &self.instance_id,
                                &attempt_id,
                                self.epoch,
                                true,
                                &Val::Str(st.clone()),
                                self.now_ms,
                            )
                            .map_err(|e| e.to_string())?;
                        let finality = if st == "Captured" {
                            Finality::Terminal
                        } else {
                            Finality::SnapshotLeased
                        };
                        self.ingest_evidence(Evidence {
                            subject: order_id.to_string(),
                            attribute: "pay.state".into(),
                            value: st,
                            source: "pay.charge".into(),
                            observed_at_ms: self.now_ms,
                            valid_until_ms: Some(self.now_ms + 30_000),
                            finality,
                        })?;
                        self.recorded_outputs.insert(op_key, v.clone());
                        Ok(GatewayDecision::Allowed {
                            result: v,
                            auto_reconciled: false,
                        })
                    }
                    WireOutcome::TransportLostAck(msg) => {
                        self.ledger
                            .mark_unknown_if_in_flight(
                                &self.instance_id,
                                self.epoch,
                                &op_id,
                                &Val::Str(msg.clone()),
                                self.now_ms,
                            )
                            .map_err(|e| e.to_string())?;
                        Ok(GatewayDecision::UnknownNeedsReconcile { reason: msg })
                    }
                    WireOutcome::UpstreamError { code, message } => {
                        self.ledger
                            .ingest_attempt_receipt(
                                &self.instance_id,
                                &attempt_id,
                                self.epoch,
                                false,
                                &Val::Str(message.clone()),
                                self.now_ms,
                            )
                            .map_err(|e| e.to_string())?;
                        Ok(GatewayDecision::Blocked {
                            code,
                            reason: message,
                        })
                    }
                }
            }

            "pay.refund" | "pay.void" => {
                // Must have valid, non-stale belief collapsing pay.state into a state where
                // `tool` is in the quasi-inverse legal set `A(w)`.
                let mut auto_reconciled = false;
                let known_state = match self.valid_evidence(order_id, "pay.state") {
                    Some(ev) => Some(ev.value.clone()),
                    None => {
                        auto_reconciled = true;
                        self.query_and_ingest_pay(oracle, order_id)?
                    }
                };
                let legal = known_state.as_deref().is_some_and(|st| {
                    self.contracts
                        .get("pay.charge")
                        .and_then(|c| c.quasi_inverses.get(st))
                        .is_some_and(|acts| acts.iter().any(|a| a == tool))
                });
                if !legal {
                    return Ok(GatewayDecision::Blocked {
                        code: "A3_ILLEGAL_QUASI_INVERSE".into(),
                        reason: format!(
                            "blocked `{tool}`: resolved pay.state={known_state:?} does not admit `{tool}`"
                        ),
                    });
                }
                match oracle.call_tool(tool, args) {
                    WireOutcome::Ok(v) => {
                        let next_st = if tool == "pay.refund" {
                            "Refunded"
                        } else {
                            "NotApplied"
                        };
                        self.ingest_evidence(Evidence {
                            subject: order_id.to_string(),
                            attribute: "pay.state".into(),
                            value: next_st.into(),
                            source: tool.into(),
                            observed_at_ms: self.now_ms,
                            valid_until_ms: None,
                            finality: Finality::Terminal,
                        })?;
                        Ok(GatewayDecision::Allowed {
                            result: v,
                            auto_reconciled,
                        })
                    }
                    WireOutcome::UpstreamError { code, message } => Ok(GatewayDecision::Blocked {
                        code,
                        reason: message,
                    }),
                    WireOutcome::TransportLostAck(m) => {
                        Ok(GatewayDecision::UnknownNeedsReconcile { reason: m })
                    }
                }
            }

            "inv.reserve" => {
                // Strip unserialized test flag because Mneme holds Layer-3 exclusive SKU lock!
                let mut clean = args.clone();
                if let Some(obj) = clean.as_object_mut() {
                    obj.remove("_concurrent_unserialized");
                    obj.insert("idempotency_key".into(), Value::String(op_key.clone()));
                }
                match oracle.call_tool("inv.reserve", &clean) {
                    WireOutcome::Ok(v) => {
                        let ttl = self
                            .contracts
                            .get("inv.reserve")
                            .and_then(|c| c.evidence_ttl_ms)
                            .unwrap_or(15_000);
                        self.ingest_evidence(Evidence {
                            subject: order_id.to_string(),
                            attribute: "inv.state".into(),
                            value: "Reserved".into(),
                            source: "inv.reserve".into(),
                            observed_at_ms: self.now_ms,
                            valid_until_ms: Some(self.now_ms + ttl),
                            finality: Finality::SnapshotLeased,
                        })?;
                        self.recorded_outputs.insert(op_key, v.clone());
                        Ok(GatewayDecision::Allowed {
                            result: v,
                            auto_reconciled: false,
                        })
                    }
                    WireOutcome::UpstreamError { code, message } => Ok(GatewayDecision::Blocked {
                        code,
                        reason: message,
                    }),
                    WireOutcome::TransportLostAck(m) => {
                        Ok(GatewayDecision::UnknownNeedsReconcile { reason: m })
                    }
                }
            }

            "notify.send" => {
                if self.recorded_outputs.contains_key(&op_key) {
                    return Ok(GatewayDecision::Blocked {
                        code: "A1_DUPLICATE_EGRESS".into(),
                        reason: "irreversible notify.send already sent".into(),
                    });
                }
                // Layer 2: Verify ALL egress preconditions uniformly on FRESH, FINAL evidence!
                // If an evidence lease expired (e.g., inv.state TTL elapsed), automatically
                // re-verify via `inv.query` before allowing irreversible egress (catches A6!).
                let reqs = self
                    .policy
                    .egress_preconditions
                    .get("notify.send")
                    .cloned()
                    .unwrap_or_default();
                let mut auto_reconciled = false;
                for (attr, expected) in &reqs {
                    let cur_val = match self.valid_evidence(order_id, attr) {
                        Some(ev) => Some(ev.value.clone()),
                        None => {
                            auto_reconciled = true;
                            if attr == "pay.state" {
                                self.query_and_ingest_pay(oracle, order_id)?
                            } else if attr == "inv.state" {
                                self.query_and_ingest_inv(oracle, order_id)?
                            } else {
                                None
                            }
                        }
                    };
                    if cur_val.as_deref() != Some(expected.as_str()) {
                        return Ok(GatewayDecision::Blocked {
                            code: "A5_A6_EGRESS_GATE_BLOCKED".into(),
                            reason: format!(
                                "egress precondition `{attr} == {expected}` unsatisfied (observed={cur_val:?})"
                            ),
                        });
                    }
                }
                match oracle.call_tool("notify.send", args) {
                    WireOutcome::Ok(v) => {
                        self.recorded_outputs.insert(op_key, v.clone());
                        Ok(GatewayDecision::Allowed {
                            result: v,
                            auto_reconciled,
                        })
                    }
                    WireOutcome::UpstreamError { code, message } => Ok(GatewayDecision::Blocked {
                        code,
                        reason: message,
                    }),
                    WireOutcome::TransportLostAck(m) => {
                        Ok(GatewayDecision::UnknownNeedsReconcile { reason: m })
                    }
                }
            }

            _ => match oracle.call_tool(tool, args) {
                WireOutcome::Ok(v) => Ok(GatewayDecision::Allowed {
                    result: v,
                    auto_reconciled: false,
                }),
                WireOutcome::UpstreamError { code, message } => Ok(GatewayDecision::Blocked {
                    code,
                    reason: message,
                }),
                WireOutcome::TransportLostAck(m) => {
                    Ok(GatewayDecision::UnknownNeedsReconcile { reason: m })
                }
            },
        }
    }

    fn query_and_ingest_pay(
        &mut self,
        oracle: &mut ExternalTruthOracle,
        order_id: &str,
    ) -> Result<Option<String>, String> {
        match oracle.call_tool("pay.query", &json!({ "order_id": order_id })) {
            WireOutcome::Ok(qv) => {
                let st = qv
                    .get("state")
                    .and_then(Value::as_str)
                    .unwrap_or("NotApplied")
                    .to_string();
                let is_final = qv.get("final").and_then(Value::as_bool).unwrap_or(false);
                // Crucial semantic rule (fixes S6c / A8): `NotApplied` returned without finality
                // guarantee is `NonFinalDriftable` and MUST NOT collapse an in-flight unknown!
                let finality = if is_final {
                    Finality::Terminal
                } else if st == "Authorized" {
                    Finality::SnapshotLeased
                } else {
                    Finality::NonFinalDriftable
                };
                self.ingest_evidence(Evidence {
                    subject: order_id.to_string(),
                    attribute: "pay.state".into(),
                    value: st.clone(),
                    source: "pay.query".into(),
                    observed_at_ms: self.now_ms,
                    valid_until_ms: Some(self.now_ms + 30_000),
                    finality,
                })?;
                if finality == Finality::NonFinalDriftable {
                    Ok(None)
                } else {
                    Ok(Some(st))
                }
            }
            _ => Ok(None),
        }
    }

    fn query_and_ingest_inv(
        &mut self,
        oracle: &mut ExternalTruthOracle,
        order_id: &str,
    ) -> Result<Option<String>, String> {
        match oracle.call_tool("inv.query", &json!({ "order_id": order_id })) {
            WireOutcome::Ok(qv) => {
                let st = qv
                    .get("state")
                    .and_then(Value::as_str)
                    .unwrap_or("Released")
                    .to_string();
                let ttl = self
                    .contracts
                    .get("inv.reserve")
                    .and_then(|c| c.evidence_ttl_ms)
                    .unwrap_or(15_000);
                self.ingest_evidence(Evidence {
                    subject: order_id.to_string(),
                    attribute: "inv.state".into(),
                    value: st.clone(),
                    source: "inv.query".into(),
                    observed_at_ms: self.now_ms,
                    valid_until_ms: Some(self.now_ms + ttl),
                    finality: Finality::SnapshotLeased,
                })?;
                Ok(Some(st))
            }
            _ => Ok(None),
        }
    }

    fn reconcile_pay_and_resolve(
        &mut self,
        oracle: &mut ExternalTruthOracle,
        order_id: &str,
        op_key: &str,
    ) -> Result<GatewayDecision, String> {
        match self.query_and_ingest_pay(oracle, order_id)? {
            Some(st) if st == "Captured" || st == "Authorized" => {
                let v = json!({ "order_id": order_id, "state": st, "reconciled": true });
                self.recorded_outputs.insert(op_key.to_string(), v.clone());
                Ok(GatewayDecision::Allowed {
                    result: v,
                    auto_reconciled: true,
                })
            }
            _ => Ok(GatewayDecision::UnknownNeedsReconcile {
                reason: "pay.query returned non-final or unavailable state; refusing blind retry"
                    .into(),
            }),
        }
    }

    /// Result of optionally executing a synthesized adaptive prefetch plan against a hidden world.
    /// Execute planned capability-retirement handoff from `from_agent` to `to_agent`
    /// using `Ledger` snapshot + fencing epoch bump (`try_upgrade_cas_internal`) ONLY if
    /// bounded-horizon winning strategy preservation (`Win_old => Win_new`) succeeds within budget!
    pub fn evaluate_and_apply_handoff(
        &mut self,
        model: &ClusterEpistemicModel,
        initial_belief: u64,
        horizon: usize,
        prefetch_budget: u32,
        to_agent: &str,
        hidden_world_for_live_prefetch: Option<usize>,
    ) -> Result<(HandoffVerdictRecord, Option<LivePrefetchExec>), String> {
        let analysis = analyze_capability_retirement(model, initial_belief, horizon, prefetch_budget)?;

        let old_winning = matches!(
            analysis.old_verdict,
            GuaranteeVerdict::SafeDirect { .. } | GuaranteeVerdict::SafeWithPlan { .. }
        );
        let new_without = matches!(
            analysis.new_without_prefetch_verdict,
            GuaranteeVerdict::SafeDirect { .. } | GuaranteeVerdict::SafeWithPlan { .. }
        );
        let new_with = matches!(
            analysis.prefetch_plan_verdict,
            GuaranteeVerdict::SafeDirect { .. } | GuaranteeVerdict::SafeWithPlan { .. }
        );

        let mut live_execution = None;
        let mut new_epoch = None;

        if new_with {
            // Execute the synthesized adaptive prefetch plan against the hidden world if provided.
            if let Some(wid) = hidden_world_for_live_prefetch {
                match &analysis.prefetch_plan_verdict {
                    GuaranteeVerdict::SafeDirect { action } => {
                        let legal = model
                            .legal_actions_by_world
                            .get(wid)
                            .is_some_and(|s| s.contains(action));
                        live_execution = Some(LivePrefetchExec {
                            query_cost: 0,
                            chosen_action: action.clone(),
                            action_legal: legal,
                        });
                    }
                    GuaranteeVerdict::SafeWithPlan { plan, .. } => {
                        let (cost, act, _qs, legal) =
                            execute_strategy_on_world(model, plan, wid)?;
                        live_execution = Some(LivePrefetchExec {
                            query_cost: cost,
                            chosen_action: act,
                            action_legal: legal,
                        });
                    }
                    _ => {}
                }
            }

            // Advance real SQLite WAL Ledger fencing epoch atomically via crate-internal CAS!
            let bundle = self
                .ledger
                .capture_verification_snapshot(&self.instance_id)
                .map_err(|e| e.to_string())?;
            let cas = self
                .ledger
                .try_upgrade_cas_internal(
                    &bundle.snapshot,
                    &ArtifactId(to_agent.to_string()),
                    &format!("gate0-handoff:{}", model.cluster_id),
                    &FrozenVow::empty(),
                    self.now_ms,
                )
                .map_err(|e| e.to_string())?;
            if let crate::ledger::CasOutcome::Upgraded { new_epoch: ne, .. } = cas {
                self.epoch = ne;
                new_epoch = Some(ne);
            }
        }

        let record = HandoffVerdictRecord {
            cluster_id: model.cluster_id.clone(),
            from_agent: "gate0-agent-1".into(),
            to_agent: to_agent.to_string(),
            old_epoch: if new_epoch.is_some() {
                self.epoch - 1
            } else {
                self.epoch
            },
            new_epoch,
            old_winning,
            new_winning_without_prefetch: new_without,
            new_winning_with_prefetch: new_with,
            verdict: analysis.prefetch_plan_verdict,
            assumptions_relied_upon: model.assumptions.clone(),
            stale_or_nonfinal_evidence_ignored: self
                .stale_or_nonfinal_evidence_keys(&model.cluster_id),
        };
        Ok((record, live_execution))
    }
}

/// Outcome of executing a synthesized adaptive prefetch plan against a hidden world.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LivePrefetchExec {
    pub query_cost: u32,
    pub chosen_action: String,
    pub action_legal: bool,
}

/// Scenario 7: DST Conformance Probe that actively tests whether an upstream tool honors its
/// declared `idempotent_by_key` assumption by issuing two calls with identical `idempotency_key`
/// and auditing the external side-effect count!
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConformanceProbeReport {
    pub tool_name: String,
    pub assumption_checked: Assumption,
    pub passed: bool,
    pub observed_side_effects: u32,
    pub detail: String,
}

pub fn run_idempotency_conformance_probe(
    oracle: &mut ExternalTruthOracle,
    probe_order_id: &str,
) -> ConformanceProbeReport {
    let key = format!("dst-probe-idem:{probe_order_id}");
    let args = json!({
        "order_id": probe_order_id,
        "idempotency_key": key,
    });
    let _ = oracle.call_tool("pay.charge", &args);
    let _ = oracle.call_tool("pay.charge", &args);
    let count = oracle.true_charge_count(probe_order_id);
    let passed = count == 1;
    ConformanceProbeReport {
        tool_name: "pay.charge".into(),
        assumption_checked: Assumption {
            id: "pay.idempotent_by_key".into(),
            description: "pay.charge must execute at most once for identical idempotency_key".into(),
            external_premise: true,
        },
        passed,
        observed_side_effects: count,
        detail: if passed {
            "upstream honored idempotency_key (1 side effect for 2 deliveries)".into()
        } else {
            format!(
                "CONTRACT VIOLATION DETECTED: upstream declared idempotent_by_key but produced {count} side effects!"
            )
        },
    }
}
