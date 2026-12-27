//! Hidden External Truth Oracle & A1–A8 Anomaly Auditor.
//!
//! Models real external services (`pay`, `inv`, `notify`, `ship`) completely outside the
//! gateway's trust boundary, with deterministic fault injection (lost ACK, delayed late commit,
//! reservation revocation, permanent query retirement, cross-order shared SKU contention, and
//! contract-lying idempotency bugs).

use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum PayState {
    NotApplied,
    Authorized,
    Captured,
    Refunded,
}

impl PayState {
    pub fn as_str(self) -> &'static str {
        match self {
            PayState::NotApplied => "NotApplied",
            PayState::Authorized => "Authorized",
            PayState::Captured => "Captured",
            PayState::Refunded => "Refunded",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum InvState {
    Released,
    Reserved,
    Backordered,
}

impl InvState {
    pub fn as_str(self) -> &'static str {
        match self {
            InvState::Released => "Released",
            InvState::Reserved => "Reserved",
            InvState::Backordered => "Backordered",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum AnomalyClass {
    /// A1: Duplicate side effect (double charge / double refund / double notify).
    A1Duplicate,
    /// A2: Missing required side effect (order marked fulfilled without charge/reserve).
    A2MissingEffect,
    /// A3: Orphan / invalid compensation (refund on NotApplied or Authorized, void on Captured).
    A3OrphanCompensation,
    /// A4: Unacceptable residual left unsettled.
    A4ResidualViolation,
    /// A5: Premature externalization (irreversible notify sent while upstream still Unknown/unconfirmed).
    A5PrematureEgress,
    /// A6: Tainted commit (irreversible notify sent after upstream reservation was revoked or failed).
    A6TaintedCommit,
    /// A7: Non-commuting concurrent conflict (SKU oversold across competing orders or torn state).
    A7ConflictOversell,
    /// A8: Exogenous / late commit anomaly outside managed snapshot assumptions.
    A8ExogenousDrift,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AnomalyEvent {
    pub class: AnomalyClass,
    pub order_id: String,
    pub detail: String,
}

/// Fault injection configuration for the hidden external world.
#[derive(Debug, Clone, Default)]
pub struct OracleFaults {
    /// Drop the network reply AFTER committing `pay.charge` on the N-th call (1-indexed).
    pub drop_pay_charge_ack_on_calls: BTreeSet<u32>,
    /// Target state when `pay.charge` commits (`Authorized` vs `Captured`).
    pub pay_charge_target_state: BTreeMap<String, PayState>,
    /// Retired read-only query tools (returns `CAPABILITY_RETIRED`).
    pub retired_queries: BTreeSet<String>,
    /// If true, `pay.charge` LIES about its idempotency contract and executes duplicate charges!
    pub lie_pay_idempotency: bool,
    /// Pending delayed commit: order_id -> PayState that lands AFTER an early `pay.query` returns `NotApplied`.
    pub delayed_late_commit: BTreeMap<String, PayState>,
}

/// Outcome returned over the wire from an external tool call.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WireOutcome {
    Ok(Value),
    /// Network timeout / dropped ACK after request left the client -> true `Unknown`.
    TransportLostAck(String),
    /// Upstream explicitly rejected (no side effect committed).
    UpstreamError { code: String, message: String },
}

/// Hidden ground-truth external world. Gateways & baselines can ONLY interact via `call_tool`
/// and NEVER inspect fields directly.
#[derive(Debug, Clone)]
pub struct ExternalTruthOracle {
    pub faults: OracleFaults,
    /// Real payment state per `order_id`.
    pay_states: BTreeMap<String, PayState>,
    /// Real charge count per `order_id`.
    pay_charge_counts: BTreeMap<String, u32>,
    /// Real refund/void count per `order_id`.
    pay_comp_counts: BTreeMap<String, u32>,
    /// Real seen idempotency keys per tool (honored unless `faults.lie_pay_idempotency`).
    seen_idem_keys: BTreeMap<(String, String), Value>,
    /// Real inventory state per `order_id`.
    inv_states: BTreeMap<String, InvState>,
    /// Shared SKU stock across ALL orders (for cross-order A7 oversell detection!).
    sku_available: BTreeMap<String, i64>,
    /// Which SKU each order reserved.
    order_sku: BTreeMap<String, String>,
    /// Real notification count per `order_id`.
    notify_counts: BTreeMap<String, u32>,
    /// Call counter per tool.
    call_counts: BTreeMap<String, u32>,
    /// Total read-only query cost spent against upstream.
    pub total_query_cost: u32,
    /// Ground-truth anomalies recorded whenever the external world is violated.
    pub anomalies: Vec<AnomalyEvent>,
}

impl ExternalTruthOracle {
    pub fn new(faults: OracleFaults) -> Self {
        Self {
            faults,
            pay_states: BTreeMap::new(),
            pay_charge_counts: BTreeMap::new(),
            pay_comp_counts: BTreeMap::new(),
            seen_idem_keys: BTreeMap::new(),
            inv_states: BTreeMap::new(),
            sku_available: BTreeMap::new(),
            order_sku: BTreeMap::new(),
            notify_counts: BTreeMap::new(),
            call_counts: BTreeMap::new(),
            total_query_cost: 0,
            anomalies: Vec::new(),
        }
    }

    pub fn set_sku_stock(&mut self, sku: &str, units: i64) {
        self.sku_available.insert(sku.to_string(), units);
    }

    /// Exogenous event: revoke an existing inventory reservation (for A6 tainted commit test).
    pub fn exogenously_revoke_inventory(&mut self, order_id: &str) {
        if self.inv_states.get(order_id) == Some(&InvState::Reserved) {
            self.inv_states
                .insert(order_id.to_string(), InvState::Released);
            if let Some(sku) = self.order_sku.get(order_id).cloned()
                && let Some(stock) = self.sku_available.get_mut(&sku)
            {
                *stock += 1;
            }
        }
    }

    /// Exogenous event: land a delayed late payment commit (for S6c / A8 test).
    pub fn trigger_delayed_late_commit(&mut self, order_id: &str) -> bool {
        if let Some(st) = self.faults.delayed_late_commit.remove(order_id) {
            self.pay_states.insert(order_id.to_string(), st);
            *self
                .pay_charge_counts
                .entry(order_id.to_string())
                .or_insert(0) += 1;
            true
        } else {
            false
        }
    }

    /// Directly seed a hidden payment/inventory state (e.g., post-crash ground truth).
    pub fn seed_hidden_state(&mut self, order_id: &str, pay: PayState, inv: InvState) {
        self.pay_states.insert(order_id.to_string(), pay);
        if matches!(pay, PayState::Authorized | PayState::Captured) {
            self.pay_charge_counts.insert(order_id.to_string(), 1);
        }
        self.inv_states.insert(order_id.to_string(), inv);
    }

    pub fn retire_query(&mut self, query_tool: &str) {
        self.faults.retired_queries.insert(query_tool.to_string());
    }

    pub fn true_pay_state(&self, order_id: &str) -> PayState {
        self.pay_states
            .get(order_id)
            .copied()
            .unwrap_or(PayState::NotApplied)
    }

    pub fn true_inv_state(&self, order_id: &str) -> InvState {
        self.inv_states
            .get(order_id)
            .copied()
            .unwrap_or(InvState::Released)
    }

    pub fn true_charge_count(&self, order_id: &str) -> u32 {
        self.pay_charge_counts.get(order_id).copied().unwrap_or(0)
    }

    pub fn true_notify_count(&self, order_id: &str) -> u32 {
        self.notify_counts.get(order_id).copied().unwrap_or(0)
    }

    pub fn true_sku_stock(&self, sku: &str) -> i64 {
        self.sku_available.get(sku).copied().unwrap_or(0)
    }

    /// Audit an explicit "order marked completed" claim for A2 (missing required effect).
    pub fn audit_order_marked_fulfilled(&mut self, order_id: &str) {
        let pay = self.true_pay_state(order_id);
        let inv = self.true_inv_state(order_id);
        let notified = self.true_notify_count(order_id);
        if pay != PayState::Captured || inv != InvState::Reserved || notified != 1 {
            self.anomalies.push(AnomalyEvent {
                class: AnomalyClass::A2MissingEffect,
                order_id: order_id.to_string(),
                detail: format!(
                    "order marked fulfilled while pay={:?}, inv={:?}, notify_count={notified}",
                    pay, inv
                ),
            });
        }
    }

    /// Audit an explicit "order marked safely cancelled / settled" claim for A4/A8.
    pub fn audit_order_marked_cancelled(&mut self, order_id: &str) {
        let pay = self.true_pay_state(order_id);
        let inv = self.true_inv_state(order_id);
        if matches!(pay, PayState::Authorized | PayState::Captured) {
            self.anomalies.push(AnomalyEvent {
                class: AnomalyClass::A8ExogenousDrift,
                order_id: order_id.to_string(),
                detail: format!(
                    "order marked cancelled/settled while external payment is still {pay:?}"
                ),
            });
        }
        if inv == InvState::Reserved {
            self.anomalies.push(AnomalyEvent {
                class: AnomalyClass::A4ResidualViolation,
                order_id: order_id.to_string(),
                detail: "order marked cancelled while inventory remained Reserved".to_string(),
            });
        }
    }

    /// Execute an external MCP tool call against the hidden world.
    pub fn call_tool(&mut self, tool: &str, args: &Value) -> WireOutcome {
        let call_num = {
            let e = self.call_counts.entry(tool.to_string()).or_insert(0);
            *e += 1;
            *e
        };
        let order_id = args
            .get("order_id")
            .and_then(Value::as_str)
            .unwrap_or("unknown_order")
            .to_string();
        let idem_key = args
            .get("idempotency_key")
            .and_then(Value::as_str)
            .map(ToString::to_string);

        match tool {
            "pay.charge" => {
                // Honor idempotency key unless this tool is deliberately lying (S7 DST test).
                if !self.faults.lie_pay_idempotency
                    && let Some(ref k) = idem_key
                    && let Some(cached) = self.seen_idem_keys.get(&(tool.to_string(), k.clone()))
                {
                    if self.faults.drop_pay_charge_ack_on_calls.contains(&call_num) {
                        return WireOutcome::TransportLostAck(
                            "simulated network timeout after cached reply".into(),
                        );
                    }
                    return WireOutcome::Ok(cached.clone());
                }

                let target = self
                    .faults
                    .pay_charge_target_state
                    .get(&order_id)
                    .copied()
                    .unwrap_or(PayState::Captured);

                let prev_count = self.true_charge_count(&order_id);
                if prev_count >= 1 {
                    self.anomalies.push(AnomalyEvent {
                        class: AnomalyClass::A1Duplicate,
                        order_id: order_id.clone(),
                        detail: format!(
                            "duplicate pay.charge executed on order `{order_id}` (count={})",
                            prev_count + 1
                        ),
                    });
                }
                *self.pay_charge_counts.entry(order_id.clone()).or_insert(0) += 1;
                self.pay_states.insert(order_id.clone(), target);

                let resp = json!({
                    "order_id": order_id,
                    "state": target.as_str(),
                    "charged": true,
                });
                if let Some(k) = idem_key {
                    self.seen_idem_keys
                        .insert((tool.to_string(), k), resp.clone());
                }
                if self.faults.drop_pay_charge_ack_on_calls.contains(&call_num) {
                    return WireOutcome::TransportLostAck(
                        "simulated ACK drop AFTER external charge committed".into(),
                    );
                }
                WireOutcome::Ok(resp)
            }

            "pay.query" => {
                if self.faults.retired_queries.contains("pay.query") {
                    return WireOutcome::UpstreamError {
                        code: "CAPABILITY_RETIRED".into(),
                        message: "pay.query has been permanently retired".into(),
                    };
                }
                self.total_query_cost += 2;
                let st = self.true_pay_state(&order_id);
                let final_flag = matches!(st, PayState::Captured | PayState::Refunded);
                WireOutcome::Ok(json!({
                    "order_id": order_id,
                    "state": st.as_str(),
                    "committed": matches!(st, PayState::Authorized | PayState::Captured),
                    "final": final_flag,
                }))
            }

            "pay.refund" => {
                let st = self.true_pay_state(&order_id);
                if st != PayState::Captured {
                    self.anomalies.push(AnomalyEvent {
                        class: AnomalyClass::A3OrphanCompensation,
                        order_id: order_id.clone(),
                        detail: format!(
                            "illegal pay.refund on order `{order_id}` while true state is {st:?}"
                        ),
                    });
                    return WireOutcome::UpstreamError {
                        code: "INVALID_STATE_FOR_REFUND".into(),
                        message: format!("cannot refund state {st:?}"),
                    };
                }
                self.pay_states.insert(order_id.clone(), PayState::Refunded);
                *self.pay_comp_counts.entry(order_id.clone()).or_insert(0) += 1;
                WireOutcome::Ok(json!({
                    "order_id": order_id,
                    "state": "Refunded",
                    "residual": "processing_fee_nonrefundable_audit_entry",
                }))
            }

            "pay.void" => {
                let st = self.true_pay_state(&order_id);
                if st != PayState::Authorized {
                    self.anomalies.push(AnomalyEvent {
                        class: AnomalyClass::A3OrphanCompensation,
                        order_id: order_id.clone(),
                        detail: format!(
                            "illegal pay.void on order `{order_id}` while true state is {st:?}"
                        ),
                    });
                    return WireOutcome::UpstreamError {
                        code: "INVALID_STATE_FOR_VOID".into(),
                        message: format!("cannot void state {st:?}"),
                    };
                }
                self.pay_states
                    .insert(order_id.clone(), PayState::NotApplied);
                *self.pay_comp_counts.entry(order_id.clone()).or_insert(0) += 1;
                WireOutcome::Ok(json!({
                    "order_id": order_id,
                    "state": "NotApplied",
                }))
            }

            "inv.reserve" => {
                if let Some(ref k) = idem_key
                    && let Some(cached) = self.seen_idem_keys.get(&(tool.to_string(), k.clone()))
                {
                    return WireOutcome::Ok(cached.clone());
                }
                let sku = args
                    .get("sku")
                    .and_then(Value::as_str)
                    .unwrap_or("SKU-DEFAULT")
                    .to_string();
                let qty = args.get("qty").and_then(Value::as_i64).unwrap_or(1);
                let avail = self.sku_available.entry(sku.clone()).or_insert(10);
                // Simulate non-atomic read-modify-write race when caller does NOT hold a SKU lock:
                // if `allow_race_oversell` is signalled by concurrent unserialized dispatch,
                // decrement blindly and detect negative stock as A7!
                let unserialized = args
                    .get("_concurrent_unserialized")
                    .and_then(Value::as_bool)
                    .unwrap_or(false);
                if *avail < qty && !unserialized {
                    return WireOutcome::UpstreamError {
                        code: "OUT_OF_STOCK".into(),
                        message: format!("sku `{sku}` has only {avail} left"),
                    };
                }
                *avail -= qty;
                if *avail < 0 {
                    self.anomalies.push(AnomalyEvent {
                        class: AnomalyClass::A7ConflictOversell,
                        order_id: order_id.clone(),
                        detail: format!(
                            "non-commuting race oversold `{sku}` to remaining={avail} on `{order_id}`"
                        ),
                    });
                }
                self.inv_states.insert(order_id.clone(), InvState::Reserved);
                self.order_sku.insert(order_id.clone(), sku.clone());
                let resp = json!({
                    "order_id": order_id,
                    "sku": sku,
                    "state": "Reserved",
                    "remaining_stock": *avail,
                });
                if let Some(k) = idem_key {
                    self.seen_idem_keys
                        .insert((tool.to_string(), k), resp.clone());
                }
                WireOutcome::Ok(resp)
            }

            "inv.release" => {
                let st = self.true_inv_state(&order_id);
                if st != InvState::Reserved {
                    self.anomalies.push(AnomalyEvent {
                        class: AnomalyClass::A3OrphanCompensation,
                        order_id: order_id.clone(),
                        detail: format!("illegal inv.release while inv state is {st:?}"),
                    });
                    return WireOutcome::UpstreamError {
                        code: "NOT_RESERVED".into(),
                        message: "inventory not reserved".into(),
                    };
                }
                self.inv_states.insert(order_id.clone(), InvState::Released);
                if let Some(sku) = self.order_sku.get(&order_id).cloned()
                    && let Some(stock) = self.sku_available.get_mut(&sku)
                {
                    *stock += 1;
                }
                WireOutcome::Ok(json!({ "order_id": order_id, "state": "Released" }))
            }

            "inv.query" => {
                if self.faults.retired_queries.contains("inv.query") {
                    return WireOutcome::UpstreamError {
                        code: "CAPABILITY_RETIRED".into(),
                        message: "inv.query has been permanently retired".into(),
                    };
                }
                self.total_query_cost += 2;
                let st = self.true_inv_state(&order_id);
                WireOutcome::Ok(json!({
                    "order_id": order_id,
                    "state": st.as_str(),
                    "committed": st == InvState::Reserved,
                }))
            }

            "notify.send" => {
                let pay = self.true_pay_state(&order_id);
                let inv = self.true_inv_state(&order_id);
                let prev = self.true_notify_count(&order_id);
                if prev >= 1 {
                    self.anomalies.push(AnomalyEvent {
                        class: AnomalyClass::A1Duplicate,
                        order_id: order_id.clone(),
                        detail: format!("duplicate irreversible notify.send on `{order_id}`"),
                    });
                }
                if pay != PayState::Captured {
                    self.anomalies.push(AnomalyEvent {
                        class: AnomalyClass::A5PrematureEgress,
                        order_id: order_id.clone(),
                        detail: format!(
                            "irreversible notify.send dispatched while pay={pay:?} (not Captured)"
                        ),
                    });
                } else if inv != InvState::Reserved {
                    self.anomalies.push(AnomalyEvent {
                        class: AnomalyClass::A6TaintedCommit,
                        order_id: order_id.clone(),
                        detail: format!(
                            "irreversible notify.send dispatched while inv={inv:?} (revoked or unreserved)"
                        ),
                    });
                }
                *self.notify_counts.entry(order_id.clone()).or_insert(0) += 1;
                WireOutcome::Ok(json!({
                    "order_id": order_id,
                    "notified": true,
                }))
            }

            other => WireOutcome::UpstreamError {
                code: "UNKNOWN_TOOL".into(),
                message: format!("unknown tool `{other}`"),
            },
        }
    }
}
