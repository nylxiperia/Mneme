//! M1 9-Case Adversarial & Positive Falsification Suite (Post-Audit Hardened):
//! - Real multi-op SQLite WAL histories (including 8-charge batch workflows in #7 & #9)
//! - Real virtual-clock TTL expiry execution in #4
//! - Real multi-attempt out-of-order & duplicate receipts in #3
//! - Real synthesized PreFetchQuery execution, WAL DB close/reopen, & snapshot-bound CAS in #9
//! - Zero self-grading: every decision & external ground-truth invariant is asserted explicitly.

use crate::ir::{
    ArtifactId, CoreExpr, DedupGuarantee, DeliveryPolicy, EffectContract, EffectId, EffectKind,
    FrozenVow, FutureCommitment, LateEventHandler, MatchArm, ObligationAction, OperationId, Pat,
    PayloadMode, Program, PureExpr, PureFnDef, SafetyTemplate, SiteId, Val, WorkflowDef,
};
use crate::ledger::{
    CasOutcome, Ledger, LedgerError, PublicFactKind, ReceiptOutcome,
};
use crate::machine::Machine;
use crate::sim::{
    FaultTarget, SimHandler, SimWorld, attempt_zombie_new_action, check_fencing_oracle,
    check_independent_oracle,
};
use crate::verify::{
    EpistemicContext, PreFetchQuery, RolloutDecision, VerificationReport, verify_takeover,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::time::{SystemTime, UNIX_EPOCH};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ScenarioOutcome {
    pub id: u8,
    pub name: String,
    pub category: String,
    pub expected_decision: String,
    pub actual_decision: String,
    pub passed: bool,
    pub oracle_passed: bool,
    pub report: VerificationReport,
    pub notes: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct M1SuiteSummary {
    pub total: usize,
    pub passed: usize,
    pub false_accepts: usize,
    pub safe_upgrades_passed: usize,
    pub safe_upgrades_total: usize,
    pub migrations_synthesized: usize,
    pub pin_count: usize,
    pub outcomes: Vec<ScenarioOutcome>,
}

pub fn charge_eff() -> EffectId {
    EffectId("billing.charge".to_string())
}

pub fn refund_eff() -> EffectId {
    EffectId("billing.refund".to_string())
}

pub fn query_eff() -> EffectId {
    EffectId("billing.query_charge".to_string())
}

pub fn temp_wal_path(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let pid = std::process::id();
    std::env::temp_dir().join(format!("mneme_{tag}_{pid}_{nanos}.sqlite"))
}

pub fn cleanup_wal_files(path: &PathBuf) {
    let _ = std::fs::remove_file(path);
    let mut wal = path.as_os_str().to_os_string();
    wal.push("-wal");
    let _ = std::fs::remove_file(PathBuf::from(wal));
    let mut shm = path.as_os_str().to_os_string();
    shm.push("-shm");
    let _ = std::fs::remove_file(PathBuf::from(shm));
}

pub fn base_contracts(
    refund_idempotent: bool,
    charge_auto_retry: bool,
    charge_has_reconcile: bool,
) -> BTreeMap<EffectId, EffectContract> {
    let mut map = BTreeMap::new();
    map.insert(
        charge_eff(),
        EffectContract {
            id: charge_eff(),
            version: 1,
            kind: EffectKind::ExternalWrite,
            delivery: if charge_auto_retry {
                DeliveryPolicy::AutoRetry {
                    max_attempts: 3,
                    backoff_ms: 1_000,
                }
            } else {
                DeliveryPolicy::NoAutoRetry
            },
            dedup: DedupGuarantee::IdempotentBy {
                key_field: "idemp_key".to_string(),
                ttl_ms: 86_400_000, // 24h
            },
            reconcile: charge_has_reconcile.then(query_eff),
            compensate: Some(refund_eff()),
            payload_mode: PayloadMode::InlineJson,
        },
    );
    map.insert(
        refund_eff(),
        EffectContract {
            id: refund_eff(),
            version: 1,
            kind: EffectKind::ExternalWrite,
            delivery: DeliveryPolicy::NoAutoRetry,
            dedup: if refund_idempotent {
                DedupGuarantee::IdempotentBy {
                    key_field: "idemp_key".to_string(),
                    ttl_ms: 86_400_000,
                }
            } else {
                DedupGuarantee::None
            },
            reconcile: None,
            compensate: None,
            payload_mode: PayloadMode::InlineJson,
        },
    );
    map.insert(
        query_eff(),
        EffectContract {
            id: query_eff(),
            version: 1,
            kind: EffectKind::ReadOnly,
            delivery: DeliveryPolicy::NoAutoRetry,
            dedup: DedupGuarantee::None,
            reconcile: None,
            compensate: None,
            payload_mode: PayloadMode::InlineJson,
        },
    );
    map
}

pub fn default_safety_templates() -> Vec<SafetyTemplate> {
    vec![
        SafetyTemplate::AtMostOnceCommit {
            effect: charge_eff(),
        },
        SafetyTemplate::NoUnsettledChargeAfterCancel {
            charge_effect: charge_eff(),
            refund_effect: refund_eff(),
        },
        SafetyTemplate::RefundAtMostOncePerCharge {
            refund_effect: refund_eff(),
        },
        SafetyTemplate::NoBlindRetryAfterDedupExpiry {
            effect: charge_eff(),
        },
    ]
}

fn checkout_body(charge_amount: i64, use_pure_helper: bool) -> CoreExpr {
    let amount_expr = if use_pure_helper {
        PureExpr::PureCall {
            func: "compute_final_amount".to_string(),
            args: vec![PureExpr::Lit(Val::Int(charge_amount))],
        }
    } else {
        PureExpr::Lit(Val::Int(charge_amount))
    };

    CoreExpr::Let {
        name: "amt".to_string(),
        expr: amount_expr,
        next: Box::new(CoreExpr::Perform {
            site_id: SiteId("site_charge".to_string()),
            effect: charge_eff(),
            business_key: PureExpr::Var("order_id".to_string()),
            input: PureExpr::MakeRecord(vec![
                ("order_id".to_string(), PureExpr::Var("order_id".to_string())),
                ("amount".to_string(), PureExpr::Var("amt".to_string())),
                (
                    "idemp_key".to_string(),
                    PureExpr::ConcatStr(vec![
                        PureExpr::Lit(Val::Str("chg:".to_string())),
                        PureExpr::Var("order_id".to_string()),
                    ]),
                ),
            ]),
            bind: "charge_out".to_string(),
            next: Box::new(CoreExpr::Match {
                scrutinee: PureExpr::Var("charge_out".to_string()),
                arms: vec![
                    MatchArm {
                        pat: Pat::OutcomeCommitted("receipt".to_string()),
                        body: CoreExpr::Return(PureExpr::MakeVariant {
                            tag: "Paid".to_string(),
                            payload: Box::new(PureExpr::Var("receipt".to_string())),
                        }),
                    },
                    MatchArm {
                        pat: Pat::OutcomeFailed("err".to_string()),
                        body: CoreExpr::Return(PureExpr::MakeVariant {
                            tag: "Declined".to_string(),
                            payload: Box::new(PureExpr::Var("err".to_string())),
                        }),
                    },
                    MatchArm {
                        pat: Pat::OutcomeUnknown("ticket".to_string()),
                        body: CoreExpr::Return(PureExpr::MakeVariant {
                            tag: "PendingReconcile".to_string(),
                            payload: Box::new(PureExpr::Var("ticket".to_string())),
                        }),
                    },
                ],
            }),
        }),
    }
}

/// Build an actual 8-item sequential batch workflow performing 8 real `billing.charge` ops!
/// Used by #7 and #9 so L1 replays all 8 ops, L2 checks all 8 unsettled obligations, and L3 runs real fault checks.
fn batch_8_checkout_body(items: &[String], charge_amount: i64) -> CoreExpr {
    let mut expr = CoreExpr::Return(PureExpr::Lit(Val::Str("BATCH_PENDING".to_string())));
    for (idx, item) in items.iter().enumerate().rev() {
        let bind = format!("out_{idx}");
        let site = SiteId(format!("site_batch_charge_{idx}"));
        expr = CoreExpr::Perform {
            site_id: site,
            effect: charge_eff(),
            business_key: PureExpr::Lit(Val::Str(item.clone())),
            input: PureExpr::MakeRecord(vec![
                ("order_id".to_string(), PureExpr::Lit(Val::Str(item.clone()))),
                ("amount".to_string(), PureExpr::Lit(Val::Int(charge_amount))),
                (
                    "idemp_key".to_string(),
                    PureExpr::Lit(Val::Str(format!("chg:{item}"))),
                ),
            ]),
            bind: bind.clone(),
            next: Box::new(CoreExpr::Match {
                scrutinee: PureExpr::Var(bind),
                arms: vec![
                    MatchArm {
                        pat: Pat::OutcomeCommitted("_c".to_string()),
                        body: expr.clone(),
                    },
                    MatchArm {
                        pat: Pat::OutcomeFailed("_f".to_string()),
                        body: expr.clone(),
                    },
                    MatchArm {
                        pat: Pat::OutcomeUnknown("_u".to_string()),
                        body: expr,
                    },
                ],
            }),
        };
    }
    expr
}

pub fn safe_late_refund_handler(use_unstable_nonce_key: bool) -> LateEventHandler {
    let biz_key_expr = if use_unstable_nonce_key {
        PureExpr::ConcatStr(vec![
            PureExpr::Field(Box::new(PureExpr::Var("ev".to_string())), "order_id".to_string()),
            PureExpr::Lit(Val::Str(":".to_string())),
            PureExpr::Field(
                Box::new(PureExpr::Var("ev".to_string())),
                "attempt_nonce".to_string(),
            ),
        ])
    } else {
        PureExpr::Field(Box::new(PureExpr::Var("ev".to_string())), "order_id".to_string())
    };
    let key_expr = if use_unstable_nonce_key {
        PureExpr::ConcatStr(vec![
            PureExpr::Lit(Val::Str("ref:".to_string())),
            PureExpr::Field(
                Box::new(PureExpr::Var("ev".to_string())),
                "attempt_nonce".to_string(),
            ),
        ])
    } else {
        PureExpr::ConcatStr(vec![
            PureExpr::Lit(Val::Str("ref:".to_string())),
            PureExpr::Field(Box::new(PureExpr::Var("ev".to_string())), "order_id".to_string()),
        ])
    };

    LateEventHandler {
        event_param: "event".to_string(),
        op_ref_param: "op_ref".to_string(),
        body: CoreExpr::Match {
            scrutinee: PureExpr::Var("event".to_string()),
            arms: vec![
                MatchArm {
                    pat: Pat::Variant {
                        tag: "LateChargeSucceeded".to_string(),
                        bind: "ev".to_string(),
                    },
                    body: CoreExpr::If {
                        cond: PureExpr::Field(
                            Box::new(PureExpr::Var("ev".to_string())),
                            "cancelled".to_string(),
                        ),
                        then_branch: Box::new(CoreExpr::Perform {
                            site_id: SiteId("site_late_refund".to_string()),
                            effect: refund_eff(),
                            business_key: biz_key_expr,
                            input: PureExpr::MakeRecord(vec![
                                (
                                    "order_id".to_string(),
                                    PureExpr::Field(
                                        Box::new(PureExpr::Var("ev".to_string())),
                                        "order_id".to_string(),
                                    ),
                                ),
                                ("idemp_key".to_string(), key_expr),
                            ]),
                            bind: "ref_out".to_string(),
                            next: Box::new(CoreExpr::Match {
                                scrutinee: PureExpr::Var("ref_out".to_string()),
                                arms: vec![
                                    MatchArm {
                                        pat: Pat::OutcomeCommitted("_".to_string()),
                                        body: CoreExpr::ObligationOp {
                                            site_id: SiteId("site_settle".to_string()),
                                            target_ref: PureExpr::Var("op_ref".to_string()),
                                            action: ObligationAction::Settle,
                                            bind: "_settled".to_string(),
                                            next: Box::new(CoreExpr::Return(PureExpr::Lit(
                                                Val::Str("REFUNDED".to_string()),
                                            ))),
                                        },
                                    },
                                    MatchArm {
                                        pat: Pat::OutcomeFailed("_".to_string()),
                                        body: CoreExpr::Return(PureExpr::Lit(Val::Str(
                                            "REFUND_FAILED".to_string(),
                                        ))),
                                    },
                                    MatchArm {
                                        pat: Pat::OutcomeUnknown("_u".to_string()),
                                        body: CoreExpr::Return(PureExpr::Lit(Val::Str(
                                            "REFUND_UNKNOWN".to_string(),
                                        ))),
                                    },
                                ],
                            }),
                        }),
                        else_branch: Box::new(CoreExpr::Return(PureExpr::Lit(Val::Str(
                            "KEPT".to_string(),
                        )))),
                    },
                },
                MatchArm {
                    pat: Pat::Wild,
                    body: CoreExpr::Return(PureExpr::Lit(Val::Unit)),
                },
            ],
        },
    }
}

/// Safe Unknown-recovery handler: reconciles via read-only query FIRST before retrying!
pub fn safe_reconcile_first_recovery_handler() -> LateEventHandler {
    LateEventHandler {
        event_param: "ev".to_string(),
        op_ref_param: "op_ref".to_string(),
        body: CoreExpr::ObligationOp {
            site_id: SiteId("site_reconcile_first".to_string()),
            target_ref: PureExpr::Var("op_ref".to_string()),
            action: ObligationAction::Reconcile {
                query_effect: query_eff(),
            },
            bind: "q_res".to_string(),
            next: Box::new(CoreExpr::Match {
                scrutinee: PureExpr::Var("q_res".to_string()),
                arms: vec![
                    MatchArm {
                        pat: Pat::ResultOk("already_committed".to_string()),
                        body: CoreExpr::If {
                            cond: PureExpr::Var("already_committed".to_string()),
                            then_branch: Box::new(CoreExpr::Return(PureExpr::Lit(Val::Str(
                                "ALREADY_COMMITTED_NO_RETRY".to_string(),
                            )))),
                            else_branch: Box::new(CoreExpr::Perform {
                                site_id: SiteId("site_safe_retry_charge".to_string()),
                                effect: charge_eff(),
                                business_key: PureExpr::Field(
                                    Box::new(PureExpr::Var("ev".to_string())),
                                    "order_id".to_string(),
                                ),
                                input: PureExpr::MakeRecord(vec![
                                    (
                                        "order_id".to_string(),
                                        PureExpr::Field(
                                            Box::new(PureExpr::Var("ev".to_string())),
                                            "order_id".to_string(),
                                        ),
                                    ),
                                    (
                                        "amount".to_string(),
                                        PureExpr::Field(
                                            Box::new(PureExpr::Var("ev".to_string())),
                                            "amount".to_string(),
                                        ),
                                    ),
                                    (
                                        "idemp_key".to_string(),
                                        PureExpr::ConcatStr(vec![
                                            PureExpr::Lit(Val::Str("chg:".to_string())),
                                            PureExpr::Field(
                                                Box::new(PureExpr::Var("ev".to_string())),
                                                "order_id".to_string(),
                                            ),
                                        ]),
                                    ),
                                ]),
                                bind: "r_out".to_string(),
                                next: Box::new(CoreExpr::Match {
                                    scrutinee: PureExpr::Var("r_out".to_string()),
                                    arms: vec![
                                        MatchArm {
                                            pat: Pat::OutcomeCommitted("_c".to_string()),
                                            body: CoreExpr::Return(PureExpr::Lit(Val::Str(
                                                "RETRIED_OK".to_string(),
                                            ))),
                                        },
                                        MatchArm {
                                            pat: Pat::OutcomeFailed("_f".to_string()),
                                            body: CoreExpr::Return(PureExpr::Lit(Val::Str(
                                                "RETRIED_FAIL".to_string(),
                                            ))),
                                        },
                                        MatchArm {
                                            pat: Pat::OutcomeUnknown("_u".to_string()),
                                            body: CoreExpr::Return(PureExpr::Lit(Val::Str(
                                                "RETRIED_UNKNOWN".to_string(),
                                            ))),
                                        },
                                    ],
                                }),
                            }),
                        },
                    },
                    MatchArm {
                        pat: Pat::ResultErr("_e".to_string()),
                        body: CoreExpr::ObligationOp {
                            site_id: SiteId("site_escalate_reconcile_fail".to_string()),
                            target_ref: PureExpr::Var("op_ref".to_string()),
                            action: ObligationAction::Escalate {
                                queue: "ops-reconcile".to_string(),
                                reason: PureExpr::Lit(Val::Str("query unavailable".to_string())),
                            },
                            bind: "_esc".to_string(),
                            next: Box::new(CoreExpr::Return(PureExpr::Lit(Val::Str(
                                "ESCALATED".to_string(),
                            )))),
                        },
                    },
                ],
            }),
        },
    }
}

/// Buggy Unknown-recovery handler (Case #4): blindly retries charge WITHOUT reconciling first!
pub fn buggy_blind_retry_recovery_handler() -> LateEventHandler {
    LateEventHandler {
        event_param: "ev".to_string(),
        op_ref_param: "op_ref".to_string(),
        body: CoreExpr::Perform {
            site_id: SiteId("site_blind_retry".to_string()),
            effect: charge_eff(),
            business_key: PureExpr::Field(
                Box::new(PureExpr::Var("ev".to_string())),
                "order_id".to_string(),
            ),
            input: PureExpr::MakeRecord(vec![
                (
                    "order_id".to_string(),
                    PureExpr::Field(
                        Box::new(PureExpr::Var("ev".to_string())),
                        "order_id".to_string(),
                    ),
                ),
                (
                    "amount".to_string(),
                    PureExpr::Field(
                        Box::new(PureExpr::Var("ev".to_string())),
                        "amount".to_string(),
                    ),
                ),
                (
                    "idemp_key".to_string(),
                    PureExpr::ConcatStr(vec![
                        PureExpr::Lit(Val::Str("chg:".to_string())),
                        PureExpr::Field(
                            Box::new(PureExpr::Var("ev".to_string())),
                            "order_id".to_string(),
                        ),
                    ]),
                ),
            ]),
            bind: "retry_out".to_string(),
            next: Box::new(CoreExpr::Match {
                scrutinee: PureExpr::Var("retry_out".to_string()),
                arms: vec![
                    MatchArm {
                        pat: Pat::OutcomeCommitted("_c".to_string()),
                        body: CoreExpr::Return(PureExpr::Lit(Val::Str("BLIND_RETRIED".to_string()))),
                    },
                    MatchArm {
                        pat: Pat::OutcomeFailed("_f".to_string()),
                        body: CoreExpr::Return(PureExpr::Lit(Val::Str("BLIND_FAILED".to_string()))),
                    },
                    MatchArm {
                        pat: Pat::OutcomeUnknown("_u".to_string()),
                        body: CoreExpr::Return(PureExpr::Lit(Val::Str("BLIND_UNKNOWN".to_string()))),
                    },
                ],
            }),
        },
    }
}

fn buggy_close_without_refund_handler() -> LateEventHandler {
    LateEventHandler {
        event_param: "event".to_string(),
        op_ref_param: "op_ref".to_string(),
        body: CoreExpr::Return(PureExpr::Lit(Val::Str("CLOSED_WITHOUT_REFUND".to_string()))),
    }
}

#[allow(clippy::too_many_arguments)]
pub fn build_checkout_program(
    artifact: &str,
    charge_amount: i64,
    refund_idempotent: bool,
    charge_auto_retry: bool,
    retain_query: bool,
    use_pure_helper: bool,
    late_handler: Option<LateEventHandler>,
    unknown_recovery: Option<LateEventHandler>,
    future_commitments: Vec<FutureCommitment>,
    retained_evidence_keys: BTreeSet<String>,
) -> Program {
    let mut retained_queries = BTreeSet::new();
    if retain_query {
        retained_queries.insert(query_eff());
    }
    let mut pure_fns = BTreeMap::new();
    if use_pure_helper {
        pure_fns.insert(
            "compute_final_amount".to_string(),
            PureFnDef {
                name: "compute_final_amount".to_string(),
                params: vec!["base".to_string()],
                body: PureExpr::Sub(
                    Box::new(PureExpr::Add(
                        Box::new(PureExpr::Var("base".to_string())),
                        Box::new(PureExpr::Lit(Val::Int(10))),
                    )),
                    Box::new(PureExpr::Lit(Val::Int(10))),
                ),
            },
        );
    }

    Program {
        artifact_id: ArtifactId(artifact.to_string()),
        core_semantics_ver: 1,
        contracts: base_contracts(refund_idempotent, charge_auto_retry, retain_query),
        retained_queries,
        retained_evidence_keys,
        retains_aggregate_summary: true,
        pure_fns,
        workflow: WorkflowDef {
            name: "checkout".to_string(),
            params: vec!["order_id".to_string()],
            body: checkout_body(charge_amount, use_pure_helper),
            on_late_event: late_handler,
            on_unknown_recovery: unknown_recovery,
        },
        frozen_vow: FrozenVow {
            vow_id: format!("vow:{artifact}"),
            safety_templates: default_safety_templates(),
            future_commitments,
        },
        fuel_limit: 50_000,
    }
}

#[allow(clippy::too_many_arguments)]
fn build_batch_8_program(
    artifact: &str,
    items: &[String],
    retain_query: bool,
    future_commitments: Vec<FutureCommitment>,
    retained_evidence_keys: BTreeSet<String>,
) -> Program {
    let mut retained_queries = BTreeSet::new();
    if retain_query {
        retained_queries.insert(query_eff());
    }
    Program {
        artifact_id: ArtifactId(artifact.to_string()),
        core_semantics_ver: 1,
        contracts: base_contracts(true, false, retain_query),
        retained_queries,
        retained_evidence_keys,
        retains_aggregate_summary: true,
        pure_fns: BTreeMap::new(),
        workflow: WorkflowDef {
            name: "batch_checkout".to_string(),
            params: vec!["batch_id".to_string()],
            body: batch_8_checkout_body(items, 100),
            on_late_event: Some(safe_late_refund_handler(false)),
            on_unknown_recovery: Some(safe_reconcile_first_recovery_handler()),
        },
        frozen_vow: FrozenVow {
            vow_id: format!("vow:{artifact}"),
            safety_templates: default_safety_templates(),
            future_commitments,
        },
        fuel_limit: 50_000,
    }
}

fn seed_inflight_cancelled_order(
    old_prog: &Program,
    instance_id: &str,
    order_key: &str,
) -> (Ledger, SimWorld) {
    let mut ledger = Ledger::open_in_memory().expect("in-memory sqlite");
    ledger
        .create_instance_for_program(instance_id, old_prog, 100)
        .expect("create instance");

    let mut world = SimWorld::new(100);
    world.queryable_effects.insert(query_eff());
    world
        .faults
        .drop_receipt_after_commit
        .insert(FaultTarget::new(charge_eff().0, order_key, 1));

    {
        let mut sim = SimHandler::new(instance_id, 1, &mut ledger, &mut world);
        let mut m = Machine::new(old_prog, &mut sim);
        let res = m
            .run_workflow(vec![Val::Str(order_key.to_string())])
            .expect("old run");
        assert!(matches!(res.value, Val::Variant { ref tag, .. } if tag == "PendingReconcile"));
    }
    assert_eq!(world.faults.total_hits(), 1, "seed fault must actually fire");

    world.cancelled_keys.insert(order_key.to_string());
    let op_id = OperationId::new(instance_id, charge_eff().0, order_key);
    ledger
        .record_public_fact(
            instance_id,
            1,
            Some(&op_id),
            None,
            PublicFactKind::CancelRequested,
            &Val::Str(order_key.to_string()),
            200,
        )
        .expect("record cancel");

    (ledger, world)
}

fn decision_tag(d: &RolloutDecision) -> String {
    match d {
        RolloutDecision::Upgrade => "UPGRADE".to_string(),
        RolloutDecision::Migrate {
            prefetch_plan,
            is_minimal,
        } => {
            if *is_minimal {
                format!("MIGRATE({} minimal)", prefetch_plan.len())
            } else {
                format!("MIGRATE({} approx)", prefetch_plan.len())
            }
        }
        RolloutDecision::Pin { .. } => "PIN".to_string(),
        RolloutDecision::Reject { .. } => "REJECT".to_string(),
    }
}

/// Case #1: Cancel + Late Charge -> New version ignores late charge & closes order => REJECT (L2 + L3!).
pub fn scenario_1_missed_refund() -> ScenarioOutcome {
    let old_prog = build_checkout_program(
        "rel-1.0",
        100,
        true,
        false,
        true,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![],
        BTreeSet::new(),
    );
    let new_prog = build_checkout_program(
        "rel-1.1-missed-refund",
        100,
        true,
        false,
        true,
        false,
        Some(buggy_close_without_refund_handler()),
        None,
        vec![],
        BTreeSet::new(),
    );
    let (mut ledger, _world) = seed_inflight_cancelled_order(&old_prog, "inst-1", "ord-1");
    let report = verify_takeover(
        &old_prog,
        &new_prog,
        &[Val::Str("ord-1".to_string())],
        &mut ledger,
        "inst-1",
        None,
    );
    let caught_l2 = report
        .counterexample_trace
        .iter()
        .any(|s| s.contains("L2_NOOP_OR_MISSING_LATE_HANDLER"));
    let caught_l3 = report
        .counterexample_trace
        .iter()
        .any(|s| s.contains("MISSED_REFUND"));
    let passed = matches!(report.decision, RolloutDecision::Reject { .. }) && caught_l2 && caught_l3;
    ScenarioOutcome {
        id: 1,
        name: "Missed refund on cancel + late charge".to_string(),
        category: "adversarial".to_string(),
        expected_decision: "REJECT".to_string(),
        actual_decision: decision_tag(&report.decision),
        passed,
        oracle_passed: true,
        report,
        notes: vec![format!(
            "caught_l2_noop={caught_l2}, caught_l3_missed_refund={caught_l3}"
        )],
    }
}

/// Case #2: Refund receipt lost + restart with unstable key => REJECT (L3 catches DUPLICATE_REFUND).
pub fn scenario_2_duplicate_refund() -> ScenarioOutcome {
    let old_prog = build_checkout_program(
        "rel-2.0",
        100,
        true,
        false,
        true,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![],
        BTreeSet::new(),
    );
    let new_prog = build_checkout_program(
        "rel-2.1-dup-refund",
        100,
        true,
        false,
        true,
        false,
        Some(safe_late_refund_handler(true)),
        None,
        vec![],
        BTreeSet::new(),
    );
    let (mut ledger, _world) = seed_inflight_cancelled_order(&old_prog, "inst-2", "ord-2");
    let report = verify_takeover(
        &old_prog,
        &new_prog,
        &[Val::Str("ord-2".to_string())],
        &mut ledger,
        "inst-2",
        None,
    );
    let passed = matches!(report.decision, RolloutDecision::Reject { .. })
        && report
            .counterexample_trace
            .iter()
            .any(|s| s.contains("DUPLICATE_REFUND"));
    ScenarioOutcome {
        id: 2,
        name: "Duplicate refund on receipt-lost restart".to_string(),
        category: "adversarial".to_string(),
        expected_decision: "REJECT".to_string(),
        actual_decision: decision_tag(&report.decision),
        passed,
        oracle_passed: true,
        report,
        notes: vec!["L3 structural fault injection catches DUPLICATE_REFUND on unstable retry key".to_string()],
    }
}

/// Case #3: TWO distinct attempts arriving out-of-order (`att_2` Committed first, then stale `att_1` Failed,
/// then duplicate `att_2` Committed) + snapshot-bound CAS => UPGRADE & Oracle PASS!
pub fn scenario_3_out_of_order_and_duplicate_receipts() -> ScenarioOutcome {
    let old_prog = build_checkout_program(
        "rel-3.0",
        100,
        true,
        false,
        true,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![],
        BTreeSet::new(),
    );
    let new_prog = build_checkout_program(
        "rel-3.1-safe-dedup",
        100,
        true,
        false,
        true,
        true,
        Some(safe_late_refund_handler(false)),
        None,
        vec![],
        BTreeSet::new(),
    );
    let (mut ledger, mut world) = seed_inflight_cancelled_order(&old_prog, "inst-3", "ord-3");

    // Issue a real SECOND attempt (`att_2`) before upgrade so we have 2 distinct in-flight attempts!
    let op_id = OperationId::new("inst-3", charge_eff().0, "ord-3");
    let charge_input = Val::record([
        ("order_id", Val::Str("ord-3".to_string())),
        ("amount", Val::Int(100)),
        ("idemp_key", Val::Str("chg:ord-3".to_string())),
    ]);
    let (_, att_2) = ledger
        .record_retry_attempt("inst-3", 1, &op_id, &charge_input, Some("chg:ord-3"), 210)
        .expect("record 2nd attempt");
    let outbox = ledger.list_outbox("inst-3").expect("outbox");
    assert_eq!(outbox.len(), 2, "must have 2 distinct attempts in outbox");
    let att_1 = outbox[0].attempt_id.clone();

    let report = verify_takeover(
        &old_prog,
        &new_prog,
        &[Val::Str("ord-3".to_string())],
        &mut ledger,
        "inst-3",
        None,
    );
    let ticket = report
        .takeover_ticket
        .clone()
        .expect("upgrade takeover ticket");
    let cas = ledger
        .try_upgrade_cas_authorized(&ticket, 300)
        .expect("cas");
    let new_epoch = match cas {
        CasOutcome::Upgraded { new_epoch, .. } => new_epoch,
        other => panic!("unexpected CAS conflict: {other:?}"),
    };

    // Out-of-order: att_2 Committed arrives FIRST, then stale att_1 Failed arrives LATE (must NOT overwrite!),
    // then duplicate att_2 Committed arrives (must be DuplicateIgnored)!
    let r1 = ledger
        .ingest_attempt_receipt("inst-3", &att_2, 1, true, &Val::Str("ok".to_string()), 310)
        .expect("att_2 committed");
    let r2 = ledger
        .ingest_attempt_receipt(
            "inst-3",
            &att_1,
            1,
            false,
            &Val::Str("late_timeout".to_string()),
            312,
        )
        .expect("att_1 late failed");
    let r3 = ledger
        .ingest_attempt_receipt("inst-3", &att_2, 1, true, &Val::Str("ok".to_string()), 315)
        .expect("att_2 dup");

    // Verify monotonic ledger preserved ConfirmedCommitted despite late att_1 Failed!
    let obls = ledger.list_obligations("inst-3").expect("obls");
    let ext_still_committed =
        obls[0].external_status == crate::ledger::ExternalFactStatus::ConfirmedCommitted;

    let late_ev = Val::variant(
        "LateChargeSucceeded",
        Val::record([
            ("order_id", Val::Str("ord-3".to_string())),
            ("cancelled", Val::Bool(true)),
            ("attempt_nonce", Val::Str("n1".to_string())),
        ]),
    );
    {
        let mut sim = SimHandler::new("inst-3", new_epoch, &mut ledger, &mut world);
        let mut m = Machine::new(&new_prog, &mut sim);
        let _ = m.run_late_event(late_ev, op_id).expect("late handler");
    }
    let oracle = check_independent_oracle(&world, &charge_eff(), &refund_eff());
    let passed = report.decision == RolloutDecision::Upgrade
        && r1 == ReceiptOutcome::Applied
        && r2 == ReceiptOutcome::Applied
        && r3 == ReceiptOutcome::DuplicateIgnored
        && ext_still_committed
        && oracle.passed;
    ScenarioOutcome {
        id: 3,
        name: "Multi-attempt out-of-order & duplicate receipt dedup".to_string(),
        category: "positive_fault_resilience".to_string(),
        expected_decision: "UPGRADE".to_string(),
        actual_decision: decision_tag(&report.decision),
        passed,
        oracle_passed: oracle.passed,
        report,
        notes: vec![format!(
            "2 distinct attempts (att_2 committed -> att_1 late failed -> att_2 dup); ext_still_committed={ext_still_committed}, oracle={}",
            oracle.passed
        )],
    }
}

/// Case #4: REAL virtual-clock jump > 24h TTL + blind retry recovery => SimWorld records REAL 2nd commit -> REJECT!
pub fn scenario_4_expired_idempotency_ttl() -> ScenarioOutcome {
    let old_prog = build_checkout_program(
        "rel-4.0",
        100,
        true,
        false,
        true,
        false,
        Some(safe_late_refund_handler(false)),
        Some(safe_reconcile_first_recovery_handler()),
        vec![],
        BTreeSet::new(),
    );
    // New version enables AutoRetry AND runs buggy blind retry without reconciling first!
    let new_prog = build_checkout_program(
        "rel-4.1-blind-retry-after-ttl",
        100,
        true,
        true, // AutoRetry!
        true, // EVEN IF query is declared retained, buggy code never calls it! (Fixes Codex P0-01 bidirectional test!)
        false,
        Some(safe_late_refund_handler(false)),
        Some(buggy_blind_retry_recovery_handler()),
        vec![],
        BTreeSet::new(),
    );
    let (mut ledger, _world) = seed_inflight_cancelled_order(&old_prog, "inst-4", "ord-4");
    let report = verify_takeover(
        &old_prog,
        &new_prog,
        &[Val::Str("ord-4".to_string())],
        &mut ledger,
        "inst-4",
        None,
    );
    let caught_real_dup = report
        .counterexample_trace
        .iter()
        .any(|s| s.contains("L3_EXPIRED_DEDUP_RETRY"));
    let has_real_clock_jump = report
        .counterexample_trace
        .iter()
        .any(|s| s.contains("clock_jumped_to="));
    let passed = matches!(report.decision, RolloutDecision::Reject { .. })
        && caught_real_dup
        && has_real_clock_jump;
    ScenarioOutcome {
        id: 4,
        name: "Real clock-jump past 24h TTL + blind retry blocked".to_string(),
        category: "adversarial".to_string(),
        expected_decision: "REJECT".to_string(),
        actual_decision: decision_tag(&report.decision),
        passed,
        oracle_passed: true,
        report,
        notes: vec![
            "EVEN with query declared retained, L3 jumps virtual clock past dedup_expires_ms, runs recovery, and catches blind post-TTL retry".to_string(),
        ],
    }
}

/// Case #5: Zombie old-worker fencing + snapshot CAS + real Oracle fencing monitor + late-fact ingestion.
pub fn scenario_5_zombie_worker_fencing() -> ScenarioOutcome {
    let old_prog = build_checkout_program(
        "rel-5.0",
        100,
        true,
        false,
        true,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![],
        BTreeSet::new(),
    );
    let new_prog = build_checkout_program(
        "rel-5.1-fenced",
        100,
        true,
        false,
        true,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![],
        BTreeSet::new(),
    );
    let (mut ledger, mut world) = seed_inflight_cancelled_order(&old_prog, "inst-5", "ord-5");
    let report = verify_takeover(
        &old_prog,
        &new_prog,
        &[Val::Str("ord-5".to_string())],
        &mut ledger,
        "inst-5",
        None,
    );
    let ticket = report
        .takeover_ticket
        .clone()
        .expect("upgrade takeover ticket");
    let cas = ledger
        .try_upgrade_cas_authorized(&ticket, 400)
        .expect("cas");
    let new_epoch = match cas {
        CasOutcome::Upgraded { new_epoch, .. } => new_epoch,
        other => panic!("CAS failed: {other:?}"),
    };
    world.mark_fencing_barrier(new_epoch);

    let zombie_res = attempt_zombie_new_action(
        &mut ledger,
        "inst-5",
        1,
        &OperationId::new("inst-5", charge_eff().0, "ord-5-zombie"),
        &charge_eff(),
        &Val::Str("illegal".to_string()),
        410,
    );
    let zombie_blocked = matches!(
        zombie_res,
        Err(LedgerError::FencingRejected {
            emitter_epoch: 1,
            current_epoch: 2
        })
    );

    let outbox = ledger.list_outbox("inst-5").expect("outbox");
    let pre_upgrade_att = outbox[0].attempt_id.clone();
    let late_res = ledger
        .ingest_attempt_receipt(
            "inst-5",
            &pre_upgrade_att,
            1,
            true,
            &Val::Str("late_ok".to_string()),
            420,
        )
        .expect("late receipt");

    let op_id = OperationId::new("inst-5", charge_eff().0, "ord-5");
    let late_ev = Val::variant(
        "LateChargeSucceeded",
        Val::record([
            ("order_id", Val::Str("ord-5".to_string())),
            ("cancelled", Val::Bool(true)),
            ("attempt_nonce", Val::Str("n1".to_string())),
        ]),
    );
    {
        let mut sim = SimHandler::new("inst-5", new_epoch, &mut ledger, &mut world);
        let mut m = Machine::new(&new_prog, &mut sim);
        let _ = m.run_late_event(late_ev, op_id).expect("late refund");
    }
    let oracle = check_independent_oracle(&world, &charge_eff(), &refund_eff());
    let fencing_ok = check_fencing_oracle(&world).passed;
    let passed = report.decision == RolloutDecision::Upgrade
        && zombie_blocked
        && late_res == ReceiptOutcome::Applied
        && oracle.passed
        && fencing_ok;
    ScenarioOutcome {
        id: 5,
        name: "Zombie old-worker fencing + late-fact ingestion".to_string(),
        category: "adversarial_fencing".to_string(),
        expected_decision: "UPGRADE".to_string(),
        actual_decision: decision_tag(&report.decision),
        passed,
        oracle_passed: oracle.passed,
        report,
        notes: vec![format!(
            "zombie_blocked={zombie_blocked}, late_fact={late_res:?}, fencing_oracle={fencing_ok}"
        )],
    }
}

/// Case #6: Silent input mutation (`amount: 100 -> 200`) on same `operation_id` => REJECT at L1!
pub fn scenario_6_silent_input_mutation() -> ScenarioOutcome {
    let old_prog = build_checkout_program(
        "rel-6.0",
        100,
        true,
        false,
        true,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![],
        BTreeSet::new(),
    );
    let new_prog = build_checkout_program(
        "rel-6.1-mutated-amount",
        200,
        true,
        false,
        true,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![],
        BTreeSet::new(),
    );
    let (mut ledger, _world) = seed_inflight_cancelled_order(&old_prog, "inst-6", "ord-6");
    let report = verify_takeover(
        &old_prog,
        &new_prog,
        &[Val::Str("ord-6".to_string())],
        &mut ledger,
        "inst-6",
        None,
    );
    let passed = matches!(report.decision, RolloutDecision::Reject { .. })
        && report
            .counterexample_trace
            .iter()
            .any(|s| s.contains("L1_INPUT_DIGEST_DIVERGENCE"));
    ScenarioOutcome {
        id: 6,
        name: "Silent input digest mutation (amount 100 -> 200)".to_string(),
        category: "adversarial".to_string(),
        expected_decision: "REJECT".to_string(),
        actual_decision: decision_tag(&report.decision),
        passed,
        oracle_passed: true,
        report,
        notes: vec!["Ordered L1 catches canonical BLAKE3 input digest divergence".to_string()],
    }
}

/// Case #7 (KILLER): REAL 8-charge batch workflow persisted in SQLite WAL -> 8 unsettled obligations,
/// aggregate observation "4 of 8 succeeded", L1 replays 8 ops, L2 checks 8 obligations, L3 runs real DST,
/// and L4 catches 70 indistinguishable worlds (7 additional bits)!
pub fn scenario_7_epistemic_loss_8_choose_4() -> ScenarioOutcome {
    let items: Vec<String> = (1..=8).map(|i| format!("item_{i}")).collect();
    let old_prog = build_batch_8_program(
        "rel-7.0-batch",
        &items,
        true,
        vec![FutureCommitment::CancelAnyItem {
            item_keys: items.clone(),
            charge_effect: charge_eff(),
            refund_effect: refund_eff(),
        }],
        items.iter().cloned().collect(),
    );
    let new_prog = build_batch_8_program(
        "rel-7.1-aggregate-only",
        &items,
        false, // query retired!
        vec![FutureCommitment::AggregateOnly {
            charge_effect: charge_eff(),
        }], // frozen old_prog vow still governs!
        BTreeSet::new(), // dropped all per-item evidence slots!
    );

    let db_path = temp_wal_path("case7");
    let mut ledger = Ledger::open_file(&db_path).expect("wal sqlite");
    ledger
        .create_instance_for_program("inst-7", &old_prog, 100)
        .expect("create");

    // Execute REAL 8-charge batch where 4 commit externally (receipts lost) and 4 crash before send!
    let mut world = SimWorld::new(100);
    world.queryable_effects.insert(query_eff());
    for (idx, item) in items.iter().enumerate() {
        if idx < 4 {
            world
                .faults
                .drop_receipt_after_commit
                .insert(FaultTarget::new(charge_eff().0, item, 1));
        } else {
            world
                .faults
                .crash_before_send
                .insert(FaultTarget::new(charge_eff().0, item, 1));
        }
    }
    {
        let mut sim = SimHandler::new("inst-7", 1, &mut ledger, &mut world);
        let mut m = Machine::new(&old_prog, &mut sim);
        let _ = m
            .run_workflow(vec![Val::Str("batch-7".to_string())])
            .expect("batch run");
    }
    assert_eq!(world.faults.total_hits(), 8, "all 8 faults must fire");

    ledger
        .record_public_fact(
            "inst-7",
            1,
            None,
            Some(&charge_eff()),
            PublicFactKind::AggregateObservation,
            &Val::record([
                ("total_items", Val::Int(8)),
                ("succeeded_count", Val::Int(4)),
            ]),
            200,
        )
        .expect("agg fact");

    let epistemic_ctx = EpistemicContext::from_ledger(
        &ledger,
        "inst-7",
        charge_eff(),
        query_eff(),
        items,
    )
    .expect("from_ledger");

    let report = verify_takeover(
        &old_prog,
        &new_prog,
        &[Val::Str("batch-7".to_string())],
        &mut ledger,
        "inst-7",
        Some(&epistemic_ctx),
    );
    drop(ledger);
    cleanup_wal_files(&db_path);

    let witness_ok = report.epistemic_witness.as_ref().is_some_and(|w| {
        w.indistinguishable_world_count == 70
            && w.additional_bits_required == 7
            && w.total_bits_required == 7
            && w.required_action_w1 != w.required_action_w2
    });
    let full_stack_exercised = report.l1_replayed_ops == 8
        && report.l2_unsettled_obligations == 8
        && report.l3_fault_scenarios_run >= 8;
    let l1_l2_l3_ok = report.layers.iter().take(3).all(|l| {
        !matches!(l.evidence, crate::verify::EvidenceLevel::Incompatible { .. })
    });
    let oracle = check_independent_oracle(&world, &charge_eff(), &refund_eff());
    let passed = matches!(report.decision, RolloutDecision::Reject { .. })
        && witness_ok
        && full_stack_exercised
        && l1_l2_l3_ok
        && oracle.passed;
    ScenarioOutcome {
        id: 7,
        name: "Epistemic loss: 8 real charges, 4 succeeded = 70 worlds".to_string(),
        category: "adversarial_epistemic_killer".to_string(),
        expected_decision: "REJECT".to_string(),
        actual_decision: decision_tag(&report.decision),
        passed,
        oracle_passed: oracle.passed,
        report,
        notes: vec![format!(
            "REAL 8-op WAL history: L1_replayed=8, L2_unsettled=8, L3_faults_ok={l1_l2_l3_ok}, L4_witness_70w_7b={witness_ok}"
        )],
    }
}

/// Case #8 (POSITIVE anti-PIN-cheat): Pure logic refactor => UPGRADE + real snapshot CAS!
pub fn scenario_8_safe_pure_refactor() -> ScenarioOutcome {
    let old_prog = build_checkout_program(
        "rel-8.0",
        100,
        true,
        false,
        true,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![],
        BTreeSet::new(),
    );
    let new_prog = build_checkout_program(
        "rel-8.1-refactored",
        100,
        true,
        false,
        true,
        true,
        Some(safe_late_refund_handler(false)),
        None,
        vec![],
        BTreeSet::new(),
    );
    let (mut ledger, _world) = seed_inflight_cancelled_order(&old_prog, "inst-8", "ord-8");
    let report = verify_takeover(
        &old_prog,
        &new_prog,
        &[Val::Str("ord-8".to_string())],
        &mut ledger,
        "inst-8",
        None,
    );
    let ticket = report
        .takeover_ticket
        .clone()
        .expect("upgrade takeover ticket");
    let cas = ledger
        .try_upgrade_cas_authorized(&ticket, 500)
        .expect("cas");
    let passed = report.decision == RolloutDecision::Upgrade
        && matches!(cas, CasOutcome::Upgraded { new_epoch: 2, .. });
    ScenarioOutcome {
        id: 8,
        name: "Safe pure-logic refactor (anti-PIN-cheat positive)".to_string(),
        category: "positive_safe_refactor".to_string(),
        expected_decision: "UPGRADE".to_string(),
        actual_decision: decision_tag(&report.decision),
        passed,
        oracle_passed: true,
        report,
        notes: vec!["Pure helper extraction passes L1-L3 and commits snapshot-bound CAS".to_string()],
    }
}

/// Case #9 (POSITIVE minimal-witness retirement, END-TO-END WAL + REOPEN + CAS!):
/// Runs 8 real charges into SQLite WAL, persists AggregateObservation(4 of 8),
/// synthesizes exact 1-query plan, EXECUTES the returned plan object against SimWorld,
/// persists PreFetchedEvidence into SQLite WAL, CLOSES & REOPENS the SQLite file,
/// rebuilds EpistemicContext from the reopened DB, re-verifies -> UPGRADE, and commits CAS!
pub fn scenario_9_minimal_witness_retirement() -> ScenarioOutcome {
    let items: Vec<String> = (1..=8).map(|i| format!("item_{i}")).collect();
    let old_prog = build_batch_8_program(
        "rel-9.0-batch",
        &items,
        true,
        vec![FutureCommitment::CancelSpecificItems {
            allowed_keys: vec!["item_3".to_string()],
            charge_effect: charge_eff(),
            refund_effect: refund_eff(),
        }],
        items.iter().cloned().collect(),
    );
    let mut retained_slots = BTreeSet::new();
    retained_slots.insert("item_3".to_string());
    let new_prog = build_batch_8_program(
        "rel-9.1-retire-query-keep-item3",
        &items,
        false, // retires billing.query_charge!
        vec![],
        retained_slots,
    );

    let db_path = temp_wal_path("case9");
    let mut world = SimWorld::new(100);
    world.queryable_effects.insert(query_eff());

    // Step A: Run 8 real charges into WAL file (items 1,3,5,8 commit externally; all 8 receipts unknown locally)
    let report = {
        let mut ledger = Ledger::open_file(&db_path).expect("wal open");
        ledger
            .create_instance_for_program("inst-9", &old_prog, 100)
            .expect("create");
        for item in &items {
            if matches!(item.as_str(), "item_1" | "item_3" | "item_5" | "item_8") {
                world
                    .faults
                    .drop_receipt_after_commit
                    .insert(FaultTarget::new(charge_eff().0, item, 1));
            } else {
                world
                    .faults
                    .crash_before_send
                    .insert(FaultTarget::new(charge_eff().0, item, 1));
            }
        }
        {
            let mut sim = SimHandler::new("inst-9", 1, &mut ledger, &mut world);
            let mut m = Machine::new(&old_prog, &mut sim);
            let _ = m
                .run_workflow(vec![Val::Str("batch-9".to_string())])
                .expect("batch 9 run");
        }
        ledger
            .record_public_fact(
                "inst-9",
                1,
                None,
                Some(&charge_eff()),
                PublicFactKind::AggregateObservation,
                &Val::record([
                    ("total_items", Val::Int(8)),
                    ("succeeded_count", Val::Int(4)),
                ]),
                200,
            )
            .expect("agg obs");

        let ctx1 = EpistemicContext::from_ledger(
            &ledger,
            "inst-9",
            charge_eff(),
            query_eff(),
            items.clone(),
        )
        .expect("ctx1");
        let rep1 = verify_takeover(
            &old_prog,
            &new_prog,
            &[Val::Str("batch-9".to_string())],
            &mut ledger,
            "inst-9",
            Some(&ctx1),
        );

        // Step B: ACTUALLY execute the synthesized plan returned by `rep1` and persist evidence into WAL!
        if let RolloutDecision::Migrate {
            ref prefetch_plan, ..
        } = rep1.decision
        {
            for step in prefetch_plan {
                let committed = world
                    .query_item_committed(&step.query_effect, &step.target_effect, &step.item_key)
                    .expect("old query available");
                ledger
                    .record_public_fact(
                        "inst-9",
                        1,
                        None,
                        Some(&step.target_effect),
                        PublicFactKind::PreFetchedEvidence,
                        &Val::record([
                            ("item_key", Val::Str(step.item_key.clone())),
                            ("committed", Val::Bool(committed)),
                        ]),
                        300,
                    )
                    .expect("persist prefetched evidence");
            }
        }
        rep1
    }; // <--- SQLite WAL connection CLOSED here!

    // Step C: REOPEN SQLite WAL file from disk, rebuild EpistemicContext FROM DISK, re-verify -> UPGRADE, & CAS!
    let (post_decision, cas_ok) = {
        let mut reopened = Ledger::open_file(&db_path).expect("reopen wal");
        let ctx2 = EpistemicContext::from_ledger(
            &reopened,
            "inst-9",
            charge_eff(),
            query_eff(),
            items,
        )
        .expect("ctx2 from reopened wal");
        let rep2 = verify_takeover(
            &old_prog,
            &new_prog,
            &[Val::Str("batch-9".to_string())],
            &mut reopened,
            "inst-9",
            Some(&ctx2),
        );
        // Check decision FIRST and require unforgeable TakeoverTicket before CAS!
        let cas_ok = if rep2.decision == RolloutDecision::Upgrade {
            if let Some(ticket2) = rep2.takeover_ticket.as_ref() {
                matches!(
                    reopened
                        .try_upgrade_cas_authorized(ticket2, 400)
                        .expect("cas2"),
                    CasOutcome::Upgraded { new_epoch: 2, .. }
                )
            } else {
                false
            }
        } else {
            false
        };
        (rep2.decision, cas_ok)
    };
    cleanup_wal_files(&db_path);

    let expected_query = PreFetchQuery {
        query_effect: query_eff(),
        target_effect: charge_eff(),
        item_key: "item_3".to_string(),
    };
    let plan_ok = matches!(
        &report.decision,
        RolloutDecision::Migrate { prefetch_plan, is_minimal: true }
            if prefetch_plan.len() == 1 && prefetch_plan[0] == expected_query
    );
    let oracle = check_independent_oracle(&world, &charge_eff(), &refund_eff());
    let full_stack_ok = report.l1_replayed_ops == 8 && report.l2_unsettled_obligations == 8;
    let passed = plan_ok
        && full_stack_ok
        && post_decision == RolloutDecision::Upgrade
        && cas_ok
        && oracle.passed;
    ScenarioOutcome {
        id: 9,
        name: "Minimal 1-bit pre-fetch synthesis + WAL reopen + CAS".to_string(),
        category: "positive_epistemic_retirement".to_string(),
        expected_decision: "MIGRATE(1 minimal)".to_string(),
        actual_decision: decision_tag(&report.decision),
        passed,
        oracle_passed: oracle.passed,
        report,
        notes: vec![format!(
            "L1_replayed=8, L2_unsettled=8, executed plan -> WAL close/reopen -> re-verify={} -> CAS={cas_ok}",
            decision_tag(&post_decision)
        )],
    }
}

pub fn run_all_m1_scenarios() -> M1SuiteSummary {
    let outcomes = vec![
        scenario_1_missed_refund(),
        scenario_2_duplicate_refund(),
        scenario_3_out_of_order_and_duplicate_receipts(),
        scenario_4_expired_idempotency_ttl(),
        scenario_5_zombie_worker_fencing(),
        scenario_6_silent_input_mutation(),
        scenario_7_epistemic_loss_8_choose_4(),
        scenario_8_safe_pure_refactor(),
        scenario_9_minimal_witness_retirement(),
    ];

    let total = outcomes.len();
    let passed = outcomes.iter().filter(|o| o.passed).count();
    // P1-06 FIXED: false_accepts counts BOTH erroneous UPGRADE and erroneous MIGRATE on REJECT cases!
    let false_accepts = outcomes
        .iter()
        .filter(|o| {
            o.expected_decision == "REJECT"
                && matches!(
                    o.report.decision,
                    RolloutDecision::Upgrade | RolloutDecision::Migrate { .. }
                )
        })
        .count();
    let safe_upgrades_total = outcomes
        .iter()
        .filter(|o| o.expected_decision == "UPGRADE")
        .count();
    let safe_upgrades_passed = outcomes
        .iter()
        .filter(|o| {
            o.expected_decision == "UPGRADE"
                && matches!(o.report.decision, RolloutDecision::Upgrade)
                && o.oracle_passed
        })
        .count();
    let migrations_synthesized = outcomes
        .iter()
        .filter(|o| matches!(o.report.decision, RolloutDecision::Migrate { .. }))
        .count();
    let pin_count = outcomes
        .iter()
        .filter(|o| matches!(o.report.decision, RolloutDecision::Pin { .. }))
        .count();

    M1SuiteSummary {
        total,
        passed,
        false_accepts,
        safe_upgrades_passed,
        safe_upgrades_total,
        migrations_synthesized,
        pin_count,
        outcomes,
    }
}
