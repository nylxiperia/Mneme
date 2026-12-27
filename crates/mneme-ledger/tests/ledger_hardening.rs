//! Integration & hardening tests for purified `mneme-ledger`.

use mneme_ledger::{
    BorrowOutcome, CasOutcome, EvidenceFinality, EvidenceRecord, ExternalFactStatus,
    HandoffTicket, Ledger, LedgerError, ObligationState, OperationId, PrincipalId,
    ProjectedEvidence, ReceiptOutcome, types::canonical_json_digest,
};
use serde_json::json;

#[test]
fn dual_layer_evidence_preserves_durable_exclusions_across_lease_expiry() {
    let mut db = Ledger::open_in_memory().expect("mem db");
    db.create_instance("inst-d2", &PrincipalId("agent-1".into()), 1_000)
        .expect("create");

    // Record a leased snapshot with durable exclusion `ResB` and directed expiry `[ResA, RelA]`:
    db.record_evidence(
        "inst-d2",
        1,
        EvidenceRecord {
            subject: "cluster-1".into(),
            attribute: "slot_state".into(),
            value: "ResA".into(),
            source: "query.slot".into(),
            observed_at_ms: 1_000,
            valid_until_ms: Some(5_000),
            finality: EvidenceFinality::SnapshotLeased,
            durable_exclusions: vec!["ResB".into()],
            expiry_targets: vec!["ResA".into(), "RelA".into()],
        },
        1_000,
    )
    .expect("record");

    // At t = 5_000 (closed interval `now <= valid_until`), collapsed to `ResA`:
    assert_eq!(
        db.project_evidence_at("inst-d2", "cluster-1", "slot_state", 5_000)
            .expect("proj"),
        Some(ProjectedEvidence::Collapsed {
            value: "ResA".into(),
            durable_exclusions: vec!["ResB".into()],
        })
    );

    // At t = 5_001 (expired!), drifts ONLY to `[ResA, RelA]` while PRESERVING `durable_exclusions: ["ResB"]`!
    assert_eq!(
        db.project_evidence_at("inst-d2", "cluster-1", "slot_state", 5_001)
            .expect("proj"),
        Some(ProjectedEvidence::Drifted {
            possible_values: vec!["ResA".into(), "RelA".into()],
            durable_exclusions: vec!["ResB".into()],
        })
    );

    // NonFinalDriftable NEVER collapses belief:
    db.record_evidence(
        "inst-d2",
        1,
        EvidenceRecord {
            subject: "cluster-1".into(),
            attribute: "inflight_attr".into(),
            value: "NotApplied".into(),
            source: "query.pay".into(),
            observed_at_ms: 1_000,
            valid_until_ms: Some(30_000),
            finality: EvidenceFinality::NonFinalDriftable,
            durable_exclusions: vec![],
            expiry_targets: vec![],
        },
        1_000,
    )
    .expect("record nonfinal");
    assert_eq!(
        db.project_evidence_at("inst-d2", "cluster-1", "inflight_attr", 1_500)
            .expect("proj"),
        Some(ProjectedEvidence::Unfinalized {
            observed_value: "NotApplied".into(),
            durable_exclusions: vec![],
        })
    );
}

#[test]
fn tier1_exclusive_borrowing_is_deadlock_free_crash_safe_and_fenced() {
    let mut db = Ledger::open_in_memory().expect("mem db");
    db.create_instance("tx-A", &PrincipalId("agent-A".into()), 100)
        .expect("tx-A");
    db.create_instance("tx-B", &PrincipalId("agent-B".into()), 100)
        .expect("tx-B");

    let op_a = OperationId::new("tx-A", "storage.write", "batch-1");
    let input = json!({ "key": "k1" });
    let (_seq, att_a) = db
        .record_initial_intent("tx-A", 1, &op_a, &input, Some("dedup-1"), Some(50_000), 100)
        .expect("intent");

    // tx-A requests resources in reversed order ["res-2", "res-1"] -> canonically sorted & acquired!
    let acq = db
        .acquire_resource_leases(
            "tx-A",
            1,
            &["res-2", "res-1"],
            Some(&op_a.canonical_key()),
            105,
        )
        .expect("acq A");
    assert_eq!(
        acq,
        BorrowOutcome::Acquired {
            leased_keys: vec!["res-1".into(), "res-2".into()]
        }
    );

    // tx-B contends on "res-1" -> cleanly rejected with ZERO partial lease leak on "res-3"!
    let cont = db
        .acquire_resource_leases("tx-B", 1, &["res-3", "res-1"], None, 110)
        .expect("acq B");
    assert_eq!(
        cont,
        BorrowOutcome::Contended {
            resource_key: "res-1".into(),
            held_by_instance: "tx-A".into(),
            held_by_epoch: 1,
        }
    );
    // Verify "res-3" was NOT leaked!
    assert_eq!(db.list_resource_leases().expect("list").len(), 2);

    // Crash-safe invariant: releasing while `op_a` is still InFlight MUST fail!
    assert!(matches!(
        db.release_resource_leases("tx-A", 1, &["res-1", "res-2"], 120),
        Err(LedgerError::InvalidTransition(_))
    ));

    // Claim + receipt + settle -> now release succeeds and tx-B can acquire!
    db.claim_outbox_attempt_for_dispatch(
        "tx-A",
        &att_a,
        &op_a,
        1,
        Some("dedup-1"),
        &canonical_json_digest(&input),
        122,
    )
    .expect("claim");
    assert_eq!(
        db.ingest_attempt_receipt("tx-A", &att_a, 1, true, &json!({"ok": true}), 125)
            .expect("receipt"),
        ReceiptOutcome::Applied
    );
    db.settle_obligation("tx-A", 1, &op_a, &json!({"settled": true}), 130)
        .expect("settle");
    assert_eq!(
        db.release_resource_leases("tx-A", 1, &["res-1", "res-2"], 135)
            .expect("release"),
        2
    );

    let acq_b = db
        .acquire_resource_leases("tx-B", 1, &["res-3", "res-1"], None, 140)
        .expect("acq B after release");
    assert!(matches!(acq_b, BorrowOutcome::Acquired { .. }));
}

#[test]
fn domain_agnostic_handoff_cas_fences_stale_epoch_and_detects_conflicts() {
    let mut db = Ledger::open_in_memory().expect("mem db");
    db.create_instance("inst-ho", &PrincipalId("old-agent".into()), 10)
        .expect("create");
    let snap = db.capture_handoff_snapshot("inst-ho").expect("snap");
    let ticket = HandoffTicket {
        snapshot: snap.clone(),
        to_principal: PrincipalId("new-agent".into()),
        evidence_projection_hash: "proj-hash-01".into(),
        assumptions: vec!["fenced_drain".into()],
    };

    // First handoff bumps epoch 1 -> 2:
    assert!(matches!(
        db.try_handoff_cas(&ticket, 20).expect("cas1"),
        CasOutcome::HandedOff { new_epoch: 2, .. }
    ));

    // Replaying the same ticket sees CasOutcome::Conflict!
    assert!(matches!(
        db.try_handoff_cas(&ticket, 25).expect("cas2"),
        CasOutcome::Conflict { actual_epoch: 2, .. }
    ));

    // Old epoch 1 is strictly fenced out from mutating obligations or recording evidence!
    let op = OperationId::new("inst-ho", "deploy.switch", "svc-1");
    assert!(matches!(
        db.record_initial_intent("inst-ho", 1, &op, &json!({}), None, None, 30),
        Err(LedgerError::FencingRejected {
            emitter_epoch: 1,
            current_epoch: 2
        })
    ));

    // New epoch 2 succeeds AND conflicting receipts escalate monotonically to Conflict!
    let (_seq, att) = db
        .record_initial_intent("inst-ho", 2, &op, &json!({"v": 2}), None, None, 35)
        .expect("epoch 2 intent");
    assert_eq!(
        db.ingest_attempt_receipt("inst-ho", &att, 2, true, &json!({"ok": true}), 40)
            .expect("r1"),
        ReceiptOutcome::Applied
    );
    assert_eq!(
        db.ingest_attempt_receipt("inst-ho", &att, 2, false, &json!({"err": "late"}), 45)
            .expect("r2 conflict"),
        ReceiptOutcome::ConflictEscalated
    );
    let obls = db.list_obligations("inst-ho").expect("obls");
    assert_eq!(obls[0].state, ObligationState::Reconciling);
    assert_eq!(obls[0].external_status, ExternalFactStatus::Conflict);
}

#[test]
fn file_wal_and_zero_mutation_read_only_snapshot() {
    let dir = std::env::temp_dir().join(format!("mneme-ledger-test-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir");
    let db_path = dir.join("test.sqlite");

    {
        let mut rw = Ledger::open_file(&db_path).expect("open file");
        rw.create_instance("inst-file", &PrincipalId("p1".into()), 100)
            .expect("create");
        rw.record_evidence(
            "inst-file",
            1,
            EvidenceRecord {
                subject: "s1".into(),
                attribute: "a1".into(),
                value: "v1".into(),
                source: "src".into(),
                observed_at_ms: 100,
                valid_until_ms: None,
                finality: EvidenceFinality::Terminal,
                durable_exclusions: vec![],
                expiry_targets: vec![],
            },
            100,
        )
        .expect("ev");
    }

    let ro = Ledger::open_existing_read_only(&db_path).expect("ro snap");
    assert_eq!(
        ro.project_evidence_at("inst-file", "s1", "a1", 999_999)
            .expect("proj"),
        Some(ProjectedEvidence::Collapsed {
            value: "v1".into(),
            durable_exclusions: vec![],
        })
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn audit_p0_p1_regressions_fencing_reentrancy_evidence_claim_and_ro() {
    let mut db = Ledger::open_in_memory().expect("mem db");
    db.create_instance("inst-aud", &PrincipalId("p1".into()), 10)
        .expect("create");
    let op = OperationId::new("inst-aud", "deploy.cutover", "svc-1");
    let input = json!({ "target": "blue" });
    let (_seq, att) = db
        .record_initial_intent("inst-aud", 1, &op, &input, Some("k1"), Some(50_000), 10)
        .expect("intent");

    // P1 #12: Cannot prematurely settle InFlight obligation!
    assert!(matches!(
        db.settle_obligation("inst-aud", 1, &op, &json!({}), 12),
        Err(LedgerError::InvalidTransition(_))
    ));

    // P1 #7: Re-entrant acquire cannot clear an unsettled obligation binding!
    let _ = db
        .acquire_resource_leases("inst-aud", 1, &["res-x"], Some(&op.canonical_key()), 13)
        .expect("acq");
    assert!(matches!(
        db.acquire_resource_leases("inst-aud", 1, &["res-x"], None, 14),
        Err(LedgerError::InvalidTransition(_))
    ));

    // P1 #8: Claiming outbox attempt invalidates pre-claim HandoffSnapshot!
    let pre_claim_snap = db.capture_handoff_snapshot("inst-aud").expect("snap");
    db.claim_outbox_attempt_for_dispatch(
        "inst-aud",
        &att,
        &op,
        1,
        Some("k1"),
        &canonical_json_digest(&input),
        15,
    )
    .expect("claim");
    let stale_ticket = HandoffTicket {
        snapshot: pre_claim_snap,
        to_principal: PrincipalId("p2".into()),
        evidence_projection_hash: "h".into(),
        assumptions: vec![],
    };
    assert!(matches!(
        db.try_handoff_cas(&stale_ticket, 16).expect("stale cas"),
        CasOutcome::Conflict { .. }
    ));

    // Fresh snapshot hands off epoch 1 -> 2:
    let fresh_snap = db.capture_handoff_snapshot("inst-aud").expect("snap2");
    let fresh_ticket = HandoffTicket {
        snapshot: fresh_snap,
        to_principal: PrincipalId("p2".into()),
        evidence_projection_hash: "h2".into(),
        assumptions: vec![],
    };
    assert!(matches!(
        db.try_handoff_cas(&fresh_ticket, 17).expect("fresh cas"),
        CasOutcome::HandedOff { new_epoch: 2, .. }
    ));

    // P0 #1: Fenced-out p1 (epoch 1) CANNOT inject receipts; active p2 (epoch 2) CAN ingest late epoch-1 receipt!
    assert!(matches!(
        db.ingest_attempt_receipt("inst-aud", &att, 1, true, &json!({}), 18),
        Err(LedgerError::FencingRejected {
            emitter_epoch: 1,
            current_epoch: 2
        })
    ));
    assert_eq!(
        db.ingest_attempt_receipt("inst-aud", &att, 2, true, &json!({"late": true}), 19)
            .expect("p2 late receipt"),
        ReceiptOutcome::Applied
    );
    db.settle_obligation("inst-aud", 2, &op, &json!({}), 20)
        .expect("settle after commit");

    // P1 #9: Terminal evidence cannot be overwritten or contradicted!
    db.record_evidence(
        "inst-aud",
        2,
        EvidenceRecord {
            subject: "s".into(),
            attribute: "a".into(),
            value: "Committed".into(),
            source: "src".into(),
            observed_at_ms: 20,
            valid_until_ms: None,
            finality: EvidenceFinality::Terminal,
            durable_exclusions: vec!["Failed".into()],
            expiry_targets: vec![],
        },
        20,
    )
    .expect("term ev");
    assert!(matches!(
        db.record_evidence(
            "inst-aud",
            2,
            EvidenceRecord {
                subject: "s".into(),
                attribute: "a".into(),
                value: "Failed".into(),
                source: "src".into(),
                observed_at_ms: 21,
                valid_until_ms: None,
                finality: EvidenceFinality::Terminal,
                durable_exclusions: vec![],
                expiry_targets: vec![],
            },
            21,
        ),
        Err(LedgerError::InvalidTransition(_))
    ));
}
