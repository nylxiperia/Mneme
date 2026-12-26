//! Wave 0 P0 correctness & consistency regression tests.

use mneme::blob::{BlobRef, BlobStore};
use mneme::ir::{EffectId, FutureCommitment, OperationId, Val};
use mneme::ledger::{Ledger, LedgerError};
use mneme::machine::Machine;
use mneme::scenarios::{
    build_checkout_program, charge_eff, query_eff, refund_eff, safe_late_refund_handler,
};
use mneme::sim::{FaultTarget, SimHandler, SimWorld};
use mneme::verify::{EpistemicContext, RolloutDecision, verify_takeover};
use std::collections::{BTreeMap, BTreeSet};
use std::process::Command;

#[test]
fn wave0_p0_blob_spill_and_pin_roundtrips_canonical_blob_ref() {
    let mut store = BlobStore::in_memory();
    let big = Val::Str("x".repeat(512));
    let (handle, bref_opt) = store
        .spill_and_pin_if_large(&big, 64, 120_000, "op-1")
        .expect("spill_and_pin");
    let bref = bref_opt.expect("must spill");
    let parsed = BlobRef::from_val(&handle).expect("canonical BlobRef::from_val must parse");
    assert_eq!(parsed, bref);
    assert_eq!(parsed.encoding, "application/json+mneme-val");
    assert_eq!(parsed.retention_ms, 120_000);

    // Backwards-compatibility with legacy `blob_blake3` handles
    let legacy = Val::record([
        ("blob_blake3", Val::Str(bref.blake3.clone())),
        ("len_bytes", Val::Int(bref.len_bytes as i64)),
        ("encoding", Val::Str("application/json".to_string())),
    ]);
    let legacy_parsed = BlobRef::from_val(&legacy).expect("legacy handle must still parse");
    assert_eq!(legacy_parsed.blake3, bref.blake3);
    assert_eq!(legacy_parsed.len_bytes, bref.len_bytes);

    // Reject negative integers
    let neg = Val::record([
        ("$blob_ref", Val::Bool(true)),
        ("blake3", Val::Str(bref.blake3)),
        ("len_bytes", Val::Int(-5)),
        ("encoding", Val::Str("application/json".to_string())),
        ("retention_ms", Val::Int(0)),
    ]);
    assert!(BlobRef::from_val(&neg).is_none());
}

#[test]
fn wave0_p0_l4_truncated_collision_with_prefetch_pins_instead_of_false_reject() {
    // 10 items -> 1024 candidate worlds; truncate budget to 64 worlds.
    // old_prog has query_eff; new_prog retires query_eff but retains evidence for "i1".
    // Commitment only allows cancelling "i1": prefetching "i1" WOULD resolve all worlds,
    // so truncated search must return PIN (cannot prove migration on sample, must NOT falsely REJECT!).
    let items: Vec<String> = (1..=10).map(|i| format!("i{i}")).collect();
    let old_p = build_checkout_program(
        "trunc-v1",
        100,
        true,
        false,
        true,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![FutureCommitment::CancelSpecificItems {
            allowed_keys: vec!["i1".to_string()],
            charge_effect: charge_eff(),
            refund_effect: refund_eff(),
        }],
        BTreeSet::new(),
    );
    let new_p_migratable = build_checkout_program(
        "trunc-v2-mig",
        100,
        true,
        false,
        false,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![FutureCommitment::CancelSpecificItems {
            allowed_keys: vec!["i1".to_string()],
            charge_effect: charge_eff(),
            refund_effect: refund_eff(),
        }],
        ["i1".to_string()].into_iter().collect(),
    );
    let mut ledger = Ledger::open_in_memory().expect("mem");
    ledger
        .create_instance_for_program("inst-trunc", &old_p, 0)
        .expect("create");
    let ctx = EpistemicContext {
        target_effect: charge_eff(),
        query_effect: query_eff(),
        item_keys: items.clone(),
        exact_committed_count: None,
        ledger_item_facts: BTreeMap::new(),
        max_exact_worlds: 64,
    };
    let rep = verify_takeover(
        &old_p,
        &new_p_migratable,
        &[Val::Str("ord".to_string())],
        &mut ledger,
        "inst-trunc",
        Some(&ctx),
    );
    assert!(
        matches!(rep.decision, RolloutDecision::Pin { .. }),
        "truncated L4 with viable prefetch must PIN, not falsely REJECT: {rep:?}"
    );

    // By contrast, when new_prog retains NO evidence keys at all, even full_obs collides on the
    // truncated sample -> sound proof of unresolvable collision -> REJECT!
    let new_p_unresolvable = build_checkout_program(
        "trunc-v2-bad",
        100,
        true,
        false,
        false,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![FutureCommitment::CancelSpecificItems {
            allowed_keys: vec!["i1".to_string()],
            charge_effect: charge_eff(),
            refund_effect: refund_eff(),
        }],
        BTreeSet::new(),
    );
    let rep_bad = verify_takeover(
        &old_p,
        &new_p_unresolvable,
        &[Val::Str("ord".to_string())],
        &mut ledger,
        "inst-trunc",
        Some(&ctx),
    );
    assert!(
        matches!(rep_bad.decision, RolloutDecision::Reject { .. }),
        "truncated L4 with unresolvable collision even after full_obs must still REJECT: {rep_bad:?}"
    );
}

#[test]
fn wave0_p0_chained_upgrade_l3_uses_attempt_original_fencing_epoch() {
    let v1 = build_checkout_program(
        "chain-v1",
        100,
        true,
        false,
        true,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        Vec::new(),
        BTreeSet::new(),
    );
    let v2 = build_checkout_program(
        "chain-v2",
        100,
        true,
        false,
        true,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        Vec::new(),
        BTreeSet::new(),
    );
    let v3 = build_checkout_program(
        "chain-v3",
        100,
        true,
        false,
        true,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        Vec::new(),
        BTreeSet::new(),
    );

    let mut ledger = Ledger::open_in_memory().expect("mem");
    ledger
        .create_instance_for_program("inst-chain", &v1, 0)
        .expect("create");
    // Execute v1 under receipt-loss fault so an authentic epoch-1 Unknown obligation is persisted
    let mut world = SimWorld::new(10);
    world.faults.drop_receipt_after_commit.insert(FaultTarget::new(
        charge_eff().0,
        "ord-chain",
        1,
    ));
    {
        let mut sim = SimHandler::new("inst-chain", 1, &mut ledger, &mut world);
        let mut m = Machine::new(&v1, &mut sim);
        m.run_workflow(vec![Val::Str("ord-chain".to_string())])
            .expect("v1 run");
    }

    // Upgrade v1 -> v2 (bumps fencing_epoch from 1 to 2 while obligation's outbox attempt stays epoch 1!)
    let rep12 = verify_takeover(
        &v1,
        &v2,
        &[Val::Str("ord-chain".to_string())],
        &mut ledger,
        "inst-chain",
        None,
    );
    assert_eq!(rep12.decision, RolloutDecision::Upgrade, "v1->v2: {rep12:?}");
    let ticket12 = rep12.takeover_ticket.expect("ticket12");
    ledger
        .try_upgrade_cas_authorized(&ticket12, 100)
        .expect("cas 1->2");

    // Now verify chained upgrade v2 -> v3! Previously L3 failed with L3_RECEIPT_ERROR: FencingRejected!
    let rep23 = verify_takeover(
        &v2,
        &v3,
        &[Val::Str("ord-chain".to_string())],
        &mut ledger,
        "inst-chain",
        None,
    );
    assert_eq!(
        rep23.decision,
        RolloutDecision::Upgrade,
        "chained v2->v3 upgrade with epoch-1 obligation must pass L3: {rep23:?}"
    );
}

#[test]
fn wave0_p0_sqlite_i64_overflow_guard_prevents_negative_expiry_wraparound() {
    let mut ledger = Ledger::open_in_memory().expect("mem");
    let p = build_checkout_program(
        "i64-v1",
        100,
        true,
        false,
        true,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        Vec::new(),
        BTreeSet::new(),
    );
    ledger
        .create_instance_for_program("inst-i64", &p, 0)
        .expect("create");
    let op = OperationId::new("inst-i64", charge_eff().0, "ord-1");
    let input = Val::record([("order_id", Val::Str("ord-1".to_string()))]);

    // dedup_expires_ms = u64::MAX must be rejected rather than stored as -1
    let err = ledger
        .record_initial_intent(
            "inst-i64",
            1,
            &op,
            &charge_eff(),
            1,
            None,
            &input,
            Some("dk"),
            Some(u64::MAX),
            10,
        )
        .expect_err("u64::MAX dedup_expires_ms must fail");
    assert!(
        matches!(err, LedgerError::IntegerOverflow(ref m) if m.contains("SQLITE_I64_OVERFLOW")),
        "expected IntegerOverflow SQLITE_I64_OVERFLOW, got {err:?}"
    );

    // Valid intent, then register_approval with u64::MAX must also fail
    ledger
        .record_initial_intent(
            "inst-i64",
            1,
            &op,
            &charge_eff(),
            1,
            None,
            &input,
            Some("dk"),
            Some(60_000),
            10,
        )
        .expect("valid intent");
    let app_err = ledger
        .register_approval_subscription("inst-i64", 1, "corr-1", &op.canonical_key(), u64::MAX)
        .expect_err("u64::MAX approval expires_ms must fail");
    assert!(
        matches!(app_err, LedgerError::IntegerOverflow(ref m) if m.contains("SQLITE_I64_OVERFLOW")),
        "expected IntegerOverflow SQLITE_I64_OVERFLOW, got {app_err:?}"
    );
}

#[test]
fn wave0_p0_cli_readonly_commands_never_create_missing_db_and_reject_partial_epistemic_flags() {
    let exe = env!("CARGO_BIN_EXE_mneme");
    let dir = std::env::temp_dir().join(format!("mneme_wave0_ro_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir");
    let missing_db = dir.join("does_not_exist.db");

    // 1. `blame` on missing DB must fail AND NOT create file
    let out = Command::new(exe)
        .args([
            "blame",
            "--ledger",
            missing_db.to_str().expect("p"),
            "--instance",
            "i1",
        ])
        .output()
        .expect("run blame");
    assert!(!out.status.success());
    assert!(
        !missing_db.exists(),
        "read-only `blame` MUST NOT create missing ledger file"
    );

    // 2. Partial `--target-effect` without `--query-effect` & `--items` must be rejected by CLI
    let out_partial = Command::new(exe)
        .args([
            "verify",
            "--old",
            "a.mn",
            "--new",
            "b.mn",
            "--ledger",
            missing_db.to_str().expect("p"),
            "--instance",
            "i1",
            "--target-effect",
            "billing.charge",
        ])
        .output()
        .expect("run verify partial");
    assert!(!out_partial.status.success());
    let stderr = String::from_utf8_lossy(&out_partial.stderr);
    assert!(
        stderr.contains("must be provided together"),
        "expected partial epistemic flag error, got: {stderr}"
    );
    assert!(!missing_db.exists());

    // 3. EpistemicContext::for_snapshot uses unified 65_536 budget
    let ctx = EpistemicContext::for_snapshot(
        EffectId("billing.charge".to_string()),
        EffectId("billing.query".to_string()),
        vec!["i1".to_string()],
    );
    assert_eq!(ctx.max_exact_worlds, 65_536);

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn wave1_val_layout_compact_and_dense_n32_symbolic_l4_succeeds() {
    // Verify boxed OperationId keeps Val compact (<= 32 bytes vs previous 80 bytes!)
    assert!(
        std::mem::size_of::<Val>() <= 32,
        "Val size regressed: {} bytes (expected <= 32)",
        std::mem::size_of::<Val>()
    );

    // Dense N=32, k=16 CancelAnyItem: previously blew MAX_CEGAR_ROUNDS=256 at N>=24!
    let items: Vec<String> = (1..=32).map(|i| format!("item_{i:02}")).collect();
    let old_p = build_checkout_program(
        "dense32-v1",
        100,
        true,
        false,
        true,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![FutureCommitment::CancelAnyItem {
            item_keys: items.clone(),
            charge_effect: charge_eff(),
            refund_effect: refund_eff(),
        }],
        BTreeSet::new(),
    );
    let new_p = build_checkout_program(
        "dense32-v2",
        100,
        true,
        false,
        false,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![FutureCommitment::CancelAnyItem {
            item_keys: items.clone(),
            charge_effect: charge_eff(),
            refund_effect: refund_eff(),
        }],
        items.iter().cloned().collect(),
    );
    let ctx = EpistemicContext {
        target_effect: charge_eff(),
        query_effect: query_eff(),
        item_keys: items,
        exact_committed_count: Some(16),
        ledger_item_facts: BTreeMap::new(),
        max_exact_worlds: 65_536,
    };
    let out = mneme::symbolic_l4::check_l4_symbolic(
        &old_p,
        &new_p,
        &old_p.frozen_vow.future_commitments,
        &ctx,
        false,
        true,
        mneme::symbolic_l4::DEFAULT_MAX_BDD_NODES,
    );
    match out {
        mneme::symbolic_l4::SymbolicL4Outcome::MigrateWithPreFetch {
            plan,
            is_minimal,
            worlds_checked_display,
        } => {
            assert_eq!(plan.len(), 31, "exact-k dense N=32 minimal prefetch is N-1=31");
            assert!(is_minimal);
            assert_eq!(worlds_checked_display, "601080390"); // C(32, 16) = 601,080,390
        }
        other => panic!("expected MigrateWithPreFetch(31, minimal), got {other:?}"),
    }
}

#[test]
fn codex_review_p0_01_hidden_persisted_fact_rejected_with_for_snapshot() {
    // Reproduces Codex P0-01: persisted PreFetchedEvidence(B=true) + AggregateObservation(0 of 1)
    // while caller calls EpistemicContext::for_snapshot(..., ["A"]) -> MUST REJECT (L4_HIDDEN_PERSISTED_FACT)!
    let p = build_checkout_program(
        "p01-v1",
        100,
        true,
        false,
        true,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![FutureCommitment::AggregateOnly {
            charge_effect: charge_eff(),
        }],
        BTreeSet::new(),
    );
    let q = build_checkout_program(
        "p01-v2",
        100,
        true,
        false,
        false,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![FutureCommitment::AggregateOnly {
            charge_effect: charge_eff(),
        }],
        BTreeSet::new(),
    );
    let mut ledger = Ledger::open_in_memory().expect("mem");
    ledger
        .create_instance_for_program("inst-p01", &p, 0)
        .expect("create");
    ledger
        .record_public_fact(
            "inst-p01",
            1,
            None,
            Some(&charge_eff()),
            mneme::ledger::PublicFactKind::AggregateObservation,
            &Val::record([("succeeded_count", Val::Int(0)), ("total_items", Val::Int(1))]),
            10,
        )
        .expect("agg");
    ledger
        .record_public_fact(
            "inst-p01",
            1,
            None,
            Some(&charge_eff()),
            mneme::ledger::PublicFactKind::PreFetchedEvidence,
            &Val::record([
                ("item_key", Val::Str("B".to_string())),
                ("committed", Val::Bool(true)),
            ]),
            20,
        )
        .expect("pf");

    let ctx = EpistemicContext::for_snapshot(charge_eff(), query_eff(), vec!["A".to_string()]);
    let rep = verify_takeover(&p, &q, &[Val::Str("x".to_string())], &mut ledger, "inst-p01", Some(&ctx));
    assert!(
        matches!(rep.decision, RolloutDecision::Reject { ref violations } if violations.iter().any(|v| v.contains("L4_HIDDEN_PERSISTED_FACT"))),
        "hidden persisted fact outside item_keys must REJECT, got: {rep:?}"
    );
}

#[test]
fn codex_review_p0_02_receipt_committed_payload_item_key_cannot_bypass_monotonic_retry_guard() {
    // Reproduces Codex P0-02: ReceiptCommitted with arbitrary payload `{item_key: "B"}` on op A,
    // followed by contradicting failed receipt (-> Conflict) + PreFetchedEvidence(A=false),
    // MUST STILL block blind retry on op A (monotonic ever_positive=true)!
    let p = build_checkout_program(
        "p02-v1",
        100,
        true,
        false,
        true,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        Vec::new(),
        BTreeSet::new(),
    );
    let mut ledger = Ledger::open_in_memory().expect("mem");
    ledger
        .create_instance_for_program("inst-p02", &p, 0)
        .expect("create");
    let op = OperationId::new("inst-p02", charge_eff().0, "A");
    let input = Val::record([("order_id", Val::Str("A".to_string()))]);
    let (_, att) = ledger
        .record_initial_intent("inst-p02", 1, &op, &charge_eff(), 1, None, &input, None, None, 10)
        .expect("intent");
    ledger
        .ingest_attempt_receipt(
            "inst-p02",
            &att,
            1,
            true,
            &Val::record([("item_key", Val::Str("B".to_string()))]),
            20,
        )
        .expect("committed receipt");
    ledger
        .ingest_attempt_receipt(
            "inst-p02",
            &att,
            1,
            false,
            &Val::Str("contradicting_fail".to_string()),
            30,
        )
        .expect("conflict receipt");
    ledger
        .record_public_fact(
            "inst-p02",
            1,
            Some(&op),
            Some(&charge_eff()),
            mneme::ledger::PublicFactKind::PreFetchedEvidence,
            &Val::record([
                ("item_key", Val::Str("A".to_string())),
                ("committed", Val::Bool(false)),
            ]),
            40,
        )
        .expect("pf false");

    let retry_err = ledger
        .record_retry_attempt("inst-p02", 1, &op, &input, None, 50)
        .expect_err("retry MUST be rejected because ReceiptCommitted is monotonic positive evidence!");
    assert!(
        matches!(retry_err, LedgerError::InvalidTransition(_)),
        "expected InvalidTransition blocking retry after ReceiptCommitted, got: {retry_err:?}"
    );
}

#[test]
fn codex_review_p1_02_sqlite_integer_overflow_guards() {
    let mut ledger = Ledger::open_in_memory().expect("mem");
    // 1. create_instance timestamp > i64::MAX -> IntegerOverflow
    let err = ledger
        .create_instance("inst-ovf", &mneme::ir::ArtifactId("v1".to_string()), u64::MAX)
        .expect_err("u64::MAX timestamp in create_instance must fail");
    assert!(
        matches!(err, LedgerError::IntegerOverflow(ref m) if m.contains("SQLITE_I64_OVERFLOW")),
        "expected IntegerOverflow, got {err:?}"
    );

    // 2. record_public_fact / append_event_tx timestamp > i64::MAX -> IntegerOverflow
    ledger
        .create_instance("inst-ovf-2", &mneme::ir::ArtifactId("v1".to_string()), 10)
        .expect("create");
    let op = OperationId::new("inst-ovf-2", "billing.charge", "A");
    let err2 = ledger
        .record_public_fact(
            "inst-ovf-2",
            1,
            Some(&op),
            Some(&charge_eff()),
            mneme::ledger::PublicFactKind::PreFetchedEvidence,
            &Val::record([
                ("item_key", Val::Str("A".to_string())),
                ("committed", Val::Bool(true)),
            ]),
            u64::MAX,
        )
        .expect_err("u64::MAX timestamp in append_event_tx must fail");
    assert!(
        matches!(err2, LedgerError::IntegerOverflow(ref m) if m.contains("SQLITE_I64_OVERFLOW")),
        "expected IntegerOverflow, got {err2:?}"
    );

    // 3. dedup_expires_ms > i64::MAX -> IntegerOverflow
    let err3 = ledger
        .record_initial_intent(
            "inst-ovf-2",
            1,
            &op,
            &charge_eff(),
            1,
            None,
            &Val::record([("amount", Val::Int(10))]),
            Some("dk-ovf"),
            Some(u64::MAX),
            20,
        )
        .expect_err("u64::MAX dedup_expires_ms must fail");
    assert!(
        matches!(err3, LedgerError::IntegerOverflow(ref m) if m.contains("SQLITE_I64_OVERFLOW")),
        "expected IntegerOverflow, got {err3:?}"
    );
}

#[test]
fn codex_review_p1_06_and_p2_01_lsp_lifecycle_guards() {
    use lsp_server::{Connection, Message, Notification, Request, RequestId};
    use serde_json::json;

    let (client, server) = Connection::memory();
    let handle = std::thread::spawn(move || mneme::lsp::serve_connection(&server));

    // Initialize handshake
    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(1),
            method: "initialize".to_string(),
            params: json!({ "capabilities": {} }),
        }))
        .expect("send init");
    let _ = client.receiver.recv().expect("init resp");
    client
        .sender
        .send(Message::Notification(Notification {
            method: "initialized".to_string(),
            params: json!({}),
        }))
        .expect("send initialized");

    let uri = "file:///lifecycle_guard.mn";
    let v1 = "artifact \"v1\";\nsemantics 1;\nfuel 100;\nworkflow w() { return 1; }\n";
    let v2 = "artifact \"v2\";\nsemantics 1;\nfuel 100;\nworkflow w() { return 2; }\n";

    // didOpen v1
    client
        .sender
        .send(Message::Notification(Notification {
            method: "textDocument/didOpen".to_string(),
            params: json!({
                "textDocument": { "uri": uri, "languageId": "mneme", "version": 1, "text": v1 }
            }),
        }))
        .expect("didOpen");
    let _ = client.receiver.recv().expect("diag1");

    // didChange v2
    client
        .sender
        .send(Message::Notification(Notification {
            method: "textDocument/didChange".to_string(),
            params: json!({
                "textDocument": { "uri": uri, "version": 2 },
                "contentChanges": [{ "text": v2 }]
            }),
        }))
        .expect("didChange v2");
    let _ = client.receiver.recv().expect("diag2");

    // Unversioned didSave carrying STALE v1 text MUST NOT roll back v2!
    client
        .sender
        .send(Message::Notification(Notification {
            method: "textDocument/didSave".to_string(),
            params: json!({ "textDocument": { "uri": uri }, "text": v1 }),
        }))
        .expect("didSave stale v1");
    let _ = client.receiver.recv().expect("diagSave");

    // Verify formatting still sees v2 (NOT rolled back to v1)
    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(2),
            method: "textDocument/formatting".to_string(),
            params: json!({ "textDocument": { "uri": uri }, "options": { "tabSize": 4, "insertSpaces": true } }),
        }))
        .expect("fmt1");
    let fmt1 = loop {
        if let Message::Response(r) = client.receiver.recv().expect("r")
            && r.id == RequestId::from(2)
        {
            break r;
        }
    };
    let fmt1_text = fmt1.response_result.expect("fmt1 res")[0]["newText"]
        .as_str()
        .expect("text")
        .to_string();
    assert!(
        fmt1_text.contains("artifact \"v2\""),
        "didSave must not roll back versioned didChange v2; got:\n{fmt1_text}"
    );

    // didClose
    client
        .sender
        .send(Message::Notification(Notification {
            method: "textDocument/didClose".to_string(),
            params: json!({ "textDocument": { "uri": uri } }),
        }))
        .expect("didClose");
    let _ = client.receiver.recv().expect("diagClose");

    // didSave after didClose MUST NOT resurrect closed doc
    client
        .sender
        .send(Message::Notification(Notification {
            method: "textDocument/didSave".to_string(),
            params: json!({ "textDocument": { "uri": uri }, "text": v2 }),
        }))
        .expect("didSave closed");

    // didChange after didClose MUST NOT resurrect closed doc (P2-01!)
    client
        .sender
        .send(Message::Notification(Notification {
            method: "textDocument/didChange".to_string(),
            params: json!({
                "textDocument": { "uri": uri, "version": 3 },
                "contentChanges": [{ "text": v2 }]
            }),
        }))
        .expect("didChange closed");

    // Formatting on closed doc must return null (not resurrected!)
    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(3),
            method: "textDocument/formatting".to_string(),
            params: json!({ "textDocument": { "uri": uri }, "options": { "tabSize": 4, "insertSpaces": true } }),
        }))
        .expect("fmt2");
    let fmt2 = loop {
        if let Message::Response(r) = client.receiver.recv().expect("r2")
            && r.id == RequestId::from(3)
        {
            break r;
        }
    };
    assert_eq!(
        fmt2.response_result.expect("fmt2 ok"),
        serde_json::Value::Null,
        "closed doc must not be resurrected by didSave or didChange"
    );

    // Clean shutdown
    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(4),
            method: "shutdown".to_string(),
            params: serde_json::Value::Null,
        }))
        .expect("shutdown");
    let _ = client.receiver.recv().expect("shutdown resp");
    client
        .sender
        .send(Message::Notification(Notification {
            method: "exit".to_string(),
            params: serde_json::Value::Null,
        }))
        .expect("exit");
    handle.join().expect("join").expect("lsp clean exit");
}

#[test]
fn codex_review_round2_p1_01_mark_unknown_if_in_flight_contract() {
    let mut ledger = Ledger::open_in_memory().expect("mem");
    ledger
        .create_instance("inst-mu", &mneme::ir::ArtifactId("v1".to_string()), 10)
        .expect("create");
    let op = OperationId::new("inst-mu", "billing.charge", "ord-mu");
    let (_, att) = ledger
        .record_initial_intent(
            "inst-mu",
            1,
            &op,
            &charge_eff(),
            1,
            None,
            &Val::record([("amount", Val::Int(10))]),
            Some("dk-mu"),
            Some(5000),
            20,
        )
        .expect("intent");

    // IntegerOverflow MUST propagate (never swallowed as terminal no-op!)
    let ovf_err = ledger
        .mark_unknown_if_in_flight("inst-mu", 1, &op, &Val::Str("boom".to_string()), u64::MAX)
        .expect_err("u64::MAX timestamp must propagate IntegerOverflow");
    assert!(matches!(ovf_err, LedgerError::IntegerOverflow(_)));

    // Requested -> Unknown returns Ok(true)
    assert!(
        ledger
            .mark_unknown_if_in_flight("inst-mu", 1, &op, &Val::Str("timeout".to_string()), 30)
            .expect("mark unknown")
    );
    // Already Unknown -> returns Ok(false)
    assert!(
        !ledger
            .mark_unknown_if_in_flight("inst-mu", 1, &op, &Val::Str("again".to_string()), 35)
            .expect("already unknown")
    );
    // Committed terminal -> returns Ok(false)
    ledger
        .ingest_attempt_receipt("inst-mu", &att, 1, true, &Val::Bool(true), 40)
        .expect("commit");
    assert!(
        !ledger
            .mark_unknown_if_in_flight("inst-mu", 1, &op, &Val::Str("late".to_string()), 45)
            .expect("terminal")
    );
}

#[test]
fn codex_review_round2_p1_02_prefetched_fact_consumer_parity() {
    let mut ledger = Ledger::open_in_memory().expect("mem");
    ledger
        .create_instance("inst-pf", &mneme::ir::ArtifactId("v1".to_string()), 10)
        .expect("create");
    let op = OperationId::new("inst-pf", "billing.charge", "item-x");
    ledger
        .record_initial_intent(
            "inst-pf",
            1,
            &op,
            &charge_eff(),
            1,
            None,
            &Val::record([("amount", Val::Int(50))]),
            Some("dk-pf"),
            Some(5000),
            20,
        )
        .expect("intent");
    ledger
        .transition_obligation(
            "inst-pf",
            1,
            &op,
            mneme::ledger::ObligationState::Unknown,
            &Val::Str("crash".to_string()),
            25,
        )
        .expect("unknown");
    ledger
        .transition_obligation(
            "inst-pf",
            1,
            &op,
            mneme::ledger::ObligationState::Reconciling,
            &Val::Str("query".to_string()),
            30,
        )
        .expect("reconciling");

    // Incomplete PreFetchedEvidence (missing committed bool) is rejected at write time
    let bad = ledger.record_public_fact(
        "inst-pf",
        1,
        Some(&op),
        None,
        mneme::ledger::PublicFactKind::PreFetchedEvidence,
        &Val::record([("item_key", Val::Str("item-x".to_string()))]),
        35,
    );
    assert!(bad.is_err(), "PreFetchedEvidence without committed bool must fail");

    // Op-bound PreFetchedEvidence omitting explicit effect_id and payload.item_key is normalized
    // so BOTH L4 and reconciliation see the EXACT same fact!
    ledger
        .record_public_fact(
            "inst-pf",
            1,
            Some(&op),
            None,
            mneme::ledger::PublicFactKind::PreFetchedEvidence,
            &Val::record([("committed", Val::Bool(false))]),
            40,
        )
        .expect("op-bound normalized prefetched fact");

    // L4 reducer observes item-x = false
    let events = ledger.list_events("inst-pf").expect("events");
    let (facts, _, _) =
        mneme::ledger::persisted_epistemic_facts_with_total_from_events(&events, &charge_eff());
    assert_eq!(facts.get("item-x"), Some(&false));

    // Reconciliation consumer ALSO observes item-x = false (allowing Reconciling -> Failed)
    ledger
        .transition_obligation(
            "inst-pf",
            1,
            &op,
            mneme::ledger::ObligationState::Failed,
            &Val::Str("reconciled_negative".to_string()),
            45,
        )
        .expect("reconciliation must agree with L4 on normalized op-bound PreFetchedEvidence");
}

#[test]
fn codex_review_round2_p1_03_hitting_set_gt64_domain_guard() {
    use mneme::ir::FutureCommitment;
    use mneme::verify::{EpistemicContext, HittingSetOutcome, solve_minimal_prefetch_hitting_set};

    let items: Vec<String> = (0..70).map(|i| format!("item-{i}")).collect();
    let ctx = EpistemicContext {
        target_effect: charge_eff(),
        query_effect: query_eff(),
        item_keys: items.clone(),
        exact_committed_count: Some(1),
        ledger_item_facts: std::collections::BTreeMap::new(),
        max_exact_worlds: 65_536,
    };
    let commitments = vec![FutureCommitment::CancelAnyItem {
        charge_effect: charge_eff(),
        refund_effect: mneme::scenarios::refund_eff(),
        item_keys: items,
    }];
    // Even with small base_obs & candidates, ctx.item_keys.len() > 64 must return BudgetExceeded (no shift UB/panic!)
    let out = solve_minimal_prefetch_hitting_set(&[1u64, 2u64], &ctx, &commitments, &[0], &[1], true);
    assert_eq!(out, HittingSetOutcome::BudgetExceeded);
}
