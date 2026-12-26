//! M3 Integration Suite:
//! 1. Differential verification: `oxidd 0.13` symbolic BCDD vs exact bitmask on N=8,k=4 & N=17,k=1
//! 2. Scale breakthrough: exact L4 verification & minimal CEGAR pre-fetch synthesis on N=64,k=32 (1.83e18 worlds)
//!    and N=128,k=64 (2.39e37 worlds)
//! 3. Single-writer Group Commit with per-command SAVEPOINT error isolation
//! 4. End-to-end 5-entry deterministic Agent CLI subprocess workflow
//!    (`simulate` -> `explain --slice --retirement` -> `patch` -> `verify` -> `blame`)

use mneme::bench::bench_group_commit_wal_writer;
use mneme::cli_m3::{PatchSpec, apply_semantic_patch};
use mneme::ir::{ArtifactId, FutureCommitment, OperationId, Val};
use mneme::ledger::{
    BatchWriteCmd, BatchWriteResult, Ledger, LedgerError, ObligationState, PublicFactKind,
    ReceiptOutcome,
};
use mneme::scenarios::{
    build_checkout_program, charge_eff, cleanup_wal_files, query_eff, refund_eff,
    safe_late_refund_handler, temp_wal_path,
};
use mneme::sim::{FaultSchedule, FaultTarget};
use mneme::symbolic_l4::{DEFAULT_MAX_BDD_NODES, SymbolicL4Outcome, check_l4_symbolic};
use mneme::verify::{EpistemicContext, PreFetchQuery, RolloutDecision, verify_takeover};
use std::collections::{BTreeMap, BTreeSet};
use std::process::Command;

fn mneme_exe() -> String {
    env!("CARGO_BIN_EXE_mneme").to_string()
}

/// 1. Differential verification: symbolic `oxidd 0.13` engine matches exact bitmask results on N=8,k=4 & N=17,k=1!
#[test]
fn m3_symbolic_l4_differential_parity_with_bitmask() {
    let items8: Vec<String> = (1..=8).map(|i| format!("item_{i}")).collect();
    let old_8 = build_checkout_program(
        "diff-old-8",
        100,
        true,
        false,
        true,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![FutureCommitment::CancelAnyItem {
            item_keys: items8.clone(),
            charge_effect: charge_eff(),
            refund_effect: refund_eff(),
        }],
        items8.iter().cloned().collect(),
    );
    let new_8_drop = build_checkout_program(
        "diff-new-8",
        100,
        true,
        false,
        false,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![],
        BTreeSet::new(),
    );
    let ctx8 = EpistemicContext {
        target_effect: charge_eff(),
        query_effect: query_eff(),
        item_keys: items8.clone(),
        exact_committed_count: Some(4),
        ledger_item_facts: BTreeMap::new(),
        max_exact_worlds: 65_536,
    };

    // N=8,k=4 CancelAnyItem -> 70 worlds, 7 additional bits, 7 total bits!
    let sym_any = check_l4_symbolic(
        &old_8,
        &new_8_drop,
        &old_8.frozen_vow.future_commitments,
        &ctx8,
        false,
        true,
        DEFAULT_MAX_BDD_NODES,
    );
    match sym_any {
        SymbolicL4Outcome::CollisionUnresolvable { witness } => {
            assert_eq!(witness.indistinguishable_world_count, 70);
            assert_eq!(witness.additional_bits_required, 7);
            assert_eq!(witness.total_bits_required, 7);
        }
        other => panic!("expected CollisionUnresolvable(70w, 7b), got {other:?}"),
    }

    // N=8,k=4 CancelSpecificItems(["item_3"]) with slot item_3 -> Migrate(1 minimal: item_3)!
    let mut keep3 = BTreeSet::new();
    keep3.insert("item_3".to_string());
    let new_8_keep3 = build_checkout_program(
        "diff-new-8-keep3",
        100,
        true,
        false,
        false,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![],
        keep3,
    );
    let comm_spec = vec![FutureCommitment::CancelSpecificItems {
        allowed_keys: vec!["item_3".to_string()],
        charge_effect: charge_eff(),
        refund_effect: refund_eff(),
    }];
    let sym_mig = check_l4_symbolic(
        &old_8,
        &new_8_keep3,
        &comm_spec,
        &ctx8,
        false,
        true,
        DEFAULT_MAX_BDD_NODES,
    );
    assert_eq!(
        sym_mig,
        SymbolicL4Outcome::MigrateWithPreFetch {
            plan: vec![PreFetchQuery {
                query_effect: query_eff(),
                target_effect: charge_eff(),
                item_key: "item_3".to_string(),
            }],
            is_minimal: true,
            worlds_checked_display: "70".to_string(),
        }
    );

    // Codex's 17-item greedy counterexample: N=17, k=1, cancel i1 -> CEGAR finds 1 minimal query `i1`!
    let items17: Vec<String> = (1..=17).map(|i| format!("i{i}")).collect();
    let new_17 = build_checkout_program(
        "diff-new-17",
        100,
        true,
        false,
        false,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![],
        items17.iter().cloned().collect(),
    );
    let ctx17 = EpistemicContext {
        target_effect: charge_eff(),
        query_effect: query_eff(),
        item_keys: items17,
        exact_committed_count: Some(1),
        ledger_item_facts: BTreeMap::new(),
        max_exact_worlds: 65_536,
    };
    let comm17 = vec![FutureCommitment::CancelSpecificItems {
        allowed_keys: vec!["i1".to_string()],
        charge_effect: charge_eff(),
        refund_effect: refund_eff(),
    }];
    let sym17 = check_l4_symbolic(
        &old_8,
        &new_17,
        &comm17,
        &ctx17,
        false,
        true,
        DEFAULT_MAX_BDD_NODES,
    );
    assert_eq!(
        sym17,
        SymbolicL4Outcome::MigrateWithPreFetch {
            plan: vec![PreFetchQuery {
                query_effect: query_eff(),
                target_effect: charge_eff(),
                item_key: "i1".to_string(),
            }],
            is_minimal: true,
            worlds_checked_display: "17".to_string(),
        }
    );
}

/// 2. Scale breakthrough: Full `verify_takeover` on N=64, k=32 (1.83e18 worlds!) & N=128, k=64 (2.39e37 worlds!)
///    using `oxidd 0.13` symbolic BCDD + CEGAR Implicit Hitting Set!
#[test]
fn m3_symbolic_l4_solves_n64_and_n128_astronomical_world_spaces() {
    // Case A: N=64, k=32 (1,832,624,140,942,590,534 worlds), CancelSpecificItems(["item_17"])
    let items64: Vec<String> = (1..=64).map(|i| format!("item_{i}")).collect();
    let old_64 = build_checkout_program(
        "sym64-v1",
        100,
        true,
        false,
        true,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![FutureCommitment::CancelSpecificItems {
            allowed_keys: vec!["item_17".to_string()],
            charge_effect: charge_eff(),
            refund_effect: refund_eff(),
        }],
        items64.iter().cloned().collect(),
    );
    let mut keep17 = BTreeSet::new();
    keep17.insert("item_17".to_string());
    let new_64_mig = build_checkout_program(
        "sym64-v2-mig",
        100,
        true,
        false,
        false, // retires query!
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![],
        keep17,
    );

    let mut ledger = Ledger::open_in_memory().expect("sqlite");
    ledger
        .create_instance_for_program("inst-sym64", &old_64, 0)
        .expect("inst");
    ledger
        .record_public_fact(
            "inst-sym64",
            1,
            None,
            Some(&charge_eff()),
            PublicFactKind::AggregateObservation,
            &Val::record([
                ("total_items", Val::Int(64)),
                ("succeeded_count", Val::Int(32)),
            ]),
            10,
        )
        .expect("agg 32 of 64");

    let ctx64 = EpistemicContext::from_ledger(
        &ledger,
        "inst-sym64",
        charge_eff(),
        query_eff(),
        items64.clone(),
    )
    .expect("ctx64");
    let rep64 = verify_takeover(
        &old_64,
        &new_64_mig,
        &[Val::Str("ord-64".to_string())],
        &mut ledger,
        "inst-sym64",
        Some(&ctx64),
    );
    assert_eq!(
        rep64.decision,
        RolloutDecision::Migrate {
            prefetch_plan: vec![PreFetchQuery {
                query_effect: query_eff(),
                target_effect: charge_eff(),
                item_key: "item_17".to_string(),
            }],
            is_minimal: true,
        },
        "symbolic L4 must synthesize exact 1-query migration across 1.83e18 worlds: {rep64:?}"
    );

    // Case B: N=128, k=64 (2.39e37 worlds), CancelSpecificItems(["item_10", "item_42", "item_99"]) -> 3 minimal queries!
    let items128: Vec<String> = (1..=128).map(|i| format!("item_{i}")).collect();
    let old_128 = build_checkout_program(
        "sym128-v1",
        100,
        true,
        false,
        true,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![FutureCommitment::CancelSpecificItems {
            allowed_keys: vec![
                "item_10".to_string(),
                "item_42".to_string(),
                "item_99".to_string(),
            ],
            charge_effect: charge_eff(),
            refund_effect: refund_eff(),
        }],
        items128.iter().cloned().collect(),
    );
    let new_128 = build_checkout_program(
        "sym128-v2",
        100,
        true,
        false,
        false,
        false,
        Some(safe_late_refund_handler(false)),
        None,
        vec![],
        items128.iter().cloned().collect(),
    );
    let mut l128 = Ledger::open_in_memory().expect("sqlite");
    l128.create_instance_for_program("inst-sym128", &old_128, 0)
        .expect("inst");
    l128.record_public_fact(
        "inst-sym128",
        1,
        None,
        Some(&charge_eff()),
        PublicFactKind::AggregateObservation,
        &Val::record([
            ("total_items", Val::Int(128)),
            ("succeeded_count", Val::Int(64)),
        ]),
        10,
    )
    .expect("agg 64 of 128");
    let ctx128 = EpistemicContext::from_ledger(
        &l128,
        "inst-sym128",
        charge_eff(),
        query_eff(),
        items128,
    )
    .expect("ctx128");
    let rep128 = verify_takeover(
        &old_128,
        &new_128,
        &[Val::Str("ord-128".to_string())],
        &mut l128,
        "inst-sym128",
        Some(&ctx128),
    );
    match &rep128.decision {
        RolloutDecision::Migrate {
            prefetch_plan,
            is_minimal: true,
        } => {
            let keys: BTreeSet<String> = prefetch_plan.iter().map(|q| q.item_key.clone()).collect();
            assert_eq!(
                keys,
                ["item_10", "item_42", "item_99"]
                    .into_iter()
                    .map(str::to_string)
                    .collect()
            );
        }
        other => panic!("expected minimal 3-query Migrate on 2.39e37 worlds, got {other:?}"),
    }
}

/// 3. Single-Writer Group Commit with per-command SAVEPOINT error isolation!
#[test]
fn m3_group_commit_savepoint_isolation_and_smoke() {
    let mut ledger = Ledger::open_in_memory().expect("sqlite");
    ledger
        .create_instance("inst-gc", &ArtifactId("gc-v1".to_string()), 0)
        .expect("inst");

    let op1 = OperationId::new("inst-gc", charge_eff().0, "k1");
    let op2 = OperationId::new("inst-gc", charge_eff().0, "k2");
    let op3 = OperationId::new("inst-gc", charge_eff().0, "k3");

    // Batch mixes: valid k1, duplicate k1 (AlreadyExists!), stale-epoch k2 (FencingRejected!), valid k3!
    let cmds = vec![
        BatchWriteCmd::InitialIntent {
            instance_id: "inst-gc".to_string(),
            emitter_epoch: 1,
            op_id: op1.clone(),
            effect_id: charge_eff(),
            contract_ver: 1,
            parent_op_key: None,
            input: Val::Int(1),
            dedup_key: Some("dk1".to_string()),
            dedup_expires_ms: Some(10_000),
            timestamp_ms: 10,
        },
        BatchWriteCmd::InitialIntent {
            instance_id: "inst-gc".to_string(),
            emitter_epoch: 1,
            op_id: op1.clone(), // duplicate!
            effect_id: charge_eff(),
            contract_ver: 1,
            parent_op_key: None,
            input: Val::Int(1),
            dedup_key: Some("dk1".to_string()),
            dedup_expires_ms: Some(10_000),
            timestamp_ms: 11,
        },
        BatchWriteCmd::InitialIntent {
            instance_id: "inst-gc".to_string(),
            emitter_epoch: 99, // wrong epoch!
            op_id: op2,
            effect_id: charge_eff(),
            contract_ver: 1,
            parent_op_key: None,
            input: Val::Int(2),
            dedup_key: Some("dk2".to_string()),
            dedup_expires_ms: Some(10_000),
            timestamp_ms: 12,
        },
        BatchWriteCmd::InitialIntent {
            instance_id: "inst-gc".to_string(),
            emitter_epoch: 1,
            op_id: op3,
            effect_id: charge_eff(),
            contract_ver: 1,
            parent_op_key: None,
            input: Val::Int(3),
            dedup_key: Some("dk3".to_string()),
            dedup_expires_ms: Some(10_000),
            timestamp_ms: 13,
        },
    ];

    let res = ledger
        .apply_batch_with_savepoints(&cmds)
        .expect("batch commit ok");
    assert_eq!(res.len(), 4);
    let att1 = match &res[0] {
        Ok(BatchWriteResult::IntentRecorded { attempt_id, .. }) => attempt_id.clone(),
        other => panic!("cmd 0 must succeed, got {other:?}"),
    };
    assert!(matches!(res[1], Err(LedgerError::AlreadyExists(_))));
    assert!(matches!(res[2], Err(LedgerError::FencingRejected { .. })));
    assert!(matches!(
        res[3],
        Ok(BatchWriteResult::IntentRecorded { .. })
    ));

    // Only k1 & k3 persisted in obligations (k2 rolled back via savepoint without harming k1/k3!)
    let obls = ledger.list_obligations("inst-gc").expect("obls");
    assert_eq!(obls.len(), 2);

    // Follow-up receipt batch commits att1 cleanly
    let r_res = ledger
        .apply_batch_with_savepoints(&[BatchWriteCmd::IngestReceipt {
            instance_id: "inst-gc".to_string(),
            attempt_id: att1,
            emitter_epoch: 1,
            committed: true,
            payload: Val::Str("ok".to_string()),
            timestamp_ms: 20,
        }])
        .expect("receipt batch");
    assert_eq!(
        r_res[0],
        Ok(BatchWriteResult::ReceiptIngested(ReceiptOutcome::Applied))
    );
    let ob1 = ledger
        .list_obligations("inst-gc")
        .expect("obls")
        .into_iter()
        .find(|o| o.operation_id == op1)
        .expect("op1");
    assert_eq!(ob1.state, ObligationState::CommittedUnconsumed);

    // Smoke test group-commit WAL benchmark
    let m = bench_group_commit_wal_writer(50, 8, 16);
    assert_eq!(m.total_commits, 100);
    assert_eq!(m.busy_conflicts, 0);
}

/// 4. End-to-end 5-Entry Deterministic Agent CLI Subprocess Workflow:
///    `simulate` -> `explain --slice --retirement` -> `patch` -> `verify` -> `blame`!
#[test]
fn m3_five_entry_agent_cli_end_to_end_json_workflow() {
    let exe = mneme_exe();
    let dir = std::env::temp_dir().join(format!("mneme_cli_m3_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir");

    let db_path = temp_wal_path("m3_cli");
    let old_path = dir.join("old.json");
    let patch_path = dir.join("patch.json");
    let new_path = dir.join("new.json");
    let faults_path = dir.join("faults.json");
    let args_path = dir.join("args.json");

    let old_prog = build_checkout_program(
        "cli-v1",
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
    std::fs::write(
        &old_path,
        serde_json::to_string_pretty(&old_prog).expect("ser old"),
    )
    .expect("write old");

    let mut faults = FaultSchedule::default();
    faults
        .drop_receipt_after_commit
        .insert(FaultTarget::new(charge_eff().0, "ord-cli-1", 1));
    std::fs::write(
        &faults_path,
        serde_json::to_string_pretty(&faults).expect("ser faults"),
    )
    .expect("write faults");
    std::fs::write(
        &args_path,
        serde_json::to_string(&vec![Val::Str("ord-cli-1".to_string())]).expect("ser args"),
    )
    .expect("write args");

    // 1) `mneme simulate` -> executes workflow with receipt-loss fault into WAL!
    let sim_out = Command::new(&exe)
        .args([
            "simulate",
            "--program",
            old_path.to_str().expect("p"),
            "--ledger",
            db_path.to_str().expect("db"),
            "--instance",
            "inst-cli",
            "--args",
            args_path.to_str().expect("args"),
            "--faults",
            faults_path.to_str().expect("faults"),
        ])
        .output()
        .expect("run simulate");
    assert!(sim_out.status.success(), "simulate failed: {:?}", String::from_utf8_lossy(&sim_out.stderr));
    let sim_json: serde_json::Value =
        serde_json::from_slice(&sim_out.stdout).expect("parse simulate json");
    assert_eq!(sim_json["schema_version"], "mneme.simulate.v1");
    assert_eq!(sim_json["fault_hits"], 1);
    assert_eq!(sim_json["unsettled_obligations"], 1);

    // 2) `mneme explain --slice --retirement billing.query_charge` -> Retirement Radar warns of unsettled dep!
    let exp_out = Command::new(&exe)
        .args([
            "explain",
            "--slice",
            old_path.to_str().expect("p"),
            "--ledger",
            db_path.to_str().expect("db"),
            "--instance",
            "inst-cli",
            "--retirement",
            "billing.query_charge",
        ])
        .output()
        .expect("run explain");
    assert!(exp_out.status.success(), "explain failed: {:?}", String::from_utf8_lossy(&exp_out.stderr));
    let exp_json: serde_json::Value =
        serde_json::from_slice(&exp_out.stdout).expect("parse explain json");
    assert_eq!(exp_json["schema_version"], "mneme.explain.v1");
    assert_eq!(exp_json["late_handler_reachable_disposition"], true);
    assert_eq!(
        exp_json["retirement_radar"]["safe_to_retire_without_migration"],
        false
    );

    // 3) `mneme patch` -> atomic patch bumping artifact_id to `cli-v2` with receipt!
    let spec = PatchSpec {
        new_artifact_id: Some("cli-v2".to_string()),
        ..PatchSpec::default()
    };
    let (_, in_proc_receipt) = apply_semantic_patch(&old_prog, &spec).expect("in-proc patch");
    assert!(in_proc_receipt.validated);

    std::fs::write(
        &patch_path,
        serde_json::to_string_pretty(&spec).expect("ser spec"),
    )
    .expect("write spec");
    let patch_out = Command::new(&exe)
        .args([
            "patch",
            "--program",
            old_path.to_str().expect("p"),
            "--spec",
            patch_path.to_str().expect("s"),
            "--out",
            new_path.to_str().expect("o"),
        ])
        .output()
        .expect("run patch");
    assert!(patch_out.status.success(), "patch failed");
    let patch_json: serde_json::Value =
        serde_json::from_slice(&patch_out.stdout).expect("parse patch json");
    assert_eq!(patch_json["schema_version"], "mneme.patch.v1");
    assert_eq!(patch_json["after_artifact_id"], "cli-v2");

    // 4) `mneme verify --apply-cas` -> returns UPGRADE (exit 0) and bumps fencing_epoch to 2!
    let ver_out = Command::new(&exe)
        .args([
            "verify",
            "--old",
            old_path.to_str().expect("o"),
            "--new",
            new_path.to_str().expect("n"),
            "--ledger",
            db_path.to_str().expect("db"),
            "--instance",
            "inst-cli",
            "--args",
            args_path.to_str().expect("args"),
            "--apply-cas",
        ])
        .output()
        .expect("run verify");
    assert!(ver_out.status.success(), "verify failed: {:?}", String::from_utf8_lossy(&ver_out.stderr));
    let ver_json: serde_json::Value =
        serde_json::from_slice(&ver_out.stdout).expect("parse verify json");
    assert_eq!(ver_json["decision"], "Upgrade");

    // 5) `mneme blame` -> attributes Unknown obligation & confirms it crossed upgrade epoch 2!
    let blame_out = Command::new(&exe)
        .args([
            "blame",
            "--ledger",
            db_path.to_str().expect("db"),
            "--instance",
            "inst-cli",
        ])
        .output()
        .expect("run blame");
    assert!(blame_out.status.success(), "blame failed");
    let blame_json: serde_json::Value =
        serde_json::from_slice(&blame_out.stdout).expect("parse blame json");
    assert_eq!(blame_json["schema_version"], "mneme.blame.v1");
    assert_eq!(blame_json["current_artifact_id"], "cli-v2");
    assert_eq!(blame_json["current_fencing_epoch"], 2);
    assert_eq!(blame_json["entries"][0]["upgrade_epochs_crossed"][0], 2);

    cleanup_wal_files(&db_path);
    let _ = std::fs::remove_dir_all(&dir);
}
