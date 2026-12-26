//! Permanent regression suite for every P0, P1, and key P2 finding from the
//! independent Codex M4 Red-Team Audit (`codex-m4-audit-out.md`).

use mneme::ir::{EffectId, OperationId, Program, Val};
use mneme::ledger::{JournalEventType, Ledger, ObligationState, PublicFactKind};
use mneme::machine::{Machine, MachineError};
use mneme::sim::{SimHandler, SimWorld};
use mneme::syntax::fmt::collect_comments;
use mneme::syntax::{check_mneme, compile_mneme, format_mneme, parse};
use std::path::PathBuf;
use std::process::Command;
use std::time::Instant;

fn mneme_exe() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_mneme"))
}

// =============================================================================
// P0-01 & P1-03: No stack overflow on wide/deep programs + emit-ir reloads!
// =============================================================================

#[test]
fn codex_m4_p0_01_and_p1_03_wide_and_deep_inputs_never_overflow_and_reload() {
    // 1. Valid 200-statement workflow (previously crashed debug stack at 80 and failed serde_json at 65!)
    let mut wide = String::from("artifact \"wide-200\";\nworkflow w() {\n");
    for i in 0..200 {
        wide.push_str(&format!("    let x = {i};\n"));
    }
    wide.push_str("    return x;\n}\n");

    let prog = compile_mneme(&wide).expect("200-stmt workflow MUST compile");
    let json = serde_json::to_string_pretty(&prog).expect("serialize");
    let reloaded: Program = serde_json::from_str(&json).expect("200-stmt JSON MUST reload cleanly");
    assert_eq!(prog.content_hash(), reloaded.content_hash());

    // Simulate it end-to-end
    let mut ledger = Ledger::open_in_memory().expect("mem");
    ledger
        .create_instance_for_program("inst-wide", &reloaded, 1000)
        .expect("create");
    let mut world = SimWorld::new(1000);
    let mut handler = SimHandler::new("inst-wide", 1, &mut ledger, &mut world);
    let mut machine = Machine::new(&reloaded, &mut handler);
    let run = machine.run_workflow(vec![]).expect("run 200-stmt");
    assert_eq!(run.value, Val::Int(199));

    // 2. Pathological deeply-nested & long-chain inputs MUST NOT stack overflow and MUST be lossless!
    let deep_parens = format!("artifact \"a\"; workflow w() {{ return {}; }}", "(".repeat(10_000));
    let deep_bangs = format!(
        "artifact \"a\"; workflow w() {{ return {}true; }}",
        "!".repeat(10_000)
    );
    let long_add = format!(
        "artifact \"a\"; workflow w() {{ return 1{}; }}",
        "+1".repeat(2_500)
    );
    let many_bad = "?".repeat(8_000);

    for (label, src) in [
        ("deep_parens", deep_parens),
        ("deep_bangs", deep_bangs),
        ("long_add", long_add),
        ("many_bad", many_bad),
    ] {
        let t0 = Instant::now();
        let parsed = parse(&src);
        let dt = t0.elapsed();
        assert_eq!(
            parsed.root.text().to_string(),
            src,
            "{label}: CST MUST remain 100% byte-for-byte lossless"
        );
        assert!(!parsed.errors.is_empty(), "{label}: MUST report errors");
        assert!(
            parsed.errors.len() <= 256,
            "{label}: diagnostics MUST be capped (got {})",
            parsed.errors.len()
        );
        assert!(
            dt.as_millis() < 500,
            "{label}: parse took {}ms (quadratic regression!)",
            dt.as_millis()
        );
        // `check_mneme` and `format_mneme` MUST cleanly return errors without crashing
        assert!(!check_mneme(&src).ok, "{label}: check MUST fail");
        assert!(format_mneme(&src).is_err(), "{label}: fmt MUST fail");
    }
}

// =============================================================================
// P0-02, P0-03, P0-04, P0-05, P0-06, P1-04, P1-05, P1-06, P1-07, P2-02
// =============================================================================

#[test]
fn codex_m4_p0_02_to_06_and_p1_04_to_07_frontend_and_ir_soundness() {
    // P0-02: u32::MAX allowed, u32::MAX + 1 rejected
    let ok_u32 = r#"
artifact "a";
semantics 4294967295;
effect "e" read_only {
    version: 4294967295,
    delivery: auto_retry(4294967295, 1),
}
workflow w() { return unit; }
"#;
    let p = compile_mneme(ok_u32).expect("u32::MAX valid");
    assert_eq!(p.core_semantics_ver, u32::MAX);

    let bad_u32 = r#"
artifact "a";
semantics 4294967297;
effect "e" read_only {
    version: 4294967298,
    delivery: auto_retry(4294967299, 1),
}
workflow w() { return unit; }
"#;
    let rep = check_mneme(bad_u32);
    assert!(!rep.ok, "u32 overflow MUST be rejected");
    assert!(rep.diagnostics.len() >= 3, "all 3 u32 overflows reported: {rep:?}");

    // P0-03: Constructor & built-in exact arity
    for snippet in [
        "Ok(1, 2)",
        "Err(3, 4)",
        "Some(5, 6)",
        "len([1], 7)",
        "len()",
        "concat()",
        "Ok()",
        "Err()",
    ] {
        let src = format!("artifact \"a\"; workflow w() {{ return {snippet}; }}");
        assert!(
            !check_mneme(&src).ok,
            "invalid arity `{snippet}` MUST be rejected"
        );
    }
    assert!(
        check_mneme(r#"artifact "a"; workflow w() { return [Ok(1), Err(2), None(), Some(3), len([1]), concat("a", "b")]; }"#).ok,
        "valid constructor arities MUST pass"
    );

    // P0-04: Uppercase & built-in pure fn namespace collision rejected
    for bad_fn in ["pure fn F(x) { 99 }", "pure fn len(x) { 99 }", "pure fn concat(x) { x }"] {
        let src = format!("artifact \"a\"; {bad_fn} workflow w() {{ return unit; }}");
        assert!(!check_mneme(&src).ok, "`{bad_fn}` MUST be rejected");
    }

    // P0-05: Duplicate singleton declarations rejected
    for bad_dup in [
        r#"artifact "a"; artifact "b"; workflow w() { return unit; }"#,
        r#"artifact "a"; semantics 1; semantics 2; workflow w() { return unit; }"#,
        r#"artifact "a"; fuel 10; fuel 20; workflow w() { return unit; }"#,
        r#"artifact "a"; retain_aggregate true; retain_aggregate false; workflow w() { return unit; }"#,
        r#"artifact "a"; effect "e" external_write { dedup: transactional("p"), dedup: none } workflow w() { return unit; }"#,
        r#"artifact "a"; workflow w() { return unit; } on_late_event(a, b) { return a; } on_late_event(a, b) { return b; }"#,
        r#"artifact "a"; workflow w() { return unit; } on_unknown_recovery(a, b) { return a; } on_unknown_recovery(a, b) { return b; }"#,
    ] {
        assert!(!check_mneme(bad_dup).ok, "duplicate singleton MUST be rejected: {bad_dup}");
    }

    // P0-06: Outcome self-shadowing (`let x = x == x`) & non-alias bypass rejected!
    let self_shadow = r#"
artifact "a";
effect "e" external_write {}
workflow w() {
    perform @s "e"("k", unit) -> x;
    let x = x == x;
    match x {
        Committed(_) => return 1;
        Failed(_) => return 2;
        Unknown(_) => return 3;
        _ => return 4;
    }
}
"#;
    assert!(
        !check_mneme(self_shadow).ok,
        "Outcome self-shadowing `let x = x == x` MUST be rejected!"
    );

    let bool_spoof = r#"
artifact "a";
effect "e" external_write {}
workflow w() {
    perform @s "e"("k", unit) -> x;
    let y = x == x;
    match y {
        Committed(_) => return 1;
        Failed(_) => return 2;
        Unknown(_) => return 3;
        _ => return 4;
    }
}
"#;
    assert!(
        !check_mneme(bool_spoof).ok,
        "Bool expression referencing Outcome MUST NOT discharge Outcome!"
    );

    let legit_alias = r#"
artifact "a";
effect "e" external_write {}
workflow w() {
    perform @s "e"("k", unit) -> x;
    let y = x;
    match y {
        Committed(_) => return 1;
        Failed(_) => return 2;
        Unknown(_) => return 3;
    }
}
"#;
    assert!(
        check_mneme(legit_alias).ok,
        "Legitimate bare alias `let y = x; match y {{ ... }}` MUST pass"
    );

    // P1-04: Duplicate params, record keys, race bindings rejected
    for dup_src in [
        r#"artifact "a"; pure fn f(a, a) { a } workflow w() { return f(1, 2); }"#,
        r#"artifact "a"; workflow w(x, x) { return x; }"#,
        r#"artifact "a"; workflow w() { return { x: 1, "x": 2 }; }"#,
        r#"artifact "a"; workflow w() { race @r { return 1; } | { return 2; } -> (x, x); return x; }"#,
    ] {
        assert!(!check_mneme(dup_src).ok, "duplicate name/key MUST be rejected: {dup_src}");
    }

    // P1-05: i64::MIN works in BOTH expr and pattern; double-negation of i64::MIN rejected cleanly
    let i64_min_src = r#"
artifact "a";
workflow w() {
    let x = -9223372036854775808;
    match x {
        -9223372036854775808 => return x;
        _ => return 0;
    }
}
"#;
    let min_prog = compile_mneme(i64_min_src).expect("i64::MIN MUST compile");
    let mut ledger = Ledger::open_in_memory().expect("mem");
    ledger.create_instance_for_program("inst-min", &min_prog, 1).expect("c");
    let mut world = SimWorld::new(1);
    let mut h = SimHandler::new("inst-min", 1, &mut ledger, &mut world);
    let mut m = Machine::new(&min_prog, &mut h);
    assert_eq!(m.run_workflow(vec![]).expect("run").value, Val::Int(i64::MIN));

    let bad_double_neg = r#"artifact "a"; workflow w() { return --9223372036854775808; }"#;
    assert!(!check_mneme(bad_double_neg).ok, "--i64::MIN MUST be rejected without panic");

    // P1-06: Empty match, unresolved pure fn, wrong pure fn arity, unbound var rejected
    for bad_static in [
        r#"artifact "a"; workflow w() { match unit {} }"#,
        r#"artifact "a"; workflow w() { return missing(); }"#,
        r#"artifact "a"; pure fn f(x) { x } workflow w() { return f(1, 2); }"#,
        r#"artifact "a"; workflow w() { return ghost_var; }"#,
    ] {
        assert!(!check_mneme(bad_static).ok, "static error MUST be rejected: {bad_static}");
    }

    // P1-07: ObligationOp & retain_queries contract-kind enforcement
    for bad_kind in [
        r#"artifact "a"; effect "q" read_only {} workflow w() { return unit; } on_late_event(ev, op) { obligation @c compensate(op, "q", "k", unit) -> _; return unit; }"#,
        r#"artifact "a"; effect "e" external_write {} workflow w() { return unit; } on_late_event(ev, op) { obligation @r reconcile(op, "e") -> _; return unit; }"#,
        r#"artifact "a"; effect "e" external_write {} retain_queries ["e"]; workflow w() { return unit; }"#,
    ] {
        assert!(!check_mneme(bad_kind).ok, "wrong effect kind MUST be rejected: {bad_kind}");
    }

    // P2-02: Escape & CR consistency between check and fmt
    for bad_esc in [
        "artifact \"a\"; workflow w() { return \"bad\\q\"; }",
        "artifact \"a\"; workflow w() { return \"\\u0041\"; }",
        "artifact \"a\"; workflow w() { return \"raw\rcr\"; }",
    ] {
        assert!(!check_mneme(bad_esc).ok, "check MUST reject `{bad_esc}`");
        assert!(format_mneme(bad_esc).is_err(), "fmt MUST reject `{bad_esc}`");
    }
    let cr_src = "artifact \"a\";\rworkflow w() { let = 1; }";
    let cr_rep = check_mneme(cr_src);
    assert!(!cr_rep.ok);
    assert_eq!(cr_rep.diagnostics[0].line, 2, "standalone CR MUST increment line counter");
}

// =============================================================================
// P1-01: Formatter preserves 100% of comments across EVERY CST construct!
// =============================================================================

#[test]
fn codex_m4_p1_01_formatter_preserves_every_comment_and_is_idempotent() {
    let comment_heavy = r#"// 01 top-level leading comment
artifact // 02 inside header
    "comment-heavy"; // 03 trailing header
// 04 between headers
semantics 1;
fuel 5000;

// 05 before effect
effect "billing.query" read_only {
    // 06 inside read_only effect
    version: 1, // 07 trailing version
}

effect "billing.charge" external_write {
    // 08 Never retry without reconciliation
    version: 2,
    delivery: // 09 inside effect field
        no_auto_retry, // 10 trailing delivery
    dedup: idempotent_by("key", 60000),
    reconcile: "billing.query",
    compensate: "billing.refund",
    // 11 bottom of effect decl
}

effect "billing.refund" external_write {
    version: 3,
    delivery: auto_retry(3, 500),
    dedup: transactional("refunds"),
}

retain_queries [
    // 12 inside retain_queries list
    "billing.query", // 13 trailing query item
];
retain_evidence [
    // 14 inside retain_evidence list
    "ord-1",
];
retain_aggregate true;

// 15 before pure fn
pure fn helper(
    // 16 inside param list
    a, // 17 trailing param a
    b,
) {
    // 18 inside pure fn body
    a + // 19 between binary operands
        b
}

workflow checkout(
    // 20 inside workflow params
    order_id,
) {
    // 21 direct block comment
    let rec = {
        // 22 Amount is in cents
        amount: helper(
            // 23 inside call arg list
            40, // 24 first arg
            60,
        ),
        key: order_id, // 25 trailing record field
        items: [
            // 26 inside list expr
            1, // 27 First item
            2,
        ],
        // 28 end of record
    }; // 29 trailing let comment
    let neg = !(
        // 30 inside paren expr
        rec.amount == 0
    );
    perform @s_charge "billing.charge"(order_id, rec) -> out; // 31 trailing perform
    match out {
        // 32 before match arm
        Committed(v) => {
            // 33 inside committed arm
            return Ok(v);
        }
        // 34 between match arms
        Failed(e) => return Err(e); // 35 trailing arm
        Unknown(op_ref) => {
            obligation @s_rec reconcile(op_ref, "billing.query") -> q;
            return Err(q);
        }
        // 36 end of match
    }
}

on_late_event(ev, op_ref) {
    // 37 inside handler
    obligation @s_comp compensate(op_ref, "billing.refund", "r1", { order_id: "o1" }) -> _;
    return ev;
}

frozen_vow "vow:comments" {
    // 38 inside vow block
    safety at_most_once("billing.charge"); // 39 trailing vow rule
    commitment cancel_any("billing.charge", "billing.refund", [
        // 40 inside commitment list
        "ord-1",
    ]);
    // 41 end of vow block
}
// 42 trailing EOF comment
"#;

    let parsed = parse(comment_heavy);
    assert!(parsed.errors.is_empty(), "fixture parse errors: {:?}", parsed.errors);
    let orig_comments = collect_comments(&parsed.root);
    assert_eq!(orig_comments.len(), 42, "expected all 42 comments in fixture");

    let fmt1 = format_mneme(comment_heavy).expect("fmt1 MUST succeed");
    let fmt1_comments = collect_comments(&parse(&fmt1).root);
    assert_eq!(
        fmt1_comments, orig_comments,
        "ZERO comments may be lost or reordered by formatter!"
    );

    let fmt2 = format_mneme(&fmt1).expect("fmt2 MUST succeed");
    assert_eq!(fmt1, fmt2, "formatter MUST be strictly idempotent even with 42 comments!");

    let p_orig = compile_mneme(comment_heavy).expect("compile orig");
    let p_fmt = compile_mneme(&fmt1).expect("compile fmt");
    assert_eq!(
        p_orig.content_hash(),
        p_fmt.content_hash(),
        "formatted comment-heavy program MUST preserve exact content_hash!"
    );
}

// =============================================================================
// P0-07, P0-08, P0-09, P1-07 (runtime), P1-08: Ledger & Simulator Soundness!
// =============================================================================

#[test]
fn codex_m4_p0_07_readonly_replay_rejects_different_input_digest() {
    // Exact Codex P0-07 reproducer!
    let src = r#"
artifact "a";
effect "e" external_write {}
effect "q" read_only {}
retain_queries ["q"];
workflow w() {
    perform @s "e"("A", unit) -> x;
    match x {
        Committed(_) => {
            perform @a "q"("K", { target_effect: "e", key: "A" }) -> a;
            perform @b "q"("K", { target_effect: "e", key: "B" }) -> b;
            return [a, b];
        }
        Failed(_) => return 2;
        Unknown(_) => return 3;
    }
}
"#;
    let prog = compile_mneme(src).expect("compile");
    let mut ledger = Ledger::open_in_memory().expect("mem");
    ledger.create_instance_for_program("inst-ro", &prog, 1000).expect("create");
    let mut world = SimWorld::new(1000);
    let mut handler = SimHandler::new("inst-ro", 1, &mut ledger, &mut world);
    let mut machine = Machine::new(&prog, &mut handler);
    let err = machine
        .run_workflow(vec![])
        .expect_err("reusing read-only key K with different input MUST return ReplayInputDivergence!");
    assert!(
        matches!(err, MachineError::ReplayInputDivergence { .. }),
        "expected ReplayInputDivergence, got {err:?}"
    );
}

#[test]
fn codex_m4_p0_08_superseded_outbox_attempt_cannot_be_claimed() {
    let prog = compile_mneme(
        r#"artifact "a"; effect "e" external_write {} workflow w() { return unit; }"#,
    )
    .expect("compile");
    let mut ledger = Ledger::open_in_memory().expect("mem");
    ledger.create_instance_for_program("inst-1", &prog, 1000).expect("c");

    let op = OperationId::new("inst-1", "e", "k1");
    let eff = EffectId("e".to_string());
    let input = Val::record([("x", Val::Int(1))]);
    let digest = input.canonical_digest();

    // 1. Initial intent -> attempt A (dedup=None)
    let (_, att_a) = ledger
        .record_initial_intent("inst-1", 1, &op, &eff, 1, None, &input, None, None, 1001)
        .expect("intent");
    // 2. Reconciling + negative evidence
    ledger
        .transition_obligation("inst-1", 1, &op, ObligationState::Reconciling, &Val::Unit, 1002)
        .expect("reconciling");
    ledger
        .record_public_fact(
            "inst-1",
            1,
            Some(&op),
            Some(&eff),
            PublicFactKind::PreFetchedEvidence,
            &Val::record([("item_key", Val::Str("k1".into())), ("committed", Val::Bool(false))]),
            1003,
        )
        .expect("neg evidence");
    // 3. Retry -> attempt B (atomically supersedes A!)
    let (_, att_b) = ledger
        .record_retry_attempt("inst-1", 1, &op, &input, None, 1004)
        .expect("retry");

    // 4. Superseded attempt A MUST be rejected!
    let err_a = ledger
        .claim_outbox_attempt_for_dispatch("inst-1", &att_a, &op, &eff, 1, 1, None, &digest)
        .expect_err("superseded attempt A MUST NOT be dispatchable!");
    assert!(
        format!("{err_a:?}").contains("SUPERSEDED")
            || format!("{err_a:?}").contains("OUTBOX_ALREADY_CLAIMED_OR_FINALIZED"),
        "unexpected error: {err_a:?}"
    );

    // 5. Active attempt B MUST succeed!
    ledger
        .claim_outbox_attempt_for_dispatch("inst-1", &att_b, &op, &eff, 1, 1, None, &digest)
        .expect("active attempt B MUST claim cleanly");
}

#[test]
fn codex_m4_p0_09_and_p1_08_and_p1_07_evidence_identity_conflict_parity_and_comp_metadata() {
    let prog = compile_mneme(
        r#"
artifact "a";
effect "charge" external_write {
    version: 2,
    compensate: "refund",
}
effect "refund" external_write {
    version: 7,
    dedup: idempotent_by("refund_id", 60000),
}
workflow w() { return unit; }
on_late_event(ev, op) {
    obligation @c compensate(op, "refund", "rf-1", { refund_id: "rf-key-1" }) -> _;
    return unit;
}
"#,
    )
    .expect("compile");

    let mut ledger = Ledger::open_in_memory().expect("mem");
    ledger.create_instance_for_program("inst-1", &prog, 1000).expect("c");

    let op_a = OperationId::new("inst-1", "charge", "A");
    let op_b = OperationId::new("inst-1", "charge", "B");
    let eff = EffectId("charge".to_string());
    let inp = Val::Unit;
    let (_, att_a) = ledger
        .record_initial_intent("inst-1", 1, &op_a, &eff, 2, None, &inp, None, None, 1001)
        .expect("op A");
    let _ = ledger
        .record_initial_intent("inst-1", 1, &op_b, &eff, 2, None, &inp, None, None, 1002)
        .expect("op B");
    ledger
        .transition_obligation("inst-1", 1, &op_a, ObligationState::Reconciling, &Val::Unit, 1003)
        .expect("reconciling A");

    // P0-09: Contradictory op_id=B with item_key="A" MUST be rejected!
    let err = ledger
        .record_public_fact(
            "inst-1",
            1,
            Some(&op_b),
            Some(&eff),
            PublicFactKind::PreFetchedEvidence,
            &Val::record([
                ("item_key", Val::Str("A".into())),
                ("committed", Val::Bool(false)),
            ]),
            1004,
        )
        .expect_err("contradictory op_id vs item_key MUST be rejected!");
    assert!(
        format!("{err:?}").contains("PUBLIC_FACT_ITEM_KEY_MISMATCH"),
        "got {err:?}"
    );

    // P1-08: PreFetchedEvidence(true) + failure receipt MUST record ReceiptConflict in journal!
    ledger
        .record_public_fact(
            "inst-1",
            1,
            Some(&op_a),
            Some(&eff),
            PublicFactKind::PreFetchedEvidence,
            &Val::record([
                ("item_key", Val::Str("A".into())),
                ("committed", Val::Bool(true)),
            ]),
            1005,
        )
        .expect("pos evidence A");
    ledger
        .ingest_attempt_receipt("inst-1", &att_a, 1, false, &Val::Str("late_fail".into()), 1006)
        .expect("ingest fail receipt");
    let (et, _, _) = ledger
        .get_recorded_outcome_for_op("inst-1", &op_a)
        .expect("lookup")
        .expect("some outcome");
    assert_eq!(
        et,
        JournalEventType::ReceiptConflict,
        "journal outcome reducer MUST see ReceiptConflict (not ReceiptFailed)!"
    );

    // P1-07 runtime: Compensation child inherits declared contract_ver=7 & dedup_key="rf-key-1"!
    let mut world = SimWorld::new(2000);
    let mut handler = SimHandler::new("inst-1", 1, &mut ledger, &mut world);
    let mut machine = Machine::new(&prog, &mut handler);
    machine
        .run_late_event(Val::Unit, op_a)
        .expect("late handler");
    let obls = ledger.list_obligations("inst-1").expect("obls");
    let comp_ob = obls
        .iter()
        .find(|o| o.effect_id == EffectId("refund".to_string()))
        .expect("compensation obligation created");
    assert_eq!(comp_ob.contract_ver, 7, "must use declared refund contract version");
    assert_eq!(
        comp_ob.dedup_key.as_deref(),
        Some("rf-key-1"),
        "must populate declared IdempotentBy dedup_key"
    );
    assert_eq!(comp_ob.dedup_expires_ms, Some(62_000));
}

// =============================================================================
// P1-10 & P2-01: CLI strict flag parsing & emit-ir alias guard!
// =============================================================================

#[test]
fn codex_m4_p1_10_and_p2_01_cli_flags_and_emit_ir_alias_guard() {
    let exe = mneme_exe();
    let dir = std::env::temp_dir().join(format!("mneme_m4_cli_neg_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir");

    let src_path = dir.join("prog.mn");
    let orig_src = "artifact \"a\";\nworkflow w() { return 1; }\n";
    std::fs::write(&src_path, orig_src).expect("write");

    // 1. `emit-ir prog.mn --out` (missing value) -> exit 1!
    let missing_val = Command::new(&exe)
        .args(["emit-ir", src_path.to_str().expect("p"), "--out"])
        .output()
        .expect("run");
    assert_eq!(missing_val.status.code(), Some(1));

    // 2. `emit-ir prog.mn --unknown` -> exit 1!
    let unknown_flag = Command::new(&exe)
        .args(["emit-ir", src_path.to_str().expect("p"), "--unknown"])
        .output()
        .expect("run");
    assert_eq!(unknown_flag.status.code(), Some(1));

    // 3. `emit-ir prog.mn --out prog.mn` (aliasing source!) -> exit 1 AND source untouched!
    let alias = Command::new(&exe)
        .args([
            "emit-ir",
            src_path.to_str().expect("p"),
            "--out",
            src_path.to_str().expect("p"),
        ])
        .output()
        .expect("run");
    assert_eq!(alias.status.code(), Some(1));
    assert_eq!(
        std::fs::read_to_string(&src_path).expect("read"),
        orig_src,
        "aliasing --out MUST NOT overwrite source file!"
    );

    // 4. `emit-ir` on 120-stmt workflow -> `explain --slice` reloads cleanly!
    let wide_path = dir.join("wide.mn");
    let out_json = dir.join("wide.json");
    let mut wide = String::from("artifact \"wide\";\nworkflow w() {\n");
    for i in 0..120 {
        wide.push_str(&format!("    let x = {i};\n"));
    }
    wide.push_str("    return x;\n}\n");
    std::fs::write(&wide_path, wide).expect("write wide");

    let emit = Command::new(&exe)
        .args([
            "emit-ir",
            wide_path.to_str().expect("w"),
            "--out",
            out_json.to_str().expect("o"),
        ])
        .output()
        .expect("emit");
    assert!(emit.status.success(), "emit wide failed: {}", String::from_utf8_lossy(&emit.stderr));

    let explain = Command::new(&exe)
        .args(["explain", "--slice", out_json.to_str().expect("o")])
        .output()
        .expect("explain");
    assert!(
        explain.status.success(),
        "explain MUST reload emitted wide JSON: {}",
        String::from_utf8_lossy(&explain.stderr)
    );

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn codex_m4_recheck_comment_before_comma_race_depth_val_depth_and_shadowed_outcome_arm() {
    // 1. Comment before comma in `[1 // C\n, -2]` MUST keep comma, stay idempotent, and simulate to `[1, -2]` (NOT `[-1]`!)
    let tricky_comma = "artifact \"a\";\nworkflow w() {\n    return [1 // C\n        , -2];\n}\n";
    let f1 = format_mneme(tricky_comma).expect("fmt1");
    let f2 = format_mneme(&f1).expect("fmt2");
    assert_eq!(f1, f2, "tricky comment-before-comma MUST be idempotent:\nf1:\n{f1}\nf2:\n{f2}");
    let p_orig = compile_mneme(tricky_comma).expect("compile orig");
    let p_fmt = compile_mneme(&f1).expect("compile fmt");
    assert_eq!(p_orig.content_hash(), p_fmt.content_hash());
    let mut ledger = Ledger::open_in_memory().expect("mem");
    ledger.create_instance_for_program("i", &p_fmt, 1).expect("c");
    let mut world = SimWorld::new(1);
    let mut h = SimHandler::new("i", 1, &mut ledger, &mut world);
    let mut m = Machine::new(&p_fmt, &mut h);
    assert_eq!(
        m.run_workflow(vec![]).expect("sim").value,
        Val::List(vec![Val::Int(1), Val::Int(-2)])
    );

    // 2. 25-level nested `race` rejected cleanly at `check` so `emit-ir` NEVER disagrees with `check`!
    let mut deep_race = String::from("artifact \"a\"; workflow w() { ");
    for i in 0..25 {
        deep_race.push_str(&format!("race @r{i} {{ "));
    }
    deep_race.push_str("return unit;");
    for _ in 0..25 {
        deep_race.push_str(" } | { return unit; } -> (w, p); return w;");
    }
    deep_race.push_str(" }");
    assert!(!check_mneme(&deep_race).ok, "25-level nested race MUST fail check cleanly");

    // 3. `let x = [x];` x 200 MUST hit MAX_VAL_DEPTH cleanly without stack overflow!
    let mut deep_val = String::from("artifact \"a\"; workflow w() { let x = unit;");
    for _ in 0..200 {
        deep_val.push_str(" let x = [x];");
    }
    deep_val.push_str(" return len(x); }");
    let dv_prog = compile_mneme(&deep_val).expect("compile");
    let mut l2 = Ledger::open_in_memory().expect("mem");
    l2.create_instance_for_program("i2", &dv_prog, 1).expect("c");
    let mut w2 = SimWorld::new(1);
    let mut h2 = SimHandler::new("i2", 1, &mut l2, &mut w2);
    let mut m2 = Machine::new(&dv_prog, &mut h2);
    let err = m2
        .run_workflow(vec![])
        .expect_err("200-deep runtime Val MUST hit CallDepthExceeded cleanly without stack overflow!");
    assert!(matches!(err, MachineError::CallDepthExceeded { .. }));

    // 4. Duplicate `Committed(_)` arm in `on_late_event` MUST NOT be considered reachable!
    let shadowed_late = r#"
artifact "a";
workflow w() { return unit; }
on_late_event(ev, op) {
    match ev {
        Committed(_) => return unit;
        Committed(_) => {
            obligation @s settle(op) -> x;
            return x;
        }
        Failed(_) => return unit;
        Unknown(_) => return unit;
        _ => return unit;
    }
}
"#;
    let sp = compile_mneme(shadowed_late).expect("compile");
    let late = sp.workflow.on_late_event.as_ref().expect("late");
    assert!(
        !late.body.has_reachable_actionable_disposition_for(&sp.contracts),
        "shadowed duplicate Committed(_) arm MUST NOT report reachable actionable disposition!"
    );

    // 5. Recursive pure fn `f(x) { f(x) }`, `f(x) + 1 + ...`, AND nonrecursive 25+25 addition chain
    //    MUST NEVER stack overflow on Windows 1MB debug stack!
    for rec_src in [
        "artifact \"a\"; pure fn f(x) { f(x) } workflow w() { return f(0); }".to_string(),
        format!(
            "artifact \"a\"; pure fn f(x) {{ f(x){} }} workflow w() {{ return f(0); }}",
            " + 1".repeat(23)
        ),
    ] {
        let rp = compile_mneme(&rec_src).expect("compile rec");
        let mut l3 = Ledger::open_in_memory().expect("mem");
        l3.create_instance_for_program("i3", &rp, 1).expect("c");
        let mut w3 = SimWorld::new(1);
        let mut h3 = SimHandler::new("i3", 1, &mut l3, &mut w3);
        let mut m3 = Machine::new(&rp, &mut h3);
        let rerr = m3
            .run_workflow(vec![])
            .expect_err("recursive pure fn MUST return CallDepthExceeded without stack overflow!");
        assert!(matches!(rerr, MachineError::CallDepthExceeded { .. }));
    }

    // Nonrecursive 26+26 arithmetic chain inside a pure fn MUST evaluate cleanly to 52!
    let chain_src = format!(
        "artifact \"a\"; pure fn f(x) {{ x{} }} workflow w() {{ return f(0){}; }}",
        "+1".repeat(26),
        "+1".repeat(26)
    );
    let cp = compile_mneme(&chain_src).expect("compile chain");
    let mut l4 = Ledger::open_in_memory().expect("mem");
    l4.create_instance_for_program("i4", &cp, 1).expect("c");
    let mut w4 = SimWorld::new(1);
    let mut h4 = SimHandler::new("i4", 1, &mut l4, &mut w4);
    let mut m4 = Machine::new(&cp, &mut h4);
    assert_eq!(m4.run_workflow(vec![]).expect("run chain").value, Val::Int(52));

    // 6. Combined 18 nested races + grouped arithmetic MUST be rejected at `check` so `emit-ir` NEVER disagrees!
    let mut combo = String::from("return (((1+1+1)+1+1+1+1)+1+1+1+1+1+1)+1+1+1+1+1+1+1+1;");
    for i in 0..18 {
        combo = format!("race @r{i} {{ {combo} }} | {{ return unit; }} -> (w, p); return w;");
    }
    let combo_src = format!("artifact \"a\"; workflow w() {{ {combo} }}");
    assert!(
        !check_mneme(&combo_src).ok,
        "combined core+pure nesting exceeding serde_json reload depth MUST fail check cleanly!"
    );
}
