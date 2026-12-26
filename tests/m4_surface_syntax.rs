//! M4 `.mn` Surface Syntax Integration & Proptest Suite:
//! - Lossless `rowan 0.17` CST round-trip (100% byte preservation on arbitrary UTF-8 via proptest)
//! - Canonical idempotent `mneme fmt` preserving comments + semantic `content_hash` invariance
//! - Static Outcome-exhaustiveness & syntax diagnostics with exact `line:col` spans
//! - End-to-end CLI workflow directly on `.mn` source files:
//!   `mneme check` -> `mneme fmt` -> `mneme simulate` -> `mneme verify --apply-cas` (UPGRADE & REJECT) -> `mneme blame`

use mneme::ir::Val;
use mneme::scenarios::{charge_eff, cleanup_wal_files, temp_wal_path};
use mneme::sim::{FaultSchedule, FaultTarget};
use mneme::syntax::{check_mneme, compile_mneme, format_mneme, parse};
use proptest::prelude::*;
use std::process::Command;

fn mneme_exe() -> String {
    env!("CARGO_BIN_EXE_mneme").to_string()
}

const CHECKOUT_V1_MN: &str = r#"// Mneme Checkout Release v1
artifact "mn-checkout-v1";
semantics 1;
fuel 10000;

effect "billing.charge" external_write {
    version: 1,
    delivery: no_auto_retry,
    dedup: idempotent_by("idemp_key", 86400000),
    reconcile: "billing.query_charge",
    compensate: "billing.refund",
}

effect "billing.refund" external_write {
    version: 1,
    delivery: no_auto_retry,
    dedup: idempotent_by("idemp_key", 86400000),
}

effect "billing.query_charge" read_only {
    version: 1,
}

retain_queries ["billing.query_charge"];
retain_evidence ["ord-1"];
retain_aggregate true;

pure fn make_idemp(order_id) {
    concat("chg:", order_id)
}

workflow checkout(order_id) {
    // Compute idempotency key deterministically
    let key = make_idemp(order_id);
    perform @charge_site "billing.charge"(order_id, {
        order_id: order_id,
        amount: 100,
        idemp_key: key,
    }) -> out;
    match out {
        Committed(v) => return Ok(v);
        Failed(e) => return Err(e);
        Unknown(_op_ref) => return Err("unknown_pending");
    }
}

on_late_event(ev, op_ref) {
    match ev {
        LateChargeSucceeded(payload) => {
            if payload.cancelled {
                perform @refund_site "billing.refund"(payload.order_id, {
                    order_id: payload.order_id,
                    idemp_key: concat("ref:", payload.order_id),
                }) -> ref_out;
                match ref_out {
                    Committed(_) => {
                        obligation @settle_site settle(op_ref) -> _;
                        return unit;
                    }
                    Failed(_) => {
                        obligation @esc_ref escalate(op_ref, "refund-failed", "err") -> _;
                        return unit;
                    }
                    Unknown(_) => return Err("refund_unknown_retry");
                }
            } else {
                obligation @settle_ok settle(op_ref) -> _;
                return unit;
            }
        }
        _ => return unit;
    }
}

frozen_vow "vow:mn-checkout-v1" {
    safety at_most_once("billing.charge");
    safety no_unsettled_after_cancel("billing.charge", "billing.refund");
    safety refund_at_most_once("billing.refund");
    safety no_blind_retry_after_expiry("billing.charge");
}
"#;

const CHECKOUT_V2_SAFE_MN: &str = r#"// Safe pure-logic refactor v2 (preserves contracts & late refund)
artifact "mn-checkout-v2-safe";
semantics 1;
fuel 10000;

effect "billing.charge" external_write {
    version: 1,
    delivery: no_auto_retry,
    dedup: idempotent_by("idemp_key", 86400000),
    reconcile: "billing.query_charge",
    compensate: "billing.refund",
}

effect "billing.refund" external_write {
    version: 1,
    delivery: no_auto_retry,
    dedup: idempotent_by("idemp_key", 86400000),
}

effect "billing.query_charge" read_only {
    version: 1,
}

retain_queries ["billing.query_charge"];
retain_evidence ["ord-1"];
retain_aggregate true;

pure fn make_idemp(order_id) {
    concat("chg:", order_id)
}

pure fn base_amount() {
    50 + 50
}

workflow checkout(order_id) {
    let amt = base_amount();
    let key = make_idemp(order_id);
    perform @charge_site "billing.charge"(order_id, {
        order_id: order_id,
        amount: amt,
        idemp_key: key,
    }) -> out;
    match out {
        Committed(v) => return Ok(v);
        Failed(e) => return Err(e);
        Unknown(_op_ref) => return Err("unknown_pending");
    }
}

on_late_event(ev, op_ref) {
    match ev {
        LateChargeSucceeded(payload) => {
            if payload.cancelled {
                perform @refund_site "billing.refund"(payload.order_id, {
                    order_id: payload.order_id,
                    idemp_key: concat("ref:", payload.order_id),
                }) -> ref_out;
                match ref_out {
                    Committed(_) => {
                        obligation @settle_site settle(op_ref) -> _;
                        return unit;
                    }
                    Failed(_) => {
                        obligation @esc_ref escalate(op_ref, "refund-failed", "err") -> _;
                        return unit;
                    }
                    Unknown(_) => return Err("refund_unknown_retry");
                }
            } else {
                obligation @settle_ok settle(op_ref) -> _;
                return unit;
            }
        }
        _ => return unit;
    }
}

frozen_vow "vow:mn-checkout-v2" {
    safety at_most_once("billing.charge");
    safety no_unsettled_after_cancel("billing.charge", "billing.refund");
    safety refund_at_most_once("billing.refund");
    safety no_blind_retry_after_expiry("billing.charge");
}
"#;

const CHECKOUT_V2_BROKEN_MN: &str = r#"// Broken v2: silently drops compensating refund on LateChargeSucceeded!
artifact "mn-checkout-v2-broken";
semantics 1;
fuel 10000;

effect "billing.charge" external_write {
    version: 1,
    delivery: no_auto_retry,
    dedup: idempotent_by("idemp_key", 86400000),
    reconcile: "billing.query_charge",
    compensate: "billing.refund",
}

effect "billing.refund" external_write {
    version: 1,
    delivery: no_auto_retry,
    dedup: idempotent_by("idemp_key", 86400000),
}

effect "billing.query_charge" read_only {
    version: 1,
}

retain_queries ["billing.query_charge"];
retain_evidence ["ord-1"];
retain_aggregate true;

pure fn make_idemp(order_id) {
    concat("chg:", order_id)
}

workflow checkout(order_id) {
    let key = make_idemp(order_id);
    perform @charge_site "billing.charge"(order_id, {
        order_id: order_id,
        amount: 100,
        idemp_key: key,
    }) -> out;
    match out {
        Committed(v) => return Ok(v);
        Failed(e) => return Err(e);
        Unknown(_op_ref) => return Err("unknown_pending");
    }
}

on_late_event(ev, op_ref) {
    obligation @bad_settle settle(op_ref) -> _;
    return unit;
}

frozen_vow "vow:mn-checkout-v2-broken" {
    safety no_unsettled_after_cancel("billing.charge", "billing.refund");
}
"#;

proptest! {
    #![proptest_config(ProptestConfig { cases: 150, .. ProptestConfig::default() })]

    #[test]
    fn proptest_mneme_parser_never_panics_and_is_100pct_lossless(input in ".*") {
        let parsed = parse(&input);
        prop_assert_eq!(parsed.root.text().to_string(), input);
    }
}

#[test]
fn m4_lossless_cst_idempotent_fmt_and_static_checks() {
    // 1. Lossless byte-for-byte CST reconstruction
    let parsed = parse(CHECKOUT_V1_MN);
    assert!(parsed.errors.is_empty(), "parse errors: {:?}", parsed.errors);
    assert_eq!(parsed.root.text().to_string(), CHECKOUT_V1_MN);

    // 2. Canonical formatter preserves comments, is strictly idempotent, and preserves Program content_hash!
    let fmt1 = format_mneme(CHECKOUT_V1_MN).expect("fmt1");
    let fmt2 = format_mneme(&fmt1).expect("fmt2");
    assert_eq!(fmt1, fmt2, "formatter MUST be strictly idempotent!");
    assert!(fmt1.contains("// Mneme Checkout Release v1"), "top comment preserved");
    assert!(
        fmt1.contains("// Compute idempotency key deterministically"),
        "block comment preserved"
    );

    let p_orig = compile_mneme(CHECKOUT_V1_MN).expect("compile orig");
    let p_fmt = compile_mneme(&fmt1).expect("compile fmt");
    assert_eq!(
        p_orig.content_hash(),
        p_fmt.content_hash(),
        "formatting must preserve exact semantic Program content_hash!"
    );

    // 3. Static Outcome-exhaustiveness error caught directly from `.mn` source!
    let bad_outcome_mn = r#"
artifact "bad-outcome";
effect "billing.charge" external_write { version: 1 }
workflow main(id) {
    perform @s1 "billing.charge"(id, { order_id: id }) -> out;
    match out {
        Committed(v) => return Ok(v);
        _ => return Err("swallowed_unknown");
    }
}
"#;
    let rep = check_mneme(bad_outcome_mn);
    assert!(!rep.ok);
    assert!(
        rep.static_validation_errors
            .iter()
            .any(|e| e.contains("Unknown")),
        "missing Unknown arm must be rejected by static_validate: {rep:?}"
    );

    // 4. Syntax error produces structured line:col diagnostic!
    let bad_syntax_mn = "artifact \"x\";\nworkflow main(id) { let = 1; }\n";
    let srep = check_mneme(bad_syntax_mn);
    assert!(!srep.ok);
    assert!(!srep.diagnostics.is_empty());
    assert_eq!(srep.diagnostics[0].line, 2);
}

#[test]
fn m4_cli_end_to_end_native_mn_files_check_fmt_simulate_verify_blame() {
    let exe = mneme_exe();
    let dir = std::env::temp_dir().join(format!("mneme_m4_cli_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir");

    let v1_path = dir.join("checkout_v1.mn");
    let v2_safe_path = dir.join("checkout_v2_safe.mn");
    let v2_broken_path = dir.join("checkout_v2_broken.mn");
    let faults_path = dir.join("faults.json");
    let args_path = dir.join("args.json");
    let db_path = temp_wal_path("m4_native_mn");

    std::fs::write(&v1_path, CHECKOUT_V1_MN).expect("w v1");
    std::fs::write(&v2_safe_path, CHECKOUT_V2_SAFE_MN).expect("w v2 safe");
    std::fs::write(&v2_broken_path, CHECKOUT_V2_BROKEN_MN).expect("w v2 broken");

    let mut faults = FaultSchedule::default();
    faults
        .drop_receipt_after_commit
        .insert(FaultTarget::new(charge_eff().0, "ord-1", 1));
    std::fs::write(
        &faults_path,
        serde_json::to_string_pretty(&faults).expect("ser faults"),
    )
    .expect("w faults");
    std::fs::write(
        &args_path,
        serde_json::to_string(&vec![Val::Str("ord-1".to_string())]).expect("ser args"),
    )
    .expect("w args");

    // 1. `mneme check checkout_v1.mn` -> ok=true
    let chk = Command::new(&exe)
        .args(["check", v1_path.to_str().expect("p")])
        .output()
        .expect("check");
    assert!(chk.status.success(), "check failed: {}", String::from_utf8_lossy(&chk.stderr));
    let chk_json: serde_json::Value = serde_json::from_slice(&chk.stdout).expect("json");
    assert_eq!(chk_json["ok"], true);
    assert_eq!(chk_json["artifact_id"], "mn-checkout-v1");

    // 2. `mneme fmt checkout_v1.mn --write` -> succeeds atomically
    let fm = Command::new(&exe)
        .args(["fmt", v1_path.to_str().expect("p"), "--write"])
        .output()
        .expect("fmt");
    assert!(fm.status.success(), "fmt failed: {}", String::from_utf8_lossy(&fm.stderr));

    // 3. `mneme simulate --program checkout_v1.mn ...` -> executes `.mn` natively with receipt-loss fault!
    let sim = Command::new(&exe)
        .args([
            "simulate",
            "--program",
            v1_path.to_str().expect("p"),
            "--ledger",
            db_path.to_str().expect("db"),
            "--instance",
            "inst-mn-1",
            "--args",
            args_path.to_str().expect("a"),
            "--faults",
            faults_path.to_str().expect("f"),
        ])
        .output()
        .expect("simulate");
    assert!(sim.status.success(), "simulate .mn failed: {}", String::from_utf8_lossy(&sim.stderr));
    let sim_json: serde_json::Value = serde_json::from_slice(&sim.stdout).expect("sim json");
    assert_eq!(sim_json["unsettled_obligations"], 1);
    assert_eq!(sim_json["fault_hits"], 1);

    // 4. `mneme verify --old checkout_v1.mn --new checkout_v2_broken.mn` -> REJECT (exit 2, L3 catches missed refund!)
    let ver_bad = Command::new(&exe)
        .args([
            "verify",
            "--old",
            v1_path.to_str().expect("v1"),
            "--new",
            v2_broken_path.to_str().expect("v2b"),
            "--ledger",
            db_path.to_str().expect("db"),
            "--instance",
            "inst-mn-1",
            "--args",
            args_path.to_str().expect("a"),
        ])
        .output()
        .expect("verify bad");
    assert_eq!(ver_bad.status.code(), Some(2), "broken .mn v2 MUST REJECT!");

    // 5. `mneme verify --old checkout_v1.mn --new checkout_v2_safe.mn --apply-cas` -> UPGRADE (exit 0)!
    let ver_ok = Command::new(&exe)
        .args([
            "verify",
            "--old",
            v1_path.to_str().expect("v1"),
            "--new",
            v2_safe_path.to_str().expect("v2s"),
            "--ledger",
            db_path.to_str().expect("db"),
            "--instance",
            "inst-mn-1",
            "--args",
            args_path.to_str().expect("a"),
            "--apply-cas",
        ])
        .output()
        .expect("verify ok");
    assert!(
        ver_ok.status.success(),
        "safe .mn v2 MUST UPGRADE: stdout={} stderr={}",
        String::from_utf8_lossy(&ver_ok.stdout),
        String::from_utf8_lossy(&ver_ok.stderr)
    );
    let ok_json: serde_json::Value = serde_json::from_slice(&ver_ok.stdout).expect("ok json");
    assert_eq!(ok_json["decision"], "Upgrade");

    // 6. `mneme blame` confirms native `.mn` upgrade epoch 2 recorded!
    let bl = Command::new(&exe)
        .args([
            "blame",
            "--ledger",
            db_path.to_str().expect("db"),
            "--instance",
            "inst-mn-1",
        ])
        .output()
        .expect("blame");
    assert!(bl.status.success());
    let bl_json: serde_json::Value = serde_json::from_slice(&bl.stdout).expect("bl json");
    assert_eq!(bl_json["current_artifact_id"], "mn-checkout-v2-safe");
    assert_eq!(bl_json["current_fencing_epoch"], 2);

    cleanup_wal_files(&db_path);
    let _ = std::fs::remove_dir_all(&dir);
}
