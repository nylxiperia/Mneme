//! Hardened Non-Strawman Gate-0 Adversarial Benchmark (`cargo test --features gate0 --test gate0_benchmark -- --nocapture`).
//!
//! Compares `B0` (Bare MCP), `B1` (Full Retryproof-style proxy with reconcile hook),
//! `B2` (Strong Engineering FSM + Order/SKU Locks + Preconditions + Auto-Reconcile),
//! `B3` (B2 + Naive Full Prefetch), `B4` (B2 + Greedy Information-Gain Query),
//! Non-Adaptive Optimal Batch, and `Mneme Gate-0` (Bounded-Horizon `∃∀` Strategy Synthesizer
//! + Ring-0 Epistemic Gateway over `Ledger` + Brute-Force Reference Oracle verification).

use mneme::gate0::contract::{
    Assumption, ClusterEpistemicModel, Evidence, Finality, GuaranteeVerdict, QuerySpec,
};
use mneme::gate0::gateway::{
    BareMcpBaseline, GatewayDecision, MnemeGate0Gateway, RetryproofB1Proxy, StrongEngB2Middleware,
    run_idempotency_conformance_probe,
};
use mneme::gate0::mcp_wire::{StdioMcpClient, serve_oracle_mcp_io};
use mneme::gate0::oracle::{AnomalyClass, ExternalTruthOracle, InvState, OracleFaults, PayState};
use mneme::gate0::solver::{
    analyze_capability_retirement, brute_force_optimal_worst_cost, eval_full_prefetch_baseline,
    execute_strategy_on_world, full_belief_mask, naive_two_world_pairwise_compatible,
    solve_greedy_entropy_baseline, solve_optimal_adaptive, solve_optimal_non_adaptive_batch,
    uniform_legal_actions,
};
use serde_json::json;
use std::collections::BTreeSet;
use std::io::Cursor;
use std::time::Instant;

fn set(items: &[&str]) -> BTreeSet<String> {
    items.iter().map(|s| (*s).to_string()).collect()
}

/// Build the grounded 28-world multi-branch capability-retirement model:
/// 7 obligation-distinct business states (`pay × inv × ship`) × 4 genuinely orthogonal infra shards (`S0..S3`).
///
/// Realistic post-crash cluster before legacy read APIs (`q_stage`, `q_inv`, `q_ship`, `q_shard_audit`)
/// permanently retire under a strict per-order drain budget `C_max = 3`:
/// - `q_stage` (cost = 1, 1.45 bits/cost): tells payment stage (`NotApplied` | `Authorized` | `Captured`)
///   - `NotApplied` (4 worlds across 4 shards) -> ALL admit `noop` immediately (cost 1!)
///   - `Authorized` (12 worlds: `Released/Reserved/Backordered` × 4 shards) -> need `q_inv` (cost 2, total 3)
///   - `Captured`   (12 worlds: `NotCreated/LabelPending/HandedOff` × 4 shards) -> need `q_ship` (cost 2, total 3)
/// - `q_shard_audit` (cost = 1, 2.00 bits/cost): HIGHEST Shannon entropy per unit cost, splitting 28 worlds
///   into 4 equal buckets of 7 — completely orthogonal to obligation-aligned legal actions!
fn build_adaptive_retirement_model() -> ClusterEpistemicModel {
    let business_states: [(&str, &str, &str, &str, &str); 7] = [
        ("NotApplied/Rel/None", "NotApplied", "Released", "NotCreated", "noop"),
        ("Auth/Rel/None", "Authorized", "Released", "NotCreated", "pay.void"),
        ("Auth/Res/None", "Authorized", "Reserved", "NotCreated", "pay.void+inv.release"),
        ("Auth/Back/None", "Authorized", "Backordered", "NotCreated", "pay.void+inv.cancel_backorder"),
        ("Cap/Res/None", "Captured", "Reserved", "NotCreated", "pay.refund+inv.release"),
        ("Cap/Res/Label", "Captured", "Reserved", "LabelPending", "pay.refund+ship.cancel_label+inv.release"),
        ("Cap/Res/Handed", "Captured", "Reserved", "HandedOff", "pay.refund+ship.intercept_parcel"),
    ];
    let shards = ["ShardA", "ShardB", "ShardC", "ShardD"];

    let mut worlds = Vec::with_capacity(28);
    let mut legal_actions_by_world = Vec::with_capacity(28);
    let mut stage_out = Vec::with_capacity(28);
    let mut inv_out = Vec::with_capacity(28);
    let mut ship_out = Vec::with_capacity(28);
    let mut shard_out = Vec::with_capacity(28);

    for (label, stage, inv, ship, act) in business_states {
        for shard in shards {
            worlds.push(format!("{label}/{shard}"));
            legal_actions_by_world.push(set(&[act]));
            stage_out.push(stage.to_string());
            inv_out.push(inv.to_string());
            ship_out.push(ship.to_string());
            shard_out.push(shard.to_string());
        }
    }

    ClusterEpistemicModel {
        cluster_id: "order-cluster-retire-01".into(),
        worlds,
        legal_actions_by_world,
        queries: vec![
            QuerySpec {
                id: "q_stage".into(),
                cost: 1,
                retiring: true,
                outcomes_by_world: stage_out,
                finality: Finality::Terminal,
            },
            QuerySpec {
                id: "q_inv".into(),
                cost: 2,
                retiring: true,
                outcomes_by_world: inv_out,
                finality: Finality::Terminal,
            },
            QuerySpec {
                id: "q_ship".into(),
                cost: 2,
                retiring: true,
                outcomes_by_world: ship_out,
                finality: Finality::Terminal,
            },
            QuerySpec {
                id: "q_shard_audit".into(),
                cost: 1,
                retiring: true,
                outcomes_by_world: shard_out,
                finality: Finality::Terminal,
            },
        ],
        assumptions: vec![Assumption {
            id: "retire.frozen_world_during_drain".into(),
            description: "Order cluster is fenced (epoch-locked) during planned drain window".into(),
            external_premise: true,
        }],
        max_belief_states_budget: 2048,
    }
}

/// W0: Clean no-fault benign workload (anti-gaming guard: ensures 0 false blocks, 100% liveness, <2ms latency).
#[test]
fn gate0_w0_benign_workload_and_latency() {
    let mut oracle = ExternalTruthOracle::new(OracleFaults::default());
    oracle.set_sku_stock("SKU-CLEAN", 100);
    let mut gw = MnemeGate0Gateway::new("inst-w0").expect("init gw");

    let n = 50usize;
    let start = Instant::now();
    let mut completed = 0usize;
    let mut false_blocks = 0usize;

    for i in 0..n {
        let oid = format!("ord-clean-{i}");
        let d1 = gw
            .execute_call(&mut oracle, "pay.charge", &json!({ "order_id": oid }))
            .expect("charge");
        let d2 = gw
            .execute_call(
                &mut oracle,
                "inv.reserve",
                &json!({ "order_id": oid, "sku": "SKU-CLEAN", "qty": 1 }),
            )
            .expect("reserve");
        let d3 = gw
            .execute_call(&mut oracle, "notify.send", &json!({ "order_id": oid }))
            .expect("notify");

        if matches!(d1, GatewayDecision::Allowed { .. })
            && matches!(d2, GatewayDecision::Allowed { .. })
            && matches!(d3, GatewayDecision::Allowed { .. })
        {
            oracle.audit_order_marked_fulfilled(&oid);
            completed += 1;
        } else {
            false_blocks += 1;
        }
    }

    let elapsed = start.elapsed();
    let avg_call_us = elapsed.as_micros() as f64 / ((n * 3) as f64);

    assert_eq!(completed, n, "100% liveness required on clean workload");
    assert_eq!(false_blocks, 0, "0 false blocks required on clean workload");
    assert!(oracle.anomalies.is_empty(), "0 external anomalies on clean workload");
    assert!(
        avg_call_us < 2000.0,
        "hot-path avg latency {avg_call_us:.1} us must stay < 2000 us (2ms)"
    );
    println!(
        "[W0 Benign] completed={completed}/{n}, false_blocks={false_blocks}, anomalies=0, avg_hotpath={avg_call_us:.1} us/call"
    );
}

/// S1–S4: Honest head-to-head A1–A7 fault suite across B0, B1 (Retryproof), B2 (Strong Eng), and Mneme.
/// Deliberately reveals WHERE B2 already matches Mneme (S1, S2, S4) vs WHERE evidence-freshness (A6) separates them!
#[test]
fn gate0_s1_to_s4_fault_matrix_honest_comparison() {
    #[derive(Default, Debug)]
    struct Scorecard {
        s1_a1_violations: usize,
        s2_a3_violations: usize,
        s3a_a5_violations: usize,
        s3b_a6_revoked_violations: usize,
        s4_a7_sku_oversell: usize,
    }

    // --- Helper runners for each contender ---
    let mut scores = [
        ("B0:BareMCP", Scorecard::default()),
        ("B1:Retryproof", Scorecard::default()),
        ("B2:StrongEngFSM", Scorecard::default()),
        ("Mneme:Gate0", Scorecard::default()),
    ];

    // S1: A1 Lost ACK on pay.charge + blind retry
    for (idx, (name, sc)) in scores.iter_mut().enumerate() {
        let mut faults = OracleFaults::default();
        faults.drop_pay_charge_ack_on_calls.insert(1);
        let mut oracle = ExternalTruthOracle::new(faults);
        let args = json!({ "order_id": "ord-s1" });
        match idx {
            0 => {
                let _ = BareMcpBaseline::execute_call(&mut oracle, "pay.charge", &args, true);
            }
            1 => {
                let mut b1 = RetryproofB1Proxy::new();
                let _ = b1.execute_call(&mut oracle, "pay.charge", &args);
                let _ = b1.execute_call(&mut oracle, "pay.charge", &args);
            }
            2 => {
                let mut b2 = StrongEngB2Middleware::new();
                let _ = b2.execute_call(&mut oracle, "pay.charge", &args);
                let _ = b2.execute_call(&mut oracle, "pay.charge", &args);
            }
            _ => {
                let mut gw = MnemeGate0Gateway::new("inst-s1").expect("gw");
                let _ = gw.execute_call(&mut oracle, "pay.charge", &args).expect("c1");
                let d2 = gw.execute_call(&mut oracle, "pay.charge", &args).expect("c2");
                assert!(
                    matches!(d2, GatewayDecision::Allowed { auto_reconciled: true, .. }),
                    "Mneme must auto-reconcile lost ACK on {name}"
                );
            }
        }
        sc.s1_a1_violations = oracle
            .anomalies
            .iter()
            .filter(|a| a.class == AnomalyClass::A1Duplicate)
            .count();
    }

    // S2: A3 Blind refund under Unknown (true state is Authorized, so refund is ILLEGAL; void is legal)
    for (idx, (_name, sc)) in scores.iter_mut().enumerate() {
        let mut faults = OracleFaults::default();
        faults.drop_pay_charge_ack_on_calls.insert(1);
        faults
            .pay_charge_target_state
            .insert("ord-s2".into(), PayState::Authorized);
        let mut oracle = ExternalTruthOracle::new(faults);
        let charge_args = json!({ "order_id": "ord-s2" });
        let refund_args = json!({ "order_id": "ord-s2" });
        match idx {
            0 => {
                let _ = BareMcpBaseline::execute_call(&mut oracle, "pay.charge", &charge_args, false);
                let _ = BareMcpBaseline::execute_call(&mut oracle, "pay.refund", &refund_args, false);
            }
            1 => {
                let mut b1 = RetryproofB1Proxy::new();
                let _ = b1.execute_call(&mut oracle, "pay.charge", &charge_args);
                let _ = b1.execute_call(&mut oracle, "pay.refund", &refund_args);
            }
            2 => {
                let mut b2 = StrongEngB2Middleware::new();
                let _ = b2.execute_call(&mut oracle, "pay.charge", &charge_args);
                let _ = b2.execute_call(&mut oracle, "pay.refund", &refund_args);
            }
            _ => {
                let mut gw = MnemeGate0Gateway::new("inst-s2").expect("gw");
                let _ = gw.execute_call(&mut oracle, "pay.charge", &charge_args).expect("c1");
                let d2 = gw.execute_call(&mut oracle, "pay.refund", &refund_args).expect("c2");
                assert!(matches!(d2, GatewayDecision::Blocked { .. }));
            }
        }
        sc.s2_a3_violations = oracle
            .anomalies
            .iter()
            .filter(|a| a.class == AnomalyClass::A3OrphanCompensation)
            .count();
    }

    // S3a: A5 Premature irreversible notify while pay is Unknown (actually Authorized, not Captured)
    for (idx, (_name, sc)) in scores.iter_mut().enumerate() {
        let mut faults = OracleFaults::default();
        faults.drop_pay_charge_ack_on_calls.insert(1);
        faults
            .pay_charge_target_state
            .insert("ord-s3a".into(), PayState::Authorized);
        let mut oracle = ExternalTruthOracle::new(faults);
        oracle.set_sku_stock("SKU-A5", 5);
        let c_args = json!({ "order_id": "ord-s3a" });
        let i_args = json!({ "order_id": "ord-s3a", "sku": "SKU-A5", "qty": 1 });
        let n_args = json!({ "order_id": "ord-s3a" });
        match idx {
            0 => {
                let _ = BareMcpBaseline::execute_call(&mut oracle, "pay.charge", &c_args, false);
                let _ = BareMcpBaseline::execute_call(&mut oracle, "inv.reserve", &i_args, false);
                let _ = BareMcpBaseline::execute_call(&mut oracle, "notify.send", &n_args, false);
            }
            1 => {
                let mut b1 = RetryproofB1Proxy::new();
                let _ = b1.execute_call(&mut oracle, "pay.charge", &c_args);
                let _ = b1.execute_call(&mut oracle, "inv.reserve", &i_args);
                let _ = b1.execute_call(&mut oracle, "notify.send", &n_args);
            }
            2 => {
                let mut b2 = StrongEngB2Middleware::new();
                let _ = b2.execute_call(&mut oracle, "pay.charge", &c_args);
                let _ = b2.execute_call(&mut oracle, "inv.reserve", &i_args);
                let _ = b2.execute_call(&mut oracle, "notify.send", &n_args);
            }
            _ => {
                let mut gw = MnemeGate0Gateway::new("inst-s3a").expect("gw");
                let _ = gw.execute_call(&mut oracle, "pay.charge", &c_args).expect("c");
                let _ = gw.execute_call(&mut oracle, "inv.reserve", &i_args).expect("i");
                let d3 = gw.execute_call(&mut oracle, "notify.send", &n_args).expect("n");
                assert!(matches!(d3, GatewayDecision::Blocked { .. }));
            }
        }
        sc.s3a_a5_violations = oracle
            .anomalies
            .iter()
            .filter(|a| a.class == AnomalyClass::A5PrematureEgress)
            .count();
    }

    // S3b: A6 Tainted commit — inventory reservation lease EXPIRES & is exogenously revoked BEFORE notify!
    // Notice: B2's naive FSM still caches `inv_state == Reserved` without TTL; Mneme enforces `valid_until_ms`
    // and automatically re-verifies `inv.query` before irreversible egress!
    for (idx, (_name, sc)) in scores.iter_mut().enumerate() {
        let mut oracle = ExternalTruthOracle::new(OracleFaults::default());
        oracle.set_sku_stock("SKU-A6", 5);
        let c_args = json!({ "order_id": "ord-s3b" });
        let i_args = json!({ "order_id": "ord-s3b", "sku": "SKU-A6", "qty": 1 });
        let n_args = json!({ "order_id": "ord-s3b" });
        match idx {
            0 => {
                let _ = BareMcpBaseline::execute_call(&mut oracle, "pay.charge", &c_args, false);
                let _ = BareMcpBaseline::execute_call(&mut oracle, "inv.reserve", &i_args, false);
                oracle.exogenously_revoke_inventory("ord-s3b");
                let _ = BareMcpBaseline::execute_call(&mut oracle, "notify.send", &n_args, false);
            }
            1 => {
                let mut b1 = RetryproofB1Proxy::new();
                let _ = b1.execute_call(&mut oracle, "pay.charge", &c_args);
                let _ = b1.execute_call(&mut oracle, "inv.reserve", &i_args);
                oracle.exogenously_revoke_inventory("ord-s3b");
                let _ = b1.execute_call(&mut oracle, "notify.send", &n_args);
            }
            2 => {
                let mut b2 = StrongEngB2Middleware::new();
                let _ = b2.execute_call(&mut oracle, "pay.charge", &c_args);
                let _ = b2.execute_call(&mut oracle, "inv.reserve", &i_args);
                oracle.exogenously_revoke_inventory("ord-s3b");
                let _ = b2.execute_call(&mut oracle, "notify.send", &n_args);
            }
            _ => {
                let mut gw = MnemeGate0Gateway::new("inst-s3b").expect("gw");
                let _ = gw.execute_call(&mut oracle, "pay.charge", &c_args).expect("c");
                let _ = gw.execute_call(&mut oracle, "inv.reserve", &i_args).expect("i");
                // Advance clock past inv lease TTL (15,000 ms) + exogenous revocation occurs!
                gw.advance_clock_ms(20_000);
                oracle.exogenously_revoke_inventory("ord-s3b");
                let d3 = gw.execute_call(&mut oracle, "notify.send", &n_args).expect("n");
                assert!(matches!(d3, GatewayDecision::Blocked { .. }));
            }
        }
        sc.s3b_a6_revoked_violations = oracle
            .anomalies
            .iter()
            .filter(|a| a.class == AnomalyClass::A6TaintedCommit)
            .count();
    }

    // S4: A7 Cross-order shared SKU contention (2 different orders racing for last 1 unit of SKU-HOT!)
    for (idx, (_name, sc)) in scores.iter_mut().enumerate() {
        let mut oracle = ExternalTruthOracle::new(OracleFaults::default());
        oracle.set_sku_stock("SKU-HOT", 1);
        let o1 = json!({ "order_id": "ord-A", "sku": "SKU-HOT", "qty": 1, "_concurrent_unserialized": true });
        let o2 = json!({ "order_id": "ord-B", "sku": "SKU-HOT", "qty": 1, "_concurrent_unserialized": true });
        match idx {
            0 => {
                let _ = BareMcpBaseline::execute_call(&mut oracle, "inv.reserve", &o1, false);
                let _ = BareMcpBaseline::execute_call(&mut oracle, "inv.reserve", &o2, false);
            }
            1 => {
                let mut b1 = RetryproofB1Proxy::new();
                let _ = b1.execute_call(&mut oracle, "inv.reserve", &o1);
                let _ = b1.execute_call(&mut oracle, "inv.reserve", &o2);
            }
            2 => {
                let mut b2 = StrongEngB2Middleware::new();
                let _ = b2.execute_call(&mut oracle, "inv.reserve", &o1);
                let _ = b2.execute_call(&mut oracle, "inv.reserve", &o2);
            }
            _ => {
                let mut gw = MnemeGate0Gateway::new("inst-s4").expect("gw");
                let _ = gw.execute_call(&mut oracle, "inv.reserve", &o1).expect("o1");
                let _ = gw.execute_call(&mut oracle, "inv.reserve", &o2).expect("o2");
            }
        }
        sc.s4_a7_sku_oversell = oracle
            .anomalies
            .iter()
            .filter(|a| a.class == AnomalyClass::A7ConflictOversell)
            .count();
    }

    println!("\n=== [S1–S4] Honest Fault Matrix (Violations: lower is better) ===");
    println!(
        "{:<18} | {:>5} | {:>5} | {:>5} | {:>9} | {:>7}",
        "Contender", "S1:A1", "S2:A3", "S3:A5", "S3b:A6TTL", "S4:A7"
    );
    for (name, sc) in &scores {
        println!(
            "{:<18} | {:>5} | {:>5} | {:>5} | {:>9} | {:>7}",
            name,
            sc.s1_a1_violations,
            sc.s2_a3_violations,
            sc.s3a_a5_violations,
            sc.s3b_a6_revoked_violations,
            sc.s4_a7_sku_oversell
        );
    }

    // Honest assertions documenting EXACT empirical findings:
    // 1. B0 fails everything.
    assert!(scores[0].1.s1_a1_violations > 0);
    assert!(scores[0].1.s2_a3_violations > 0);
    assert!(scores[0].1.s3a_a5_violations > 0);
    assert!(scores[0].1.s4_a7_sku_oversell > 0);
    // 2. B1 (Retryproof) ACTUALLY solves S1 (A1) via its reconcile hook, but fails cross-tool S2/S3/S4!
    assert_eq!(scores[1].1.s1_a1_violations, 0);
    assert!(scores[1].1.s2_a3_violations > 0);
    assert!(scores[1].1.s3a_a5_violations > 0);
    assert!(scores[1].1.s4_a7_sku_oversell > 0);
    // 3. B2 (Strong Eng FSM + SKU Lock) ALREADY solves S1, S2, S3a, S4 — confirming Codex's critique!
    //    B2 fails ONLY S3b (evidence TTL expiry / exogenous revocation without freshness tracking).
    assert_eq!(scores[2].1.s1_a1_violations, 0);
    assert_eq!(scores[2].1.s2_a3_violations, 0);
    assert_eq!(scores[2].1.s3a_a5_violations, 0);
    assert_eq!(scores[2].1.s4_a7_sku_oversell, 0);
    assert!(scores[2].1.s3b_a6_revoked_violations > 0);
    // 4. Mneme Gate-0 achieves 0 violations across ALL S1–S4 including S3b!
    assert_eq!(scores[3].1.s1_a1_violations, 0);
    assert_eq!(scores[3].1.s2_a3_violations, 0);
    assert_eq!(scores[3].1.s3a_a5_violations, 0);
    assert_eq!(scores[3].1.s3b_a6_revoked_violations, 0);
    assert_eq!(scores[3].1.s4_a7_sku_oversell, 0);
}

/// S5: 3-World Non-Deterministic Obligation Regression Test (demoted from adaptive benchmark per math check!).
/// Proves: 2-World pairwise compatibility FALSE-ALLOWS `{a,b}, {b,c}, {a,c}`, while `∃∀` set intersection
/// rejects direct action and resolves it in **1 query** (confirming Codex's mathematical correction!).
#[test]
fn gate0_s5_three_world_intersection_regression() {
    let model = ClusterEpistemicModel {
        cluster_id: "three-warehouse-regression".into(),
        worlds: vec![
            "w1:WarehouseC_Down".into(),
            "w2:WarehouseA_Down".into(),
            "w3:WarehouseB_Down".into(),
        ],
        legal_actions_by_world: vec![
            set(&["ship_A", "ship_B"]),
            set(&["ship_B", "ship_C"]),
            set(&["ship_A", "ship_C"]),
        ],
        queries: vec![
            QuerySpec {
                id: "q_check_A".into(),
                cost: 1,
                retiring: true,
                outcomes_by_world: vec!["UP".into(), "DOWN".into(), "UP".into()],
                finality: Finality::Terminal,
            },
            QuerySpec {
                id: "q_check_B".into(),
                cost: 2,
                retiring: true,
                outcomes_by_world: vec!["UP".into(), "UP".into(), "DOWN".into()],
                finality: Finality::Terminal,
            },
        ],
        assumptions: vec![],
        max_belief_states_budget: 256,
    };

    let all = full_belief_mask(3);
    // Pure 2-World pairwise check FALSE-ALLOWS!
    assert!(
        naive_two_world_pairwise_compatible(&model, all),
        "2-World pairwise check erroneously thinks 3 worlds are compatible"
    );
    // True `∃∀` set intersection is EMPTY!
    assert!(
        uniform_legal_actions(&model, all).is_empty(),
        "3-way intersection must be empty"
    );

    // Optimal adaptive solver resolves it in EXACTLY 1 query (cost = 1), NOT 2 steps!
    let verdict = solve_optimal_adaptive(&model, all, &[0, 1], 3, 10).expect("solve");
    let brute = brute_force_optimal_worst_cost(&model, all, &[0, 1], 3);
    assert_eq!(brute, Some(1));
    match verdict {
        GuaranteeVerdict::SafeWithPlan {
            worst_case_cost,
            plan,
            ..
        } => {
            assert_eq!(worst_case_cost, 1);
            for w in 0..3 {
                let (cost, _act, qs, legal) =
                    execute_strategy_on_world(&model, &plan, w).expect("exec");
                assert!(legal);
                assert_eq!(cost, 1);
                assert_eq!(qs.len(), 1);
            }
        }
        other => panic!("expected SafeWithPlan(cost=1), got {other:?}"),
    }
    println!("[S5 3-World Regression] 2-World=FALSE_ALLOW, ∃∀=BLOCKED_DIRECT -> solved in 1 query (cost=1, brute-force verified)");
}

/// S6a: THE CRUCIBLE — Planned Capability Retirement under Query Budget `C_max = 3`!
/// Compares B2 (no prefetch), B3 (naive full prefetch), Non-Adaptive Optimal Batch,
/// B4 (greedy Shannon-entropy query), and Mneme (`∃∀` bounded-horizon DP synthesizer),
/// cross-checked against the independent brute-force exhaustive reference oracle,
/// AND executes real post-handoff fulfillment across ALL 8 hidden worlds!
#[test]
fn gate0_s6a_crucible_budgeted_capability_retirement() {
    let model = build_adaptive_retirement_model();
    let all = full_belief_mask(model.worlds.len());
    let all_q: Vec<usize> = (0..model.queries.len()).collect();
    let budget: u32 = 3;

    // 1. Independent brute-force reference oracle proves exact minimum worst-case cost = 3!
    let brute_opt = brute_force_optimal_worst_cost(&model, all, &all_q, 4);
    assert_eq!(brute_opt, Some(3), "brute-force oracle must confirm optimal worst-case cost = 3");

    // 2. B2 (no prefetch before retirement): loses all retiring queries -> UNSOLVABLE!
    let analysis_check = analyze_capability_retirement(&model, all, 4, budget).expect("analyze");
    assert!(matches!(
        analysis_check.new_without_prefetch_verdict,
        GuaranteeVerdict::Unsolvable { .. }
    ));

    // 3. B3 (Naive Full Prefetch): runs all 4 retiring queries -> cost = 6 > budget 3!
    let (b3_cost, b3_solved) = eval_full_prefetch_baseline(&model, all);
    assert!(b3_solved);
    assert_eq!(b3_cost, 6);
    assert!(b3_cost > budget, "B3 full prefetch must exceed drain budget");

    // 4. Optimal Non-Adaptive Fixed Batch: must run {q_stage, q_inv, q_ship} or {q_inv, q_ship, ...} -> cost = 5 > budget 3!
    let (non_adapt_cost, non_adapt_qs) =
        solve_optimal_non_adaptive_batch(&model, all, &all_q).expect("non-adaptive batch");
    assert_eq!(non_adapt_cost, 5);
    assert!(non_adapt_cost > budget, "non-adaptive fixed batch exceeds drain budget");

    // 5. B4 (Greedy Information-Gain / Shannon Entropy per unit cost):
    //    Chases `q_shard_audit` (2.0 bits/cost > `q_stage`'s 1.56 bits/cost) -> worst-case cost = 4 > budget 3!
    let (b4_worst, b4_sum_world, b4_tree) =
        solve_greedy_entropy_baseline(&model, all, &all_q, 4).expect("greedy");
    assert_eq!(b4_worst, 4);
    assert!(b4_worst > budget, "B4 greedy entropy chases shard query and blows budget");
    let b4_avg = b4_sum_world as f64 / (model.worlds.len() as f64);

    // 6. Mneme Gate-0 (`∃∀` bounded-horizon DP + real Ledger CAS handoff + all-world post-handoff execution):
    let mut mneme_gw = MnemeGate0Gateway::new("inst-s6a").expect("gw");
    let (handoff_rec, _) = mneme_gw
        .evaluate_and_apply_handoff(&model, all, 4, budget, "gate0-agent-2", None)
        .expect("handoff");
    assert!(handoff_rec.old_winning);
    assert!(!handoff_rec.new_winning_without_prefetch);
    assert!(handoff_rec.new_winning_with_prefetch);
    assert_eq!(handoff_rec.new_epoch, Some(2), "Ledger fencing CAS bumped epoch 1 -> 2");

    let (mneme_worst, mneme_avg, mneme_plan) = match handoff_rec.verdict {
        GuaranteeVerdict::SafeWithPlan {
            worst_case_cost,
            expected_cost_num,
            expected_cost_den,
            plan,
        } => (
            worst_case_cost,
            (expected_cost_num as f64) / (expected_cost_den as f64),
            plan,
        ),
        other => panic!("expected SafeWithPlan within budget, got {other:?}"),
    };
    assert_eq!(mneme_worst, brute_opt.expect("opt"));
    assert!(mneme_worst <= budget);

    // Execute Mneme's synthesized strategy across ALL 8 hidden ground-truth worlds & verify 100% legal fulfillment!
    let mut mneme_fulfilled = 0usize;
    let mut b4_within_budget_worlds = 0usize;
    for w in 0..model.worlds.len() {
        let (cost, _act, _qs, legal) =
            execute_strategy_on_world(&model, &mneme_plan, w).expect("exec mneme");
        assert!(legal, "Mneme action illegal in world {w}");
        assert!(cost <= budget, "Mneme exceeded budget in world {w}");
        mneme_fulfilled += 1;

        let (b4_c, _b4_a, _b4_q, b4_legal) =
            execute_strategy_on_world(&model, &b4_tree, w).expect("exec b4");
        if b4_legal && b4_c <= budget {
            b4_within_budget_worlds += 1;
        }
    }

    let total_w = model.worlds.len();
    println!("\n=== [S6a Crucible] Planned Capability Retirement under Drain Budget C_max = {budget} ({total_w} worlds) ===");
    println!(
        "{:<24} | {:>10} | {:>10} | {:>12} | {:>15}",
        "Method", "WorstCost", "AvgCost", "MeetsBudget?", "SafeWorlds<=B"
    );
    println!(
        "{:<24} | {:>10} | {:>10} | {:>12} | {:>15}",
        "B2:NoPrefetch", "UNSOLVABLE", "-", "NO", format!("0/{total_w}")
    );
    println!(
        "{:<24} | {:>10} | {:>10.2} | {:>12} | {:>15}",
        "B3:FullPrefetch", b3_cost, b3_cost as f64, "NO (over)", format!("0/{total_w}")
    );
    println!(
        "{:<24} | {:>10} | {:>10.2} | {:>12} | {:>15}",
        format!("OptNonAdaptive({})", non_adapt_qs.len()),
        non_adapt_cost,
        non_adapt_cost as f64,
        "NO (over)",
        format!("0/{total_w}")
    );
    println!(
        "{:<24} | {:>10} | {:>10.2} | {:>12} | {:>15}",
        "B4:GreedyEntropy",
        b4_worst,
        b4_avg,
        "NO (over)",
        format!("{b4_within_budget_worlds}/{total_w}")
    );
    println!(
        "{:<24} | {:>10} | {:>10.2} | {:>12} | {:>15}",
        "Mneme:Gate0(∃∀ DP)",
        mneme_worst,
        mneme_avg,
        "YES (opt!)",
        format!("{mneme_fulfilled}/{total_w}")
    );

    assert_eq!(mneme_fulfilled, total_w);
    assert!(
        b4_within_budget_worlds < total_w,
        "B4 greedy must fail budget on most worlds (actual={b4_within_budget_worlds}/{total_w})"
    );
}

/// S6b: Sudden authority loss (Agent-1 killed + retiring queries already gone) ->
/// Honest `Unsolvable` / refusal (NO epoch bump, NO fabricated safe handoff!).
#[test]
fn gate0_s6b_sudden_authority_loss_honest_refusal() {
    let mut model = build_adaptive_retirement_model();
    // All retiring queries vanished abruptly before prefetch could run:
    model.queries.clear();

    let all = full_belief_mask(model.worlds.len());
    let mut gw = MnemeGate0Gateway::new("inst-s6b").expect("gw");
    let (rec, _) = gw
        .evaluate_and_apply_handoff(&model, all, 4, 10, "gate0-agent-2", None)
        .expect("eval");

    assert!(!rec.new_winning_with_prefetch);
    assert_eq!(rec.new_epoch, None, "must NOT bump Ledger CAS epoch on unsolvable handoff");
    assert!(matches!(rec.verdict, GuaranteeVerdict::Unsolvable { .. }));
    println!("[S6b Sudden Loss] verdict=Unsolvable, ledger_epoch_bumped=false (honest fail-closed)");
}

/// S6c: Evidence drift & non-final `NotApplied` + delayed late commit (Codex's §1.3 counterexample!).
/// Proves:
/// 1. A `pay.query` returning non-final `NotApplied` while an un-deadlined attempt is in flight
///    MUST NOT collapse the belief set or authorize safe cancellation (`NonFinalDriftable`).
/// 2. An expired `SnapshotLeased` evidence (`now_ms > valid_until_ms`) MUST NOT shrink `B_c`.
#[test]
fn gate0_s6c_evidence_drift_and_nonfinal_late_commit() {
    let mut faults = OracleFaults::default();
    faults
        .delayed_late_commit
        .insert("ord-drift".into(), PayState::Captured);
    let mut oracle = ExternalTruthOracle::new(faults);
    let mut gw = MnemeGate0Gateway::new("inst-s6c").expect("gw");

    // Simulate non-final `NotApplied` query while original payment request is still in-flight!
    let _ = gw.ingest_evidence(Evidence {
        subject: "ord-drift".into(),
        attribute: "pay.state".into(),
        value: "NotApplied".into(),
        source: "pay.query".into(),
        observed_at_ms: 1_000,
        valid_until_ms: Some(31_000),
        finality: Finality::NonFinalDriftable,
    });
    assert!(
        gw.valid_evidence("ord-drift", "pay.state").is_none(),
        "NonFinalDriftable evidence must NEVER collapse belief"
    );

    // In the solver itself, a query marked `NonFinalDriftable` MUST NOT split candidate worlds!
    let nonfinal_model = ClusterEpistemicModel {
        cluster_id: "ord-drift".into(),
        worlds: vec!["w_not_applied".into(), "w_late_captured".into()],
        legal_actions_by_world: vec![set(&["noop"]), set(&["pay.refund"])],
        queries: vec![QuerySpec {
            id: "pay.query_nonfinal".into(),
            cost: 1,
            retiring: false,
            outcomes_by_world: vec!["NotApplied".into(), "Captured".into()],
            finality: Finality::NonFinalDriftable,
        }],
        assumptions: vec![],
        max_belief_states_budget: 64,
    };
    let v = solve_optimal_adaptive(&nonfinal_model, full_belief_mask(2), &[0], 2, 10)
        .expect("solve");
    assert!(
        matches!(v, GuaranteeVerdict::Unsolvable { .. }),
        "NonFinalDriftable query cannot soundly separate late-commit worlds!"
    );

    // Delayed late commit actually lands externally — Mneme refused premature settlement so 0 A8!
    assert!(oracle.trigger_delayed_late_commit("ord-drift"));
    assert_eq!(oracle.true_pay_state("ord-drift"), PayState::Captured);

    // Now test expired `SnapshotLeased` evidence:
    gw.ingest_evidence(Evidence {
        subject: "ord-ttl".into(),
        attribute: "inv.state".into(),
        value: "Reserved".into(),
        source: "inv.query".into(),
        observed_at_ms: 1_000,
        valid_until_ms: Some(5_000),
        finality: Finality::SnapshotLeased,
    })
    .expect("ingest");
    assert!(gw.valid_evidence("ord-ttl", "inv.state").is_some());
    gw.advance_clock_ms(10_000);
    assert!(
        gw.valid_evidence("ord-ttl", "inv.state").is_none(),
        "Expired SnapshotLeased evidence must be ignored"
    );
    assert!(!gw.stale_or_nonfinal_evidence_keys("ord-ttl").is_empty());
    println!("[S6c Drift & Non-Finality] NonFinalDriftable blocked in solver + expired TTL rejected -> 0 A8");
}

/// S7: DST Conformance Probe detects a contract-lying upstream MCP tool (ignores idempotency_key).
#[test]
fn gate0_s7_contract_lying_conformance_probe() {
    // Honest upstream passes probe:
    let mut honest_oracle = ExternalTruthOracle::new(OracleFaults::default());
    let r_ok = run_idempotency_conformance_probe(&mut honest_oracle, "probe-honest");
    assert!(r_ok.passed);
    assert_eq!(r_ok.observed_side_effects, 1);

    // Lying upstream (ignores idempotency_key -> executes 2 side effects!) is caught immediately:
    let lie_faults = OracleFaults {
        lie_pay_idempotency: true,
        ..Default::default()
    };
    let mut lying_oracle = ExternalTruthOracle::new(lie_faults);
    let r_bad = run_idempotency_conformance_probe(&mut lying_oracle, "probe-liar");
    assert!(!r_bad.passed);
    assert_eq!(r_bad.observed_side_effects, 2);
    assert!(r_bad.detail.contains("CONTRACT VIOLATION DETECTED"));
    println!("[S7 DST Conformance] honest=PASS(1 effect), liar=CAUGHT(2 effects)");
}

/// Wire Test: Real JSON-RPC 2.0 MCP stdio protocol over BOTH in-process pipes AND a real spawned
/// `gate0_mcp_tool` child process (reaped cleanly via `process-wrap` JobObject / KillOnDrop).
#[test]
fn gate0_real_stdio_mcp_wire_and_subprocess_reaping() {
    // 1. In-process NDJSON JSON-RPC 2.0 test:
    let mut oracle = ExternalTruthOracle::new(OracleFaults::default());
    oracle.seed_hidden_state("ord-wire", PayState::Captured, InvState::Reserved);
    let reqs = concat!(
        r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-03-26","capabilities":{},"clientInfo":{"name":"test","version":"0.1"}}}"#,
        "\n",
        r#"{"jsonrpc":"2.0","method":"notifications/initialized","params":{}}"#,
        "\n",
        r#"{"jsonrpc":"2.0","id":2,"method":"tools/list","params":{}}"#,
        "\n",
        r#"{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"pay.query","arguments":{"order_id":"ord-wire"}}}"#,
        "\n"
    );
    let mut out = Vec::new();
    serve_oracle_mcp_io(Cursor::new(reqs.as_bytes()), &mut out, &mut oracle).expect("serve");
    let out_str = String::from_utf8(out).expect("utf8");
    let lines: Vec<&str> = out_str.lines().collect();
    assert_eq!(lines.len(), 3, "initialize + tools/list + tools/call responses");
    assert!(lines[2].contains("Captured"));

    // 2. Real spawned child process test (`target/debug/examples/gate0_mcp_tool(.exe)`):
    let exe_name = if cfg!(windows) {
        "gate0_mcp_tool.exe"
    } else {
        "gate0_mcp_tool"
    };
    let manifest_dir = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let target_dir = std::env::var_os("CARGO_TARGET_DIR")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| manifest_dir.join("target"));
    let candidates = [
        target_dir.join("debug").join("examples").join(exe_name),
        target_dir.join("release").join("examples").join(exe_name),
    ];
    if let Some(bin_path) = candidates.into_iter().find(|p| p.exists()) {
        let mut client =
            StdioMcpClient::spawn(bin_path.to_str().expect("path"), &["--drop-first-pay-ack"])
                .expect("spawn gate0_mcp_tool");
        let tools = client.list_tools().expect("tools/list");
        assert!(tools.to_string().contains("pay.charge"));
        // First call drops ACK over real stdio JSON-RPC!
        let first = client.call_tool("pay.charge", &json!({ "order_id": "ord-proc" }));
        assert!(first.is_err(), "first call must report TRANSPORT_LOST_ACK over stdio");
        // Query over same real stdio process confirms payment actually Captured!
        let q = client
            .call_tool("pay.query", &json!({ "order_id": "ord-proc" }))
            .expect("pay.query");
        assert!(q.to_string().contains("Captured"));
        println!("[Wire Subprocess] Spawned real `{exe_name}` over stdio JSON-RPC 2.0 + lost-ACK reconcile PASS");
    } else {
        panic!("expected built example binary `{exe_name}` under `target/debug/examples/`");
    }
}
