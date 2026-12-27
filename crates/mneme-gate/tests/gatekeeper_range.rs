//! Integration tests for `mneme-gate`:
//! - All 4 textbook 40-line contracts (`api-deprecation`, `iam-agent-handoff`,
//!   `db-primary-cutover`, `lease-ttl-recovery`)
//! - Crash-Cut injection (`kill -9` survival vs unrecoverable crash hole)
//! - Last Safe Exit gatekeeper catching premature `drop_old_primary_early`
//! - F11 exact minimal sufficient handoff (`transfer_terminal_receipt` & `signed_leak_boolean`)
//! - F13 zero-trust takeover verification (valid, tampered digest, lease expiry boundary,
//!   durable exclusions preserved across expiry, and contradictory evidence `ContractViolation`)
//! - High-Fidelity Adversarial Simulation Range with F11 sender/receiver isolation!

use mneme_gate::{
    CONTRACT_DIM, ContractError, ContractSpec, EvidenceFinality, EvidenceRecord, TakeoverError,
    TakeoverWitness, simulate_adversarial, verify_takeover_zero_trust,
};
use mneme_kernel::{
    EffectViability, HandoffSearchConfig, KernelVerdict, MinimizeOutcome, ModelError, ResidualVec,
    minimize_handoff_catalog, solve, solve_handoff_exact, verify_policy_n3, verify_policy_pathwise,
    viable_first_effects,
};
use std::fs;
use std::path::PathBuf;

fn load_contract(filename: &str) -> ContractSpec {
    let mut p = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    p.push("../../contracts");
    p.push(filename);
    let src = fs::read_to_string(&p).expect("read contract file");
    ContractSpec::from_toml_str(&src).expect("parse contract toml")
}

#[test]
fn textbook_db_cutover_crash_cuts_last_safe_exit_and_sim() {
    let spec = load_contract("db-primary-cutover.toml");

    // 1. Audit WITH --crash-cuts: `promote_replica` injects `__crash_uncertain` -> {replica_synced, promoted},
    //    which `check_replica_lsn` CAN cleanly disambiguate and recover from!
    let compiled = spec.compile(true, None).expect("compile crash cuts");
    assert_eq!(compiled.crash_cuts_injected, 1);

    let verdict = solve(&compiled.model, &compiled.objective).expect("solve");
    let KernelVerdict::SafeWithPlan {
        worst_primary_cost,
        policy,
        ..
    } = verdict
    else {
        panic!("expected crash-safe cutover plan, got {verdict:?}");
    };
    assert!(worst_primary_cost <= 12);
    verify_policy_n3(
        &compiled.model,
        &compiled.objective,
        &policy,
        Some(worst_primary_cost),
    )
    .expect("N3 verify");
    verify_policy_pathwise(
        &compiled.model,
        &compiled.objective,
        &policy,
        Some(worst_primary_cost),
    )
    .expect("pathwise verify");

    // 1b. Negative Crash-Cut Test: remove `promoted` observability from `check_replica_lsn` ->
    //     passes WITHOUT --crash-cuts, yet FAILS WITH --crash-cuts (catches real kill -9 hole!)
    let mut broken_spec = spec.clone();
    broken_spec.effects[0].pre.retain(|s| s != "promoted");
    broken_spec.effects[0]
        .transitions
        .retain(|t| t.from != "promoted");
    let broken_no_cc = broken_spec.compile(false, None).expect("broken no cc");
    assert!(matches!(
        solve(&broken_no_cc.model, &broken_no_cc.objective).expect("solve no cc"),
        KernelVerdict::SafeWithPlan { .. }
    ));
    let broken_cc = broken_spec.compile(true, None).expect("broken cc");
    assert!(matches!(
        solve(&broken_cc.model, &broken_cc.objective).expect("solve cc"),
        KernelVerdict::Unsolvable { .. }
    ));

    // 2. High-fidelity adversarial simulation range MUST survive injected crash cuts!
    let sim = simulate_adversarial(&compiled, &policy);
    assert!(sim.passed, "sim failed: {:?}", sim.failure_trace);
    assert!(sim.crash_cuts_survived > 0, "expected crash cuts exercised");

    // 3. Last Safe Exit Gatekeeper MUST catch `drop_old_primary_early` as LAST_SAFE_EXIT_VIOLATION!
    let gate = viable_first_effects(
        &compiled.model,
        &compiled.objective,
        HandoffSearchConfig::default(),
    )
    .expect("gate");
    let drop_rep = gate
        .iter()
        .find(|r| r.label == "drop_old_primary_early")
        .expect("drop report");
    assert_eq!(drop_rep.viability, EffectViability::LastSafeExitViolation);
    let check_rep = gate
        .iter()
        .find(|r| r.label == "check_replica_lsn")
        .expect("check report");
    assert!(matches!(check_rep.viability, EffectViability::Safe { .. }));
}

#[test]
fn textbook_api_deprecation_and_iam_handoff_minimize_and_sim() {
    for (file, expected_item, expected_cost) in [
        ("api-deprecation.toml", "transfer_terminal_receipt", 1u64),
        ("iam-agent-handoff.toml", "signed_leak_boolean", 1u64),
    ] {
        let spec = load_contract(file);
        let base = spec.compile(false, None).expect("compile base");

        // Without transfer items, F11 MUST block redacted handoff!
        let base_v = solve_handoff_exact(
            &base.model,
            &base.objective,
            HandoffSearchConfig::default(),
        )
        .expect("base solve");
        assert!(
            matches!(base_v, KernelVerdict::Unsolvable { .. }),
            "{file}: base redacted handoff must be Unsolvable under F11, got {base_v:?}"
        );

        // Minimize catalog -> picks cheapest 1-bit certified transfer!
        #[derive(Debug)]
        struct TestErr(String);
        impl From<ModelError> for TestErr {
            fn from(e: ModelError) -> Self {
                Self(e.to_string())
            }
        }
        impl From<ContractError> for TestErr {
            fn from(e: ContractError) -> Self {
                Self(e.to_string())
            }
        }
        let items = spec.catalog_items();
        let MinimizeOutcome::Optimal(min_res) = minimize_handoff_catalog::<CONTRACT_DIM, TestErr, _>(
            &items,
            &base.objective,
            HandoffSearchConfig::default(),
            |sel| spec.compile(false, Some(sel)).map(|c| c.model).map_err(TestErr::from),
        )
        .unwrap_or_else(|e| panic!("minimize error: {}", e.0)) else {
            panic!("{file}: expected Optimal");
        };

        assert_eq!(min_res.chosen_ids, vec![expected_item]);
        assert_eq!(min_res.total_catalog_cost, expected_cost);
        assert!(min_res.subsets_refuted >= 1);

        // P1-11 + P1-12: Policy with receiver_roots + TakeoverWitness MUST round-trip through JSON!
        let mut sel = vec![false; items.len()];
        for &i in &min_res.chosen_indices {
            sel[i] = true;
        }
        let win_compiled = spec.compile(false, Some(&sel)).expect("win compile");
        let witness = TakeoverWitness {
            contract_name: win_compiled.name.clone(),
            model_digest: win_compiled.model.digest(),
            catalog_selection: sel.clone(),
            transferred_evidence: vec![],
            steps_already_used: 0,
            accumulated_residuals: ResidualVec([0; CONTRACT_DIM]),
            residual_caps: win_compiled.objective.residual_caps,
            max_steps: win_compiled.objective.max_steps,
            policy: min_res.policy.clone(),
            assumptions: win_compiled.model.assumptions.clone(),
        };
        let json = serde_json::to_string_pretty(&witness).expect("P1-11: JSON serialize witness");
        assert!(!json.is_empty());
        let decoded: TakeoverWitness = serde_json::from_str(&json).expect("JSON deserialize witness");
        let recomp = spec
            .compile(false, Some(&decoded.catalog_selection))
            .expect("recompile with catalog_selection");
        verify_takeover_zero_trust(&recomp, &decoded, 0).expect("P1-12: round-trip verify");

        // Run High-Fidelity Adversarial Simulation Range with F11 isolated ReceiverRunner!
        let sim = simulate_adversarial(&win_compiled, &min_res.policy);
        assert!(sim.passed, "{file} sim failed: {:?}", sim.failure_trace);
        assert!(sim.handoffs_executed >= 2);
    }
}

#[test]
fn regression_codex_v03_p0_3_monotone_splits_and_p1_13_post_crash_lookup() {
    // P0-3: Two split_handoff items targeting the same `(effect, from)` MUST monotonically refine
    // (never overwrite an earlier distinguishing tag back to the base observation!).
    let mut spec = load_contract("api-deprecation.toml");
    spec.catalog.push(mneme_gate::CatalogItemSpec {
        id: "second_split_same_state".into(),
        cost: 1,
        description: "same source state with 'redacted' tag".into(),
        enable_effect: None,
        split_handoff: Some(mneme_gate::SplitHandoffPatch {
            effect: "v1_handoff_to_v2".into(),
            from: "inflight_pre".into(),
            new_obs: "redacted".into(),
        }),
    });
    let both_on = vec![true, false, false, true];
    let compiled = spec.compile(false, Some(&both_on)).expect("compile both");
    // Because split tags compose as `redacted|inflight_receipt|redacted`, inflight_pre remains distinct from applied_pre (`redacted`)!
    let v = solve_handoff_exact(
        &compiled.model,
        &compiled.objective,
        HandoffSearchConfig::default(),
    )
    .expect("solve both");
    assert!(
        matches!(v, KernelVerdict::SafeWithPlan { .. }),
        "P0-3: monotone refinement MUST preserve feasibility when both splits are enabled, got {v:?}"
    );

    // P0-3 Recheck (Codex's 3-state same-tag counterexample):
    // Item 0 splits `a_pre` with tag `"tag"`, Item 1 splits `b_pre` with the SAME tag `"tag"`, `c_pre` unsplit.
    // Enabling BOTH Item 0 and Item 1 MUST keep `a_pre`, `b_pre`, `c_pre` pairwise distinct!
    let mut spec3 = load_contract("large-retire-20cap.toml");
    spec3.catalog[0].split_handoff.as_mut().expect("split0").new_obs = "tag".into();
    spec3.catalog[1].split_handoff.as_mut().expect("split1").new_obs = "tag".into();
    let mut sel3 = vec![false; spec3.catalog.len()];
    sel3[0] = true;
    sel3[1] = true;
    let c3 = spec3.compile(false, Some(&sel3)).expect("compile same-tag");
    assert!(
        matches!(
            solve_handoff_exact(&c3.model, &c3.objective, HandoffSearchConfig::default()).expect("solve same-tag"),
            KernelVerdict::SafeWithPlan { .. }
        ),
        "P0-3: identical tag strings on two distinct catalog items MUST remain strictly distinct!"
    );

    // P1-13: `@post_crash` states MUST have reverse mappings in `state_to_id`!
    let db = load_contract("db-primary-cutover.toml");
    let db_cc = db.compile(true, None).expect("compile cc");
    for s in &db_cc.id_to_state {
        assert!(
            db_cc.state_to_id.contains_key(s),
            "P1-13: missing state_to_id entry for '{s}'"
        );
    }
}

#[test]
fn textbook_lease_ttl_recovery_beats_zero_expiry_and_f13_zero_trust_witness() {
    let spec = load_contract("lease-ttl-recovery.toml");
    let compiled = spec.compile(false, None).expect("compile lease");

    let KernelVerdict::SafeWithPlan {
        worst_primary_cost,
        policy,
        ..
    } = solve(&compiled.model, &compiled.objective).expect("solve lease")
    else {
        panic!("expected win");
    };
    assert_eq!(worst_primary_cost, 7);

    // Valid F13 Zero-Trust Witness at now_ms = 1500 (strictly before lease expiry 2000 -> Collapsed to init_a)
    let witness = TakeoverWitness {
        contract_name: compiled.name.clone(),
        model_digest: compiled.model.digest(),
        catalog_selection: vec![],
        transferred_evidence: vec![EvidenceRecord {
            attribute: "reservation".into(),
            observed_state: "init_a".into(),
            observed_at_ms: 1000,
            valid_until_ms: Some(2000),
            finality: EvidenceFinality::SnapshotLeased,
            durable_exclusions: vec!["init_b".into()],
            drift_targets: vec!["init_a".into(), "init_b".into()],
        }],
        steps_already_used: 0,
        accumulated_residuals: ResidualVec([0; CONTRACT_DIM]),
        residual_caps: compiled.objective.residual_caps,
        max_steps: compiled.objective.max_steps,
        policy: policy.clone(),
        assumptions: compiled.model.assumptions.clone(),
    };

    // Fresh (now_ms = 1999 < 2000): reconstructed state = {init_a}
    let vt_fresh = verify_takeover_zero_trust(&compiled, &witness, 1999).expect("fresh takeover");
    assert_eq!(vt_fresh.reconstructed_states, vec!["init_a"]);

    // Strict M6 endpoint boundary: at now_ms == 2000 (remaining_slack == 0), lease IS EXPIRED,
    // yet durable_exclusion("init_b") still rules out init_b, preserving {init_a}!
    let vt_boundary =
        verify_takeover_zero_trust(&compiled, &witness, 2000).expect("boundary takeover");
    assert_eq!(vt_boundary.reconstructed_states, vec!["init_a"]);

    // Tampered model digest -> MUST REJECT (F13!)
    let mut tampered = witness.clone();
    tampered.model_digest.0[0] ^= 0xFF;
    assert!(matches!(
        verify_takeover_zero_trust(&compiled, &tampered, 1500),
        Err(TakeoverError::ModelDigestMismatch { .. })
    ));

    // Contradictory evidence -> fail-closed ContractViolation!
    let mut contra = witness.clone();
    contra.transferred_evidence.push(EvidenceRecord {
        attribute: "second_source".into(),
        observed_state: "init_b".into(),
        observed_at_ms: 1100,
        valid_until_ms: None,
        finality: EvidenceFinality::Terminal,
        durable_exclusions: vec![],
        drift_targets: vec![],
    });
    assert!(matches!(
        verify_takeover_zero_trust(&compiled, &contra, 1500),
        Err(TakeoverError::ContractViolation(_))
    ));
}
