//! M9a-v2 Release-Blocker Regression & Differential Verification Gate for `mneme-kernel`:
//! - Every M8.5 counterexample: F1–F14, B1–B8, 3.6, D2
//! - Probe A: O(2^H) diamond-chain DAG anti-blowup + 500-game exact verdict differential fuzzing
//!   (Shift-Normalized N1 Envelope vs independent Joint-K reference + N3 Backward + Pathwise + Bisim)
//! - Probe B: F11 adversarial handoff suite (all 4 Codex cases + smuggling rejection)
//! - F12 explicit horizon & stack-depth bound
//! - F13 canonical `ModelDigest` + reusable `N3Certificate::admits_envelope`
//! - Last Safe Exit (`viable_first_effects`) & Exact Catalog Minimizer (`minimize_handoff_catalog`)

use mneme_kernel::{
    AssumptionRef, BoundaryId, EffectId, EffectViability, GuardedEffect, HandoffSearchConfig,
    KernelModel, KernelVerdict, MAX_SAFE_HORIZON, MinimizeOutcome, ModelError, NodeId, Objective,
    ObsId, Policy, PolicyNode, ResidualVec, StateId, StateSet, StaticQueryError, StaticQueryModel,
    TransferCatalogItem, UnsolvableReason, VerifyError, ViewId, bisimulation_quotient,
    minimize_handoff_catalog, solve, solve_handoff_exact, solve_handoff_fixed_sender,
    solve_static_two_pass, static_observational_atom_quotient, verify_policy_n3,
    verify_policy_pathwise, viable_first_effects,
};
use std::collections::{BTreeMap, BTreeSet};

fn ss(n: usize, ids: &[u16]) -> StateSet {
    StateSet::from_states(n, ids.iter().map(|&i| StateId(i)))
}

fn sset(items: &[&str]) -> BTreeSet<String> {
    items.iter().map(|s| (*s).to_string()).collect()
}

fn oset(items: &[u16]) -> BTreeSet<ObsId> {
    items.iter().map(|&o| ObsId(o)).collect()
}

fn eff<const D: usize>(
    id: u16,
    label: &str,
    pre: StateSet,
    transitions: Vec<Vec<(ObsId, ResidualVec<D>, StateId)>>,
) -> GuardedEffect<D> {
    GuardedEffect {
        id: EffectId(id),
        label: label.into(),
        pre,
        transitions,
        handoff_boundary: None,
    }
}

fn handoff_eff<const D: usize>(
    id: u16,
    label: &str,
    boundary: u16,
    pre: StateSet,
    transitions: Vec<Vec<(ObsId, ResidualVec<D>, StateId)>>,
) -> GuardedEffect<D> {
    GuardedEffect {
        id: EffectId(id),
        label: label.into(),
        pre,
        transitions,
        handoff_boundary: Some(BoundaryId(boundary)),
    }
}

fn assert_dual_verified<const D: usize>(
    model: &KernelModel<D>,
    obj: &Objective<D>,
    policy: &Policy,
    expected_cost: u64,
) {
    let n3 = verify_policy_n3(model, obj, policy, Some(expected_cost)).expect("N3 verify");
    assert_eq!(n3.worst_primary_cost, expected_cost);
    let pw = verify_policy_pathwise(model, obj, policy, Some(expected_cost)).expect("pathwise");
    assert_eq!(pw.worst_primary_cost, expected_cost);
    assert_eq!(n3.max_residuals, pw.max_residuals);
    assert_eq!(n3.max_steps_used, pw.max_steps_used);
}

/// B1 / F3: 4-world swapped-fee bisimulation witness.
#[test]
fn regression_b1_f3_swapped_fee_bisimulation() {
    let e = eff(
        0,
        "e",
        ss(4, &[0, 1, 2, 3]),
        vec![
            vec![
                (ObsId(0), ResidualVec([0]), StateId(2)),
                (ObsId(0), ResidualVec([1]), StateId(3)),
            ],
            vec![
                (ObsId(0), ResidualVec([1]), StateId(2)),
                (ObsId(0), ResidualVec([0]), StateId(3)),
            ],
            vec![(ObsId(0), ResidualVec([0]), StateId(2))],
            vec![(ObsId(0), ResidualVec([0]), StateId(3))],
        ],
    );
    let fin = eff(
        1,
        "fin",
        ss(4, &[2, 3]),
        vec![
            vec![],
            vec![],
            vec![(ObsId(0), ResidualVec([1]), StateId(3))],
            vec![(ObsId(0), ResidualVec([0]), StateId(3))],
        ],
    );
    let model = KernelModel {
        num_states: 4,
        state_labels: vec!["X".into(), "Y".into(), "Z".into(), "G".into()],
        goal: ss(4, &[3]),
        effects: vec![e, fin],
        assumptions: vec![AssumptionRef {
            id: "A1".into(),
            description: "finite transition table".into(),
        }],
    };
    assert!(!model.is_obs_determined());

    let bisim = bisimulation_quotient(&model).expect("bisim");
    assert_ne!(bisim.state_to_block[0], bisim.state_to_block[1]);

    let obj_x = Objective {
        initial_belief: ss(4, &[0]),
        residual_caps: ResidualVec([1]),
        max_steps: 2,
        max_expanded_states: 1024,
    };
    match solve(&model, &obj_x).expect("solve X") {
        KernelVerdict::SafeWithPlan {
            worst_primary_cost,
            policy,
            assumptions,
        } => {
            assert_eq!(worst_primary_cost, 1);
            assert_eq!(assumptions.len(), 1);
            assert_dual_verified(&model, &obj_x, &policy, 1);
        }
        other => panic!("expected SafeWithPlan(1), got {other:?}"),
    }

    let obj_y_cap1 = Objective {
        initial_belief: ss(4, &[1]),
        residual_caps: ResidualVec([1]),
        max_steps: 2,
        max_expanded_states: 1024,
    };
    assert_eq!(
        solve(&model, &obj_y_cap1).expect("solve Y cap 1"),
        KernelVerdict::OverBudget {
            min_required_primary_cost: 2,
            cap: 1,
            assumptions: model.assumptions.clone(),
        }
    );
}

/// F2: 4-world XOR witness (zero marginal mutual information).
#[test]
fn regression_f2_xor_zero_marginal_mutual_info() {
    let q1 = eff(
        0,
        "q1",
        ss(5, &[0, 1, 2, 3, 4]),
        vec![
            vec![(ObsId(0), ResidualVec([1]), StateId(0))],
            vec![(ObsId(0), ResidualVec([1]), StateId(1))],
            vec![(ObsId(1), ResidualVec([1]), StateId(2))],
            vec![(ObsId(1), ResidualVec([1]), StateId(3))],
            vec![(ObsId(0), ResidualVec([1]), StateId(4))],
        ],
    );
    let q2 = eff(
        1,
        "q2",
        ss(5, &[0, 1, 2, 3, 4]),
        vec![
            vec![(ObsId(0), ResidualVec([1]), StateId(0))],
            vec![(ObsId(1), ResidualVec([1]), StateId(1))],
            vec![(ObsId(0), ResidualVec([1]), StateId(2))],
            vec![(ObsId(1), ResidualVec([1]), StateId(3))],
            vec![(ObsId(0), ResidualVec([1]), StateId(4))],
        ],
    );
    let a1 = eff(
        2,
        "a1",
        ss(5, &[0, 3]),
        vec![
            vec![(ObsId(0), ResidualVec([0]), StateId(4))],
            vec![],
            vec![],
            vec![(ObsId(0), ResidualVec([0]), StateId(4))],
            vec![],
        ],
    );
    let a2 = eff(
        3,
        "a2",
        ss(5, &[1, 2]),
        vec![
            vec![],
            vec![(ObsId(0), ResidualVec([0]), StateId(4))],
            vec![(ObsId(0), ResidualVec([0]), StateId(4))],
            vec![],
            vec![],
        ],
    );
    let model = KernelModel {
        num_states: 5,
        state_labels: vec![],
        goal: ss(5, &[4]),
        effects: vec![q1, q2, a1, a2],
        assumptions: vec![],
    };
    let obj = Objective {
        initial_belief: ss(5, &[0, 1, 2, 3]),
        residual_caps: ResidualVec([2]),
        max_steps: 3,
        max_expanded_states: 2048,
    };
    match solve(&model, &obj).expect("xor solve") {
        KernelVerdict::SafeWithPlan {
            worst_primary_cost,
            policy,
            ..
        } => {
            assert_eq!(worst_primary_cost, 2);
            assert_dual_verified(&model, &obj, &policy, 2);
        }
        other => panic!("expected SafeWithPlan(2), got {other:?}"),
    }
}

/// B2 / F4: Secondary cap (cost, fee) Bellman optimality.
#[test]
fn regression_b2_f4_secondary_cap_bellman() {
    let model = KernelModel {
        num_states: 3,
        state_labels: vec!["S".into(), "M".into(), "G".into()],
        goal: ss(3, &[2]),
        effects: vec![
            eff(
                0,
                "cheap_fee",
                ss(3, &[0]),
                vec![
                    vec![(ObsId(0), ResidualVec([1, 1]), StateId(1))],
                    vec![],
                    vec![],
                ],
            ),
            eff(
                1,
                "clean",
                ss(3, &[0]),
                vec![
                    vec![(ObsId(0), ResidualVec([2, 0]), StateId(2))],
                    vec![],
                    vec![],
                ],
            ),
            eff(
                2,
                "fin",
                ss(3, &[1]),
                vec![
                    vec![],
                    vec![(ObsId(0), ResidualVec([1, 1]), StateId(2))],
                    vec![],
                ],
            ),
        ],
        assumptions: vec![],
    };
    let obj = Objective {
        initial_belief: ss(3, &[0]),
        residual_caps: ResidualVec([10, 1]),
        max_steps: 3,
        max_expanded_states: 1024,
    };
    match solve(&model, &obj).expect("b2 solve") {
        KernelVerdict::SafeWithPlan {
            worst_primary_cost,
            policy,
            ..
        } => {
            assert_eq!(worst_primary_cost, 2);
            assert_dual_verified(&model, &obj, &policy, 2);
        }
        other => panic!("expected SafeWithPlan(2), got {other:?}"),
    }
}

/// B3 / B4 / F5: 4-world free-swap hidden residual (H=2 cost 2, H=3 drops to 1).
#[test]
fn regression_b3_b4_f5_hidden_residual_and_free_swap() {
    let model = KernelModel {
        num_states: 4,
        state_labels: vec!["S".into(), "X".into(), "Y".into(), "G".into()],
        goal: ss(4, &[3]),
        effects: vec![
            eff(
                0,
                "split",
                ss(4, &[0]),
                vec![
                    vec![
                        (ObsId(0), ResidualVec([1]), StateId(1)),
                        (ObsId(0), ResidualVec([0]), StateId(2)),
                    ],
                    vec![],
                    vec![],
                    vec![],
                ],
            ),
            eff(
                1,
                "swap",
                ss(4, &[1, 2]),
                vec![
                    vec![],
                    vec![(ObsId(0), ResidualVec([0]), StateId(2))],
                    vec![(ObsId(0), ResidualVec([0]), StateId(1))],
                    vec![],
                ],
            ),
            eff(
                2,
                "fin",
                ss(4, &[1, 2]),
                vec![
                    vec![],
                    vec![(ObsId(0), ResidualVec([1]), StateId(3))],
                    vec![(ObsId(0), ResidualVec([0]), StateId(3))],
                    vec![],
                ],
            ),
        ],
        assumptions: vec![],
    };

    let obj_h2 = Objective {
        initial_belief: ss(4, &[0]),
        residual_caps: ResidualVec([5]),
        max_steps: 2,
        max_expanded_states: 1024,
    };
    match solve(&model, &obj_h2).expect("H=2") {
        KernelVerdict::SafeWithPlan {
            worst_primary_cost,
            policy,
            ..
        } => {
            assert_eq!(worst_primary_cost, 2);
            assert_dual_verified(&model, &obj_h2, &policy, 2);
        }
        other => panic!("H=2 expected 2, got {other:?}"),
    }

    let obj_h3 = Objective {
        initial_belief: ss(4, &[0]),
        residual_caps: ResidualVec([5]),
        max_steps: 3,
        max_expanded_states: 1024,
    };
    match solve(&model, &obj_h3).expect("H=3") {
        KernelVerdict::SafeWithPlan {
            worst_primary_cost,
            policy,
            ..
        } => {
            assert_eq!(worst_primary_cost, 1);
            assert_dual_verified(&model, &obj_h3, &policy, 1);
        }
        other => panic!("H=3 expected 1 via free swap, got {other:?}"),
    }
}

/// B5 / F7: Shared budget across capability handoff (fee <= 1 makes S -(fee=1)-> M -(fee=1)-> G UNSOLVABLE).
#[test]
fn regression_b5_f7_shared_budget_handoff() {
    let model = KernelModel {
        num_states: 3,
        state_labels: vec!["Pre".into(), "Post".into(), "Goal".into()],
        goal: ss(3, &[2]),
        effects: vec![
            handoff_eff(
                0,
                "hand_off",
                0,
                ss(3, &[0]),
                vec![
                    vec![(ObsId(0), ResidualVec([1, 1]), StateId(1))],
                    vec![],
                    vec![],
                ],
            ),
            eff(
                1,
                "post_finish",
                ss(3, &[1]),
                vec![
                    vec![],
                    vec![(ObsId(0), ResidualVec([1, 1]), StateId(2))],
                    vec![],
                ],
            ),
        ],
        assumptions: vec![],
    };

    // Single-phase `solve()` MUST reject handoff model by construction!
    let obj_cap1 = Objective {
        initial_belief: ss(3, &[0]),
        residual_caps: ResidualVec([10, 1]),
        max_steps: 3,
        max_expanded_states: 1024,
    };
    assert_eq!(
        solve(&model, &obj_cap1),
        Err(ModelError::HandoffRequiresF11Solver {
            effect_id: EffectId(0),
            boundary: BoundaryId(0),
        })
    );

    // F11 handoff solver with fee cap 1 -> Unsolvable!
    assert!(matches!(
        solve_handoff_exact(&model, &obj_cap1, HandoffSearchConfig::default()).expect("cap1"),
        KernelVerdict::Unsolvable { .. }
    ));

    // With fee cap 2 -> SafeWithPlan(2)!
    let obj_cap2 = Objective {
        initial_belief: ss(3, &[0]),
        residual_caps: ResidualVec([10, 2]),
        max_steps: 3,
        max_expanded_states: 1024,
    };
    match solve_handoff_exact(&model, &obj_cap2, HandoffSearchConfig::default()).expect("cap2") {
        KernelVerdict::SafeWithPlan {
            worst_primary_cost,
            policy,
            ..
        } => {
            assert_eq!(worst_primary_cost, 2);
            assert_dual_verified(&model, &obj_cap2, &policy, 2);
        }
        other => panic!("expected SafeWithPlan(2), got {other:?}"),
    }
}

/// B6: 5-world Two-Pass Bellman static expected-cost witness ((6, 26) vs Gate-0's buggy (6, 27)).
#[test]
fn regression_b6_two_pass_expected_cost_bellman() {
    let model = StaticQueryModel {
        num_worlds: 5,
        legal_actions: vec![
            sset(&["a0"]),
            sset(&["a1"]),
            sset(&["a2"]),
            sset(&["a3"]),
            sset(&["a4"]),
        ],
        weights: None,
        queries: vec![
            (
                "Root".into(),
                1,
                vec![oset(&[0]), oset(&[0]), oset(&[0]), oset(&[1]), oset(&[1])],
            ),
            (
                "Direct".into(),
                4,
                vec![oset(&[0]), oset(&[1]), oset(&[2]), oset(&[0]), oset(&[0])],
            ),
            (
                "Isolate".into(),
                1,
                vec![oset(&[0]), oset(&[1]), oset(&[1]), oset(&[0]), oset(&[0])],
            ),
            (
                "Last".into(),
                5,
                vec![oset(&[0]), oset(&[0]), oset(&[0]), oset(&[0]), oset(&[1])],
            ),
        ],
    };
    let res = solve_static_two_pass(&model, &StateSet::full(5), 3)
        .expect("b6")
        .expect("solvable");
    assert_eq!(res.worst_cost, 6);
    assert_eq!(res.total_weighted_cost, 26);
    assert_eq!(res.total_weight, 5);
}

/// B7 + Static validation (unique query IDs, positive weight, partial belief/support).
#[test]
fn regression_b7_static_quotient_validation() {
    let dup_q = StaticQueryModel {
        num_worlds: 2,
        legal_actions: vec![sset(&["a"]), sset(&["b"])],
        weights: None,
        queries: vec![
            ("q".into(), 1, vec![oset(&[0]), oset(&[1])]),
            ("q".into(), 1, vec![oset(&[0]), oset(&[1])]),
        ],
    };
    assert_eq!(
        static_observational_atom_quotient(&dup_q, &StateSet::full(2)),
        Err(StaticQueryError::DuplicateQueryId("q".into()))
    );

    let zero_w = StaticQueryModel {
        num_worlds: 2,
        legal_actions: vec![sset(&["a"]), sset(&["a"])],
        weights: Some(vec![0, 0]),
        queries: vec![("q".into(), 1, vec![oset(&[0]), oset(&[1])])],
    };
    assert_eq!(
        solve_static_two_pass(&zero_w, &StateSet::full(2), 2),
        Err(StaticQueryError::ZeroTotalWeight)
    );
}

/// B8 / F12: Validation, checked u64::MAX overflow rejection, and horizon bound.
#[test]
fn regression_b8_f12_validation_overflow_and_horizon() {
    let model = KernelModel {
        num_states: 2,
        state_labels: vec![],
        goal: ss(2, &[1]),
        effects: vec![eff(
            0,
            "huge",
            ss(2, &[0]),
            vec![vec![(ObsId(0), ResidualVec([u64::MAX]), StateId(1))], vec![]],
        )],
        assumptions: vec![],
    };

    // Horizon exceeding MAX_SAFE_HORIZON rejected cleanly (stack safety!)
    let bad_h = Objective {
        initial_belief: ss(2, &[0]),
        residual_caps: ResidualVec([u64::MAX]),
        max_steps: MAX_SAFE_HORIZON + 1,
        max_expanded_states: 64,
    };
    assert_eq!(
        solve(&model, &bad_h),
        Err(ModelError::HorizonExceedsLimit {
            horizon: MAX_SAFE_HORIZON + 1,
            limit: MAX_SAFE_HORIZON
        })
    );

    // 2 steps of u64::MAX overflows -> MUST be Unsolvable (never saturated!)
    let model_ov = KernelModel {
        num_states: 3,
        state_labels: vec![],
        goal: ss(3, &[2]),
        effects: vec![
            eff(
                0,
                "s1",
                ss(3, &[0]),
                vec![
                    vec![(ObsId(0), ResidualVec([u64::MAX]), StateId(1))],
                    vec![],
                    vec![],
                ],
            ),
            eff(
                1,
                "s2",
                ss(3, &[1]),
                vec![
                    vec![],
                    vec![(ObsId(0), ResidualVec([1]), StateId(2))],
                    vec![],
                ],
            ),
        ],
        assumptions: vec![],
    };
    let obj_ov = Objective {
        initial_belief: ss(3, &[0]),
        residual_caps: ResidualVec([u64::MAX]),
        max_steps: 3,
        max_expanded_states: 256,
    };
    assert!(matches!(
        solve(&model_ov, &obj_ov).expect("overflow check"),
        KernelVerdict::Unsolvable { .. }
    ));

    // F12: Verifier explicitly rejects policy whose steps exceed `max_steps`
    let pol = Policy {
        root: NodeId(1),
        nodes: vec![
            PolicyNode::Done,
            PolicyNode::Effect {
                effect_id: EffectId(0),
                branches: BTreeMap::from([(ObsId(0), NodeId(0))]),
            },
        ],
        receiver_roots: BTreeMap::new(),
    };
    let obj_h0 = Objective {
        initial_belief: ss(2, &[0]),
        residual_caps: ResidualVec([u64::MAX]),
        max_steps: 0,
        max_expanded_states: 64,
    };
    assert!(matches!(
        verify_policy_n3(&model, &obj_h0, &pol, None),
        Err(VerifyError::StepHorizonExceeded {
            required_steps: 1,
            max_steps: 0,
            ..
        })
    ));
    assert!(matches!(
        verify_policy_pathwise(&model, &obj_h0, &pol, None),
        Err(VerifyError::StepHorizonExceeded {
            required_steps: 1,
            max_steps: 0,
            ..
        })
    ));
}

/// F9 / D2: Intentional lease expiry with directional drift beats zero-expiry (`7 < 11`).
#[test]
fn regression_f9_d2_intentional_expiry_beats_zero_expiry() {
    // States: 0=(ResA, fresh), 1=(ResB, fresh), 2=(ResA, exp), 3=(Rel, exp), 4=Goal
    // Wait: simpler exact encoding of D2:
    //   0=Init_A, 1=Init_B, 2=A_expired, 3=Rel_expired, 4=B_confirmed, 5=G
    //   `fast_check` (cost 1): 0->(o0)0, 1->(o1)4  (distinguishes A vs B cheaply, TTL short)
    //   `slow_safe` (cost 11): 0->(o0)5, 1->(o0)5  (zero-expiry safe fallback)
    //   `let_expire_recheck` (cost 6): 0->(o0)2, 0->(o1)3  (directional drift ResA -> {ResA, Rel}, NEVER ResB!)
    //   `finish_A` (cost 0): 2->5, `finish_Rel` (cost 0): 3->5, `finish_B` (cost 0): 4->5
    let model = KernelModel {
        num_states: 6,
        state_labels: vec![],
        goal: ss(6, &[5]),
        effects: vec![
            eff(
                0,
                "fast_check",
                ss(6, &[0, 1]),
                vec![
                    vec![(ObsId(0), ResidualVec([1]), StateId(0))],
                    vec![(ObsId(1), ResidualVec([1]), StateId(4))],
                    vec![],
                    vec![],
                    vec![],
                    vec![],
                ],
            ),
            eff(
                1,
                "zero_expiry_slow",
                ss(6, &[0, 1]),
                vec![
                    vec![(ObsId(0), ResidualVec([11]), StateId(5))],
                    vec![(ObsId(0), ResidualVec([11]), StateId(5))],
                    vec![],
                    vec![],
                    vec![],
                    vec![],
                ],
            ),
            eff(
                2,
                "expire_and_recheck",
                ss(6, &[0]),
                vec![
                    vec![
                        (ObsId(0), ResidualVec([6]), StateId(2)),
                        (ObsId(1), ResidualVec([6]), StateId(3)),
                    ],
                    vec![],
                    vec![],
                    vec![],
                    vec![],
                    vec![],
                ],
            ),
            eff(
                3,
                "fin_a",
                ss(6, &[2]),
                vec![
                    vec![],
                    vec![],
                    vec![(ObsId(0), ResidualVec([0]), StateId(5))],
                    vec![],
                    vec![],
                    vec![],
                ],
            ),
            eff(
                4,
                "fin_rel",
                ss(6, &[3]),
                vec![
                    vec![],
                    vec![],
                    vec![],
                    vec![(ObsId(0), ResidualVec([0]), StateId(5))],
                    vec![],
                    vec![],
                ],
            ),
            eff(
                5,
                "fin_b",
                ss(6, &[4]),
                vec![
                    vec![],
                    vec![],
                    vec![],
                    vec![],
                    vec![(ObsId(0), ResidualVec([0]), StateId(5))],
                    vec![],
                ],
            ),
        ],
        assumptions: vec![],
    };
    let obj = Objective {
        initial_belief: ss(6, &[0, 1]),
        residual_caps: ResidualVec([12]),
        max_steps: 4,
        max_expanded_states: 1024,
    };
    match solve(&model, &obj).expect("D2") {
        KernelVerdict::SafeWithPlan {
            worst_primary_cost,
            policy,
            ..
        } => {
            assert_eq!(worst_primary_cost, 7);
            assert_dual_verified(&model, &obj, &policy, 7);
        }
        other => panic!("D2 expected 7, got {other:?}"),
    }
}

/// Probe A (Part 1): Diamond observation chain of horizon H=20 (2^20 = 1,048,576 paths!)
/// MUST materialize O(H) DAG nodes (21 nodes!) and verify linearly with N3!
#[test]
fn probe_a_diamond_chain_dag_linear_nodes_not_exponential() {
    let h: usize = 20;
    let num_states = h + 1;
    let mut transitions = vec![vec![]; num_states];
    let mut pre_ids = Vec::new();
    for (s, slot) in transitions.iter_mut().enumerate().take(h) {
        pre_ids.push(s as u16);
        *slot = vec![
            (ObsId(0), ResidualVec([1]), StateId((s + 1) as u16)),
            (ObsId(1), ResidualVec([1]), StateId((s + 1) as u16)),
        ];
    }
    let model = KernelModel {
        num_states,
        state_labels: vec![],
        goal: ss(num_states, &[h as u16]),
        effects: vec![eff(0, "step", ss(num_states, &pre_ids), transitions)],
        assumptions: vec![],
    };
    let obj = Objective {
        initial_belief: ss(num_states, &[0]),
        residual_caps: ResidualVec([h as u64]),
        max_steps: h as u16,
        max_expanded_states: 512,
    };

    match solve(&model, &obj).expect("diamond") {
        KernelVerdict::SafeWithPlan {
            worst_primary_cost,
            policy,
            ..
        } => {
            assert_eq!(worst_primary_cost, h as u64);
            assert_eq!(
                policy.nodes.len(),
                h + 1,
                "DAG policy MUST stay strictly linear O(H), not O(2^H)!"
            );
            let cert = verify_policy_n3(&model, &obj, &policy, Some(h as u64)).expect("N3 H=20");
            assert_eq!(cert.nodes_verified, h + 1);
            assert_eq!(cert.max_steps_used, h as u16);
        }
        other => panic!("expected SafeWithPlan(20), got {other:?}"),
    }
}

/// Probe B: F11 Adversarial Handoff Suite (ALL 4 Codex cases + Smuggling Rejection!).
#[test]
fn probe_b_f11_adversarial_handoff_all_4_cases_and_smuggling() {
    // States: 0=A_pre, 1=B_pre, 2=A_post, 3=B_post, 4=Goal
    let obs_priv = eff(
        0,
        "obs_priv",
        ss(5, &[0, 1]),
        vec![
            vec![(ObsId(0), ResidualVec([1]), StateId(0))],
            vec![(ObsId(1), ResidualVec([1]), StateId(1))],
            vec![],
            vec![],
            vec![],
        ],
    );
    let hand_off_redacted = handoff_eff(
        1,
        "hand_off_redacted",
        0,
        ss(5, &[0, 1]),
        vec![
            vec![(ObsId(0), ResidualVec([1]), StateId(2))],
            vec![(ObsId(0), ResidualVec([1]), StateId(3))],
            vec![],
            vec![],
            vec![],
        ],
    );
    let finish_a = eff(
        2,
        "finish_A",
        ss(5, &[2]),
        vec![
            vec![],
            vec![],
            vec![(ObsId(0), ResidualVec([1]), StateId(4))],
            vec![],
            vec![],
        ],
    );
    let finish_b = eff(
        3,
        "finish_B",
        ss(5, &[3]),
        vec![
            vec![],
            vec![],
            vec![],
            vec![(ObsId(0), ResidualVec([1]), StateId(4))],
            vec![],
        ],
    );

    // Case 1: Redacted A/B with disjoint finishes -> MUST LOSE under F11!
    let model_case1 = KernelModel {
        num_states: 5,
        state_labels: vec![
            "A_pre".into(),
            "B_pre".into(),
            "A_post".into(),
            "B_post".into(),
            "G".into(),
        ],
        goal: ss(5, &[4]),
        effects: vec![
            obs_priv.clone(),
            hand_off_redacted.clone(),
            finish_a.clone(),
            finish_b.clone(),
        ],
        assumptions: vec![],
    };
    let obj = Objective {
        initial_belief: ss(5, &[0, 1]),
        residual_caps: ResidualVec([10]),
        max_steps: 4,
        max_expanded_states: 1024,
    };
    assert_eq!(
        solve_handoff_exact(&model_case1, &obj, HandoffSearchConfig::default()).expect("case1"),
        KernelVerdict::Unsolvable {
            reason: UnsolvableReason::HandoffReceiverUniformityInfeasible,
            witness_states: vec![StateId(0), StateId(1)],
            assumptions: vec![],
        }
    );

    // Explicitly try to smuggle sender history via `PolicyNode::Effect` on the handoff effect -> MUST BE REJECTED!
    let smuggle_policy = Policy {
        root: NodeId(5),
        nodes: vec![
            PolicyNode::Done,
            PolicyNode::Effect {
                effect_id: EffectId(2),
                branches: BTreeMap::from([(ObsId(0), NodeId(0))]),
            },
            PolicyNode::Effect {
                effect_id: EffectId(3),
                branches: BTreeMap::from([(ObsId(0), NodeId(0))]),
            },
            PolicyNode::Effect {
                effect_id: EffectId(1), // Illegal bypass of PolicyNode::Handoff!
                branches: BTreeMap::from([(ObsId(0), NodeId(1))]),
            },
            PolicyNode::Effect {
                effect_id: EffectId(1), // Illegal bypass of PolicyNode::Handoff!
                branches: BTreeMap::from([(ObsId(0), NodeId(2))]),
            },
            PolicyNode::Effect {
                effect_id: EffectId(0),
                branches: BTreeMap::from([(ObsId(0), NodeId(3)), (ObsId(1), NodeId(4))]),
            },
        ],
        receiver_roots: BTreeMap::new(),
    };
    assert!(matches!(
        verify_policy_n3(&model_case1, &obj, &smuggle_policy, None),
        Err(VerifyError::HandoffEffectMustUseHandoffNode {
            effect_id: EffectId(1),
            boundary: BoundaryId(0),
            ..
        })
    ));
    assert!(matches!(
        verify_policy_pathwise(&model_case1, &obj, &smuggle_policy, None),
        Err(VerifyError::HandoffEffectMustUseHandoffNode {
            effect_id: EffectId(1),
            boundary: BoundaryId(0),
            ..
        })
    ));

    // Case 2: Same redacted handoff, WITH a common finish -> MUST WIN!
    let finish_common = eff(
        4,
        "finish_common",
        ss(5, &[2, 3]),
        vec![
            vec![],
            vec![],
            vec![(ObsId(0), ResidualVec([2]), StateId(4))],
            vec![(ObsId(0), ResidualVec([2]), StateId(4))],
            vec![],
        ],
    );
    let mut model_case2 = model_case1.clone();
    model_case2.effects.push(finish_common);
    match solve_handoff_exact(&model_case2, &obj, HandoffSearchConfig::default()).expect("case2") {
        KernelVerdict::SafeWithPlan {
            worst_primary_cost,
            policy,
            ..
        } => {
            assert_eq!(worst_primary_cost, 3); // direct hand_off(1) + finish_common(2)
            assert_dual_verified(&model_case2, &obj, &policy, 3);
        }
        other => panic!("case2 expected SafeWithPlan(3), got {other:?}"),
    }

    // Case 3: Disjoint finishes, WITH 1-bit distinguishing handoff view (0->View0, 1->View1) -> MUST WIN!
    let hand_off_1bit = handoff_eff(
        1,
        "hand_off_1bit",
        0,
        ss(5, &[0, 1]),
        vec![
            vec![(ObsId(0), ResidualVec([1]), StateId(2))],
            vec![(ObsId(1), ResidualVec([1]), StateId(3))],
            vec![],
            vec![],
            vec![],
        ],
    );
    let model_case3 = KernelModel {
        num_states: 5,
        state_labels: model_case1.state_labels.clone(),
        goal: ss(5, &[4]),
        effects: vec![obs_priv, hand_off_1bit, finish_a, finish_b],
        assumptions: vec![],
    };
    match solve_handoff_exact(&model_case3, &obj, HandoffSearchConfig::default()).expect("case3") {
        KernelVerdict::SafeWithPlan {
            worst_primary_cost,
            policy,
            ..
        } => {
            assert_eq!(worst_primary_cost, 2);
            assert!(policy.receiver_roots.contains_key(&(BoundaryId(0), ViewId(0))));
            assert!(policy.receiver_roots.contains_key(&(BoundaryId(0), ViewId(1))));
            assert_dual_verified(&model_case3, &obj, &policy, 2);
        }
        other => panic!("case3 expected SafeWithPlan(2), got {other:?}"),
    }

    // Case 4: Same receiver view `z=0`, DIFFERENT hidden sender depths (branch A takes 2 sender steps,
    // branch B takes 1 sender step before `hand_off(z=0)`). Receiver needs 2 steps to finish.
    // Total horizon H=3 -> branch A needs 2+1+2=5? Wait: let's make branch A take 1 extra step:
    //   Start at 0: obs_split -> o0: state 1 (step 1), o1: state 2 (step 1)
    //   Branch o0: immediate hand_off(z0) -> state 3 (step 2)
    //   Branch o1: prep -> state 2b (step 2) -> hand_off(z0) -> state 3 (step 3)
    //   Receiver at state 3 needs 1 step -> Goal!
    //   With H=3: o0 takes 3 steps (OK), o1 takes 4 steps (EXCEEDS H=3!) -> MUST REJECT!
    //   With H=4: BOTH succeed!
    let model_case4 = KernelModel {
        num_states: 5,
        state_labels: vec!["S".into(), "A".into(), "B".into(), "Post".into(), "G".into()],
        goal: ss(5, &[4]),
        effects: vec![
            eff(
                0,
                "split",
                ss(5, &[0]),
                vec![
                    vec![
                        (ObsId(0), ResidualVec([1]), StateId(1)),
                        (ObsId(1), ResidualVec([1]), StateId(2)),
                    ],
                    vec![],
                    vec![],
                    vec![],
                    vec![],
                ],
            ),
            eff(
                1,
                "prep_b",
                ss(5, &[2]),
                vec![
                    vec![],
                    vec![],
                    vec![(ObsId(0), ResidualVec([1]), StateId(1))], // merges physically to state 1 after extra step!
                    vec![],
                    vec![],
                ],
            ),
            handoff_eff(
                2,
                "hand_off",
                0,
                ss(5, &[1]),
                vec![
                    vec![],
                    vec![(ObsId(0), ResidualVec([1]), StateId(3))],
                    vec![],
                    vec![],
                    vec![],
                ],
            ),
            eff(
                3,
                "post_fin",
                ss(5, &[3]),
                vec![
                    vec![],
                    vec![],
                    vec![],
                    vec![(ObsId(0), ResidualVec([1]), StateId(4))],
                    vec![],
                ],
            ),
        ],
        assumptions: vec![],
    };
    // Sender policy: split -> (o0: hand_off, o1: prep_b -> hand_off)
    let sender_case4 = Policy {
        root: NodeId(2),
        nodes: vec![
            PolicyNode::Handoff {
                effect_id: EffectId(2),
                boundary: BoundaryId(0),
            },
            PolicyNode::Effect {
                effect_id: EffectId(1),
                branches: BTreeMap::from([(ObsId(0), NodeId(0))]),
            },
            PolicyNode::Effect {
                effect_id: EffectId(0),
                branches: BTreeMap::from([(ObsId(0), NodeId(0)), (ObsId(1), NodeId(1))]),
            },
        ],
        receiver_roots: BTreeMap::new(),
    };
    let obj_h3 = Objective {
        initial_belief: ss(5, &[0]),
        residual_caps: ResidualVec([10]),
        max_steps: 3,
        max_expanded_states: 512,
    };
    assert!(matches!(
        solve_handoff_fixed_sender(&model_case4, &obj_h3, &sender_case4).expect("c4 h3"),
        KernelVerdict::Unsolvable { .. }
    ));

    let obj_h4 = Objective {
        initial_belief: ss(5, &[0]),
        residual_caps: ResidualVec([10]),
        max_steps: 4,
        max_expanded_states: 512,
    };
    match solve_handoff_fixed_sender(&model_case4, &obj_h4, &sender_case4).expect("c4 h4") {
        KernelVerdict::SafeWithPlan {
            worst_primary_cost,
            policy,
            ..
        } => {
            assert_eq!(worst_primary_cost, 4);
            assert_dual_verified(&model_case4, &obj_h4, &policy, 4);
        }
        other => panic!("case4 H=4 expected SafeWithPlan(4), got {other:?}"),
    }
}

/// F13: Canonical `ModelDigest` invariance + reusable `N3Certificate::admits_envelope`.
#[test]
fn regression_f13_model_digest_and_reusable_certificate() {
    let m1 = KernelModel {
        num_states: 2,
        state_labels: vec!["Init".into(), "Goal".into()],
        goal: ss(2, &[1]),
        effects: vec![eff(
            0,
            "act",
            ss(2, &[0]),
            vec![vec![(ObsId(0), ResidualVec([3, 1]), StateId(1))], vec![]],
        )],
        assumptions: vec![],
    };
    let mut m2 = m1.clone();
    m2.state_labels = vec!["RenamedA".into(), "RenamedB".into()];
    m2.effects[0].label = "renamed_act".into();
    assert_eq!(m1.digest(), m2.digest(), "diagnostic labels must not change semantic digest");

    let mut m3 = m1.clone();
    m3.effects[0].transitions[0][0].1 = ResidualVec([4, 1]);
    assert_ne!(m1.digest(), m3.digest(), "semantic cost change MUST alter digest");

    let obj = Objective {
        initial_belief: ss(2, &[0]),
        residual_caps: ResidualVec([10, 5]),
        max_steps: 3,
        max_expanded_states: 128,
    };
    let KernelVerdict::SafeWithPlan { policy, .. } = solve(&m1, &obj).expect("solve") else {
        panic!("expected win");
    };
    let cert = verify_policy_n3(&m1, &obj, &policy, Some(3)).expect("N3 cert");
    // Reusable takeover check: incoming state 0 with already-spent (steps=2, cost=7, fee=4) fits (2+1<=3, 7+3<=10, 4+1<=5)!
    let (w, _, st) = cert
        .admits_envelope(&[(StateId(0), 2, ResidualVec([7, 4]))], &ResidualVec([10, 5]), 3)
        .expect("admitted");
    assert_eq!(w, 10);
    assert_eq!(st, 3);

    // Incoming spent fee=5 -> 5+1=6 > 5 -> MUST reject!
    assert!(matches!(
        cert.admits_envelope(&[(StateId(0), 2, ResidualVec([7, 5]))], &ResidualVec([10, 5]), 3),
        Err(VerifyError::ResidualCapExceeded { .. })
    ));
}

/// Last Safe Exit (`viable_first_effects`) + Exact Minimal Sufficient Handoff (`minimize_handoff_catalog`).
#[test]
fn gatekeeper_last_safe_exit_and_exact_catalog_minimization() {
    // 0=Uncertain, 1=SafeState, 2=Doomed, 3=Goal
    let model = KernelModel {
        num_states: 4,
        state_labels: vec!["Init".into(), "Checked".into(), "Doomed".into(), "G".into()],
        goal: ss(4, &[3]),
        effects: vec![
            eff(
                0,
                "inspect_replica",
                ss(4, &[0]),
                vec![
                    vec![(ObsId(0), ResidualVec([1]), StateId(1))],
                    vec![],
                    vec![],
                    vec![],
                ],
            ),
            eff(
                1,
                "drop_old_primary_early", // Guard holds, yet destroys ALL winning continuations!
                ss(4, &[0]),
                vec![
                    vec![(ObsId(0), ResidualVec([1]), StateId(2))],
                    vec![],
                    vec![],
                    vec![],
                ],
            ),
            eff(
                2,
                "promote_safely",
                ss(4, &[1]),
                vec![
                    vec![],
                    vec![(ObsId(0), ResidualVec([2]), StateId(3))],
                    vec![],
                    vec![],
                ],
            ),
        ],
        assumptions: vec![],
    };
    let obj = Objective {
        initial_belief: ss(4, &[0]),
        residual_caps: ResidualVec([5]),
        max_steps: 3,
        max_expanded_states: 256,
    };
    let reports = viable_first_effects(&model, &obj, HandoffSearchConfig::default()).expect("gate");
    assert_eq!(reports[0].viability, EffectViability::Safe { worst_primary_cost: 3 });
    assert_eq!(reports[1].viability, EffectViability::LastSafeExitViolation);
    assert_eq!(reports[2].viability, EffectViability::GuardViolated);

    // Exact catalog minimizer over 3 candidate transfer/capability items:
    // item 0 (cost 1): transfer distinguishing bit -> makes handoff succeed!
    // item 1 (cost 5): retain expensive legacy query -> also suffices, more expensive
    // item 2 (cost 2): irrelevant metadata -> doesn't help
    let items = vec![
        TransferCatalogItem {
            id: "transfer_terminal_bit".into(),
            cost: 1,
            description: "1-bit terminal receipt".into(),
        },
        TransferCatalogItem {
            id: "retain_legacy_inspect".into(),
            cost: 5,
            description: "keep legacy API".into(),
        },
        TransferCatalogItem {
            id: "transfer_noise_tag".into(),
            cost: 2,
            description: "irrelevant tag".into(),
        },
    ];
    let handoff_obj = Objective {
        initial_belief: ss(5, &[0, 1]),
        residual_caps: ResidualVec([10]),
        max_steps: 4,
        max_expanded_states: 512,
    };
    let MinimizeOutcome::Optimal(res) = minimize_handoff_catalog::<1, ModelError, _>(
        &items,
        &handoff_obj,
        HandoffSearchConfig::default(),
        |sel| {
            let has_bit = sel[0];
            let has_legacy = sel[1];
            let ho_obs_b = if has_bit { ObsId(1) } else { ObsId(0) };
            let mut effects = vec![
                handoff_eff(
                    0,
                    "hand_off",
                    0,
                    ss(5, &[0, 1]),
                    vec![
                        vec![(ObsId(0), ResidualVec([1]), StateId(2))],
                        vec![(ho_obs_b, ResidualVec([1]), StateId(3))],
                        vec![],
                        vec![],
                        vec![],
                    ],
                ),
                eff(
                    1,
                    "finish_A",
                    ss(5, &[2]),
                    vec![
                        vec![],
                        vec![],
                        vec![(ObsId(0), ResidualVec([1]), StateId(4))],
                        vec![],
                        vec![],
                    ],
                ),
                eff(
                    2,
                    "finish_B",
                    ss(5, &[3]),
                    vec![
                        vec![],
                        vec![],
                        vec![],
                        vec![(ObsId(0), ResidualVec([1]), StateId(4))],
                        vec![],
                    ],
                ),
            ];
            if has_legacy {
                effects.push(eff(
                    3,
                    "legacy_inspect",
                    ss(5, &[2, 3]),
                    vec![
                        vec![],
                        vec![],
                        vec![(ObsId(0), ResidualVec([2]), StateId(2))],
                        vec![(ObsId(1), ResidualVec([2]), StateId(3))],
                        vec![],
                    ],
                ));
            }
            Ok(KernelModel {
                num_states: 5,
                state_labels: vec![],
                goal: ss(5, &[4]),
                effects,
                assumptions: vec![],
            })
        },
    )
    .expect("minimize") else {
        panic!("expected MinimizeOutcome::Optimal");
    };

    assert_eq!(res.chosen_ids, vec!["transfer_terminal_bit"]);
    assert_eq!(res.total_catalog_cost, 1);
    assert_eq!(res.subsets_refuted, 1); // empty subset refuted!
}

/// Codex v0.3.0 Audit P0 Regressions:
/// - P0-1: Sender belief-preserving free swap before handoff MUST NOT be pruned (cost 1 < 2)!
/// - P0-2: Truncated sender policy budget MUST return `SolverBudgetExceeded` (never fake optimal)!
/// - P0-5: Forced handoff from a goal state into a doomed state MUST NOT short-circuit `SafeDirect`!
#[test]
fn regression_codex_v03_audit_p0_1_p0_2_p0_5() {
    // P0-1: F5 free swap before handoff!
    // 0=S, 1=X_pre, 2=Y_pre, 3=X_post, 4=Y_post, 5=G
    let model_p01 = KernelModel {
        num_states: 6,
        state_labels: vec![],
        goal: ss(6, &[5]),
        effects: vec![
            eff(
                0,
                "split",
                ss(6, &[0]),
                vec![
                    vec![
                        (ObsId(0), ResidualVec([1]), StateId(1)),
                        (ObsId(0), ResidualVec([0]), StateId(2)),
                    ],
                    vec![],
                    vec![],
                    vec![],
                    vec![],
                    vec![],
                ],
            ),
            eff(
                1,
                "free_swap",
                ss(6, &[1, 2]),
                vec![
                    vec![],
                    vec![(ObsId(0), ResidualVec([0]), StateId(2))],
                    vec![(ObsId(0), ResidualVec([0]), StateId(1))],
                    vec![],
                    vec![],
                    vec![],
                ],
            ),
            handoff_eff(
                2,
                "hand_off_finish",
                0,
                ss(6, &[1, 2]),
                vec![
                    vec![],
                    vec![(ObsId(0), ResidualVec([1]), StateId(5))],
                    vec![(ObsId(0), ResidualVec([0]), StateId(5))],
                    vec![],
                    vec![],
                    vec![],
                ],
            ),
        ],
        assumptions: vec![],
    };
    let obj_p01 = Objective {
        initial_belief: ss(6, &[0]),
        residual_caps: ResidualVec([5]),
        max_steps: 3,
        max_expanded_states: 1024,
    };
    match solve_handoff_exact(&model_p01, &obj_p01, HandoffSearchConfig::default()).expect("p01") {
        KernelVerdict::SafeWithPlan {
            worst_primary_cost,
            policy,
            ..
        } => {
            assert_eq!(worst_primary_cost, 1, "P0-1: free_swap before handoff MUST achieve cost 1");
            assert_dual_verified(&model_p01, &obj_p01, &policy, 1);
        }
        other => panic!("P0-1 expected SafeWithPlan(1), got {other:?}"),
    }

    // P0-2: Truncating `max_sender_policies = 1` MUST fail closed with `SolverBudgetExceeded`!
    let tiny_cfg = HandoffSearchConfig {
        max_sender_steps: 3,
        max_sender_policies: 1,
    };
    assert!(matches!(
        solve_handoff_exact(&model_p01, &obj_p01, tiny_cfg).expect("p02"),
        KernelVerdict::SolverBudgetExceeded { .. }
    ));

    // P0-5: Initial belief is ALREADY in `goal` (state 0), yet forcing `doomed_handoff` sends 0 -> 1 (non-goal dead end)!
    let model_p05 = KernelModel {
        num_states: 2,
        state_labels: vec!["AlreadyGoal".into(), "Doomed".into()],
        goal: ss(2, &[0]),
        effects: vec![handoff_eff(
            0,
            "doomed_handoff",
            0,
            ss(2, &[0]),
            vec![vec![(ObsId(0), ResidualVec([1]), StateId(1))], vec![]],
        )],
        assumptions: vec![],
    };
    let obj_p05 = Objective {
        initial_belief: ss(2, &[0]),
        residual_caps: ResidualVec([5]),
        max_steps: 2,
        max_expanded_states: 128,
    };
    let gate = viable_first_effects(&model_p05, &obj_p05, HandoffSearchConfig::default()).expect("p05 gate");
    assert_eq!(
        gate[0].viability,
        EffectViability::LastSafeExitViolation,
        "P0-5: forced doomed handoff from goal state MUST be LastSafeExitViolation, not Safe(0)!"
    );

    // P1-9: Unreachable state `B` with a cyclic policy branch MUST NOT make N3 disagree with Pathwise!
    // States: 0=A, 1=B, 2=Goal; effect pre={0,1}: 0-(o0,1)->2, 1-(o1,1)->1
    let model_p19 = KernelModel {
        num_states: 3,
        state_labels: vec!["A".into(), "B".into(), "G".into()],
        goal: ss(3, &[2]),
        effects: vec![eff(
            0,
            "act",
            ss(3, &[0, 1]),
            vec![
                vec![(ObsId(0), ResidualVec([1]), StateId(2))],
                vec![(ObsId(1), ResidualVec([1]), StateId(1))],
                vec![],
            ],
        )],
        assumptions: vec![],
    };
    let obj_p19 = Objective {
        initial_belief: ss(3, &[0]), // B is unreachable!
        residual_caps: ResidualVec([5]),
        max_steps: 2,
        max_expanded_states: 64,
    };
    let pol_p19 = Policy {
        root: NodeId(1),
        nodes: vec![
            PolicyNode::Done,
            PolicyNode::Effect {
                effect_id: EffectId(0),
                // Branch o1 (only emitted by unreachable B) points back to root NodeId(1)!
                branches: BTreeMap::from([(ObsId(0), NodeId(0)), (ObsId(1), NodeId(1))]),
            },
        ],
        receiver_roots: BTreeMap::new(),
    };
    assert_dual_verified(&model_p19, &obj_p19, &pol_p19, 1);

    // Recheck Regression #1: Exact `max_sender_policies = 1` with exactly 1 valid handoff policy MUST NOT falsely truncate!
    let model_exact1 = KernelModel {
        num_states: 2,
        state_labels: vec!["Pre".into(), "G".into()],
        goal: ss(2, &[1]),
        effects: vec![handoff_eff(
            0,
            "only_handoff",
            0,
            ss(2, &[0]),
            vec![vec![(ObsId(0), ResidualVec([1]), StateId(1))], vec![]],
        )],
        assumptions: vec![],
    };
    let obj_exact1 = Objective {
        initial_belief: ss(2, &[0]),
        residual_caps: ResidualVec([5]),
        max_steps: 2,
        max_expanded_states: 64,
    };
    let cfg_exact1 = HandoffSearchConfig {
        max_sender_steps: 1,
        max_sender_policies: 1,
    };
    assert!(matches!(
        solve_handoff_exact(&model_exact1, &obj_exact1, cfg_exact1).expect("exact1"),
        KernelVerdict::SafeWithPlan {
            worst_primary_cost: 1,
            ..
        }
    ));
}

/// Independent naive Joint-K reference oracle (for Probe A 500-game differential fuzzing).
fn ref_joint_k_oracle<const D: usize>(
    model: &KernelModel<D>,
    obj: &Objective<D>,
) -> Option<u64> {
    if obj.initial_belief.is_subset_of(&model.goal) {
        return Some(0);
    }
    type K<const N: usize> = Vec<(StateId, Vec<ResidualVec<N>>)>;
    fn norm<const N: usize>(raw: BTreeMap<StateId, BTreeSet<ResidualVec<N>>>) -> K<N> {
        let mut out = Vec::new();
        for (s, vecs) in raw {
            let mut kept: Vec<ResidualVec<N>> = Vec::new();
            for v in vecs.into_iter().rev() {
                if !kept.iter().any(|u| v.leq(u)) {
                    kept.push(v);
                }
            }
            out.push((s, kept));
        }
        out
    }
    let mut init_raw: BTreeMap<StateId, BTreeSet<ResidualVec<D>>> = BTreeMap::new();
    for s in obj.initial_belief.iter() {
        init_raw.entry(s).or_default().insert(ResidualVec::zero());
    }
    let init_k = norm(init_raw);
    let mut memo: BTreeMap<(K<D>, u16), Option<u64>> = BTreeMap::new();

    fn rec<const N: usize>(
        model: &KernelModel<N>,
        k: K<N>,
        caps: &ResidualVec<N>,
        rem: u16,
        memo: &mut BTreeMap<(K<N>, u16), Option<u64>>,
    ) -> Option<u64> {
        if k.iter().all(|(s, _)| model.goal.contains(*s)) {
            return Some(
                k.iter()
                    .flat_map(|(_, vs)| vs.iter().map(|v| v.0[0]))
                    .max()
                    .unwrap_or(0),
            );
        }
        if rem == 0 {
            return None;
        }
        let key = (k.clone(), rem);
        if let Some(&c) = memo.get(&key) {
            return c;
        }
        let mut best: Option<u64> = None;
        for eff in &model.effects {
            if !k.iter().all(|(s, _)| eff.pre.contains(*s)) {
                continue;
            }
            let mut by_obs: BTreeMap<ObsId, BTreeMap<StateId, BTreeSet<ResidualVec<N>>>> =
                BTreeMap::new();
            let mut bad = false;
            'step: for (s, vecs) in &k {
                for &cur in vecs {
                    for &(obs, dr, ns) in &eff.transitions[s.0 as usize] {
                        let Some(nr) = cur.checked_add(dr) else {
                            bad = true;
                            break 'step;
                        };
                        for j in 1..N {
                            if nr.0[j] > caps.0[j] {
                                bad = true;
                                break 'step;
                            }
                        }
                        by_obs.entry(obs).or_default().entry(ns).or_default().insert(nr);
                    }
                }
            }
            if bad || by_obs.is_empty() {
                continue;
            }
            let mut worst = 0u64;
            let mut ok = true;
            for (_obs, raw) in by_obs {
                let nk = norm(raw);
                if nk == k {
                    ok = false;
                    break;
                }
                match rec(model, nk, caps, rem - 1, memo) {
                    Some(w) => worst = worst.max(w),
                    None => {
                        ok = false;
                        break;
                    }
                }
            }
            if ok {
                best = Some(best.map_or(worst, |b| b.min(worst)));
            }
        }
        memo.insert(key, best);
        best
    }

    rec(model, init_k, &obj.residual_caps, obj.max_steps, &mut memo)
}

/// Probe A (Part 2): 500-game randomized differential fuzzing comparing exact verdicts across:
/// Shift-Normalized N1 Envelope vs Independent Joint-K Reference vs Bisimulation Quotient
/// + N3 Backward Verifier + Concrete Pathwise Oracle!
#[test]
fn probe_a_differential_fuzz_500_games_exact_verdicts() {
    let mut seed: u64 = 0x2026_1227_5EED_CAFE;
    let mut next_u64 = || -> u64 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };

    let mut wins = 0usize;
    let mut over_budgets = 0usize;
    let mut unsolvables = 0usize;

    for trial in 0..500 {
        let n = 3 + (next_u64() % 3) as usize; // 3..=5 states
        let mut goal = StateSet::empty(n);
        goal.insert(StateId((n - 1) as u16));
        if next_u64() % 3 == 0 {
            goal.insert(StateId((n - 2) as u16));
        }

        let n_eff = 2 + (next_u64() % 3) as usize;
        let mut effects = Vec::new();
        for ei in 0..n_eff {
            let mut pre = StateSet::empty(n);
            let mut trans = vec![vec![]; n];
            for (s, slot) in trans.iter_mut().enumerate().take(n) {
                if next_u64() % 4 != 0 {
                    pre.insert(StateId(s as u16));
                    let k = 1 + (next_u64() % 2) as usize;
                    for _ in 0..k {
                        let obs = ObsId((next_u64() % 2) as u16);
                        let c0 = if trial % 20 == 0 && next_u64() % 4 == 0 {
                            u64::MAX / 2
                        } else {
                            next_u64() % 4
                        };
                        let c1 = next_u64() % 3;
                        let ns = StateId((next_u64() % n as u64) as u16);
                        slot.push((obs, ResidualVec([c0, c1]), ns));
                    }
                }
            }
            effects.push(eff(ei as u16, &format!("e{ei}"), pre, trans));
        }

        let model = KernelModel {
            num_states: n,
            state_labels: vec![],
            goal,
            effects,
            assumptions: vec![],
        };
        let mut init_b = StateSet::empty(n);
        init_b.insert(StateId(0));
        if next_u64() % 2 == 0 {
            init_b.insert(StateId(1));
        }

        let cap0 = 2 + (next_u64() % 6);
        let cap1 = 1 + (next_u64() % 4);
        let obj = Objective {
            initial_belief: init_b,
            residual_caps: ResidualVec([cap0, cap1]),
            max_steps: 3,
            max_expanded_states: 100_000,
        };

        let n1_verdict = solve(&model, &obj).expect("N1 solve");
        let ref_min_c0 = ref_joint_k_oracle(&model, &obj);

        // Exact verdict equivalence (never masks OverBudget vs Unsolvable!)
        match (&n1_verdict, ref_min_c0) {
            (KernelVerdict::SafeDirect { .. }, Some(0)) => {
                wins += 1;
            }
            (
                KernelVerdict::SafeWithPlan {
                    worst_primary_cost,
                    policy,
                    ..
                },
                Some(rc),
            ) => {
                assert_eq!(*worst_primary_cost, rc, "trial {trial}: cost mismatch");
                assert!(rc <= cap0);
                assert_dual_verified(&model, &obj, policy, rc);
                wins += 1;
            }
            (
                KernelVerdict::OverBudget {
                    min_required_primary_cost,
                    cap,
                    ..
                },
                Some(rc),
            ) => {
                assert_eq!(*min_required_primary_cost, rc, "trial {trial}: overbudget mismatch");
                assert_eq!(*cap, cap0);
                assert!(rc > cap0);
                over_budgets += 1;
            }
            (KernelVerdict::Unsolvable { .. }, None) => {
                unsolvables += 1;
            }
            (v, r) => panic!("trial {trial}: verdict mismatch N1={v:?} vs ref={r:?}"),
        }

        // Also check bisimulation quotient preserves exact verdict!
        let bisim = bisimulation_quotient(&model).expect("bisim");
        let q_init = StateSet::from_states(
            bisim.quotient_model.num_states,
            obj.initial_belief
                .iter()
                .into_iter()
                .map(|s| bisim.state_to_block[s.0 as usize]),
        );
        let q_obj = Objective {
            initial_belief: q_init,
            ..obj.clone()
        };
        let q_verdict = solve(&bisim.quotient_model, &q_obj).expect("bisim solve");
        let v_tag = |v: &KernelVerdict| match v {
            KernelVerdict::SafeDirect { .. } => (0u8, 0u64),
            KernelVerdict::SafeWithPlan {
                worst_primary_cost, ..
            } => (1, *worst_primary_cost),
            KernelVerdict::OverBudget {
                min_required_primary_cost,
                ..
            } => (2, *min_required_primary_cost),
            KernelVerdict::Unsolvable { .. } => (3, 0),
            KernelVerdict::SolverBudgetExceeded { .. } => (4, 0),
        };
        assert_eq!(
            v_tag(&n1_verdict),
            v_tag(&q_verdict),
            "trial {trial}: bisimulation verdict mismatch"
        );
    }

    assert!(wins > 50, "expected nontrivial wins, got {wins}");
    assert!(over_budgets > 10, "expected nontrivial over_budgets, got {over_budgets}");
    assert!(unsolvables > 50, "expected nontrivial unsolvables, got {unsolvables}");
}
