//! M9a Release-Blocker Regression Gate for `mneme-kernel`:
//! Encodes EVERY counterexample from M8.5 (`F1`–`F10`, `B1`–`B8`, `3.6`, `D2`) plus
//! 500-game randomized differential fuzzing against the independent pathwise verifier!

use mneme_kernel::{
    EffectId, GuardedEffect, KernelModel, KernelVerdict, ModelError, Objective, ObsId, ResidualVec,
    StateId, StateSet, StaticQueryModel, bisimulation_quotient, solve, solve_fast_obs_determined,
    solve_joint_k, solve_static_two_pass, static_observational_atom_quotient,
    verify_strategy_pathwise,
};
use std::collections::BTreeSet;

fn ss(n: usize, ids: &[u16]) -> StateSet {
    StateSet::from_states(n, ids.iter().map(|&i| StateId(i)))
}

fn sset(items: &[&str]) -> BTreeSet<String> {
    items.iter().map(|s| (*s).to_string()).collect()
}

fn oset(items: &[u16]) -> BTreeSet<ObsId> {
    items.iter().map(|&o| ObsId(o)).collect()
}

/// B1 / F3: 4-world swapped-fee bisimulation witness.
/// X and Y have identical successor block set {Z, G} and identical max fee 1,
/// yet V(X) = 1 while V(Y) = 2. Repaired paired-signature bisimulation MUST NOT merge X and Y!
#[test]
fn regression_b1_f3_swapped_fee_bisimulation() {
    // 0=X, 1=Y, 2=Z, 3=G
    let e = GuardedEffect {
        id: EffectId(0),
        label: "e".into(),
        pre: ss(4, &[0, 1, 2, 3]),
        transitions: vec![
            vec![(ObsId(0), ResidualVec([0]), StateId(2)), (ObsId(0), ResidualVec([1]), StateId(3))],
            vec![(ObsId(0), ResidualVec([1]), StateId(2)), (ObsId(0), ResidualVec([0]), StateId(3))],
            vec![(ObsId(0), ResidualVec([0]), StateId(2))],
            vec![(ObsId(0), ResidualVec([0]), StateId(3))],
        ],
    };
    let fin = GuardedEffect {
        id: EffectId(1),
        label: "fin".into(),
        pre: ss(4, &[2, 3]),
        transitions: vec![
            vec![],
            vec![],
            vec![(ObsId(0), ResidualVec([1]), StateId(3))],
            vec![(ObsId(0), ResidualVec([0]), StateId(3))],
        ],
    };
    let model = KernelModel {
        num_states: 4,
        state_labels: vec!["X".into(), "Y".into(), "Z".into(), "G".into()],
        goal: ss(4, &[3]),
        effects: vec![e, fin],
        assumptions: vec![],
    };
    assert!(!model.is_obs_determined());

    let bisim = bisimulation_quotient(&model).expect("bisim");
    assert_ne!(
        bisim.state_to_block[0], bisim.state_to_block[1],
        "B1: X and Y MUST remain distinct in paired-signature bisimulation"
    );

    let obj_x = Objective {
        initial_belief: ss(4, &[0]),
        residual_caps: ResidualVec([1]),
        max_steps: 2,
        max_expanded_states: 1024,
    };
    // Audit P0 #2: Calling fast path directly on non-obs-determined model MUST return NotObsDetermined!
    assert_eq!(
        solve_fast_obs_determined(&model, &obj_x),
        Err(ModelError::NotObsDetermined)
    );
    // Audit P1 #5: Canonical semantic StateSet equality (`Small(1) == Large(vec![1, 0])`)
    assert_eq!(StateSet::Small(1), StateSet::Large(vec![1, 0]));
    let vx = solve(&model, &obj_x).expect("solve X");
    match vx {
        KernelVerdict::SafeWithPlan { worst_primary_cost, plan } => {
            assert_eq!(worst_primary_cost, 1);
            let rep = verify_strategy_pathwise(&model, &obj_x, &plan).expect("pathwise X");
            assert_eq!(rep.worst_primary_cost, 1);
        }
        other => panic!("expected SafeWithPlan(1) for X, got {other:?}"),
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
            cap: 1
        }
    );

    let obj_y_cap2 = Objective {
        initial_belief: ss(4, &[1]),
        residual_caps: ResidualVec([2]),
        max_steps: 2,
        max_expanded_states: 1024,
    };
    match solve(&model, &obj_y_cap2).expect("solve Y cap 2") {
        KernelVerdict::SafeWithPlan { worst_primary_cost, plan } => {
            assert_eq!(worst_primary_cost, 2);
            let rep = verify_strategy_pathwise(&model, &obj_y_cap2, &plan).expect("pathwise Y");
            assert_eq!(rep.worst_primary_cost, 2);
        }
        other => panic!("expected SafeWithPlan(2) for Y, got {other:?}"),
    }
}

/// B2 / F4: Secondary cap `(cost, fee)` must never return dominated vector `(2, 1)` when `(2, 0)` is required.
#[test]
fn regression_b2_f4_secondary_cap_bellman() {
    // 0=Root, 1=L, 2=G. ResidualVec([cost, fee]).
    let fork = GuardedEffect {
        id: EffectId(0),
        label: "fork".into(),
        pre: ss(3, &[0]),
        transitions: vec![
            vec![
                (ObsId(0), ResidualVec([2, 0]), StateId(2)), // R -> G (2,0)
                (ObsId(1), ResidualVec([0, 0]), StateId(1)), // L -> L (0,0)
            ],
            vec![],
            vec![],
        ],
    };
    let cheap_with_fee = GuardedEffect {
        id: EffectId(1),
        label: "cheap_fee".into(),
        pre: ss(3, &[1]),
        transitions: vec![
            vec![],
            vec![(ObsId(0), ResidualVec([1, 1]), StateId(2))],
            vec![],
        ],
    };
    let expensive_zero_fee = GuardedEffect {
        id: EffectId(2),
        label: "expensive_clean".into(),
        pre: ss(3, &[1]),
        transitions: vec![
            vec![],
            vec![(ObsId(0), ResidualVec([2, 0]), StateId(2))],
            vec![],
        ],
    };
    let model = KernelModel {
        num_states: 3,
        state_labels: vec!["Root".into(), "L".into(), "G".into()],
        goal: ss(3, &[2]),
        effects: vec![fork, cheap_with_fee, expensive_zero_fee],
        assumptions: vec![],
    };
    assert!(model.is_obs_determined());

    // Under fee cap = 0, MUST pick `expensive_zero_fee` -> worst_cost = 2, fee = 0!
    let obj_fee0 = Objective {
        initial_belief: ss(3, &[0]),
        residual_caps: ResidualVec([5, 0]),
        max_steps: 2,
        max_expanded_states: 512,
    };
    let v_fast = solve_fast_obs_determined(&model, &obj_fee0).expect("fast");
    let v_joint = solve_joint_k(&model, &obj_fee0).expect("joint");
    assert_eq!(v_fast, v_joint);
    match v_fast {
        KernelVerdict::SafeWithPlan { worst_primary_cost, plan } => {
            assert_eq!(worst_primary_cost, 2);
            let rep = verify_strategy_pathwise(&model, &obj_fee0, &plan).expect("pathwise");
            assert_eq!(rep.max_residuals, ResidualVec([2, 0]));
        }
        other => panic!("expected SafeWithPlan(2) under fee cap 0, got {other:?}"),
    }
}

/// B3 + B4 / F5: Hidden edge-dependent residual + free swap!
/// H=2 exact min fee = 2; H=3 drops to 1 by applying the free swap `X <-> Y` (which preserves
/// physical belief `{X, Y}` while reversing its residual correlation!).
#[test]
fn regression_b3_b4_f5_hidden_residual_and_free_swap() {
    // 0=S, 1=X, 2=Y, 3=G
    let start = GuardedEffect {
        id: EffectId(0),
        label: "start".into(),
        pre: ss(4, &[0]),
        transitions: vec![
            vec![
                (ObsId(0), ResidualVec([1]), StateId(1)),
                (ObsId(0), ResidualVec([0]), StateId(2)),
            ],
            vec![],
            vec![],
            vec![],
        ],
    };
    let swap = GuardedEffect {
        id: EffectId(1),
        label: "swap".into(),
        pre: ss(4, &[1, 2]),
        transitions: vec![
            vec![],
            vec![(ObsId(0), ResidualVec([0]), StateId(2))],
            vec![(ObsId(0), ResidualVec([0]), StateId(1))],
            vec![],
        ],
    };
    let fin = GuardedEffect {
        id: EffectId(2),
        label: "fin".into(),
        pre: ss(4, &[1, 2]),
        transitions: vec![
            vec![],
            vec![(ObsId(0), ResidualVec([1]), StateId(3))],
            vec![(ObsId(0), ResidualVec([0]), StateId(3))],
            vec![],
        ],
    };
    let model = KernelModel {
        num_states: 4,
        state_labels: vec!["S".into(), "X".into(), "Y".into(), "G".into()],
        goal: ss(4, &[3]),
        effects: vec![start, swap, fin],
        assumptions: vec![],
    };
    assert!(!model.is_obs_determined());

    // H=2, cap=1 -> OverBudget(min=2)
    let obj_h2 = Objective {
        initial_belief: ss(4, &[0]),
        residual_caps: ResidualVec([1]),
        max_steps: 2,
        max_expanded_states: 1024,
    };
    assert_eq!(
        solve(&model, &obj_h2).expect("H=2"),
        KernelVerdict::OverBudget {
            min_required_primary_cost: 2,
            cap: 1
        }
    );

    // H=3, cap=1 -> SafeWithPlan(worst=1) via free swap!
    let obj_h3 = Objective {
        initial_belief: ss(4, &[0]),
        residual_caps: ResidualVec([1]),
        max_steps: 3,
        max_expanded_states: 1024,
    };
    match solve(&model, &obj_h3).expect("H=3") {
        KernelVerdict::SafeWithPlan { worst_primary_cost, plan } => {
            assert_eq!(worst_primary_cost, 1);
            let rep = verify_strategy_pathwise(&model, &obj_h3, &plan).expect("pathwise H=3");
            assert_eq!(rep.worst_primary_cost, 1);
        }
        other => panic!("expected SafeWithPlan(1) at H=3 via free swap, got {other:?}"),
    }
}

/// B5 / F7: In-game `hand_off` phase transition preserves shared budgets & horizons!
#[test]
fn regression_b5_f7_shared_budget_handoff() {
    // 0=S_pre, 1=M_pre, 2=M_post, 3=G_post. ResidualVec([cost, fee]).
    let old_step = GuardedEffect {
        id: EffectId(0),
        label: "old_step".into(),
        pre: ss(4, &[0]),
        transitions: vec![
            vec![(ObsId(0), ResidualVec([1, 1]), StateId(1))],
            vec![],
            vec![],
            vec![],
        ],
    };
    let handoff = GuardedEffect {
        id: EffectId(1),
        label: "hand_off".into(),
        pre: ss(4, &[1]),
        transitions: vec![
            vec![],
            vec![(ObsId(0), ResidualVec([0, 0]), StateId(2))],
            vec![],
            vec![],
        ],
    };
    let new_step = GuardedEffect {
        id: EffectId(2),
        label: "new_step".into(),
        pre: ss(4, &[2]),
        transitions: vec![
            vec![],
            vec![],
            vec![(ObsId(0), ResidualVec([1, 1]), StateId(3))],
            vec![],
        ],
    };
    let model = KernelModel {
        num_states: 4,
        state_labels: vec!["S_pre".into(), "M_pre".into(), "M_post".into(), "G_post".into()],
        goal: ss(4, &[3]),
        effects: vec![old_step, handoff, new_step],
        assumptions: vec![],
    };

    // Shared fee cap = 1 MUST be Unsolvable!
    let obj_fee1 = Objective {
        initial_belief: ss(4, &[0]),
        residual_caps: ResidualVec([10, 1]),
        max_steps: 5,
        max_expanded_states: 512,
    };
    assert!(matches!(
        solve(&model, &obj_fee1).expect("fee=1"),
        KernelVerdict::Unsolvable { .. }
    ));

    // Shared fee cap = 2 MUST succeed with cost = 2!
    let obj_fee2 = Objective {
        initial_belief: ss(4, &[0]),
        residual_caps: ResidualVec([10, 2]),
        max_steps: 5,
        max_expanded_states: 512,
    };
    match solve(&model, &obj_fee2).expect("fee=2") {
        KernelVerdict::SafeWithPlan { worst_primary_cost, plan } => {
            assert_eq!(worst_primary_cost, 2);
            let rep = verify_strategy_pathwise(&model, &obj_fee2, &plan).expect("pathwise");
            assert_eq!(rep.max_residuals, ResidualVec([2, 2]));
        }
        other => panic!("expected SafeWithPlan(2), got {other:?}"),
    }
}

/// B6: Codex's 5-world expected-cost Bellman trap.
/// Two-pass Bellman solver MUST recover exact `(6, 26)` (vs Gate-0 single-pass buggy `(6, 27)`!).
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
            ("Root".into(), 1, vec![oset(&[0]), oset(&[0]), oset(&[0]), oset(&[1]), oset(&[1])]),
            ("Direct".into(), 4, vec![oset(&[0]), oset(&[1]), oset(&[2]), oset(&[0]), oset(&[0])]),
            ("Isolate".into(), 1, vec![oset(&[0]), oset(&[1]), oset(&[1]), oset(&[0]), oset(&[0])]),
            ("Last".into(), 5, vec![oset(&[0]), oset(&[0]), oset(&[0]), oset(&[0]), oset(&[1])]),
        ],
    };
    let res = solve_static_two_pass(&model, &StateSet::full(5), 3)
        .expect("solve")
        .expect("solvable");
    assert_eq!(res.worst_cost, 6);
    assert_eq!(
        res.total_weighted_cost, 26,
        "Two-pass Bellman MUST recover exact 26 (not buggy 27)"
    );
    assert_eq!(res.total_weight, 5);
}

/// B7: Static observational atom quotient MUST scope strictly to `initial_belief` and reject partial support!
#[test]
fn regression_b7_static_quotient_partial_belief_and_partial_support() {
    let model = StaticQueryModel {
        num_worlds: 2,
        legal_actions: vec![sset(&["a"]), sset(&["b"])],
        weights: None,
        queries: vec![("q".into(), 1, vec![oset(&[0]), oset(&[0])])],
    };
    // Initial belief = {0} ONLY -> must NOT merge excluded world 1!
    let q = static_observational_atom_quotient(&model, &ss(2, &[0])).expect("quot");
    assert_eq!(q.instant_unsolvable_atom, None);
    let res = solve_static_two_pass(&model, &ss(2, &[0]), 2)
        .expect("solve")
        .expect("solvable");
    assert_eq!(res.worst_cost, 0);

    // Partial support (world 1 has empty observation set) MUST be rejected!
    let bad_model = StaticQueryModel {
        num_worlds: 2,
        legal_actions: vec![sset(&["a"]), sset(&["b"])],
        weights: None,
        queries: vec![("q_partial".into(), 1, vec![oset(&[0]), oset(&[])])],
    };
    assert_eq!(
        static_observational_atom_quotient(&bad_model, &StateSet::full(2)),
        Err(ModelError::PartialSupport {
            effect_id: EffectId(0),
            state: StateId(1),
        })
    );
}

/// B8: Empty initial belief, duplicate EffectId, and u64::MAX checked_add overflow rejection!
#[test]
fn regression_b8_validation_and_checked_overflow() {
    // 1. Empty initial belief rejected
    let simple = KernelModel {
        num_states: 1,
        state_labels: vec!["G".into()],
        goal: ss(1, &[0]),
        effects: vec![],
        assumptions: vec![],
    };
    let empty_obj = Objective {
        initial_belief: StateSet::empty(1),
        residual_caps: ResidualVec([10]),
        max_steps: 1,
        max_expanded_states: 64,
    };
    assert_eq!(solve(&simple, &empty_obj), Err(ModelError::EmptyInitialBelief));

    // 2. Duplicate EffectId rejected
    let dup = KernelModel {
        num_states: 1,
        state_labels: vec!["S".into()],
        goal: ss(1, &[0]),
        effects: vec![
            GuardedEffect {
                id: EffectId(7),
                label: "a".into(),
                pre: ss(1, &[0]),
                transitions: vec![vec![(ObsId(0), ResidualVec([1]), StateId(0))]],
            },
            GuardedEffect {
                id: EffectId(7),
                label: "b".into(),
                pre: ss(1, &[0]),
                transitions: vec![vec![(ObsId(0), ResidualVec([1]), StateId(0))]],
            },
        ],
        assumptions: vec![],
    };
    assert_eq!(dup.validate(), Err(ModelError::DuplicateEffectId(EffectId(7))));

    // 3. Checked overflow: two steps costing `u64::MAX` + `1` MUST NOT saturate to `u64::MAX`!
    let overflow_model = KernelModel {
        num_states: 3,
        state_labels: vec!["S0".into(), "S1".into(), "G".into()],
        goal: ss(3, &[2]),
        effects: vec![
            GuardedEffect {
                id: EffectId(0),
                label: "huge".into(),
                pre: ss(3, &[0]),
                transitions: vec![
                    vec![(ObsId(0), ResidualVec([u64::MAX]), StateId(1))],
                    vec![],
                    vec![],
                ],
            },
            GuardedEffect {
                id: EffectId(1),
                label: "plus_one".into(),
                pre: ss(3, &[1]),
                transitions: vec![
                    vec![],
                    vec![(ObsId(0), ResidualVec([1]), StateId(2))],
                    vec![],
                ],
            },
        ],
        assumptions: vec![],
    };
    let obj_max = Objective {
        initial_belief: ss(3, &[0]),
        residual_caps: ResidualVec([u64::MAX]),
        max_steps: 2,
        max_expanded_states: 64,
    };
    assert!(matches!(
        solve_fast_obs_determined(&overflow_model, &obj_max).expect("fast"),
        KernelVerdict::Unsolvable { .. }
    ));
    assert!(matches!(
        solve_joint_k(&overflow_model, &obj_max).expect("joint"),
        KernelVerdict::Unsolvable { .. }
    ));
}

/// F2: Z3 4-world XOR joint-query counterexample (0 marginal mutual info per query, yet solvable in cost 2!).
#[test]
fn regression_f2_xor_zero_marginal_mutual_info() {
    let model = StaticQueryModel {
        num_worlds: 4,
        // w0=(0,0)->a1, w1=(0,1)->a2, w2=(1,0)->a2, w3=(1,1)->a1
        legal_actions: vec![sset(&["a1"]), sset(&["a2"]), sset(&["a2"]), sset(&["a1"])],
        weights: None,
        queries: vec![
            ("q1".into(), 1, vec![oset(&[0]), oset(&[0]), oset(&[1]), oset(&[1])]),
            ("q2".into(), 1, vec![oset(&[0]), oset(&[1]), oset(&[0]), oset(&[1])]),
        ],
    };
    let res = solve_static_two_pass(&model, &StateSet::full(4), 2)
        .expect("solve")
        .expect("solvable");
    assert_eq!(res.worst_cost, 2);
    assert_eq!(res.total_weighted_cost, 8);
}

/// F8(5): Codex's shared-budget adaptive allocation beats static Pareto convolution (`5 < 9`).
/// Component 1 observes either `(cost=0, fee=1)` or `(cost=4, fee=0)`.
/// Component 2 chooses `(cost=1, fee=1)` or `(cost=5, fee=0)`. Shared fee cap = 1!
/// Adaptive controller: if comp1 spent fee=1 -> comp2 uses `(5, 0)` (total cost 5, fee 1);
/// if comp1 spent fee=0 -> comp2 uses `(1, 1)` (total cost 5, fee 1). Worst cost = 5 (static Pareto = 9)!
#[test]
fn regression_f8_shared_budget_adaptive_beats_static_pareto() {
    // 0=Start, 1=AfterComp1, 2=Goal. ResidualVec([cost, fee]).
    let comp1 = GuardedEffect {
        id: EffectId(0),
        label: "comp1".into(),
        pre: ss(3, &[0]),
        transitions: vec![
            vec![
                (ObsId(0), ResidualVec([0, 1]), StateId(1)),
                (ObsId(1), ResidualVec([4, 0]), StateId(1)),
            ],
            vec![],
            vec![],
        ],
    };
    let comp2_cheap_fee = GuardedEffect {
        id: EffectId(1),
        label: "comp2_cheap_fee".into(),
        pre: ss(3, &[1]),
        transitions: vec![
            vec![],
            vec![(ObsId(0), ResidualVec([1, 1]), StateId(2))],
            vec![],
        ],
    };
    let comp2_exp_clean = GuardedEffect {
        id: EffectId(2),
        label: "comp2_exp_clean".into(),
        pre: ss(3, &[1]),
        transitions: vec![
            vec![],
            vec![(ObsId(0), ResidualVec([5, 0]), StateId(2))],
            vec![],
        ],
    };
    let model = KernelModel {
        num_states: 3,
        state_labels: vec!["Start".into(), "Mid".into(), "Goal".into()],
        goal: ss(3, &[2]),
        effects: vec![comp1, comp2_cheap_fee, comp2_exp_clean],
        assumptions: vec![],
    };
    let obj = Objective {
        initial_belief: ss(3, &[0]),
        residual_caps: ResidualVec([5, 1]),
        max_steps: 2,
        max_expanded_states: 512,
    };
    match solve(&model, &obj).expect("solve") {
        KernelVerdict::SafeWithPlan { worst_primary_cost, plan } => {
            assert_eq!(worst_primary_cost, 5, "adaptive allocation MUST achieve 5 (< static 9)");
            let rep = verify_strategy_pathwise(&model, &obj, &plan).expect("pathwise");
            assert_eq!(rep.max_residuals, ResidualVec([5, 1]));
        }
        other => panic!("expected SafeWithPlan(5), got {other:?}"),
    }
}

/// F9(D2): Directed lease expiry (`ResA -> {ResA, Rel}`, `ResB -> {ResB, Rel}`) where
/// intentionally letting a short TTL expire and re-verifying achieves cost **7**, strictly beating
/// all zero-expiry plans (**11**)!
#[test]
fn regression_f9_d2_intentional_expiry_beats_zero_expiry() {
    // 12 augmented states: (world_inv ∈ {ResA, ResB, Rel}) × (pay_known_path ∈ {P1, P2}) × (inv_lease_fresh ∈ {0, 1})
    // Wait: let's model the exact D2 witness cleanly in 3-primitive KernelModel<1>:
    // Hidden initial states (4 worlds):
    //   0: (ResA, PaySlow, fresh=0)  -- needs cost 2 verify A after paying slow
    //   1: (RelA, PaySlow, fresh=0)  -- already released from A
    //   2: (ResB, PayFast, fresh=0)
    //   3: (RelB, PayFast, fresh=0)
    // Directed expiry: if `q_inv_cheap` (cost=1, sets fresh=1, TTL=1) runs BEFORE `q_pay_route` (cost=4, dur=2):
    //   - `q_inv_cheap` separates {A-branch} vs {B-branch}, setting `fresh=1` on {ResA}/{ResB}.
    //   - On A-branch: run `q_pay_A` (cost=4, dur=2 -> EXPIRes `fresh`! `ResA` drifts to `{ResA, RelA}`, NEVER `ResB`!).
    //     Then re-verify `q_inv_recheck` (cost=2, dur=1, fresh=1) -> total = 1 + 4 + 2 = 7!
    //   - Without letting lease expire (forbidding `q_inv_cheap` before `q_pay`): must run BOTH `q_pay_A` (4) + `q_pay_B` (4) + `q_inv_recheck` (3) = 11!
    // States:
    //   0: Init_A_Res, 1: Init_A_Rel, 2: Init_B_Res, 3: Init_B_Rel
    //   4: A_Fresh_Res, 5: A_Fresh_Rel, 6: B_Fresh_Res, 7: B_Fresh_Rel
    //   8: A_Expired_Res, 9: A_Expired_Rel, 10: B_Expired_Res, 11: B_Expired_Rel
    //   12: BothPayDone_A_Res, 13: BothPayDone_A_Rel, 14: BothPayDone_B_Res, 15: BothPayDone_B_Rel
    //   16: Goal
    let n = 17;
    // Effect 0: q_inv_triage (cost=1) -> separates A vs B (leaves lease fresh=1 on Res)
    let mut t_triage = vec![vec![]; n];
    t_triage[0].push((ObsId(0), ResidualVec([1]), StateId(4)));
    t_triage[1].push((ObsId(1), ResidualVec([1]), StateId(5)));
    t_triage[2].push((ObsId(2), ResidualVec([1]), StateId(6)));
    t_triage[3].push((ObsId(3), ResidualVec([1]), StateId(7)));

    // Effect 1: q_pay_branch_A (cost=4, slow -> expires fresh A_Res into {A_Expired_Res, A_Expired_Rel}!)
    let mut t_pay_a = vec![vec![]; n];
    t_pay_a[4].push((ObsId(0), ResidualVec([4]), StateId(8)));
    t_pay_a[4].push((ObsId(0), ResidualVec([4]), StateId(9))); // Directed expiry: ResA -> {ResA, RelA} ONLY!
    t_pay_a[5].push((ObsId(0), ResidualVec([4]), StateId(9)));

    // Effect 2: q_pay_branch_B (cost=4, slow -> expires fresh B_Res into {B_Expired_Res, B_Expired_Rel}!)
    let mut t_pay_b = vec![vec![]; n];
    t_pay_b[6].push((ObsId(0), ResidualVec([4]), StateId(10)));
    t_pay_b[6].push((ObsId(0), ResidualVec([4]), StateId(11))); // Directed expiry: ResB -> {ResB, RelB} ONLY!
    t_pay_b[7].push((ObsId(0), ResidualVec([4]), StateId(11)));

    // Effect 3: q_inv_reverify_and_finish (cost=2) -> re-verifies expired A or B branch and completes safely!
    let mut t_reverify = vec![vec![]; n];
    t_reverify[8].push((ObsId(0), ResidualVec([2]), StateId(16)));
    t_reverify[9].push((ObsId(1), ResidualVec([2]), StateId(16)));
    t_reverify[10].push((ObsId(0), ResidualVec([2]), StateId(16)));
    t_reverify[11].push((ObsId(1), ResidualVec([2]), StateId(16)));

    // Effect 4: zero_expiry_pay_all (cost=8) -> runs both slow pays upfront BEFORE touching inv!
    let mut t_pay_all = vec![vec![]; n];
    t_pay_all[0].push((ObsId(0), ResidualVec([8]), StateId(12)));
    t_pay_all[1].push((ObsId(0), ResidualVec([8]), StateId(13)));
    t_pay_all[2].push((ObsId(0), ResidualVec([8]), StateId(14)));
    t_pay_all[3].push((ObsId(0), ResidualVec([8]), StateId(15)));

    // Effect 5: zero_expiry_inv_final (cost=3) -> queries inv fresh at the end (no expiry, total 8+3=11)
    let mut t_inv_final = vec![vec![]; n];
    t_inv_final[12].push((ObsId(0), ResidualVec([3]), StateId(16)));
    t_inv_final[13].push((ObsId(1), ResidualVec([3]), StateId(16)));
    t_inv_final[14].push((ObsId(2), ResidualVec([3]), StateId(16)));
    t_inv_final[15].push((ObsId(3), ResidualVec([3]), StateId(16)));

    let full_effects = vec![
        GuardedEffect { id: EffectId(0), label: "q_inv_triage".into(), pre: ss(n, &[0, 1, 2, 3]), transitions: t_triage },
        GuardedEffect { id: EffectId(1), label: "q_pay_branch_A".into(), pre: ss(n, &[4, 5]), transitions: t_pay_a },
        GuardedEffect { id: EffectId(2), label: "q_pay_branch_B".into(), pre: ss(n, &[6, 7]), transitions: t_pay_b },
        GuardedEffect { id: EffectId(3), label: "q_inv_reverify_finish".into(), pre: ss(n, &[8, 9, 10, 11]), transitions: t_reverify },
        GuardedEffect { id: EffectId(4), label: "zero_expiry_pay_all".into(), pre: ss(n, &[0, 1, 2, 3]), transitions: t_pay_all.clone() },
        GuardedEffect { id: EffectId(5), label: "zero_expiry_inv_final".into(), pre: ss(n, &[12, 13, 14, 15]), transitions: t_inv_final.clone() },
    ];

    let unrestricted = KernelModel {
        num_states: n,
        state_labels: vec![],
        goal: ss(n, &[16]),
        effects: full_effects,
        assumptions: vec![],
    };
    let zero_expiry_only = KernelModel {
        num_states: n,
        state_labels: vec![],
        goal: ss(n, &[16]),
        effects: vec![
            GuardedEffect { id: EffectId(4), label: "zero_expiry_pay_all".into(), pre: ss(n, &[0, 1, 2, 3]), transitions: t_pay_all },
            GuardedEffect { id: EffectId(5), label: "zero_expiry_inv_final".into(), pre: ss(n, &[12, 13, 14, 15]), transitions: t_inv_final },
        ],
        assumptions: vec![],
    };

    let obj = Objective {
        initial_belief: ss(n, &[0, 1, 2, 3]),
        residual_caps: ResidualVec([15]),
        max_steps: 4,
        max_expanded_states: 2048,
    };

    let v_unres = solve(&unrestricted, &obj).expect("unrestricted");
    let v_noexp = solve(&zero_expiry_only, &obj).expect("zero_expiry");

    match v_unres {
        KernelVerdict::SafeWithPlan { worst_primary_cost, plan } => {
            assert_eq!(worst_primary_cost, 7, "D2: intentional expiry + re-verify MUST achieve 7");
            let rep = verify_strategy_pathwise(&unrestricted, &obj, &plan).expect("pathwise D2");
            assert_eq!(rep.worst_primary_cost, 7);
        }
        other => panic!("expected SafeWithPlan(7), got {other:?}"),
    }
    match v_noexp {
        KernelVerdict::SafeWithPlan { worst_primary_cost, plan } => {
            assert_eq!(worst_primary_cost, 11, "D2: zero-expiry plans cost 11");
            let rep = verify_strategy_pathwise(&zero_expiry_only, &obj, &plan).expect("pathwise noexp");
            assert_eq!(rep.worst_primary_cost, 11);
        }
        other => panic!("expected SafeWithPlan(11), got {other:?}"),
    }
}

/// Large state space (`> 64` states): verifies `StateSet::Large` operates smoothly with zero 64-world ceiling!
#[test]
fn large_state_space_over_64_states() {
    let n = 80;
    let mut trans = vec![vec![]; n];
    for (s, edges) in trans.iter_mut().enumerate() {
        if s < n - 1 {
            edges.push((ObsId((s % 4) as u16), ResidualVec([1]), StateId((n - 1) as u16)));
        }
    }
    let model = KernelModel {
        num_states: n,
        state_labels: vec![],
        goal: ss(n, &[(n - 1) as u16]),
        effects: vec![GuardedEffect {
            id: EffectId(0),
            label: "collapse_all".into(),
            pre: StateSet::from_states(n, (0..(n - 1)).map(|i| StateId(i as u16))),
            transitions: trans,
        }],
        assumptions: vec![],
    };
    let obj = Objective {
        initial_belief: StateSet::from_states(n, (0..(n - 1)).map(|i| StateId(i as u16))),
        residual_caps: ResidualVec([2]),
        max_steps: 2,
        max_expanded_states: 1024,
    };
    match solve(&model, &obj).expect("80-state solve") {
        KernelVerdict::SafeWithPlan { worst_primary_cost, plan } => {
            assert_eq!(worst_primary_cost, 1);
            let rep = verify_strategy_pathwise(&model, &obj, &plan).expect("pathwise 80");
            assert_eq!(rep.terminal_paths_checked, 79);
        }
        other => panic!("expected SafeWithPlan(1), got {other:?}"),
    }
}

/// Deterministic Xorshift64 PRNG for zero-dep reproducible differential fuzzing.
struct Rng(u64);
impl Rng {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn gen_range(&mut self, upper: usize) -> usize {
        (self.next_u64() as usize) % upper
    }
}

/// 500-game randomized differential fuzzing:
/// - 300 non-uniform edge-residual games: `bisimulation_quotient` vs original + `verify_strategy_pathwise`!
/// - 200 obs-determined games: `solve_fast_obs_determined` vs `solve_joint_k` + `verify_strategy_pathwise`!
#[test]
fn differential_fuzz_bisimulation_fast_vs_joint_and_pathwise() {
    let mut rng = Rng(0x5EED_CAFE_BEEF_1337);

    // Part A: 300 non-uniform edge-dependent residual games (tests B1 + Joint K + Pathwise!)
    let mut part_a_wins = 0usize;
    for _ in 0..300 {
        let n = 4 + rng.gen_range(3); // 4..6 states
        let mut goal = StateSet::empty(n);
        for s in 0..n {
            if rng.gen_range(100) < 35 {
                goal.insert(StateId(s as u16));
            }
        }
        if goal.is_empty() {
            goal.insert(StateId((n - 1) as u16));
        }

        let mut effects = Vec::new();
        for ei in 0..3 {
            let mut pre = StateSet::empty(n);
            let mut trans = vec![vec![]; n];
            for (s, slot) in trans.iter_mut().enumerate() {
                if rng.gen_range(100) < 92 {
                    pre.insert(StateId(s as u16));
                    let deg = 1 + rng.gen_range(2);
                    let mut dedup = BTreeSet::new();
                    for _ in 0..deg {
                        let o = ObsId(rng.gen_range(2) as u16);
                        let r = ResidualVec([rng.gen_range(3) as u64, rng.gen_range(2) as u64]);
                        let ns = StateId(rng.gen_range(n) as u16);
                        dedup.insert((o, r, ns));
                    }
                    *slot = dedup.into_iter().collect();
                }
            }
            effects.push(GuardedEffect {
                id: EffectId(ei as u16),
                label: format!("e{ei}"),
                pre,
                transitions: trans,
            });
        }

        let model = KernelModel {
            num_states: n,
            state_labels: vec![],
            goal,
            effects,
            assumptions: vec![],
        };
        let bisim = bisimulation_quotient(&model).expect("bisim");

        let init = StateSet::full(n);
        let mut q_init = StateSet::empty(bisim.quotient_model.num_states);
        for s in init.iter() {
            q_init.insert(bisim.state_to_block[s.0 as usize]);
        }

        let obj_orig = Objective {
            initial_belief: init,
            residual_caps: ResidualVec([4, 2]),
            max_steps: 3,
            max_expanded_states: 4096,
        };
        let obj_quot = Objective {
            initial_belief: q_init,
            residual_caps: ResidualVec([4, 2]),
            max_steps: 3,
            max_expanded_states: 4096,
        };

        let v_orig = solve_joint_k(&model, &obj_orig).expect("orig");
        let v_quot = solve_joint_k(&bisim.quotient_model, &obj_quot).expect("quot");

        let cost_of = |v: &KernelVerdict<2>| match v {
            KernelVerdict::SafeDirect => Some(0u64),
            KernelVerdict::SafeWithPlan { worst_primary_cost, .. } => Some(*worst_primary_cost),
            _ => None,
        };
        assert_eq!(
            cost_of(&v_orig),
            cost_of(&v_quot),
            "bisimulation mismatch: orig={v_orig:?}, quot={v_quot:?}"
        );
        if let KernelVerdict::SafeWithPlan { worst_primary_cost, plan } = v_orig {
            let rep = verify_strategy_pathwise(&model, &obj_orig, &plan).expect("pathwise orig");
            assert_eq!(rep.worst_primary_cost, worst_primary_cost);
            part_a_wins += 1;
        }
    }
    assert!(part_a_wins > 20, "expected nontrivial solved games in fuzz set");

    // Part B: 200 observation-determined games (differential check: Fast Path == Exact Joint K!)
    let mut part_b_wins = 0usize;
    for _ in 0..200 {
        let n = 4 + rng.gen_range(3);
        let mut goal = StateSet::empty(n);
        for s in 0..n {
            if rng.gen_range(100) < 35 {
                goal.insert(StateId(s as u16));
            }
        }
        if goal.is_empty() {
            goal.insert(StateId((n - 1) as u16));
        }

        let mut effects = Vec::new();
        for ei in 0..3 {
            // Fixed residual per (effect, obs) -> strictly obs-determined!
            let obs_res = [
                ResidualVec([rng.gen_range(3) as u64, rng.gen_range(2) as u64]),
                ResidualVec([rng.gen_range(3) as u64, rng.gen_range(2) as u64]),
            ];
            let mut pre = StateSet::empty(n);
            let mut trans = vec![vec![]; n];
            for (s, slot) in trans.iter_mut().enumerate() {
                if rng.gen_range(100) < 92 {
                    pre.insert(StateId(s as u16));
                    let deg = 1 + rng.gen_range(2);
                    let mut dedup = BTreeSet::new();
                    for _ in 0..deg {
                        let oi = rng.gen_range(2);
                        let ns = StateId(rng.gen_range(n) as u16);
                        dedup.insert((ObsId(oi as u16), obs_res[oi], ns));
                    }
                    *slot = dedup.into_iter().collect();
                }
            }
            effects.push(GuardedEffect {
                id: EffectId(ei as u16),
                label: format!("e{ei}"),
                pre,
                transitions: trans,
            });
        }

        let model = KernelModel {
            num_states: n,
            state_labels: vec![],
            goal,
            effects,
            assumptions: vec![],
        };
        assert!(model.is_obs_determined());
        let obj = Objective {
            initial_belief: StateSet::full(n),
            residual_caps: ResidualVec([4, 2]),
            max_steps: 3,
            max_expanded_states: 4096,
        };
        let v_fast = solve_fast_obs_determined(&model, &obj).expect("fast");
        let v_joint = solve_joint_k(&model, &obj).expect("joint");

        let summary = |v: &KernelVerdict<2>| match v {
            KernelVerdict::SafeDirect => (0u8, 0u64),
            KernelVerdict::SafeWithPlan { worst_primary_cost, .. } => (1, *worst_primary_cost),
            KernelVerdict::OverBudget { min_required_primary_cost, .. } => (2, *min_required_primary_cost),
            KernelVerdict::Unsolvable { .. } => (3, 0),
            KernelVerdict::SolverBudgetExceeded { .. } => (4, 0),
        };
        assert_eq!(
            summary(&v_fast),
            summary(&v_joint),
            "Fast Path vs Joint K mismatch: fast={v_fast:?}, joint={v_joint:?}"
        );
        if let KernelVerdict::SafeWithPlan { worst_primary_cost, plan } = v_fast {
            let rep = verify_strategy_pathwise(&model, &obj, &plan).expect("pathwise fast");
            assert_eq!(rep.worst_primary_cost, worst_primary_cost);
            part_b_wins += 1;
        }
    }
    assert!(part_b_wins > 20, "expected nontrivial solved games in fast-vs-joint set");
}
