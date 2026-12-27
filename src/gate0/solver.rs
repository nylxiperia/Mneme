//! Bounded-horizon clustered `∃∀` winning-strategy & minimum-cost adaptive query solver.
//!
//! Fixes both mathematical gaps caught in pre-flight red-team review:
//! 1. Retirement preservation checks bounded-horizon winning strategy existence
//!    `Win_old(B, Φ, H, C) => Win_new(B', Φ, H)` (safety + liveness), NOT vacuous `K_old ⊆ K_new`.
//! 2. Multi-world legal actions use full set intersection `⋂_{w ∈ B} A(w)` (catching 3-world
//!    `{a,b}, {b,c}, {a,c}` counterexamples that 2-world `∀∀` misses) AND synthesizes provably
//!    optimal adaptive query trees verified against an independent brute-force reference oracle.

use crate::gate0::contract::{
    ActionId, ClusterEpistemicModel, Finality, GuaranteeVerdict, QuerySpec, StrategyTree,
};
use std::collections::{BTreeMap, BTreeSet};

/// Computes the exact intersection `⋂_{w ∈ belief_mask} A(w)` of uniformly legal fulfilling actions.
pub fn uniform_legal_actions(
    model: &ClusterEpistemicModel,
    belief_mask: u64,
) -> BTreeSet<ActionId> {
    let mut acc: Option<BTreeSet<ActionId>> = None;
    for (w, acts) in model.legal_actions_by_world.iter().enumerate() {
        if (belief_mask & (1u64 << w)) != 0 {
            acc = Some(match acc {
                None => acts.clone(),
                Some(prev) => prev.intersection(acts).cloned().collect(),
            });
        }
    }
    acc.unwrap_or_default()
}

/// Deliberately weak 2-World pairwise compatibility checker (`∀ w1, w2 ∈ B: A(w1) ∩ A(w2) ≠ ∅`).
/// Included ONLY to demonstrate the exact 3-world counterexample where 2-World false-allows
/// `{a,b}, {b,c}, {a,c}` while true `∃∀` (`uniform_legal_actions`) rejects!
pub fn naive_two_world_pairwise_compatible(
    model: &ClusterEpistemicModel,
    belief_mask: u64,
) -> bool {
    let active: Vec<usize> = (0..model.worlds.len())
        .filter(|&w| (belief_mask & (1u64 << w)) != 0)
        .collect();
    for i in 0..active.len() {
        for j in i..active.len() {
            let a = &model.legal_actions_by_world[active[i]];
            let b = &model.legal_actions_by_world[active[j]];
            if a.is_disjoint(b) {
                return false;
            }
        }
    }
    true
}

/// Partition `belief_mask` by the outcomes of `query`.
/// Non-final (`Finality::NonFinalDriftable`) queries CANNOT soundly shrink belief sets,
/// so they return a single unsplit bucket `{ "NON_FINAL_DRIFTABLE" -> belief_mask }`.
pub fn partition_belief(query: &QuerySpec, belief_mask: u64) -> BTreeMap<String, u64> {
    let mut parts: BTreeMap<String, u64> = BTreeMap::new();
    if query.finality == Finality::NonFinalDriftable {
        parts.insert("NON_FINAL_DRIFTABLE".to_string(), belief_mask);
        return parts;
    }
    for (w, out) in query.outcomes_by_world.iter().enumerate() {
        if (belief_mask & (1u64 << w)) != 0 {
            *parts.entry(out.clone()).or_insert(0) |= 1u64 << w;
        }
    }
    parts
}

/// Full bitmask for all worlds `0..num_worlds`.
pub fn full_belief_mask(num_worlds: usize) -> u64 {
    if num_worlds == 64 {
        u64::MAX
    } else {
        (1u64 << num_worlds) - 1
    }
}

#[derive(Debug, Clone)]
enum DpEntry {
    Solved {
        worst_cost: u32,
        total_world_cost: u64,
        tree: StrategyTree,
    },
    Unsolvable,
}

/// Exact memoized DP solver minimizing `(worst_case_cost, sum_of_world_costs)` over
/// allowed query indices `allowed_queries` within `horizon` steps.
///
/// Enforces `model.max_belief_states_budget` to fail closed if the belief state space explodes.
pub fn solve_optimal_adaptive(
    model: &ClusterEpistemicModel,
    initial_belief: u64,
    allowed_query_indices: &[usize],
    horizon: usize,
    budget: u32,
) -> Result<GuaranteeVerdict, String> {
    model.validate()?;
    if initial_belief == 0 {
        return Err("initial belief set is empty (contradictory assumptions)".to_string());
    }

    // Immediate uniform action check (cost 0).
    let direct = uniform_legal_actions(model, initial_belief);
    if let Some(first_action) = direct.into_iter().next() {
        return Ok(GuaranteeVerdict::SafeDirect {
            action: first_action,
        });
    }

    let mut memo: BTreeMap<(u64, usize), DpEntry> = BTreeMap::new();
    let mut expanded: usize = 0;

    fn recurse(
        model: &ClusterEpistemicModel,
        belief: u64,
        rem_horizon: usize,
        allowed: &[usize],
        memo: &mut BTreeMap<(u64, usize), DpEntry>,
        expanded: &mut usize,
    ) -> Result<DpEntry, usize> {
        if let Some(cached) = memo.get(&(belief, rem_horizon)) {
            return Ok(cached.clone());
        }
        *expanded += 1;
        if *expanded > model.max_belief_states_budget {
            return Err(*expanded);
        }

        let direct = uniform_legal_actions(model, belief);
        if let Some(act) = direct.into_iter().next() {
            let entry = DpEntry::Solved {
                worst_cost: 0,
                total_world_cost: 0,
                tree: StrategyTree::Act { action: act },
            };
            memo.insert((belief, rem_horizon), entry.clone());
            return Ok(entry);
        }

        if rem_horizon == 0 {
            memo.insert((belief, rem_horizon), DpEntry::Unsolvable);
            return Ok(DpEntry::Unsolvable);
        }

        let mut best: Option<(u32, u64, StrategyTree)> = None;
        let world_count = belief.count_ones() as u64;

        for &qi in allowed {
            let q = &model.queries[qi];
            let parts = partition_belief(q, belief);
            // Skip non-splitting queries (prevents infinite/useless loops & non-final queries).
            if parts.len() <= 1 {
                continue;
            }

            let mut max_sub_cost: u32 = 0;
            let mut sum_sub_world_cost: u64 = 0;
            let mut branches: BTreeMap<String, StrategyTree> = BTreeMap::new();
            let mut all_ok = true;

            for (outcome, sub_mask) in parts {
                match recurse(model, sub_mask, rem_horizon - 1, allowed, memo, expanded)? {
                    DpEntry::Solved {
                        worst_cost,
                        total_world_cost,
                        tree,
                    } => {
                        max_sub_cost = max_sub_cost.max(worst_cost);
                        sum_sub_world_cost = sum_sub_world_cost.saturating_add(total_world_cost);
                        branches.insert(outcome, tree);
                    }
                    DpEntry::Unsolvable => {
                        all_ok = false;
                        break;
                    }
                }
            }

            if all_ok {
                let candidate_worst = q.cost.saturating_add(max_sub_cost);
                let candidate_total =
                    (q.cost as u64).saturating_mul(world_count).saturating_add(sum_sub_world_cost);
                let is_better = match &best {
                    None => true,
                    Some((bw, bt, _)) => {
                        candidate_worst < *bw || (candidate_worst == *bw && candidate_total < *bt)
                    }
                };
                if is_better {
                    best = Some((
                        candidate_worst,
                        candidate_total,
                        StrategyTree::Query {
                            query_id: q.id.clone(),
                            cost: q.cost,
                            branches,
                        },
                    ));
                }
            }
        }

        let entry = match best {
            Some((worst_cost, total_world_cost, tree)) => DpEntry::Solved {
                worst_cost,
                total_world_cost,
                tree,
            },
            None => DpEntry::Unsolvable,
        };
        memo.insert((belief, rem_horizon), entry.clone());
        Ok(entry)
    }

    match recurse(
        model,
        initial_belief,
        horizon,
        allowed_query_indices,
        &mut memo,
        &mut expanded,
    ) {
        Err(count) => Ok(GuaranteeVerdict::SolverBudgetExceeded {
            expanded_states: count,
            limit: model.max_belief_states_budget,
        }),
        Ok(DpEntry::Unsolvable) => {
            let unresolvable_worlds = (0..model.worlds.len())
                .filter(|&w| (initial_belief & (1u64 << w)) != 0)
                .map(|w| model.worlds[w].clone())
                .collect();
            Ok(GuaranteeVerdict::Unsolvable {
                unresolvable_worlds,
                reason: "no available final query sequence separates worlds into uniformly fulfillable belief sets".to_string(),
            })
        }
        Ok(DpEntry::Solved {
            worst_cost,
            total_world_cost,
            tree,
        }) => {
            if worst_cost <= budget {
                Ok(GuaranteeVerdict::SafeWithPlan {
                    worst_case_cost: worst_cost,
                    expected_cost_num: total_world_cost,
                    expected_cost_den: initial_belief.count_ones() as u64,
                    plan: tree,
                })
            } else {
                Ok(GuaranteeVerdict::OverBudget {
                    min_required_cost: worst_cost,
                    budget,
                })
            }
        }
    }
}

/// Evaluates an adaptive strategy tree against a concrete hidden ground-truth `world_id`.
/// Returns `(total_query_cost, chosen_action, queries_executed, action_is_legal_in_world)`.
pub fn execute_strategy_on_world(
    model: &ClusterEpistemicModel,
    tree: &StrategyTree,
    world_id: usize,
) -> Result<(u32, ActionId, Vec<String>, bool), String> {
    let mut cur = tree;
    let mut total_cost = 0u32;
    let mut ran_queries = Vec::new();
    loop {
        match cur {
            StrategyTree::Act { action } => {
                let legal = model
                    .legal_actions_by_world
                    .get(world_id)
                    .is_some_and(|acts| acts.contains(action));
                return Ok((total_cost, action.clone(), ran_queries, legal));
            }
            StrategyTree::Query {
                query_id,
                cost,
                branches,
            } => {
                let q = model
                    .queries
                    .iter()
                    .find(|q| q.id == *query_id)
                    .ok_or_else(|| format!("unknown query `{query_id}` in strategy tree"))?;
                total_cost = total_cost.saturating_add(*cost);
                ran_queries.push(query_id.clone());
                let obs = if q.finality == Finality::NonFinalDriftable {
                    "NON_FINAL_DRIFTABLE"
                } else {
                    q.outcomes_by_world
                        .get(world_id)
                        .map(String::as_str)
                        .ok_or_else(|| format!("world_id {world_id} out of range"))?
                };
                cur = branches
                    .get(obs)
                    .ok_or_else(|| format!("missing branch `{obs}` for query `{query_id}`"))?;
            }
        }
    }
}

/// Independent un-memoized brute-force reference oracle for small instances (`allowed.len() <= 6`).
/// Returns the exact minimum worst-case cost across ALL possible adaptive decision trees
/// so Mneme's DP solver optimality is independently verified.
pub fn brute_force_optimal_worst_cost(
    model: &ClusterEpistemicModel,
    belief: u64,
    allowed_query_indices: &[usize],
    horizon: usize,
) -> Option<u32> {
    if !uniform_legal_actions(model, belief).is_empty() {
        return Some(0);
    }
    if horizon == 0 {
        return None;
    }
    let mut best: Option<u32> = None;
    for &qi in allowed_query_indices {
        let q = &model.queries[qi];
        let parts = partition_belief(q, belief);
        if parts.len() <= 1 {
            continue;
        }
        let mut worst_sub: u32 = 0;
        let mut ok = true;
        for (_, sub_mask) in parts {
            match brute_force_optimal_worst_cost(model, sub_mask, allowed_query_indices, horizon - 1)
            {
                Some(c) => worst_sub = worst_sub.max(c),
                None => {
                    ok = false;
                    break;
                }
            }
        }
        if ok {
            let cand = q.cost.saturating_add(worst_sub);
            best = Some(match best {
                None => cand,
                Some(b) => b.min(cand),
            });
        }
    }
    best
}

/// Non-adaptive optimal fixed batch (enumerates all subsets of `allowed_query_indices`).
/// Returns `(min_batch_cost, query_ids)` if a fixed upfront batch guarantees uniform fulfillment
/// across every resulting observation equivalence class.
pub fn solve_optimal_non_adaptive_batch(
    model: &ClusterEpistemicModel,
    initial_belief: u64,
    allowed_query_indices: &[usize],
) -> Option<(u32, Vec<String>)> {
    let m = allowed_query_indices.len();
    if m > 16 {
        return None;
    }
    let mut best: Option<(u32, Vec<String>)> = None;
    for subset in 0u32..(1u32 << m) {
        let mut cost = 0u32;
        let mut chosen = Vec::new();
        let mut buckets: Vec<u64> = vec![initial_belief];
        for (bit, &qi) in allowed_query_indices.iter().enumerate() {
            if (subset & (1u32 << bit)) != 0 {
                let q = &model.queries[qi];
                cost = cost.saturating_add(q.cost);
                chosen.push(q.id.clone());
                let mut next_buckets = Vec::new();
                for b in buckets {
                    for (_, sub) in partition_belief(q, b) {
                        next_buckets.push(sub);
                    }
                }
                buckets = next_buckets;
            }
        }
        let all_solved = buckets
            .iter()
            .all(|&b| !uniform_legal_actions(model, b).is_empty());
        if all_solved {
            let better = match &best {
                None => true,
                Some((bc, _)) => cost < *bc,
            };
            if better {
                best = Some((cost, chosen));
            }
        }
    }
    best
}

/// Baseline B3 (Naive Full Prefetch): runs ALL retiring queries up front before retirement.
/// Returns `(total_cost, all_branches_uniformly_solvable)`.
pub fn eval_full_prefetch_baseline(
    model: &ClusterEpistemicModel,
    initial_belief: u64,
) -> (u32, bool) {
    let mut cost = 0u32;
    let mut buckets = vec![initial_belief];
    for q in &model.queries {
        if q.retiring {
            cost = cost.saturating_add(q.cost);
            let mut next = Vec::new();
            for b in buckets {
                for (_, sub) in partition_belief(q, b) {
                    next.push(sub);
                }
            }
            buckets = next;
        }
    }
    let all_solved = buckets
        .iter()
        .all(|&b| !uniform_legal_actions(model, b).is_empty());
    (cost, all_solved)
}

/// Baseline B4 (Greedy Information-Gain Myopic Query Selection):
/// At each belief node, picks the splitting query maximizing `Shannon_entropy_gain / cost`
/// (with deterministic tie-breaking by lowest cost, then query index).
/// Does NOT perform lookahead over future obligation-aligned action intersections!
pub fn solve_greedy_entropy_baseline(
    model: &ClusterEpistemicModel,
    initial_belief: u64,
    allowed_query_indices: &[usize],
    horizon: usize,
) -> Option<(u32, u64, StrategyTree)> {
    fn recurse_greedy(
        model: &ClusterEpistemicModel,
        belief: u64,
        rem_horizon: usize,
        allowed: &[usize],
    ) -> Option<(u32, u64, StrategyTree)> {
        if let Some(act) = uniform_legal_actions(model, belief).into_iter().next() {
            return Some((0, 0, StrategyTree::Act { action: act }));
        }
        if rem_horizon == 0 {
            return None;
        }
        let n = belief.count_ones() as f64;
        let mut best_qi: Option<(usize, f64, u32)> = None;
        for &qi in allowed {
            let q = &model.queries[qi];
            let parts = partition_belief(q, belief);
            if parts.len() <= 1 {
                continue;
            }
            // Information gain in bits: H(outcomes) = -Σ (p_i * log2(p_i))
            let mut entropy = 0.0f64;
            for &sub in parts.values() {
                let p = (sub.count_ones() as f64) / n;
                if p > 0.0 {
                    entropy -= p * p.log2();
                }
            }
            let score = entropy / (q.cost.max(1) as f64);
            let take = match best_qi {
                None => true,
                Some((_, best_score, best_cost)) => {
                    score > best_score + 1e-12
                        || ((score - best_score).abs() <= 1e-12 && q.cost < best_cost)
                }
            };
            if take {
                best_qi = Some((qi, score, q.cost));
            }
        }
        let (qi, _, _) = best_qi?;
        let q = &model.queries[qi];
        let parts = partition_belief(q, belief);
        let mut max_sub = 0u32;
        let mut sum_world = 0u64;
        let mut branches = BTreeMap::new();
        for (obs, sub) in parts {
            let (wc, tw, tree) = recurse_greedy(model, sub, rem_horizon - 1, allowed)?;
            max_sub = max_sub.max(wc);
            sum_world = sum_world.saturating_add(tw);
            branches.insert(obs, tree);
        }
        let wcount = belief.count_ones() as u64;
        Some((
            q.cost.saturating_add(max_sub),
            (q.cost as u64).saturating_mul(wcount).saturating_add(sum_world),
            StrategyTree::Query {
                query_id: q.id.clone(),
                cost: q.cost,
                branches,
            },
        ))
    }

    recurse_greedy(model, initial_belief, horizon, allowed_query_indices)
}

/// Capability-Retirement Winning-Strategy Preservation Check (`Win_old => Win_new`):
/// Checks whether the new agent (which only has non-retiring queries) can still win without prefetch,
/// and if not, synthesizes the exact minimal pre-retirement adaptive query plan using retiring +
/// retained queries within `prefetch_budget`.
#[derive(Debug, Clone)]
pub struct RetirementAnalysis {
    pub old_verdict: GuaranteeVerdict,
    pub new_without_prefetch_verdict: GuaranteeVerdict,
    pub prefetch_plan_verdict: GuaranteeVerdict,
}

pub fn analyze_capability_retirement(
    model: &ClusterEpistemicModel,
    initial_belief: u64,
    horizon: usize,
    prefetch_budget: u32,
) -> Result<RetirementAnalysis, String> {
    let all_queries: Vec<usize> = (0..model.queries.len()).collect();
    let retained_queries: Vec<usize> = model
        .queries
        .iter()
        .enumerate()
        .filter(|(_, q)| !q.retiring)
        .map(|(i, _)| i)
        .collect();

    let old_verdict =
        solve_optimal_adaptive(model, initial_belief, &all_queries, horizon, u32::MAX)?;
    let new_without_prefetch_verdict =
        solve_optimal_adaptive(model, initial_belief, &retained_queries, horizon, u32::MAX)?;
    let prefetch_plan_verdict = solve_optimal_adaptive(
        model,
        initial_belief,
        &all_queries,
        horizon,
        prefetch_budget,
    )?;

    Ok(RetirementAnalysis {
        old_verdict,
        new_without_prefetch_verdict,
        prefetch_plan_verdict,
    })
}
