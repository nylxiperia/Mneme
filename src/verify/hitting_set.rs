//! Shared budgeted exact Branch-and-Bound Minimum Hitting-Set solver used by both
//! L4 Bitmask (`l4_bitmask`) and L4 Symbolic CEGAR (`symbolic_l4`).
//!
//! Uses greedy frequency upper-bounding + candidate exclusion on backtrack (explores
//! subsets in 2^m instead of permutations in m!) + `+1` uncovered-edge lower-bound pruning.

use std::collections::BTreeMap;

/// True iff every element of sorted slice `small` appears in sorted slice `large`.
#[cfg(feature = "symbolic-l4")]
pub(crate) fn is_subset(small: &[usize], large: &[usize]) -> bool {
    small.iter().all(|x| large.binary_search(x).is_ok())
}

/// Solve minimum hitting set over sorted hyperedges within `max_bnb_nodes`.
/// Returns `(chosen_vertices, is_provably_minimal)`.
pub(crate) fn solve_edges_bnb(edges: &[Vec<usize>], max_bnb_nodes: usize) -> (Vec<usize>, bool) {
    if edges.is_empty() {
        return (Vec::new(), true);
    }

    // Greedy frequency upper bound
    let mut uncovered: Vec<usize> = (0..edges.len()).collect();
    let mut best = Vec::new();
    while !uncovered.is_empty() {
        let mut freq: BTreeMap<usize, usize> = BTreeMap::new();
        for &ei in &uncovered {
            for &v in &edges[ei] {
                *freq.entry(v).or_insert(0) += 1;
            }
        }
        let best_v = freq
            .into_iter()
            .max_by(|a, b| a.1.cmp(&b.1).then_with(|| b.0.cmp(&a.0)))
            .map(|(v, _)| v)
            .expect("non-empty uncovered");
        best.push(best_v);
        uncovered.retain(|&ei| edges[ei].binary_search(&best_v).is_err());
    }

    let max_var = edges
        .iter()
        .flat_map(|e| e.iter().copied())
        .max()
        .unwrap_or(0);
    let mut chosen_mask = vec![false; max_var + 1];
    let mut forbidden_mask = vec![false; max_var + 1];
    let mut current = Vec::with_capacity(best.len());
    let mut nodes = 0usize;
    let mut budget_hit = false;

    bnb_rec(
        edges,
        &mut chosen_mask,
        &mut forbidden_mask,
        &mut current,
        &mut best,
        &mut nodes,
        max_bnb_nodes,
        &mut budget_hit,
    );
    (best, !budget_hit)
}

#[allow(clippy::too_many_arguments)]
fn bnb_rec(
    edges: &[Vec<usize>],
    chosen_mask: &mut [bool],
    forbidden_mask: &mut [bool],
    current: &mut Vec<usize>,
    best: &mut Vec<usize>,
    nodes: &mut usize,
    max_bnb_nodes: usize,
    budget_hit: &mut bool,
) {
    *nodes += 1;
    if *nodes > max_bnb_nodes {
        *budget_hit = true;
        return;
    }

    // Pick the uncovered edge with the fewest non-forbidden candidates (minimum-remaining-values heuristic!).
    // If any uncovered edge has 0 non-forbidden candidates, this subtree is dead -> prune immediately!
    let mut chosen_edge: Option<&[usize]> = None;
    let mut min_avail = usize::MAX;
    for e in edges {
        if e.iter().any(|&v| chosen_mask[v]) {
            continue;
        }
        let avail = e.iter().filter(|&&v| !forbidden_mask[v]).count();
        if avail == 0 {
            return;
        }
        if avail < min_avail {
            min_avail = avail;
            chosen_edge = Some(e.as_slice());
            if avail == 1 {
                break;
            }
        }
    }

    let Some(edge) = chosen_edge else {
        // All edges covered -> new strictly better incumbent!
        *best = current.clone();
        return;
    };

    // Since at least one uncovered edge remains, we need >= current.len() + 1 vertices to cover it.
    if current.len() + 1 >= best.len() {
        return;
    }

    // Score remaining non-forbidden candidates by uncovered-edge frequency (descending, tie-break by index)
    let mut scored: Vec<(usize, usize)> = edge
        .iter()
        .copied()
        .filter(|&v| !forbidden_mask[v])
        .map(|v| {
            let count = edges
                .iter()
                .filter(|e| {
                    !e.iter().any(|&c| chosen_mask[c]) && e.binary_search(&v).is_ok()
                })
                .count();
            (v, count)
        })
        .collect();
    scored.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));

    // Branch with candidate exclusion: after exploring `cand`, forbid `cand` in all sibling branches
    // so identical subsets are NEVER explored in multiple permutations!
    let mut newly_forbidden = Vec::with_capacity(scored.len());
    for (cand, _) in scored {
        chosen_mask[cand] = true;
        current.push(cand);
        bnb_rec(
            edges,
            chosen_mask,
            forbidden_mask,
            current,
            best,
            nodes,
            max_bnb_nodes,
            budget_hit,
        );
        current.pop();
        chosen_mask[cand] = false;
        if *budget_hit {
            break;
        }
        forbidden_mask[cand] = true;
        newly_forbidden.push(cand);
    }

    for v in newly_forbidden {
        forbidden_mask[v] = false;
    }
}
