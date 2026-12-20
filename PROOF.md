# Proof & Formalization Blueprint — Erdős Problem #642 (JSP-000522)

This document maps **Section 5** of Xiaolin Wang (*Cycles with many chords: an inverse Ackermann bound*, `arXiv:2612.28629`, 2026) to the Lean 4.36.0 modules in this repository.

## High-Level Strategy

To disprove `f(n) = O(n)` (`Erdos642.TargetStatement`), it suffices via `Erdos642.targetStatement_of_unbounded_density` to construct, for every $C \in \mathbb{R}$, a finite simple graph $G$ on $\mathrm{Fin}\, n$ such that:
1. Every cycle in $G$ has strictly more vertices than chords (`CyclesHaveMoreVerticesThanChords G`).
2. $|E(G)| > C n$.

Rather than checking every cycle directly, the construction maintains two stronger invariants:
- **Local sparsity** `LocallySparse G a σ`: every nonempty $W \subseteq V$ with $|W| \le a$ spans at most $(1 + \sigma)|W| - 1$ edges.
- **Path-cover sparsity** `PathCoverSparse G τ C`: every $W \subseteq V$ covered by $p$ vertex-disjoint simple paths spans at most $(1 + \tau)|W| + C p$ edges.

Deleting one edge from a cycle yields a $1$-path cover of its vertex set (`cycle_hasPathCover_one`), so short cycles ($\le a$) are controlled by `LocallySparse` and long cycles ($> a$) are controlled by `PathCoverSparse`.

## Module Mapping

### 1. `Targets.lean` — Target Statement & Reduction
- Reproduces verbatim from `FormalConjectures/ErdosProblems/642.lean`:
  - `CyclesHaveMoreVerticesThanChords`
  - `maxEdges`
  - `TargetStatement := ¬ ((fun n : ℕ => (maxEdges n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ)))`
- Proves `isBigO_iff_uniform_edge_bound` and the sufficient criterion `targetStatement_of_unbounded_density`.

### 2. `Erdos642/Sparsity.lean` — Sparsity Bridge & Fast-Growing Hierarchy
- Defines `inducedEdgeSet`, `inducedEdgeCount`, `LocallySparse`, `GPath`, `HasPathCover`, and `PathCoverSparse`.
- Proves `cyclesHaveMoreVerticesThanChords_of_sparsity`: if `LocallySparse G a σ` ($\sigma < 1$) and `PathCoverSparse G τ C` ($\tau \le 3/4$, $4C \le a$), then `CyclesHaveMoreVerticesThanChords G`.
- Defines the Ackermann-type hierarchy `fastGrow 0 x = 2 ^ (x ^ 2)`, `fastGrow (i + 1) x = (fastGrow i)^[x] x` and proves `fastGrow_mono`, `le_fastGrow`, and `lt_fastGrow`.

### 3. `Erdos642/RandomMatching.lean` — Lemma 5.2 (Random Matching Preserves Local Sparsity)
- Given a graph $G_0$ with $|V| \le x m$, $\Delta(G_0) \le x$, and `LocallySparse G₀ (m / x) σ`, together with two disjoint vertex sets $S_1, S_2$ of equal size $b \ge m / x$.
- Proves **`lemma_5_2`**: by a first-moment counting argument over all permutations `π : Equiv.Perm (Fin b)`, there exist a matching `π` and a deletion set `D_del ⊆ S₂` with $|D_{\mathrm{del}}| \le F_0(x) / 2$ such that every surviving subset $W$ with $1 \le |W| \le m / F_0(x)$ spans at most $(1 + \sigma + 1/x)|W| - 1$ edges.

### 4. `Erdos642/PathCoverStep.lean` — Lemma 5.3 (Path-Cover Sparsity Step)
- Defines `C_param k`, `C_nat k`, `τ_param D k`, `η_param D k`, `K_param k`, and proves `C_add_two_div_K_le_tau_sub_eta`.
- Proves **`lemma_5_3`**: sequentially attaching bipartite pieces `(A_i, B_i)` with geometrically decreasing `|A_i|`, distance `> K_k` between attachment vertices `Z_i`, and local sparsity `(8 D C_k |A_i|, η_k)` yields `PathCoverSparse H (τ_param D k) (C_param k)`.

### 5. `Erdos642/Construction.lean` — Proposition 5.1 & Final Disproof
- Proves `fastGrow` composition bounds, `balanced_coloring`, `distBall_card_le`, and `child_dist_gt`.
- Inductively constructs the bipartite graphs of Proposition 5.1 (`prop_5_1`) via `3R` DFS-tree rounds using `lemma_5_2` at each leaf and `lemma_5_3` at the end, then proves `Erdos642.erdos_642_disproof : TargetStatement`.
