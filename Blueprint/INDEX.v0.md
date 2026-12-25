# Blueprint Index (v0) — JSP-000522 (Erdős #642)

| Card | Module | Status | Dependencies | Summary |
| :--- | :--- | :--- | :--- | :--- |
| C00 | `Targets.lean`, `Erdos642/Sparsity.lean` | VERIFIED | Mathlib only | Exact FC #642 definitions, `isBigO_iff_uniform_edge_bound`, `cyclesHaveMoreVerticesThanChords_of_sparsity`, `fastGrow` hierarchy |
| C01 | `Erdos642/RandomMatching.lean` | READY | C00 | Lemma 5.2 (arXiv:2612.28629): first-moment random bijection preserving local sparsity `(m/F_0(x), σ + 1/x)` with `≤ F_0(x)/2` deletions (verified threshold `x ≥ 100`, falling factorial `(2w/b)^(j+h)`) |
| C02 | `Erdos642/PathCoverStep.lean` | READY | C00 | Lemma 5.3 (arXiv:2612.28629): deterministic path-cover sparsity `P(τ_k, C_k)` preserved under successive bipartite piece additions with `u_{i+1} ≤ u_i/2` and pairwise distance `> K_k` in `H_{i-1}` |
| C03 | `Erdos642/Construction.lean` | BLOCKED (C01, C02) | C00, C01, C02 | Proposition 5.1 (balanced `ℓ`-coloring, depth-`d_k` DFS tree, `3R` rounds, induction on `k = 1..D`) and final `erdos_642_disproof : TargetStatement` |
