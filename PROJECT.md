# JSP-000522 (Erdős Problem #642) — Lean 4 Disproof (Prove2Me v0)

- **Problem**: JSP-000522 / Erdős #642 (*How many edges can a graph have if every cycle has fewer chords than vertices?*)
- **Target**: `Erdos642.TargetStatement := ¬ ((fun n : ℕ => (maxEdges n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ)))` (exact match to `FormalConjectures/ErdosProblems/642.lean`).
- **Source Proof**: Xiaolin Wang, *Cycles with many chords: an inverse Ackermann bound*, arXiv:2612.28629 (17 Dec 2026), Section 5 (Lower Bound).
- **Host & Toolchain**: `lean-dev` (`~/work/jsp522-erdos642-lean`), `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (symlinked from `~/work/pp-irs-lower/.lake/packages`).
- **Status**: Prove2Me v0 initialized; `Targets.lean` and `Erdos642/Sparsity.lean` compiled 0-sorry, 0 warnings, standard 3 axioms only. Three blueprint cards (`C01_RandomMatching`, `C02_PathCoverStep`, `C03_Construction`) ready to claim.
