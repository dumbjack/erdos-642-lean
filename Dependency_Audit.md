# Dependency Audit — JSP-000522 (Erdős #642)

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib**: `leanprover-community/mathlib4` @ `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (precompiled cache reused via symlink from `/home/g4dumbjack/work/pp-irs-lower/.lake/packages`, < 1 MB additional disk used).
- **Key Mathlib Modules Verified**:
  - `Mathlib.Combinatorics.SimpleGraph.Walk.Chord` (`SimpleGraph.Walk.IsChord`, exact match to `FormalConjectures/ErdosProblems/642.lean`)
  - `Mathlib.Analysis.Asymptotics.Defs`, `Mathlib.Analysis.Asymptotics.Lemmas`
  - `Mathlib.Combinatorics.SimpleGraph.Acyclic`, `Subgraph`, `Walk.Operations`
- **Build Probe**: `lake build Targets Erdos642.Sparsity` succeeded in 2.2s (exit 0, 0 warnings, 0 sorry).
