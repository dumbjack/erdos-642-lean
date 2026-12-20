import Targets
import Erdos642.Sparsity
import Erdos642.RandomMatching
import Erdos642.PathCoverStep
import Erdos642.Construction

/-!
# Erdős Problem #642 — Disproof (JSP-000522)

Root library import file exporting the target definitions (`Targets.lean`) and the complete
disproof pipeline (`Erdos642.Sparsity`, `Erdos642.RandomMatching`, `Erdos642.PathCoverStep`,
`Erdos642.Construction`) establishing `Erdos642.erdos_642_disproof : Erdos642.TargetStatement`.

References:
- [erdosproblems.com/642](https://www.erdosproblems.com/642)
- Xiaolin Wang, *Cycles with many chords: an inverse Ackermann bound*, arXiv:2612.28629 (2026).
- `google-deepmind/formal-conjectures`: `FormalConjectures/ErdosProblems/642.lean`.
-/
