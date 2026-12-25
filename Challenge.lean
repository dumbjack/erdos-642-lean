module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Chord
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Erdős Problem #642 (JSP-000522): Cycles with More Vertices than Chords — Challenge

Disproof of Erdős Problem #642 (`FormalConjectures/ErdosProblems/642.lean`), proving that
the maximum number `f(n)` of edges in an `n`-vertex simple graph in which every cycle has
strictly more vertices than chords is NOT `O(n)`.
-/

open Filter

namespace Erdos642Registry

/-- Every cycle of the graph `G` has more vertices than chords. -/
def CyclesHaveMoreVerticesThanChords {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ (v : V) (c : G.Walk v v), c.IsCycle → {e : Sym2 V | c.IsChord e}.ncard < c.length

open scoped Classical in
/-- The maximal number `f(n)` of edges of a graph on `n` vertices in which every cycle has more
vertices than chords. -/
noncomputable def maxEdges (n : ℕ) : ℕ :=
  (Finset.univ.filter fun G : SimpleGraph (Fin n) => CyclesHaveMoreVerticesThanChords G).sup
    fun G => G.edgeSet.ncard

/-- Disproof of `erdos_642`: `f(n)` is NOT `O(n)`. -/
theorem erdos_642_disproof :
    ¬ ((fun n : ℕ => (maxEdges n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ))) := by
  sorry

end Erdos642Registry
