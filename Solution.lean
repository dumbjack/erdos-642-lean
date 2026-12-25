module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Chord
public import Mathlib.Data.Set.Card
import Erdos642

@[expose] public section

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
    ¬ ((fun n : ℕ => (maxEdges n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ))) :=
  Erdos642.erdos_642_disproof

end Erdos642Registry
