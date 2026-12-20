module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Chord
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Target Statements for Erdős Problem #642 (JSP-000522)

Exact definitions matching `FormalConjectures/ErdosProblems/642.lean`:
- `Erdos642.CyclesHaveMoreVerticesThanChords`
- `Erdos642.maxEdges`
- `Erdos642.isBigO_iff_uniform_edge_bound`
- `Erdos642.TargetStatement`: disproof of `erdos_642`, i.e., `¬ (maxEdges n = O(n))`.

References:
- [erdosproblems.com/642](https://www.erdosproblems.com/642)
- Xiaolin Wang, *Cycles with many chords: an inverse Ackermann bound*, arXiv:2612.28629 (2026).
-/

open Filter

namespace Erdos642

/-- Every cycle of the graph `G` has more vertices than chords. -/
def CyclesHaveMoreVerticesThanChords {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ (v : V) (c : G.Walk v v), c.IsCycle → {e : Sym2 V | c.IsChord e}.ncard < c.length

open scoped Classical in
/-- The maximal number `f(n)` of edges of a graph on `n` vertices in which every cycle has more
vertices than chords. -/
noncomputable def maxEdges (n : ℕ) : ℕ :=
  (Finset.univ.filter fun G : SimpleGraph (Fin n) => CyclesHaveMoreVerticesThanChords G).sup
    fun G => G.edgeSet.ncard

/-- Exact disproof target for `FormalConjectures/ErdosProblems/642.lean` (`erdos_642`):
`f(n)` is NOT `O(n)`. -/
def TargetStatement : Prop :=
  ¬ ((fun n : ℕ => (maxEdges n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ)))

theorem cyclesHaveMoreVerticesThanChords_of_isAcyclic {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) : CyclesHaveMoreVerticesThanChords G :=
  fun _ c hc => absurd hc (hG c)

open scoped Classical in
theorem le_maxEdges {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : CyclesHaveMoreVerticesThanChords G) : G.edgeSet.ncard ≤ maxEdges n := by
  unfold maxEdges
  exact Finset.le_sup (f := fun H : SimpleGraph (Fin n) => H.edgeSet.ncard)
    (Finset.mem_filter.2 ⟨Finset.mem_univ G, hG⟩)

theorem exists_maxEdges (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), CyclesHaveMoreVerticesThanChords G ∧
      G.edgeSet.ncard = maxEdges n := by
  classical
  have hne : (Finset.univ.filter fun G : SimpleGraph (Fin n) =>
      CyclesHaveMoreVerticesThanChords G).Nonempty := by
    refine ⟨⊥, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    exact cyclesHaveMoreVerticesThanChords_of_isAcyclic SimpleGraph.isAcyclic_bot
  obtain ⟨G, hG, hmax⟩ := Finset.exists_mem_eq_sup _ hne (fun G => G.edgeSet.ncard)
  exact ⟨G, (Finset.mem_filter.1 hG).2, hmax.symm⟩

theorem maxEdges_le_choose_two (n : ℕ) : maxEdges n ≤ n.choose 2 := by
  classical
  obtain ⟨G, _, hG⟩ := exists_maxEdges n
  rw [← hG]
  simpa only [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card', Fintype.card_fin] using
    G.card_edgeFinset_le_card_choose_two

theorem maxEdges_zero : maxEdges 0 = 0 := by
  have := maxEdges_le_choose_two 0
  simpa using this

/-- Equivalence between `f(n) = O(n)` and a uniform linear edge bound on admissible finite graphs. -/
theorem isBigO_iff_uniform_edge_bound :
    ((fun n : ℕ => (maxEdges n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ))) ↔
      ∃ C : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        CyclesHaveMoreVerticesThanChords G → (G.edgeSet.ncard : ℝ) ≤ C * n := by
  have hzero : ∀ n : ℕ, (n : ℝ) = 0 → (maxEdges n : ℝ) = 0 := by
    intro n hn
    have : n = 0 := by exact_mod_cast hn
    simp [this, maxEdges_zero]
  rw [Asymptotics.isBigO_nat_atTop_iff hzero]
  simp only [Real.norm_natCast]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, fun n G hG => ?_⟩
    exact (Nat.cast_le.2 (le_maxEdges G hG)).trans (hC n)
  · rintro ⟨C, hC⟩
    refine ⟨C, fun n => ?_⟩
    obtain ⟨G, hG, hmax⟩ := exists_maxEdges n
    simpa [hmax] using hC n G hG

/-- Sufficient criterion to disprove `erdos_642`: for every `C : ℝ`, there exists an admissible
graph on `Fin n` with strictly more than `C * n` edges. -/
theorem targetStatement_of_unbounded_density
    (h : ∀ C : ℝ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      CyclesHaveMoreVerticesThanChords G ∧ C * n < (G.edgeSet.ncard : ℝ)) :
    TargetStatement := by
  rw [TargetStatement, isBigO_iff_uniform_edge_bound]
  rintro ⟨C, hC⟩
  obtain ⟨n, G, hG, hgt⟩ := h C
  exact not_le_of_gt hgt (hC n G hG)

end Erdos642
