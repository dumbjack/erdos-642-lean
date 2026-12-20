module

public import Targets
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

@[expose] public section

/-!
# Sparsity Conditions and Path Covers for Erdős Problem #642 (JSP-000522)

Formalizes the two sparsity invariants from Section 5 of Xiaolin Wang (arXiv:2612.28629):
1. `LocallySparse G a σ`: every vertex subset `W` of size `1 ≤ |W| ≤ a` spans at most
   `(1 + σ) |W| - 1` edges.
2. `PathCoverSparse G τ C`: every vertex subset `W` covered by `p` vertex-disjoint paths
   spans at most `(1 + τ) |W| + C * p` edges.

Proves the key reduction `cyclesHaveMoreVerticesThanChords_of_sparsity`:
if `LocallySparse G a σ` (`σ < 1`) and `PathCoverSparse G τ C` (`τ ≤ 3/4`, `4 * C ≤ a`),
then `CyclesHaveMoreVerticesThanChords G`.

Also defines the Ackermann-type hierarchy `fastGrow : ℕ → ℕ → ℕ` (`F_0(x) = 2^(x^2)`,
`F_{i+1}(x) = F_i^[x](x)`) and proves its basic monotonicity properties.
-/

namespace Erdos642

open SimpleGraph

/-- The set of edges of `G` with both endpoints in `W : Finset V`. -/
def inducedEdgeSet {V : Type*} (G : SimpleGraph V) (W : Finset V) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | ∀ v ∈ e, v ∈ W}

/-- The number of edges of `G` induced on `W : Finset V`. -/
noncomputable def inducedEdgeCount {V : Type*} (G : SimpleGraph V) (W : Finset V) : ℕ :=
  (inducedEdgeSet G W).ncard

lemma inducedEdgeSet_finite {V : Type*} (G : SimpleGraph V) (W : Finset V) :
    (inducedEdgeSet G W).Finite := by
  have hsub : inducedEdgeSet G W ⊆ (W.sym2 : Set (Sym2 V)) := by
    intro e he
    simp only [Finset.mem_coe, Finset.mem_sym2_iff]
    exact he.2
  exact (W.sym2.finite_toSet).subset hsub

/-- Local sparsity with parameters `(a, σ)`: every nonempty `W` of size `≤ a` spans at most
`(1 + σ) |W| - 1` edges. -/
def LocallySparse {V : Type*} (G : SimpleGraph V) (a : ℕ) (σ : ℝ) : Prop :=
  ∀ W : Finset V, 1 ≤ W.card → W.card ≤ a →
    (inducedEdgeCount G W : ℝ) ≤ (1 + σ) * (W.card : ℝ) - 1

/-- A path in `G` packaged as a start vertex, end vertex, and a simple path walk. -/
structure GPath {V : Type*} (G : SimpleGraph V) where
  u : V
  v : V
  walk : G.Walk u v
  isPath : walk.IsPath

/-- Vertex set of a `GPath` as a `Finset`. -/
def GPath.verts {V : Type*} [DecidableEq V] {G : SimpleGraph V} (P : GPath G) : Finset V :=
  P.walk.support.toFinset

/-- A vertex subset `W` admits a path cover of size `p` if there exist at most `p`
pairwise vertex-disjoint simple paths in `G` whose union of vertex sets equals `W`. -/
def HasPathCover {V : Type*} [DecidableEq V] (G : SimpleGraph V) (W : Finset V) (p : ℕ) : Prop :=
  ∃ (L : List (GPath G)), L.length ≤ p ∧
    (L.Pairwise fun P Q => Disjoint P.verts Q.verts) ∧
    (L.foldr (fun P acc => P.verts ∪ acc) ∅ = W)

/-- Path-cover sparsity `P(τ, C)`: every `W` with a `p`-path cover spans at most
`(1 + τ) |W| + C * p` edges. -/
def PathCoverSparse {V : Type*} [DecidableEq V] (G : SimpleGraph V) (τ C : ℝ) : Prop :=
  ∀ (W : Finset V) (p : ℕ), HasPathCover G W p →
    (inducedEdgeCount G W : ℝ) ≤ (1 + τ) * (W.card : ℝ) + C * (p : ℝ)

/-- Every cycle of `G` has vertex set `W = c.support.toFinset` of cardinality `c.length`,
containing `c.edges.toFinset` (size `c.length`) disjoint from `{e | c.IsChord e}`. -/
lemma cycle_chords_add_length_le_inducedEdgeCount {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {v : V} {c : G.Walk v v} (hc : c.IsCycle) :
    {e : Sym2 V | c.IsChord e}.ncard + c.length ≤ inducedEdgeCount G c.support.toFinset := by
  have hdisj : Disjoint {e : Sym2 V | c.IsChord e} {e : Sym2 V | e ∈ c.edges} := by
    rw [Set.disjoint_left]
    intro e hch he
    exact hch.2.1 he
  have hsub : {e : Sym2 V | c.IsChord e} ∪ {e : Sym2 V | e ∈ c.edges} ⊆
      inducedEdgeSet G c.support.toFinset := by
    intro e he
    rcases he with hch | hedge
    · refine ⟨hch.1, fun x hx => ?_⟩
      induction e using Sym2.ind with
      | _ a b =>
        change c.IsChord s(a, b) at hch
        rw [Walk.isChord_sym2Mk] at hch
        simp only [Sym2.mem_iff] at hx
        simp only [List.mem_toFinset]
        rcases hx with rfl | rfl
        · exact hch.2.2.1
        · exact hch.2.2.2
    · refine ⟨c.edges_subset_edgeSet hedge, fun x hx => ?_⟩
      simp only [List.mem_toFinset]
      induction e using Sym2.ind with
      | _ a b =>
        change s(a, b) ∈ c.edges at hedge
        simp only [Sym2.mem_iff] at hx
        rcases hx with rfl | rfl
        · exact c.fst_mem_support_of_mem_edges hedge
        · exact c.snd_mem_support_of_mem_edges hedge
  have hfin_ind : (inducedEdgeSet G c.support.toFinset).Finite :=
    inducedEdgeSet_finite G c.support.toFinset
  have hfin_ch : {e : Sym2 V | c.IsChord e}.Finite :=
    hfin_ind.subset (Set.subset_union_left.trans hsub)
  have hfin_ed : {e : Sym2 V | e ∈ c.edges}.Finite :=
    hfin_ind.subset (Set.subset_union_right.trans hsub)
  have hed_card : {e : Sym2 V | e ∈ c.edges}.ncard = c.length := by
    have hnodup : c.edges.Nodup := hc.edges_nodup
    have hset : {e : Sym2 V | e ∈ c.edges} = (c.edges.toFinset : Set (Sym2 V)) := by
      ext e; simp
    rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup, Walk.length_edges]
  calc {e : Sym2 V | c.IsChord e}.ncard + c.length
      = {e : Sym2 V | c.IsChord e}.ncard + {e : Sym2 V | e ∈ c.edges}.ncard := by rw [hed_card]
    _ = ({e : Sym2 V | c.IsChord e} ∪ {e : Sym2 V | e ∈ c.edges}).ncard :=
        (Set.ncard_union_eq hdisj hfin_ch hfin_ed).symm
    _ ≤ (inducedEdgeSet G c.support.toFinset).ncard := Set.ncard_le_ncard hsub hfin_ind

lemma cycle_support_toFinset_card {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {v : V} {c : G.Walk v v} (hc : c.IsCycle) :
    c.support.toFinset.card = c.length := by
  have htail_nodup : c.support.tail.Nodup := hc.support_nodup
  have hset : c.support.toFinset = c.support.tail.toFinset := by
    cases c with
    | nil => exact absurd hc (by simp)
    | cons h p =>
      simp only [Walk.support_cons, List.tail_cons, List.toFinset_cons]
      have hv_mem : v ∈ p.support := p.end_mem_support
      exact Finset.insert_eq_of_mem (List.mem_toFinset.2 hv_mem)
  rw [hset, List.toFinset_card_of_nodup htail_nodup, List.length_tail, Walk.length_support]
  omega

/-- Deleting one edge of a cycle gives a 1-path cover of its vertex set. -/
lemma cycle_hasPathCover_one {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {v : V} {c : G.Walk v v} (hc : c.IsCycle) :
    HasPathCover G c.support.toFinset 1 := by
  cases c with
  | nil => exact absurd hc (by simp)
  | cons h p =>
    have hp_path : p.IsPath :=
      Walk.IsPath.mk' (by simpa [Walk.support_cons] using hc.support_nodup)
    refine ⟨[⟨_, v, p, hp_path⟩], le_rfl, List.pairwise_singleton _ _, ?_⟩
    simp only [List.foldr_cons, List.foldr_nil, Finset.union_empty, GPath.verts,
      Walk.support_cons, List.toFinset_cons]
    have hv_mem : v ∈ p.support := p.end_mem_support
    exact (Finset.insert_eq_of_mem (List.mem_toFinset.2 hv_mem)).symm

/-- **Main Sparsity-to-Chord-Light Bridge**:
If `G` is locally sparse `(a, σ)` with `σ < 1` and satisfies `PathCoverSparse G τ C`
with `τ ≤ 3/4` and `4 * C ≤ a`, then `CyclesHaveMoreVerticesThanChords G`. -/
theorem cyclesHaveMoreVerticesThanChords_of_sparsity {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {a : ℕ} {σ τ C : ℝ}
    (hloc : LocallySparse G a σ) (hσ : σ < 1)
    (hpc : PathCoverSparse G τ C) (hτ : τ ≤ 3 / 4) (ha : 4 * C ≤ (a : ℝ)) :
    CyclesHaveMoreVerticesThanChords G := by
  intro v c hc
  set W := c.support.toFinset
  have hWcard : W.card = c.length := cycle_support_toFinset_card hc
  have hlen_pos : 1 ≤ c.length := by
    have := hc.three_le_length
    omega
  have hedge := cycle_chords_add_length_le_inducedEdgeCount hc
  have hedge_real : ({e : Sym2 V | c.IsChord e}.ncard : ℝ) + (c.length : ℝ) ≤
      (inducedEdgeCount G W : ℝ) := by
    exact_mod_cast hedge
  by_cases hle : c.length ≤ a
  · have h1 := hloc W (by omega) (by omega)
    rw [hWcard] at h1
    have hlt : ({e : Sym2 V | c.IsChord e}.ncard : ℝ) < (c.length : ℝ) := by
      have hlen_r : (1 : ℝ) ≤ (c.length : ℝ) := by exact_mod_cast hlen_pos
      nlinarith
    exact_mod_cast hlt
  · push Not at hle
    have hcov : HasPathCover G W 1 := cycle_hasPathCover_one hc
    have h2 := hpc W 1 hcov
    rw [hWcard] at h2
    have ha_lt : (a : ℝ) < (c.length : ℝ) := by exact_mod_cast hle
    have hlen_r : (1 : ℝ) ≤ (c.length : ℝ) := by exact_mod_cast hlen_pos
    have hlt : ({e : Sym2 V | c.IsChord e}.ncard : ℝ) < (c.length : ℝ) := by
      push_cast at h2
      nlinarith
    exact_mod_cast hlt

/-- Fast-growing Ackermann-type hierarchy: `F 0 x = 2^(x^2)`, `F (i+1) x = (F i)^[x] x`. -/
def fastGrow : ℕ → ℕ → ℕ
  | 0, x => 2 ^ (x ^ 2)
  | i + 1, x => (fastGrow i)^[x] x

lemma fastGrow_zero (x : ℕ) : fastGrow 0 x = 2 ^ (x ^ 2) := rfl

lemma fastGrow_succ (i x : ℕ) : fastGrow (i + 1) x = (fastGrow i)^[x] x := rfl

lemma lt_fastGrow_zero (x : ℕ) : x < fastGrow 0 x := by
  rw [fastGrow_zero]
  calc x < 2 ^ x := Nat.lt_two_pow_self
    _ ≤ 2 ^ (x ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)

lemma fastGrow_zero_mono {x y : ℕ} (h : x ≤ y) : fastGrow 0 x ≤ fastGrow 0 y := by
  rw [fastGrow_zero, fastGrow_zero]
  exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_left h 2)

lemma iterate_mono_val {f : ℕ → ℕ} (hf : ∀ a b, a ≤ b → f a ≤ f b)
    (n : ℕ) {x y : ℕ} (h : x ≤ y) : f^[n] x ≤ f^[n] y := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact hf _ _ ih

lemma iterate_le_iterate_of_id_le {f : ℕ → ℕ}
    (hinc : ∀ a, a ≤ f a) {m n : ℕ} (hmn : m ≤ n) (x : ℕ) :
    f^[m] x ≤ f^[n] x := by
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih =>
    simp only [Function.iterate_succ_apply']
    exact ih.trans (hinc _)

lemma fastGrow_mono_and_gt :
    ∀ i : ℕ, (∀ x, 1 ≤ x → x < fastGrow i x) ∧ (∀ x, x ≤ fastGrow i x) ∧
      (∀ x y, x ≤ y → fastGrow i x ≤ fastGrow i y) := by
  intro i
  induction i with
  | zero =>
    exact ⟨fun x _ => lt_fastGrow_zero x, fun x => (lt_fastGrow_zero x).le,
      fun _ _ h => fastGrow_zero_mono h⟩
  | succ i ih =>
    rcases ih with ⟨hgt, hinc, hmono⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      cases x with
      | zero => omega
      | succ n =>
        rw [fastGrow_succ, Function.iterate_succ_apply']
        have hpos : 1 ≤ (fastGrow i)^[n] (n + 1) := by
          have h0 : n + 1 ≤ (fastGrow i)^[n] (n + 1) :=
            iterate_le_iterate_of_id_le hinc (Nat.zero_le n) (n + 1)
          omega
        exact lt_of_le_of_lt (iterate_le_iterate_of_id_le hinc (Nat.zero_le n) (n + 1))
          (hgt _ hpos)
    · intro x
      rw [fastGrow_succ]
      exact iterate_le_iterate_of_id_le hinc (Nat.zero_le x) x
    · intro x y hxy
      rw [fastGrow_succ, fastGrow_succ]
      exact (iterate_mono_val hmono x hxy).trans (iterate_le_iterate_of_id_le hinc hxy y)

lemma fastGrow_mono (i : ℕ) {x y : ℕ} (h : x ≤ y) : fastGrow i x ≤ fastGrow i y :=
  (fastGrow_mono_and_gt i).2.2 x y h

lemma le_fastGrow (i x : ℕ) : x ≤ fastGrow i x :=
  (fastGrow_mono_and_gt i).2.1 x

lemma lt_fastGrow (i : ℕ) {x : ℕ} (hx : 1 ≤ x) : x < fastGrow i x :=
  (fastGrow_mono_and_gt i).1 x hx

end Erdos642
