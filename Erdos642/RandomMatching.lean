module

public import Erdos642.Sparsity
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Lemma 5.2: Preserving Local Sparsity under a Random Matching

Formalizes Lemma 5.2 of Xiaolin Wang (*Cycles with many chords: an inverse Ackermann bound*,
arXiv:2612.28629): joining two disjoint vertex sets `S₁, S₂` of equal size `b ≥ m / x` in a
locally sparse graph `G₀` (with `|V| ≤ x * m`, max degree `≤ x`, local sparsity `(m / x, σ)`)
by a uniformly random bijection `π : Equiv.Perm (Fin b)` produces, after deleting at most
`F₀(x) / 2` vertices from `S₂`, a graph that is locally sparse with parameters
`(m / F₀(x), σ + 1 / x)`.
-/

namespace Erdos642

open SimpleGraph Finset

section GraphHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The matching graph induced by embeddings `e₁, e₂ : Fin b ↪ V` with disjoint ranges and
a permutation `π : Equiv.Perm (Fin b)`. -/
def matchingGraph {b : ℕ} (e₁ e₂ : Fin b ↪ V) (hdisj : Disjoint (univ.image e₁) (univ.image e₂))
    (π : Equiv.Perm (Fin b)) : SimpleGraph V where
  Adj u v := (∃ i : Fin b, u = e₁ i ∧ v = e₂ (π i)) ∨ (∃ i : Fin b, v = e₁ i ∧ u = e₂ (π i))
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩
    · have hu1 : u ∈ univ.image e₁ := mem_image.2 ⟨i, mem_univ _, h1.symm⟩
      have hu2 : u ∈ univ.image e₂ := mem_image.2 ⟨π i, mem_univ _, h2.symm⟩
      exact disjoint_left.1 hdisj hu1 hu2
    · have hu1 : u ∈ univ.image e₁ := mem_image.2 ⟨i, mem_univ _, h1.symm⟩
      have hu2 : u ∈ univ.image e₂ := mem_image.2 ⟨π i, mem_univ _, h2.symm⟩
      exact disjoint_left.1 hdisj hu1 hu2⟩

/-- Number of matching edges of `π` with both endpoints in `W`. -/
def matchingEdgeCount {b : ℕ} (e₁ e₂ : Fin b ↪ V) (π : Equiv.Perm (Fin b)) (W : Finset V) : ℕ :=
  (univ.filter fun i : Fin b => e₁ i ∈ W ∧ e₂ (π i) ∈ W).card

omit [Fintype V] in
lemma inducedEdgeCount_sup_matching_le {b : ℕ} (G₀ : SimpleGraph V)
    (e₁ e₂ : Fin b ↪ V) (hdisj : Disjoint (univ.image e₁) (univ.image e₂))
    (π : Equiv.Perm (Fin b)) (W : Finset V) :
    inducedEdgeCount (G₀ ⊔ matchingGraph e₁ e₂ hdisj π) W ≤
      inducedEdgeCount G₀ W + matchingEdgeCount e₁ e₂ π W := by
  classical
  let M := matchingGraph e₁ e₂ hdisj π
  have hsub : inducedEdgeSet (G₀ ⊔ M) W ⊆ inducedEdgeSet G₀ W ∪ inducedEdgeSet M W := by
    intro e he
    rcases he with ⟨heG, heW⟩
    induction e using Sym2.ind with
    | _ u v =>
      rcases heG with h1 | h2
      · exact Or.inl ⟨h1, heW⟩
      · exact Or.inr ⟨h2, heW⟩
  have h1 : inducedEdgeCount (G₀ ⊔ M) W ≤ inducedEdgeCount G₀ W + inducedEdgeCount M W := by
    unfold inducedEdgeCount
    calc (inducedEdgeSet (G₀ ⊔ M) W).ncard
        ≤ (inducedEdgeSet G₀ W ∪ inducedEdgeSet M W).ncard :=
          Set.ncard_le_ncard hsub
            ((inducedEdgeSet_finite G₀ W).union (inducedEdgeSet_finite M W))
      _ ≤ (inducedEdgeSet G₀ W).ncard + (inducedEdgeSet M W).ncard :=
          Set.ncard_union_le _ _
  have h2 : inducedEdgeCount M W ≤ matchingEdgeCount e₁ e₂ π W := by
    let S := univ.filter fun i : Fin b => e₁ i ∈ W ∧ e₂ (π i) ∈ W
    let f : Fin b → Sym2 V := fun i => s(e₁ i, e₂ (π i))
    have hcov : inducedEdgeSet M W ⊆ (S.image f : Set (Sym2 V)) := by
      intro e he
      rcases he with ⟨heM, heW⟩
      induction e using Sym2.ind with
      | _ u v =>
        change M.Adj u v at heM
        simp only [mem_coe, mem_image]
        rcases heM with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
        · refine ⟨i, ?_, rfl⟩
          simp only [S, mem_filter, mem_univ, true_and]
          exact ⟨heW _ (Sym2.mem_mk_left _ _), heW _ (Sym2.mem_mk_right _ _)⟩
        · refine ⟨i, ?_, Sym2.eq_swap⟩
          simp only [S, mem_filter, mem_univ, true_and]
          exact ⟨heW _ (Sym2.mem_mk_right _ _), heW _ (Sym2.mem_mk_left _ _)⟩
    unfold inducedEdgeCount matchingEdgeCount
    calc (inducedEdgeSet M W).ncard
        ≤ ((S.image f : Finset (Sym2 V)) : Set (Sym2 V)).ncard :=
          Set.ncard_le_ncard hcov (S.image f).finite_toSet
      _ = (S.image f).card := Set.ncard_coe_finset _
      _ ≤ S.card := card_image_le
  exact h1.trans (Nat.add_le_add_left h2 _)

/-- Fintype instance on connected components of any finite simple graph. -/
@[instance_reducible]
noncomputable def connectedComponentFintype {α : Type*} [Fintype α] (H : SimpleGraph α) :
    Fintype H.ConnectedComponent := by
  have : Finite H.ConnectedComponent := Finite.of_surjective _ Quot.mk_surjective
  exact Fintype.ofFinite _

/-- Number of connected components of the induced subgraph `G[W]`. -/
noncomputable def compCount (G : SimpleGraph V) (W : Finset V) : ℕ :=
  letI := connectedComponentFintype (G.induce (W : Set V))
  Fintype.card (G.induce (W : Set V)).ConnectedComponent

omit [Fintype V] [DecidableEq V] in
lemma compCount_pos_of_nonempty (G : SimpleGraph V) {W : Finset V} (hW : 1 ≤ W.card) :
    1 ≤ compCount G W := by
  obtain ⟨v, hv⟩ := card_pos.1 (by omega : 0 < W.card)
  unfold compCount
  let _ := connectedComponentFintype (G.induce (W : Set V))
  have : Nonempty (G.induce (W : Set V)).ConnectedComponent :=
    ⟨(G.induce (W : Set V)).connectedComponentMk ⟨v, hv⟩⟩
  exact Fintype.card_pos

omit [Fintype V] [DecidableEq V] in
lemma compCount_le_card (G : SimpleGraph V) (W : Finset V) :
    compCount G W ≤ W.card := by
  unfold compCount
  let _ := connectedComponentFintype (G.induce (W : Set V))
  have hsurj : Function.Surjective (G.induce (W : Set V)).connectedComponentMk :=
    Quot.mk_surjective
  have h1 := Fintype.card_le_of_surjective _ hsurj
  simpa [Fintype.card_coe] using h1

lemma inducedEdgeCount_le_of_locallySparse_components (G : SimpleGraph V) {a : ℕ} {σ : ℝ}
    (hloc : LocallySparse G a σ) {W : Finset V} (hWa : W.card ≤ a) :
    (inducedEdgeCount G W : ℝ) ≤ (1 + σ) * (W.card : ℝ) - (compCount G W : ℝ) := by
  classical
  let H := G.induce (W : Set V)
  let _ : Fintype H.ConnectedComponent := connectedComponentFintype H
  let Sc : H.ConnectedComponent → Finset V := fun c =>
    (univ.filter fun x : {v // v ∈ W} => H.connectedComponentMk x = c).map
      ⟨Subtype.val, Subtype.val_injective⟩
  have hSc_sub : ∀ c, Sc c ⊆ W := by
    intro c v hv
    simp only [Sc, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk] at hv
    rcases hv with ⟨x, _, rfl⟩
    exact x.2
  have hSc_pos : ∀ c, 1 ≤ (Sc c).card := by
    intro c
    obtain ⟨x, hx⟩ := c.exists_rep
    exact card_pos.2 ⟨x.1, by
      simp only [Sc, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
      exact ⟨x, hx, rfl⟩⟩
  have hdisj : Set.PairwiseDisjoint ((univ : Finset H.ConnectedComponent) : Set H.ConnectedComponent) Sc := by
    intro c₁ _ c₂ _ hne
    change Disjoint (Sc c₁) (Sc c₂)
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Sc, mem_map, mem_filter, mem_univ, true_and,
      Function.Embedding.coeFn_mk] at hv1 hv2
    rcases hv1 with ⟨x₁, hx₁, rfl⟩
    rcases hv2 with ⟨x₂, hx₂, heq⟩
    have : x₁ = x₂ := Subtype.ext heq.symm
    rw [this] at hx₁
    exact hne (hx₁.symm.trans hx₂)
  have hbiU : univ.biUnion Sc = W := by
    ext v
    simp only [mem_biUnion, mem_univ, true_and, Sc, mem_map, mem_filter,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_, x, _, rfl⟩; exact x.2
    · intro hv; exact ⟨H.connectedComponentMk ⟨v, hv⟩, ⟨v, hv⟩, rfl, rfl⟩
  have hcard_sum : ∑ c : H.ConnectedComponent, (Sc c).card = W.card := by
    rw [← card_biUnion hdisj, hbiU]
  have hedge_sub : inducedEdgeSet G W ⊆ ⋃ c : H.ConnectedComponent, inducedEdgeSet G (Sc c) := by
    intro e he
    rcases he with ⟨heG, heW⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hu : u ∈ W := heW u (Sym2.mem_mk_left _ _)
      have hv : v ∈ W := heW v (Sym2.mem_mk_right _ _)
      have hadj : H.Adj ⟨u, hu⟩ ⟨v, hv⟩ := heG
      let c := H.connectedComponentMk ⟨u, hu⟩
      have hcv : H.connectedComponentMk ⟨v, hv⟩ = c :=
        (ConnectedComponent.sound (Adj.reachable hadj)).symm
      refine Set.mem_iUnion.2 ⟨c, heG, fun x hx => ?_⟩
      simp only [Sym2.mem_iff] at hx
      simp only [Sc, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
      rcases hx with hxu | hxv
      · exact ⟨⟨u, hu⟩, rfl, hxu.symm⟩
      · exact ⟨⟨v, hv⟩, hcv, hxv.symm⟩
  have hedge_le : inducedEdgeCount G W ≤ ∑ c : H.ConnectedComponent, inducedEdgeCount G (Sc c) := by
    unfold inducedEdgeCount
    have hfin : (⋃ c : H.ConnectedComponent, inducedEdgeSet G (Sc c)).Finite :=
      Set.finite_iUnion fun c => inducedEdgeSet_finite G (Sc c)
    calc (inducedEdgeSet G W).ncard
        ≤ (⋃ c : H.ConnectedComponent, inducedEdgeSet G (Sc c)).ncard :=
          Set.ncard_le_ncard hedge_sub hfin
      _ ≤ ∑ c : H.ConnectedComponent, (inducedEdgeSet G (Sc c)).ncard := by
          have hset : (⋃ c : H.ConnectedComponent, inducedEdgeSet G (Sc c)) =
              (univ.biUnion fun c => (inducedEdgeSet_finite G (Sc c)).toFinset : Finset (Sym2 V)) := by
            ext e
            simp only [Set.mem_iUnion, mem_coe, mem_biUnion, mem_univ, true_and,
              Set.Finite.mem_toFinset]
          rw [hset, Set.ncard_coe_finset]
          calc (univ.biUnion fun c => (inducedEdgeSet_finite G (Sc c)).toFinset).card
              ≤ ∑ c : H.ConnectedComponent, (inducedEdgeSet_finite G (Sc c)).toFinset.card :=
                card_biUnion_le
            _ = ∑ c : H.ConnectedComponent, (inducedEdgeSet G (Sc c)).ncard := by
                refine sum_congr rfl fun c _ => ?_
                rw [Set.ncard_eq_toFinset_card _ (inducedEdgeSet_finite G (Sc c))]
  have hcomp_eq : compCount G W = Fintype.card H.ConnectedComponent := rfl
  calc (inducedEdgeCount G W : ℝ)
      ≤ ∑ c : H.ConnectedComponent, (inducedEdgeCount G (Sc c) : ℝ) := by
        exact_mod_cast hedge_le
    _ ≤ ∑ c : H.ConnectedComponent, ((1 + σ) * ((Sc c).card : ℝ) - 1) := by
        refine sum_le_sum fun c _ => hloc (Sc c) (hSc_pos c)
          ((card_le_card (hSc_sub c)).trans hWa)
    _ = (1 + σ) * (∑ c : H.ConnectedComponent, ((Sc c).card : ℝ)) -
          (Fintype.card H.ConnectedComponent : ℝ) := by
        rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_one]
    _ = (1 + σ) * (W.card : ℝ) - (compCount G W : ℝ) := by
        rw [hcomp_eq]
        have : (∑ c : H.ConnectedComponent, ((Sc c).card : ℝ)) = (W.card : ℝ) := by
          exact_mod_cast hcard_sum
        rw [this]

end GraphHelpers

section ConnectedWalkCounting

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- Every connected induced subgraph on a nonempty `C : Finset V` containing `r` admits a closed
walk from `r` to `r` of length `2 * (C.card - 1)` whose vertex support equals `C`. -/
lemma exists_closed_walk_of_connected (G : SimpleGraph V) :
    ∀ n : ℕ, ∀ (C : Finset V) (r : V), C.card = n → r ∈ C →
      (G.induce (C : Set V)).Connected →
      ∃ w : G.Walk r r, w.length = 2 * (n - 1) ∧ w.support.toFinset = C := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro C r hcard hr hconn
    classical
    by_cases h1 : n ≤ 1
    · have hC : C = {r} := by
        have hle : C.card ≤ 1 := by omega
        exact eq_singleton_iff_unique_mem.2 ⟨hr, fun x hx =>
          card_le_one.1 hle x hx r hr⟩
      refine ⟨Walk.nil, ?_, ?_⟩
      · simp only [Walk.length_nil]; omega
      · simp [hC]
    · push Not at h1
      let C' : Finset V := C.erase r
      let H' : SimpleGraph {x : V // x ∈ C'} := G.induce (C' : Set V)
      let _ : Fintype H'.ConnectedComponent := connectedComponentFintype H'
      let comps : Finset (H'.ConnectedComponent) := univ
      let Sc : H'.ConnectedComponent → Finset V := fun c =>
        (univ.filter fun x : {v // v ∈ C'} => H'.connectedComponentMk x = c).map
          ⟨Subtype.val, Subtype.val_injective⟩
      have hcomp_props : ∀ c : H'.ConnectedComponent,
          ∃ u ∈ Sc c, G.Adj r u ∧
            ∃ w : G.Walk u u, w.length = 2 * ((Sc c).card - 1) ∧ w.support.toFinset = Sc c := by
        intro c
        have hSc_sub_C' : Sc c ⊆ C' := by
          intro v hv
          simp only [Sc, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk] at hv
          rcases hv with ⟨x, _, rfl⟩
          exact x.2
        have hSc_sub_C : Sc c ⊆ C := hSc_sub_C'.trans (erase_subset _ _)
        have hSc_ne : (Sc c).Nonempty := by
          obtain ⟨x, hx⟩ := c.exists_rep
          refine ⟨x.1, ?_⟩
          simp only [Sc, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
          exact ⟨x, hx, rfl⟩
        have hSc_lt : (Sc c).card < n := by
          have : (Sc c).card ≤ C'.card := card_le_card hSc_sub_C'
          have : C'.card = n - 1 := by rw [card_erase_of_mem hr, hcard]
          omega
        have hadj_r : ∃ u ∈ Sc c, G.Adj r u := by
          obtain ⟨v0, hv0⟩ := hSc_ne
          have hreach : (G.induce (C : Set V)).Reachable ⟨r, hr⟩ ⟨v0, hSc_sub_C hv0⟩ :=
            hconn ⟨r, hr⟩ ⟨v0, hSc_sub_C hv0⟩
          obtain ⟨p⟩ := hreach
          have haux : ∀ {a b : {v // v ∈ C}} (q : (G.induce (C : Set V)).Walk a b),
              a.1 ∉ Sc c → b.1 ∈ Sc c → ∃ x y : {v // v ∈ C}, x.1 ∉ Sc c ∧ y.1 ∈ Sc c ∧ G.Adj x.1 y.1 := by
            intro a b q
            induction q with
            | nil => intro ha hb; exact absurd hb ha
            | @cons a b c' hab q ihq =>
              intro ha hc
              by_cases hb : b.1 ∈ Sc c
              · exact ⟨a, b, ha, hb, hab⟩
              · exact ihq hb hc
          have hr_not : r ∉ Sc c := fun h => (mem_erase.1 (hSc_sub_C' h)).1 rfl
          obtain ⟨x, y, hx_not, hy_in, hxy⟩ := haux p hr_not hv0
          by_cases hxr : x.1 = r
          · exact ⟨y.1, hy_in, hxr ▸ hxy⟩
          · exfalso
            have hxC' : x.1 ∈ C' := mem_erase.2 ⟨hxr, x.2⟩
            have hyC' : y.1 ∈ C' := hSc_sub_C' hy_in
            have hmk_y : H'.connectedComponentMk ⟨y.1, hyC'⟩ = c := by
              simp only [Sc, mem_map, mem_filter, mem_univ, true_and,
                Function.Embedding.coeFn_mk] at hy_in
              rcases hy_in with ⟨z, hz, hzy⟩
              have : z = ⟨y.1, hyC'⟩ := Subtype.ext hzy
              rw [← this]; exact hz
            have hmk_x : H'.connectedComponentMk ⟨x.1, hxC'⟩ = c := by
              rw [← hmk_y]
              exact ConnectedComponent.sound (Adj.reachable hxy)
            apply hx_not
            simp only [Sc, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
            exact ⟨⟨x.1, hxC'⟩, hmk_x, rfl⟩
        obtain ⟨u, huSc, hru⟩ := hadj_r
        have hSc_conn : (G.induce (Sc c : Set V)).Connected := by
          have : Nonempty {v : V // v ∈ (Sc c : Set V)} := ⟨⟨u, huSc⟩⟩
          refine ⟨fun a b => ?_⟩
          have haC' : a.1 ∈ C' := hSc_sub_C' a.2
          have hbC' : b.1 ∈ C' := hSc_sub_C' b.2
          have hma : H'.connectedComponentMk ⟨a.1, haC'⟩ = c := by
            have ha : a.1 ∈ Sc c := a.2
            simp only [Sc, mem_map, mem_filter, mem_univ, true_and,
              Function.Embedding.coeFn_mk] at ha
            rcases ha with ⟨z, hz, hza⟩
            have : z = ⟨a.1, haC'⟩ := Subtype.ext hza
            rw [← this]; exact hz
          have hmb : H'.connectedComponentMk ⟨b.1, hbC'⟩ = c := by
            have hb : b.1 ∈ Sc c := b.2
            simp only [Sc, mem_map, mem_filter, mem_univ, true_and,
              Function.Embedding.coeFn_mk] at hb
            rcases hb with ⟨z, hz, hzb⟩
            have : z = ⟨b.1, hbC'⟩ := Subtype.ext hzb
            rw [← this]; exact hz
          have hreach' : H'.Reachable ⟨a.1, haC'⟩ ⟨b.1, hbC'⟩ :=
            ConnectedComponent.exact (hma.trans hmb.symm)
          obtain ⟨q⟩ := hreach'
          have hlift : ∀ {x y : {v // v ∈ C'}} (q : H'.Walk x y),
              H'.connectedComponentMk x = c →
              ∃ (hx : x.1 ∈ Sc c) (hy : y.1 ∈ Sc c),
                (G.induce (Sc c : Set V)).Reachable ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
            intro x y q
            induction q with
            | @nil x =>
              intro hx
              have hxS : x.1 ∈ Sc c := by
                simp only [Sc, mem_map, mem_filter, mem_univ, true_and,
                  Function.Embedding.coeFn_mk]
                exact ⟨x, hx, rfl⟩
              exact ⟨hxS, hxS, Reachable.refl _⟩
            | @cons x y z hxy q ihq =>
              intro hx
              have hy : H'.connectedComponentMk y = c := by
                rw [← hx]
                exact (ConnectedComponent.sound (Adj.reachable hxy)).symm
              obtain ⟨hyS, hzS, hrz⟩ := ihq hy
              have hxS : x.1 ∈ Sc c := by
                simp only [Sc, mem_map, mem_filter, mem_univ, true_and,
                  Function.Embedding.coeFn_mk]
                exact ⟨x, hx, rfl⟩
              have hadjSc : (G.induce (Sc c : Set V)).Adj ⟨x.1, hxS⟩ ⟨y.1, hyS⟩ := hxy
              exact ⟨hxS, hzS, (Adj.reachable hadjSc).trans hrz⟩
          obtain ⟨_, _, hrab⟩ := hlift q hma
          exact hrab
        obtain ⟨w, hwlen, hwsup⟩ := ih (Sc c).card hSc_lt (Sc c) u rfl huSc hSc_conn
        exact ⟨u, huSc, hru, w, hwlen, hwsup⟩
      choose u huSc hru w hwlen hwsup using hcomp_props
      let loop : H'.ConnectedComponent → G.Walk r r := fun c =>
        Walk.cons (hru c) ((w c).append (Walk.cons (hru c).symm Walk.nil))
      have hloop_len : ∀ c, (loop c).length = 2 * (Sc c).card := by
        intro c
        have hne : 1 ≤ (Sc c).card := card_pos.2 ⟨u c, huSc c⟩
        simp only [loop, Walk.length_cons, Walk.length_append, Walk.length_nil, hwlen c]
        omega
      have hloop_sup : ∀ c, (loop c).support.toFinset = insert r (Sc c) := by
        intro c
        ext x
        simp only [loop, Walk.support_cons, Walk.support_append, Walk.support_nil,
          List.toFinset_cons, List.mem_toFinset, mem_insert]
        constructor
        · rintro (rfl | hx)
          · exact Or.inl rfl
          · rw [List.mem_append] at hx
            rcases hx with hx1 | hx2
            · right
              rw [← hwsup c, List.mem_toFinset]
              exact hx1
            · simp only [List.tail_cons, List.mem_singleton] at hx2
              exact Or.inl hx2
        · rintro (rfl | hx)
          · exact Or.inl rfl
          · right
            rw [← hwsup c, List.mem_toFinset] at hx
            exact List.mem_append_left _ hx
      have hconcat : ∀ (L : List H'.ConnectedComponent),
          ∃ W : G.Walk r r,
            W.length = (L.map fun c => 2 * (Sc c).card).sum ∧
            W.support.toFinset = insert r (L.foldr (fun c acc => Sc c ∪ acc) ∅) := by
        intro L
        induction L with
        | nil => refine ⟨Walk.nil, by simp, by simp⟩
        | cons c cs ihL =>
          obtain ⟨W, hWlen, hWsup⟩ := ihL
          refine ⟨(loop c).append W, ?_, ?_⟩
          · simp [Walk.length_append, hloop_len c, hWlen]
          · ext x
            simp only [Walk.support_append, List.toFinset_append, mem_union, List.mem_toFinset,
              List.foldr_cons, mem_insert]
            have h1 : x ∈ (loop c).support ↔ x = r ∨ x ∈ Sc c := by
              rw [← List.mem_toFinset, hloop_sup c, mem_insert]
            have h2 : x ∈ W.support.tail → x ∈ W.support := List.mem_of_mem_tail
            have h3 : x ∈ W.support ↔ x = r ∨ x ∈ cs.foldr (fun c acc => Sc c ∪ acc) ∅ := by
              rw [← List.mem_toFinset, hWsup, mem_insert]
            constructor
            · rintro (hx | hx)
              · rcases h1.1 hx with rfl | hxc
                · exact Or.inl rfl
                · exact Or.inr (Or.inl hxc)
              · rcases h3.1 (h2 hx) with rfl | hxcs
                · exact Or.inl rfl
                · exact Or.inr (Or.inr hxcs)
            · rintro (rfl | hxc | hxcs)
              · exact Or.inl (h1.2 (Or.inl rfl))
              · exact Or.inl (h1.2 (Or.inr hxc))
              · by_cases hxr : x = r
                · exact Or.inl (h1.2 (Or.inl hxr))
                · right
                  have hxw : x ∈ W.support := h3.2 (Or.inr hxcs)
                  cases hW : W with
                  | nil =>
                    rw [hW] at hxw
                    simp only [Walk.support_nil, List.mem_singleton] at hxw
                    exact absurd hxw hxr
                  | cons _ q' =>
                    rw [hW] at hxw
                    simp only [Walk.support_cons, List.mem_cons] at hxw
                    rcases hxw with rfl | hq
                    · exact absurd rfl hxr
                    · simpa [Walk.support_cons] using hq
      obtain ⟨W, hWlen, hWsup⟩ := hconcat comps.toList
      have hsum_card : (comps.toList.map fun c => (Sc c).card).sum = n - 1 := by
        have hlist_sum : (comps.toList.map fun c => (Sc c).card).sum =
            ∑ c ∈ comps, (Sc c).card := by
          rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList comps, Multiset.map_coe, Multiset.sum_coe]
        rw [hlist_sum]
        have hdisj : Set.PairwiseDisjoint (comps : Set H'.ConnectedComponent) Sc := by
          intro c₁ _ c₂ _ hne
          change Disjoint (Sc c₁) (Sc c₂)
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          simp only [Sc, mem_map, mem_filter, mem_univ, true_and,
            Function.Embedding.coeFn_mk] at hv1 hv2
          rcases hv1 with ⟨x₁, hx₁, rfl⟩
          rcases hv2 with ⟨x₂, hx₂, heq⟩
          have : x₁ = x₂ := Subtype.ext heq.symm
          rw [this] at hx₁
          exact hne (hx₁.symm.trans hx₂)
        rw [← Finset.card_biUnion hdisj]
        have hbiU : comps.biUnion Sc = C' := by
          ext v
          simp only [mem_biUnion, comps, mem_univ, true_and, Sc, mem_map, mem_filter,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨_, x, _, rfl⟩; exact x.2
          · intro hv; exact ⟨H'.connectedComponentMk ⟨v, hv⟩, ⟨v, hv⟩, rfl, rfl⟩
        rw [hbiU, card_erase_of_mem hr, hcard]
      have hlen_eq : W.length = 2 * (n - 1) := by
        rw [hWlen, ← hsum_card]
        clear hWlen hWsup hsum_card
        induction comps.toList with
        | nil => simp
        | cons c cs ihL => simp [ihL, Nat.mul_add]
      have hfold : comps.toList.foldr (fun c acc => Sc c ∪ acc) ∅ = C' := by
        ext v
        have hmem_fold : ∀ (L : List H'.ConnectedComponent),
            v ∈ L.foldr (fun c acc => Sc c ∪ acc) ∅ ↔ ∃ c ∈ L, v ∈ Sc c := by
          intro L
          induction L with
          | nil => simp
          | cons c cs ihL => simp [ihL]
        rw [hmem_fold]
        simp only [mem_toList, comps, mem_univ, true_and, Sc, mem_map, mem_filter,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨_, x, _, rfl⟩; exact x.2
        · intro hv; exact ⟨H'.connectedComponentMk ⟨v, hv⟩, ⟨v, hv⟩, rfl, rfl⟩
      refine ⟨W, hlen_eq, ?_⟩
      rw [hWsup, hfold, insert_erase hr]

/-- Number of walks of length `L` starting at `r` in a graph of max degree `≤ Δ` is at most
`Δ ^ L`. -/
lemma card_walks_of_length_le (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)
    (hΔ : ∀ v : V, (G.neighborFinset v).card ≤ Δ) :
    ∀ (L : ℕ) (r : V),
      ∃ (S : Finset (Σ u : V, {w : G.Walk r u // w.length = L})),
        (∀ x, x ∈ S) ∧ S.card ≤ Δ ^ L := by
  intro L
  induction L with
  | zero =>
    intro r
    refine ⟨{⟨r, ⟨Walk.nil, rfl⟩⟩}, ?_, by simp⟩
    rintro ⟨u, ⟨w, hw⟩⟩
    cases w with
    | nil => simp
    | cons _ _ => simp at hw
  | succ L ih =>
    intro r
    choose S hSmem hScard using ih
    let step : ∀ v ∈ G.neighborFinset r,
        Finset (Σ u : V, {w : G.Walk r u // w.length = L + 1}) := fun v hv =>
      (S v).map
        ⟨fun x => ⟨x.1, ⟨Walk.cons ((G.mem_neighborFinset r v).1 hv) x.2.1, by simp [x.2.2]⟩⟩,
         by
           intro a b hab
           cases a with | mk u1 w1 =>
           cases b with | mk u2 w2 =>
           simp only [Sigma.mk.inj_iff] at hab
           rcases hab with ⟨rfl, hw⟩
           simp only [heq_eq_eq, Subtype.mk.injEq, Walk.cons.injEq, true_and] at hw
           exact Sigma.ext rfl (heq_of_eq (Subtype.ext hw))⟩
    let T := (G.neighborFinset r).attach.biUnion fun v => step v.1 v.2
    refine ⟨T, ?_, ?_⟩
    · rintro ⟨u, ⟨w, hw⟩⟩
      cases w with
      | nil => simp at hw
      | @cons _ v _ hrv q =>
        simp only [T, mem_biUnion, mem_attach, true_and, Subtype.exists, step, mem_map]
        refine ⟨v, (G.mem_neighborFinset r v).2 hrv, ⟨u, ⟨q, by simpa using hw⟩⟩, hSmem v _, rfl⟩
    · calc T.card
          ≤ ∑ v ∈ (G.neighborFinset r).attach, (step v.1 v.2).card := card_biUnion_le
        _ = ∑ v ∈ (G.neighborFinset r).attach, (S v.1).card :=
            sum_congr rfl fun v _ => card_map _
        _ ≤ ∑ _v ∈ (G.neighborFinset r).attach, Δ ^ L :=
            sum_le_sum fun v _ => hScard v.1
        _ = (G.neighborFinset r).card * Δ ^ L := by simp
        _ ≤ Δ * Δ ^ L := Nat.mul_le_mul_right _ (hΔ r)
        _ = Δ ^ (L + 1) := by ring

open scoped Classical in
/-- Number of connected `C : Finset V` of cardinality `k` containing `r` is at most
`Δ ^ (2 * (k - 1))`. -/
lemma card_connected_sets_le (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)
    (hΔ : ∀ v : V, (G.neighborFinset v).card ≤ Δ) (r : V) (k : ℕ) :
    (univ.filter fun C : Finset V =>
      r ∈ C ∧ C.card = k ∧ (G.induce (C : Set V)).Connected).card ≤ Δ ^ (2 * (k - 1)) := by
  let A := univ.filter fun C : Finset V =>
    r ∈ C ∧ C.card = k ∧ (G.induce (C : Set V)).Connected
  change A.card ≤ Δ ^ (2 * (k - 1))
  by_cases hA : A.Nonempty
  · obtain ⟨S, hSmem, hScard⟩ := card_walks_of_length_le G Δ hΔ (2 * (k - 1)) r
    have hex : ∀ C : Finset V, C ∈ A →
        ∃ w : G.Walk r r, w.length = 2 * (k - 1) ∧ w.support.toFinset = C := by
      intro C hC
      simp only [A, mem_filter, mem_univ, true_and] at hC
      exact exists_closed_walk_of_connected G k C r hC.2.1 hC.1 hC.2.2
    obtain ⟨C₀, hC₀⟩ := hA
    let f : Finset V → Σ u : V, {w : G.Walk r u // w.length = 2 * (k - 1)} := fun C =>
      if hC : C ∈ A then
        ⟨r, ⟨(hex C hC).choose, (hex C hC).choose_spec.1⟩⟩
      else
        ⟨r, ⟨(hex C₀ hC₀).choose, (hex C₀ hC₀).choose_spec.1⟩⟩
    have hinj : Set.InjOn f A := by
      intro C₁ hC₁ C₂ hC₂ hfeq
      have h1' : C₁ ∈ A := hC₁
      have h2' : C₂ ∈ A := hC₂
      simp only [f, h1', h2', ↓reduceDIte, Sigma.mk.inj_iff, heq_eq_eq, Subtype.mk.injEq,
        true_and] at hfeq
      have hs1 := (hex C₁ h1').choose_spec.2
      have hs2 := (hex C₂ h2').choose_spec.2
      rw [← hs1, ← hs2, hfeq]
    calc A.card ≤ S.card := card_le_card_of_injOn f (fun _ _ => hSmem _) hinj
      _ ≤ Δ ^ (2 * (k - 1)) := hScard
  · rw [not_nonempty_iff_eq_empty.1 hA]
    simp

open scoped Classical in
/-- Number of compositions `k : Fin j → ℕ` with `∀ i, 1 ≤ k i` and `∑ i, k i = w` is at most
`2 ^ w`. -/
lemma card_compositions_le (j w : ℕ) :
    ((univ : Finset (Fin j → Fin (w + 1))).filter fun k =>
      (∀ i, 1 ≤ (k i).val) ∧ ∑ i, (k i).val = w).card ≤ 2 ^ w := by
  let S := (univ : Finset (Fin j → Fin (w + 1))).filter fun k =>
    (∀ i, 1 ≤ (k i).val) ∧ ∑ i, (k i).val = w
  let ps : (Fin j → Fin (w + 1)) → Fin j → ℕ := fun k m =>
    ∑ i ∈ univ.filter (· ≤ m), (k i).val
  have hps_pos : ∀ k ∈ S, ∀ m, 1 ≤ ps k m := by
    intro k hk m
    have h1 : 1 ≤ (k m).val := (mem_filter.1 hk).2.1 m
    have hmem : m ∈ univ.filter (· ≤ m) := mem_filter.2 ⟨mem_univ _, le_rfl⟩
    exact h1.trans (single_le_sum (f := fun i => (k i).val) (fun _ _ => Nat.zero_le _) hmem)
  have hps_le : ∀ k ∈ S, ∀ m, ps k m ≤ w := by
    intro k hk m
    have hsum : ∑ i, (k i).val = w := (mem_filter.1 hk).2.2
    rw [← hsum]
    exact sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hps_strict : ∀ k ∈ S, StrictMono (ps k) := by
    intro k hk a b hab
    have hsub : univ.filter (· ≤ a) ⊂ univ.filter (· ≤ b) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.trans hab.le⟩, ?_⟩
      intro heq
      have hb : b ∈ univ.filter (· ≤ b) := mem_filter.2 ⟨mem_univ _, le_rfl⟩
      rw [← heq] at hb
      exact not_le_of_gt hab (mem_filter.1 hb).2
    have h1 : 1 ≤ (k b).val := (mem_filter.1 hk).2.1 b
    have hmem : b ∈ univ.filter (· ≤ b) \ univ.filter (· ≤ a) := by
      simp only [mem_sdiff, mem_filter, mem_univ, true_and]
      exact ⟨le_rfl, not_le_of_gt hab⟩
    have hdiff : ps k b = ps k a + ∑ i ∈ univ.filter (· ≤ b) \ univ.filter (· ≤ a), (k i).val := by
      unfold ps
      rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hsub.subset]
    have hpos : 1 ≤ ∑ i ∈ univ.filter (· ≤ b) \ univ.filter (· ≤ a), (k i).val :=
      h1.trans (single_le_sum (f := fun i => (k i).val) (fun _ _ => Nat.zero_le _) hmem)
    omega
  let f : (Fin j → Fin (w + 1)) → Finset (Fin w) := fun k =>
    if hk : k ∈ S then
      univ.image fun m : Fin j => ⟨ps k m - 1, by
        have h1 := hps_pos k hk m
        have h2 := hps_le k hk m
        omega⟩
    else ∅
  have hinj : Set.InjOn f S := by
    intro k₁ hk₁ k₂ hk₂ hfeq
    have hk₁' : k₁ ∈ S := hk₁
    have hk₂' : k₂ ∈ S := hk₂
    have hps_eq : ∀ m, ps k₁ m = ps k₂ m := by
      let g₁ : Fin j ↪o Fin w := OrderEmbedding.ofStrictMono
        (fun m => ⟨ps k₁ m - 1, by have := hps_pos k₁ hk₁' m; have := hps_le k₁ hk₁' m; omega⟩)
        (fun a b hab => by
          change ps k₁ a - 1 < ps k₁ b - 1
          have hlt := hps_strict k₁ hk₁' hab
          have h1 := hps_pos k₁ hk₁' a
          omega)
      let g₂ : Fin j ↪o Fin w := OrderEmbedding.ofStrictMono
        (fun m => ⟨ps k₂ m - 1, by have := hps_pos k₂ hk₂' m; have := hps_le k₂ hk₂' m; omega⟩)
        (fun a b hab => by
          change ps k₂ a - 1 < ps k₂ b - 1
          have hlt := hps_strict k₂ hk₂' hab
          have h1 := hps_pos k₂ hk₂' a
          omega)
      have himg : univ.image g₁ = univ.image g₂ := by
        simp only [f, hk₁', hk₂', ↓reduceDIte] at hfeq
        exact hfeq
      have hg_eq : ∀ m : Fin j, g₁ m = g₂ m := by
        intro m
        induction hm : m.val using Nat.strong_induction_on generalizing m with
        | ind n ihn =>
          have hle1 : g₁ m ≤ g₂ m := by
            by_contra hlt
            push Not at hlt
            have hmem : g₂ m ∈ univ.image g₁ := by
              rw [himg]; exact mem_image_of_mem _ (mem_univ m)
            obtain ⟨m', _, hm'⟩ := mem_image.1 hmem
            have hm'lt : m' < m := by
              rw [← g₁.lt_iff_lt, hm']; exact hlt
            have heq' := ihn m'.val (by rw [← hm]; exact hm'lt) m' rfl
            have : g₂ m' = g₂ m := heq'.symm.trans hm'
            exact (ne_of_lt hm'lt) (g₂.injective this)
          have hle2 : g₂ m ≤ g₁ m := by
            by_contra hlt
            push Not at hlt
            have hmem : g₁ m ∈ univ.image g₂ := by
              rw [← himg]; exact mem_image_of_mem _ (mem_univ m)
            obtain ⟨m', _, hm'⟩ := mem_image.1 hmem
            have hm'lt : m' < m := by
              rw [← g₂.lt_iff_lt, hm']; exact hlt
            have heq' := ihn m'.val (by rw [← hm]; exact hm'lt) m' rfl
            have : g₁ m' = g₁ m := heq'.trans hm'
            exact (ne_of_lt hm'lt) (g₁.injective this)
          exact le_antisymm hle1 hle2
      intro m
      have hval : ps k₁ m - 1 = ps k₂ m - 1 := congrArg Fin.val (hg_eq m)
      have h1 := hps_pos k₁ hk₁' m
      have h2 := hps_pos k₂ hk₂' m
      omega
    funext m
    apply Fin.ext
    by_cases hm0 : m.val = 0
    · have hfilt : univ.filter (· ≤ m) = {m} := by
        ext x
        simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.le_def, Fin.ext_iff, hm0]
        omega
      have := hps_eq m
      unfold ps at this
      rw [hfilt, sum_singleton, sum_singleton] at this
      exact this
    · let mprev : Fin j := ⟨m.val - 1, by omega⟩
      have hsplit : univ.filter (· ≤ m) = insert m (univ.filter (· ≤ mprev)) := by
        ext x
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.le_def, Fin.ext_iff, mprev]
        omega
      have hnotmem : m ∉ univ.filter (· ≤ mprev) := by
        simp only [mem_filter, mem_univ, true_and, Fin.le_def, mprev]
        omega
      have h1 := hps_eq m
      have h2 := hps_eq mprev
      unfold ps at h1 h2
      rw [hsplit, sum_insert hnotmem, sum_insert hnotmem] at h1
      omega
  calc S.card ≤ (univ : Finset (Finset (Fin w))).card :=
        card_le_card_of_injOn f (fun _ _ => mem_univ _) hinj
    _ = 2 ^ w := by simp

open scoped Classical in
/-- Candidate `w`-set count: the number of `W : Finset V` of size `w` whose induced subgraph
`G[W]` has `j` connected components (`1 ≤ j ≤ w`) is at most
`(Fintype.card V).choose j * 2 ^ w * Δ ^ (2 * w)`. -/
lemma card_sets_with_j_components_le (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)
    (hΔ : ∀ v : V, (G.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ) (w j : ℕ) :
    (univ.filter fun W : Finset V => W.card = w ∧ compCount G W = j).card ≤
      (Fintype.card V).choose j * 2 ^ w * Δ ^ (2 * w) := by
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let Targets := univ.filter fun W : Finset V => W.card = w ∧ compCount G W = j
  let RootSets := (univ : Finset V).powersetCard j
  let Comps := (univ : Finset (Fin j → Fin (w + 1))).filter fun k =>
    (∀ i, 1 ≤ (k i).val) ∧ ∑ i, (k i).val = w
  let rEmb : ∀ R ∈ RootSets, Fin j ↪ V := fun R hR =>
    let Rfin : Finset (Fin (Fintype.card V)) := R.map eV.toEmbedding
    have hcard : Rfin.card = j := by rw [card_map]; exact (mem_powersetCard.1 hR).2
    (Rfin.orderEmbOfFin hcard).toEmbedding.trans eV.symm.toEmbedding
  let ConnSet (r : V) (s : ℕ) : Finset (Finset V) :=
    univ.filter fun C : Finset V => r ∈ C ∧ C.card = s ∧ (G.induce (C : Set V)).Connected
  let Fiber (R : Finset V) (hR : R ∈ RootSets) (k : Fin j → Fin (w + 1)) : Finset (Finset V) :=
    (Fintype.piFinset fun i : Fin j => ConnSet (rEmb R hR i) (k i).val).image
      fun f => univ.biUnion f
  have hcover : Targets ⊆ RootSets.attach.biUnion fun R =>
      Comps.biUnion fun k => Fiber R.1 R.2 k := by
    intro W hW
    simp only [Targets, mem_filter, mem_univ, true_and] at hW
    rcases hW with ⟨hWcard, hWcomp⟩
    let H := G.induce (W : Set V)
    let _ : Fintype H.ConnectedComponent := connectedComponentFintype H
    let Sc : H.ConnectedComponent → Finset V := fun c =>
      (univ.filter fun x : {v // v ∈ W} => H.connectedComponentMk x = c).map
        ⟨Subtype.val, Subtype.val_injective⟩
    have hSc_ne : ∀ c, (Sc c).Nonempty := by
      intro c
      obtain ⟨x, hx⟩ := c.exists_rep
      exact ⟨x.1, by
        simp only [Sc, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
        exact ⟨x, hx, rfl⟩⟩
    have hSc_disj : Set.PairwiseDisjoint ((univ : Finset H.ConnectedComponent) : Set H.ConnectedComponent) Sc := by
      intro c₁ _ c₂ _ hne
      change Disjoint (Sc c₁) (Sc c₂)
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Sc, mem_map, mem_filter, mem_univ, true_and,
        Function.Embedding.coeFn_mk] at hv1 hv2
      rcases hv1 with ⟨x₁, hx₁, rfl⟩
      rcases hv2 with ⟨x₂, hx₂, heq⟩
      have : x₁ = x₂ := Subtype.ext heq.symm
      rw [this] at hx₁
      exact hne (hx₁.symm.trans hx₂)
    have hSc_biU : univ.biUnion Sc = W := by
      ext v
      simp only [mem_biUnion, mem_univ, true_and, Sc, mem_map, mem_filter,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨_, x, _, rfl⟩; exact x.2
      · intro hv; exact ⟨H.connectedComponentMk ⟨v, hv⟩, ⟨v, hv⟩, rfl, rfl⟩
    have hSc_conn : ∀ c, (G.induce (Sc c : Set V)).Connected := by
      intro c
      have : Nonempty {v : V // v ∈ (Sc c : Set V)} := ⟨⟨(hSc_ne c).choose, (hSc_ne c).choose_spec⟩⟩
      refine ⟨fun a b => ?_⟩
      have ha : a.1 ∈ Sc c := a.2
      have hb : b.1 ∈ Sc c := b.2
      have hSc_sub : Sc c ⊆ W := by
        intro v hv
        simp only [Sc, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk] at hv
        rcases hv with ⟨x, _, rfl⟩; exact x.2
      have hma : H.connectedComponentMk ⟨a.1, hSc_sub ha⟩ = c := by
        simp only [Sc, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk] at ha
        rcases ha with ⟨z, hz, hza⟩
        have : z = ⟨a.1, hSc_sub a.2⟩ := Subtype.ext hza
        rw [← this]; exact hz
      have hmb : H.connectedComponentMk ⟨b.1, hSc_sub hb⟩ = c := by
        simp only [Sc, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk] at hb
        rcases hb with ⟨z, hz, hzb⟩
        have : z = ⟨b.1, hSc_sub b.2⟩ := Subtype.ext hzb
        rw [← this]; exact hz
      obtain ⟨q⟩ := ConnectedComponent.exact (hma.trans hmb.symm)
      have hlift : ∀ {x y : {v // v ∈ W}} (q : H.Walk x y),
          H.connectedComponentMk x = c →
          ∃ (hx : x.1 ∈ Sc c) (hy : y.1 ∈ Sc c),
            (G.induce (Sc c : Set V)).Reachable ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
        intro x y q
        induction q with
        | @nil x =>
          intro hx
          have hxS : x.1 ∈ Sc c := by
            simp only [Sc, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
            exact ⟨x, hx, rfl⟩
          exact ⟨hxS, hxS, Reachable.refl _⟩
        | @cons x y z hxy q ihq =>
          intro hx
          have hy : H.connectedComponentMk y = c := by
            rw [← hx]
            exact (ConnectedComponent.sound (Adj.reachable hxy)).symm
          obtain ⟨hyS, hzS, hrz⟩ := ihq hy
          have hxS : x.1 ∈ Sc c := by
            simp only [Sc, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
            exact ⟨x, hx, rfl⟩
          have hadjSc : (G.induce (Sc c : Set V)).Adj ⟨x.1, hxS⟩ ⟨y.1, hyS⟩ := hxy
          exact ⟨hxS, hzS, (Adj.reachable hadjSc).trans hrz⟩
      obtain ⟨_, _, hrab⟩ := hlift q hma
      exact hrab
    let root : H.ConnectedComponent → V := fun c => (hSc_ne c).choose
    have hroot_mem : ∀ c, root c ∈ Sc c := fun c => (hSc_ne c).choose_spec
    have hroot_inj : Function.Injective root := by
      intro c₁ c₂ heq
      by_contra hne
      have hd := hSc_disj (mem_univ c₁) (mem_univ c₂) hne
      exact disjoint_left.1 hd (hroot_mem c₁) (heq ▸ hroot_mem c₂)
    let R : Finset V := univ.image root
    have hRcard : R.card = j := by
      rw [card_image_of_injective _ hroot_inj, card_univ]
      exact hWcomp
    have hR : R ∈ RootSets := mem_powersetCard.2 ⟨subset_univ _, hRcard⟩
    have hr_in_R : ∀ i : Fin j, rEmb R hR i ∈ R := by
      intro i
      have hmem : (R.map eV.toEmbedding).orderEmbOfFin (by rw [card_map]; exact hRcard) i ∈
          R.map eV.toEmbedding := orderEmbOfFin_mem _ _ _
      simp only [mem_map, Equiv.toEmbedding_apply] at hmem
      rcases hmem with ⟨v, hvR, hv⟩
      change eV.symm ((R.map eV.toEmbedding).orderEmbOfFin _ i) ∈ R
      rw [← hv, Equiv.symm_apply_apply]
      exact hvR
    have hex_c : ∀ i : Fin j, ∃ c : H.ConnectedComponent, root c = rEmb R hR i := by
      intro i
      obtain ⟨c, _, hc⟩ := mem_image.1 (hr_in_R i)
      exact ⟨c, hc⟩
    let cOf : Fin j → H.ConnectedComponent := fun i => (hex_c i).choose
    have hcOf_spec : ∀ i, root (cOf i) = rEmb R hR i := fun i => (hex_c i).choose_spec
    have hcOf_bij : Function.Bijective cOf := by
      have hinj : Function.Injective cOf := by
        intro i₁ i₂ h
        apply (rEmb R hR).injective
        rw [← hcOf_spec i₁, ← hcOf_spec i₂, h]
      have hcard_eq : Fintype.card (Fin j) = Fintype.card H.ConnectedComponent := by
        rw [Fintype.card_fin]
        exact hWcomp.symm
      exact (Fintype.bijective_iff_injective_and_card cOf).2 ⟨hinj, hcard_eq⟩
    let eC : Fin j ≃ H.ConnectedComponent := Equiv.ofBijective cOf hcOf_bij
    have hSc_le_w : ∀ i, (Sc (cOf i)).card ≤ w := by
      intro i
      rw [← hWcard, ← hSc_biU]
      exact card_le_card (subset_biUnion_of_mem Sc (mem_univ _))
    let k : Fin j → Fin (w + 1) := fun i => ⟨(Sc (cOf i)).card, Nat.lt_succ_of_le (hSc_le_w i)⟩
    have hk_mem : k ∈ Comps := by
      simp only [Comps, mem_filter, mem_univ, true_and]
      refine ⟨fun i => card_pos.2 (hSc_ne (cOf i)), ?_⟩
      change ∑ i : Fin j, (Sc (eC i)).card = w
      rw [Equiv.sum_comp eC (fun c => (Sc c).card), ← card_biUnion hSc_disj, hSc_biU, hWcard]
    simp only [mem_biUnion, mem_attach, true_and, Subtype.exists]
    refine ⟨R, hR, k, hk_mem, ?_⟩
    simp only [Fiber, mem_image, Fintype.mem_piFinset]
    refine ⟨fun i => Sc (cOf i), fun i => ?_, ?_⟩
    · simp only [ConnSet, mem_filter, mem_univ, true_and]
      exact ⟨hcOf_spec i ▸ hroot_mem (cOf i), rfl, hSc_conn (cOf i)⟩
    · ext v
      simp only [mem_biUnion, mem_univ, true_and]
      rw [← hSc_biU, mem_biUnion]
      constructor
      · rintro ⟨i, hv⟩; exact ⟨cOf i, mem_univ _, hv⟩
      · rintro ⟨c, _, hv⟩
        refine ⟨eC.symm c, ?_⟩
        change v ∈ Sc (eC (eC.symm c))
        rw [Equiv.apply_symm_apply]
        exact hv
  have hfiber_card : ∀ R (hR : R ∈ RootSets) k (_hk : k ∈ Comps),
      (Fiber R hR k).card ≤ Δ ^ (2 * w) := by
    intro R hR k hk
    have hsum : ∑ i, (k i).val = w := (mem_filter.1 hk).2.2
    calc (Fiber R hR k).card
        ≤ (Fintype.piFinset fun i : Fin j => ConnSet (rEmb R hR i) (k i).val).card := card_image_le
      _ = ∏ i : Fin j, (ConnSet (rEmb R hR i) (k i).val).card := Fintype.card_piFinset _
      _ ≤ ∏ i : Fin j, Δ ^ (2 * ((k i).val - 1)) :=
          Finset.prod_le_prod fun i _ =>
            card_connected_sets_le G Δ hΔ (rEmb R hR i) (k i).val
      _ = Δ ^ (∑ i : Fin j, 2 * ((k i).val - 1)) := by rw [prod_pow_eq_pow_sum]
      _ ≤ Δ ^ (2 * w) := by
          apply Nat.pow_le_pow_right hΔ1
          calc ∑ i : Fin j, 2 * ((k i).val - 1)
              ≤ ∑ i : Fin j, 2 * (k i).val :=
                sum_le_sum fun i _ => Nat.mul_le_mul_left 2 (Nat.sub_le _ _)
            _ = 2 * ∑ i : Fin j, (k i).val := (mul_sum _ _ _).symm
            _ = 2 * w := by rw [hsum]
  calc Targets.card
      ≤ (RootSets.attach.biUnion fun R => Comps.biUnion fun k => Fiber R.1 R.2 k).card :=
        card_le_card hcover
    _ ≤ ∑ R ∈ RootSets.attach, (Comps.biUnion fun k => Fiber R.1 R.2 k).card := card_biUnion_le
    _ ≤ ∑ R ∈ RootSets.attach, ∑ k ∈ Comps, (Fiber R.1 R.2 k).card :=
        sum_le_sum fun _ _ => card_biUnion_le
    _ ≤ ∑ _R ∈ RootSets.attach, ∑ _k ∈ Comps, Δ ^ (2 * w) :=
        sum_le_sum fun R _ => sum_le_sum fun k hk => hfiber_card R.1 R.2 k hk
    _ = RootSets.card * (Comps.card * Δ ^ (2 * w)) := by simp
    _ = (Fintype.card V).choose j * Comps.card * Δ ^ (2 * w) := by
        rw [card_powersetCard, card_univ]; ring
    _ ≤ (Fintype.card V).choose j * 2 ^ w * Δ ^ (2 * w) := by
        have hC := card_compositions_le j w
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hC)

end ConnectedWalkCounting

section PermutationCounting

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
open scoped Classical in
/-- For a fixed `W` of size `w` and `t ≤ b`, the number of permutations `π : Equiv.Perm (Fin b)`
with at least `t` matching edges in `W` is at most `2 ^ w * w ^ t * (b - t)!`. -/
lemma card_perms_matching_ge {b : ℕ} (e₁ e₂ : Fin b ↪ V) (W : Finset V) (t : ℕ) :
    (univ.filter fun π : Equiv.Perm (Fin b) => t ≤ matchingEdgeCount e₁ e₂ π W).card ≤
      2 ^ W.card * W.card ^ t * (b - t).factorial := by
  let I : Finset (Fin b) := univ.filter fun i => e₁ i ∈ W
  let J : Finset (Fin b) := univ.filter fun j => e₂ j ∈ W
  have hIcard : I.card ≤ W.card := by
    calc I.card = (I.map e₁).card := (card_map e₁).symm
      _ ≤ W.card := card_le_card fun v hv => by
          rcases mem_map.1 hv with ⟨i, hi, rfl⟩
          exact (mem_filter.1 hi).2
  have hJcard : J.card ≤ W.card := by
    calc J.card = (J.map e₂).card := (card_map e₂).symm
      _ ≤ W.card := card_le_card fun v hv => by
          rcases mem_map.1 hv with ⟨i, hi, rfl⟩
          exact (mem_filter.1 hi).2
  let Pset := univ.filter fun π : Equiv.Perm (Fin b) => t ≤ matchingEdgeCount e₁ e₂ π W
  have hcov : Pset ⊆ (I.powersetCard t).biUnion fun A =>
      univ.filter fun π : Equiv.Perm (Fin b) => ∀ a ∈ A, π a ∈ J := by
    intro π hπ
    have hge : t ≤ (I.filter fun i => π i ∈ J).card := by
      have heq : (I.filter fun i => π i ∈ J) =
          univ.filter fun i => e₁ i ∈ W ∧ e₂ (π i) ∈ W := by
        ext i; simp [I, J]
      rw [heq]
      exact (mem_filter.1 hπ).2
    obtain ⟨A, hAsub, hAcard⟩ := exists_subset_card_eq hge
    refine mem_biUnion.2 ⟨A, mem_powersetCard.2 ⟨hAsub.trans (filter_subset _ _), hAcard⟩, ?_⟩
    exact mem_filter.2 ⟨mem_univ _, fun a ha => (mem_filter.1 (hAsub ha)).2⟩
  have hfiber : ∀ A ∈ I.powersetCard t,
      (univ.filter fun π : Equiv.Perm (Fin b) => ∀ a ∈ A, π a ∈ J).card ≤
        W.card ^ t * (b - t).factorial := by
    intro A hA
    have hAcard : A.card = t := (mem_powersetCard.1 hA).2
    let F := (univ : Finset ({a : Fin b // a ∈ A} → {j : Fin b // j ∈ J}))
    let S_A := univ.filter fun π : Equiv.Perm (Fin b) => ∀ a ∈ A, π a ∈ J
    have hcovF : S_A ⊆ F.biUnion fun f =>
        univ.filter fun π : Equiv.Perm (Fin b) => ∀ a : {x // x ∈ A}, π a.1 = (f a).1 := by
      intro π hπ
      have hJ : ∀ a ∈ A, π a ∈ J := (mem_filter.1 hπ).2
      refine mem_biUnion.2 ⟨fun a => ⟨π a.1, hJ a.1 a.2⟩, mem_univ _, ?_⟩
      exact mem_filter.2 ⟨mem_univ _, fun _ => rfl⟩
    have hfix : ∀ f ∈ F,
        (univ.filter fun π : Equiv.Perm (Fin b) => ∀ a : {x // x ∈ A}, π a.1 = (f a).1).card ≤
          (b - t).factorial := by
      intro f _
      let Sf := univ.filter fun π : Equiv.Perm (Fin b) => ∀ a : {x // x ∈ A}, π a.1 = (f a).1
      change Sf.card ≤ (b - t).factorial
      by_cases hne : Sf.Nonempty
      · obtain ⟨π₀, hπ₀⟩ := hne
        have hπ₀' : ∀ a : {x // x ∈ A}, π₀ a.1 = (f a).1 := (mem_filter.1 hπ₀).2
        have hstab : ∀ π ∈ Sf, ∀ x : Fin b, (π₀⁻¹ * π) x ∈ A ↔ x ∈ A := by
          intro π hπ x
          have hπ' : ∀ a : {y // y ∈ A}, π a.1 = (f a).1 := (mem_filter.1 hπ).2
          have hfixA : ∀ a ∈ A, (π₀⁻¹ * π) a = a := by
            intro a ha
            simp only [Equiv.Perm.mul_apply, hπ' ⟨a, ha⟩, ← hπ₀' ⟨a, ha⟩]
            exact π₀.symm_apply_apply a
          constructor
          · intro hx
            by_contra hxnot
            have h1 := hfixA ((π₀⁻¹ * π) x) hx
            have h2 := (π₀⁻¹ * π).injective h1
            exact hxnot (h2 ▸ hx)
          · intro hx
            rw [hfixA x hx]; exact hx
        let g : Equiv.Perm (Fin b) → Equiv.Perm {x : Fin b // x ∉ A} := fun π =>
          if hπ : π ∈ Sf then
            Equiv.Perm.subtypePerm (π₀⁻¹ * π) (fun x => not_congr (hstab π hπ x))
          else 1
        have hinj : Set.InjOn g Sf := by
          intro π₁ hπ₁ π₂ hπ₂ hgeq
          have h1' : π₁ ∈ Sf := hπ₁
          have h2' : π₂ ∈ Sf := hπ₂
          simp only [g, h1', h2', ↓reduceDIte] at hgeq
          apply Equiv.ext
          intro x
          by_cases hx : x ∈ A
          · rw [(mem_filter.1 h1').2 ⟨x, hx⟩, (mem_filter.1 h2').2 ⟨x, hx⟩]
          · have h1 := congrArg (fun e : Equiv.Perm {y // y ∉ A} => (e ⟨x, hx⟩).1) hgeq
            simp only [Equiv.Perm.subtypePerm_apply, Equiv.Perm.mul_apply] at h1
            exact π₀⁻¹.injective h1
        calc Sf.card
            ≤ (univ : Finset (Equiv.Perm {x : Fin b // x ∉ A})).card :=
              card_le_card_of_injOn g (fun _ _ => mem_univ _) hinj
          _ = (Fintype.card {x : Fin b // x ∉ A}).factorial := by
              rw [card_univ, Fintype.card_perm]
          _ = (b - t).factorial := by
              have hcard_compl : Fintype.card {x : Fin b // x ∉ A} = b - t := by
                have := Fintype.card_subtype_compl (fun x : Fin b => x ∈ A)
                simp only [Fintype.card_fin, Fintype.card_coe, hAcard] at this
                exact this
              rw [hcard_compl]
      · rw [not_nonempty_iff_eq_empty.1 hne]; simp
    calc S_A.card
        ≤ ∑ f ∈ F, (univ.filter fun π : Equiv.Perm (Fin b) =>
            ∀ a : {x // x ∈ A}, π a.1 = (f a).1).card :=
          (card_le_card hcovF).trans card_biUnion_le
      _ ≤ ∑ _f ∈ F, (b - t).factorial := sum_le_sum hfix
      _ = F.card * (b - t).factorial := by simp
      _ = J.card ^ t * (b - t).factorial := by
          simp [F, Fintype.card_coe, hAcard]
      _ ≤ W.card ^ t * (b - t).factorial :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hJcard t)
  calc Pset.card
      ≤ ∑ A ∈ I.powersetCard t,
          (univ.filter fun π : Equiv.Perm (Fin b) => ∀ a ∈ A, π a ∈ J).card :=
        (card_le_card hcov).trans card_biUnion_le
    _ ≤ ∑ _A ∈ I.powersetCard t, (W.card ^ t * (b - t).factorial) := sum_le_sum hfiber
    _ = I.card.choose t * (W.card ^ t * (b - t).factorial) := by simp [card_powersetCard]
    _ ≤ 2 ^ W.card * (W.card ^ t * (b - t).factorial) := by
        apply Nat.mul_le_mul_right
        calc I.card.choose t ≤ 2 ^ I.card := Nat.choose_le_two_pow I.card t
          _ ≤ 2 ^ W.card := Nat.pow_le_pow_right (by omega) hIcard
    _ = 2 ^ W.card * W.card ^ t * (b - t).factorial := by ring

/-- Falling factorial lower bound: if `2 * t ≤ b`, then `((b - t)! : ℝ) * ((b : ℝ) / 2) ^ t ≤ (b! : ℝ)`. -/
lemma descFactorial_half_le (b t : ℕ) (ht : 2 * t ≤ b) :
    ((b - t).factorial : ℝ) * ((b : ℝ) / 2) ^ t ≤ (b.factorial : ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht' : 2 * t ≤ b := by omega
    have hih := ih ht'
    have hstep : (b - t).factorial = (b - t) * (b - (t + 1)).factorial := by
      have : b - t = (b - (t + 1)) + 1 := by omega
      rw [this, Nat.factorial_succ]
    have hge : (b : ℝ) / 2 ≤ ((b - t : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      have : (2 : ℝ) * (t : ℝ) ≤ (b : ℝ) := by exact_mod_cast ht'
      linarith
    calc ((b - (t + 1)).factorial : ℝ) * ((b : ℝ) / 2) ^ (t + 1)
        = (((b - (t + 1)).factorial : ℝ) * ((b : ℝ) / 2)) * ((b : ℝ) / 2) ^ t := by ring
      _ ≤ (((b - (t + 1)).factorial : ℝ) * ((b - t : ℕ) : ℝ)) * ((b : ℝ) / 2) ^ t := by
          gcongr
      _ = ((b - t).factorial : ℝ) * ((b : ℝ) / 2) ^ t := by
          rw [hstep, Nat.cast_mul]; ring
      _ ≤ (b.factorial : ℝ) := hih

end PermutationCounting

section AnalyticBounds

/-- `∑_{j=0}^w w^j / j! ≤ 3 ^ w`. -/
lemma sum_pow_div_factorial_le_three_pow (w : ℕ) :
    ∑ j ∈ range (w + 1), ((w : ℝ) ^ j) / (j.factorial : ℝ) ≤ (3 : ℝ) ^ w := by
  have h1 : ∑ j ∈ range (w + 1), ((w : ℝ) ^ j) / (j.factorial : ℝ) ≤ Real.exp (w : ℝ) :=
    Real.sum_le_exp_of_nonneg (Nat.cast_nonneg w) (w + 1)
  have h2 : Real.exp (w : ℝ) = (Real.exp 1) ^ w := by
    rw [← Real.exp_nat_mul, mul_one]
  have h3 : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9
    linarith
  calc ∑ j ∈ range (w + 1), ((w : ℝ) ^ j) / (j.factorial : ℝ)
      ≤ (Real.exp 1) ^ w := h2 ▸ h1
    _ ≤ (3 : ℝ) ^ w := pow_le_pow_left₀ (Real.exp_pos 1).le h3 w

/-- Elementary exponential growth: for `x ≥ 500`, `x ^ 6 ≤ 2 ^ (x / 4)`. -/
lemma pow_six_le_two_pow_div_four' {x : ℕ} (hx : 500 ≤ x) :
    x ^ 6 ≤ 2 ^ (x / 4) := by
  have hq : ∀ k : ℕ, (4 * (125 + k) + 3) ^ 6 ≤ 2 ^ (125 + k) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      set n := 4 * (125 + k) + 3
      have hn : 503 ≤ n := by omega
      have hlin : (n + 4) ^ 6 ≤ 2 * n ^ 6 := by
        have h2 : 4096 ≤ n ^ 2 := by nlinarith
        have h3 : 6144 * n ≤ n ^ 3 := by nlinarith
        have h4 : 3840 * n ^ 2 ≤ n ^ 4 := by nlinarith
        have h5 : 1280 * n ^ 3 ≤ n ^ 5 := by nlinarith
        have h6 : 240 * n ^ 4 ≤ n ^ 5 := by nlinarith
        have h7 : 26 * n ^ 5 ≤ n ^ 6 := by nlinarith
        nlinarith [pow_two n, pow_succ n 2, pow_succ n 3, pow_succ n 4, pow_succ n 5]
      have h1 : (4 * (125 + (k + 1)) + 3) ^ 6 ≤ 2 * n ^ 6 := by
        have heq : 4 * (125 + (k + 1)) + 3 = n + 4 := by omega
        rw [heq]; exact hlin
      calc (4 * (125 + (k + 1)) + 3) ^ 6
          ≤ 2 * n ^ 6 := h1
        _ ≤ 2 * 2 ^ (125 + k) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (125 + (k + 1)) := by rw [← pow_succ']; ring_nf
  have hle : x ≤ 4 * (x / 4) + 3 := by omega
  have hsub : 125 + (x / 4 - 125) = x / 4 := by omega
  calc x ^ 6 ≤ (4 * (x / 4) + 3) ^ 6 := Nat.pow_le_pow_left hle 6
    _ = (4 * (125 + (x / 4 - 125)) + 3) ^ 6 := by rw [hsub]
    _ ≤ 2 ^ (125 + (x / 4 - 125)) := hq (x / 4 - 125)
    _ = 2 ^ (x / 4) := by rw [hsub]

/-- For `x ≥ 500`, `2 * x * x ^ (12 * x) + 1 < 2 ^ (x ^ 2) / 2` in `ℝ`. -/
lemma small_w_total_lt_half_F0 {x : ℕ} (hx : 500 ≤ x) :
    (2 * (x : ℝ) * (x : ℝ) ^ (12 * x) + 1) < (fastGrow 0 x : ℝ) / 2 := by
  have h1 : x ^ 6 ≤ 2 ^ (x / 4) := pow_six_le_two_pow_div_four' hx
  have hx2_big : 250000 ≤ x ^ 2 := by nlinarith
  have h2 : x ^ (12 * x) ≤ 2 ^ (x ^ 2 / 2) := by
    calc x ^ (12 * x) = (x ^ 6) ^ (2 * x) := by rw [← pow_mul]; ring_nf
      _ ≤ (2 ^ (x / 4)) ^ (2 * x) := Nat.pow_le_pow_left h1 (2 * x)
      _ = 2 ^ ((x / 4) * (2 * x)) := by rw [← pow_mul]
      _ ≤ 2 ^ (x ^ 2 / 2) := by
          apply Nat.pow_le_pow_right (by omega)
          have : 4 * (x / 4) ≤ x := Nat.mul_div_le x 4
          have : 2 * ((x / 4) * (2 * x)) ≤ x ^ 2 := by nlinarith
          omega
  have h3 : 2 * x ≤ 2 ^ (x ^ 2 / 4) := by
    have h2x5 : 2 ≤ x ^ 5 := le_trans (by omega : 2 ≤ x) (Nat.le_self_pow (by omega) x)
    have h2x6 : 2 * x ≤ x ^ 6 := by
      calc 2 * x ≤ x ^ 5 * x := Nat.mul_le_mul_right x h2x5
        _ = x ^ 6 := by ring
    have hdiv : x / 4 ≤ x ^ 2 / 4 := Nat.div_le_div_right (by nlinarith : x ≤ x ^ 2)
    exact h2x6.trans (h1.trans (Nat.pow_le_pow_right (by omega) hdiv))
  have h4 : 2 * x * x ^ (12 * x) + 1 < 2 ^ (x ^ 2 - 1) := by
    have hmul : 2 * x * x ^ (12 * x) ≤ 2 ^ (x ^ 2 / 4 + x ^ 2 / 2) := by
      calc 2 * x * x ^ (12 * x)
          ≤ 2 ^ (x ^ 2 / 4) * 2 ^ (x ^ 2 / 2) := Nat.mul_le_mul h3 h2
        _ = 2 ^ (x ^ 2 / 4 + x ^ 2 / 2) := (pow_add 2 _ _).symm
    have hexp : x ^ 2 / 4 + x ^ 2 / 2 + 1 ≤ x ^ 2 - 1 := by omega
    have hlt : 2 ^ (x ^ 2 / 4 + x ^ 2 / 2) + 1 < 2 ^ (x ^ 2 - 1) := by
      have hle2 : 2 ^ (x ^ 2 / 4 + x ^ 2 / 2) * 2 ≤ 2 ^ (x ^ 2 - 1) := by
        rw [← pow_succ]
        exact Nat.pow_le_pow_right (by omega) hexp
      have hpos : 2 ≤ 2 ^ (x ^ 2 / 4 + x ^ 2 / 2) :=
        le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
      omega
    omega
  have hF0 : (2 ^ (x ^ 2 - 1) : ℕ) * 2 = fastGrow 0 x := by
    rw [fastGrow_zero, ← pow_succ]
    congr 1
    omega
  have h4r : (2 * (x : ℝ) * (x : ℝ) ^ (12 * x) + 1) < ((2 ^ (x ^ 2 - 1) : ℕ) : ℝ) := by
    exact_mod_cast h4
  have hF0r : ((2 ^ (x ^ 2 - 1) : ℕ) : ℝ) = (fastGrow 0 x : ℝ) / 2 := by
    have : ((2 ^ (x ^ 2 - 1) : ℕ) : ℝ) * 2 = (fastGrow 0 x : ℝ) := by exact_mod_cast hF0
    linarith
  linarith

/-- Geometric sum bound: `∑_{w=1}^{N} (1/2)^w ≤ 1`. -/
lemma sum_half_pow_le_one (N : ℕ) :
    ∑ w ∈ Icc 1 N, ((1 : ℝ) / 2) ^ w ≤ 1 := by
  have hsum : ∀ n : ℕ, ∑ w ∈ Icc 1 n, ((1 : ℝ) / 2) ^ w = 1 - ((1 : ℝ) / 2) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ihk =>
      rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by
            ext a; simp only [mem_Icc, mem_insert]; omega,
          sum_insert (by simp), ihk]
      ring
  rw [hsum N]
  have : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ N := by positivity
  linarith

end AnalyticBounds

section MainLemma

variable {V : Type*} [Fintype V] [DecidableEq V]

open scoped Classical in
/-- **Lemma 5.2** (arXiv:2612.28629):
Joining two disjoint sets `S₁ = univ.image e₁` and `S₂ = univ.image e₂` of equal size `b ≥ m / x`
in a graph `G₀` (`|V| ≤ x * m`, max degree `≤ x`, `LocallySparse G₀ (m / x) σ`) via a matching
`π : Equiv.Perm (Fin b)` and deleting at most `F₀(x) / 2` vertices from `S₂` yields local
sparsity `(m / F₀(x), σ + 1 / x)` on all surviving vertex sets. -/
theorem lemma_5_2 (G₀ : SimpleGraph V) (x m b : ℕ) (σ : ℝ)
    (hx : 500 ≤ x) (hm : 1 ≤ m) (hV : Fintype.card V ≤ x * m)
    (hdeg : ∀ v : V, (G₀.neighborFinset v).card ≤ x)
    (hloc : LocallySparse G₀ (m / x) σ)
    (hb : m / x ≤ b) (hb_pos : 1 ≤ b)
    (e₁ e₂ : Fin b ↪ V) (hdisj : Disjoint (univ.image e₁) (univ.image e₂)) :
    ∃ (π : Equiv.Perm (Fin b)) (D_del : Finset V),
      D_del ⊆ univ.image e₂ ∧
      D_del.card ≤ fastGrow 0 x / 2 ∧
      ∀ W : Finset V, Disjoint W D_del → 1 ≤ W.card → W.card ≤ m / fastGrow 0 x →
        (inducedEdgeCount (G₀ ⊔ matchingGraph e₁ e₂ hdisj π) W : ℝ) ≤
          (1 + (σ + 1 / (x : ℝ))) * (W.card : ℝ) - 1 := by
  by_cases hmF : m < fastGrow 0 x
  · refine ⟨1, ∅, empty_subset _, Nat.zero_le _, fun W _ hW1 hWle => ?_⟩
    rw [Nat.div_eq_of_lt hmF] at hWle
    omega
  push Not at hmF
  set M_lim := m / fastGrow 0 x with hM_lim_def
  let isViol (π : Equiv.Perm (Fin b)) (W : Finset V) : Prop :=
    1 ≤ W.card ∧ W.card ≤ M_lim ∧
      (1 + (σ + 1 / (x : ℝ))) * (W.card : ℝ) - 1 <
        (inducedEdgeCount (G₀ ⊔ matchingGraph e₁ e₂ hdisj π) W : ℝ)
  let Viols (π : Equiv.Perm (Fin b)) : Finset (Finset V) :=
    univ.filter (isViol π)
  have hviol_match : ∀ π W, isViol π W →
      compCount G₀ W + W.card / x ≤ matchingEdgeCount e₁ e₂ π W := by
    intro π W ⟨hW1, hWle, hgt⟩
    by_contra hlt
    push Not at hlt
    have hWa : W.card ≤ m / x := by
      have hFx : x ≤ fastGrow 0 x := le_fastGrow 0 x
      exact hWle.trans (Nat.div_le_div_left hFx (by omega))
    have hG0 := inducedEdgeCount_le_of_locallySparse_components G₀ hloc hWa
    have hsup := inducedEdgeCount_sup_matching_le G₀ e₁ e₂ hdisj π W
    have hsup_r : (inducedEdgeCount (G₀ ⊔ matchingGraph e₁ e₂ hdisj π) W : ℝ) ≤
        (inducedEdgeCount G₀ W : ℝ) + (matchingEdgeCount e₁ e₂ π W : ℝ) := by exact_mod_cast hsup
    have hmlt : matchingEdgeCount e₁ e₂ π W + 1 ≤ compCount G₀ W + W.card / x := hlt
    have hmlt_r : (matchingEdgeCount e₁ e₂ π W : ℝ) ≤
        (compCount G₀ W : ℝ) + ((W.card / x : ℕ) : ℝ) - 1 := by
      have : (matchingEdgeCount e₁ e₂ π W : ℝ) + 1 ≤
          (compCount G₀ W : ℝ) + ((W.card / x : ℕ) : ℝ) := by exact_mod_cast hmlt
      linarith
    have hdiv_r : ((W.card / x : ℕ) : ℝ) ≤ (W.card : ℝ) / (x : ℝ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (x : ℝ))]
      exact_mod_cast Nat.div_mul_le_self W.card x
    have : (1 + (σ + 1 / (x : ℝ))) * (W.card : ℝ) - 1 =
        (1 + σ) * (W.card : ℝ) + (W.card : ℝ) / (x : ℝ) - 1 := by ring
    linarith
  have hsum_viols : (∑ π : Equiv.Perm (Fin b), ((Viols π).card : ℝ)) <
      ((b.factorial : ℝ)) * ((fastGrow 0 x : ℝ) / 2) := by
    have hswap : (∑ π : Equiv.Perm (Fin b), (Viols π).card) ≤
        ∑ w ∈ Icc 1 M_lim, ∑ j ∈ Icc 1 w,
          ∑ W ∈ (univ.filter fun W : Finset V => W.card = w ∧ compCount G₀ W = j),
            (univ.filter fun π : Equiv.Perm (Fin b) =>
              j + w / x ≤ matchingEdgeCount e₁ e₂ π W).card := by
      calc (∑ π : Equiv.Perm (Fin b), (Viols π).card)
          = ∑ π : Equiv.Perm (Fin b), ∑ W ∈ univ, if isViol π W then 1 else 0 := by
              refine sum_congr rfl fun π _ => ?_; simp [Viols]
        _ = ∑ W ∈ univ, ∑ π : Equiv.Perm (Fin b), if isViol π W then 1 else 0 := sum_comm
        _ = ∑ W ∈ (univ.filter fun W : Finset V => 1 ≤ W.card ∧ W.card ≤ M_lim),
              (univ.filter fun π : Equiv.Perm (Fin b) => isViol π W).card := by
              rw [sum_filter]
              refine sum_congr rfl fun W _ => ?_
              split_ifs with hW
              · simp
              · exact sum_eq_zero fun π _ => by
                  split_ifs with hv
                  · exact absurd ⟨hv.1, hv.2.1⟩ hW
                  · rfl
        _ ≤ ∑ W ∈ (univ.filter fun W : Finset V => 1 ≤ W.card ∧ W.card ≤ M_lim),
              (univ.filter fun π : Equiv.Perm (Fin b) =>
                compCount G₀ W + W.card / x ≤ matchingEdgeCount e₁ e₂ π W).card := by
              refine sum_le_sum fun W _ => card_le_card fun π hπ => ?_
              exact mem_filter.2 ⟨mem_univ _, hviol_match π W (mem_filter.1 hπ).2⟩
        _ = ∑ w ∈ Icc 1 M_lim, ∑ j ∈ Icc 1 w,
              ∑ W ∈ (univ.filter fun W : Finset V => W.card = w ∧ compCount G₀ W = j),
                (univ.filter fun π : Equiv.Perm (Fin b) =>
                  j + w / x ≤ matchingEdgeCount e₁ e₂ π W).card := by
              have hpart : (Icc 1 M_lim).biUnion (fun w =>
                  (Icc 1 w).biUnion fun j =>
                    univ.filter fun W : Finset V => W.card = w ∧ compCount G₀ W = j) =
                  univ.filter fun W : Finset V => 1 ≤ W.card ∧ W.card ≤ M_lim := by
                ext W
                simp only [mem_biUnion, mem_Icc, mem_filter, mem_univ, true_and]
                constructor
                · rintro ⟨w, ⟨hw1, hw2⟩, j, _, rfl, _⟩; exact ⟨hw1, hw2⟩
                · rintro ⟨h1, h2⟩
                  exact ⟨W.card, ⟨h1, h2⟩, compCount G₀ W,
                    ⟨compCount_pos_of_nonempty G₀ h1, compCount_le_card G₀ W⟩, rfl, rfl⟩
              rw [← hpart, sum_biUnion]
              · refine sum_congr rfl fun w _ => ?_
                rw [sum_biUnion]
                · refine sum_congr rfl fun j _ => sum_congr rfl fun W hW => ?_
                  rcases (mem_filter.1 hW).2 with ⟨rfl, rfl⟩
                  rfl
                · intro j₁ _ j₂ _ hne
                  change Disjoint _ _
                  rw [Finset.disjoint_left]
                  intro W h1 h2
                  exact hne ((mem_filter.1 h1).2.2.symm.trans (mem_filter.1 h2).2.2)
              · intro w₁ _ w₂ _ hne
                change Disjoint _ _
                rw [Finset.disjoint_left]
                intro W h1 h2
                simp only [mem_biUnion, mem_filter, mem_univ, true_and] at h1 h2
                rcases h1 with ⟨_, _, hw1, _⟩
                rcases h2 with ⟨_, _, hw2, _⟩
                exact hne (hw1.symm.trans hw2)
    have hb_fact_pos : (0 : ℝ) < (b.factorial : ℝ) := by positivity
    have hx_pos : (0 : ℝ) < (x : ℝ) := by positivity
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hw_bound : ∀ w ∈ Icc 1 M_lim,
        (∑ j ∈ Icc 1 w,
          ∑ W ∈ (univ.filter fun W : Finset V => W.card = w ∧ compCount G₀ W = j),
            ((univ.filter fun π : Equiv.Perm (Fin b) =>
              j + w / x ≤ matchingEdgeCount e₁ e₂ π W).card : ℝ)) / (b.factorial : ℝ) ≤
          (x : ℝ) ^ (6 * w) * ((w : ℝ) / (m : ℝ)) ^ (w / x) := by
      intro w hw
      rcases mem_Icc.1 hw with ⟨hw1, hwM⟩
      set h := w / x
      have h2w_le_b : 4 * w ≤ b := by
        have hwm : w * fastGrow 0 x ≤ m :=
          (Nat.mul_le_mul_right _ hwM).trans (Nat.div_mul_le_self m (fastGrow 0 x))
        have h4x2 : 4 * x * x ≤ fastGrow 0 x := by
          rw [fastGrow_zero]
          have h4x4 : 4 ≤ x ^ 4 := le_trans (by omega : 4 ≤ x) (Nat.le_self_pow (by omega) x)
          have hle6 : 4 * x * x ≤ x ^ 6 := by
            calc 4 * x * x = 4 * x ^ 2 := by ring
              _ ≤ x ^ 4 * x ^ 2 := Nat.mul_le_mul_right _ h4x4
              _ = x ^ 6 := by ring
          have hdiv : x / 4 ≤ x ^ 2 := (Nat.div_le_self x 4).trans (by nlinarith)
          exact hle6.trans ((pow_six_le_two_pow_div_four' hx).trans
            (Nat.pow_le_pow_right (by omega) hdiv))
        have h4wx : (4 * w) * x ≤ m := by
          calc (4 * w) * x = w * (4 * x) := by ring
            _ ≤ w * (4 * x * x) := Nat.mul_le_mul_left w (by nlinarith)
            _ ≤ w * fastGrow 0 x := Nat.mul_le_mul_left w h4x2
            _ ≤ m := hwm
        exact ((Nat.le_div_iff_mul_le (by omega)).2 h4wx).trans hb
      have hb_real : (m : ℝ) / (2 * (x : ℝ)) ≤ (b : ℝ) := by
        have hm2x : 2 * x ≤ m := by
          have : 2 * x ≤ fastGrow 0 x := by
            have h2x5 : 2 ≤ x ^ 5 := le_trans (by omega : 2 ≤ x) (Nat.le_self_pow (by omega) x)
            have h2x : 2 * x ≤ x ^ 6 := by
              calc 2 * x ≤ x ^ 5 * x := Nat.mul_le_mul_right x h2x5
                _ = x ^ 6 := by ring
            have hdiv : x / 4 ≤ x ^ 2 := (Nat.div_le_self x 4).trans (by nlinarith)
            exact h2x.trans ((pow_six_le_two_pow_div_four' hx).trans
              (Nat.pow_le_pow_right (by omega) hdiv))
          exact this.trans hmF
        have hdiv : (m : ℝ) / (2 * (x : ℝ)) ≤ ((m / x : ℕ) : ℝ) := by
          have hmod : m < (m / x + 1) * x := by
            have := Nat.div_add_mod m x
            have := Nat.mod_lt m (by omega : 0 < x)
            nlinarith
          have h1 : 1 ≤ m / x := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
          have h2 : m ≤ 2 * (m / x) * x := by nlinarith
          rw [div_le_iff₀ (by positivity)]
          have : (m : ℝ) ≤ ((2 * (m / x) * x : ℕ) : ℝ) := by exact_mod_cast h2
          push_cast at this
          linarith
        exact hdiv.trans (by exact_mod_cast hb)
      have hj_bound : ∀ j ∈ Icc 1 w,
          (∑ W ∈ (univ.filter fun W : Finset V => W.card = w ∧ compCount G₀ W = j),
            ((univ.filter fun π : Equiv.Perm (Fin b) =>
              j + h ≤ matchingEdgeCount e₁ e₂ π W).card : ℝ)) / (b.factorial : ℝ) ≤
            (64 * (x : ℝ) ^ 5) ^ w *
              (((w : ℝ) ^ j) / (j.factorial : ℝ)) * ((w : ℝ) / (m : ℝ)) ^ h := by
        intro j hj
        rcases mem_Icc.1 hj with ⟨hj1, hjw⟩
        have ht_le : 2 * (j + h) ≤ b := by
          have hh : h ≤ w := Nat.div_le_self w x
          omega
        have hperm_each : ∀ W ∈ (univ.filter fun W : Finset V => W.card = w ∧ compCount G₀ W = j),
            ((univ.filter fun π : Equiv.Perm (Fin b) =>
              j + h ≤ matchingEdgeCount e₁ e₂ π W).card : ℝ) / (b.factorial : ℝ) ≤
              (2 : ℝ) ^ w * (4 * (x : ℝ) * (w : ℝ) / (m : ℝ)) ^ (j + h) := by
          intro W hW
          have hWcard : W.card = w := (mem_filter.1 hW).2.1
          have hc := card_perms_matching_ge e₁ e₂ W (j + h)
          rw [hWcard] at hc
          have hcr : ((univ.filter fun π : Equiv.Perm (Fin b) =>
              j + h ≤ matchingEdgeCount e₁ e₂ π W).card : ℝ) ≤
              (2 : ℝ) ^ w * (w : ℝ) ^ (j + h) * ((b - (j + h)).factorial : ℝ) := by
            exact_mod_cast hc
          have hdesc := descFactorial_half_le b (j + h) ht_le
          have hb_pos_r : (0 : ℝ) < (b : ℝ) := by positivity
          have hratio : ((b - (j + h)).factorial : ℝ) / (b.factorial : ℝ) ≤
              (2 / (b : ℝ)) ^ (j + h) := by
            rw [div_le_iff₀ hb_fact_pos]
            have hinv : ((b : ℝ) / 2) ^ (j + h) * (2 / (b : ℝ)) ^ (j + h) = 1 := by
              rw [← mul_pow]
              have : (b : ℝ) / 2 * (2 / (b : ℝ)) = 1 := by field_simp
              rw [this, one_pow]
            have hmul := mul_le_mul_of_nonneg_right hdesc
              (by positivity : (0 : ℝ) ≤ (2 / (b : ℝ)) ^ (j + h))
            rw [mul_assoc, hinv, mul_one] at hmul
            linarith
          have h2b : 2 / (b : ℝ) ≤ 4 * (x : ℝ) / (m : ℝ) := by
            rw [div_le_div_iff₀ hb_pos_r hm_pos]
            have := mul_le_mul_of_nonneg_left hb_real (by positivity : (0 : ℝ) ≤ 4 * (x : ℝ))
            have hsimp : 4 * (x : ℝ) * ((m : ℝ) / (2 * (x : ℝ))) = 2 * (m : ℝ) := by field_simp; ring
            linarith
          calc ((univ.filter fun π : Equiv.Perm (Fin b) =>
                  j + h ≤ matchingEdgeCount e₁ e₂ π W).card : ℝ) / (b.factorial : ℝ)
              ≤ (2 : ℝ) ^ w * (w : ℝ) ^ (j + h) *
                  (((b - (j + h)).factorial : ℝ) / (b.factorial : ℝ)) := by
                rw [← mul_div_assoc]
                exact div_le_div_of_nonneg_right hcr hb_fact_pos.le
            _ ≤ (2 : ℝ) ^ w * (w : ℝ) ^ (j + h) * (2 / (b : ℝ)) ^ (j + h) := by gcongr
            _ ≤ (2 : ℝ) ^ w * (w : ℝ) ^ (j + h) * (4 * (x : ℝ) / (m : ℝ)) ^ (j + h) := by gcongr
            _ = (2 : ℝ) ^ w * (4 * (x : ℝ) * (w : ℝ) / (m : ℝ)) ^ (j + h) := by
                rw [mul_assoc, ← mul_pow]; congr 2; ring
        have hcand := card_sets_with_j_components_le G₀ x hdeg (by omega) w j
        have hchoose_le : ((Fintype.card V).choose j : ℝ) ≤
            ((x : ℝ) * (m : ℝ)) ^ j / (j.factorial : ℝ) := by
          have h1 : (Fintype.card V).choose j * j.factorial ≤ (Fintype.card V) ^ j := by
            rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
            exact Nat.descFactorial_le_pow _ _
          have h2 : (Fintype.card V) ^ j ≤ (x * m) ^ j := Nat.pow_le_pow_left hV j
          have h3 : ((Fintype.card V).choose j : ℝ) * (j.factorial : ℝ) ≤ ((x : ℝ) * (m : ℝ)) ^ j := by
            exact_mod_cast h1.trans h2
          exact (le_div_iff₀ (by positivity : (0 : ℝ) < (j.factorial : ℝ))).2 h3
        have hcand_r : ((univ.filter fun W : Finset V =>
            W.card = w ∧ compCount G₀ W = j).card : ℝ) ≤
            (((x : ℝ) * (m : ℝ)) ^ j / (j.factorial : ℝ)) * (2 : ℝ) ^ w * (x : ℝ) ^ (2 * w) := by
          have hcr : ((univ.filter fun W : Finset V =>
              W.card = w ∧ compCount G₀ W = j).card : ℝ) ≤
              ((Fintype.card V).choose j : ℝ) * (2 : ℝ) ^ w * (x : ℝ) ^ (2 * w) := by
            exact_mod_cast hcand
          calc _ ≤ ((Fintype.card V).choose j : ℝ) * (2 : ℝ) ^ w * (x : ℝ) ^ (2 * w) := hcr
            _ ≤ (((x : ℝ) * (m : ℝ)) ^ j / (j.factorial : ℝ)) * (2 : ℝ) ^ w * (x : ℝ) ^ (2 * w) := by
                gcongr
        calc (∑ W ∈ (univ.filter fun W : Finset V => W.card = w ∧ compCount G₀ W = j),
                ((univ.filter fun π : Equiv.Perm (Fin b) =>
                  j + h ≤ matchingEdgeCount e₁ e₂ π W).card : ℝ)) / (b.factorial : ℝ)
            = ∑ W ∈ (univ.filter fun W : Finset V => W.card = w ∧ compCount G₀ W = j),
                ((univ.filter fun π : Equiv.Perm (Fin b) =>
                  j + h ≤ matchingEdgeCount e₁ e₂ π W).card : ℝ) / (b.factorial : ℝ) := by
              simp only [div_eq_mul_inv, sum_mul]
          _ ≤ ∑ _W ∈ (univ.filter fun W : Finset V => W.card = w ∧ compCount G₀ W = j),
                ((2 : ℝ) ^ w * (4 * (x : ℝ) * (w : ℝ) / (m : ℝ)) ^ (j + h)) :=
              sum_le_sum hperm_each
          _ = ((univ.filter fun W : Finset V => W.card = w ∧ compCount G₀ W = j).card : ℝ) *
                ((2 : ℝ) ^ w * (4 * (x : ℝ) * (w : ℝ) / (m : ℝ)) ^ (j + h)) := by simp
          _ ≤ ((((x : ℝ) * (m : ℝ)) ^ j / (j.factorial : ℝ)) * (2 : ℝ) ^ w * (x : ℝ) ^ (2 * w)) *
                ((2 : ℝ) ^ w * (4 * (x : ℝ) * (w : ℝ) / (m : ℝ)) ^ (j + h)) := by gcongr
          _ = (4 : ℝ) ^ w * (x : ℝ) ^ (2 * w) * (4 : ℝ) ^ (j + h) * (x : ℝ) ^ (2 * j + h) *
                (((w : ℝ) ^ j) / (j.factorial : ℝ)) * ((w : ℝ) / (m : ℝ)) ^ h := by
              have h4w : (2 : ℝ) ^ w * (2 : ℝ) ^ w = (4 : ℝ) ^ w := by rw [← mul_pow]; norm_num
              have hpow_xm : ((x : ℝ) * (m : ℝ)) ^ j = (x : ℝ) ^ j * (m : ℝ) ^ j := mul_pow _ _ _
              have hpow_num : (4 * (x : ℝ) * (w : ℝ) / (m : ℝ)) ^ (j + h) =
                  (4 : ℝ) ^ (j + h) * (x : ℝ) ^ (j + h) * (w : ℝ) ^ (j + h) / (m : ℝ) ^ (j + h) := by
                rw [div_pow, mul_pow, mul_pow]
              rw [hpow_xm, hpow_num, div_pow, pow_add (w : ℝ) j h, pow_add (m : ℝ) j h,
                pow_add (x : ℝ) (2 * j) h]
              have hmne : (m : ℝ) ^ j ≠ 0 := by positivity
              have hmhe : (m : ℝ) ^ h ≠ 0 := by positivity
              have hjne : (j.factorial : ℝ) ≠ 0 := by positivity
              have h2j : (x : ℝ) ^ (2 * j) = (x : ℝ) ^ j * (x : ℝ) ^ j := by
                rw [two_mul, pow_add]
              rw [h2j, pow_add (x : ℝ) j h]
              field_simp
              rw [sq, h4w]
          _ ≤ (4 : ℝ) ^ w * (x : ℝ) ^ (2 * w) * (4 : ℝ) ^ (2 * w) * (x : ℝ) ^ (3 * w) *
                (((w : ℝ) ^ j) / (j.factorial : ℝ)) * ((w : ℝ) / (m : ℝ)) ^ h := by
              have hh_le : h ≤ w := Nat.div_le_self w x
              have h4le : (4 : ℝ) ^ (j + h) ≤ (4 : ℝ) ^ (2 * w) :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              have hxle : (x : ℝ) ^ (2 * j + h) ≤ (x : ℝ) ^ (3 * w) :=
                pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ x)) (by omega)
              gcongr
          _ = (64 * (x : ℝ) ^ 5) ^ w *
                (((w : ℝ) ^ j) / (j.factorial : ℝ)) * ((w : ℝ) / (m : ℝ)) ^ h := by
              have h43 : (4 : ℝ) ^ w * (4 : ℝ) ^ (2 * w) = (64 : ℝ) ^ w := by
                rw [← pow_add, show w + 2 * w = 3 * w by ring, pow_mul]; norm_num
              have hx5 : (x : ℝ) ^ (2 * w) * (x : ℝ) ^ (3 * w) = ((x : ℝ) ^ 5) ^ w := by
                rw [← pow_add, show 2 * w + 3 * w = 5 * w by ring, pow_mul]
              rw [mul_pow, ← h43, ← hx5]
              ring
      have hsum_j : ∑ j ∈ Icc 1 w, (((w : ℝ) ^ j) / (j.factorial : ℝ)) ≤ (3 : ℝ) ^ w := by
        calc ∑ j ∈ Icc 1 w, (((w : ℝ) ^ j) / (j.factorial : ℝ))
            ≤ ∑ j ∈ range (w + 1), (((w : ℝ) ^ j) / (j.factorial : ℝ)) := by
              apply sum_le_sum_of_subset_of_nonneg
              · intro j hj; simp only [mem_Icc, mem_range] at hj ⊢; omega
              · intro j _ _; positivity
          _ ≤ (3 : ℝ) ^ w := sum_pow_div_factorial_le_three_pow w
      have hcoeff : 64 * (x : ℝ) ^ 5 * 3 ≤ (x : ℝ) ^ 6 := by
        have hx500 : (500 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
        have : (0 : ℝ) ≤ (x : ℝ) ^ 5 := by positivity
        nlinarith
      calc (∑ j ∈ Icc 1 w,
              ∑ W ∈ (univ.filter fun W : Finset V => W.card = w ∧ compCount G₀ W = j),
                ((univ.filter fun π : Equiv.Perm (Fin b) =>
                  j + h ≤ matchingEdgeCount e₁ e₂ π W).card : ℝ)) / (b.factorial : ℝ)
          = ∑ j ∈ Icc 1 w,
              (∑ W ∈ (univ.filter fun W : Finset V => W.card = w ∧ compCount G₀ W = j),
                ((univ.filter fun π : Equiv.Perm (Fin b) =>
                  j + h ≤ matchingEdgeCount e₁ e₂ π W).card : ℝ)) / (b.factorial : ℝ) := by
            rw [div_eq_mul_inv, sum_mul]
            refine sum_congr rfl fun _ _ => (div_eq_mul_inv _ _).symm
        _ ≤ ∑ j ∈ Icc 1 w, ((64 * (x : ℝ) ^ 5) ^ w *
              (((w : ℝ) ^ j) / (j.factorial : ℝ)) * ((w : ℝ) / (m : ℝ)) ^ h) :=
            sum_le_sum hj_bound
        _ = (64 * (x : ℝ) ^ 5) ^ w *
              (∑ j ∈ Icc 1 w, (((w : ℝ) ^ j) / (j.factorial : ℝ))) *
              ((w : ℝ) / (m : ℝ)) ^ h := by
            rw [← sum_mul, ← mul_sum]
        _ ≤ (64 * (x : ℝ) ^ 5) ^ w * (3 : ℝ) ^ w *
              ((w : ℝ) / (m : ℝ)) ^ h := by gcongr
        _ = (64 * (x : ℝ) ^ 5 * 3) ^ w *
              ((w : ℝ) / (m : ℝ)) ^ h := by rw [← mul_pow]
        _ ≤ ((x : ℝ) ^ 6) ^ w * ((w : ℝ) / (m : ℝ)) ^ h := by gcongr
        _ = (x : ℝ) ^ (6 * w) * ((w : ℝ) / (m : ℝ)) ^ h := by rw [← pow_mul]
    have htotal : (∑ w ∈ Icc 1 M_lim, (x : ℝ) ^ (6 * w) * ((w : ℝ) / (m : ℝ)) ^ (w / x)) <
        (fastGrow 0 x : ℝ) / 2 := by
      have hsplit : ∑ w ∈ Icc 1 M_lim, (x : ℝ) ^ (6 * w) * ((w : ℝ) / (m : ℝ)) ^ (w / x) =
          (∑ w ∈ (Icc 1 M_lim).filter (· < 2 * x), (x : ℝ) ^ (6 * w) * ((w : ℝ) / (m : ℝ)) ^ (w / x)) +
          (∑ w ∈ (Icc 1 M_lim).filter (fun w => ¬ w < 2 * x),
            (x : ℝ) ^ (6 * w) * ((w : ℝ) / (m : ℝ)) ^ (w / x)) :=
        (sum_filter_add_sum_filter_not _ _ _).symm
      rw [hsplit]
      have hsmall : ∑ w ∈ (Icc 1 M_lim).filter (· < 2 * x),
          (x : ℝ) ^ (6 * w) * ((w : ℝ) / (m : ℝ)) ^ (w / x) ≤
          2 * (x : ℝ) * (x : ℝ) ^ (12 * x) := by
        have hterm : ∀ w ∈ (Icc 1 M_lim).filter (· < 2 * x),
            (x : ℝ) ^ (6 * w) * ((w : ℝ) / (m : ℝ)) ^ (w / x) ≤ (x : ℝ) ^ (12 * x) := by
          intro w hw
          rcases mem_filter.1 hw with ⟨hwI, hwlt⟩
          have hwm : (w : ℝ) / (m : ℝ) ≤ 1 := by
            rw [div_le_one hm_pos]
            have : w ≤ m := (mem_Icc.1 hwI).2.trans (Nat.div_le_self m _)
            exact_mod_cast this
          have hpow1 : ((w : ℝ) / (m : ℝ)) ^ (w / x) ≤ 1 := pow_le_one₀ (by positivity) hwm
          calc (x : ℝ) ^ (6 * w) * ((w : ℝ) / (m : ℝ)) ^ (w / x)
              ≤ (x : ℝ) ^ (6 * w) * 1 := by gcongr
            _ = (x : ℝ) ^ (6 * w) := mul_one _
            _ ≤ (x : ℝ) ^ (12 * x) :=
                pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ x)) (by omega)
        have hcard : ((Icc 1 M_lim).filter (· < 2 * x)).card ≤ 2 * x := by
          have hsub : (Icc 1 M_lim).filter (· < 2 * x) ⊆ range (2 * x) := by
            intro w hw; exact mem_range.2 (mem_filter.1 hw).2
          exact (card_le_card hsub).trans (by simp)
        calc ∑ w ∈ (Icc 1 M_lim).filter (· < 2 * x),
              (x : ℝ) ^ (6 * w) * ((w : ℝ) / (m : ℝ)) ^ (w / x)
            ≤ ∑ _w ∈ (Icc 1 M_lim).filter (· < 2 * x), (x : ℝ) ^ (12 * x) := sum_le_sum hterm
          _ = (((Icc 1 M_lim).filter (· < 2 * x)).card : ℝ) * (x : ℝ) ^ (12 * x) := by simp
          _ ≤ (2 * (x : ℝ)) * (x : ℝ) ^ (12 * x) := by
              gcongr
              exact_mod_cast hcard
      have hlarge : ∑ w ∈ (Icc 1 M_lim).filter (fun w => ¬ w < 2 * x),
          (x : ℝ) ^ (6 * w) * ((w : ℝ) / (m : ℝ)) ^ (w / x) ≤ 1 := by
        have hterm : ∀ w ∈ (Icc 1 M_lim).filter (fun w => ¬ w < 2 * x),
            (x : ℝ) ^ (6 * w) * ((w : ℝ) / (m : ℝ)) ^ (w / x) ≤ ((1 : ℝ) / 2) ^ w := by
          intro w hw
          rcases mem_filter.1 hw with ⟨hwI, hwge⟩
          push Not at hwge
          have hwM : w ≤ M_lim := (mem_Icc.1 hwI).2
          have hwm : (w : ℝ) / (m : ℝ) ≤ 1 / (2 : ℝ) ^ (x ^ 2) := by
            rw [div_le_div_iff₀ hm_pos (by positivity)]
            have hmul : w * fastGrow 0 x ≤ m :=
              (Nat.mul_le_mul_right _ hwM).trans (Nat.div_mul_le_self m (fastGrow 0 x))
            rw [fastGrow_zero] at hmul
            have : (w : ℝ) * (2 : ℝ) ^ (x ^ 2) ≤ (m : ℝ) := by exact_mod_cast hmul
            linarith
          have hexp : (x / 4) * w + w ≤ x ^ 2 * (w / x) := by
            have h1 : w < (w / x + 1) * x := by
              have := Nat.div_add_mod w x
              have := Nat.mod_lt w (by omega : 0 < x)
              nlinarith
            have h2 : 2 ≤ w / x := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
            have h3 : w ≤ 2 * x * (w / x) := by nlinarith
            have h4 : 4 * (x / 4) ≤ x := Nat.mul_div_le x 4
            nlinarith
          have hx6 : (x : ℝ) ^ (6 * w) ≤ (2 : ℝ) ^ ((x / 4) * w) := by
            have h1 : x ^ 6 ≤ 2 ^ (x / 4) := pow_six_le_two_pow_div_four' hx
            have h2 : x ^ (6 * w) ≤ 2 ^ ((x / 4) * w) := by
              rw [pow_mul, pow_mul]
              exact Nat.pow_le_pow_left h1 w
            exact_mod_cast h2
          calc (x : ℝ) ^ (6 * w) * ((w : ℝ) / (m : ℝ)) ^ (w / x)
              ≤ (2 : ℝ) ^ ((x / 4) * w) * (1 / (2 : ℝ) ^ (x ^ 2)) ^ (w / x) := by gcongr
            _ = (2 : ℝ) ^ ((x / 4) * w) / (2 : ℝ) ^ (x ^ 2 * (w / x)) := by
                rw [one_div, inv_pow, ← pow_mul, div_eq_mul_inv]
            _ ≤ (2 : ℝ) ^ ((x / 4) * w) / (2 : ℝ) ^ ((x / 4) * w + w) := by
                gcongr
                norm_num
            _ = ((1 : ℝ) / 2) ^ w := by
                rw [pow_add, one_div, inv_pow]
                have hne : (2 : ℝ) ^ ((x / 4) * w) ≠ 0 := by positivity
                field_simp
        calc ∑ w ∈ (Icc 1 M_lim).filter (fun w => ¬ w < 2 * x),
              (x : ℝ) ^ (6 * w) * ((w : ℝ) / (m : ℝ)) ^ (w / x)
            ≤ ∑ w ∈ (Icc 1 M_lim).filter (fun w => ¬ w < 2 * x), ((1 : ℝ) / 2) ^ w :=
              sum_le_sum hterm
          _ ≤ ∑ w ∈ Icc 1 M_lim, ((1 : ℝ) / 2) ^ w :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
          _ ≤ 1 := sum_half_pow_le_one M_lim
      linarith [small_w_total_lt_half_F0 hx]
    have hdiv_lt : (∑ π : Equiv.Perm (Fin b), ((Viols π).card : ℝ)) / (b.factorial : ℝ) <
        (fastGrow 0 x : ℝ) / 2 := by
      have hswap_r : (∑ π : Equiv.Perm (Fin b), ((Viols π).card : ℝ)) ≤
          ∑ w ∈ Icc 1 M_lim, ∑ j ∈ Icc 1 w,
            ∑ W ∈ (univ.filter fun W : Finset V => W.card = w ∧ compCount G₀ W = j),
              ((univ.filter fun π : Equiv.Perm (Fin b) =>
                j + w / x ≤ matchingEdgeCount e₁ e₂ π W).card : ℝ) := by
        exact_mod_cast hswap
      calc (∑ π : Equiv.Perm (Fin b), ((Viols π).card : ℝ)) / (b.factorial : ℝ)
          ≤ (∑ w ∈ Icc 1 M_lim, ∑ j ∈ Icc 1 w,
              ∑ W ∈ (univ.filter fun W : Finset V => W.card = w ∧ compCount G₀ W = j),
                ((univ.filter fun π : Equiv.Perm (Fin b) =>
                  j + w / x ≤ matchingEdgeCount e₁ e₂ π W).card : ℝ)) / (b.factorial : ℝ) :=
            div_le_div_of_nonneg_right hswap_r hb_fact_pos.le
        _ = ∑ w ∈ Icc 1 M_lim, (∑ j ∈ Icc 1 w,
              ∑ W ∈ (univ.filter fun W : Finset V => W.card = w ∧ compCount G₀ W = j),
                ((univ.filter fun π : Equiv.Perm (Fin b) =>
                  j + w / x ≤ matchingEdgeCount e₁ e₂ π W).card : ℝ)) / (b.factorial : ℝ) := by
            rw [div_eq_mul_inv, sum_mul]
            refine sum_congr rfl fun _ _ => (div_eq_mul_inv _ _).symm
        _ ≤ ∑ w ∈ Icc 1 M_lim, (x : ℝ) ^ (6 * w) * ((w : ℝ) / (m : ℝ)) ^ (w / x) :=
            sum_le_sum hw_bound
        _ < (fastGrow 0 x : ℝ) / 2 := htotal
    exact (div_lt_iff₀ hb_fact_pos).1 hdiv_lt |> fun h => by linarith
  have hex_pi : ∃ π : Equiv.Perm (Fin b), (Viols π).card ≤ fastGrow 0 x / 2 := by
    by_contra hall
    push Not at hall
    have hge : ∀ π : Equiv.Perm (Fin b), (fastGrow 0 x : ℝ) / 2 ≤ ((Viols π).card : ℝ) := by
      intro π
      have h1 : fastGrow 0 x / 2 + 1 ≤ (Viols π).card := hall π
      have h2 : fastGrow 0 x ≤ 2 * (Viols π).card := by omega
      have h2r : (fastGrow 0 x : ℝ) ≤ 2 * ((Viols π).card : ℝ) := by exact_mod_cast h2
      linarith
    have hsum_ge : (b.factorial : ℝ) * ((fastGrow 0 x : ℝ) / 2) ≤
        ∑ π : Equiv.Perm (Fin b), ((Viols π).card : ℝ) := by
      calc (b.factorial : ℝ) * ((fastGrow 0 x : ℝ) / 2)
          = ∑ _π : Equiv.Perm (Fin b), ((fastGrow 0 x : ℝ) / 2) := by
            rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ π : Equiv.Perm (Fin b), ((Viols π).card : ℝ) := sum_le_sum fun π _ => hge π
    linarith
  obtain ⟨π, hπ_card⟩ := hex_pi
  have hpick : ∀ W ∈ Viols π, ∃ v ∈ univ.image e₂, v ∈ W := by
    intro W hW
    have hv := (mem_filter.1 hW).2
    have hm1 : 1 ≤ matchingEdgeCount e₁ e₂ π W := by
      have hc := compCount_pos_of_nonempty G₀ hv.1
      have hvm := hviol_match π W hv
      exact hc.trans ((Nat.le_add_right _ _).trans hvm)
    have hpos : 0 < (univ.filter fun i : Fin b => e₁ i ∈ W ∧ e₂ (π i) ∈ W).card := by
      unfold matchingEdgeCount at hm1; omega
    obtain ⟨i, hi⟩ := card_pos.1 hpos
    exact ⟨e₂ (π i), mem_image.2 ⟨π i, mem_univ _, rfl⟩, (mem_filter.1 hi).2.2⟩
  let D_del : Finset V := (Viols π).attach.image fun W => (hpick W.1 W.2).choose
  refine ⟨π, D_del, ?_, ?_, ?_⟩
  · intro v hv
    rcases mem_image.1 hv with ⟨W, _, rfl⟩
    exact (hpick W.1 W.2).choose_spec.1
  · calc D_del.card ≤ (Viols π).attach.card := card_image_le
      _ = (Viols π).card := card_attach
      _ ≤ fastGrow 0 x / 2 := hπ_card
  · intro W hWdisj hW1 hWle
    by_contra hlt
    push Not at hlt
    have hWviol : W ∈ Viols π := mem_filter.2 ⟨mem_univ _, ⟨hW1, hWle, hlt⟩⟩
    have hvD : (hpick W hWviol).choose ∈ D_del :=
      mem_image.2 ⟨⟨W, hWviol⟩, mem_attach _ _, rfl⟩
    have hvW : (hpick W hWviol).choose ∈ W := (hpick W hWviol).choose_spec.2
    exact disjoint_left.1 hWdisj hvW hvD

end MainLemma

end Erdos642
