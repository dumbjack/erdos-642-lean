module

public import Targets
public import Erdos642.Sparsity
public import Erdos642.RandomMatching
public import Erdos642.PathCoverStep
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Proposition 5.1 and Disproof of Erdős Problem #642

Formalizes Subsection 5.3 of Xiaolin Wang (*Cycles with many chords: an inverse Ackermann bound*,
arXiv:2612.28629):
1. Parameters `d_param`, `a_param`, `D_dist` and `fastGrow` growth inequalities.
2. Balanced `ℓ`-coloring lemma (`balanced_coloring`) and radius-`K` ball cardinality bound.
3. Distance-`> min(K_k, 3*(2^j - 1))` DFS tree round.
4. Induction on `k = 1..D` proving Proposition 5.1 (`prop_5_1`), combining `lemma_5_2`
   and `lemma_5_3`.
5. Final theorem `erdos_642_disproof : TargetStatement`.
-/

namespace Erdos642
open scoped Classical

open SimpleGraph Finset

/-! ### Section 1: Parameters and `fastGrow` Growth Inequalities -/

/-- Tree depth `d_k = 2 * ⌈log₂ k⌉`, ensuring `3 * (2^(d_k) - 1) ≥ 3 * (k^2 - 1) = K_k`. -/
def d_param (k : ℕ) : ℕ := 2 * Nat.clog 2 k

/-- Ackermann index `a_k`: `a_1 = 0`, `a_k = a_{k-1} + 2 * d_k + 2` for `k ≥ 2`. -/
def a_param : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | k + 1 => a_param k + 2 * d_param (k + 1) + 2

/-- Depth-`j` distance threshold `D_j = min(K_k, 3 * (2^j - 1))`. -/
def D_dist (k j : ℕ) : ℕ := min (K_param k) (3 * (2 ^ j - 1))

lemma d_param_ge_two {k : ℕ} (hk : 2 ≤ k) : 2 ≤ d_param k := by
  unfold d_param
  have h1 : 1 ≤ Nat.clog 2 k := by
    by_contra h
    push Not at h
    have h0 : Nat.clog 2 k = 0 := by omega
    have hle := Nat.le_pow_clog (by omega : 1 < 2) k
    rw [h0] at hle
    norm_num at hle
    omega
  omega

lemma a_param_ge_two {k : ℕ} (hk : 2 ≤ k) : a_param k = a_param (k - 1) + 2 * d_param k + 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 : 2 + m = (m + 1) + 1 := by omega
  have h2 : 2 + m - 1 = m + 1 := by omega
  rw [h2, h1]
  rfl

lemma a_param_sub_one_eq {k : ℕ} (hk : 2 ≤ k) :
    a_param k - 1 = a_param (k - 1) + 2 * d_param k + 1 := by
  have := a_param_ge_two hk
  omega

lemma D_dist_zero (k : ℕ) : D_dist k 0 = 0 := by
  simp [D_dist]

lemma D_dist_le_K (k j : ℕ) : D_dist k j ≤ K_param k :=
  min_le_left _ _

lemma D_dist_at_d_param (k : ℕ) : D_dist k (d_param k) = K_param k := by
  unfold D_dist K_param d_param
  apply min_eq_left
  have hclog : k ≤ 2 ^ Nat.clog 2 k := Nat.le_pow_clog (by omega : 1 < 2) k
  have hsq : k ^ 2 ≤ 2 ^ (2 * Nat.clog 2 k) := by
    calc k ^ 2 ≤ (2 ^ Nat.clog 2 k) ^ 2 := Nat.pow_le_pow_left hclog 2
      _ = 2 ^ (2 * Nat.clog 2 k) := by rw [← pow_mul, Nat.mul_comm]
  omega

lemma D_dist_step_lt (k j : ℕ) : D_dist k (j + 1) < 2 * D_dist k j + 4 := by
  unfold D_dist
  have hpow : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hpow_succ : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, Nat.mul_comm]
  by_cases h : K_param k ≤ 3 * (2 ^ j - 1)
  · rw [min_eq_left h]
    exact lt_of_le_of_lt (min_le_left _ _) (by omega)
  · push Not at h
    rw [min_eq_right h.le]
    exact lt_of_le_of_lt (min_le_right _ _) (by omega)

lemma iterate_le_iterate_of_id_le_aux {f : ℕ → ℕ} (hf : ∀ x, x ≤ f x) :
    ∀ {a b : ℕ}, a ≤ b → ∀ x, f^[a] x ≤ f^[b] x := by
  intro a b hab x
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hf _)

lemma iterate_mono_val_aux {f : ℕ → ℕ} (hf : ∀ x y, x ≤ y → f x ≤ f y) :
    ∀ k {x y : ℕ}, x ≤ y → f^[k] x ≤ f^[k] y
  | 0, _, _, h => h
  | k + 1, _, _, h => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hf _ _ (iterate_mono_val_aux hf k h)

lemma fastGrow_le_succ_level (i x : ℕ) (hx : 1 ≤ x) :
    fastGrow i x ≤ fastGrow (i + 1) x := by
  rw [fastGrow_succ]
  have := iterate_le_iterate_of_id_le_aux (le_fastGrow i) hx x
  simpa only [Function.iterate_one] using this

lemma fastGrow_mono_level {i j : ℕ} (hij : i ≤ j) {x : ℕ} (hx : 1 ≤ x) :
    fastGrow i x ≤ fastGrow j x := by
  induction hij with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (fastGrow_le_succ_level m x hx)

lemma fastGrow_iter_le_succ {i k x : ℕ} (hk : k ≤ x) :
    (fastGrow i)^[k] x ≤ fastGrow (i + 1) x := by
  rw [fastGrow_succ]
  exact iterate_le_iterate_of_id_le_aux (le_fastGrow i) hk x

lemma sq_le_fastGrow_zero (x : ℕ) : x ^ 2 ≤ fastGrow 0 x := by
  rw [fastGrow_zero]
  exact Nat.le_of_lt Nat.lt_two_pow_self

lemma eight_mul_le_two_pow : ∀ n : ℕ, 6 ≤ n → 8 * n ≤ 2 ^ n
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, h => by omega
  | 6, _ => by norm_num
  | n + 7, _ => by
    have ih := eight_mul_le_two_pow (n + 6) (by omega)
    have hpow : 2 ^ (n + 7) = 2 ^ (n + 6) + 2 ^ (n + 6) := by
      rw [show n + 7 = (n + 6) + 1 by omega, pow_succ]; omega
    omega

lemma eight_sq_le_fastGrow_zero {x : ℕ} (hx : 8 ≤ x) : 8 * x ^ 2 ≤ fastGrow 0 x := by
  rw [fastGrow_zero]
  exact eight_mul_le_two_pow (x ^ 2) (by nlinarith)

lemma fastGrow_zero_iter_two_le_succ {i x : ℕ} (hx : 2 ≤ x) :
    (fastGrow 0)^[2] x ≤ fastGrow (i + 1) x := by
  have h1 : fastGrow 0 x ≤ fastGrow i x := fastGrow_mono_level (Nat.zero_le i) (by omega)
  have h2 : fastGrow 0 (fastGrow 0 x) ≤ fastGrow i (fastGrow i x) :=
    (fastGrow_mono_level (Nat.zero_le i) (by have := le_fastGrow 0 x; omega)).trans
      (fastGrow_mono i h1)
  have h3 : (fastGrow i)^[2] x ≤ fastGrow (i + 1) x := fastGrow_iter_le_succ hx
  change fastGrow 0 (fastGrow 0 x) ≤ fastGrow (i + 1) x
  exact h2.trans (by simpa only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] using h3)

/-- `F_0(x * F_a(8 x^2)) ≤ F_{a+1}(x)` for `x ≥ 8`. -/
lemma fastGrow_zero_mul_le_succ {a x : ℕ} (hx : 8 ≤ x) :
    fastGrow 0 (x * fastGrow a (8 * x ^ 2)) ≤ fastGrow (a + 1) x := by
  set Y := fastGrow a (8 * x ^ 2)
  have h8 : 8 * x ^ 2 ≤ fastGrow a x :=
    (eight_sq_le_fastGrow_zero hx).trans (fastGrow_mono_level (Nat.zero_le a) (by omega))
  have hY : Y ≤ fastGrow a (fastGrow a x) := fastGrow_mono a h8
  have hx_le : x ≤ fastGrow a (fastGrow a x) :=
    (le_fastGrow a x).trans (le_fastGrow a (fastGrow a x))
  have hxY : x * Y ≤ fastGrow a (fastGrow a (fastGrow a x)) := by
    calc x * Y ≤ (fastGrow a (fastGrow a x)) * (fastGrow a (fastGrow a x)) :=
          Nat.mul_le_mul hx_le hY
      _ = (fastGrow a (fastGrow a x)) ^ 2 := by ring
      _ ≤ fastGrow 0 (fastGrow a (fastGrow a x)) := sq_le_fastGrow_zero _
      _ ≤ fastGrow a (fastGrow a (fastGrow a x)) :=
          fastGrow_mono_level (Nat.zero_le a)
            (by have := le_fastGrow a x; have := le_fastGrow a (fastGrow a x); omega)
  calc fastGrow 0 (x * Y)
      ≤ fastGrow a (x * Y) :=
        fastGrow_mono_level (Nat.zero_le a)
          (by have := le_fastGrow a (8 * x ^ 2); nlinarith)
    _ ≤ fastGrow a (fastGrow a (fastGrow a (fastGrow a x))) := fastGrow_mono a hxY
    _ = (fastGrow a)^[4] x := by
        simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
    _ ≤ fastGrow (a + 1) x := fastGrow_iter_le_succ (by omega : 4 ≤ x)

/-- `(x + 1)^(K + 1) ≤ F_0(x)` whenever `K + 1 ≤ x` and `1 ≤ x`. -/
lemma pow_succ_le_fastGrow_zero {x K : ℕ} (_hx : 1 ≤ x) (hK : K + 1 ≤ x) :
    (x + 1) ^ (K + 1) ≤ fastGrow 0 x := by
  rw [fastGrow_zero]
  have h1 : x + 1 ≤ 2 ^ x := Nat.lt_two_pow_self
  calc (x + 1) ^ (K + 1)
      ≤ (2 ^ x) ^ (K + 1) := Nat.pow_le_pow_left h1 _
    _ = 2 ^ (x * (K + 1)) := by rw [← pow_mul]
    _ ≤ 2 ^ (x ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)

/-- `F_i^[ℓ](F_0^[2](x)) ≤ F_{i+2}(x)` whenever `ℓ ≤ F_0(x)` and `2 ≤ x`. -/
lemma fastGrow_iter_two_step {i ℓ x : ℕ} (hℓ : ℓ ≤ fastGrow 0 x) (hx : 2 ≤ x) :
    (fastGrow i)^[ℓ] ((fastGrow 0)^[2] x) ≤ fastGrow (i + 2) x := by
  set y := fastGrow (i + 1) x
  have harg : (fastGrow 0)^[2] x ≤ y := fastGrow_zero_iter_two_le_succ hx
  have hℓy : ℓ ≤ y := hℓ.trans (fastGrow_mono_level (Nat.zero_le (i + 1)) (by omega))
  calc (fastGrow i)^[ℓ] ((fastGrow 0)^[2] x)
      ≤ (fastGrow i)^[ℓ] y := iterate_mono_val_aux (fun _ _ h => fastGrow_mono i h) ℓ harg
    _ ≤ (fastGrow i)^[y] y := iterate_le_iterate_of_id_le_aux (le_fastGrow i) hℓy y
    _ = fastGrow (i + 1) (fastGrow (i + 1) x) := rfl
    _ = (fastGrow (i + 1))^[2] x := by
        simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
    _ ≤ fastGrow (i + 2) x := fastGrow_iter_le_succ hx

/-- `T^2 ≤ F_a(T) ≤ F_{a+1}(X)` for `T = F_a^[3R](X)` with `2 ≤ R` and `8R ≤ X`. -/
lemma round_T_bounds {a R X : ℕ} (hR : 2 ≤ R) (hX : 8 * R ≤ X) :
    let T := (fastGrow a)^[3 * R] X
    T ^ 2 ≤ fastGrow a T ∧ fastGrow a T ≤ fastGrow (a + 1) X := by
  intro T
  have hTX : 1 ≤ T := by
    have := iterate_le_iterate_of_id_le_aux (le_fastGrow a) (Nat.zero_le (3 * R)) X
    simp only [Function.iterate_zero, id_eq] at this
    omega
  constructor
  · exact (sq_le_fastGrow_zero T).trans (fastGrow_mono_level (Nat.zero_le a) hTX)
  · have : fastGrow a T = (fastGrow a)^[3 * R + 1] X := by
      simp only [T, Function.iterate_succ_apply']
    rw [this]
    exact fastGrow_iter_le_succ (by omega : 3 * R + 1 ≤ X)

lemma K_param_succ_le_pow {D k : ℕ} (hD : 32 ≤ D) (hk : k ≤ D) :
    K_param k + 1 ≤ 2 ^ (D ^ 5) := by
  unfold K_param
  have hk2 : k ^ 2 ≤ D ^ 2 := Nat.pow_le_pow_left hk 2
  have h1 : 3 * (k ^ 2 - 1) + 1 ≤ 3 * D ^ 2 + 1 := by omega
  have h2 : 3 * D ^ 2 + 1 ≤ D ^ 5 := by
    have hD2 : 32 * 32 ≤ D ^ 2 := by nlinarith
    have hD3 : 32 * D ^ 2 ≤ D ^ 3 := by nlinarith
    have hD4 : 32 * D ^ 3 ≤ D ^ 4 := by nlinarith
    have hD5 : 32 * D ^ 4 ≤ D ^ 5 := by nlinarith
    omega
  exact (h1.trans h2).trans (Nat.le_of_lt Nat.lt_two_pow_self)

/-! ### Section 2: Balanced `ℓ`-Coloring and Radius-`K` Ball Bound -/

section ColoringAndBalls
open Classical

/-- Existence of a proper `ℓ`-coloring of `G` restricted to `S` when every vertex of `S` has
fewer than `ℓ` neighbors in `S`. -/
lemma exists_proper_coloring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∀ S : Finset V, (∀ v ∈ S, (G.neighborFinset v ∩ S).card < ℓ) →
      ∃ c : V → Fin ℓ, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨fun _ => ⟨0, by omega⟩, fun _ h => absurd h (notMem_empty _)⟩
  | @insert w S' hw ih =>
    intro hdeg
    have hdeg' : ∀ v ∈ S', (G.neighborFinset v ∩ S').card < ℓ := fun v hv =>
      lt_of_le_of_lt (card_le_card (inter_subset_inter_left (subset_insert w S')))
        (hdeg v (mem_insert_of_mem hv))
    obtain ⟨c, hc⟩ := ih hdeg'
    let used : Finset (Fin ℓ) := (G.neighborFinset w ∩ S').image c
    have hused : used.card < Fintype.card (Fin ℓ) := by
      rw [Fintype.card_fin]
      have hsub : G.neighborFinset w ∩ S' ⊆ G.neighborFinset w ∩ insert w S' :=
        inter_subset_inter_left (subset_insert w S')
      exact lt_of_le_of_lt (card_image_le.trans (card_le_card hsub)) (hdeg w (mem_insert_self w S'))
    obtain ⟨col, hcol⟩ : ∃ col : Fin ℓ, col ∉ used := by
      by_contra hall
      push Not at hall
      have : univ ⊆ used := fun x _ => hall x
      have := card_le_card this
      rw [card_univ] at this
      omega
    refine ⟨Function.update c w col, fun u hu v hv huv => ?_⟩
    rcases mem_insert.1 hu with rfl | hu'
    · rcases mem_insert.1 hv with rfl | hv'
      · exact absurd huv (G.loopless.irrefl _)
      · have hvw : v ≠ u := fun heq => hw (heq ▸ hv')
        simp only [Function.update_self, Function.update_of_ne hvw]
        intro heq
        apply hcol
        exact mem_image.2 ⟨v, mem_inter.2 ⟨(G.mem_neighborFinset u v).2 huv, hv'⟩, heq.symm⟩
    · rcases mem_insert.1 hv with rfl | hv'
      · have huw : u ≠ v := fun heq => hw (heq ▸ hu')
        simp only [Function.update_self, Function.update_of_ne huw]
        intro heq
        apply hcol
        exact mem_image.2 ⟨u, mem_inter.2 ⟨(G.mem_neighborFinset v u).2 huv.symm, hu'⟩, heq⟩
      · have huw : u ≠ w := fun heq => hw (heq ▸ hu')
        have hvw : v ≠ w := fun heq => hw (heq ▸ hv')
        simp only [Function.update_of_ne huw, Function.update_of_ne hvw]
        exact hc u hu' v hv' huv

/-- **Balanced `ℓ`-Coloring Lemma**: if every vertex in `S` has `< ℓ` neighbors in `S` (`ℓ ≥ 1`),
there is a proper `ℓ`-coloring of `S` in which every color class has size `≥ |S| / (2 * ℓ)`. -/
theorem balanced_coloring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (ℓ : ℕ) (hℓ : 1 ≤ ℓ)
    (hdeg : ∀ v ∈ S, (G.neighborFinset v ∩ S).card < ℓ) :
    ∃ c : V → Fin ℓ,
      (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v) ∧
      ∀ i : Fin ℓ, S.card / (2 * ℓ) ≤ (S.filter fun v => c v = i).card := by
  set t := S.card / (2 * ℓ)
  let cls (c : V → Fin ℓ) (i : Fin ℓ) : Finset V := S.filter fun v => c v = i
  let pot (c : V → Fin ℓ) : ℕ := ∑ i : Fin ℓ, min (cls c i).card t
  let isProper (c : V → Fin ℓ) : Prop := ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v
  obtain ⟨c0, hc0⟩ := exists_proper_coloring G ℓ hℓ S hdeg
  let valid : Finset (V → Fin ℓ) := univ.filter isProper
  have hne : valid.Nonempty := ⟨c0, mem_filter.2 ⟨mem_univ _, hc0⟩⟩
  obtain ⟨c, hc_mem, hc_max⟩ := exists_max_image valid pot hne
  have hc_prop : isProper c := (mem_filter.1 hc_mem).2
  refine ⟨c, hc_prop, fun i0 => ?_⟩
  by_contra hlt
  push Not at hlt
  have hlt_cls : (cls c i0).card < t := hlt
  let smallCols : Finset (Fin ℓ) := univ.filter fun i => (cls c i).card ≤ t
  let Small : Finset V := smallCols.biUnion (cls c)
  have hSmall_lt : Small.card < ℓ * t := by
    calc Small.card
        ≤ ∑ i ∈ smallCols, (cls c i).card := card_biUnion_le
      _ < ∑ _i ∈ smallCols, t := by
          apply sum_lt_sum
          · intro i hi; exact (mem_filter.1 hi).2
          · exact ⟨i0, mem_filter.2 ⟨mem_univ _, hlt_cls.le⟩, hlt_cls⟩
      _ = smallCols.card * t := by rw [sum_const, smul_eq_mul]
      _ ≤ ℓ * t := by
          have : smallCols.card ≤ ℓ := by
            calc smallCols.card ≤ (univ : Finset (Fin ℓ)).card := card_le_card (subset_univ _)
              _ = ℓ := by simp
          exact Nat.mul_le_mul_right t this
  let Nbrs : Finset V := (cls c i0).biUnion fun v => G.neighborFinset v ∩ S
  have hNbrs_le : Nbrs.card ≤ ℓ * t := by
    calc Nbrs.card
        ≤ ∑ v ∈ cls c i0, (G.neighborFinset v ∩ S).card := card_biUnion_le
      _ ≤ ∑ _v ∈ cls c i0, ℓ := sum_le_sum fun v hv =>
          (hdeg v (mem_filter.1 hv).1).le
      _ = (cls c i0).card * ℓ := by rw [sum_const, smul_eq_mul]
      _ ≤ t * ℓ := Nat.mul_le_mul_right ℓ hlt_cls.le
      _ = ℓ * t := Nat.mul_comm _ _
  have hunion_lt : (Small ∪ Nbrs).card < S.card := by
    have h2t : 2 * (ℓ * t) ≤ S.card := by
      have hdiv : (2 * ℓ) * t ≤ S.card := Nat.mul_div_le S.card (2 * ℓ)
      linarith [Nat.mul_assoc 2 ℓ t]
    have : (Small ∪ Nbrs).card ≤ Small.card + Nbrs.card := card_union_le _ _
    omega
  obtain ⟨w, hwS, hw_not⟩ : ∃ w ∈ S, w ∉ Small ∪ Nbrs := by
    by_contra hall
    push Not at hall
    have : S ⊆ Small ∪ Nbrs := fun x hx => hall x hx
    exact absurd (card_le_card this) (not_le_of_gt hunion_lt)
  have hw_not_Small : w ∉ Small := fun h => hw_not (mem_union_left _ h)
  have hw_not_Nbrs : w ∉ Nbrs := fun h => hw_not (mem_union_right _ h)
  let j : Fin ℓ := c w
  have hj_gt : t < (cls c j).card := by
    by_contra hjle
    push Not at hjle
    apply hw_not_Small
    exact mem_biUnion.2 ⟨j, mem_filter.2 ⟨mem_univ _, hjle⟩, mem_filter.2 ⟨hwS, rfl⟩⟩
  have hji0 : j ≠ i0 := fun heq => by rw [heq] at hj_gt; omega
  let c' : V → Fin ℓ := Function.update c w i0
  have hc'_prop : isProper c' := by
    intro u hu v hv huv
    by_cases huw : u = w
    · subst huw
      by_cases hvw : v = u
      · subst hvw; exact absurd huv (G.loopless.irrefl _)
      · simp only [c', Function.update_self, Function.update_of_ne hvw]
        intro heq
        apply hw_not_Nbrs
        exact mem_biUnion.2 ⟨v, mem_filter.2 ⟨hv, heq.symm⟩,
          mem_inter.2 ⟨(G.mem_neighborFinset v u).2 huv.symm, hu⟩⟩
    · by_cases hvw : v = w
      · subst hvw
        simp only [c', Function.update_self, Function.update_of_ne huw]
        intro heq
        apply hw_not_Nbrs
        exact mem_biUnion.2 ⟨u, mem_filter.2 ⟨hu, heq⟩,
          mem_inter.2 ⟨(G.mem_neighborFinset u v).2 huv, hv⟩⟩
      · simp only [c', Function.update_of_ne huw, Function.update_of_ne hvw]
        exact hc_prop u hu v hv huv
  have hcls_i0 : (cls c' i0).card = (cls c i0).card + 1 := by
    have heq : cls c' i0 = insert w (cls c i0) := by
      ext x
      simp only [cls, c', mem_filter, mem_insert]
      by_cases hxw : x = w
      · subst hxw; simp [hwS]
      · simp [hxw]
    have hw_not_i0 : w ∉ cls c i0 := fun h => hji0 (mem_filter.1 h).2
    rw [heq, card_insert_of_notMem hw_not_i0]
  have hcls_j : (cls c' j).card = (cls c j).card - 1 := by
    have heq : cls c' j = (cls c j).erase w := by
      ext x
      simp only [cls, c', mem_filter, mem_erase]
      by_cases hxw : x = w
      · subst hxw; simp [hji0.symm]
      · simp [hxw]
    have hw_in_j : w ∈ cls c j := mem_filter.2 ⟨hwS, rfl⟩
    rw [heq, card_erase_of_mem hw_in_j]
  have hcls_other : ∀ i : Fin ℓ, i ≠ i0 → i ≠ j → cls c' i = cls c i := by
    intro i hi1 hi2
    ext x
    simp only [cls, c', mem_filter]
    by_cases hxw : x = w
    · subst hxw; simp [hi1.symm, show c x ≠ i from fun h => hi2 h.symm]
    · simp [Function.update_of_ne hxw]
  have hpot_gt : pot c < pot c' := by
    have hsum_eq : ∀ f : Fin ℓ → ℕ,
        ∑ i : Fin ℓ, f i = f i0 + f j + ∑ i ∈ (univ.erase i0).erase j, f i := by
      intro f
      have h1 : ∑ i : Fin ℓ, f i = f i0 + ∑ i ∈ univ.erase i0, f i :=
        (add_sum_erase _ _ (mem_univ i0)).symm
      have hjmem : j ∈ univ.erase i0 := mem_erase.2 ⟨hji0, mem_univ j⟩
      have h2 : ∑ i ∈ univ.erase i0, f i = f j + ∑ i ∈ (univ.erase i0).erase j, f i :=
        (add_sum_erase _ _ hjmem).symm
      omega
    change ∑ i : Fin ℓ, min (cls c i).card t < ∑ i : Fin ℓ, min (cls c' i).card t
    rw [hsum_eq (fun i => min (cls c i).card t), hsum_eq (fun i => min (cls c' i).card t)]
    have hrest : ∑ i ∈ (univ.erase i0).erase j, min (cls c' i).card t =
        ∑ i ∈ (univ.erase i0).erase j, min (cls c i).card t := by
      refine sum_congr rfl fun i hi => ?_
      have hij : i ≠ j := (mem_erase.1 hi).1
      have hii0 : i ≠ i0 := (mem_erase.1 (mem_erase.1 hi).2).1
      rw [hcls_other i hii0 hij]
    rw [hrest, hcls_i0, hcls_j]
    have hmin_i0 : min (cls c i0).card t < min ((cls c i0).card + 1) t := by omega
    have hmin_j : min ((cls c j).card - 1) t = t := by omega
    have hmin_j0 : min (cls c j).card t = t := by omega
    omega
  have := hc_max c' (mem_filter.2 ⟨mem_univ _, hc'_prop⟩)
  omega

/-- Vertices reachable from `v` by a walk of length `≤ r` in `G`. -/
noncomputable def distBall {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (r : ℕ) : Finset V :=
  univ.filter fun u => ∃ w : G.Walk v u, w.length ≤ r

lemma mem_distBall_self {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (r : ℕ) : v ∈ distBall G v r :=
  mem_filter.2 ⟨mem_univ _, Walk.nil, Nat.zero_le r⟩

lemma distBall_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {x : ℕ} (hdeg : ∀ v : V, (G.neighborFinset v).card ≤ x)
    (v : V) : ∀ r : ℕ, (distBall G v r).card ≤ (x + 1) ^ r
  | 0 => by
    have hsub : distBall G v 0 ⊆ {v} := by
      intro u hu
      obtain ⟨w, hw⟩ := (mem_filter.1 hu).2
      cases w with
      | nil => exact mem_singleton_self v
      | cons _ _ => simp at hw
    exact (card_le_card hsub).trans (by simp)
  | r + 1 => by
    have hsub : distBall G v (r + 1) ⊆
        distBall G v r ∪ (distBall G v r).biUnion (fun u => G.neighborFinset u) := by
      intro z hz
      obtain ⟨w, hw⟩ := (mem_filter.1 hz).2
      by_cases hle : w.length ≤ r
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, w, hle⟩)
      · have heq : w.length = r + 1 := by omega
        cases hr : w.reverse with
        | nil =>
          have hlen := congrArg Walk.length hr
          rw [Walk.length_reverse, Walk.length_nil] at hlen
          omega
        | @cons a b c hab q =>
          have hqlen : q.length = r := by
            have hlen := congrArg Walk.length hr
            rw [Walk.length_reverse, Walk.length_cons] at hlen
            omega
          have hb_mem : b ∈ distBall G v r :=
            mem_filter.2 ⟨mem_univ _, q.reverse, by simp [hqlen]⟩
          exact mem_union_right _
            (mem_biUnion.2 ⟨b, hb_mem, (G.mem_neighborFinset b z).2 hab.symm⟩)
    calc (distBall G v (r + 1)).card
        ≤ (distBall G v r ∪ (distBall G v r).biUnion (fun u => G.neighborFinset u)).card :=
          card_le_card hsub
      _ ≤ (distBall G v r).card +
            ((distBall G v r).biUnion (fun u => G.neighborFinset u)).card := card_union_le _ _
      _ ≤ (distBall G v r).card + ∑ u ∈ distBall G v r, (G.neighborFinset u).card :=
          Nat.add_le_add_left card_biUnion_le _
      _ ≤ (distBall G v r).card + ∑ _u ∈ distBall G v r, x :=
          Nat.add_le_add_left (sum_le_sum fun u _ => hdeg u) _
      _ = (distBall G v r).card * (x + 1) := by
          rw [sum_const, smul_eq_mul]; ring
      _ ≤ (x + 1) ^ r * (x + 1) :=
          Nat.mul_le_mul_right _ (distBall_card_le G hdeg v r)
      _ = (x + 1) ^ (r + 1) := by rw [pow_succ]

end ColoringAndBalls

/-! ### Section 3: Distance Separation under New Piece Additions -/

lemma walk_first_new_edge {V : Type*} {G₀ G : SimpleGraph V} {oldV : Set V}
    (hclosed : ∀ a b, G₀.Adj a b → a ∈ oldV → b ∈ oldV)
    {a b : V} (w : G.Walk a b) (ha : a ∈ oldV)
    (hnew : ¬ ∀ e ∈ w.edges, e ∈ G₀.edgeSet) :
    ∃ (x y : V) (w₁ : G₀.Walk a x) (w₂ : G.Walk y b),
      x ∈ oldV ∧ G.Adj x y ∧ ¬ G₀.Adj x y ∧ w.length = w₁.length + 1 + w₂.length := by
  induction w with
  | nil => exfalso; exact hnew (by simp)
  | @cons a b c hab q ih =>
    by_cases h0 : G₀.Adj a b
    · have hqnew : ¬ ∀ e ∈ q.edges, e ∈ G₀.edgeSet := by
        intro hq
        apply hnew
        intro e he
        rcases List.mem_cons.1 he with rfl | he'
        · exact h0
        · exact hq e he'
      obtain ⟨x, y, w₁, w₂, hx, hxy, hxy0, hlen⟩ := ih (hclosed a b h0 ha) hqnew
      exact ⟨x, y, Walk.cons h0 w₁, w₂, hx, hxy, hxy0, by simp [hlen]; omega⟩
    · exact ⟨a, b, Walk.nil, q, ha, hab, h0, by simp; omega⟩

lemma walk_lift_of_edges_mem {V : Type*} {G₀ G : SimpleGraph V}
    {a b : V} (w : G.Walk a b) (h : ∀ e ∈ w.edges, e ∈ G₀.edgeSet) :
    ∃ w₀ : G₀.Walk a b, w₀.length = w.length := by
  induction w with
  | nil => exact ⟨Walk.nil, rfl⟩
  | @cons a b c hab q ih =>
    have h0 : G₀.Adj a b := h s(a, b) (List.mem_cons_self ..)
    obtain ⟨q₀, hqlen⟩ := ih fun e he => h e (List.mem_cons_of_mem _ he)
    exact ⟨Walk.cons h0 q₀, by simp [hqlen]⟩

lemma child_dist_gt {V : Type*} [DecidableEq V]
    {G₀ G : SimpleGraph V} {oldV : Set V} {S touched C : Finset V} {k j : ℕ}
    (hclosed : ∀ a b, G₀.Adj a b → a ∈ oldV → b ∈ oldV)
    (hnew_exit : ∀ a b, G.Adj a b → ¬ G₀.Adj a b → a ∈ oldV → a ∈ touched ∧ b ∉ oldV)
    (htouched_sub : touched ⊆ S) (hdisj : Disjoint touched C)
    (hC_sub : C ⊆ S) (hC_old : ∀ v ∈ C, v ∈ oldV)
    (hdist_S : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ w : G₀.Walk u v, D_dist k j < w.length)
    (hdist_C : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → ∀ w : G₀.Walk u v, K_param k < w.length) :
    ∀ u ∈ C, ∀ v ∈ C, u ≠ v → ∀ w : G.Walk u v, D_dist k (j + 1) < w.length := by
  intro u hu v hv huv w
  by_cases hall : ∀ e ∈ w.edges, e ∈ G₀.edgeSet
  · obtain ⟨w₀, hlen⟩ := walk_lift_of_edges_mem w hall
    have hgt : K_param k < w₀.length := hdist_C u hu v hv huv w₀
    exact lt_of_le_of_lt (D_dist_le_K k (j + 1)) (hlen ▸ hgt)
  · obtain ⟨x₁, y₁, w₁, w_rest, hx₁_old, hxy₁, hxy₁0, hlen₁⟩ :=
      walk_first_new_edge hclosed w (hC_old u hu) hall
    have ⟨hx₁_t, hy₁_not⟩ := hnew_exit x₁ y₁ hxy₁ hxy₁0 hx₁_old
    have hrev_new : ¬ ∀ e ∈ w_rest.reverse.edges, e ∈ G₀.edgeSet := by
      intro hrev
      obtain ⟨w₀, _⟩ := walk_lift_of_edges_mem w_rest.reverse hrev
      have hstay : ∀ {p q : V} (r : G₀.Walk p q), p ∈ oldV → q ∈ oldV := by
        intro p q r hp
        induction r with
        | nil => exact hp
        | cons hpq r' ih => exact ih (hclosed _ _ hpq hp)
      exact hy₁_not (hstay w₀ (hC_old v hv))
    obtain ⟨x₂, y₂, w₂, w_mid, hx₂_old, hxy₂, hxy₂0, hlen₂⟩ :=
      walk_first_new_edge hclosed w_rest.reverse (hC_old v hv) hrev_new
    have ⟨hx₂_t, _⟩ := hnew_exit x₂ y₂ hxy₂ hxy₂0 hx₂_old
    have hux₁ : u ≠ x₁ := fun h => disjoint_left.1 hdisj hx₁_t (h ▸ hu)
    have hvx₂ : v ≠ x₂ := fun h => disjoint_left.1 hdisj hx₂_t (h ▸ hv)
    have h1 : D_dist k j < w₁.length := hdist_S u (hC_sub hu) x₁ (htouched_sub hx₁_t) hux₁ w₁
    have h2 : D_dist k j < w₂.length := hdist_S v (hC_sub hv) x₂ (htouched_sub hx₂_t) hvx₂ w₂
    have hstep := D_dist_step_lt k j
    have hrev_len : w_rest.reverse.length = w_rest.length := Walk.length_reverse w_rest
    omega

/-! ### Section 4A: Subgraph Transport and Proposition 5.1 Base Case (`k = 1`) -/

/-- `LocallySparse` is preserved under taking induced subgraphs via `comap f`. -/
lemma locallySparse_comap {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {a : ℕ} {σ : ℝ} (hloc : LocallySparse G a σ) (f : W ↪ V) :
    LocallySparse (G.comap f) a σ := by
  intro U hU1 hUa
  let U₀ : Finset V := U.map f
  have hcard : U₀.card = U.card := card_map f
  have h1 := hloc U₀ (hcard ▸ hU1) (hcard ▸ hUa)
  have hedge : inducedEdgeCount (G.comap f) U ≤ inducedEdgeCount G U₀ := by
    unfold inducedEdgeCount
    have hsub : Sym2.map f '' inducedEdgeSet (G.comap f) U ⊆ inducedEdgeSet G U₀ := by
      rintro _ ⟨s, ⟨hsG, hsU⟩, rfl⟩
      induction s using Sym2.ind with
      | _ u v =>
        refine ⟨hsG, fun z hz => ?_⟩
        change z ∈ s(f u, f v) at hz
        rw [Sym2.mem_iff] at hz
        simp only [U₀, mem_map]
        rcases hz with rfl | rfl
        · exact ⟨u, hsU _ (Sym2.mem_mk_left _ _), rfl⟩
        · exact ⟨v, hsU _ (Sym2.mem_mk_right _ _), rfl⟩
    calc (inducedEdgeSet (G.comap f) U).ncard
        = (Sym2.map f '' inducedEdgeSet (G.comap f) U).ncard :=
          (Set.ncard_image_of_injective _ (Sym2.map.injective f.injective)).symm
      _ ≤ (inducedEdgeSet G U₀).ncard :=
          Set.ncard_le_ncard hsub (inducedEdgeSet_finite G U₀)
  calc (inducedEdgeCount (G.comap f) U : ℝ)
      ≤ (inducedEdgeCount G U₀ : ℝ) := by exact_mod_cast hedge
    _ ≤ (1 + σ) * (U₀.card : ℝ) - 1 := h1
    _ = (1 + σ) * (U.card : ℝ) - 1 := by simp [hcard]

/-- `PathCoverSparse` is preserved under taking induced subgraphs via `comap f`. -/
lemma pathCoverSparse_comap {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {τ C : ℝ} (hpc : PathCoverSparse G τ C) (f : W ↪ V) :
    PathCoverSparse (G.comap f) τ C := by
  intro U p ⟨L, hlen, hpw, hcov⟩
  let φ : G.comap f →g G := ⟨f, fun h => h⟩
  let liftPath (P : GPath (G.comap f)) : GPath G :=
    ⟨f P.u, f P.v, P.walk.map φ,
      Walk.IsPath.mk' (by rw [Walk.support_map]; exact P.isPath.support_nodup.map f.injective)⟩
  have hverts : ∀ P : GPath (G.comap f), (liftPath P).verts = P.verts.map f := by
    intro P; ext v
    simp only [liftPath, GPath.verts, Walk.support_map, List.mem_toFinset, List.mem_map, mem_map]
    rfl
  have hcov' : HasPathCover G (U.map f) p := by
    refine ⟨L.map liftPath, by simpa using hlen, ?_, ?_⟩
    · exact hpw.map (f := liftPath) fun P Q hdisj => by
        rw [hverts P, hverts Q, Finset.disjoint_left]
        intro x hx1 hx2
        rcases mem_map.1 hx1 with ⟨a, ha, rfl⟩
        rcases mem_map.1 hx2 with ⟨b, hb, hab⟩
        exact Finset.disjoint_left.1 hdisj ha (f.injective hab ▸ hb)
    · rw [← hcov]
      clear hlen hpw hcov
      induction L with
      | nil => simp
      | cons P Ps ih => simp only [List.map_cons, List.foldr_cons, hverts P, map_union, ih]
  have h1 := hpc (U.map f) p hcov'
  have hedge : inducedEdgeCount (G.comap f) U ≤ inducedEdgeCount G (U.map f) := by
    unfold inducedEdgeCount
    have hsub : Sym2.map f '' inducedEdgeSet (G.comap f) U ⊆ inducedEdgeSet G (U.map f) := by
      rintro _ ⟨s, ⟨hsG, hsU⟩, rfl⟩
      induction s using Sym2.ind with
      | _ u v =>
        refine ⟨hsG, fun z hz => ?_⟩
        change z ∈ s(f u, f v) at hz
        rw [Sym2.mem_iff] at hz
        simp only [mem_map]
        rcases hz with rfl | rfl
        · exact ⟨u, hsU _ (Sym2.mem_mk_left _ _), rfl⟩
        · exact ⟨v, hsU _ (Sym2.mem_mk_right _ _), rfl⟩
    calc (inducedEdgeSet (G.comap f) U).ncard
        = (Sym2.map f '' inducedEdgeSet (G.comap f) U).ncard :=
          (Set.ncard_image_of_injective _ (Sym2.map.injective f.injective)).symm
      _ ≤ (inducedEdgeSet G (U.map f)).ncard :=
          Set.ncard_le_ncard hsub (inducedEdgeSet_finite G (U.map f))
  calc (inducedEdgeCount (G.comap f) U : ℝ)
      ≤ (inducedEdgeCount G (U.map f) : ℝ) := by exact_mod_cast hedge
    _ ≤ (1 + τ) * ((U.map f).card : ℝ) + C * (p : ℝ) := h1
    _ = (1 + τ) * (U.card : ℝ) + C * (p : ℝ) := by simp [card_map]

/-- Delete surplus right vertices from a bipartite graph `(A, B)` to obtain exact right-side
size `M`, preserving right degrees, max degree, `LocallySparse`, and `PathCoverSparse`. -/
lemma restrict_surplus_right' {n M R k degMax a : ℕ} {σ τ C : ℝ}
    {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
    (hdisj : Disjoint A B) (hcov : A ∪ B = univ)
    (hA_ind : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hB_ind : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hBM : M ≤ B.card) (hAR : A.card ≤ M / R)
    (hright : ∀ b ∈ B, (G.neighborFinset b).card = k)
    (hdeg : ∀ v : Fin n, (G.neighborFinset v).card ≤ degMax)
    (hloc : LocallySparse G a σ) (hpc : PathCoverSparse G τ C) :
    ∃ (n' : ℕ) (G' : SimpleGraph (Fin n')) (A' B' : Finset (Fin n')),
      Disjoint A' B' ∧
      A' ∪ B' = univ ∧
      (∀ u ∈ A', ∀ v ∈ A', ¬ G'.Adj u v) ∧
      (∀ u ∈ B', ∀ v ∈ B', ¬ G'.Adj u v) ∧
      B'.card = M ∧
      A'.card ≤ M / R ∧
      (∀ b ∈ B', (G'.neighborFinset b).card = k) ∧
      (∀ v : Fin n', (G'.neighborFinset v).card ≤ degMax) ∧
      LocallySparse G' a σ ∧
      PathCoverSparse G' τ C := by
  obtain ⟨B₀, hB₀_sub, hB₀_card⟩ := exists_subset_card_eq hBM
  let U : Finset (Fin n) := A ∪ B₀
  let e : U ≃ Fin U.card := Fintype.equivFinOfCardEq (Fintype.card_coe U)
  let f : Fin U.card ↪ Fin n := ⟨fun i => (e.symm i).1, fun i j hij =>
    e.symm.injective (Subtype.ext hij)⟩
  have hf_e : ∀ x : U, f (e x) = x.1 := fun x => congrArg Subtype.val (e.symm_apply_apply x)
  let G' : SimpleGraph (Fin U.card) := G.comap f
  let A' : Finset (Fin U.card) := univ.filter fun i => f i ∈ A
  let B' : Finset (Fin U.card) := univ.filter fun i => f i ∈ B₀
  refine ⟨U.card, G', A', B', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro i hiA hiB
    exact Finset.disjoint_left.1 hdisj (mem_filter.1 hiA).2 (hB₀_sub (mem_filter.1 hiB).2)
  · ext i
    simp only [A', B', mem_union, mem_filter, mem_univ, true_and, iff_true]
    exact mem_union.1 (e.symm i).2
  · intro u hu v hv huv
    exact hA_ind (f u) (mem_filter.1 hu).2 (f v) (mem_filter.1 hv).2 huv
  · intro u hu v hv huv
    exact hB_ind (f u) (hB₀_sub (mem_filter.1 hu).2) (f v) (hB₀_sub (mem_filter.1 hv).2) huv
  · have hmap : B'.map f = B₀ := by
      ext v; simp only [B', mem_map, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hv; exact ⟨e ⟨v, mem_union_right A hv⟩, by rw [hf_e]; exact hv, hf_e _⟩
    calc B'.card = (B'.map f).card := (card_map f).symm
      _ = B₀.card := by rw [hmap]
      _ = M := hB₀_card
  · have hmap : A'.map f = A := by
      ext v; simp only [A', mem_map, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hv; exact ⟨e ⟨v, mem_union_left B₀ hv⟩, by rw [hf_e]; exact hv, hf_e _⟩
    calc A'.card = (A'.map f).card := (card_map f).symm
      _ = A.card := by rw [hmap]
      _ ≤ M / R := hAR
  · intro b hb
    have hbB : f b ∈ B := hB₀_sub (mem_filter.1 hb).2
    have hmap : (G'.neighborFinset b).map f = G.neighborFinset (f b) := by
      ext v; simp only [mem_map, mem_neighborFinset]
      constructor
      · rintro ⟨j, hbj, rfl⟩; exact hbj
      · intro hbv
        have hvU_all : v ∈ A ∪ B := by rw [hcov]; exact mem_univ v
        have hvA : v ∈ A := by
          rcases mem_union.1 hvU_all with hvA | hvB
          · exact hvA
          · exact absurd hbv (hB_ind (f b) hbB v hvB)
        exact ⟨e ⟨v, mem_union_left B₀ hvA⟩, by change G.Adj (f b) (f (e _)); rw [hf_e]; exact hbv, hf_e _⟩
    calc (G'.neighborFinset b).card = ((G'.neighborFinset b).map f).card := (card_map f).symm
      _ = (G.neighborFinset (f b)).card := by rw [hmap]
      _ = k := hright (f b) hbB
  · intro v
    have hsub : (G'.neighborFinset v).map f ⊆ G.neighborFinset (f v) := by
      intro w hw; rcases mem_map.1 hw with ⟨j, hj, rfl⟩
      exact (G.mem_neighborFinset _ _).2 ((G'.mem_neighborFinset _ _).1 hj)
    calc (G'.neighborFinset v).card = ((G'.neighborFinset v).map f).card := (card_map f).symm
      _ ≤ (G.neighborFinset (f v)).card := card_le_card hsub
      _ ≤ degMax := hdeg (f v)
  · exact locallySparse_comap hloc f
  · exact pathCoverSparse_comap hpc f

/-- Base case (`k = 1`) of Proposition 5.1: disjoint union of stars. -/
theorem prop_5_1_base {D R X M : ℕ}
    (hD : 32 ≤ D) (hR : 2 ≤ R) (hX : max 500 (8 * R) ≤ X)
    (hM : fastGrow 0 X ≤ M) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)),
      Disjoint A B ∧
      A ∪ B = univ ∧
      (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) ∧
      (∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v) ∧
      B.card = M ∧
      A.card ≤ M / R ∧
      (∀ b ∈ B, (G.neighborFinset b).card = 1) ∧
      (∀ v : Fin n, (G.neighborFinset v).card ≤ fastGrow 0 X) ∧
      LocallySparse G (M / fastGrow 0 X) (η_param D 1) ∧
      PathCoverSparse G (τ_param D 1) (C_param 1) := by
  let q : ℕ := (M + (2 * R - 1)) / (2 * R)
  have hM_ge_2R : 2 * R ≤ M := by
    have : X ≤ fastGrow 0 X := le_fastGrow 0 X
    omega
  have hq_pos : 0 < q := Nat.div_pos (by omega) (by omega)
  have hq_le : q ≤ M / R := by
    have h1 : 2 * R * q ≤ M + (2 * R - 1) := Nat.mul_div_le _ _
    have h2 : q * R ≤ M := by
      have : 2 * (q * R) = 2 * R * q := by ring
      omega
    exact (Nat.le_div_iff_mul_le (by omega : 0 < R)).2 h2
  let G : SimpleGraph (Fin (q + M)) := {
    Adj := fun u v =>
      (u.val < q ∧ q ≤ v.val ∧ (v.val - q) % q = u.val) ∨
      (v.val < q ∧ q ≤ u.val ∧ (u.val - q) % q = v.val)
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun u h => by rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega⟩
  }
  let A : Finset (Fin (q + M)) := univ.filter fun u => u.val < q
  let B : Finset (Fin (q + M)) := univ.filter fun u => q ≤ u.val
  have hstar_sparse : ∀ W : Finset (Fin (q + M)), 1 ≤ W.card →
      inducedEdgeCount G W ≤ W.card - 1 := by
    intro W hW
    by_cases hA_ne : (W ∩ A).Nonempty
    · have hcov : inducedEdgeSet G W ⊆
          (fun b : Fin (q + M) => s((⟨(b.val - q) % q,
            lt_trans (Nat.mod_lt _ hq_pos) (by omega)⟩ : Fin (q + M)), b)) ''
            ((W ∩ B : Finset (Fin (q + M))) : Set (Fin (q + M))) := by
        intro e he; rcases he with ⟨heG, heW⟩
        induction e using Sym2.ind with
        | _ u v =>
          rcases heG with ⟨hu, hv, hmod⟩ | ⟨hv, hu, hmod⟩
          · refine ⟨v, Finset.mem_coe.2 (mem_inter.2 ⟨heW v (Sym2.mem_mk_right _ _),
              mem_filter.2 ⟨mem_univ _, hv⟩⟩), ?_⟩
            exact congrArg (fun x => s(x, v)) (Fin.ext hmod)
          · refine ⟨u, Finset.mem_coe.2 (mem_inter.2 ⟨heW u (Sym2.mem_mk_left _ _),
              mem_filter.2 ⟨mem_univ _, hu⟩⟩), ?_⟩
            rw [Sym2.eq_swap]; exact congrArg (fun x => s(x, u)) (Fin.ext hmod)
      have hcard_le : inducedEdgeCount G W ≤ (W ∩ B).card := by
        unfold inducedEdgeCount
        calc (inducedEdgeSet G W).ncard
            ≤ _ := Set.ncard_le_ncard hcov ((W ∩ B).finite_toSet.image _)
          _ ≤ ((W ∩ B : Finset (Fin (q + M))) : Set (Fin (q + M))).ncard :=
              Set.ncard_image_le (W ∩ B).finite_toSet
          _ = (W ∩ B).card := Set.ncard_coe_finset _
      have hpart : (W ∩ A).card + (W ∩ B).card = W.card := by
        rw [← card_union_of_disjoint]
        · congr 1; ext u; simp only [mem_union, mem_inter, A, B, mem_filter, mem_univ, true_and]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; by_cases hu : u.val < q; exact Or.inl ⟨h, hu⟩; exact Or.inr ⟨h, by omega⟩
        · rw [Finset.disjoint_left]; intro u h1 h2
          simp only [mem_inter, A, B, mem_filter, mem_univ, true_and] at h1 h2; omega
      have hA_pos : 1 ≤ (W ∩ A).card := hA_ne.card_pos
      omega
    · have hempty : inducedEdgeSet G W = ∅ := by
        ext e; simp only [Set.mem_empty_iff_false, iff_false]
        intro ⟨heG, heW⟩
        induction e using Sym2.ind with
        | _ u v =>
          rcases heG with ⟨hu, _, _⟩ | ⟨hv, _, _⟩
          · exact hA_ne ⟨u, mem_inter.2 ⟨heW u (Sym2.mem_mk_left _ _),
              mem_filter.2 ⟨mem_univ _, hu⟩⟩⟩
          · exact hA_ne ⟨v, mem_inter.2 ⟨heW v (Sym2.mem_mk_right _ _),
              mem_filter.2 ⟨mem_univ _, hv⟩⟩⟩
      simp [inducedEdgeCount, hempty]
  refine ⟨q + M, G, A, B, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]; intro u h1 h2
    simp only [A, B, mem_filter, mem_univ, true_and] at h1 h2; omega
  · ext u; simp [A, B]; omega
  · intro u hu v hv huv
    simp only [A, mem_filter, mem_univ, true_and] at hu hv
    rcases huv with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> omega
  · intro u hu v hv huv
    simp only [B, mem_filter, mem_univ, true_and] at hu hv
    rcases huv with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> omega
  · let f : Fin M ↪ Fin (q + M) := ⟨fun j => ⟨q + j.val, by omega⟩,
      fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hmap : univ.map f = B := by
      ext u; simp only [mem_map, mem_univ, true_and, B, mem_filter, f]
      exact ⟨fun ⟨j, hj⟩ => by have : (f j).val = q + j.val := rfl; rw [← hj, this]; omega, fun hu => ⟨⟨u.val - q, by omega⟩, Fin.ext (by change q + (u.val - q) = u.val; omega)⟩⟩
    rw [← hmap, card_map, card_univ, Fintype.card_fin]
  · let f : Fin q ↪ Fin (q + M) := ⟨fun i => ⟨i.val, by omega⟩,
      fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hmap : univ.map f = A := by
      ext u; simp only [mem_map, mem_univ, true_and, A, mem_filter, f]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ i.isLt, fun hu => ⟨⟨u.val, hu⟩, Fin.ext rfl⟩⟩
    rw [← hmap, card_map, card_univ, Fintype.card_fin]; exact hq_le
  · intro b hb
    simp only [B, mem_filter, mem_univ, true_and] at hb
    let c : Fin (q + M) := ⟨(b.val - q) % q, lt_trans (Nat.mod_lt _ hq_pos) (by omega)⟩
    have hset : G.neighborFinset b = {c} := by
      ext u; simp only [mem_neighborFinset, mem_singleton, G, c]
      constructor
      · rintro (⟨_, hb', _⟩ | ⟨hu, _, hmod⟩)
        · omega
        · exact Fin.ext hmod.symm
      · rintro rfl; exact Or.inr ⟨Nat.mod_lt _ hq_pos, hb, rfl⟩
    have hc : (G.neighborFinset b).card = 1 := by rw [hset, card_singleton]
    convert hc
  · intro v
    by_cases hv : v.val < q
    · have hcard_le : (G.neighborFinset v).card ≤ 2 * R := by
        let S : Finset (Fin M) := univ.filter fun j => j.val % q = v.val
        have hsub : G.neighborFinset v ⊆
            S.image (fun j => (⟨q + j.val, by omega⟩ : Fin (q + M))) := by
          intro u hu; rw [mem_neighborFinset] at hu
          rcases hu with ⟨_, hu_ge, hmod⟩ | ⟨_, hv_ge, _⟩
          · exact mem_image.2 ⟨⟨u.val - q, by omega⟩,
              mem_filter.2 ⟨mem_univ _, hmod⟩, Fin.ext (by dsimp; omega)⟩
          · omega
        have hScard : S.card ≤ 2 * R := by
          let g : Fin (2 * R) → Fin M := fun t => ⟨min (M - 1) (t.val * q + v.val), by omega⟩
          have hsurj : S ⊆ univ.image g := by
            intro j hj
            have hmod : j.val % q = v.val := (mem_filter.1 hj).2
            have ht_lt : j.val / q < 2 * R := by
              have hq_mul : M ≤ (2 * R) * q := by
                dsimp [q]
                have := Nat.div_add_mod (M + (2 * R - 1)) (2 * R)
                have := Nat.mod_lt (M + (2 * R - 1)) (by omega : 0 < 2 * R)
                omega
              by_contra hge; push Not at hge
              have : (2 * R) * q ≤ j.val :=
                (Nat.mul_le_mul_right q hge).trans (Nat.div_mul_le_self _ _)
              omega
            refine mem_image.2 ⟨⟨j.val / q, ht_lt⟩, mem_univ _, Fin.ext ?_⟩
            have heq : j.val / q * q + v.val = j.val := by
              have := Nat.div_add_mod j.val q; rw [mul_comm] at this; omega
            simp only [g, heq]; omega
          calc S.card ≤ (univ.image g).card := card_le_card hsurj
            _ ≤ (univ : Finset (Fin (2 * R))).card := card_image_le
            _ = 2 * R := by simp
        exact (card_le_card hsub).trans (card_image_le.trans hScard)
      have hX_le : X ≤ fastGrow 0 X := le_fastGrow 0 X
      have hc : (G.neighborFinset v).card ≤ fastGrow 0 X := by omega
      convert hc
    · have hv_ge : q ≤ v.val := by omega
      let c : Fin (q + M) := ⟨(v.val - q) % q, lt_trans (Nat.mod_lt _ hq_pos) (by omega)⟩
      have hset : G.neighborFinset v = {c} := by
        ext u; simp only [mem_neighborFinset, mem_singleton, G, c]
        constructor
        · rintro (⟨_, hv', _⟩ | ⟨hu, _, hmod⟩)
          · omega
          · exact Fin.ext hmod.symm
        · rintro rfl; exact Or.inr ⟨Nat.mod_lt _ hq_pos, hv_ge, rfl⟩
      have hc : (G.neighborFinset v).card ≤ fastGrow 0 X := by
        rw [hset, card_singleton]; have : X ≤ fastGrow 0 X := le_fastGrow 0 X; omega
      convert hc
  · intro W hW1 _
    have hs := hstar_sparse W hW1
    have hη : 0 ≤ η_param D 1 := by unfold η_param; positivity
    have hWpos : (1 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hW1
    have hsR : (inducedEdgeCount G W : ℝ) ≤ (W.card : ℝ) - 1 := by
      have : (inducedEdgeCount G W : ℝ) ≤ ((W.card - 1 : ℕ) : ℝ) := by exact_mod_cast hs
      rw [Nat.cast_sub hW1] at this; simpa using this
    nlinarith
  · intro W p _
    by_cases hW0 : W.card = 0
    · have hWe : W = ∅ := card_eq_zero.1 hW0
      subst hWe
      have : inducedEdgeCount G ∅ = 0 := by
        unfold inducedEdgeCount inducedEdgeSet
        have : {e : Sym2 (Fin (q + M)) | e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ (∅ : Finset (Fin (q + M)))} = ∅ := by
          ext e; induction e using Sym2.ind with
          | _ u v => simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]; intro _ h; exact absurd (h u (Sym2.mem_mk_left _ _)) (by simp)
        rw [this, Set.ncard_empty]
      rw [this]; simp only [Nat.cast_zero, card_empty, mul_zero, zero_add]
      have hC : 0 ≤ C_param 1 := (C_param_pos (le_rfl)).le
      positivity
    · have hW1 : 1 ≤ W.card := by omega
      have hs := hstar_sparse W hW1
      have hτ : 0 ≤ τ_param D 1 := by unfold τ_param; positivity
      have hC : 0 ≤ C_param 1 := (C_param_pos (le_rfl)).le
      have hsR : (inducedEdgeCount G W : ℝ) ≤ (W.card : ℝ) := by
        exact_mod_cast (hs.trans (Nat.sub_le _ _))
      nlinarith


/-! ### Section 4B: Iterative Build State and Leaf Attachment Step -/

/-- The bipartite graph output of Proposition 5.1 for parameters `(D, k, R, X, M)`. -/
structure Prop51Graph (D k R X M : ℕ) where
  n : ℕ
  G : SimpleGraph (Fin n)
  A : Finset (Fin n)
  B : Finset (Fin n)
  hdisj : Disjoint A B
  hcov : A ∪ B = univ
  hA_ind : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v
  hB_ind : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v
  hB_card : B.card = M
  hA_card : A.card ≤ M / R
  hright : ∀ b ∈ B, (G.neighborFinset b).card = k
  hdeg : ∀ v : Fin n, (G.neighborFinset v).card ≤ fastGrow (a_param k) X
  hloc : LocallySparse G (M / fastGrow (a_param k) X) (η_param D k)
  hpc : PathCoverSparse G (τ_param D k) (C_param k)

/-- Helper arithmetic bounds from `32 ≤ D` and `2 ^ (D ^ 5) ≤ X`. -/
lemma pow_D5_bounds {D k : ℕ} (hD : 32 ≤ D) (hk : k ≤ D) :
    500 ≤ 2 ^ (D ^ 5) ∧ 32 * D ≤ 2 ^ (D ^ 5) ∧ 8 * D * C_nat k ≤ 2 ^ (D ^ 5) := by
  have hD5_ge : 32 ≤ D ^ 5 := by
    have : 32 ^ 5 ≤ D ^ 5 := Nat.pow_le_pow_left hD 5
    omega
  have h1 : 500 ≤ 2 ^ (D ^ 5) := by
    have : 2 ^ 32 ≤ 2 ^ (D ^ 5) := Nat.pow_le_pow_right (by omega) hD5_ge
    omega
  have h2 : 32 * D ≤ 2 ^ (D ^ 5) := by
    have hD_le : 32 * D ≤ D ^ 5 := by
      have : D ^ 2 ≤ D ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    exact hD_le.trans (le_of_lt Nat.lt_two_pow_self)
  have h3 : 8 * D * C_nat k ≤ 2 ^ (D ^ 5) := by
    have hCk : C_nat k ≤ 4 * D ^ 2 := by
      unfold C_nat
      have hk2 : k ^ 2 ≤ D ^ 2 := Nat.pow_le_pow_left hk 2
      have h3D : 3 * D ≤ 3 * D ^ 2 := by nlinarith
      omega
    have hmul : 8 * D * C_nat k ≤ 32 * D ^ 3 := by nlinarith
    have hD3 : 32 * D ^ 3 ≤ D ^ 5 := by
      have h32 : 32 ≤ D ^ 2 := by nlinarith
      have hmul2 : 32 * D ^ 3 ≤ D ^ 2 * D ^ 3 := Nat.mul_le_mul_right _ h32
      have hpow : D ^ 2 * D ^ 3 = D ^ 5 := by ring
      omega
    exact (hmul.trans hD3).trans (le_of_lt Nat.lt_two_pow_self)
  exact ⟨h1, h2, h3⟩

/-- Extend a graph on `Fin n₁` to `Fin n₂` (`n₁ ≤ n₂`) by adding isolated vertices. -/
def liftGraph {n₁ n₂ : ℕ} (_hle : n₁ ≤ n₂) (G : SimpleGraph (Fin n₁)) : SimpleGraph (Fin n₂) where
  Adj u v := ∃ (hu : u.val < n₁) (hv : v.val < n₁), G.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩
  symm := ⟨fun _ _ ⟨hu, hv, h⟩ => ⟨hv, hu, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_hu, _, h⟩ => G.loopless.irrefl _ h⟩

/-- Embed a subset `S ⊆ Fin m` into `Fin n` (`m ≤ n`) as the prefix `0 .. m - 1`. -/
def embedZ {m n : ℕ} (hle : m ≤ n) (S : Finset (Fin m)) : Finset (Fin n) :=
  S.map (Fin.castLEEmb hle)

lemma mem_embedZ_iff {m n : ℕ} (hle : m ≤ n) (S : Finset (Fin m)) (v : Fin n) :
    v ∈ embedZ hle S ↔ ∃ h : v.val < m, ⟨v.val, h⟩ ∈ S := by
  simp only [embedZ, mem_map, Fin.castLEEmb_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a.isLt, ha⟩
  · rintro ⟨hv, hmem⟩; exact ⟨⟨v.val, hv⟩, hmem, Fin.ext rfl⟩

lemma embedZ_card {m n : ℕ} (hle : m ≤ n) (S : Finset (Fin m)) :
    (embedZ hle S).card = S.card := card_map _

/-- State maintained throughout the `3R`-round inductive construction of Proposition 5.1. -/
structure BuildState (D k R X m : ℕ) where
  n : ℕ
  hm_le : m ≤ n
  s : ℕ
  P : PieceSequence (Fin n) D k s
  hZ_eq : P.Z = embedZ hm_le univ
  hV_cov : ∀ v : Fin n, v ∈ P.Z ∪ univ.biUnion (fun i : Fin s => P.A i ∪ P.B i)
  hright_exact : ∀ i : Fin s, ∀ b ∈ P.B i, (P.H.neighborFinset b).card = k
  x : ℕ
  σ : ℝ
  delCount : ℕ
  totAdded : ℕ
  hx_ge : X ≤ x
  hσ_ge : η_param D (k - 1) ≤ σ
  hσ_le : σ + 2 / (x : ℝ) ≤ η_param D k
  hdeg : ∀ v : Fin n, (P.H.neighborFinset v).card ≤ x
  hloc : LocallySparse P.H (m / x) σ
  hdel : delCount ≤ x
  hB_sum : (∑ i : Fin s, (P.B i).card) + delCount = totAdded
  hA_first : ∀ (h : 0 < s), (P.A ⟨0, h⟩).card ≤ m / X ^ 2
  hA_prev : ∀ (h : 0 < s), 2 * (m / x ^ 2) ≤ (P.A ⟨s - 1, by omega⟩).card

/-- `Extends st₁ st₂ touched` means `st₂` extends `st₁` by appending new pieces whose
matching edges into `{0, ..., st₁.n - 1}` only touch vertices in `touched ⊆ Fin m`. -/
structure Extends {D k R X m : ℕ} (st₁ st₂ : BuildState D k R X m) (touched : Finset (Fin m)) : Prop where
  hle : st₁.n ≤ st₂.n
  hsub : ∀ a b : Fin st₂.n, (liftGraph hle st₁.P.H).Adj a b → st₂.P.H.Adj a b
  hnew_exit : ∀ a b : Fin st₂.n, st₂.P.H.Adj a b → ¬ (liftGraph hle st₁.P.H).Adj a b →
    a.val < st₁.n → (∃ h : a.val < m, ⟨a.val, h⟩ ∈ touched) ∧ st₁.n ≤ b.val
  hmono_x : st₁.x ≤ st₂.x

lemma Extends.refl {D k R X m : ℕ} (st : BuildState D k R X m) : Extends st st ∅ where
  hle := le_rfl
  hsub := fun _a _b ⟨_, _, h⟩ => h
  hnew_exit := fun a b hab hnot _ => absurd ⟨a.isLt, b.isLt, hab⟩ hnot
  hmono_x := le_rfl

lemma Extends.trans {D k R X m : ℕ} {st₁ st₂ st₃ : BuildState D k R X m}
    {T₁ T₂ : Finset (Fin m)} (h₁ : Extends st₁ st₂ T₁) (h₂ : Extends st₂ st₃ T₂) :
    Extends st₁ st₃ (T₁ ∪ T₂) where
  hle := h₁.hle.trans h₂.hle
  hsub := fun a b ⟨ha, hb, hab⟩ =>
    h₂.hsub a b ⟨lt_of_lt_of_le ha h₁.hle, lt_of_lt_of_le hb h₁.hle,
      h₁.hsub ⟨a.val, lt_of_lt_of_le ha h₁.hle⟩ ⟨b.val, lt_of_lt_of_le hb h₁.hle⟩ ⟨ha, hb, hab⟩⟩
  hnew_exit := by
    intro a b hab hnot ha1
    have ha2 : a.val < st₂.n := lt_of_lt_of_le ha1 h₁.hle
    by_cases h2 : (liftGraph h₂.hle st₂.P.H).Adj a b
    · obtain ⟨_, hb2, hab2⟩ := h2
      have hnot1 : ¬ (liftGraph h₁.hle st₁.P.H).Adj ⟨a.val, ha2⟩ ⟨b.val, hb2⟩ := by
        intro ⟨ha', hb', hab1⟩; exact hnot ⟨ha', hb', hab1⟩
      obtain ⟨⟨ham, haT1⟩, hb1⟩ := h₁.hnew_exit ⟨a.val, ha2⟩ ⟨b.val, hb2⟩ hab2 hnot1 ha1
      exact ⟨⟨ham, mem_union_left T₂ haT1⟩, hb1⟩
    · obtain ⟨⟨ham, haT2⟩, hb2⟩ := h₂.hnew_exit a b hab h2 ha2
      exact ⟨⟨ham, mem_union_right T₁ haT2⟩, h₁.hle.trans hb2⟩
  hmono_x := h₁.hmono_x.trans h₂.hmono_x

lemma Extends.mono_touched {D k R X m : ℕ} {st₁ st₂ : BuildState D k R X m}
    {T₁ T₂ : Finset (Fin m)} (h : Extends st₁ st₂ T₁) (hsub : T₁ ⊆ T₂) :
    Extends st₁ st₂ T₂ where
  hle := h.hle
  hsub := h.hsub
  hnew_exit := fun a b hab hnot ha =>
    let ⟨⟨ham, hmem⟩, hb⟩ := h.hnew_exit a b hab hnot ha
    ⟨⟨ham, hsub hmem⟩, hb⟩
  hmono_x := h.hmono_x

/-- Sum of `|A_i|` in a `BuildState` is at most `2 * (m / X^2)`. -/
lemma buildState_sum_A_le {D k R X m : ℕ} (st : BuildState D k R X m) :
    (∑ i : Fin st.s, (st.P.A i).card) ≤ 2 * (m / X ^ 2) := by
  by_cases hs : 0 < st.s
  · have haux : ∀ (r t : ℕ) (ht : t < st.s) (hrt : t + r ≤ st.s),
        ((univ.filter fun j : Fin st.s => t ≤ j.val ∧ j.val < t + r).sum fun j => (st.P.A j).card) +
        (if h : 0 < r then (st.P.A ⟨t + r - 1, by omega⟩).card else 0) ≤
        2 * (st.P.A ⟨t, ht⟩).card := by
      intro r; induction r with
      | zero =>
        intro t ht _
        have hem : (univ.filter fun j : Fin st.s => t ≤ j.val ∧ j.val < t + 0) = ∅ := by
          ext j; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]; omega
        rw [hem, sum_empty]; simp
      | succ r ih =>
        intro t ht hrt
        cases r with
        | zero =>
          have hsing : (univ.filter fun j : Fin st.s => t ≤ j.val ∧ j.val < t + 1) = {⟨t, ht⟩} := by
            ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega
          rw [hsing, sum_singleton]; simp; omega
        | succ r' =>
          have hsplit : (univ.filter fun j : Fin st.s => t ≤ j.val ∧ j.val < t + (r' + 2)) =
              insert ⟨t + r' + 1, by omega⟩
                (univ.filter fun j : Fin st.s => t ≤ j.val ∧ j.val < t + (r' + 1)) := by
            ext j; simp only [mem_insert, mem_filter, mem_univ, true_and, Fin.ext_iff]; omega
          have hnotin : (⟨t + r' + 1, by omega⟩ : Fin st.s) ∉
              (univ.filter fun j : Fin st.s => t ≤ j.val ∧ j.val < t + (r' + 1)) := by
            simp only [mem_filter, mem_univ, true_and]; omega
          rw [hsplit, sum_insert hnotin]
          have hih := ih t ht (by omega)
          simp only [Nat.succ_pos, ↓reduceDIte] at hih ⊢
          have hdec := st.P.hA_dec ⟨t + r', by omega⟩ ⟨t + r' + 1, by omega⟩ (by simp)
          have heq1 : (⟨t + (r' + 1) - 1, by omega⟩ : Fin st.s) = ⟨t + r', by omega⟩ := by ext; dsimp
          have heq2 : (⟨t + (r' + 2) - 1, by omega⟩ : Fin st.s) = ⟨t + r' + 1, by omega⟩ := by ext; dsimp; omega
          rw [heq1] at hih; rw [heq2]; omega
    have h1 := haux st.s 0 hs (by omega)
    have hall : (univ.filter fun j : Fin st.s => 0 ≤ j.val ∧ j.val < 0 + st.s) = univ := by
      ext j; simp only [mem_filter, mem_univ, true_and, iff_true]; exact ⟨Nat.zero_le _, by omega⟩
    rw [hall] at h1
    have hfirst := st.hA_first hs
    omega
  · have hs0 : st.s = 0 := by omega
    have : IsEmpty (Fin st.s) := ⟨fun i => by have := i.isLt; omega⟩
    simp

/-- Total vertex count of `BuildState` is at most `m + 2 * (m / X^2) + st.totAdded`. -/
lemma buildState_n_le {D k R X m : ℕ} (st : BuildState D k R X m) :
    st.n ≤ m + 2 * (m / X ^ 2) + st.totAdded := by
  have hcov : (univ : Finset (Fin st.n)) =
      st.P.Z ∪ univ.biUnion (fun i : Fin st.s => st.P.A i ∪ st.P.B i) := by
    ext v; simp [st.hV_cov v]
  have hcard : st.n ≤ st.P.Z.card + ∑ i : Fin st.s, ((st.P.A i).card + (st.P.B i).card) := by
    calc st.n = (univ : Finset (Fin st.n)).card := by simp
      _ = (st.P.Z ∪ univ.biUnion (fun i : Fin st.s => st.P.A i ∪ st.P.B i)).card := by rw [hcov]
      _ ≤ st.P.Z.card + (univ.biUnion (fun i : Fin st.s => st.P.A i ∪ st.P.B i)).card :=
          card_union_le _ _
      _ ≤ st.P.Z.card + ∑ i : Fin st.s, (st.P.A i ∪ st.P.B i).card :=
          Nat.add_le_add_left card_biUnion_le _
      _ ≤ st.P.Z.card + ∑ i : Fin st.s, ((st.P.A i).card + (st.P.B i).card) :=
          Nat.add_le_add_left (sum_le_sum fun i _ => card_union_le _ _) _
  have hZ : st.P.Z.card = m := by rw [st.hZ_eq, embedZ_card, card_univ, Fintype.card_fin]
  have hsum : ∑ i : Fin st.s, ((st.P.A i).card + (st.P.B i).card) =
      (∑ i : Fin st.s, (st.P.A i).card) + (∑ i : Fin st.s, (st.P.B i).card) := sum_add_distrib
  have hA := buildState_sum_A_le st
  have hB := st.hB_sum
  omega

/-- Initial `BuildState`: an independent set `Z = Fin m` with 0 pieces and `x = X`. -/
noncomputable def initBuildState {D k R X m : ℕ}
    (hD : 32 ≤ D) (hk2 : 2 ≤ k) (hkD : k ≤ D) (hX : max (2 ^ (D ^ 5)) (8 * R) ≤ X) :
    BuildState D k R X m := by
  have ⟨_, h32D, _⟩ := pow_D5_bounds hD hkD
  let P0 : PieceSequence (Fin m) D k 0 := {
    H := ⊥
    Z := embedZ le_rfl univ
    A := fun i => Fin.elim0 i
    B := fun i => Fin.elim0 i
    Z_i := fun i => Fin.elim0 i
    hZ_indep := fun _ _ _ _ h => h
    hZi_sub := fun i => Fin.elim0 i
    hdisj_ZA := fun i => Fin.elim0 i
    hdisj_ZB := fun i => Fin.elim0 i
    hdisj_AB := fun i => Fin.elim0 i
    hdisj_pieces := fun i => Fin.elim0 i
    hA_pos := fun i => Fin.elim0 i
    hA_dec := fun i => Fin.elim0 i
    hedges := fun _ _ h => False.elim h
    hmatch_B := fun i => Fin.elim0 i
    hmatch_Z := fun i => Fin.elim0 i
    hright_deg := fun i => Fin.elim0 i
    hpiece_pcs := fun i => Fin.elim0 i
    hdist := fun i => Fin.elim0 i
    hloc_before := fun i => Fin.elim0 i
  }
  refine {
    n := m
    hm_le := le_rfl
    s := 0
    P := P0
    hZ_eq := rfl
    hV_cov := fun v => mem_union_left _ (by rw [mem_embedZ_iff]; exact ⟨v.isLt, mem_univ _⟩)
    hright_exact := fun i => Fin.elim0 i
    x := X
    σ := η_param D (k - 1)
    delCount := 0
    totAdded := 0
    hx_ge := le_rfl
    hσ_ge := le_rfl
    hσ_le := ?_
    hdeg := fun v => by simp [P0]
    hloc := ?_
    hdel := Nat.zero_le _
    hB_sum := by simp
    hA_first := fun h => absurd h (Nat.lt_irrefl 0)
    hA_prev := fun h => absurd h (Nat.lt_irrefl 0)
  }
  · unfold η_param
    have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
    have hX_pos : (0 : ℝ) < (X : ℝ) := by
      have : 32 * D ≤ X := h32D.trans (le_trans (le_max_left _ _) hX)
      have : 1 ≤ X := by omega
      exact_mod_cast this
    have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hk_cast]
    have h2X : 2 / (X : ℝ) ≤ 1 / (16 * (D : ℝ)) := by
      rw [div_le_div_iff₀ hX_pos (by positivity)]
      have : (32 * D : ℝ) ≤ (X : ℝ) := by
        have : 32 * D ≤ X := h32D.trans (le_trans (le_max_left _ _) hX)
        exact_mod_cast this
      linarith
    have hdiff : ((k : ℝ) - 1) / (16 * (D : ℝ)) + 1 / (16 * (D : ℝ)) = (k : ℝ) / (16 * (D : ℝ)) := by
      field_simp; ring
    linarith
  · intro W hW1 _
    have he0 : inducedEdgeCount (⊥ : SimpleGraph (Fin m)) W = 0 := by
      unfold inducedEdgeCount inducedEdgeSet
      have : {e : Sym2 (Fin m) | e ∈ (⊥ : SimpleGraph (Fin m)).edgeSet ∧ ∀ v ∈ e, v ∈ W} = ∅ := by
        ext e; simp
      rw [this, Set.ncard_empty]
    rw [show P0.H = ⊥ from rfl, he0]
    push_cast
    have hη : 0 ≤ η_param D (k - 1) := by unfold η_param; positivity
    have hWpos : (1 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hW1
    nlinarith

/-- Bump the parameter `x` of a `BuildState` to a larger `x'` without changing the graph. -/
def bumpBuildStateX {D k R X m : ℕ} (st : BuildState D k R X m) {x' : ℕ}
    (hx_pos : 0 < st.x) (hle : st.x ≤ x') :
    BuildState D k R X m where
  n := st.n
  hm_le := st.hm_le
  s := st.s
  P := st.P
  hZ_eq := st.hZ_eq
  hV_cov := st.hV_cov
  hright_exact := st.hright_exact
  x := x'
  σ := st.σ
  delCount := st.delCount
  totAdded := st.totAdded
  hx_ge := st.hx_ge.trans hle
  hσ_ge := st.hσ_ge
  hσ_le := by
    have hx_posR : (0 : ℝ) < (st.x : ℝ) := by exact_mod_cast hx_pos
    have hle_R : (st.x : ℝ) ≤ (x' : ℝ) := by exact_mod_cast hle
    have hdiv : 2 / (x' : ℝ) ≤ 2 / (st.x : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hx_posR hle_R
    linarith [st.hσ_le]
  hdeg := fun v => (st.hdeg v).trans hle
  hloc := fun W hW1 hWle => st.hloc W hW1 (hWle.trans (Nat.div_le_div_left hle hx_pos))
  hdel := st.hdel.trans hle
  hB_sum := st.hB_sum
  hA_first := st.hA_first
  hA_prev := fun h =>
    (Nat.mul_le_mul_left 2 (Nat.div_le_div_left (Nat.pow_le_pow_left hle 2) (by positivity))).trans
      (st.hA_prev h)

/-- Adding isolated vertices via `liftGraph` preserves `PathCoverSparse`. -/
lemma pathCoverSparse_liftGraph {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) {G : SimpleGraph (Fin n₁)}
    {τ C : ℝ} (hτ : 0 ≤ τ) (_hC : 0 ≤ C) (hpc : PathCoverSparse G τ C) :
    PathCoverSparse (liftGraph hle G) τ C := by
  classical
  intro W p ⟨L, hlen, hpw, hcov⟩
  let W₁ : Finset (Fin n₁) := univ.filter fun v => Fin.castLE hle v ∈ W
  have hW1_le : W₁.card ≤ W.card := by
    have hsub : W₁.map (Fin.castLEEmb hle) ⊆ W := by
      intro x hx
      rcases mem_map.1 hx with ⟨v, hv, rfl⟩
      exact (mem_filter.1 hv).2
    simpa [card_map] using card_le_card hsub
  have hEdge : inducedEdgeCount (liftGraph hle G) W ≤ inducedEdgeCount G W₁ := by
    unfold inducedEdgeCount
    let f : Fin n₁ ↪ Fin n₂ := Fin.castLEEmb hle
    have hsub : inducedEdgeSet (liftGraph hle G) W ⊆ Sym2.map f '' inducedEdgeSet G W₁ := by
      intro e ⟨he, hWe⟩
      induction e using Sym2.ind with
      | _ u v =>
        rcases he with ⟨hu, hv, huv⟩
        refine ⟨s(⟨u.val, hu⟩, ⟨v.val, hv⟩), ⟨huv, ?_⟩, ?_⟩
        · intro x hx
          rw [Sym2.mem_iff] at hx
          rcases hx with rfl | rfl
          · exact mem_filter.2 ⟨mem_univ _, hWe u (Sym2.mem_mk_left _ _)⟩
          · exact mem_filter.2 ⟨mem_univ _, hWe v (Sym2.mem_mk_right _ _)⟩
        · change s(f ⟨u.val, hu⟩, f ⟨v.val, hv⟩) = s(u, v)
          simp [f]
    calc (inducedEdgeSet (liftGraph hle G) W).ncard
        ≤ (Sym2.map f '' inducedEdgeSet G W₁).ncard :=
          Set.ncard_le_ncard hsub ((inducedEdgeSet_finite G W₁).image _)
      _ = (inducedEdgeSet G W₁).ncard :=
          Set.ncard_image_of_injective _ (Sym2.map.injective f.injective)
  have hwalk_lt : ∀ {u v : Fin n₂} (w : (liftGraph hle G).Walk u v), u.val < n₁ →
      ∀ x ∈ w.support, x.val < n₁ := by
    intro u v w hu
    induction w with
    | nil => intro x hx; simp only [Walk.support_nil, List.mem_singleton] at hx; exact hx ▸ hu
    | cons hab w' ih =>
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact hu
      · exact ih hab.2.1 x hx'
  have hwalk_down : ∀ {u v : Fin n₂} (w : (liftGraph hle G).Walk u v) (hu : u.val < n₁)
      (hv : v.val < n₁), ∃ w₁ : G.Walk ⟨u.val, hu⟩ ⟨v.val, hv⟩,
        w₁.support.map (Fin.castLE hle) = w.support := by
    intro u v w hu hv
    induction w with
    | nil => exact ⟨Walk.nil, by simp⟩
    | cons hab w' ih =>
      obtain ⟨_, hb, hab'⟩ := hab
      obtain ⟨w₁, hsup⟩ := ih hb hv
      exact ⟨Walk.cons hab' w₁, by
        change List.map (Fin.castLE hle) (⟨_, hu⟩ :: w₁.support) = _ :: w'.support
        simp [hsup]⟩
  let L_in : List (GPath (liftGraph hle G)) := L.filter (fun P => decide (P.u.val < n₁))
  let downPath (P : GPath (liftGraph hle G)) (h : P.u.val < n₁) : GPath G :=
    let hv : P.v.val < n₁ := hwalk_lt P.walk h P.v P.walk.end_mem_support
    let w₁ := Classical.choose (hwalk_down P.walk h hv)
    let hsup := Classical.choose_spec (hwalk_down P.walk h hv)
    ⟨⟨P.u.val, h⟩, ⟨P.v.val, hv⟩, w₁, Walk.IsPath.mk' (by
      have hnd := P.isPath.support_nodup
      rw [← hsup] at hnd
      exact List.Nodup.of_map _ hnd)⟩
  have hdown_verts : ∀ P (h : P.u.val < n₁),
      (downPath P h).verts.map (Fin.castLEEmb hle) = P.verts := by
    intro P h
    have hv : P.v.val < n₁ := hwalk_lt P.walk h P.v P.walk.end_mem_support
    have hsup := Classical.choose_spec (hwalk_down P.walk h hv)
    ext x
    simp only [downPath, GPath.verts, mem_map, List.mem_toFinset, Fin.castLEEmb_apply]
    rw [← List.mem_map, hsup]
  let L₁ : List (GPath G) := L_in.pmap downPath (fun P hP => of_decide_eq_true (List.mem_filter.1 hP).2)
  have hL1_len : L₁.length ≤ p := by
    calc L₁.length = L_in.length := List.length_pmap
      _ ≤ L.length := List.length_filter_le _ _
      _ ≤ p := hlen
  have hL1_pw : L₁.Pairwise (fun P Q => Disjoint P.verts Q.verts) := by
    have hpw_in : L_in.Pairwise (fun P Q => Disjoint P.verts Q.verts) := hpw.filter _
    refine (List.pairwise_pmap _).2 (hpw_in.imp_of_mem fun {P Q} hP hQ hdisj hP' hQ' => ?_)
    rw [Finset.disjoint_left]
    intro x hxP hxQ
    have hxP' : Fin.castLE hle x ∈ P.verts := by
      rw [← hdown_verts P hP']; exact mem_map.2 ⟨x, hxP, rfl⟩
    have hxQ' : Fin.castLE hle x ∈ Q.verts := by
      rw [← hdown_verts Q hQ']; exact mem_map.2 ⟨x, hxQ, rfl⟩
    exact Finset.disjoint_left.1 hdisj hxP' hxQ'
  have hL1_cov : L₁.foldr (fun P acc => P.verts ∪ acc) ∅ = W₁ := by
    have hmem_fold1 : ∀ (xs : List (GPath G)) (x : Fin n₁),
        x ∈ xs.foldr (fun P acc => P.verts ∪ acc) ∅ ↔ ∃ P ∈ xs, x ∈ P.verts := by
      intro xs x; induction xs with | nil => simp | cons P Ps ih => simp [ih]
    have hmem_fold2 : ∀ (xs : List (GPath (liftGraph hle G))) (x : Fin n₂),
        x ∈ xs.foldr (fun P acc => P.verts ∪ acc) ∅ ↔ ∃ P ∈ xs, x ∈ P.verts := by
      intro xs x; induction xs with | nil => simp | cons P Ps ih => simp [ih]
    ext v
    rw [hmem_fold1]
    simp only [W₁, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨Q, hQ, hvQ⟩
      rcases List.mem_pmap.1 hQ with ⟨P, hP_in, rfl⟩
      have hP_lt : P.u.val < n₁ := of_decide_eq_true (List.mem_filter.1 hP_in).2
      have hP_L : P ∈ L := (List.mem_filter.1 hP_in).1
      have hvP : Fin.castLE hle v ∈ P.verts := by
        rw [← hdown_verts P hP_lt]; exact mem_map.2 ⟨v, hvQ, rfl⟩
      rw [← hcov, hmem_fold2]
      exact ⟨P, hP_L, hvP⟩
    · intro hvW
      rw [← hcov, hmem_fold2] at hvW
      rcases hvW with ⟨P, hP_L, hvP⟩
      have hPu_lt : P.u.val < n₁ := by
        by_contra hge
        rcases P with ⟨pu, pv, pw, _⟩
        cases pw with
        | nil =>
          simp only [GPath.verts, Walk.support_nil, List.toFinset_cons, List.toFinset_nil,
            insert_empty_eq, mem_singleton] at hvP
          have : pu.val < n₁ := hvP ▸ v.isLt
          exact hge this
        | cons hab _ => exact absurd hab.1 hge
      have hP_in : P ∈ L_in := List.mem_filter.2 ⟨hP_L, decide_eq_true hPu_lt⟩
      refine ⟨downPath P hPu_lt, List.mem_pmap.2 ⟨P, hP_in, rfl⟩, ?_⟩
      rw [← hdown_verts P hPu_lt, mem_map] at hvP
      rcases hvP with ⟨v', hv', heq⟩
      exact (Fin.castLE_injective hle heq) ▸ hv'
  have h1 := hpc W₁ p ⟨L₁, hL1_len, hL1_pw, hL1_cov⟩
  have hW1_leR : (W₁.card : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hW1_le
  have hEdgeR : (inducedEdgeCount (liftGraph hle G) W : ℝ) ≤ (inducedEdgeCount G W₁ : ℝ) := by
    exact_mod_cast hEdge
  nlinarith

/-- Disjoint union of two `LocallySparse` graphs (plus isolated padding vertices) is `LocallySparse`. -/
lemma locallySparse_disjoint_three {n₁ n₂ pad a : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    (h1 : LocallySparse G₁ a σ) (h2 : LocallySparse G₂ a σ) :
    let G₀ : SimpleGraph (Fin (n₁ + n₂ + pad)) := {
      Adj := fun u v =>
        (∃ (hu : u.val < n₁) (hv : v.val < n₁), G₁.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩) ∨
        (∃ (hu1 : n₁ ≤ u.val) (hu2 : u.val < n₁ + n₂)
           (hv1 : n₁ ≤ v.val) (hv2 : v.val < n₁ + n₂),
           G₂.Adj ⟨u.val - n₁, by omega⟩ ⟨v.val - n₁, by omega⟩)
      symm := ⟨fun _ _ h => by
        rcases h with ⟨hu, hv, h⟩ | ⟨hu1, hu2, hv1, hv2, h⟩
        · exact Or.inl ⟨hv, hu, h.symm⟩
        · exact Or.inr ⟨hv1, hv2, hu1, hu2, h.symm⟩⟩
      loopless := ⟨fun _ h => by
        rcases h with ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩
        · exact G₁.loopless.irrefl _ h
        · exact G₂.loopless.irrefl _ h⟩
    }
    LocallySparse G₀ a σ := by
  classical
  intro G₀ W hW1 hWa
  let W₁ : Finset (Fin n₁) := univ.filter fun v => ⟨v.val, by omega⟩ ∈ W
  let W₂ : Finset (Fin n₂) := univ.filter fun v => ⟨n₁ + v.val, by omega⟩ ∈ W
  let f₁ : Fin n₁ ↪ Fin (n₁ + n₂ + pad) := ⟨fun v => ⟨v.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let f₂ : Fin n₂ ↪ Fin (n₁ + n₂ + pad) := ⟨fun v => ⟨n₁ + v.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hW_disj : Disjoint (W₁.map f₁) (W₂.map f₂) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases mem_map.1 hx1 with ⟨u, _, hu⟩
    rcases mem_map.1 hx2 with ⟨v, _, hv⟩
    have hval := congrArg Fin.val (hu.trans hv.symm)
    change u.val = n₁ + v.val at hval
    have hu_lt := u.isLt
    omega
  have hW_sub : W₁.map f₁ ∪ W₂.map f₂ ⊆ W := by
    intro x hx
    rcases mem_union.1 hx with h | h
    · rcases mem_map.1 h with ⟨u, hu, rfl⟩; exact (mem_filter.1 hu).2
    · rcases mem_map.1 h with ⟨v, hv, rfl⟩; exact (mem_filter.1 hv).2
  have hcard_sum : W₁.card + W₂.card ≤ W.card := by
    have := card_le_card hW_sub
    rw [card_union_of_disjoint hW_disj, card_map, card_map] at this
    exact this
  have hEdge_le : inducedEdgeCount G₀ W ≤ inducedEdgeCount G₁ W₁ + inducedEdgeCount G₂ W₂ := by
    unfold inducedEdgeCount
    let E₁ := Sym2.map f₁ '' inducedEdgeSet G₁ W₁
    let E₂ := Sym2.map f₂ '' inducedEdgeSet G₂ W₂
    have hsub : inducedEdgeSet G₀ W ⊆ E₁ ∪ E₂ := by
      intro e ⟨he, hWe⟩
      induction e using Sym2.ind with
      | _ u v =>
        rcases he with ⟨hu, hv, huv⟩ | ⟨hu1, hu2, hv1, hv2, huv⟩
        · dsimp at hu hv huv
          left
          refine ⟨s(⟨u.val, hu⟩, ⟨v.val, hv⟩), ⟨huv, ?_⟩, ?_⟩
          · intro x hx; rw [Sym2.mem_iff] at hx
            rcases hx with rfl | rfl
            · exact mem_filter.2 ⟨mem_univ _, hWe u (Sym2.mem_mk_left _ _)⟩
            · exact mem_filter.2 ⟨mem_univ _, hWe v (Sym2.mem_mk_right _ _)⟩
          · change s(f₁ ⟨u.val, hu⟩, f₁ ⟨v.val, hv⟩) = s(u, v)
            have hequ : f₁ ⟨u.val, hu⟩ = u := Fin.ext rfl
            have heqv : f₁ ⟨v.val, hv⟩ = v := Fin.ext rfl
            rw [hequ, heqv]
        · dsimp at hu1 hu2 hv1 hv2 huv
          right
          refine ⟨s(⟨u.val - n₁, by omega⟩, ⟨v.val - n₁, by omega⟩), ⟨huv, ?_⟩, ?_⟩
          · intro x hx; rw [Sym2.mem_iff] at hx
            rcases hx with rfl | rfl
            · exact mem_filter.2 ⟨mem_univ _, by
                have heq : (⟨n₁ + (u.val - n₁), by omega⟩ : Fin (n₁ + n₂ + pad)) = u :=
                  Fin.ext (by dsimp; omega)
                rw [heq]; exact hWe u (Sym2.mem_mk_left _ _)⟩
            · exact mem_filter.2 ⟨mem_univ _, by
                have heq : (⟨n₁ + (v.val - n₁), by omega⟩ : Fin (n₁ + n₂ + pad)) = v :=
                  Fin.ext (by dsimp; omega)
                rw [heq]; exact hWe v (Sym2.mem_mk_right _ _)⟩
          · change s(f₂ ⟨u.val - n₁, by omega⟩, f₂ ⟨v.val - n₁, by omega⟩) = s(u, v)
            have hequ : f₂ ⟨u.val - n₁, by omega⟩ = u := Fin.ext (by change n₁ + (u.val - n₁) = u.val; omega)
            have heqv : f₂ ⟨v.val - n₁, by omega⟩ = v := Fin.ext (by change n₁ + (v.val - n₁) = v.val; omega)
            rw [hequ, heqv]
    calc (inducedEdgeSet G₀ W).ncard
        ≤ (E₁ ∪ E₂).ncard := Set.ncard_le_ncard hsub
          (((inducedEdgeSet_finite G₁ W₁).image _).union ((inducedEdgeSet_finite G₂ W₂).image _))
      _ ≤ E₁.ncard + E₂.ncard := Set.ncard_union_le E₁ E₂
      _ = (inducedEdgeSet G₁ W₁).ncard + (inducedEdgeSet G₂ W₂).ncard := by
          rw [Set.ncard_image_of_injective _ (Sym2.map.injective f₁.injective),
              Set.ncard_image_of_injective _ (Sym2.map.injective f₂.injective)]
  have hE1 : (inducedEdgeCount G₁ W₁ : ℝ) ≤ (1 + σ) * (W₁.card : ℝ) - (if W₁.card = 0 then 0 else 1) := by
    by_cases h0 : W₁.card = 0
    · simp only [h0, ↓reduceIte, Nat.cast_zero, mul_zero, sub_zero]
      have hem : W₁ = ∅ := card_eq_zero.1 h0
      have : inducedEdgeCount G₁ W₁ = 0 := by
        rw [hem]; unfold inducedEdgeCount inducedEdgeSet
        have : {e : Sym2 (Fin n₁) | e ∈ G₁.edgeSet ∧ ∀ v ∈ e, v ∈ (∅ : Finset (Fin n₁))} = ∅ := by
          ext e; induction e using Sym2.ind with
          | _ u v => simp; intro _; exact ⟨u, fun h => absurd rfl h⟩
        rw [this, Set.ncard_empty]
      simp [this]
    · simp only [h0, ↓reduceIte]
      exact h1 W₁ (by omega) (by omega)
  have hE2 : (inducedEdgeCount G₂ W₂ : ℝ) ≤ (1 + σ) * (W₂.card : ℝ) - (if W₂.card = 0 then 0 else 1) := by
    by_cases h0 : W₂.card = 0
    · simp only [h0, ↓reduceIte, Nat.cast_zero, mul_zero, sub_zero]
      have hem : W₂ = ∅ := card_eq_zero.1 h0
      have : inducedEdgeCount G₂ W₂ = 0 := by
        rw [hem]; unfold inducedEdgeCount inducedEdgeSet
        have : {e : Sym2 (Fin n₂) | e ∈ G₂.edgeSet ∧ ∀ v ∈ e, v ∈ (∅ : Finset (Fin n₂))} = ∅ := by
          ext e; induction e using Sym2.ind with
          | _ u v => simp; intro _; exact ⟨u, fun h => absurd rfl h⟩
        rw [this, Set.ncard_empty]
      simp [this]
    · simp only [h0, ↓reduceIte]
      exact h2 W₂ (by omega) (by omega)
  have hEdge_R : (inducedEdgeCount G₀ W : ℝ) ≤ (inducedEdgeCount G₁ W₁ : ℝ) + (inducedEdgeCount G₂ W₂ : ℝ) := by
    exact_mod_cast hEdge_le
  have hcard_R : (W₁.card : ℝ) + (W₂.card : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hcard_sum
  have hW1_R : (1 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hW1
  by_cases h01 : W₁.card = 0
  · by_cases h02 : W₂.card = 0
    · simp only [h01, h02, ↓reduceIte, Nat.cast_zero, mul_zero, sub_zero] at hE1 hE2
      nlinarith
    · simp only [h01, h02, ↓reduceIte, Nat.cast_zero, mul_zero, sub_zero] at hE1 hE2
      nlinarith
  · by_cases h02 : W₂.card = 0
    · simp only [h01, h02, ↓reduceIte, Nat.cast_zero, mul_zero, sub_zero] at hE1 hE2
      nlinarith
    · simp only [h01, h02, ↓reduceIte] at hE1 hE2
      nlinarith

set_option maxHeartbeats 400000 in
/-- **Leaf Attachment Step**: given a well-separated subset `S ⊆ Z` (pairwise distance `> K_k` in
`st.P.H`) of size `≥ m / st.x`, instantiate a `(k - 1)`-piece via `ih`, pad its left side to
`m / st.x^2`, attach its right side to `S` via `lemma_5_2`, delete the small set `D_del ⊆ B_G`,
and return the extended `BuildState`. -/
lemma leaf_attach_step {D k R X m : ℕ}
    (hD : 32 ≤ D) (hk2 : 2 ≤ k) (hkD : k ≤ D) (_hR : 2 ≤ R)
    (hX : max (2 ^ (D ^ 5)) (8 * R) ≤ X)
    (ih : ∀ (R' X' M' : ℕ), 2 ≤ R' → max (2 ^ (D ^ 5)) (8 * R') ≤ X' →
      (fastGrow (a_param (k - 1)) X') ^ 3 ≤ M' → Nonempty (Prop51Graph D (k - 1) R' X' M'))
    (st : BuildState D k R X m)
    (hT : st.totAdded ≤ 3 * R * m)
    (S : Finset (Fin m))
    (hS_lb : m / st.x ≤ S.card)
    (hS_dist : ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ →
      ∀ w : st.P.H.Walk (Fin.castLE st.hm_le z₁) (Fin.castLE st.hm_le z₂), K_param k < w.length)
    (hm_big : st.x * (fastGrow (a_param (k - 1)) (8 * st.x ^ 2)) ^ 3 + st.x ≤ m) :
    ∃ st' : BuildState D k R X m,
      Extends st st' S ∧
      st'.x ≤ fastGrow (a_param (k - 1) + 1) st.x ∧
      st'.totAdded = st.totAdded + S.card := by
  classical
  have ⟨h500_pow, _, h8DC_pow⟩ := pow_D5_bounds hD hkD
  have hpow_le_X : 2 ^ (D ^ 5) ≤ X := le_trans (le_max_left _ _) hX
  have h8R_le_X : 8 * R ≤ X := le_trans (le_max_right _ _) hX
  have hx_500 : 500 ≤ st.x := (h500_pow.trans hpow_le_X).trans st.hx_ge
  have hx_8DC : 8 * D * C_nat k ≤ st.x := (h8DC_pow.trans hpow_le_X).trans st.hx_ge
  have hx_8R : 8 * R ≤ st.x := h8R_le_X.trans st.hx_ge
  set R' : ℕ := st.x ^ 2
  set X' : ℕ := 8 * st.x ^ 2
  set xG : ℕ := fastGrow (a_param (k - 1)) X'
  have hR'_ge2 : 2 ≤ R' := by change 2 ≤ st.x ^ 2; nlinarith only [hx_500]
  have hX'_ge : max (2 ^ (D ^ 5)) (8 * R') ≤ X' := by
    apply max_le
    · have h2p : 2 ^ (D ^ 5) ≤ st.x := hpow_le_X.trans st.hx_ge
      change 2 ^ (D ^ 5) ≤ 8 * st.x ^ 2
      nlinarith only [h2p, hx_500]
    · exact le_rfl
  have hxG_ge : 8 * st.x ^ 2 ≤ xG := le_fastGrow (a_param (k - 1)) X'
  have hxG_cube_le_S : xG ^ 3 ≤ S.card := by
    have hdiv : xG ^ 3 ≤ m / st.x := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < st.x)]
      nlinarith only [hm_big]
    exact hdiv.trans hS_lb
  have hS_pos : 1 ≤ S.card := by
    have : 1 ≤ xG ^ 3 := Nat.one_le_pow 3 xG (by nlinarith only [hxG_ge, hx_500])
    omega
  have hS_le_m : S.card ≤ m := by
    calc S.card ≤ (univ : Finset (Fin m)).card := card_le_univ S
      _ = m := by simp
  have hm_pos : 1 ≤ m := by omega
  let G : Prop51Graph D (k - 1) R' X' S.card :=
    Classical.choice (ih R' X' S.card hR'_ge2 hX'_ge hxG_cube_le_S)
  have hGA_le : G.A.card ≤ m / st.x ^ 2 :=
    G.hA_card.trans (Nat.div_le_div_right hS_le_m)
  set pad : ℕ := m / st.x ^ 2 - G.A.card
  set nU : ℕ := st.n + G.n + pad
  let G₀ : SimpleGraph (Fin nU) := {
    Adj := fun u v =>
      (∃ (hu : u.val < st.n) (hv : v.val < st.n), st.P.H.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩) ∨
      (∃ (hu1 : st.n ≤ u.val) (hu2 : u.val < st.n + G.n)
         (hv1 : st.n ≤ v.val) (hv2 : v.val < st.n + G.n),
         G.G.Adj ⟨u.val - st.n, by omega⟩ ⟨v.val - st.n, by omega⟩)
    symm := ⟨fun _ _ h => by
      rcases h with ⟨hu, hv, h⟩ | ⟨hu1, hu2, hv1, hv2, h⟩
      · exact Or.inl ⟨hv, hu, h.symm⟩
      · exact Or.inr ⟨hv1, hv2, hu1, hu2, h.symm⟩⟩
    loopless := ⟨fun _ h => by
      rcases h with ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩
      · exact st.P.H.loopless.irrefl _ h
      · exact G.G.loopless.irrefl _ h⟩
  }
  set xMid : ℕ := st.x * xG
  have hxMid_ge_x : st.x ≤ xMid := Nat.le_mul_of_pos_right _ (by omega)
  have hxMid_ge_xG : xG ≤ xMid := Nat.le_mul_of_pos_left _ (by omega)
  have hxMid_500 : 500 ≤ xMid := hx_500.trans hxMid_ge_x
  have hGn_eq : G.n = G.A.card + G.B.card := by
    have := congrArg Finset.card G.hcov
    rw [card_union_of_disjoint G.hdisj, card_univ, Fintype.card_fin] at this
    exact this.symm
  have hGn_pos : 1 ≤ G.n := by have := G.hB_card; omega
  have hnU_le : Fintype.card (Fin nU) ≤ xMid * m := by
    rw [Fintype.card_fin]
    have hstn : st.n ≤ m + 2 * (m / X ^ 2) + st.totAdded := buildState_n_le st
    have hdivX : m / X ^ 2 ≤ m := Nat.div_le_self _ _
    have hdivx : m / st.x ^ 2 ≤ m := Nat.div_le_self _ _
    have hGn_pad : G.n + pad = m / st.x ^ 2 + S.card := by
      have := G.hB_card; omega
    have hsum : nU ≤ (3 * R + 5) * m := by
      have h1 : nU = st.n + (G.n + pad) := by change st.n + G.n + pad = st.n + (G.n + pad); omega
      rw [h1, hGn_pad]
      have h2 : (3 * R + 5) * m = 3 * R * m + 5 * m := by ring
      omega
    have hcoeff : 3 * R + 5 ≤ xMid := by omega
    exact hsum.trans (Nat.mul_le_mul_right m hcoeff)
  have hdeg_G₀ : ∀ v : Fin nU, (G₀.neighborFinset v).card ≤ xMid := by
    intro v
    by_cases hv1 : v.val < st.n
    · let f : Fin st.n ↪ Fin nU := ⟨fun u => ⟨u.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hsub : G₀.neighborFinset v ⊆ (st.P.H.neighborFinset ⟨v.val, hv1⟩).map f := by
        intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        rcases hw with ⟨_, hw1, hadj⟩ | ⟨hge, _, _, _, _⟩
        · exact mem_map.2 ⟨⟨w.val, hw1⟩, (st.P.H.mem_neighborFinset _ _).2 hadj, Fin.ext rfl⟩
        · omega
      exact (card_le_card hsub).trans (by rw [card_map]; exact (st.hdeg _).trans hxMid_ge_x)
    · by_cases hv2 : v.val < st.n + G.n
      · let f : Fin G.n ↪ Fin nU := ⟨fun u => ⟨st.n + u.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
        have hsub : G₀.neighborFinset v ⊆ (G.G.neighborFinset ⟨v.val - st.n, by omega⟩).map f := by
          intro w hw
          rw [SimpleGraph.mem_neighborFinset] at hw
          rcases hw with ⟨h1, _, _⟩ | ⟨_, _, hw1, hw2, hadj⟩
          · omega
          · exact mem_map.2 ⟨⟨w.val - st.n, by omega⟩, (G.G.mem_neighborFinset _ _).2 hadj,
              Fin.ext (by change st.n + (w.val - st.n) = w.val; omega)⟩
        exact (card_le_card hsub).trans (by rw [card_map]; exact (G.hdeg _).trans hxMid_ge_xG)
      · have hem : G₀.neighborFinset v = ∅ := by
          ext w; simp only [SimpleGraph.mem_neighborFinset, notMem_empty, iff_false]
          rintro (⟨h1, _, _⟩ | ⟨_, h2, _, _, _⟩) <;> omega
        rw [hem, card_empty]; exact Nat.zero_le _
  have hσ_nonneg : 0 ≤ st.σ := by
    have h0 : 0 ≤ η_param D (k - 1) := by unfold η_param; positivity
    linarith only [h0, st.hσ_ge]
  have hloc_st : LocallySparse st.P.H (m / xMid) st.σ := fun W hW1 hWa =>
    st.hloc W hW1 (hWa.trans (Nat.div_le_div_left hxMid_ge_x (by omega)))
  have hloc_G : LocallySparse G.G (m / xMid) st.σ := by
    intro W hW1 hWa
    have hdiv_le : m / xMid ≤ S.card / xG := by
      have h1 : m / xMid = (m / st.x) / xG := by rw [Nat.div_div_eq_div_mul]
      rw [h1]
      exact Nat.div_le_div_right hS_lb
    have hG_sp := G.hloc W hW1 (hWa.trans hdiv_le)
    have hW_pos : (0 : ℝ) ≤ (W.card : ℝ) := by positivity
    nlinarith only [hG_sp, hW_pos, st.hσ_ge]
  have hloc_G₀ : LocallySparse G₀ (m / xMid) st.σ :=
    locallySparse_disjoint_three hσ_nonneg hloc_st hloc_G
  have hb_le : m / xMid ≤ S.card :=
    (Nat.div_le_div_left hxMid_ge_x (by omega)).trans hS_lb
  -- Embeddings `e₁` (onto `S ⊆ Z`) and `e₂` (onto `G.B`)
  let eqS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let eqB : Fin S.card ≃ G.B :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, G.hB_card])).symm
  let e₁ : Fin S.card ↪ Fin nU :=
    ⟨fun i => ⟨(eqS i).1.val, by have := (eqS i).1.isLt; have := st.hm_le; omega⟩,
     fun i j hij => eqS.injective (Subtype.ext (Fin.ext (by simpa using congrArg Fin.val hij)))⟩
  let e₂ : Fin S.card ↪ Fin nU :=
    ⟨fun i => ⟨st.n + (eqB i).1.val, by have := (eqB i).1.isLt; omega⟩,
     fun i j hij => eqB.injective (Subtype.ext (Fin.ext (by
       have hval := congrArg Fin.val hij; dsimp at hval; omega)))⟩
  have hdisj_e : Disjoint (univ.image e₁) (univ.image e₂) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases mem_image.1 hx1 with ⟨i, _, hi⟩
    rcases mem_image.1 hx2 with ⟨j, _, hj⟩
    have hval := congrArg Fin.val (hi.trans hj.symm)
    change (eqS i).1.val = st.n + (eqB j).1.val at hval
    have := (eqS i).1.isLt; have := st.hm_le; omega
  obtain ⟨π, D_del, hD_sub, hD_card, h52_loc⟩ :=
    lemma_5_2 G₀ xMid m S.card st.σ hxMid_500 hm_pos hnU_le (fun v => by convert hdeg_G₀ v) hloc_G₀ hb_le hS_pos e₁ e₂ hdisj_e
  -- Delete `D_del`, preserving `0 .. st.n - 1` verbatim
  let surv : Finset (Fin nU) := univ \ D_del
  have hlt_surv : ∀ v : Fin nU, v.val < st.n → v ∈ surv := by
    intro v hv
    rw [mem_sdiff]
    refine ⟨mem_univ _, fun hvD => ?_⟩
    rcases mem_image.1 (hD_sub hvD) with ⟨j, _, hj⟩
    have hval := congrArg Fin.val hj
    change st.n + (eqB j).1.val = v.val at hval
    omega
  let newPart : Finset (Fin nU) := surv.filter fun v => st.n ≤ v.val
  let eNew : Fin newPart.card ≃ newPart :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe newPart)).symm
  set n' : ℕ := st.n + newPart.card
  have hle_n : st.n ≤ n' := Nat.le_add_right _ _
  let embFun : Fin n' → Fin nU := fun i =>
    if h : i.val < st.n then ⟨i.val, by omega⟩
    else (eNew ⟨i.val - st.n, by omega⟩).1
  have hemb_inj : Function.Injective embFun := by
    intro i j hij
    by_cases hi : i.val < st.n <;> by_cases hj : j.val < st.n
    · simp only [embFun, hi, hj, ↓reduceDIte] at hij
      exact Fin.ext (by simpa using congrArg Fin.val hij)
    · simp only [embFun, hi, hj, ↓reduceDIte] at hij
      have hge : st.n ≤ (eNew ⟨j.val - st.n, by omega⟩).1.val :=
        (mem_filter.1 (eNew ⟨j.val - st.n, by omega⟩).2).2
      have hval := congrArg Fin.val hij; dsimp at hval; omega
    · simp only [embFun, hi, hj, ↓reduceDIte] at hij
      have hge : st.n ≤ (eNew ⟨i.val - st.n, by omega⟩).1.val :=
        (mem_filter.1 (eNew ⟨i.val - st.n, by omega⟩).2).2
      have hval := congrArg Fin.val hij; dsimp at hval; omega
    · simp only [embFun, hi, hj, ↓reduceDIte] at hij
      have heq := eNew.injective (Subtype.ext hij)
      have hval := congrArg Fin.val heq; dsimp at hval
      exact Fin.ext (by omega)
  let emb : Fin n' ↪ Fin nU := ⟨embFun, hemb_inj⟩
  have hemb_mem_surv : ∀ i : Fin n', emb i ∈ surv := by
    intro i
    by_cases hi : i.val < st.n
    · change (if h : i.val < st.n then _ else _) ∈ surv
      simp only [hi, ↓reduceDIte]
      exact hlt_surv _ hi
    · change (if h : i.val < st.n then _ else _) ∈ surv
      simp only [hi, ↓reduceDIte]
      exact (mem_filter.1 (eNew ⟨i.val - st.n, by omega⟩).2).1
  have hemb_lt_iff : ∀ i : Fin n', (emb i).val < st.n ↔ i.val < st.n := by
    intro i
    by_cases hi : i.val < st.n
    · simp [emb, embFun, hi]
    · simp only [emb, embFun, Function.Embedding.coeFn_mk, hi, ↓reduceDIte, iff_false, not_lt]
      exact (mem_filter.1 (eNew ⟨i.val - st.n, by omega⟩).2).2
  have hemb_range : ∀ u ∈ surv, ∃ i : Fin n', emb i = u := by
    intro u hu
    by_cases hlt : u.val < st.n
    · refine ⟨⟨u.val, by omega⟩, ?_⟩
      simp only [emb, embFun, Function.Embedding.coeFn_mk, hlt, ↓reduceDIte]
    · have hu_new : u ∈ newPart := mem_filter.2 ⟨hu, by omega⟩
      let idx := eNew.symm ⟨u, hu_new⟩
      refine ⟨⟨st.n + idx.val, by omega⟩, ?_⟩
      have hnot : ¬ (st.n + idx.val < st.n) := by omega
      simp only [emb, embFun, Function.Embedding.coeFn_mk, hnot, ↓reduceDIte]
      have : (⟨st.n + idx.val - st.n, by omega⟩ : Fin newPart.card) = idx := Fin.ext (by dsimp; omega)
      rw [this]
      exact congrArg Subtype.val (eNew.apply_symm_apply ⟨u, hu_new⟩)
  let M_graph : SimpleGraph (Fin nU) := matchingGraph e₁ e₂ hdisj_e π
  let H' : SimpleGraph (Fin n') := (G₀ ⊔ M_graph).comap emb
  -- Define new piece sets `A_new`, `B_new`, `Z_new`
  let A_new : Finset (Fin n') := univ.filter fun v =>
    st.n ≤ v.val ∧ (∀ h : (emb v).val < st.n + G.n, ⟨(emb v).val - st.n, by omega⟩ ∈ G.A)
  let B_new : Finset (Fin n') := univ.filter fun v =>
    st.n ≤ v.val ∧ ∃ h : (emb v).val < st.n + G.n, ⟨(emb v).val - st.n, by omega⟩ ∈ G.B
  let Z_new : Finset (Fin n') := embedZ (st.hm_le.trans hle_n) S
  have hA_new_card : A_new.card = m / st.x ^ 2 := by
    let A_in_U : Finset (Fin nU) := univ.filter fun u =>
      st.n ≤ u.val ∧ (∀ h : u.val < st.n + G.n, ⟨u.val - st.n, by omega⟩ ∈ G.A)
    have hA_in_surv : ∀ u ∈ A_in_U, u ∈ surv := by
      intro u hu
      rw [mem_sdiff]; refine ⟨mem_univ _, fun huD => ?_⟩
      rcases mem_image.1 (hD_sub huD) with ⟨j, _, hj⟩
      have hlt : u.val < st.n + G.n := by
        have hval := congrArg Fin.val hj; change st.n + (eqB j).1.val = u.val at hval
        have := (eqB j).1.isLt; omega
      have huA := (mem_filter.1 hu).2.2 hlt
      have huB : (⟨u.val - st.n, by omega⟩ : Fin G.n) ∈ G.B := by
        have hval := congrArg Fin.val hj; change st.n + (eqB j).1.val = u.val at hval
        have heq : (⟨u.val - st.n, by omega⟩ : Fin G.n) = (eqB j).1 := Fin.ext (by dsimp; omega)
        rw [heq]; exact (eqB j).2
      exact disjoint_left.1 G.hdisj huA huB
    have hmap_eq : A_new.map emb = A_in_U := by
      ext u; simp only [mem_map, A_new, A_in_U, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨v, ⟨hv1, hv2⟩, rfl⟩
        exact ⟨by have := (hemb_lt_iff v).not.2 (by omega); omega, hv2⟩
      · intro ⟨hu1, hu2⟩
        obtain ⟨v, rfl⟩ := hemb_range u (hA_in_surv u (mem_filter.2 ⟨mem_univ _, hu1, hu2⟩))
        exact ⟨v, ⟨by have := (hemb_lt_iff v).not.1 (by omega); omega, hu2⟩, rfl⟩
    have hA_in_U_card : A_in_U.card = G.A.card + pad := by
      let fA : Fin G.n ↪ Fin nU :=
        ⟨fun v => ⟨st.n + v.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
      let fPad : Fin pad ↪ Fin nU :=
        ⟨fun v => ⟨st.n + G.n + v.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
      have hdisjAP : Disjoint (G.A.map fA) (univ.map fPad) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases mem_map.1 hx1 with ⟨a, _, ha⟩
        rcases mem_map.1 hx2 with ⟨p, _, hp⟩
        have hval := congrArg Fin.val (ha.trans hp.symm)
        change st.n + a.val = st.n + G.n + p.val at hval
        have := a.isLt; omega
      have hU_eq : A_in_U = G.A.map fA ∪ univ.map fPad := by
        ext u; simp only [A_in_U, mem_filter, mem_univ, true_and, mem_union, mem_map]
        constructor
        · intro ⟨hu1, hu2⟩
          by_cases hlt : u.val < st.n + G.n
          · left; exact ⟨⟨u.val - st.n, by omega⟩, hu2 hlt, Fin.ext (by change st.n + (u.val - st.n) = u.val; omega)⟩
          · right; exact ⟨⟨u.val - (st.n + G.n), by omega⟩,
              Fin.ext (by change st.n + G.n + (u.val - (st.n + G.n)) = u.val; omega)⟩
        · rintro (⟨a, ha, rfl⟩ | ⟨p, _, rfl⟩)
          · refine ⟨by change st.n ≤ st.n + a.val; omega, fun _ => ?_⟩
            have heq : (⟨(fA a).val - st.n, by omega⟩ : Fin G.n) = a :=
              Fin.ext (by change (st.n + a.val) - st.n = a.val; omega)
            rw [heq]; exact ha
          · refine ⟨by change st.n ≤ st.n + G.n + p.val; omega, fun hlt => ?_⟩
            exfalso; change st.n + G.n + p.val < st.n + G.n at hlt; omega
      rw [hU_eq, card_union_of_disjoint hdisjAP, card_map, card_map, card_univ, Fintype.card_fin]
    rw [← card_map emb, hmap_eq, hA_in_U_card]; omega
  have hB_new_card : B_new.card + D_del.card = S.card := by
    have hmap_eq : B_new.map emb = univ.image e₂ \ D_del := by
      ext u; simp only [mem_map, B_new, mem_filter, mem_univ, true_and, mem_sdiff, mem_image]
      constructor
      · rintro ⟨v, ⟨hv1, hlt, hvB⟩, rfl⟩
        refine ⟨⟨eqB.symm ⟨⟨(emb v).val - st.n, by omega⟩, hvB⟩, ?_⟩, ?_⟩
        · refine Fin.ext ?_
          change st.n + (eqB (eqB.symm ⟨⟨(emb v).val - st.n, by omega⟩, hvB⟩)).1.val = (emb v).val
          rw [eqB.apply_symm_apply]
          have := (hemb_lt_iff v).not.2 (by omega)
          dsimp; omega
        · exact (mem_sdiff.1 (hemb_mem_surv v)).2
      · rintro ⟨⟨j, rfl⟩, huNotD⟩
        have hu_surv : e₂ j ∈ surv := mem_sdiff.2 ⟨mem_univ _, huNotD⟩
        obtain ⟨v, hv⟩ := hemb_range (e₂ j) hu_surv
        refine ⟨v, ⟨?_, ?_, ?_⟩, hv⟩
        · have hge : st.n ≤ (emb v).val := by rw [hv]; change st.n ≤ st.n + (eqB j).1.val; omega
          have := (hemb_lt_iff v).not.1 (by omega); omega
        · rw [hv]; change st.n + (eqB j).1.val < st.n + G.n; have := (eqB j).1.isLt; omega
        · have hlt_v : (emb v).val < st.n + G.n := by
            rw [hv]; change st.n + (eqB j).1.val < st.n + G.n; have := (eqB j).1.isLt; omega
          have hval : (emb v).val = st.n + (eqB j).1.val := congrArg Fin.val hv
          have heq : (⟨(emb v).val - st.n, by omega⟩ : Fin G.n) = (eqB j).1 := by
            apply Fin.ext; dsimp; omega
          rw [heq]; exact (eqB j).2
    rw [← card_map emb, hmap_eq, card_sdiff_add_card_eq_card hD_sub, card_image_of_injective _ e₂.injective,
        card_univ, Fintype.card_fin]
  -- Build the extended `PieceSequence` of length `st.s + 1`
  let liftEmb : Fin st.n ↪ Fin n' := Fin.castLEEmb hle_n
  let A' : Fin (st.s + 1) → Finset (Fin n') := fun i =>
    if h : i.val < st.s then (st.P.A ⟨i.val, h⟩).map liftEmb else A_new
  let B' : Fin (st.s + 1) → Finset (Fin n') := fun i =>
    if h : i.val < st.s then (st.P.B ⟨i.val, h⟩).map liftEmb else B_new
  let Zi' : Fin (st.s + 1) → Finset (Fin n') := fun i =>
    if h : i.val < st.s then (st.P.Z_i ⟨i.val, h⟩).map liftEmb else Z_new
  let Z' : Finset (Fin n') := embedZ (st.hm_le.trans hle_n) univ
  have hZ'_eq : Z' = st.P.Z.map liftEmb := by
    ext v; simp only [Z', mem_embedZ_iff, mem_univ, mem_map, st.hZ_eq, liftEmb,
      Fin.castLEEmb_apply]
    constructor
    · rintro ⟨hv, _⟩
      exact ⟨⟨v.val, lt_of_lt_of_le hv st.hm_le⟩, ⟨hv, trivial⟩, Fin.ext rfl⟩
    · rintro ⟨u, ⟨hu, _⟩, rfl⟩
      exact ⟨hu, trivial⟩
  -- Helper: `H'` restricted to `0 .. st.n - 1` agrees identically with `st.P.H`
  have hH'_old : ∀ (u v : Fin n') (hu : u.val < st.n) (hv : v.val < st.n),
      (H'.Adj u v ↔ st.P.H.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩) := by
    intro u v hu hv
    have heu : emb u = ⟨u.val, by omega⟩ := by simp [emb, embFun, hu]
    have hev : emb v = ⟨v.val, by omega⟩ := by simp [emb, embFun, hv]
    constructor
    · intro hadj
      rcases hadj with (⟨_, _, h1⟩ | ⟨hge, _, _, _, _⟩) | (⟨i, h1, h2⟩ | ⟨i, h1, h2⟩)
      · convert h1 using 1 <;> (apply Fin.ext; simp [heu, hev])
      · rw [heu] at hge; dsimp at hge; omega
      · rw [hev] at h2; have hval := congrArg Fin.val h2
        change v.val = st.n + (eqB (π i)).1.val at hval; omega
      · rw [heu] at h2; have hval := congrArg Fin.val h2
        change u.val = st.n + (eqB (π i)).1.val at hval; omega
    · intro hadj
      left; left
      refine ⟨by rw [heu]; exact hu, by rw [hev]; exact hv, ?_⟩
      convert hadj using 1 <;> (apply Fin.ext; simp [heu, hev])
  -- Helper: classify every edge of `H'`
  have hH'_adj_cases : ∀ u v : Fin n', H'.Adj u v →
      (∃ (hu : u.val < st.n) (hv : v.val < st.n), st.P.H.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩) ∨
      ((u ∈ A_new ∧ v ∈ B_new) ∨ (v ∈ A_new ∧ u ∈ B_new)) ∨
      ((u ∈ B_new ∧ v ∈ Z_new ∧ ∃ i : Fin S.card, emb v = e₁ i ∧ emb u = e₂ (π i)) ∨
       (v ∈ B_new ∧ u ∈ Z_new ∧ ∃ i : Fin S.card, emb u = e₁ i ∧ emb v = e₂ (π i))) := by
    intro u v hadj
    rcases hadj with (⟨hu, hv, h1⟩ | ⟨hu1, hu2, hv1, hv2, h2⟩) | (⟨i, h1, h2⟩ | ⟨i, h1, h2⟩)
    · left
      have hu' : u.val < st.n := (hemb_lt_iff u).1 hu
      have hv' : v.val < st.n := (hemb_lt_iff v).1 hv
      refine ⟨hu', hv', ?_⟩
      have heu : emb u = ⟨u.val, by omega⟩ := by simp [emb, embFun, hu']
      have hev : emb v = ⟨v.val, by omega⟩ := by simp [emb, embFun, hv']
      convert h1 using 1 <;> (apply Fin.ext; simp [heu, hev])
    · right; left
      have hu_ge : st.n ≤ u.val := by have := (hemb_lt_iff u).not.1 (by omega); omega
      have hv_ge : st.n ≤ v.val := by have := (hemb_lt_iff v).not.1 (by omega); omega
      let uG : Fin G.n := ⟨(emb u).val - st.n, by omega⟩
      let vG : Fin G.n := ⟨(emb v).val - st.n, by omega⟩
      have huAB : uG ∈ G.A ∨ uG ∈ G.B := by rw [← mem_union, G.hcov]; exact mem_univ _
      have hvAB : vG ∈ G.A ∨ vG ∈ G.B := by rw [← mem_union, G.hcov]; exact mem_univ _
      rcases huAB with huA | huB <;> rcases hvAB with hvA | hvB
      · exact absurd h2 (G.hA_ind uG huA vG hvA)
      · left; exact ⟨mem_filter.2 ⟨mem_univ _, hu_ge, fun _ => huA⟩,
                     mem_filter.2 ⟨mem_univ _, hv_ge, hu2.trans_le le_rfl |> fun _ => ⟨hv2, hvB⟩⟩⟩
      · right; exact ⟨mem_filter.2 ⟨mem_univ _, hv_ge, fun _ => hvA⟩,
                      mem_filter.2 ⟨mem_univ _, hu_ge, ⟨hu2, huB⟩⟩⟩
      · exact absurd h2 (G.hB_ind uG huB vG hvB)
    · right; right; right
      have hu_lt : u.val < st.n := (hemb_lt_iff u).1 (by
        rw [h1]; change (eqS i).1.val < st.n; have := (eqS i).1.isLt; have := st.hm_le; omega)
      have hv_ge : st.n ≤ v.val := by
        have : st.n ≤ (emb v).val := by rw [h2]; change st.n ≤ st.n + (eqB (π i)).1.val; omega
        have := (hemb_lt_iff v).not.1 (by omega); omega
      have huZ : u ∈ Z_new := by
        rw [mem_embedZ_iff]
        have heu : (emb u).val = u.val := by simp [emb, embFun, hu_lt]
        have hval : u.val = (eqS i).1.val := by rw [← heu, h1]; rfl
        refine ⟨by have := (eqS i).1.isLt; omega, ?_⟩
        have heq : (⟨u.val, by have := (eqS i).1.isLt; omega⟩ : Fin m) = (eqS i).1 := Fin.ext hval
        rw [heq]; exact (eqS i).2
      have hvB : v ∈ B_new := by
        refine mem_filter.2 ⟨mem_univ _, hv_ge, ?_, ?_⟩
        · rw [h2]; change st.n + (eqB (π i)).1.val < st.n + G.n; have := (eqB (π i)).1.isLt; omega
        · have hlt_v : (emb v).val < st.n + G.n := by
            rw [h2]; change st.n + (eqB (π i)).1.val < st.n + G.n; have := (eqB (π i)).1.isLt; omega
          have hval : (emb v).val = st.n + (eqB (π i)).1.val := congrArg Fin.val h2
          have heq : (⟨(emb v).val - st.n, by omega⟩ : Fin G.n) = (eqB (π i)).1 := by
            apply Fin.ext; dsimp; omega
          rw [heq]; exact (eqB (π i)).2
      exact ⟨hvB, huZ, i, h1, h2⟩
    · right; right; left
      have hv_lt : v.val < st.n := (hemb_lt_iff v).1 (by
        rw [h1]; change (eqS i).1.val < st.n; have := (eqS i).1.isLt; have := st.hm_le; omega)
      have hu_ge : st.n ≤ u.val := by
        have : st.n ≤ (emb u).val := by rw [h2]; change st.n ≤ st.n + (eqB (π i)).1.val; omega
        have := (hemb_lt_iff u).not.1 (by omega); omega
      have hvZ : v ∈ Z_new := by
        rw [mem_embedZ_iff]
        have hev : (emb v).val = v.val := by simp [emb, embFun, hv_lt]
        have hval : v.val = (eqS i).1.val := by rw [← hev, h1]; rfl
        refine ⟨by have := (eqS i).1.isLt; omega, ?_⟩
        have heq : (⟨v.val, by have := (eqS i).1.isLt; omega⟩ : Fin m) = (eqS i).1 := Fin.ext hval
        rw [heq]; exact (eqS i).2
      have huB : u ∈ B_new := by
        refine mem_filter.2 ⟨mem_univ _, hu_ge, ?_, ?_⟩
        · rw [h2]; change st.n + (eqB (π i)).1.val < st.n + G.n; have := (eqB (π i)).1.isLt; omega
        · have hlt_u : (emb u).val < st.n + G.n := by
            rw [h2]; change st.n + (eqB (π i)).1.val < st.n + G.n; have := (eqB (π i)).1.isLt; omega
          have hval : (emb u).val = st.n + (eqB (π i)).1.val := congrArg Fin.val h2
          have heq : (⟨(emb u).val - st.n, by omega⟩ : Fin G.n) = (eqB (π i)).1 := by
            apply Fin.ext; dsimp; omega
          rw [heq]; exact (eqB (π i)).2
      exact ⟨huB, hvZ, i, h1, h2⟩
  -- Helper: right degree in `H'` for every `b ∈ B_new`
  have hB_new_deg : ∀ b ∈ B_new, (H'.neighborFinset b ∩ A_new).card = k - 1 ∧
      (H'.neighborFinset b).card = k := by
    intro b hb
    rcases mem_filter.1 hb with ⟨_, hb_ge, hb_lt, hbB⟩
    let bG : Fin G.n := ⟨(emb b).val - st.n, by omega⟩
    let idxB : Fin S.card := eqB.symm ⟨bG, hbB⟩
    have hemb_b_eq : emb b = e₂ idxB := by
      apply Fin.ext
      change (emb b).val = st.n + (eqB (eqB.symm ⟨bG, hbB⟩)).1.val
      rw [eqB.apply_symm_apply]
      have := (hemb_lt_iff b).not.2 (by omega)
      dsimp [bG]; omega
    let i_match : Fin S.card := π.symm idxB
    let z_match : Fin n' := ⟨(eqS i_match).1.val, by have := (eqS i_match).1.isLt; have := st.hm_le; have := hle_n; omega⟩
    have hz_lt : z_match.val < st.n := by
      change (eqS i_match).1.val < st.n
      have := (eqS i_match).1.isLt; have := st.hm_le; omega
    have hemb_z : emb z_match = e₁ i_match := by
      simp only [emb, embFun, Function.Embedding.coeFn_mk, hz_lt, ↓reduceDIte]
      rfl
    have hbz_adj : H'.Adj b z_match := by
      right; right
      exact ⟨i_match, hemb_z, by rw [Equiv.apply_symm_apply]; exact hemb_b_eq⟩
    have hz_not_A : z_match ∉ A_new := by
      intro hA; have := (mem_filter.1 hA).2.1; omega
    -- Bijection between `H'.neighborFinset b ∩ A_new` and `G.G.neighborFinset bG`
    have hA_card_eq : (H'.neighborFinset b ∩ A_new).card = (G.G.neighborFinset bG).card := by
      have hbij : ∀ a ∈ G.G.neighborFinset bG, ∃ v ∈ H'.neighborFinset b ∩ A_new,
          emb v = ⟨st.n + a.val, by omega⟩ := by
        intro a ha
        have haG : G.G.Adj bG a := (G.G.mem_neighborFinset bG a).1 ha
        have haA : a ∈ G.A := by
          have : a ∈ G.A ∨ a ∈ G.B := by rw [← mem_union, G.hcov]; exact mem_univ _
          exact this.resolve_right fun haB => G.hB_ind bG hbB a haB haG
        have hu_surv : (⟨st.n + a.val, by omega⟩ : Fin nU) ∈ surv := by
          rw [mem_sdiff]; refine ⟨mem_univ _, fun hD => ?_⟩
          rcases mem_image.1 (hD_sub hD) with ⟨j, _, hj⟩
          have hval := congrArg Fin.val hj
          change st.n + (eqB j).1.val = st.n + a.val at hval
          have : a = (eqB j).1 := Fin.ext (by omega)
          exact disjoint_left.1 G.hdisj haA (this ▸ (eqB j).2)
        obtain ⟨v, hv⟩ := hemb_range ⟨st.n + a.val, by omega⟩ hu_surv
        refine ⟨v, mem_inter.2 ⟨(H'.mem_neighborFinset b v).2 ?_, ?_⟩, hv⟩
        · left; right
          refine ⟨by have := (hemb_lt_iff b).not.2 (by omega); omega, hb_lt,
                  by rw [hv]; dsimp; omega, by rw [hv]; dsimp; have := a.isLt; omega, ?_⟩
          have hval : (emb v).val = st.n + a.val := congrArg Fin.val hv
          have heqa : (⟨(emb v).val - st.n, by have := a.isLt; omega⟩ : Fin G.n) = a := by
            apply Fin.ext; dsimp; omega
          rw [heqa]; exact haG
        · refine mem_filter.2 ⟨mem_univ _, ?_, fun _ => ?_⟩
          · have hval : (emb v).val = st.n + a.val := congrArg Fin.val hv
            have := (hemb_lt_iff v).not.1 (by omega); omega
          · have hval : (emb v).val = st.n + a.val := congrArg Fin.val hv
            have heqa : (⟨(emb v).val - st.n, by have := a.isLt; omega⟩ : Fin G.n) = a := by
              apply Fin.ext; dsimp; omega
            rw [heqa]; exact haA
      let fA : Fin G.n ↪ Fin nU :=
        ⟨fun a => ⟨st.n + a.val, by omega⟩, fun x y h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
      have hmap_eq : (H'.neighborFinset b ∩ A_new).map emb = (G.G.neighborFinset bG).map fA := by
        ext u; simp only [mem_map, mem_inter, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨v, ⟨hbv, hvA⟩, rfl⟩
          rcases hbv with (⟨h1, _, _⟩ | ⟨_, _, hv1, hv2, h2⟩) | (⟨i, h1, _⟩ | ⟨i, h1, _⟩)
          · have := (hemb_lt_iff b).not.2 (by omega); omega
          · exact ⟨⟨(emb v).val - st.n, by omega⟩, h2,
              Fin.ext (by change st.n + ((emb v).val - st.n) = (emb v).val; omega)⟩
          · have : (emb b).val < st.n := by rw [h1]; change (eqS i).1.val < st.n; have := (eqS i).1.isLt; have := st.hm_le; omega
            have := (hemb_lt_iff b).not.2 (by omega); omega
          · exfalso
            have hv_lt : v.val < st.n := (hemb_lt_iff v).1 (by
              rw [h1]; change (eqS i).1.val < st.n; have := (eqS i).1.isLt; have := st.hm_le; omega)
            exact absurd hv_lt (by have := (mem_filter.1 hvA).2.1; omega)
        · rintro ⟨a, ha, rfl⟩
          obtain ⟨v, hv, hev⟩ := hbij a ((G.G.mem_neighborFinset bG a).2 ha)
          exact ⟨v, ⟨(H'.mem_neighborFinset b v).1 (mem_inter.1 hv).1, (mem_inter.1 hv).2⟩, hev⟩
      rw [← card_map emb, hmap_eq, card_map]
    have hA_deg : (H'.neighborFinset b ∩ A_new).card = k - 1 := by
      rw [hA_card_eq]; exact G.hright bG hbB
    have htot_eq : H'.neighborFinset b = insert z_match (H'.neighborFinset b ∩ A_new) := by
      ext v; simp only [mem_insert, mem_inter, SimpleGraph.mem_neighborFinset]
      constructor
      · intro hbv
        rcases hH'_adj_cases b v hbv with ⟨hb_lt', _, _⟩ | (⟨hbA, _⟩ | ⟨hvA, _⟩) | (⟨_, _, i, h1, h2⟩ | ⟨_, hbZ, _⟩)
        · omega
        · exfalso
          have := (mem_filter.1 hbA).2.2 hb_lt
          exact disjoint_left.1 G.hdisj this hbB
        · exact Or.inr ⟨hbv, hvA⟩
        · left
          have hπi : π i = idxB := e₂.injective (h2.symm.trans hemb_b_eq)
          have hi : i = i_match := by change i = π.symm idxB; rw [← hπi]; simp
          exact emb.injective (by rw [h1, hi, hemb_z])
        · exfalso
          have hb_m := ((mem_embedZ_iff _ _ _).1 hbZ).1
          have := st.hm_le; omega
      · rintro (rfl | ⟨hbv, _⟩)
        · exact hbz_adj
        · exact hbv
    refine ⟨hA_deg, ?_⟩
    rw [htot_eq, card_insert_of_notMem (fun h => hz_not_A (mem_inter.1 h).2), hA_deg]
    omega
  -- Construct `P' : PieceSequence (Fin n') D k (st.s + 1)`
  let P' : PieceSequence (Fin n') D k (st.s + 1) := {
    H := H'
    Z := Z'
    A := A'
    B := B'
    Z_i := Zi'
    hZ_indep := fun u hu v hv hadj => by
      rw [mem_embedZ_iff] at hu hv
      have hu_lt : u.val < st.n := lt_of_lt_of_le hu.1 st.hm_le
      have hv_lt : v.val < st.n := lt_of_lt_of_le hv.1 st.hm_le
      have h0 := (hH'_old u v hu_lt hv_lt).1 hadj
      have huZ : (⟨u.val, hu_lt⟩ : Fin st.n) ∈ st.P.Z := by
        rw [st.hZ_eq, mem_embedZ_iff]; exact ⟨hu.1, mem_univ _⟩
      have hvZ : (⟨v.val, hv_lt⟩ : Fin st.n) ∈ st.P.Z := by
        rw [st.hZ_eq, mem_embedZ_iff]; exact ⟨hv.1, mem_univ _⟩
      exact st.P.hZ_indep _ huZ _ hvZ h0
    hZi_sub := fun i => by
      dsimp only [Zi']
      split_ifs with h
      · rw [hZ'_eq]; exact map_subset_map.2 (st.P.hZi_sub ⟨i.val, h⟩)
      · intro v hv; rw [mem_embedZ_iff] at hv ⊢; exact ⟨hv.1, mem_univ _⟩
    hdisj_ZA := fun i => by
      dsimp only [A']
      split_ifs with h
      · rw [hZ'_eq, Finset.disjoint_map]; exact st.P.hdisj_ZA ⟨i.val, h⟩
      · rw [Finset.disjoint_left]; intro v hvZ hvA
        have hv_m := ((mem_embedZ_iff _ _ _).1 hvZ).1
        have := (mem_filter.1 hvA).2.1
        have := st.hm_le; omega
    hdisj_ZB := fun i => by
      dsimp only [B']
      split_ifs with h
      · rw [hZ'_eq, Finset.disjoint_map]; exact st.P.hdisj_ZB ⟨i.val, h⟩
      · rw [Finset.disjoint_left]; intro v hvZ hvB
        have hv_m := ((mem_embedZ_iff _ _ _).1 hvZ).1
        have := (mem_filter.1 hvB).2.1
        have := st.hm_le; omega
    hdisj_AB := fun i => by
      dsimp only [A', B']
      split_ifs with h
      · rw [Finset.disjoint_map]; exact st.P.hdisj_AB ⟨i.val, h⟩
      · rw [Finset.disjoint_left]; intro v hvA hvB
        rcases mem_filter.1 hvB with ⟨_, _, hlt, hvB'⟩
        exact disjoint_left.1 G.hdisj ((mem_filter.1 hvA).2.2 hlt) hvB'
    hdisj_pieces := fun i j hij => by
      dsimp only [A', B']
      split_ifs with hi hj
      · rw [← map_union, ← map_union, Finset.disjoint_map]
        exact st.P.hdisj_pieces ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun heq => hij (Fin.ext (by simpa using congrArg Fin.val heq)))
      · rw [Finset.disjoint_left]; intro v hv1 hv2
        rcases mem_union.1 hv1 with h | h <;> rcases mem_map.1 h with ⟨u, _, rfl⟩
        · have hu := u.isLt; rcases mem_union.1 hv2 with h2 | h2 <;>
          · have := (mem_filter.1 h2).2.1; dsimp [liftEmb] at this; omega
        · have hu := u.isLt; rcases mem_union.1 hv2 with h2 | h2 <;>
          · have := (mem_filter.1 h2).2.1; dsimp [liftEmb] at this; omega
      · rw [Finset.disjoint_left]; intro v hv1 hv2
        rcases mem_union.1 hv2 with h | h <;> rcases mem_map.1 h with ⟨u, _, rfl⟩
        · have hu := u.isLt; rcases mem_union.1 hv1 with h1 | h1 <;>
          · have := (mem_filter.1 h1).2.1; dsimp [liftEmb] at this; omega
        · have hu := u.isLt; rcases mem_union.1 hv1 with h1 | h1 <;>
          · have := (mem_filter.1 h1).2.1; dsimp [liftEmb] at this; omega
      · exfalso; apply hij; ext; omega
    hA_pos := fun i => by
      dsimp only [A']
      split_ifs with h
      · rw [card_map]; exact st.P.hA_pos ⟨i.val, h⟩
      · rw [hA_new_card]
        rw [Nat.le_div_iff_mul_le (by positivity)]
        have h1 : st.x ^ 2 ≤ xG := by nlinarith only [hxG_ge]
        have h2 : xG ≤ xG ^ 3 := by
          have : 1 ≤ xG := by nlinarith only [hxG_ge, hx_500]
          calc xG = xG * 1 * 1 := by ring
            _ ≤ xG * xG * xG := Nat.mul_le_mul (Nat.mul_le_mul_left _ this) this
            _ = xG ^ 3 := by ring
        nlinarith only [h1, h2, hm_big, hx_500]
    hA_dec := fun i j hij => by
      dsimp only [A']
      split_ifs with hj hi
      · rw [card_map, card_map]; exact st.P.hA_dec ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
      · omega
      · rw [card_map, hA_new_card]
        have hi' : i.val < st.s := by omega
        have hs_pos : 0 < st.s := by omega
        have hstep : (st.P.A ⟨i.val, hi'⟩).card ≥ (st.P.A ⟨st.s - 1, by omega⟩).card := by
          by_cases heq : i.val = st.s - 1
          · have heqf : (⟨i.val, hi'⟩ : Fin st.s) = ⟨st.s - 1, by omega⟩ := Fin.ext (by dsimp; exact heq)
            rw [heqf]
          · have hdec := st.P.hA_dec ⟨i.val, hi'⟩ ⟨st.s - 1, by omega⟩ (by dsimp; omega)
            omega
        exact le_trans (st.hA_prev hs_pos) hstep
      · omega
    hedges := fun u v hadj => by
      rcases hH'_adj_cases u v hadj with ⟨hu, hv, h0⟩ | (⟨huA, hvB⟩ | ⟨hvA, huB⟩) | (⟨huB, hvZ, _⟩ | ⟨hvB, huZ, _⟩)
      · obtain ⟨i, hi⟩ := st.P.hedges ⟨u.val, hu⟩ ⟨v.val, hv⟩ h0
        refine ⟨⟨i.val, by omega⟩, ?_⟩
        have hlt : i.val < st.s := i.isLt
        dsimp only [A', B', Zi']
        simp only [hlt, ↓reduceDIte, mem_map, liftEmb, Fin.castLEEmb_apply]
        rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨⟨⟨u.val, hu⟩, h1, Fin.ext rfl⟩, ⟨⟨v.val, hv⟩, h2, Fin.ext rfl⟩⟩
        · exact Or.inr (Or.inl ⟨⟨⟨v.val, hv⟩, h1, Fin.ext rfl⟩, ⟨⟨u.val, hu⟩, h2, Fin.ext rfl⟩⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨⟨⟨u.val, hu⟩, h1, Fin.ext rfl⟩, ⟨⟨v.val, hv⟩, h2, Fin.ext rfl⟩⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨⟨⟨v.val, hv⟩, h1, Fin.ext rfl⟩, ⟨⟨u.val, hu⟩, h2, Fin.ext rfl⟩⟩))
      · refine ⟨⟨st.s, by omega⟩, ?_⟩
        dsimp only [A', B', Zi']; simp only [lt_irrefl, ↓reduceDIte]
        exact Or.inl ⟨huA, hvB⟩
      · refine ⟨⟨st.s, by omega⟩, ?_⟩
        dsimp only [A', B', Zi']; simp only [lt_irrefl, ↓reduceDIte]
        exact Or.inr (Or.inl ⟨hvA, huB⟩)
      · refine ⟨⟨st.s, by omega⟩, ?_⟩
        dsimp only [A', B', Zi']; simp only [lt_irrefl, ↓reduceDIte]
        exact Or.inr (Or.inr (Or.inl ⟨huB, hvZ⟩))
      · refine ⟨⟨st.s, by omega⟩, ?_⟩
        dsimp only [A', B', Zi']; simp only [lt_irrefl, ↓reduceDIte]
        exact Or.inr (Or.inr (Or.inr ⟨hvB, huZ⟩))
    hmatch_B := fun i b hb z₁ hz₁ z₂ hz₂ hadj1 hadj2 => by
      dsimp only [B', Zi'] at hb hz₁ hz₂
      split_ifs at hb hz₁ hz₂ with h
      · rcases mem_map.1 hb with ⟨b0, hb0, rfl⟩
        rcases mem_map.1 hz₁ with ⟨z10, hz10, rfl⟩
        rcases mem_map.1 hz₂ with ⟨z20, hz20, rfl⟩
        have h1 := (hH'_old _ _ b0.isLt z10.isLt).1 hadj1
        have h2 := (hH'_old _ _ b0.isLt z20.isLt).1 hadj2
        exact congrArg liftEmb (st.P.hmatch_B ⟨i.val, h⟩ b0 hb0 z10 hz10 z20 hz20 h1 h2)
      · have get_i : ∀ z ∈ Z_new, H'.Adj b z → ∃ j : Fin S.card, emb z = e₁ j ∧ emb b = e₂ (π j) := by
          intro z hz hadj
          rcases hH'_adj_cases b z hadj with ⟨hb_lt, _, _⟩ | (⟨_, hzB⟩ | ⟨hzA, _⟩) | (⟨_, _, j, h1, h2⟩ | ⟨_, hbZ, _⟩)
          · have := (mem_filter.1 hb).2.1; omega
          · have hz_m := ((mem_embedZ_iff _ _ _).1 hz).1; have := (mem_filter.1 hzB).2.1; have := st.hm_le; omega
          · have hz_m := ((mem_embedZ_iff _ _ _).1 hz).1; have := (mem_filter.1 hzA).2.1; have := st.hm_le; omega
          · exact ⟨j, h1, h2⟩
          · have hb_m := ((mem_embedZ_iff _ _ _).1 hbZ).1; have := (mem_filter.1 hb).2.1; have := st.hm_le; omega
        obtain ⟨j1, hj1z, hj1b⟩ := get_i z₁ hz₁ hadj1
        obtain ⟨j2, hj2z, hj2b⟩ := get_i z₂ hz₂ hadj2
        have hj : j1 = j2 := π.injective (e₂.injective (hj1b.symm.trans hj2b))
        exact emb.injective (hj1z.trans (hj ▸ hj2z.symm))
    hmatch_Z := fun i z hz b₁ hb₁ b₂ hb₂ hadj1 hadj2 => by
      dsimp only [B', Zi'] at hz hb₁ hb₂
      split_ifs at hz hb₁ hb₂ with h
      · rcases mem_map.1 hz with ⟨z0, hz0, rfl⟩
        rcases mem_map.1 hb₁ with ⟨b10, hb10, rfl⟩
        rcases mem_map.1 hb₂ with ⟨b20, hb20, rfl⟩
        have h1 := (hH'_old _ _ b10.isLt z0.isLt).1 hadj1
        have h2 := (hH'_old _ _ b20.isLt z0.isLt).1 hadj2
        exact congrArg liftEmb (st.P.hmatch_Z ⟨i.val, h⟩ z0 hz0 b10 hb10 b20 hb20 h1 h2)
      · have get_i : ∀ b ∈ B_new, H'.Adj b z → ∃ j : Fin S.card, emb z = e₁ j ∧ emb b = e₂ (π j) := by
          intro b hb hadj
          rcases hH'_adj_cases b z hadj with ⟨hb_lt, _, _⟩ | (⟨_, hzB⟩ | ⟨hzA, _⟩) | (⟨_, _, j, h1, h2⟩ | ⟨_, hbZ, _⟩)
          · have := (mem_filter.1 hb).2.1; omega
          · have hz_m := ((mem_embedZ_iff _ _ _).1 hz).1; have := (mem_filter.1 hzB).2.1; have := st.hm_le; omega
          · have hz_m := ((mem_embedZ_iff _ _ _).1 hz).1; have := (mem_filter.1 hzA).2.1; have := st.hm_le; omega
          · exact ⟨j, h1, h2⟩
          · have hb_m := ((mem_embedZ_iff _ _ _).1 hbZ).1; have := (mem_filter.1 hb).2.1; have := st.hm_le; omega
        obtain ⟨j1, hj1z, hj1b⟩ := get_i b₁ hb₁ hadj1
        obtain ⟨j2, hj2z, hj2b⟩ := get_i b₂ hb₂ hadj2
        have hj : j1 = j2 := e₁.injective (hj1z.symm.trans hj2z)
        exact emb.injective (hj1b.trans (hj ▸ hj2b.symm))
    hright_deg := fun i b hb => by
      dsimp only [A', B'] at hb ⊢
      split_ifs at hb ⊢ with h
      · rcases mem_map.1 hb with ⟨b0, hb0, rfl⟩
        have hsub : H'.neighborFinset (liftEmb b0) ∩ (st.P.A ⟨i.val, h⟩).map liftEmb ⊆
            (st.P.H.neighborFinset b0 ∩ st.P.A ⟨i.val, h⟩).map liftEmb := by
          intro v hv
          rcases mem_inter.1 hv with ⟨hnb, hvA⟩
          rcases mem_map.1 hvA with ⟨a0, ha0, rfl⟩
          exact mem_map.2 ⟨a0, mem_inter.2 ⟨(st.P.H.mem_neighborFinset _ _).2
            ((hH'_old _ _ b0.isLt a0.isLt).1 ((H'.mem_neighborFinset _ _).1 hnb)), ha0⟩, rfl⟩
        exact (card_le_card hsub).trans (by rw [card_map]; exact st.P.hright_deg ⟨i.val, h⟩ b0 hb0)
      · exact (hB_new_deg b hb).1.le
    hpiece_pcs := fun i => by
      generalize hS_p : A' i ∪ B' i = S_p
      by_cases h : i.val < st.s
      · have hS_eq : S_p = (st.P.A ⟨i.val, h⟩).map liftEmb ∪ (st.P.B ⟨i.val, h⟩).map liftEmb := by
          rw [← hS_p]; simp only [A', B', h, ↓reduceDIte]
        subst hS_eq
        let f : ((st.P.A ⟨i.val, h⟩).map liftEmb ∪ (st.P.B ⟨i.val, h⟩).map liftEmb : Finset (Fin n')) ↪
            (st.P.A ⟨i.val, h⟩ ∪ st.P.B ⟨i.val, h⟩ : Finset (Fin st.n)) :=
          ⟨fun x =>
            have hx_lt : x.1.val < st.n := by
              rcases mem_union.1 x.2 with h1 | h1 <;> rcases mem_map.1 h1 with ⟨u, _, hu⟩ <;>
              · rw [← hu]; exact u.isLt
            ⟨⟨x.1.val, hx_lt⟩, by
              rcases mem_union.1 x.2 with h1 | h1 <;> rcases mem_map.1 h1 with ⟨u, hu, hu'⟩
              · have hux : (⟨x.1.val, hx_lt⟩ : Fin st.n) = u :=
                  Fin.ext (by have := congrArg Fin.val hu'; dsimp [liftEmb] at this; exact this.symm)
                exact mem_union_left _ (hux.symm ▸ hu)
              · have hux : (⟨x.1.val, hx_lt⟩ : Fin st.n) = u :=
                  Fin.ext (by have := congrArg Fin.val hu'; dsimp [liftEmb] at this; exact this.symm)
                exact mem_union_right _ (hux.symm ▸ hu)⟩,
           fun x y hxy => Subtype.ext (Fin.ext (by simpa using congrArg (fun z => z.1.val) hxy))⟩
        have hcomap : H'.induce (((st.P.A ⟨i.val, h⟩).map liftEmb ∪ (st.P.B ⟨i.val, h⟩).map liftEmb : Finset (Fin n')) : Set (Fin n')) =
            (st.P.H.induce ((st.P.A ⟨i.val, h⟩ ∪ st.P.B ⟨i.val, h⟩ : Finset (Fin st.n)) : Set (Fin st.n))).comap f := by
          ext x y
          have hx_lt : x.1.val < st.n := by
            rcases mem_union.1 x.2 with h1 | h1 <;> rcases mem_map.1 h1 with ⟨u, _, hu⟩ <;>
            · rw [← hu]; exact u.isLt
          have hy_lt : y.1.val < st.n := by
            rcases mem_union.1 y.2 with h1 | h1 <;> rcases mem_map.1 h1 with ⟨u, _, hu⟩ <;>
            · rw [← hu]; exact u.isLt
          exact hH'_old x.1 y.1 hx_lt hy_lt
        rw [hcomap]
        exact pathCoverSparse_comap (st.P.hpiece_pcs ⟨i.val, h⟩) f
      · have hS_eq : S_p = A_new ∪ B_new := by
          rw [← hS_p]; simp only [A', B', h, ↓reduceDIte]
        subst hS_eq
        -- `H'.induce (A_new ∪ B_new)` embeds into `liftGraph (Nat.le_add_right G.n pad) G.G`
        let f : (A_new ∪ B_new : Finset (Fin n')) ↪ Fin (G.n + pad) :=
          ⟨fun x => ⟨(emb x.1).val - st.n, by
            have := (emb x.1).isLt; omega⟩,
           fun x y hxy => by
            have hx_ge : st.n ≤ (emb x.1).val := by
              have hx' : st.n ≤ x.1.val := by
                rcases mem_union.1 x.2 with h1 | h1 <;> exact (mem_filter.1 h1).2.1
              have := (hemb_lt_iff x.1).not.2 (by omega); omega
            have hy_ge : st.n ≤ (emb y.1).val := by
              have hy' : st.n ≤ y.1.val := by
                rcases mem_union.1 y.2 with h1 | h1 <;> exact (mem_filter.1 h1).2.1
              have := (hemb_lt_iff y.1).not.2 (by omega); omega
            have hval := congrArg Fin.val hxy; dsimp at hval
            exact Subtype.ext (emb.injective (Fin.ext (by omega)))⟩
        have hcomap : H'.induce ((A_new ∪ B_new : Finset (Fin n')) : Set (Fin n')) =
            (liftGraph (Nat.le_add_right G.n pad) G.G).comap f := by
          ext x y
          have hx_ge : st.n ≤ x.1.val := by
            rcases mem_union.1 x.2 with h1 | h1 <;> exact (mem_filter.1 h1).2.1
          have hy_ge : st.n ≤ y.1.val := by
            rcases mem_union.1 y.2 with h1 | h1 <;> exact (mem_filter.1 h1).2.1
          have hex_ge : st.n ≤ (emb x.1).val := by have := (hemb_lt_iff x.1).not.2 (by omega); omega
          have hey_ge : st.n ≤ (emb y.1).val := by have := (hemb_lt_iff y.1).not.2 (by omega); omega
          constructor
          · intro hadj
            change (G₀ ⊔ M_graph).Adj (emb x.1) (emb y.1) at hadj
            rcases hadj with (⟨h1, _, _⟩ | ⟨_, h2, _, h4, hadjG⟩) | (⟨j, h1, _⟩ | ⟨j, h1, _⟩)
            · omega
            · refine ⟨by change (emb x.1).val - st.n < G.n; omega,
                      by change (emb y.1).val - st.n < G.n; omega, hadjG⟩
            · have : (emb x.1).val < st.n := by rw [h1]; change (eqS j).1.val < st.n; have := (eqS j).1.isLt; have := st.hm_le; omega
              omega
            · have : (emb y.1).val < st.n := by rw [h1]; change (eqS j).1.val < st.n; have := (eqS j).1.isLt; have := st.hm_le; omega
              omega
          · rintro ⟨hxG, hyG, hadjG⟩
            change (emb x.1).val - st.n < G.n at hxG
            change (emb y.1).val - st.n < G.n at hyG
            change (G₀ ⊔ M_graph).Adj (emb x.1) (emb y.1)
            left; right
            exact ⟨hex_ge, by omega, hey_ge, by omega, hadjG⟩
        rw [hcomap]
        exact pathCoverSparse_comap (pathCoverSparse_liftGraph (Nat.le_add_right G.n pad)
          (by unfold τ_param; positivity) (C_param_pos (by omega)).le G.hpc) f
    hdist := fun i z₁ hz₁ z₂ hz₂ hne w hsupp => by
      have hwalk_old : ∀ (a b : Fin n') (p : H'.Walk a b)
          (hp : ∀ v ∈ p.support, v.val < st.n),
          ∃ p₀ : st.P.H.Walk ⟨a.val, hp a p.start_mem_support⟩
            ⟨b.val, hp b p.end_mem_support⟩,
            p₀.length = p.length ∧
            ∀ v ∈ p₀.support, liftEmb v ∈ p.support := by
        intro a b p hp
        induction p with
        | nil => exact ⟨Walk.nil, rfl, fun v hv => by
            simp only [Walk.support_nil, List.mem_singleton] at hv ⊢
            subst hv; exact Fin.ext rfl⟩
        | cons hab p' ihW =>
          have ha : _ < st.n := hp _ (Walk.start_mem_support _)
          have hb : _ < st.n := hp _ (List.mem_cons_of_mem _ (Walk.start_mem_support _))
          have hab0 := (hH'_old _ _ ha hb).1 hab
          obtain ⟨p₀, hlen, hsup⟩ := ihW (fun v hv => hp v (List.mem_cons_of_mem _ hv))
          refine ⟨Walk.cons hab0 p₀, by simp [hlen], fun v hv => ?_⟩
          rw [Walk.support_cons] at hv ⊢
          rcases List.mem_cons.1 hv with rfl | hv'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hsup v hv')
      have hall_lt : ∀ v ∈ w.support, v.val < st.n := by
        intro v hv
        rcases mem_union.1 (hsupp v hv) with hvZ | hvU
        · exact lt_of_lt_of_le ((mem_embedZ_iff _ _ _).1 hvZ).1 st.hm_le
        · rcases mem_biUnion.1 hvU with ⟨r, hr, hvr⟩
          have hr_lt : r.val < st.s := by have := (mem_filter.1 hr).2; omega
          dsimp only [A', B'] at hvr; simp only [hr_lt, ↓reduceDIte] at hvr
          rcases mem_union.1 hvr with h | h <;> rcases mem_map.1 h with ⟨u, _, rfl⟩ <;> exact u.isLt
      obtain ⟨w₀, hlen, hsup0⟩ := hwalk_old z₁ z₂ w hall_lt
      rw [← hlen]
      dsimp only [Zi'] at hz₁ hz₂
      split_ifs at hz₁ hz₂ with h
      · rcases mem_map.1 hz₁ with ⟨z10, hz10, hz1eq⟩
        rcases mem_map.1 hz₂ with ⟨z20, hz20, hz2eq⟩
        have h1e : (⟨z₁.val, hall_lt z₁ w.start_mem_support⟩ : Fin st.n) = z10 :=
          Fin.ext (by simpa [liftEmb] using congrArg Fin.val hz1eq.symm)
        have h2e : (⟨z₂.val, hall_lt z₂ w.end_mem_support⟩ : Fin st.n) = z20 :=
          Fin.ext (by simpa [liftEmb] using congrArg Fin.val hz2eq.symm)
        have hne0 : z10 ≠ z20 := fun heq => hne (hz1eq.symm.trans (heq ▸ hz2eq))
        have hsupp0 : ∀ v ∈ w₀.support, v ∈ st.P.Z ∪
            (univ.filter fun r : Fin st.s => r.val < i.val).biUnion (fun r => st.P.A r ∪ st.P.B r) := by
          intro v hv
          rcases mem_union.1 (hsupp (liftEmb v) (hsup0 v hv)) with hvZ | hvU
          · apply mem_union_left
            rw [hZ'_eq, mem_map] at hvZ
            rcases hvZ with ⟨u, hu, heq⟩; exact (liftEmb.injective heq) ▸ hu
          · apply mem_union_right
            rcases mem_biUnion.1 hvU with ⟨r, hr, hvr⟩
            have hr_lt : r.val < i.val := (mem_filter.1 hr).2
            have hr_s : r.val < st.s := lt_trans hr_lt h
            dsimp only [A', B'] at hvr; simp only [hr_s, ↓reduceDIte] at hvr
            refine mem_biUnion.2 ⟨⟨r.val, hr_s⟩, mem_filter.2 ⟨mem_univ _, hr_lt⟩, ?_⟩
            rcases mem_union.1 hvr with hA | hB
            · rcases mem_map.1 hA with ⟨u, hu, heq⟩; exact mem_union_left _ ((liftEmb.injective heq) ▸ hu)
            · rcases mem_map.1 hB with ⟨u, hu, heq⟩; exact mem_union_right _ ((liftEmb.injective heq) ▸ hu)
        exact st.P.hdist ⟨i.val, h⟩ z10 hz10 z20 hz20 hne0 (w₀.copy h1e h2e) (by
          intro v hv; rw [Walk.support_copy] at hv; exact hsupp0 v hv) |> fun hgt => by
            simpa [Walk.length_copy] using hgt
      · rcases (mem_embedZ_iff _ _ _).1 hz₁ with ⟨hz1m, hz1S⟩
        rcases (mem_embedZ_iff _ _ _).1 hz₂ with ⟨hz2m, hz2S⟩
        have hne_m : (⟨z₁.val, hz1m⟩ : Fin m) ≠ ⟨z₂.val, hz2m⟩ := fun heq =>
          hne (Fin.ext (by simpa using congrArg Fin.val heq))
        exact hS_dist _ hz1S _ hz2S hne_m w₀
    hloc_before := fun i W hWsub hW1 hWle => by
      have hall_lt : ∀ v ∈ W, v.val < st.n := by
        intro v hv
        rcases mem_union.1 (hWsub hv) with hvZ | hvU
        · exact lt_of_lt_of_le ((mem_embedZ_iff _ _ _).1 hvZ).1 st.hm_le
        · rcases mem_biUnion.1 hvU with ⟨r, hr, hvr⟩
          have hr_lt : r.val < st.s := by have := (mem_filter.1 hr).2; omega
          dsimp only [A', B'] at hvr; simp only [hr_lt, ↓reduceDIte] at hvr
          rcases mem_union.1 hvr with h | h <;> rcases mem_map.1 h with ⟨u, _, rfl⟩ <;> exact u.isLt
      let W₀ : Finset (Fin st.n) := univ.filter fun u => liftEmb u ∈ W
      have hW_map : W₀.map liftEmb = W := by
        ext v; simp only [mem_map, W₀, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact hu
        · intro hv; exact ⟨⟨v.val, hall_lt v hv⟩, hv, Fin.ext rfl⟩
      have hW0_card : W₀.card = W.card := by rw [← card_map liftEmb, hW_map]
      have hEdge_eq : inducedEdgeCount H' W = inducedEdgeCount st.P.H W₀ := by
        unfold inducedEdgeCount
        have himg : Sym2.map liftEmb '' inducedEdgeSet st.P.H W₀ = inducedEdgeSet H' W := by
          ext e; simp only [Set.mem_image]
          constructor
          · rintro ⟨e0, ⟨he0, hWe0⟩, rfl⟩
            induction e0 using Sym2.ind with
            | _ u v =>
              refine ⟨(hH'_old _ _ u.isLt v.isLt).2 he0, fun x hx => ?_⟩
              change x ∈ s(liftEmb u, liftEmb v) at hx
              rw [Sym2.mem_iff] at hx
              rcases hx with rfl | rfl
              · exact (mem_filter.1 (hWe0 u (Sym2.mem_mk_left _ _))).2
              · exact (mem_filter.1 (hWe0 v (Sym2.mem_mk_right _ _))).2
          · rintro ⟨he, hWe⟩
            induction e using Sym2.ind with
            | _ u v =>
              have hu : u.val < st.n := hall_lt u (hWe u (Sym2.mem_mk_left _ _))
              have hv : v.val < st.n := hall_lt v (hWe v (Sym2.mem_mk_right _ _))
              refine ⟨s(⟨u.val, hu⟩, ⟨v.val, hv⟩), ⟨(hH'_old u v hu hv).1 he, ?_⟩, ?_⟩
              · intro x hx; rw [Sym2.mem_iff] at hx
                rcases hx with rfl | rfl
                · exact mem_filter.2 ⟨mem_univ _, hWe u (Sym2.mem_mk_left _ _)⟩
                · exact mem_filter.2 ⟨mem_univ _, hWe v (Sym2.mem_mk_right _ _)⟩
              · change s(liftEmb ⟨u.val, hu⟩, liftEmb ⟨v.val, hv⟩) = s(u, v)
                rfl
        rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective liftEmb.injective)]
      rw [hEdge_eq, ← hW0_card]
      dsimp only [A'] at hWle
      split_ifs at hWle with h
      · rw [card_map] at hWle
        have hW0_sub : W₀ ⊆ st.P.Z ∪
            (univ.filter fun r : Fin st.s => r.val < i.val).biUnion (fun r => st.P.A r ∪ st.P.B r) := by
          intro v hv
          have hvW : liftEmb v ∈ W := (mem_filter.1 hv).2
          rcases mem_union.1 (hWsub hvW) with hvZ | hvU
          · apply mem_union_left
            rw [hZ'_eq, mem_map] at hvZ
            rcases hvZ with ⟨u, hu, heq⟩; exact (liftEmb.injective heq) ▸ hu
          · apply mem_union_right
            rcases mem_biUnion.1 hvU with ⟨r, hr, hvr⟩
            have hr_lt : r.val < i.val := (mem_filter.1 hr).2
            have hr_s : r.val < st.s := lt_trans hr_lt h
            dsimp only [A', B'] at hvr; simp only [hr_s, ↓reduceDIte] at hvr
            refine mem_biUnion.2 ⟨⟨r.val, hr_s⟩, mem_filter.2 ⟨mem_univ _, hr_lt⟩, ?_⟩
            rcases mem_union.1 hvr with hA | hB
            · rcases mem_map.1 hA with ⟨u, hu, heq⟩; exact mem_union_left _ ((liftEmb.injective heq) ▸ hu)
            · rcases mem_map.1 hB with ⟨u, hu, heq⟩; exact mem_union_right _ ((liftEmb.injective heq) ▸ hu)
        exact st.P.hloc_before ⟨i.val, h⟩ W₀ hW0_sub (by omega) (by omega)
      · rw [hA_new_card] at hWle
        have hW0_le_div : W₀.card ≤ m / st.x := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < st.x)]
          calc W₀.card * st.x = W.card * st.x := by rw [hW0_card]
            _ ≤ (8 * D * C_nat k * (m / st.x ^ 2)) * st.x := Nat.mul_le_mul_right _ hWle
            _ ≤ (st.x * (m / st.x ^ 2)) * st.x :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hx_8DC)
            _ = st.x ^ 2 * (m / st.x ^ 2) := by ring
            _ ≤ m := Nat.mul_div_le m (st.x ^ 2)
        have hsp := st.hloc W₀ (by omega) hW0_le_div
        have hσ_le : st.σ ≤ η_param D k := by
          have hpos : 0 ≤ 2 / (st.x : ℝ) := by positivity
          linarith only [hpos, st.hσ_le]
        have hW0_pos : (0 : ℝ) ≤ (W₀.card : ℝ) := by positivity
        nlinarith only [hsp, hσ_le, hW0_pos]
  }
  -- Build `st' : BuildState D k R X m`
  set x' : ℕ := fastGrow 0 xMid
  have hx'_ge_8sq : 8 * xMid ^ 2 ≤ x' := eight_sq_le_fastGrow_zero (by omega)
  have hx'_le_succ : x' ≤ fastGrow (a_param (k - 1) + 1) st.x :=
    fastGrow_zero_mul_le_succ (by omega)
  have hx_le_x' : st.x ≤ x' := hxMid_ge_x.trans (le_fastGrow 0 xMid)
  let st' : BuildState D k R X m := {
    n := n'
    hm_le := st.hm_le.trans hle_n
    s := st.s + 1
    P := P'
    hZ_eq := rfl
    hV_cov := fun v => by
      by_cases hv : v.val < st.n
      · have h0 := st.hV_cov ⟨v.val, hv⟩
        rcases mem_union.1 h0 with hZ | hU
        · apply mem_union_left
          rw [show P'.Z = st.P.Z.map liftEmb from hZ'_eq]
          exact mem_map.2 ⟨⟨v.val, hv⟩, hZ, Fin.ext rfl⟩
        · apply mem_union_right
          rcases mem_biUnion.1 hU with ⟨i, _, hi⟩
          refine mem_biUnion.2 ⟨⟨i.val, by omega⟩, mem_univ _, ?_⟩
          have hlt : i.val < st.s := i.isLt
          change v ∈ A' ⟨i.val, by omega⟩ ∪ B' ⟨i.val, by omega⟩
          dsimp only [A', B']; simp only [hlt, ↓reduceDIte]
          rcases mem_union.1 hi with hA | hB
          · exact mem_union_left _ (mem_map.2 ⟨⟨v.val, hv⟩, hA, Fin.ext rfl⟩)
          · exact mem_union_right _ (mem_map.2 ⟨⟨v.val, hv⟩, hB, Fin.ext rfl⟩)
      · apply mem_union_right
        refine mem_biUnion.2 ⟨⟨st.s, by omega⟩, mem_univ _, ?_⟩
        change v ∈ A' ⟨st.s, by omega⟩ ∪ B' ⟨st.s, by omega⟩
        dsimp only [A', B']; simp only [lt_irrefl, ↓reduceDIte]
        by_cases hlt : (emb v).val < st.n + G.n
        · have hAB : (⟨(emb v).val - st.n, by omega⟩ : Fin G.n) ∈ G.A ∨
                     (⟨(emb v).val - st.n, by omega⟩ : Fin G.n) ∈ G.B := by
            rw [← mem_union, G.hcov]; exact mem_univ _
          rcases hAB with hA | hB
          · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, by omega, fun _ => hA⟩)
          · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, by omega, hlt, hB⟩)
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, by omega, fun h => absurd h hlt⟩)
    hright_exact := fun i b hb => by
      change b ∈ B' i at hb
      dsimp only [B'] at hb
      split_ifs at hb with h
      · rcases mem_map.1 hb with ⟨b0, hb0, rfl⟩
        have hmap : (st.P.H.neighborFinset b0).map liftEmb = H'.neighborFinset (liftEmb b0) := by
          ext v; simp only [mem_map, SimpleGraph.mem_neighborFinset]
          constructor
          · rintro ⟨u0, hu0, rfl⟩
            exact (hH'_old _ _ b0.isLt u0.isLt).2 hu0
          · intro hbv
            rcases hH'_adj_cases (liftEmb b0) v hbv with ⟨_, hv, h0⟩ | (⟨hbA, _⟩ | ⟨_, hbB⟩) | (⟨hbB, _, _⟩ | ⟨_, hbZ, _⟩)
            · exact ⟨⟨v.val, hv⟩, h0, Fin.ext rfl⟩
            · have hge := (mem_filter.1 hbA).2.1; change st.n ≤ b0.val at hge; have := b0.isLt; omega
            · have hge := (mem_filter.1 hbB).2.1; change st.n ≤ b0.val at hge; have := b0.isLt; omega
            · have hge := (mem_filter.1 hbB).2.1; change st.n ≤ b0.val at hge; have := b0.isLt; omega
            · exfalso
              have hbZ0 : b0 ∈ st.P.Z := by
                have := (mem_embedZ_iff _ _ _).1 hbZ
                rw [st.hZ_eq, mem_embedZ_iff]; exact ⟨this.1, mem_univ _⟩
              exact disjoint_left.1 (st.P.hdisj_ZB ⟨i.val, h⟩) hbZ0 hb0
        change (H'.neighborFinset (liftEmb b0)).card = k
        rw [← hmap, card_map]
        exact st.hright_exact ⟨i.val, h⟩ b0 hb0
      · exact (hB_new_deg b hb).2
    x := x'
    σ := st.σ + 1 / (xMid : ℝ)
    delCount := st.delCount + D_del.card
    totAdded := st.totAdded + S.card
    hx_ge := st.hx_ge.trans hx_le_x'
    hσ_ge := by
      have h0 : (0 : ℝ) ≤ 1 / (xMid : ℝ) := by positivity
      have hσ := st.hσ_ge
      linarith only [h0, hσ]
    hσ_le := by
      have hx_posR : (0 : ℝ) < (st.x : ℝ) := by positivity
      have hx'_posR : (0 : ℝ) < (x' : ℝ) := by
        have : 0 < x' := by omega
        exact_mod_cast this
      have h1 : 1 / (xMid : ℝ) ≤ 1 / (st.x : ℝ) :=
        one_div_le_one_div_of_le hx_posR (by exact_mod_cast hxMid_ge_x)
      have h2x_le_x' : 2 * (st.x : ℝ) ≤ (x' : ℝ) := by
        have : 2 * st.x ≤ x' := by nlinarith only [hx'_ge_8sq, hxMid_ge_x, hx_500]
        have hR : ((2 * st.x : ℕ) : ℝ) ≤ (x' : ℝ) := by exact_mod_cast this
        push_cast at hR; exact hR
      have h2 : 2 / (x' : ℝ) ≤ 1 / (st.x : ℝ) := by
        rw [div_le_div_iff₀ hx'_posR hx_posR]; linarith only [h2x_le_x']
      have hσ := st.hσ_le
      have hsum : 1 / (st.x : ℝ) + 1 / (st.x : ℝ) = 2 / (st.x : ℝ) := by ring
      linarith only [h1, h2, hσ, hsum]
    hdeg := fun v => by
      have hsub : (H'.neighborFinset v).map emb ⊆ (G₀.neighborFinset (emb v)) ∪ (M_graph.neighborFinset (emb v)) := by
        intro w hw
        rcases mem_map.1 hw with ⟨u, hu, rfl⟩
        rcases (H'.mem_neighborFinset v u).1 hu with h1 | h2
        · exact mem_union_left _ ((G₀.mem_neighborFinset _ _).2 h1)
        · exact mem_union_right _ ((M_graph.mem_neighborFinset _ _).2 h2)
      have hM_le1 : (M_graph.neighborFinset (emb v)).card ≤ 1 := by
        by_contra hgt
        push Not at hgt
        obtain ⟨w1, hw1, w2, hw2, hne⟩ := one_lt_card.1 hgt
        have h1 := (M_graph.mem_neighborFinset _ _).1 hw1
        have h2 := (M_graph.mem_neighborFinset _ _).1 hw2
        rcases h1 with ⟨i1, ha1, hb1⟩ | ⟨i1, ha1, hb1⟩ <;> rcases h2 with ⟨i2, ha2, hb2⟩ | ⟨i2, ha2, hb2⟩
        · exact hne (hb1.trans (congrArg (fun t => e₂ (π t)) (e₁.injective (ha1.symm.trans ha2)) ▸ hb2.symm))
        · exact disjoint_left.1 hdisj_e (mem_image.2 ⟨i1, mem_univ _, ha1.symm⟩)
            (mem_image.2 ⟨π i2, mem_univ _, hb2.symm⟩)
        · exact disjoint_left.1 hdisj_e (mem_image.2 ⟨i2, mem_univ _, ha2.symm⟩)
            (mem_image.2 ⟨π i1, mem_univ _, hb1.symm⟩)
        · exact hne (ha1.trans (congrArg e₁ (π.injective (e₂.injective (hb1.symm.trans hb2))) ▸ ha2.symm))
      calc (H'.neighborFinset v).card = ((H'.neighborFinset v).map emb).card := (card_map _).symm
        _ ≤ (G₀.neighborFinset (emb v) ∪ M_graph.neighborFinset (emb v)).card := card_le_card hsub
        _ ≤ (G₀.neighborFinset (emb v)).card + (M_graph.neighborFinset (emb v)).card := card_union_le _ _
        _ ≤ xMid + 1 := Nat.add_le_add (hdeg_G₀ (emb v)) hM_le1
        _ ≤ x' := by nlinarith only [hx'_ge_8sq, hxMid_500]
    hloc := fun W hW1 hWle => by
      have hdisjD : Disjoint (W.map emb) D_del := by
        rw [Finset.disjoint_left]
        intro u huW huD
        rcases mem_map.1 huW with ⟨v, _, rfl⟩
        exact (mem_sdiff.1 (hemb_mem_surv v)).2 huD
      have h52 := h52_loc (W.map emb) hdisjD (by rw [card_map]; exact hW1) (by rw [card_map]; exact hWle)
      have hedge : inducedEdgeCount H' W ≤ inducedEdgeCount (G₀ ⊔ M_graph) (W.map emb) := by
        unfold inducedEdgeCount
        have hsub : Sym2.map emb '' inducedEdgeSet H' W ⊆ inducedEdgeSet (G₀ ⊔ M_graph) (W.map emb) := by
          rintro _ ⟨e, ⟨he, hWe⟩, rfl⟩
          induction e using Sym2.ind with
          | _ u v =>
            refine ⟨he, fun x hx => ?_⟩
            change x ∈ s(emb u, emb v) at hx; rw [Sym2.mem_iff] at hx
            rcases hx with rfl | rfl
            · exact mem_map.2 ⟨u, hWe u (Sym2.mem_mk_left _ _), rfl⟩
            · exact mem_map.2 ⟨v, hWe v (Sym2.mem_mk_right _ _), rfl⟩
        calc (inducedEdgeSet H' W).ncard
            = (Sym2.map emb '' inducedEdgeSet H' W).ncard :=
              (Set.ncard_image_of_injective _ (Sym2.map.injective emb.injective)).symm
          _ ≤ (inducedEdgeSet (G₀ ⊔ M_graph) (W.map emb)).ncard :=
              Set.ncard_le_ncard hsub (inducedEdgeSet_finite _ _)
      have hedgeR : (inducedEdgeCount H' W : ℝ) ≤ (inducedEdgeCount (G₀ ⊔ M_graph) (W.map emb) : ℝ) := by
        exact_mod_cast hedge
      rw [card_map] at h52
      linarith only [hedgeR, h52]
    hdel := by
      have h2x : 2 * st.x ≤ x' := by nlinarith only [hx'_ge_8sq, hxMid_ge_x, hx_500]
      have h1 : st.delCount ≤ x' / 2 := by
        have := st.hdel; omega
      omega
    hB_sum := by
      rw [Fin.sum_univ_castSucc]
      have h1 : ∑ i : Fin st.s, (P'.B i.castSucc).card = ∑ i : Fin st.s, (st.P.B i).card := by
        apply sum_congr rfl; intro i _
        change (B' i.castSucc).card = (st.P.B i).card
        dsimp only [B']; simp [i.isLt]
      have h2 : (P'.B (Fin.last st.s)).card = B_new.card := by
        change (B' (Fin.last st.s)).card = B_new.card
        dsimp only [B']; simp
      rw [h1, h2]
      have := st.hB_sum
      omega
    hA_first := fun _ => by
      change (A' ⟨0, by omega⟩).card ≤ m / X ^ 2
      dsimp only [A']
      split_ifs with h
      · rw [card_map]; exact st.hA_first h
      · rw [hA_new_card]
        have hX_pos : 0 < X ^ 2 := by
          have : 0 < X := by omega
          positivity
        exact Nat.div_le_div_left (Nat.pow_le_pow_left st.hx_ge 2) hX_pos
    hA_prev := fun _ => by
      change 2 * (m / x' ^ 2) ≤ (A' ⟨st.s + 1 - 1, by omega⟩).card
      have hnot : ¬ (st.s + 1 - 1 < st.s) := by omega
      dsimp only [A']; simp only [hnot, ↓reduceDIte, hA_new_card]
      rw [Nat.le_div_iff_mul_le (by positivity)]
      have h2x : 2 * st.x ≤ x' := by nlinarith only [hx'_ge_8sq, hxMid_ge_x, hx_500]
      have h4 : 4 * st.x ^ 2 ≤ x' ^ 2 := by nlinarith only [h2x]
      calc 2 * (m / x' ^ 2) * st.x ^ 2 ≤ (4 * st.x ^ 2) * (m / x' ^ 2) := by
            have : 2 * (m / x' ^ 2) * st.x ^ 2 = (2 * st.x ^ 2) * (m / x' ^ 2) := by ring
            rw [this]; exact Nat.mul_le_mul_right _ (by omega)
        _ ≤ x' ^ 2 * (m / x' ^ 2) := Nat.mul_le_mul_right _ h4
        _ ≤ m := Nat.mul_div_le m (x' ^ 2)
  }
  refine ⟨st', ?_, hx'_le_succ, rfl⟩
  exact {
    hle := hle_n
    hsub := by intro a b h; exact (hH'_old a b h.1 h.2.1).2 h.2.2
    hnew_exit := fun a b hab hnot ha => by
      rcases hH'_adj_cases a b hab with ⟨ha', hb', h0⟩ | (⟨haA, _⟩ | ⟨_, haB⟩) | (⟨haB, _, _⟩ | ⟨hbB, haZ, _⟩)
      · exact absurd ⟨ha', hb', h0⟩ hnot
      · have := (mem_filter.1 haA).2.1; omega
      · have := (mem_filter.1 haB).2.1; omega
      · have := (mem_filter.1 haB).2.1; omega
      · exact ⟨(mem_embedZ_iff _ _ _).1 haZ, (mem_filter.1 hbB).2.1⟩
    hmono_x := hx_le_x'
  }

set_option maxHeartbeats 400000 in
/-- **DFS Tree Step**: given a subset `S ⊆ Z` with pairwise distances `> D_dist k j` in `st.P.H`
and `j + rem = d_param k`, recursively partition `S` into balanced distance-`> K_param k` color
classes and attach a `(k - 1)`-piece at each leaf. -/
lemma dfs_tree_step {D k R X m : ℕ}
    (hD : 32 ≤ D) (hk2 : 2 ≤ k) (hkD : k ≤ D) (hR : 2 ≤ R)
    (hX : max (2 ^ (D ^ 5)) (8 * R) ≤ X)
    (ih : ∀ (R' X' M' : ℕ), 2 ≤ R' → max (2 ^ (D ^ 5)) (8 * R') ≤ X' →
      (fastGrow (a_param (k - 1)) X') ^ 3 ≤ M' → Nonempty (Prop51Graph D (k - 1) R' X' M')) :
    ∀ (rem j : ℕ), j + rem = d_param k →
    ∀ (st : BuildState D k R X m) (S : Finset (Fin m)),
      st.totAdded + S.card ≤ 3 * R * m →
      m / st.x ≤ S.card →
      (∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ →
        ∀ w : st.P.H.Walk (Fin.castLE st.hm_le z₁) (Fin.castLE st.hm_le z₂),
          D_dist k j < w.length) →
      (fastGrow (a_param (k - 1) + 2 * rem + 1) st.x) ^ 4 ≤ m →
      ∃ st' : BuildState D k R X m,
        Extends st st' S ∧
        st'.x ≤ fastGrow (a_param (k - 1) + 2 * rem + 1) st.x ∧
        st'.totAdded = st.totAdded + S.card := by
  intro rem
  induction rem with
  | zero =>
    intro j hj st S hT hS_lb hS_dist hm_big
    have hj_eq : j = d_param k := by omega
    subst hj_eq
    have hD_eq : D_dist k (d_param k) = K_param k := D_dist_at_d_param k
    have hS_dist' : ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ →
        ∀ w : st.P.H.Walk (Fin.castLE st.hm_le z₁) (Fin.castLE st.hm_le z₂),
          K_param k < w.length := fun z₁ hz₁ z₂ hz₂ hne w => hD_eq ▸ hS_dist z₁ hz₁ z₂ hz₂ hne w
    have ⟨h500_pow, _, _⟩ := pow_D5_bounds hD hkD
    have hx_500 : 500 ≤ st.x := (h500_pow.trans (le_trans (le_max_left _ _) hX)).trans st.hx_ge
    set y := fastGrow (a_param (k - 1) + 1) st.x
    set xG := fastGrow (a_param (k - 1)) (8 * st.x ^ 2)
    have hmul_le_y : st.x * xG ≤ y :=
      (le_fastGrow 0 (st.x * xG)).trans (fastGrow_zero_mul_le_succ (by omega : 8 ≤ st.x))
    have hxG_le_y : xG ≤ y :=
      (Nat.le_mul_of_pos_left xG (by omega : 0 < st.x)).trans hmul_le_y
    have hx_le_y : st.x ≤ y :=
      (Nat.le_mul_of_pos_right st.x (by
        have h1 : 1 ≤ 8 * st.x ^ 2 := by nlinarith only [hx_500]
        have := le_fastGrow (a_param (k - 1)) (8 * st.x ^ 2)
        omega)).trans hmul_le_y
    have hy_ge2 : 2 ≤ y := by omega
    have hm_leaf : st.x * xG ^ 3 + st.x ≤ m := by
      have h1 : st.x * xG ^ 3 ≤ y ^ 3 := by
        calc st.x * xG ^ 3 = (st.x * xG) * (xG * xG) := by ring
          _ ≤ y * (y * y) := Nat.mul_le_mul hmul_le_y (Nat.mul_le_mul hxG_le_y hxG_le_y)
          _ = y ^ 3 := by ring
      have h2 : y ^ 3 + y ≤ y ^ 4 := by
        have hy3 : y ≤ y ^ 3 := by
          calc y = y * 1 * 1 := by ring
            _ ≤ y * y * y := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
            _ = y ^ 3 := by ring
        calc y ^ 3 + y ≤ y ^ 3 + y ^ 3 := Nat.add_le_add_left hy3 _
          _ = 2 * y ^ 3 := by ring
          _ ≤ y * y ^ 3 := Nat.mul_le_mul_right _ hy_ge2
          _ = y ^ 4 := by ring
      have h3 : y ^ 4 ≤ m := by simpa [y] using hm_big
      omega
    have hleaf := leaf_attach_step hD hk2 hkD hR hX ih st (by omega) S hS_lb hS_dist' hm_leaf
    simpa using hleaf
  | succ rem ih_rem =>
    intro j hj st S hT hS_lb hS_dist hm_big
    have ⟨h500_pow, _, _⟩ := pow_D5_bounds hD hkD
    have hpow_le_X : 2 ^ (D ^ 5) ≤ X := le_trans (le_max_left _ _) hX
    have hx_500 : 500 ≤ st.x := (h500_pow.trans hpow_le_X).trans st.hx_ge
    set ℓ : ℕ := (st.x + 1) ^ (K_param k + 1)
    have hℓ_pos : 1 ≤ ℓ := Nat.one_le_pow _ _ (by omega)
    have hK_le_x : K_param k + 1 ≤ st.x :=
      ((K_param_succ_le_pow hD hkD).trans hpow_le_X).trans st.hx_ge
    have hℓ_le_F0 : ℓ ≤ fastGrow 0 st.x :=
      pow_succ_le_fastGrow_zero (by omega) hK_le_x
    -- Conflict graph on `Fin m`: edges join distinct vertices at distance `≤ K_param k` in `st.P.H`
    let G_conf : SimpleGraph (Fin m) := {
      Adj := fun u v => u ≠ v ∧ ∃ w : st.P.H.Walk (Fin.castLE st.hm_le u) (Fin.castLE st.hm_le v),
        w.length ≤ K_param k
      symm := ⟨fun _ _ ⟨hne, w, hw⟩ => ⟨hne.symm, w.reverse, by simpa using hw⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩
    }
    have hconf_deg : ∀ v ∈ S, (G_conf.neighborFinset v ∩ S).card < ℓ := by
      intro v _
      have hsub : (G_conf.neighborFinset v ∩ S).map (Fin.castLEEmb st.hm_le) ⊆
          distBall st.P.H (Fin.castLE st.hm_le v) (K_param k) := by
        intro u hu
        rcases mem_map.1 hu with ⟨z, hz, rfl⟩
        rcases (G_conf.mem_neighborFinset v z).1 (mem_inter.1 hz).1 with ⟨_, w, hw⟩
        exact mem_filter.2 ⟨mem_univ _, w, hw⟩
      have hcard_le : (G_conf.neighborFinset v ∩ S).card ≤ (st.x + 1) ^ (K_param k) := by
        calc (G_conf.neighborFinset v ∩ S).card
            = ((G_conf.neighborFinset v ∩ S).map (Fin.castLEEmb st.hm_le)).card := (card_map _).symm
          _ ≤ (distBall st.P.H (Fin.castLE st.hm_le v) (K_param k)).card := card_le_card hsub
          _ ≤ (st.x + 1) ^ (K_param k) := distBall_card_le st.P.H st.hdeg _ (K_param k)
      have hlt : (st.x + 1) ^ (K_param k) < (st.x + 1) ^ (K_param k + 1) := by
        rw [pow_succ]
        have hpos : 0 < (st.x + 1) ^ (K_param k) := by positivity
        nlinarith only [hpos, hx_500]
      exact lt_of_le_of_lt hcard_le hlt
    obtain ⟨c, hc_proper, hc_bal⟩ := balanced_coloring G_conf S ℓ hℓ_pos (fun v hv => by convert hconf_deg v hv)
    let S_cls (i : Fin ℓ) : Finset (Fin m) := S.filter fun v => c v = i
    have hS_cls_sub : ∀ i : Fin ℓ, S_cls i ⊆ S := fun i => filter_subset _ _
    have hS_cls_disj : ∀ i₁ i₂ : Fin ℓ, i₁ ≠ i₂ → Disjoint (S_cls i₁) (S_cls i₂) := by
      intro i₁ i₂ hne
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact hne ((mem_filter.1 hv1).2.symm.trans (mem_filter.1 hv2).2)
    have hS_cls_dist : ∀ (i : Fin ℓ) (u : Fin m), u ∈ S_cls i → ∀ v ∈ S_cls i, u ≠ v →
        ∀ w : st.P.H.Walk (Fin.castLE st.hm_le u) (Fin.castLE st.hm_le v), K_param k < w.length := by
      intro i u hu v hv huv w
      by_contra hle
      push Not at hle
      have hadj : G_conf.Adj u v := ⟨huv, w, hle⟩
      exact hc_proper u (hS_cls_sub i hu) v (hS_cls_sub i hv) hadj
        ((mem_filter.1 hu).2.trans (mem_filter.1 hv).2.symm)
    -- Bump `st.x` to `x₁ = F_0^[2](st.x)`
    set x₁ : ℕ := (fastGrow 0)^[2] st.x
    have hF0_ge_x : st.x ≤ fastGrow 0 st.x := le_fastGrow 0 st.x
    have hx_le_x1 : st.x ≤ x₁ := by
      change st.x ≤ fastGrow 0 (fastGrow 0 st.x)
      exact hF0_ge_x.trans (le_fastGrow 0 _)
    have h2ℓx_le_x1 : 2 * ℓ * st.x ≤ x₁ := by
      change 2 * ℓ * st.x ≤ fastGrow 0 (fastGrow 0 st.x)
      have h1 : 2 * ℓ * st.x ≤ 8 * (fastGrow 0 st.x) ^ 2 := by
        have : ℓ * st.x ≤ (fastGrow 0 st.x) * (fastGrow 0 st.x) := Nat.mul_le_mul hℓ_le_F0 hF0_ge_x
        nlinarith only [this]
      exact h1.trans (eight_sq_le_fastGrow_zero (by omega))
    let st₀ : BuildState D k R X m := bumpBuildStateX st (by omega) hx_le_x1
    have hext0 : Extends st st₀ ∅ := {
      hle := le_rfl
      hsub := fun _ _ h => h.2.2
      hnew_exit := fun a b hab hnot _ => absurd ⟨a.isLt, b.isLt, hab⟩ hnot
      hmono_x := hx_le_x1
    }
    have hS_cls_lb : ∀ i : Fin ℓ, m / x₁ ≤ (S_cls i).card := by
      intro i
      have h1 : m / x₁ ≤ m / (2 * ℓ * st.x) := Nat.div_le_div_left h2ℓx_le_x1 (by positivity)
      have h2 : m / (2 * ℓ * st.x) = (m / st.x) / (2 * ℓ) := by
        rw [Nat.div_div_eq_div_mul, mul_comm]
      have h3 : (m / st.x) / (2 * ℓ) ≤ S.card / (2 * ℓ) := Nat.div_le_div_right hS_lb
      exact (h1.trans (h2 ▸ h3)).trans (hc_bal i)
    -- Fold over color classes `0, ..., ℓ - 1`
    set fIdx : ℕ := a_param (k - 1) + 2 * rem + 1
    have htop_bound : (fastGrow fIdx)^[ℓ] x₁ ≤ fastGrow (a_param (k - 1) + 2 * (rem + 1) + 1) st.x := by
      have h := fastGrow_iter_two_step (i := fIdx) hℓ_le_F0 (by omega : 2 ≤ st.x)
      have heq : fIdx + 2 = a_param (k - 1) + 2 * (rem + 1) + 1 := by omega
      rwa [heq] at h
    let touched_r (r : ℕ) : Finset (Fin m) := (univ.filter fun i : Fin ℓ => i.val < r).biUnion S_cls
    have hfold : ∀ r : ℕ, r ≤ ℓ →
        ∃ st_r : BuildState D k R X m,
          Extends st₀ st_r (touched_r r) ∧
          st_r.x ≤ (fastGrow fIdx)^[r] x₁ ∧
          st_r.totAdded = st₀.totAdded + (touched_r r).card := by
      intro r
      induction r with
      | zero =>
        intro _
        refine ⟨st₀, ?_, le_rfl, ?_⟩
        · have he : touched_r 0 = ∅ := by
            ext v; simp [touched_r]
          rw [he]; exact Extends.refl st₀
        · have he : touched_r 0 = ∅ := by
            ext v; simp [touched_r]
          rw [he, card_empty, add_zero]
      | succ r ih_r =>
        intro hr
        obtain ⟨st_r, hext_r, hxr_le, htot_r⟩ := ih_r (by omega)
        let idx : Fin ℓ := ⟨r, by omega⟩
        have hdisj_idx : Disjoint (touched_r r) (S_cls idx) := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          rcases mem_biUnion.1 hv1 with ⟨i, hi, hvi⟩
          have hlt : i.val < r := (mem_filter.1 hi).2
          have hne : i ≠ idx := fun h => by have := congrArg Fin.val h; dsimp [idx] at this; omega
          exact disjoint_left.1 (hS_cls_disj i idx hne) hvi hv2
        have hunion_r : touched_r (r + 1) = touched_r r ∪ S_cls idx := by
          ext v; simp only [touched_r, mem_union, mem_biUnion, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, hvi⟩
            by_cases hlt : i.val < r
            · exact Or.inl ⟨i, hlt, hvi⟩
            · have hi_eq : i = idx := Fin.ext (by dsimp [idx]; omega)
              exact Or.inr (hi_eq ▸ hvi)
          · rintro (⟨i, hi, hvi⟩ | hvi)
            · exact ⟨i, by omega, hvi⟩
            · exact ⟨idx, by dsimp [idx]; omega, hvi⟩
        have hsub_S : touched_r (r + 1) ⊆ S := by
          intro v hv
          rcases mem_biUnion.1 hv with ⟨i, _, hvi⟩
          exact hS_cls_sub i hvi
        have hT_r : st_r.totAdded + (S_cls idx).card ≤ 3 * R * m := by
          have hcard : (touched_r r).card + (S_cls idx).card = (touched_r (r + 1)).card := by
            rw [hunion_r, card_union_of_disjoint hdisj_idx]
          have hleS : (touched_r (r + 1)).card ≤ S.card := card_le_card hsub_S
          change st_r.totAdded + (S_cls idx).card ≤ 3 * R * m
          have h0 : st₀.totAdded = st.totAdded := rfl
          omega
        have hlb_r : m / st_r.x ≤ (S_cls idx).card :=
          (Nat.div_le_div_left hext_r.hmono_x (by change 0 < x₁; omega)).trans (hS_cls_lb idx)
        have hfx_le : fastGrow fIdx st_r.x ≤ fastGrow (a_param (k - 1) + 2 * (rem + 1) + 1) st.x := by
          calc fastGrow fIdx st_r.x
              ≤ fastGrow fIdx ((fastGrow fIdx)^[r] x₁) := fastGrow_mono fIdx hxr_le
            _ = (fastGrow fIdx)^[r + 1] x₁ := (Function.iterate_succ_apply' _ r x₁).symm
            _ ≤ (fastGrow fIdx)^[ℓ] x₁ := iterate_le_iterate_of_id_le_aux (le_fastGrow fIdx) hr x₁
            _ ≤ fastGrow (a_param (k - 1) + 2 * (rem + 1) + 1) st.x := htop_bound
        have hm_r : (fastGrow fIdx st_r.x) ^ 4 ≤ m :=
          (Nat.pow_le_pow_left hfx_le 4).trans hm_big
        -- Distance bound `> D_dist k (j + 1)` for `S_cls idx` in `st_r.P.H` via `child_dist_gt`
        have hdist_r : ∀ z₁ ∈ S_cls idx, ∀ z₂ ∈ S_cls idx, z₁ ≠ z₂ →
            ∀ w : st_r.P.H.Walk (Fin.castLE st_r.hm_le z₁) (Fin.castLE st_r.hm_le z₂),
              D_dist k (j + 1) < w.length := by
          intro z₁ hz₁ z₂ hz₂ hne w
          let G₀ : SimpleGraph (Fin st_r.n) := liftGraph hext_r.hle st₀.P.H
          let oldV : Set (Fin st_r.n) := {v | v.val < st₀.n}
          have hclosed : ∀ a b, G₀.Adj a b → a ∈ oldV → b ∈ oldV := fun _ _ ⟨_, hb, _⟩ _ => hb
          have hnew_exit : ∀ a b, st_r.P.H.Adj a b → ¬ G₀.Adj a b → a ∈ oldV →
              a ∈ embedZ st_r.hm_le (touched_r r) ∧ b ∉ oldV := by
            intro a b hab hnot ha
            obtain ⟨⟨ham, hat⟩, hb⟩ := hext_r.hnew_exit a b hab hnot ha
            exact ⟨(mem_embedZ_iff _ _ _).2 ⟨ham, hat⟩, by change ¬ b.val < st₀.n; omega⟩
          have htouched_sub : embedZ st_r.hm_le (touched_r r) ⊆ embedZ st_r.hm_le S := by
            intro v hv
            rcases (mem_embedZ_iff _ _ _).1 hv with ⟨hvm, hvt⟩
            rcases mem_biUnion.1 hvt with ⟨i, _, hvi⟩
            exact (mem_embedZ_iff _ _ _).2 ⟨hvm, hS_cls_sub i hvi⟩
          have hdisj_emb : Disjoint (embedZ st_r.hm_le (touched_r r)) (embedZ st_r.hm_le (S_cls idx)) := by
            rw [Finset.disjoint_left]
            intro v hv1 hv2
            rcases (mem_embedZ_iff _ _ _).1 hv1 with ⟨hvm, hvt⟩
            rcases (mem_embedZ_iff _ _ _).1 hv2 with ⟨_, hvc⟩
            exact disjoint_left.1 hdisj_idx hvt hvc
          have hC_sub : embedZ st_r.hm_le (S_cls idx) ⊆ embedZ st_r.hm_le S := by
            intro v hv
            rcases (mem_embedZ_iff _ _ _).1 hv with ⟨hvm, hvc⟩
            exact (mem_embedZ_iff _ _ _).2 ⟨hvm, hS_cls_sub idx hvc⟩
          have hC_old : ∀ v ∈ embedZ st_r.hm_le (S_cls idx), v ∈ oldV := by
            intro v hv
            exact lt_of_lt_of_le ((mem_embedZ_iff _ _ _).1 hv).1 st₀.hm_le
          -- Lift a `G₀`-walk between vertices `< st₀.n` to a `st₀.P.H`-walk
          have hG0_walk : ∀ (a b : Fin st_r.n) (p : G₀.Walk a b)
              (ha : a.val < st₀.n) (hb : b.val < st₀.n),
              ∃ p₀ : st₀.P.H.Walk ⟨a.val, ha⟩ ⟨b.val, hb⟩, p₀.length = p.length := by
            intro a b p
            induction p with
            | nil => intro ha hb; exact ⟨Walk.nil, rfl⟩
            | cons hab p' ihW =>
              intro ha hb
              have ⟨_, hc, hab0⟩ := hab
              obtain ⟨p₀, hlen⟩ := ihW hc hb
              exact ⟨Walk.cons hab0 p₀, congrArg (· + 1) hlen⟩
          have hdist_S_emb : ∀ u ∈ embedZ st_r.hm_le S, ∀ v ∈ embedZ st_r.hm_le S, u ≠ v →
              ∀ p : G₀.Walk u v, D_dist k j < p.length := by
            intro u hu v hv huv p
            rcases (mem_embedZ_iff _ _ _).1 hu with ⟨hum, huS⟩
            rcases (mem_embedZ_iff _ _ _).1 hv with ⟨hvm, hvS⟩
            obtain ⟨p₀, hlen⟩ := hG0_walk u v p (lt_of_lt_of_le hum st₀.hm_le) (lt_of_lt_of_le hvm st₀.hm_le)
            rw [← hlen]
            have hne' : (⟨u.val, hum⟩ : Fin m) ≠ ⟨v.val, hvm⟩ := fun h =>
              huv (Fin.ext (by simpa using congrArg Fin.val h))
            exact hS_dist _ huS _ hvS hne' p₀
          have hdist_C_emb : ∀ u ∈ embedZ st_r.hm_le (S_cls idx), ∀ v ∈ embedZ st_r.hm_le (S_cls idx), u ≠ v →
              ∀ p : G₀.Walk u v, K_param k < p.length := by
            intro u hu v hv huv p
            rcases (mem_embedZ_iff _ _ _).1 hu with ⟨hum, huC⟩
            rcases (mem_embedZ_iff _ _ _).1 hv with ⟨hvm, hvC⟩
            obtain ⟨p₀, hlen⟩ := hG0_walk u v p (lt_of_lt_of_le hum st₀.hm_le) (lt_of_lt_of_le hvm st₀.hm_le)
            rw [← hlen]
            have hne' : (⟨u.val, hum⟩ : Fin m) ≠ ⟨v.val, hvm⟩ := fun h =>
              huv (Fin.ext (by simpa using congrArg Fin.val h))
            exact hS_cls_dist idx _ huC _ hvC hne' p₀
          have hu_mem : Fin.castLE st_r.hm_le z₁ ∈ embedZ st_r.hm_le (S_cls idx) :=
            (mem_embedZ_iff _ _ _).2 ⟨z₁.isLt, hz₁⟩
          have hv_mem : Fin.castLE st_r.hm_le z₂ ∈ embedZ st_r.hm_le (S_cls idx) :=
            (mem_embedZ_iff _ _ _).2 ⟨z₂.isLt, hz₂⟩
          have hne_emb : Fin.castLE st_r.hm_le z₁ ≠ Fin.castLE st_r.hm_le z₂ := fun h =>
            hne (Fin.ext (by simpa using congrArg Fin.val h))
          exact child_dist_gt hclosed hnew_exit htouched_sub hdisj_emb hC_sub hC_old
            hdist_S_emb hdist_C_emb _ hu_mem _ hv_mem hne_emb w
        -- Recurse via `ih_rem` on `rem`
        obtain ⟨st_next, hext_next, hx_next, htot_next⟩ :=
          ih_rem (j + 1) (by omega) st_r (S_cls idx)
            hT_r hlb_r hdist_r hm_r
        refine ⟨st_next, ?_, ?_, ?_⟩
        · rw [hunion_r]
          exact hext_r.trans hext_next
        · calc st_next.x ≤ fastGrow fIdx st_r.x := hx_next
            _ ≤ fastGrow fIdx ((fastGrow fIdx)^[r] x₁) := fastGrow_mono fIdx hxr_le
            _ = (fastGrow fIdx)^[r + 1] x₁ := (Function.iterate_succ_apply' _ r x₁).symm
        · rw [htot_next, htot_r, hunion_r, card_union_of_disjoint hdisj_idx, add_assoc]
    obtain ⟨st_final, hext_final, hx_final, htot_final⟩ := hfold ℓ le_rfl
    have htouched_all : touched_r ℓ = S := by
      ext v; simp only [touched_r, S_cls, mem_biUnion, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨_, _, hvS, _⟩; exact hvS
      · intro hvS; exact ⟨c v, (c v).isLt, hvS, rfl⟩
    refine ⟨st_final, ?_, hx_final.trans htop_bound, ?_⟩
    · have h1 := hext0.trans hext_final
      rw [empty_union, htouched_all] at h1
      exact h1
    · rw [htot_final, htouched_all]; rfl

/-- **One Round Step**: run `dfs_tree_step` from root `j = 0`, `S = univ`, adding `m` right-hand
vertices (minus deletions) and advancing `st.x` by at most `fastGrow (a_param k - 1)`. -/
lemma one_round_step {D k R X m : ℕ}
    (hD : 32 ≤ D) (hk2 : 2 ≤ k) (hkD : k ≤ D) (hR : 2 ≤ R)
    (hX : max (2 ^ (D ^ 5)) (8 * R) ≤ X)
    (ih : ∀ (R' X' M' : ℕ), 2 ≤ R' → max (2 ^ (D ^ 5)) (8 * R') ≤ X' →
      (fastGrow (a_param (k - 1)) X') ^ 3 ≤ M' → Nonempty (Prop51Graph D (k - 1) R' X' M'))
    (st : BuildState D k R X m)
    (hT : st.totAdded + m ≤ 3 * R * m)
    (hm_big : (fastGrow (a_param k - 1) st.x) ^ 4 ≤ m) :
    ∃ st' : BuildState D k R X m,
      st'.x ≤ fastGrow (a_param k - 1) st.x ∧
      st'.totAdded = st.totAdded + m := by
  have ha_eq : a_param (k - 1) + 2 * d_param k + 1 = a_param k - 1 :=
    (a_param_sub_one_eq hk2).symm
  have hS_lb : m / st.x ≤ (univ : Finset (Fin m)).card := by
    rw [card_univ, Fintype.card_fin]
    exact Nat.div_le_self m st.x
  have hS_dist : ∀ z₁ ∈ (univ : Finset (Fin m)), ∀ z₂ ∈ (univ : Finset (Fin m)), z₁ ≠ z₂ →
      ∀ w : st.P.H.Walk (Fin.castLE st.hm_le z₁) (Fin.castLE st.hm_le z₂),
        D_dist k 0 < w.length := by
    intro z₁ _ z₂ _ hne w
    rw [D_dist_zero]
    by_contra hle
    push Not at hle
    have h0 : w.length = 0 := by omega
    have heq := Walk.eq_of_length_eq_zero h0
    exact hne (Fin.ext (by simpa using congrArg Fin.val heq))
  have hT' : st.totAdded + (univ : Finset (Fin m)).card ≤ 3 * R * m := by
    simpa [Fintype.card_fin] using hT
  obtain ⟨st', _, hx', htot'⟩ :=
    dfs_tree_step hD hk2 hkD hR hX ih (d_param k) 0 (zero_add _) st univ hT' hS_lb hS_dist
      (ha_eq.symm ▸ hm_big)
  exact ⟨st', ha_eq ▸ hx', by simpa [Fintype.card_fin] using htot'⟩

/-- **Inductive Step of Proposition 5.1**: for `2 ≤ k ≤ D`, build `Prop51Graph D k R X M` by
running `3 * R` rounds of `one_round_step`, invoking `lemma_5_3` for `PathCoverSparse`, and
trimming the surplus right-hand side to exact size `M`. -/
theorem prop_5_1_step {D k R X M : ℕ}
    (hD : 32 ≤ D) (hk2 : 2 ≤ k) (hkD : k ≤ D) (hR : 2 ≤ R)
    (hX : max (2 ^ (D ^ 5)) (8 * R) ≤ X)
    (hM : (fastGrow (a_param k) X) ^ 3 ≤ M)
    (ih : ∀ (R' X' M' : ℕ), 2 ≤ R' → max (2 ^ (D ^ 5)) (8 * R') ≤ X' →
      (fastGrow (a_param (k - 1)) X') ^ 3 ≤ M' → Nonempty (Prop51Graph D (k - 1) R' X' M')) :
    Nonempty (Prop51Graph D k R X M) := by
  classical
  have ⟨h500_pow, _, _⟩ := pow_D5_bounds hD hkD
  have hpow_le_X : 2 ^ (D ^ 5) ≤ X := le_trans (le_max_left _ _) hX
  have h8R_le_X : 8 * R ≤ X := le_trans (le_max_right _ _) hX
  have hX_500 : 500 ≤ X := h500_pow.trans hpow_le_X
  set m : ℕ := M / (2 * R) + 1
  set aPrev : ℕ := a_param k - 1
  have ha_succ : aPrev + 1 = a_param k := by
    have := a_param_ge_two hk2; omega
  set T : ℕ := (fastGrow aPrev)^[3 * R] X
  set U : ℕ := fastGrow aPrev T
  have hU_eq : U = (fastGrow aPrev)^[3 * R + 1] X := (Function.iterate_succ_apply' _ _ _).symm
  have hX_le_T : X ≤ T := by
    have := iterate_le_iterate_of_id_le_aux (le_fastGrow aPrev) (Nat.zero_le (3 * R)) X
    simpa using this
  have hT_le_U : T ≤ U := le_fastGrow aPrev T
  have hU_sq_le_F : U ^ 2 ≤ fastGrow (a_param k) X := by
    have h1 : U ^ 2 ≤ fastGrow aPrev U :=
      (sq_le_fastGrow_zero U).trans (fastGrow_mono_level (Nat.zero_le aPrev) (by omega))
    have h2 : fastGrow aPrev U = (fastGrow aPrev)^[3 * R + 2] X := by
      rw [hU_eq, ← Function.iterate_succ_apply' (fastGrow aPrev)]
    have h3 : (fastGrow aPrev)^[3 * R + 2] X ≤ fastGrow (aPrev + 1) X :=
      fastGrow_iter_le_succ (by omega : 3 * R + 2 ≤ X)
    rw [ha_succ] at h3
    exact h1.trans (h2 ▸ h3)
  have hU_le_F : U ≤ fastGrow (a_param k) X := by
    have : U ≤ U ^ 2 := by nlinarith only [hX_500, hX_le_T, hT_le_U]
    exact this.trans hU_sq_le_F
  have hU4_le_m : U ^ 4 ≤ m := by
    have h2R_le_U : 2 * R ≤ U := by omega
    have hU5_le_M : U ^ 4 * (2 * R) ≤ M := by
      calc U ^ 4 * (2 * R) ≤ U ^ 4 * U := Nat.mul_le_mul_left _ h2R_le_U
        _ = U ^ 5 := by ring
        _ ≤ U ^ 6 := by
            have : U ^ 5 * 1 ≤ U ^ 5 * U := Nat.mul_le_mul_left _ (by omega)
            linarith only [this]
        _ = (U ^ 2) ^ 3 := by ring
        _ ≤ (fastGrow (a_param k) X) ^ 3 := Nat.pow_le_pow_left hU_sq_le_F 3
        _ ≤ M := hM
    have hdiv : U ^ 4 ≤ M / (2 * R) := (Nat.le_div_iff_mul_le (by positivity)).2 hU5_le_M
    omega
  -- Run `3 * R` rounds of `one_round_step`
  have hrounds : ∀ r : ℕ, r ≤ 3 * R →
      ∃ st : BuildState D k R X m,
        st.x ≤ (fastGrow aPrev)^[r] X ∧
        st.totAdded = r * m := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨initBuildState hD hk2 hkD hX, le_rfl, by simp [initBuildState]⟩
    | succ r ih_r =>
      intro hr
      obtain ⟨st, hxr, htot⟩ := ih_r (by omega)
      have hT_step : st.totAdded + m ≤ 3 * R * m := by
        rw [htot]
        calc r * m + m = (r + 1) * m := by ring
          _ ≤ (3 * R) * m := Nat.mul_le_mul_right m hr
      have hfx_le_U : fastGrow aPrev st.x ≤ U := by
        calc fastGrow aPrev st.x
            ≤ fastGrow aPrev ((fastGrow aPrev)^[r] X) := fastGrow_mono aPrev hxr
          _ = (fastGrow aPrev)^[r + 1] X := (Function.iterate_succ_apply' _ r X).symm
          _ ≤ (fastGrow aPrev)^[3 * R + 1] X :=
              iterate_le_iterate_of_id_le_aux (le_fastGrow aPrev) (by omega) X
          _ = U := hU_eq.symm
      have hm_step : (fastGrow aPrev st.x) ^ 4 ≤ m :=
        (Nat.pow_le_pow_left hfx_le_U 4).trans hU4_le_m
      obtain ⟨st', hx', htot'⟩ := one_round_step hD hk2 hkD hR hX ih st hT_step hm_step
      refine ⟨st', ?_, ?_⟩
      · calc st'.x ≤ fastGrow aPrev st.x := hx'
          _ ≤ fastGrow aPrev ((fastGrow aPrev)^[r] X) := fastGrow_mono aPrev hxr
          _ = (fastGrow aPrev)^[r + 1] X := (Function.iterate_succ_apply' _ r X).symm
      · rw [htot', htot]; ring
  obtain ⟨st, hx_le_T, htot_eq⟩ := hrounds (3 * R) le_rfl
  -- Extract bipartite partition `(A_all, B_all)` from `st.P`
  let A_all : Finset (Fin st.n) := st.P.Z ∪ univ.biUnion st.P.A
  let B_all : Finset (Fin st.n) := univ.biUnion st.P.B
  have hdisj : Disjoint A_all B_all := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    rcases mem_biUnion.1 hvB with ⟨j, _, hvBj⟩
    rcases mem_union.1 hvA with hvZ | hvUA
    · exact disjoint_left.1 (st.P.hdisj_ZB j) hvZ hvBj
    · rcases mem_biUnion.1 hvUA with ⟨i, _, hvAi⟩
      by_cases hij : i = j
      · subst hij; exact disjoint_left.1 (st.P.hdisj_AB i) hvAi hvBj
      · exact disjoint_left.1 (st.P.hdisj_pieces i j hij) (mem_union_left _ hvAi) (mem_union_right _ hvBj)
  have hcov : A_all ∪ B_all = univ := by
    ext v; simp only [mem_union, mem_univ, iff_true, A_all, B_all, mem_biUnion, true_and]
    rcases mem_union.1 (st.hV_cov v) with hvZ | hvU
    · exact Or.inl (Or.inl hvZ)
    · rcases mem_biUnion.1 hvU with ⟨i, _, hvAB⟩
      rcases mem_union.1 hvAB with hvA | hvB
      · exact Or.inl (Or.inr ⟨i, hvA⟩)
      · exact Or.inr ⟨i, hvB⟩
  have hA_ind : ∀ u ∈ A_all, ∀ v ∈ A_all, ¬ st.P.H.Adj u v := by
    intro u hu v hv hadj
    obtain ⟨i, hi⟩ := st.P.hedges u v hadj
    rcases hi with ⟨_, hvB⟩ | ⟨_, huB⟩ | ⟨huB, _⟩ | ⟨hvB, _⟩
    · exact disjoint_left.1 hdisj hv (mem_biUnion.2 ⟨i, mem_univ _, hvB⟩)
    · exact disjoint_left.1 hdisj hu (mem_biUnion.2 ⟨i, mem_univ _, huB⟩)
    · exact disjoint_left.1 hdisj hu (mem_biUnion.2 ⟨i, mem_univ _, huB⟩)
    · exact disjoint_left.1 hdisj hv (mem_biUnion.2 ⟨i, mem_univ _, hvB⟩)
  have hB_ind : ∀ u ∈ B_all, ∀ v ∈ B_all, ¬ st.P.H.Adj u v := by
    intro u hu v hv hadj
    obtain ⟨i, hi⟩ := st.P.hedges u v hadj
    rcases hi with ⟨huA, _⟩ | ⟨hvA, _⟩ | ⟨_, hvZ⟩ | ⟨_, huZ⟩
    · exact disjoint_left.1 hdisj (mem_union_right _ (mem_biUnion.2 ⟨i, mem_univ _, huA⟩)) hu
    · exact disjoint_left.1 hdisj (mem_union_right _ (mem_biUnion.2 ⟨i, mem_univ _, hvA⟩)) hv
    · exact disjoint_left.1 hdisj (mem_union_left _ (st.P.hZi_sub i hvZ)) hv
    · exact disjoint_left.1 hdisj (mem_union_left _ (st.P.hZi_sub i huZ)) hu
  have hB_card_eq : B_all.card = ∑ i : Fin st.s, (st.P.B i).card := by
    apply card_biUnion
    intro i _ j _ hij
    change Disjoint (st.P.B i) (st.P.B j)
    rw [Finset.disjoint_left]
    intro v hvi hvj
    exact disjoint_left.1 (st.P.hdisj_pieces i j hij) (mem_union_right _ hvi) (mem_union_right _ hvj)
  have hBM : M ≤ B_all.card := by
    have hdel_le_m : st.delCount ≤ m := by
      have h1 : st.delCount ≤ U := st.hdel.trans (hx_le_T.trans hT_le_U)
      have h2 : U ≤ U ^ 4 := by
        calc U = U * 1 * 1 * 1 := by ring
          _ ≤ U * U * U * U := by
              have hU1 : 1 ≤ U := by omega
              exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hU1) hU1) hU1
          _ = U ^ 4 := by ring
      omega
    have h2Rm : M ≤ 2 * R * m := by
      have hmod := Nat.div_add_mod M (2 * R)
      have hlt := Nat.mod_lt M (by positivity : 0 < 2 * R)
      have : 2 * R * m = 2 * R * (M / (2 * R)) + 2 * R := by dsimp [m]; ring
      omega
    have hsum := st.hB_sum
    rw [htot_eq] at hsum
    have hR1 : m ≤ R * m := Nat.le_mul_of_pos_left m (by omega)
    rw [hB_card_eq]
    have : 3 * R * m = 2 * R * m + R * m := by ring
    omega
  have hA_card_le : A_all.card ≤ M / R := by
    have hZ_card : st.P.Z.card = m := by
      rw [st.hZ_eq, embedZ_card, card_univ, Fintype.card_fin]
    have hA_sum := buildState_sum_A_le st
    have hUA_le : (univ.biUnion st.P.A).card ≤ 2 * (m / X ^ 2) :=
      (card_biUnion_le).trans hA_sum
    have hA_le : A_all.card ≤ m + 2 * (m / X ^ 2) :=
      (card_union_le _ _).trans (by rw [hZ_card]; exact Nat.add_le_add_left hUA_le m)
    have h8_le : 8 * (m / X ^ 2) ≤ m := by
      have hX8 : 8 ≤ X ^ 2 := by nlinarith only [hX_500]
      calc 8 * (m / X ^ 2) ≤ X ^ 2 * (m / X ^ 2) := Nat.mul_le_mul_right _ hX8
        _ ≤ m := Nat.mul_div_le m (X ^ 2)
    have h4A : 4 * (m + 2 * (m / X ^ 2)) ≤ 5 * m := by omega
    have hR5 : 5 * R ≤ M := by
      have hX_le_M : X ≤ M := by
        have hF : X ≤ fastGrow (a_param k) X := le_fastGrow _ _
        have hF3 : fastGrow (a_param k) X ≤ (fastGrow (a_param k) X) ^ 3 := by
          have h1 : 1 ≤ fastGrow (a_param k) X := by omega
          calc fastGrow (a_param k) X = fastGrow (a_param k) X * 1 * 1 := by ring
            _ ≤ fastGrow (a_param k) X * fastGrow (a_param k) X * fastGrow (a_param k) X :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h1
            _ = (fastGrow (a_param k) X) ^ 3 := by ring
        omega
      omega
    have hRM : R * A_all.card ≤ M := by
      have h1 : 4 * (R * A_all.card) ≤ 5 * (R * m) := by
        calc 4 * (R * A_all.card) = R * (4 * A_all.card) := by ring
          _ ≤ R * (4 * (m + 2 * (m / X ^ 2))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hA_le)
          _ ≤ R * (5 * m) := Nat.mul_le_mul_left _ h4A
          _ = 5 * (R * m) := by ring
      have h2 : 2 * (R * m) ≤ M + 2 * R := by
        have : 2 * (R * m) = 2 * R * (M / (2 * R)) + 2 * R := by dsimp [m]; ring
        have := Nat.mul_div_le M (2 * R)
        omega
      omega
    exact (Nat.le_div_iff_mul_le (by omega : 0 < R)).2 (by rw [mul_comm]; exact hRM)
  have hright : ∀ b ∈ B_all, (st.P.H.neighborFinset b).card = k := by
    intro b hb
    rcases mem_biUnion.1 hb with ⟨i, _, hbi⟩
    exact st.hright_exact i b hbi
  have hdeg : ∀ v : Fin st.n, (st.P.H.neighborFinset v).card ≤ fastGrow (a_param k) X :=
    fun v => (st.hdeg v).trans ((hx_le_T.trans hT_le_U).trans hU_le_F)
  have hloc : LocallySparse st.P.H (M / fastGrow (a_param k) X) (η_param D k) := by
    have ha_le : M / fastGrow (a_param k) X ≤ m / st.x := by
      have h2Rx : 2 * R * st.x ≤ fastGrow (a_param k) X := by
        have h1 : 2 * R * st.x ≤ U * U := Nat.mul_le_mul (by omega) (hx_le_T.trans hT_le_U)
        have h2 : U * U = U ^ 2 := by ring
        exact (h1.trans (h2 ▸ hU_sq_le_F))
      calc M / fastGrow (a_param k) X
          ≤ M / (2 * R * st.x) := Nat.div_le_div_left h2Rx (by
              have : 0 < st.x := by have := st.hx_ge; omega
              positivity)
        _ = (M / (2 * R)) / st.x := by rw [Nat.div_div_eq_div_mul]
        _ ≤ m / st.x := Nat.div_le_div_right (by dsimp [m]; omega)
    have hσ_le : st.σ ≤ η_param D k := by
      have hpos : 0 ≤ 2 / (st.x : ℝ) := by positivity
      linarith only [st.hσ_le, hpos]
    intro W hW1 hWle
    have h1 := st.hloc W hW1 (hWle.trans ha_le)
    have hW0 : (0 : ℝ) ≤ (W.card : ℝ) := by positivity
    nlinarith only [h1, hσ_le, hW0]
  have hpc : PathCoverSparse st.P.H (τ_param D k) (C_param k) :=
    lemma_5_3 hD hk2 hkD st.P st.hV_cov
  obtain ⟨n', G', A', B', hdisj', hcov', hA_ind', hB_ind', hB_card', hA_card', hright', hdeg', hloc', hpc'⟩ :=
    restrict_surplus_right' hdisj hcov hA_ind hB_ind hBM hA_card_le hright hdeg hloc hpc
  exact ⟨{
    n := n'
    G := G'
    A := A'
    B := B'
    hdisj := hdisj'
    hcov := hcov'
    hA_ind := hA_ind'
    hB_ind := hB_ind'
    hB_card := hB_card'
    hA_card := hA_card'
    hright := hright'
    hdeg := hdeg'
    hloc := hloc'
    hpc := hpc'
  }⟩

/-- **Proposition 5.1 (Xiaolin Wang, `arXiv:2612.28629`)**: for all `32 ≤ D`, `1 ≤ k ≤ D`,
`2 ≤ R`, `max (2 ^ (D ^ 5)) (8 * R) ≤ X`, and `(fastGrow (a_param k) X) ^ 3 ≤ M`, there exists
a `k`-right-regular bipartite graph `G` with `|B| = M`, `|A| ≤ M / R`, max degree
`≤ fastGrow (a_param k) X`, `LocallySparse G (M / fastGrow (a_param k) X) (η_param D k)`, and
`PathCoverSparse G (τ_param D k) (C_param k)`. -/
theorem prop_5_1 {D : ℕ} (hD : 32 ≤ D) :
    ∀ (k : ℕ), 1 ≤ k → k ≤ D →
    ∀ (R X M : ℕ), 2 ≤ R → max (2 ^ (D ^ 5)) (8 * R) ≤ X →
      (fastGrow (a_param k) X) ^ 3 ≤ M → Nonempty (Prop51Graph D k R X M)
  | 0, hk1, _, _, _, _, _, _, _ => by omega
  | 1, _, _, R, X, M, hR, hX, hM => by
    have ⟨h500_pow, _, _⟩ := pow_D5_bounds hD (by omega : 1 ≤ D)
    have hX' : max 500 (8 * R) ≤ X :=
      max_le (h500_pow.trans (le_trans (le_max_left _ _) hX)) (le_trans (le_max_right _ _) hX)
    have hF0_le : fastGrow 0 X ≤ M := by
      have ha1 : a_param 1 = 0 := rfl
      rw [ha1] at hM
      have h1 : 1 ≤ fastGrow 0 X := by have := le_fastGrow 0 X; omega
      calc fastGrow 0 X = fastGrow 0 X * 1 * 1 := by ring
        _ ≤ fastGrow 0 X * fastGrow 0 X * fastGrow 0 X :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h1
        _ = (fastGrow 0 X) ^ 3 := by ring
        _ ≤ M := hM
    obtain ⟨n, G, A, B, hdisj, hcov, hA_ind, hB_ind, hB_card, hA_card, hright, hdeg, hloc, hpc⟩ :=
      prop_5_1_base hD hR hX' hF0_le
    exact ⟨{
      n := n, G := G, A := A, B := B
      hdisj := hdisj, hcov := hcov, hA_ind := hA_ind, hB_ind := hB_ind
      hB_card := hB_card, hA_card := hA_card, hright := hright
      hdeg := hdeg, hloc := hloc, hpc := hpc
    }⟩
  | k + 2, _, hkD, R, X, M, hR, hX, hM =>
    prop_5_1_step hD (by omega) hkD hR hX hM
      (fun R' X' M' hR' hX' hM' => prop_5_1 hD (k + 1) (by omega) (by omega) R' X' M' hR' hX' hM')

/-! ## Section 5: Disproof of Erdős Problem #642 -/

/-- **Main Theorem (Disproof of Erdős Problem #642 / JSP-000522)**:
There is no constant `C` such that every graph on `n` vertices whose cycles all have strictly
more vertices than chords has at most `C * n` edges. -/
theorem erdos_642_disproof : TargetStatement := by
  apply targetStatement_of_unbounded_density
  intro C
  classical
  set k : ℕ := max 32 (Nat.ceil (2 * C) + 4)
  have hk32 : 32 ≤ k := le_max_left _ _
  have hkC : 2 * C + 4 ≤ (k : ℝ) := by
    have h1 : Nat.ceil (2 * C) + 4 ≤ k := le_max_right _ _
    have h2 : 2 * C ≤ (Nat.ceil (2 * C) : ℝ) := Nat.le_ceil (2 * C)
    have h3 : ((Nat.ceil (2 * C) + 4 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
    push_cast at h3
    linarith
  set X : ℕ := 2 ^ (k ^ 5)
  have hX_ge : max (2 ^ (k ^ 5)) (8 * 2) ≤ X := by
    have h16 : 16 ≤ 2 ^ (k ^ 5) := by
      have ⟨h500, _, _⟩ := pow_D5_bounds hk32 le_rfl
      omega
    exact max_le le_rfl h16
  set F : ℕ := fastGrow (a_param k) X
  have hF_pos : 0 < F := by
    have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
    have := le_fastGrow (a_param k) X
    omega
  set M : ℕ := F ^ 3 + 4 * C_nat k * F
  have hM_ge : F ^ 3 ≤ M := Nat.le_add_right _ _
  have hM_pos : 0 < M := by positivity
  obtain ⟨G⟩ := prop_5_1 hk32 k (by omega) le_rfl 2 X M le_rfl hX_ge hM_ge
  refine ⟨G.n, G.G, ?_, ?_⟩
  · -- `CyclesHaveMoreVerticesThanChords G.G` via `cyclesHaveMoreVerticesThanChords_of_sparsity`
    have hη_lt : η_param k k < 1 := by
      unfold η_param
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hdiv : (k : ℝ) / (16 * (k : ℝ)) = 1 / 16 := by field_simp
      linarith
    have hτ_le : τ_param k k ≤ 3 / 4 := by
      unfold τ_param
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hdiv : (k : ℝ) / (4 * (k : ℝ)) = 1 / 4 := by field_simp
      linarith
    have h4C_le : 4 * C_param k ≤ ((M / F : ℕ) : ℝ) := by
      have hdiv_nat : 4 * C_nat k ≤ M / F := by
        rw [Nat.le_div_iff_mul_le hF_pos]
        dsimp [M]; omega
      have hC_eq : C_param k = (C_nat k : ℝ) := by
        unfold C_param C_nat
        have h3 : 3 ≤ k ^ 2 + 3 * k := by omega
        rw [Nat.cast_sub h3]; push_cast; ring
      rw [hC_eq]
      exact_mod_cast hdiv_nat
    exact cyclesHaveMoreVerticesThanChords_of_sparsity G.hloc hη_lt G.hpc hτ_le h4C_le
  · -- Edge count lower bound: `G.G.edgeSet.ncard ≥ k * M > C * G.n`
    have hn_le : G.n ≤ 2 * M := by
      have hcard_univ : G.n = G.A.card + G.B.card := by
        have := card_union_of_disjoint G.hdisj
        rw [G.hcov, card_univ, Fintype.card_fin] at this
        exact this
      have hA : G.A.card ≤ M / 2 := G.hA_card
      have hB : G.B.card = M := G.hB_card
      omega
    -- Double-count edges via `G.B` (which is independent and `k`-regular)
    have hedge_ge : k * M ≤ G.G.edgeSet.ncard := by
      let S_pairs := G.B.sigma fun b => G.G.neighborFinset b
      let f_edge : (Σ _ : Fin G.n, Fin G.n) → Sym2 (Fin G.n) := fun p => s(p.1, p.2)
      have hinj : Set.InjOn f_edge (S_pairs : Set (Σ _ : Fin G.n, Fin G.n)) := by
        rintro ⟨b₁, a₁⟩ h1 ⟨b₂, a₂⟩ h2 heq
        simp only [S_pairs, mem_coe, mem_sigma, SimpleGraph.mem_neighborFinset] at h1 h2
        have hsym : (b₁ = b₂ ∧ a₁ = a₂) ∨ (b₁ = a₂ ∧ a₁ = b₂) := Sym2.eq_iff.1 heq
        rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exfalso; exact G.hB_ind b₁ h1.1 a₁ h2.1 h1.2
      have himg_sub : S_pairs.image f_edge ⊆ G.G.edgeFinset := by
        intro e he
        rcases mem_image.1 he with ⟨⟨b, a⟩, hba, rfl⟩
        simp only [S_pairs, mem_sigma, SimpleGraph.mem_neighborFinset] at hba
        exact G.G.mem_edgeFinset.2 hba.2
      have hcard_pairs : S_pairs.card = k * M := by
        rw [card_sigma]
        calc ∑ b ∈ G.B, (G.G.neighborFinset b).card
            = ∑ _b ∈ G.B, k := sum_congr rfl fun b hb => G.hright b hb
          _ = G.B.card * k := by simp
          _ = k * M := by rw [G.hB_card, mul_comm]
      have hncard : G.G.edgeFinset.card = G.G.edgeSet.ncard := by
        simpa only [SimpleGraph.edgeFinset] using (Set.ncard_eq_toFinset_card' G.G.edgeSet).symm
      calc k * M = S_pairs.card := hcard_pairs.symm
        _ = (S_pairs.image f_edge).card := (card_image_of_injOn hinj).symm
        _ ≤ G.G.edgeFinset.card := card_le_card himg_sub
        _ = G.G.edgeSet.ncard := hncard
    have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    have hnR : (G.n : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hn_le
    have hn0 : (0 : ℝ) ≤ (G.n : ℝ) := by positivity
    have hk0 : (32 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk32
    have heR : (k : ℝ) * (M : ℝ) ≤ (G.G.edgeSet.ncard : ℝ) := by exact_mod_cast hedge_ge
    by_cases hC0 : C ≤ 0
    · nlinarith
    · nlinarith

end Erdos642
