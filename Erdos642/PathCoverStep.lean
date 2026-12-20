module

public import Erdos642.Sparsity
public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section

/-!
# Lemma 5.3: Path-Cover Sparsity under Sequential Piece Addition

Formalizes Lemma 5.3 of Xiaolin Wang (*Cycles with many chords: an inverse Ackermann bound*,
arXiv:2612.28629): sequentially attaching bipartite pieces `G_i = (A_i, B_i)` (`i = 0, ..., s-1`)
to an independent set `Z` via matchings from subsets of `B_i` to `Z_i ⊆ Z`, with geometrically
decreasing `|A_i|`, distance `> K_k` between distinct vertices of `Z_i` in `H_i`, and local
sparsity `(8 D C_k |A_i|, η_k)` of `H_i`, preserves `PathCoverSparse H_s τ_k C_k`.
-/

namespace Erdos642

open SimpleGraph Finset

/-- Quantitative parameters from Subsection 5.1 of arXiv:2612.28629. -/
def C_param (k : ℕ) : ℝ := (k : ℝ) ^ 2 + 3 * (k : ℝ) - 3
def C_nat (k : ℕ) : ℕ := k ^ 2 + 3 * k - 3
noncomputable def τ_param (D k : ℕ) : ℝ := 1 / 2 + (k : ℝ) / (4 * (D : ℝ))
noncomputable def η_param (D k : ℕ) : ℝ := (k : ℝ) / (16 * (D : ℝ))
def K_param (k : ℕ) : ℕ := 3 * (k ^ 2 - 1)

lemma C_nat_cast {k : ℕ} (hk : 1 ≤ k) : (C_nat k : ℝ) = C_param k := by
  unfold C_nat C_param
  have h3 : 3 ≤ k ^ 2 + 3 * k := by nlinarith
  rw [Nat.cast_sub h3]
  push_cast
  ring

lemma C_param_succ (k : ℕ) :
    C_param (k + 1) = C_param k + 2 + 2 * ((k + 1 : ℕ) : ℝ) := by
  unfold C_param
  push_cast
  ring

lemma C_param_pos {k : ℕ} (hk : 1 ≤ k) : 0 < C_param k := by
  unfold C_param
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  nlinarith

lemma K_param_pos {k : ℕ} (hk : 2 ≤ k) : 0 < K_param k := by
  unfold K_param
  have : 4 ≤ k ^ 2 := by nlinarith
  omega

lemma C_add_two_div_K_le_half {k : ℕ} (hk : 2 ≤ k) :
    (C_param (k - 1) + 2) / (K_param k : ℝ) ≤ 1 / 2 := by
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hKpos : (0 : ℝ) < (K_param k : ℝ) := by exact_mod_cast K_param_pos hk
  rw [div_le_div_iff₀ hKpos (by norm_num : (0 : ℝ) < 2)]
  unfold C_param K_param
  have hsub1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; rfl
  have hsub2 : ((k ^ 2 - 1 : ℕ) : ℝ) = (k : ℝ) ^ 2 - 1 := by
    rw [Nat.cast_sub (by nlinarith : 1 ≤ k ^ 2)]; push_cast; rfl
  rw [Nat.cast_mul, hsub1, hsub2]
  push_cast
  nlinarith

lemma C_add_two_div_K_le_tau_sub_eta {D k : ℕ} (hD : 32 ≤ D) (hk2 : 2 ≤ k) (_hkD : k ≤ D) :
    (C_param (k - 1) + 2) / (K_param k : ℝ) ≤ τ_param D (k - 1) - η_param D k := by
  have h1 := C_add_two_div_K_le_half hk2
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hsub1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; rfl
  have hk2' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have h2 : (1 : ℝ) / 2 ≤ τ_param D (k - 1) - η_param D k := by
    unfold τ_param η_param
    rw [hsub1]
    have : 0 ≤ ((k : ℝ) - 1) / (4 * (D : ℝ)) - (k : ℝ) / (16 * (D : ℝ)) := by
      have : ((k : ℝ) - 1) / (4 * (D : ℝ)) - (k : ℝ) / (16 * (D : ℝ)) =
          (3 * (k : ℝ) - 4) / (16 * (D : ℝ)) := by field_simp; ring
      rw [this]
      exact div_nonneg (by linarith) (by positivity)
    linarith
  exact h1.trans h2

section WalkSubpaths

variable {V : Type*} [DecidableEq V]

/-- A list of vertices `l` is a valid simple path in `G` if it is nonempty, nodup, and every
consecutive pair is adjacent in `G`. -/
def IsSimplePathList (G : SimpleGraph V) (l : List V) : Prop :=
  l ≠ [] ∧ l.Nodup ∧ l.IsChain G.Adj

omit [DecidableEq V] in
lemma walk_isChain_adj_support {G : SimpleGraph V} :
    ∀ {u v : V} (w : G.Walk u v), w.support.IsChain G.Adj
  | _, _, Walk.nil => by simp
  | _, _, Walk.cons hab w => by
    rw [Walk.support_cons]
    cases w with
    | nil => simp [hab]
    | cons hbc w' =>
      rw [Walk.support_cons] at *
      exact List.isChain_cons_cons.2 ⟨hab, walk_isChain_adj_support (Walk.cons hbc w')⟩

omit [DecidableEq V] in
lemma walk_head?_support {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.support.head? = some u := by
  cases w <;> simp

omit [DecidableEq V] in
lemma isSimplePathList_of_gPath {G : SimpleGraph V} (P : GPath G) :
    IsSimplePathList G P.walk.support :=
  ⟨P.walk.support_ne_nil, P.isPath.support_nodup, walk_isChain_adj_support P.walk⟩

/-- Construct a `GPath G` from any `IsSimplePathList G l` whose vertex set equals `l.toFinset`. -/
lemma exists_gPath_of_isSimplePathList {G : SimpleGraph V} :
    ∀ {l : List V}, IsSimplePathList G l →
      ∃ P : GPath G, P.verts = l.toFinset ∧ P.walk.support = l := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h.1
  | cons a t ih =>
    rintro ⟨_, hnod, hch⟩
    cases t with
    | nil =>
      refine ⟨⟨a, a, Walk.nil, Walk.IsPath.nil⟩, by simp [GPath.verts], rfl⟩
    | cons b t' =>
      have hab : G.Adj a b := List.isChain_cons_cons.1 hch |>.1
      have hch' : (b :: t').IsChain G.Adj := List.isChain_cons_cons.1 hch |>.2
      have hnod' : (b :: t').Nodup := (List.nodup_cons.1 hnod).2
      obtain ⟨P, _, hPsup⟩ := ih ⟨List.cons_ne_nil _ _, hnod', hch'⟩
      have hPu : P.u = b := by
        have := congrArg List.head? hPsup
        simpa [walk_head?_support] using this
      subst hPu
      have hpath : (Walk.cons hab P.walk).IsPath :=
        Walk.IsPath.mk' (by simpa [Walk.support_cons, hPsup] using hnod)
      refine ⟨⟨a, P.v, Walk.cons hab P.walk, hpath⟩, ?_, ?_⟩
      · simp [GPath.verts, Walk.support_cons, hPsup]
      · simp [Walk.support_cons, hPsup]

lemma verts_subset_foldr_of_mem {G : SimpleGraph V} :
    ∀ {Ps : List (GPath G)} {Q : GPath G}, Q ∈ Ps →
      Q.verts ⊆ Ps.foldr (fun R acc => R.verts ∪ acc) ∅
  | [], _, h => by simp at h
  | R :: Rs, Q, h => by
    rcases List.mem_cons.1 h with rfl | hmem
    · exact subset_union_left
    · exact (verts_subset_foldr_of_mem hmem).trans subset_union_right

/-- A list of vertex-disjoint simple path lists covering `W` yields `HasPathCover G W L.length`. -/
lemma hasPathCover_of_pathLists {G : SimpleGraph V} {W : Finset V} {L : List (List V)}
    (hvalid : ∀ l ∈ L, IsSimplePathList G l)
    (hdisj : L.Pairwise fun l₁ l₂ => Disjoint l₁.toFinset l₂.toFinset)
    (hcov : L.foldr (fun l acc => l.toFinset ∪ acc) ∅ = W) :
    HasPathCover G W L.length := by
  induction L generalizing W with
  | nil =>
    refine ⟨[], le_rfl, List.Pairwise.nil, by simpa using hcov⟩
  | cons l ls ih =>
    obtain ⟨P, hPv, _⟩ := exists_gPath_of_isSimplePathList (hvalid l (List.mem_cons_self ..))
    have hdisj_cons := List.pairwise_cons.1 hdisj
    obtain ⟨Ps, hPlen, hPdisj, hPcov⟩ :=
      ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx)) hdisj_cons.2 rfl
    refine ⟨P :: Ps, by simp [hPlen], List.pairwise_cons.2 ⟨?_, hPdisj⟩, ?_⟩
    · intro Q hQ
      have hQsub : Q.verts ⊆ ls.foldr (fun x acc => x.toFinset ∪ acc) ∅ :=
        hPcov ▸ verts_subset_foldr_of_mem hQ
      rw [hPv]
      refine Disjoint.mono_right hQsub ?_
      have hd : ∀ (M : List (List V)), (∀ x ∈ M, Disjoint l.toFinset x.toFinset) →
          Disjoint l.toFinset (M.foldr (fun x acc => x.toFinset ∪ acc) ∅) := by
        intro M hM
        induction M with
        | nil => simp
        | cons x xs ihM =>
          exact disjoint_union_right.2
            ⟨hM x (List.mem_cons_self ..), ihM fun y hy => hM y (List.mem_cons_of_mem _ hy)⟩
      exact hd ls hdisj_cons.1
    · simp only [List.foldr_cons, hPv, hPcov]
      simpa [List.foldr_cons] using hcov

/-- Split a list into maximal contiguous runs satisfying a predicate `P`. -/
def splitRuns {α : Type*} (P : α → Prop) [DecidablePred P] : List α → List (List α)
  | [] => []
  | a :: t =>
    if P a then
      match t, splitRuns P t with
      | b :: _, r :: rs => if P b then (a :: r) :: rs else [a] :: r :: rs
      | _, _ => [[a]]
    else
      splitRuns P t

/-- Helper: if `l = b :: t'` and `P b`, then `splitRuns P l` is nonempty and its head starts with `b`. -/
lemma splitRuns_cons_of_pos {α : Type*} (P : α → Prop) [DecidablePred P] (b : α) (t' : List α)
    (hPb : P b) : ∃ r rs, splitRuns P (b :: t') = r :: rs ∧ r.head? = some b := by
  unfold splitRuns
  simp only [hPb, ↓reduceIte]
  cases t' with
  | nil => exact ⟨[b], [], rfl, rfl⟩
  | cons c t'' =>
    cases splitRuns P (c :: t'') with
    | nil => exact ⟨[b], [], rfl, rfl⟩
    | cons r rs =>
      by_cases hPc : P c
      · exact ⟨b :: r, rs, by simp [hPc], rfl⟩
      · exact ⟨[b], r :: rs, by simp [hPc], rfl⟩

lemma splitRuns_props {α : Type*} (P : α → Prop) [DecidablePred P] :
    ∀ (l : List α),
      (∀ r ∈ splitRuns P l, r ≠ [] ∧ ∀ x ∈ r, P x) ∧
      (∀ x, (∃ r ∈ splitRuns P l, x ∈ r) ↔ (x ∈ l ∧ P x)) ∧
      (l.Nodup → (∀ r ∈ splitRuns P l, r.Nodup) ∧
        (splitRuns P l).Pairwise fun r₁ r₂ => ∀ x ∈ r₁, x ∉ r₂) ∧
      (∀ R : α → α → Prop, l.IsChain R → ∀ r ∈ splitRuns P l, r.IsChain R) := by
  intro l
  induction l with
  | nil =>
    refine ⟨by simp [splitRuns], by simp [splitRuns], fun _ => ⟨by simp [splitRuns], by simp [splitRuns]⟩,
      fun _ _ => by simp [splitRuns]⟩
  | cons a t ih =>
    rcases ih with ⟨ih_ne, ih_mem, ih_nod, ih_ch⟩
    unfold splitRuns
    by_cases hPa : P a
    · simp only [hPa, ↓reduceIte]
      cases t with
      | nil =>
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro r hr; simp only [List.mem_singleton] at hr; subst hr
          exact ⟨List.cons_ne_nil _ _, fun x hx => by simp only [List.mem_singleton] at hx; exact hx ▸ hPa⟩
        · intro x; simp only [exists_eq_left, List.mem_cons, List.not_mem_nil, or_false]
          exact ⟨fun h => ⟨h, h ▸ hPa⟩, fun h => h.1⟩
        · intro _; exact ⟨fun r hr => by simp only [List.mem_singleton] at hr; subst hr; simp,
            List.pairwise_singleton _ _⟩
        · intro R _ r hr; simp only [List.mem_singleton] at hr; subst hr; simp
      | cons b t' =>
        by_cases hPb : P b
        · obtain ⟨r0, rs, hst, hhead⟩ := splitRuns_cons_of_pos P b t' hPb
          rw [hst]
          simp only [hPb, ↓reduceIte]
          have hr0_ne := ih_ne r0 (by rw [hst]; simp)
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro r hr
            rcases List.mem_cons.1 hr with rfl | hmem
            · exact ⟨List.cons_ne_nil _ _, fun x hx => by
                rcases List.mem_cons.1 hx with rfl | hx'
                · exact hPa
                · exact hr0_ne.2 x hx'⟩
            · exact ih_ne r (by rw [hst]; exact List.mem_cons_of_mem _ hmem)
          · intro x
            constructor
            · rintro ⟨r, hr, hxr⟩
              rcases List.mem_cons.1 hr with rfl | hmem
              · rcases List.mem_cons.1 hxr with rfl | hxr0
                · exact ⟨List.mem_cons_self .., hPa⟩
                · have := (ih_mem x).1 ⟨r0, by rw [hst]; simp, hxr0⟩
                  exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩
              · have := (ih_mem x).1 ⟨r, by rw [hst]; exact List.mem_cons_of_mem _ hmem, hxr⟩
                exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩
            · rintro ⟨hx, hPx⟩
              rcases List.mem_cons.1 hx with rfl | hxt
              · exact ⟨x :: r0, List.mem_cons_self .., List.mem_cons_self ..⟩
              · obtain ⟨r, hr, hxr⟩ := (ih_mem x).2 ⟨hxt, hPx⟩
                rw [hst] at hr
                rcases List.mem_cons.1 hr with rfl | hmem
                · exact ⟨a :: r, List.mem_cons_self .., List.mem_cons_of_mem _ hxr⟩
                · exact ⟨r, List.mem_cons_of_mem _ hmem, hxr⟩
          · intro hnod
            rcases List.nodup_cons.1 hnod with ⟨ha_not, hnod_t⟩
            obtain ⟨ih_rnod, ih_pw⟩ := ih_nod hnod_t
            rw [hst] at ih_pw
            rcases List.pairwise_cons.1 ih_pw with ⟨hr0_pw, hrs_pw⟩
            refine ⟨fun r hr => ?_, List.pairwise_cons.2 ⟨fun r hr x hx => ?_, hrs_pw⟩⟩
            · rcases List.mem_cons.1 hr with rfl | hmem
              · exact List.nodup_cons.2 ⟨fun ha0 =>
                  ha_not ((ih_mem a).1 ⟨r0, by rw [hst]; simp, ha0⟩).1,
                  ih_rnod r0 (by rw [hst]; simp)⟩
              · exact ih_rnod r (by rw [hst]; exact List.mem_cons_of_mem _ hmem)
            · rcases List.mem_cons.1 hx with rfl | hxr0
              · intro ha_r
                exact ha_not ((ih_mem x).1 ⟨r, by rw [hst]; exact List.mem_cons_of_mem _ hr, ha_r⟩).1
              · exact hr0_pw r hr x hxr0
          · intro R hch r hr
            rcases List.isChain_cons_cons.1 hch with ⟨hab, hch_t⟩
            rcases List.mem_cons.1 hr with rfl | hmem
            · cases hr0 : r0 with
              | nil => exact absurd hr0 hr0_ne.1
              | cons c r0' =>
                rw [hr0] at hhead
                simp only [List.head?_cons, Option.some.injEq] at hhead
                subst hhead
                exact List.isChain_cons_cons.2 ⟨hab,
                  hr0 ▸ ih_ch R hch_t r0 (by rw [hst]; simp)⟩
            · exact ih_ch R hch_t r (by rw [hst]; exact List.mem_cons_of_mem _ hmem)
        · cases hst : splitRuns P (b :: t') with
          | nil =>
            have hnone : ∀ y ∈ b :: t', ¬ P y := by
              intro y hy hPy
              have := (ih_mem y).2 ⟨hy, hPy⟩
              rw [hst] at this; simp at this
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro r hr; simp only [List.mem_singleton] at hr; subst hr
              exact ⟨List.cons_ne_nil _ _, fun x hx => by
                simp only [List.mem_singleton] at hx; exact hx ▸ hPa⟩
            · intro x; constructor
              · rintro ⟨r, hr, hxr⟩
                simp only [List.mem_singleton] at hr; subst hr
                simp only [List.mem_singleton] at hxr; subst hxr
                exact ⟨List.mem_cons_self .., hPa⟩
              · rintro ⟨hx, hPx⟩
                rcases List.mem_cons.1 hx with rfl | hxt
                · exact ⟨[x], List.mem_singleton_self _, List.mem_singleton_self _⟩
                · exact absurd hPx (hnone x hxt)
            · intro _; exact ⟨fun r hr => by simp only [List.mem_singleton] at hr; subst hr; simp,
                List.pairwise_singleton _ _⟩
            · intro R _ r hr; simp only [List.mem_singleton] at hr; subst hr; simp
          | cons r0 rs =>
            simp only [hPb, ↓reduceIte]
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro r hr
              rcases List.mem_cons.1 hr with rfl | hmem
              · exact ⟨List.cons_ne_nil _ _, fun x hx => by
                  simp only [List.mem_singleton] at hx; exact hx ▸ hPa⟩
              · exact ih_ne r (by rw [hst]; exact hmem)
            · intro x; constructor
              · rintro ⟨r, hr, hxr⟩
                rcases List.mem_cons.1 hr with rfl | hmem
                · simp only [List.mem_singleton] at hxr; subst hxr
                  exact ⟨List.mem_cons_self .., hPa⟩
                · have := (ih_mem x).1 ⟨r, by rw [hst]; exact hmem, hxr⟩
                  exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩
              · rintro ⟨hx, hPx⟩
                rcases List.mem_cons.1 hx with rfl | hxt
                · exact ⟨[x], List.mem_cons_self .., List.mem_singleton_self _⟩
                · obtain ⟨r, hr, hxr⟩ := (ih_mem x).2 ⟨hxt, hPx⟩
                  rw [hst] at hr
                  exact ⟨r, List.mem_cons_of_mem _ hr, hxr⟩
            · intro hnod
              rcases List.nodup_cons.1 hnod with ⟨ha_not, hnod_t⟩
              obtain ⟨ih_rnod, ih_pw⟩ := ih_nod hnod_t
              rw [hst] at ih_pw
              refine ⟨fun r hr => ?_, List.pairwise_cons.2 ⟨fun r hr x hx => ?_, ih_pw⟩⟩
              · rcases List.mem_cons.1 hr with rfl | hmem
                · simp
                · exact ih_rnod r (by rw [hst]; exact hmem)
              · simp only [List.mem_singleton] at hx; subst hx
                intro ha_r
                exact ha_not ((ih_mem x).1 ⟨r, by rw [hst]; exact hr, ha_r⟩).1
            · intro R hch r hr
              rcases List.isChain_cons_cons.1 hch with ⟨_, hch_t⟩
              rcases List.mem_cons.1 hr with rfl | hmem
              · simp
              · exact ih_ch R hch_t r (by rw [hst]; exact hmem)
    · simp only [hPa, ↓reduceIte]
      refine ⟨ih_ne, fun x => ?_, fun hnod => ih_nod (List.nodup_cons.1 hnod).2,
        fun R hch => ih_ch R (List.isChain_cons.1 hch).2⟩
      rw [ih_mem x]
      constructor
      · rintro ⟨hxt, hPx⟩; exact ⟨List.mem_cons_of_mem _ hxt, hPx⟩
      · rintro ⟨hx, hPx⟩
        rcases List.mem_cons.1 hx with rfl | hxt
        · exact absurd hPx hPa
        · exact ⟨hxt, hPx⟩

/-- Number of `P`-runs in `l` is at most `1` plus the number of internal `(¬P)`-runs
(actually, even simpler: `#(splitRuns P l) ≤ 1 + #(internal (¬P)-runs)`).
We define `countTransitions P l` = number of consecutive pairs `(a, b)` in `l` with `¬P a ∧ P b`.
Then `(splitRuns P l).length ≤ (if l.head?.any P then 1 else 0) + countTransitions P l`,
and in particular `(splitRuns P l).length ≤ 1 + countTransitions P l`. -/
def countEnter {α : Type*} (P : α → Prop) [DecidablePred P] : List α → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: t => (if ¬ P a ∧ P b then 1 else 0) + countEnter P (b :: t)

lemma splitRuns_length_eq {α : Type*} (P : α → Prop) [DecidablePred P] :
    ∀ l : List α,
      (splitRuns P l).length =
        (match l with | [] => 0 | a :: _ => if P a then 1 else 0) + countEnter P l := by
  intro l
  induction l with
  | nil => simp [splitRuns, countEnter]
  | cons a t ih =>
    cases t with
    | nil =>
      by_cases hPa : P a <;> simp [splitRuns, countEnter, hPa]
    | cons b t' =>
      unfold splitRuns countEnter
      by_cases hPa : P a
      · by_cases hPb : P b
        · obtain ⟨r0, rs, hst, _⟩ := splitRuns_cons_of_pos P b t' hPb
          simp only [hPa, hPb, ↓reduceIte, not_true_eq_false, false_and, zero_add]
          rw [hst]
          simp only [hPb, ↓reduceIte, List.length_cons]
          rw [hst] at ih
          simp only [hPb, ↓reduceIte, List.length_cons] at ih
          omega
        · simp only [hPa, hPb, ↓reduceIte, not_true_eq_false, false_and, zero_add]
          cases hst : splitRuns P (b :: t') with
          | nil =>
            rw [hst] at ih
            simp only [hPb, ↓reduceIte, List.length_nil, zero_add] at ih
            simp [← ih]
          | cons r0 rs =>
            rw [hst] at ih
            simp only [hPb, ↓reduceIte, List.length_cons, zero_add] at ih
            simp only [hPb, ↓reduceIte, List.length_cons]
            omega
      · by_cases hPb : P b
        · simp only [hPa, hPb, ↓reduceIte, not_false_eq_true, and_self, zero_add]
          simp only [hPb, ↓reduceIte] at ih
          exact ih
        · simp only [hPa, hPb, ↓reduceIte, not_false_eq_true, and_false, zero_add]
          simp only [hPb, ↓reduceIte, zero_add] at ih
          exact ih

end WalkSubpaths

/-! ### Helper Lemmas for Lemma 5.3 -/

section Lemma53Helpers

variable {V : Type*} [DecidableEq V]

/-- Two vertices `u, v` are consecutive (in either order) in a list `l`. -/
def adjInList (l : List V) (u v : V) : Prop :=
  [u, v] <:+: l ∨ [v, u] <:+: l

/-- A nodup list has at most 2 consecutive neighbors for any vertex `u`. -/
lemma exists_finset_adjInList_card_le_two :
    ∀ (l : List V), l.Nodup → ∀ u : V,
      ∃ S : Finset V, S.card ≤ 2 ∧ ∀ v, adjInList l u v → v ∈ S := by
  intro l hnod u
  induction l with
  | nil =>
    refine ⟨∅, by simp, ?_⟩
    intro v hv
    rcases hv with ⟨s, t, h⟩ | ⟨s, t, h⟩ <;> simp at h
  | cons a rest ih =>
    rcases List.nodup_cons.1 hnod with ⟨ha_not, hnod_rest⟩
    obtain ⟨S, hScard, hS⟩ := ih hnod_rest
    cases rest with
    | nil =>
      refine ⟨∅, by simp, ?_⟩
      intro v hv
      rcases hv with ⟨s, t, h⟩ | ⟨s, t, h⟩ <;>
        (have := congrArg List.length h; simp at this; omega)
    | cons b t' =>
      by_cases hau : a = u
      · subst hau
        refine ⟨{b}, by simp, ?_⟩
        intro v hv
        simp only [Finset.mem_singleton]
        rcases hv with ⟨s, t, h⟩ | ⟨s, t, h⟩
        · cases s with
          | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
            exact h.2.1
          | cons s0 s' =>
            simp only [List.cons_append, List.cons.injEq] at h
            have : a ∈ b :: t' := by rw [← h.2]; simp
            exact absurd this ha_not
        · cases s with
          | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
            have : a ∈ b :: t' := by rw [← h.2.1]; simp
            exact absurd this ha_not
          | cons s0 s' =>
            simp only [List.cons_append, List.cons.injEq] at h
            have : a ∈ b :: t' := by rw [← h.2]; simp
            exact absurd this ha_not
      · by_cases hbu : b = u
        · subst hbu
          have h1 : ∃ T : Finset V, T.card ≤ 1 ∧ ∀ v, adjInList (b :: t') b v → v ∈ T := by
            cases t' with
            | nil =>
              refine ⟨∅, by simp, ?_⟩
              intro v hv
              rcases hv with ⟨s, t, h⟩ | ⟨s, t, h⟩ <;>
                (have := congrArg List.length h; simp at this; omega)
            | cons c t'' =>
              have hb_not : b ∉ c :: t'' := (List.nodup_cons.1 hnod_rest).1
              refine ⟨{c}, by simp, ?_⟩
              intro v hv
              simp only [Finset.mem_singleton]
              rcases hv with ⟨s, t, h⟩ | ⟨s, t, h⟩
              · cases s with
                | nil =>
                  simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
                  exact h.2.1
                | cons s0 s' =>
                  simp only [List.cons_append, List.cons.injEq] at h
                  have : b ∈ c :: t'' := by rw [← h.2]; simp
                  exact absurd this hb_not
              · cases s with
                | nil =>
                  simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
                  have : b ∈ c :: t'' := by rw [← h.2.1]; simp
                  exact absurd this hb_not
                | cons s0 s' =>
                  simp only [List.cons_append, List.cons.injEq] at h
                  have : b ∈ c :: t'' := by rw [← h.2]; simp
                  exact absurd this hb_not
          obtain ⟨T, hTcard, hT⟩ := h1
          refine ⟨insert a T, (Finset.card_insert_le a T).trans (by omega), ?_⟩
          intro v hv
          rcases hv with ⟨s, t, h⟩ | ⟨s, t, h⟩
          · cases s with
            | nil =>
              simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
              exact absurd h.1.symm hau
            | cons s0 s' =>
              simp only [List.cons_append, List.cons.injEq] at h
              exact Finset.mem_insert_of_mem (hT v (Or.inl ⟨s', t, h.2⟩))
          · cases s with
            | nil =>
              simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
              exact Finset.mem_insert.2 (Or.inl h.1)
            | cons s0 s' =>
              simp only [List.cons_append, List.cons.injEq] at h
              exact Finset.mem_insert_of_mem (hT v (Or.inr ⟨s', t, h.2⟩))
        · refine ⟨S, hScard, ?_⟩
          intro v hv
          rcases hv with ⟨s, t, h⟩ | ⟨s, t, h⟩
          · cases s with
            | nil =>
              simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
              exact absurd h.1.symm hau
            | cons s0 s' =>
              simp only [List.cons_append, List.cons.injEq] at h
              exact hS v (Or.inl ⟨s', t, h.2⟩)
          · cases s with
            | nil =>
              simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
              exact absurd h.2.1.symm hbu
            | cons s0 s' =>
              simp only [List.cons_append, List.cons.injEq] at h
              exact hS v (Or.inr ⟨s', t, h.2⟩)

omit [DecidableEq V] in
/-- A vertex in a nodup list with at most one consecutive neighbor must be an endpoint. -/
lemma endpoint_of_unique_adjInList {l : List V} (hl : l.Nodup) {u : V} (hu : u ∈ l)
    (huniq : ∀ v₁ v₂, adjInList l u v₁ → adjInList l u v₂ → v₁ = v₂) :
    l.head? = some u ∨ l.getLast? = some u := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hu
  cases s with
  | nil => left; simp
  | cons s0 s' =>
    cases t with
    | nil =>
      right
      rw [show (s0 :: s') ++ [u] = (s0 :: s') ++ [u] from rfl, List.getLast?_append_of_ne_nil]
      · rfl
      · simp
    | cons t0 t' =>
      let p := (s0 :: s').getLast (List.cons_ne_nil _ _)
      have hp_eq : ∃ s'', s0 :: s' = s'' ++ [p] :=
        ⟨(s0 :: s').dropLast, (List.dropLast_append_getLast (List.cons_ne_nil _ _)).symm⟩
      obtain ⟨s'', hs''⟩ := hp_eq
      have h1 : adjInList ((s0 :: s') ++ u :: t0 :: t') u p :=
        Or.inr ⟨s'', t0 :: t', by rw [hs'']; simp⟩
      have h2 : adjInList ((s0 :: s') ++ u :: t0 :: t') u t0 :=
        Or.inl ⟨s0 :: s', t', by simp⟩
      have hpt : p = t0 := huniq p t0 h1 h2
      have hnod' := hl
      rw [hs''] at hnod'
      simp only [List.append_assoc, List.singleton_append] at hnod'
      have hnod_tail : (p :: u :: t0 :: t').Nodup :=
        (List.nodup_append.1 hnod').2.1
      have hp_not : p ∉ u :: t0 :: t' := (List.nodup_cons.1 hnod_tail).1
      exact absurd (by simp [hpt] : p ∈ u :: t0 :: t') hp_not

omit [DecidableEq V] in
/-- Consecutive elements in an `IsChain R` list are related by `R`. -/
lemma isChain_of_infix {R : V → V → Prop} :
    ∀ {l : List V}, l.IsChain R → ∀ {s : List V}, s <:+: l → s.IsChain R := by
  intro l hl s ⟨pre, suf, h⟩
  subst h
  have h1 : (s ++ suf).IsChain R := by
    induction pre with
    | nil => simpa using hl
    | cons x xs ih => exact ih (List.isChain_cons.1 hl).2
  clear hl pre
  induction s with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      simp only [List.cons_append] at h1
      rcases List.isChain_cons_cons.1 h1 with ⟨hab, hrest⟩
      exact List.isChain_cons_cons.2 ⟨hab, ih hrest⟩

omit [DecidableEq V] in
lemma adj_of_adjInList {G : SimpleGraph V} {l : List V} (hch : l.IsChain G.Adj)
    {u v : V} (h : adjInList l u v) : G.Adj u v := by
  rcases h with h1 | h2
  · exact (List.isChain_cons_cons.1 (isChain_of_infix hch h1)).1
  · exact (List.isChain_cons_cons.1 (isChain_of_infix hch h2)).1.symm

lemma length_dropWhile_le_aux {α : Type*} (p : α → Bool) :
    ∀ l : List α, (l.dropWhile p).length ≤ l.length
  | [] => le_rfl
  | a :: t => by
    simp only [List.dropWhile_cons]
    split_ifs
    · exact (length_dropWhile_le_aux p t).trans (Nat.le_succ _)
    · exact le_rfl

lemma mem_takeWhile_aux {α : Type*} (p : α → Bool) :
    ∀ (l : List α) {x : α}, x ∈ l.takeWhile p → p x = true
  | [], _, h => by simp at h
  | a :: t, x, h => by
    simp only [List.takeWhile_cons] at h
    split_ifs at h with hpa
    · rcases List.mem_cons.1 h with rfl | hx
      · exact hpa
      · exact mem_takeWhile_aux p t hx
    · simp at h

/-- Extract the internal maximal `(¬P)`-runs of a list (those both preceded and followed by a
`P`-element). -/
def internalNegRuns {α : Type*} (P : α → Prop) [DecidablePred P] : List α → List (List α)
  | [] => []
  | a :: t =>
    if P a then
      let neg := t.takeWhile (fun x => decide (¬ P x))
      match _h : t.dropWhile (fun x => decide (¬ P x)) with
      | [] => []
      | c :: t' =>
        if neg.isEmpty then internalNegRuns P (c :: t')
        else neg :: internalNegRuns P (c :: t')
    else
      internalNegRuns P (t.dropWhile (fun x => decide (¬ P x)))
termination_by l => l.length
decreasing_by
  · have hlen := length_dropWhile_le_aux (fun x => decide (¬ P x)) t
    rw [_h] at hlen; simp only [List.length_cons] at hlen ⊢; omega
  · have hlen := length_dropWhile_le_aux (fun x => decide (¬ P x)) t
    rw [_h] at hlen; simp only [List.length_cons] at hlen ⊢; omega
  · have hlen := length_dropWhile_le_aux (fun x => decide (¬ P x)) t
    simp only [List.length_cons]; omega

/-- Basic structural properties of `internalNegRuns`. -/
lemma internalNegRuns_props {α : Type*} (P : α → Prop) [DecidablePred P] :
    ∀ l : List α,
      (∀ r ∈ internalNegRuns P l,
        r ≠ [] ∧ (∀ x ∈ r, ¬ P x) ∧
        ∃ a b, P a ∧ P b ∧ (a :: r ++ [b]) <:+: l) ∧
      (l.Nodup → (internalNegRuns P l).Pairwise (fun r₁ r₂ => ∀ x ∈ r₁, x ∉ r₂)) ∧
      ((internalNegRuns P l).map List.length).sum ≤ (l.filter (fun x => decide (¬ P x))).length := by
  intro l
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases l with
    | nil =>
      rw [internalNegRuns]; simp
    | cons a t =>
      rw [internalNegRuns]
      by_cases hPa : P a
      · simp only [hPa, ↓reduceIte]
        set neg := t.takeWhile (fun x => decide (¬ P x)) with hneg_def
        set rest := t.dropWhile (fun x => decide (¬ P x)) with hrest_def
        have happ : neg ++ rest = t := List.takeWhile_append_dropWhile
        have hneg_all : ∀ x ∈ neg, ¬ P x := fun x hx => by
          simpa using mem_takeWhile_aux _ t hx
        cases hrest : rest with
        | nil =>
          simp
        | cons c t' =>
          have hPc : P c := by
            by_contra hnc
            have := List.head?_dropWhile_not (p := fun x => decide (¬ P x)) (l := t)
            rw [← hrest_def, hrest] at this
            simp [hnc] at this
          have hlt : (c :: t').length < n := by
            have := length_dropWhile_le_aux (fun x => decide (¬ P x)) t
            rw [← hrest_def, hrest] at this; simp at hn; omega
          obtain ⟨ih_mem, ih_pw, ih_sum⟩ := ih (c :: t').length hlt (c :: t') rfl
          by_cases hne : neg.isEmpty
          · simp only [hne, ↓reduceIte]
            refine ⟨fun r hr => ?_, fun hnod => ?_, ?_⟩
            · obtain ⟨hr_ne, hr_neg, x, y, hx, hy, s, u, hinf⟩ := ih_mem r hr
              refine ⟨hr_ne, hr_neg, x, y, hx, hy, a :: neg ++ s, u, ?_⟩
              rw [← happ, hrest]
              simpa [List.append_assoc] using hinf
            · apply ih_pw
              have hnod_t := (List.nodup_cons.1 hnod).2
              rw [← happ, hrest] at hnod_t
              exact (List.nodup_append.1 hnod_t).2.1
            · calc ((internalNegRuns P (c :: t')).map List.length).sum
                  ≤ ((c :: t').filter (fun x => decide (¬ P x))).length := ih_sum
                _ ≤ (t.filter (fun x => decide (¬ P x))).length := by
                    rw [← happ, hrest, List.filter_append, List.length_append]; omega
                _ ≤ ((a :: t).filter (fun x => decide (¬ P x))).length := by
                    rw [List.filter_cons]; split_ifs <;> simp
          · simp only [hne, Bool.false_eq_true, ↓reduceIte]
            have hneg_ne : neg ≠ [] := fun he => by simp [he] at hne
            refine ⟨fun r hr => ?_, fun hnod => ?_, ?_⟩
            · rcases List.mem_cons.1 hr with rfl | hmem
              · refine ⟨hneg_ne, hneg_all, a, c, hPa, hPc, [], t', ?_⟩
                rw [← happ, hrest]; simp [List.append_assoc]
              · obtain ⟨hr_ne, hr_neg, x, y, hx, hy, s, u, hinf⟩ := ih_mem r hmem
                refine ⟨hr_ne, hr_neg, x, y, hx, hy, a :: neg ++ s, u, ?_⟩
                rw [← happ, hrest]; simpa [List.append_assoc] using hinf
            · have hnod_t := (List.nodup_cons.1 hnod).2
              rw [← happ, hrest] at hnod_t
              obtain ⟨_, hnod_rest, hdisj⟩ := List.nodup_append.1 hnod_t
              refine List.pairwise_cons.2 ⟨fun r hr x hx hx_r => ?_, ih_pw hnod_rest⟩
              obtain ⟨_, _, p, q, _, _, s, u, hinf⟩ := ih_mem r hr
              have hx_rest : x ∈ c :: t' := by rw [← hinf]; simp [hx_r]
              exact hdisj x hx x hx_rest rfl
            · have hneg_filt : (neg.filter (fun x => decide (¬ P x))).length = neg.length := by
                have : neg.filter (fun x => decide (¬ P x)) = neg :=
                  List.filter_eq_self.2 (fun x hx => by simpa using hneg_all x hx)
                rw [this]
              simp only [List.map_cons, List.sum_cons]
              calc neg.length + ((internalNegRuns P (c :: t')).map List.length).sum
                  ≤ neg.length + ((c :: t').filter (fun x => decide (¬ P x))).length := by omega
                _ = (neg.filter (fun x => decide (¬ P x))).length +
                    ((c :: t').filter (fun x => decide (¬ P x))).length := by rw [hneg_filt]
                _ = (t.filter (fun x => decide (¬ P x))).length := by
                    rw [← happ, hrest, List.filter_append, List.length_append]
                _ ≤ ((a :: t).filter (fun x => decide (¬ P x))).length := by
                    rw [List.filter_cons]; split_ifs <;> simp
      · simp only [hPa, ↓reduceIte]
        set rest := t.dropWhile (fun x => decide (¬ P x)) with hrest_def
        set neg := t.takeWhile (fun x => decide (¬ P x)) with hneg_def
        have happ : neg ++ rest = t := List.takeWhile_append_dropWhile
        have hlt : rest.length < n := by
          have := length_dropWhile_le_aux (fun x => decide (¬ P x)) t
          rw [← hrest_def] at this; simp at hn; omega
        obtain ⟨ih_mem, ih_pw, ih_sum⟩ := ih rest.length hlt rest rfl
        refine ⟨fun r hr => ?_, fun hnod => ?_, ?_⟩
        · obtain ⟨hr_ne, hr_neg, x, y, hx, hy, s, u, hinf⟩ := ih_mem r hr
          refine ⟨hr_ne, hr_neg, x, y, hx, hy, a :: neg ++ s, u, ?_⟩
          rw [← happ]; simpa [List.append_assoc] using hinf
        · apply ih_pw
          have hnod_t := (List.nodup_cons.1 hnod).2
          rw [← happ] at hnod_t
          exact (List.nodup_append.1 hnod_t).2.1
        · calc ((internalNegRuns P rest).map List.length).sum
              ≤ (rest.filter (fun x => decide (¬ P x))).length := ih_sum
            _ ≤ (t.filter (fun x => decide (¬ P x))).length := by
                rw [← happ, List.filter_append, List.length_append]; omega
            _ ≤ ((a :: t).filter (fun x => decide (¬ P x))).length := by
                rw [List.filter_cons]; split_ifs <;> simp

lemma splitRuns_skip_neg {α : Type*} (P : α → Prop) [DecidablePred P] :
    ∀ (neg rest : List α), (∀ x ∈ neg, ¬ P x) →
      splitRuns P (neg ++ rest) = splitRuns P rest
  | [], _, _ => rfl
  | x :: xs, rest, h => by
    have hx : ¬ P x := h x (List.mem_cons_self ..)
    have hstep : splitRuns P (x :: (xs ++ rest)) = splitRuns P (xs ++ rest) := by
      conv_lhs => unfold splitRuns
      simp only [hx, ↓reduceIte]
    rw [List.cons_append, hstep]
    exact splitRuns_skip_neg P xs rest fun y hy => h y (List.mem_cons_of_mem _ hy)

lemma countEnter_neg_prefix {α : Type*} (P : α → Prop) [DecidablePred P] :
    ∀ (neg rest : List α), (∀ x ∈ neg, ¬ P x) →
      countEnter (fun x => ¬ P x) (neg ++ rest) = countEnter (fun x => ¬ P x) rest
  | [], _, _ => rfl
  | [x], rest, h => by
    cases rest with
    | nil => rfl
    | cons y ys =>
      have hx : ¬ P x := h x (List.mem_cons_self ..)
      rw [List.singleton_append]
      conv_lhs => unfold countEnter
      simp [hx]
  | x :: y :: xs, rest, h => by
    have hx : ¬ P x := h x (List.mem_cons_self ..)
    rw [List.cons_append, List.cons_append]
    conv_lhs => unfold countEnter
    have hcond : ¬ (¬ ¬ P x ∧ ¬ P y) := fun h1 => h1.1 hx
    simp only [hcond, ↓reduceIte, zero_add]
    exact countEnter_neg_prefix P (y :: xs) rest fun z hz => h z (List.mem_cons_of_mem _ hz)

/-- Splitting into `P`-runs yields at most `1 + (internalNegRuns P l).length` runs. -/
lemma splitRuns_length_le_one_add_internal {α : Type*} (P : α → Prop) [DecidablePred P] :
    ∀ l : List α, (splitRuns P l).length ≤ 1 + (internalNegRuns P l).length := by
  intro l
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases l with
    | nil => rw [internalNegRuns]; simp [splitRuns]
    | cons a t =>
      rw [internalNegRuns]
      by_cases hPa : P a
      · simp only [hPa, ↓reduceIte]
        set neg := t.takeWhile (fun x => decide (¬ P x)) with hneg_def
        set rest := t.dropWhile (fun x => decide (¬ P x)) with hrest_def
        have happ : neg ++ rest = t := List.takeWhile_append_dropWhile
        have hneg_all : ∀ x ∈ neg, ¬ P x := fun x hx => by
          simpa using mem_takeWhile_aux _ t hx
        cases hrest : rest with
        | nil =>
          have hsr_t : splitRuns P t = [] := by
            rw [← happ, hrest, splitRuns_skip_neg P neg [] hneg_all]; rfl
          have hsr : (splitRuns P (a :: t)).length ≤ 1 := by
            conv_lhs => unfold splitRuns
            simp only [hPa, ↓reduceIte]
            cases ht : t with
            | nil => simp
            | cons b t' =>
              rw [ht] at hsr_t; rw [hsr_t]; simp
          omega
        | cons c t' =>
          have hPc : P c := by
            by_contra hnc
            have := List.head?_dropWhile_not (p := fun x => decide (¬ P x)) (l := t)
            rw [← hrest_def, hrest] at this; simp [hnc] at this
          have hlt : (c :: t').length < n := by
            have := length_dropWhile_le_aux (fun x => decide (¬ P x)) t
            rw [← hrest_def, hrest] at this; simp at hn; omega
          have ih' := ih (c :: t').length hlt (c :: t') rfl
          by_cases hne : neg.isEmpty
          · have hneg_nil : neg = [] := List.isEmpty_iff.1 hne
            simp only [hne, ↓reduceIte]
            obtain ⟨r0, rs, hst, _⟩ := splitRuns_cons_of_pos P c t' hPc
            have ht_eq : t = c :: t' := by rw [← happ, hneg_nil, hrest]; simp
            rw [ht_eq]
            conv_lhs => unfold splitRuns
            simp only [hPa, ↓reduceIte]
            rw [hst] at ih' ⊢
            simp only [hPc, ↓reduceIte, List.length_cons] at ih' ⊢
            omega
          · simp only [hne, Bool.false_eq_true, ↓reduceIte, List.length_cons]
            cases hneg : neg with
            | nil => simp [hneg] at hne
            | cons b bs =>
              have hPb : ¬ P b := hneg_all b (by rw [hneg]; simp)
              have hsr_tail : splitRuns P t = splitRuns P (c :: t') := by
                rw [← happ, hrest, splitRuns_skip_neg P neg (c :: t') hneg_all]
              obtain ⟨r0, rs, hst, _⟩ := splitRuns_cons_of_pos P c t' hPc
              have ht_cons : t = b :: (bs ++ c :: t') := by
                rw [← happ, hneg, hrest]; simp
              rw [ht_cons]
              conv_lhs => unfold splitRuns
              simp only [hPa, ↓reduceIte]
              have hsr_bt : splitRuns P (b :: (bs ++ c :: t')) = r0 :: rs := by
                rw [← ht_cons, hsr_tail, hst]
              rw [hsr_bt]
              rw [hst] at ih'
              simp only [hPb, ↓reduceIte, List.length_cons] at ih' ⊢
              omega
      · simp only [hPa, ↓reduceIte]
        set rest := t.dropWhile (fun x => decide (¬ P x)) with hrest_def
        set neg := t.takeWhile (fun x => decide (¬ P x)) with hneg_def
        have happ : neg ++ rest = t := List.takeWhile_append_dropWhile
        have hneg_all : ∀ x ∈ neg, ¬ P x := fun x hx => by
          simpa using mem_takeWhile_aux _ t hx
        have hsr : splitRuns P (a :: t) = splitRuns P rest := by
          conv_lhs => unfold splitRuns
          simp only [hPa, ↓reduceIte, ← happ, splitRuns_skip_neg P neg rest hneg_all]
        rw [hsr]
        have hlt : rest.length < n := by
          have := length_dropWhile_le_aux (fun x => decide (¬ P x)) t
          rw [← hrest_def] at this; simp at hn; omega
        exact ih rest.length hlt rest rfl

/-- Splitting into `(¬P)`-runs yields at most `2 + (internalNegRuns P l).length` runs. -/
lemma splitRuns_neg_length_le_two_add_internal {α : Type*} (P : α → Prop) [DecidablePred P] :
    ∀ l : List α,
      (splitRuns (fun x => ¬ P x) l).length ≤ 2 + (internalNegRuns P l).length := by
  intro l
  have haux : ∀ l : List α,
      (splitRuns (fun x => ¬ P x) l).length ≤
        (match l with | [] => 0 | a :: _ => if P a then 1 else 2) +
        (internalNegRuns P l).length := by
    intro l
    induction hn : l.length using Nat.strong_induction_on generalizing l with
    | _ n ih =>
      cases l with
      | nil => rw [internalNegRuns]; simp [splitRuns]
      | cons a t =>
        rw [internalNegRuns]
        by_cases hPa : P a
        · simp only [hPa, ↓reduceIte]
          set neg := t.takeWhile (fun x => decide (¬ P x)) with hneg_def
          set rest := t.dropWhile (fun x => decide (¬ P x)) with hrest_def
          have happ : neg ++ rest = t := List.takeWhile_append_dropWhile
          have hneg_all : ∀ x ∈ neg, ¬ P x := fun x hx => by
            simpa using mem_takeWhile_aux _ t hx
          have hsr_a : splitRuns (fun x => ¬ P x) (a :: t) = splitRuns (fun x => ¬ P x) t := by
            conv_lhs => unfold splitRuns
            simp [hPa]
          rw [hsr_a]
          cases hrest : rest with
          | nil =>
            have hce0 : countEnter (fun x => ¬ P x) t = 0 := by
              rw [← happ, hrest, countEnter_neg_prefix P neg [] hneg_all]; rfl
            rw [splitRuns_length_eq, hce0]
            cases t with
            | nil => simp
            | cons x xs => simp; split_ifs <;> omega
          | cons c t' =>
            have hPc : P c := by
              by_contra hnc
              have := List.head?_dropWhile_not (p := fun x => decide (¬ P x)) (l := t)
              rw [← hrest_def, hrest] at this; simp [hnc] at this
            have hlt : (c :: t').length < n := by
              have := length_dropWhile_le_aux (fun x => decide (¬ P x)) t
              rw [← hrest_def, hrest] at this; simp at hn; omega
            have ih' := ih (c :: t').length hlt (c :: t') rfl
            simp only [hPc, ↓reduceIte] at ih'
            by_cases hne : neg.isEmpty
            · have hneg_nil : neg = [] := List.isEmpty_iff.1 hne
              simp only [hne, ↓reduceIte]
              have ht_eq : t = c :: t' := by rw [← happ, hneg_nil, hrest]; simp
              rw [ht_eq]; exact ih'
            · simp only [hne, Bool.false_eq_true, ↓reduceIte, List.length_cons]
              cases hneg : neg with
              | nil => simp [hneg] at hne
              | cons b bs =>
                have hPb : ¬ P b := hneg_all b (by rw [hneg]; simp)
                have hlen_t : (splitRuns (fun x => ¬ P x) t).length =
                    1 + (splitRuns (fun x => ¬ P x) (c :: t')).length := by
                  rw [splitRuns_length_eq, splitRuns_length_eq, ← happ, hrest]
                  rw [countEnter_neg_prefix P neg (c :: t') hneg_all]
                  rw [hneg]
                  simp [hPb, hPc]
                omega
        · simp only [hPa, ↓reduceIte]
          set rest := t.dropWhile (fun x => decide (¬ P x)) with hrest_def
          set neg := t.takeWhile (fun x => decide (¬ P x)) with hneg_def
          have happ : neg ++ rest = t := List.takeWhile_append_dropWhile
          have hneg_all : ∀ x ∈ neg, ¬ P x := fun x hx => by
            simpa using mem_takeWhile_aux _ t hx
          have hce : countEnter (fun x => ¬ P x) (a :: t) =
              countEnter (fun x => ¬ P x) rest := by
            have ha_neg : ∀ x ∈ a :: neg, ¬ P x := fun x hx => by
              rcases List.mem_cons.1 hx with rfl | hx'
              · exact hPa
              · exact hneg_all x hx'
            have := countEnter_neg_prefix P (a :: neg) rest ha_neg
            simpa [← happ] using this
          have hlt : rest.length < n := by
            have := length_dropWhile_le_aux (fun x => decide (¬ P x)) t
            rw [← hrest_def] at this; simp at hn; omega
          have ih' := ih rest.length hlt rest rfl
          rw [splitRuns_length_eq, hce]
          rw [splitRuns_length_eq] at ih'
          cases hrest : rest with
          | nil =>
            rw [hrest] at ih'
            simp [countEnter, hPa]; omega
          | cons c t' =>
            have hPc : P c := by
              by_contra hnc
              have := List.head?_dropWhile_not (p := fun x => decide (¬ P x)) (l := t)
              rw [← hrest_def, hrest] at this; simp [hnc] at this
            rw [hrest] at ih'
            simp only [hPa, hPc, not_true_eq_false, not_false_eq_true, ↓reduceIte, zero_add] at ih' ⊢
            omega
  have h := haux l
  cases l with
  | nil => simp at h ⊢; omega
  | cons a t =>
    simp only at h
    split_ifs at h <;> omega

/-- If every pair of `P`-elements in `l` is separated by at least `K` intermediate elements,
then `K * (l.filter P).length ≤ K + l.length`. -/
lemma filter_length_le_of_gap {α : Type*} (P : α → Prop) [DecidablePred P] (K : ℕ) :
    ∀ l : List α,
      (∀ a mid b, P a → P b → (a :: mid ++ [b]) <:+: l → K ≤ mid.length) →
      K * (l.filter (fun x => decide (P x))).length ≤ K + l.length := by
  intro l hgap
  have haux : ∀ l : List α,
      (∀ a mid b, P a → P b → (a :: mid ++ [b]) <:+: l → K ≤ mid.length) →
      (l.filter (fun x => decide (P x))).length = 0 ∨
      K * ((l.filter (fun x => decide (P x))).length - 1) + 1 ≤ l.length := by
    intro l
    induction hn : l.length using Nat.strong_induction_on generalizing l with
    | _ n ih =>
      intro hg
      cases l with
      | nil => left; simp
      | cons a t =>
        by_cases hPa : P a
        · set mid := t.takeWhile (fun x => decide (¬ P x)) with hmid_def
          set rest := t.dropWhile (fun x => decide (¬ P x)) with hrest_def
          have happ : mid ++ rest = t := List.takeWhile_append_dropWhile
          have hmid_neg : ∀ x ∈ mid, ¬ P x := fun x hx => by
            simpa using mem_takeWhile_aux _ t hx
          have hmid_filt : mid.filter (fun x => decide (P x)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro x hx; simp [hmid_neg x hx]
          cases hrest : rest with
          | nil =>
            right
            have ht_filt : t.filter (fun x => decide (P x)) = [] := by
              rw [← happ, hrest, List.append_nil]; exact hmid_filt
            simp only [← hn, hPa, ht_filt, List.filter_cons, decide_true, ↓reduceIte,
              List.length_cons, List.length_nil, Nat.sub_self, Nat.mul_zero, zero_add]
            omega
          | cons b t' =>
            right
            have hPb : P b := by
              by_contra hnb
              have := List.head?_dropWhile_not (p := fun x => decide (¬ P x)) (l := t)
              rw [← hrest_def, hrest] at this; simp [hnb] at this
            have hKmid : K ≤ mid.length := by
              apply hg a mid b hPa hPb
              refine ⟨[], t', ?_⟩
              rw [← happ, hrest]; simp [List.append_assoc]
            have hlt : (b :: t').length < n := by
              have := length_dropWhile_le_aux (fun x => decide (¬ P x)) t
              rw [← hrest_def, hrest] at this; simp at hn; omega
            have hg' : ∀ x m y, P x → P y → (x :: m ++ [y]) <:+: (b :: t') → K ≤ m.length := by
              intro x m y hx hy ⟨s, u, hinf⟩
              apply hg x m y hx hy
              refine ⟨a :: mid ++ s, u, ?_⟩
              rw [← happ, hrest]; simpa [List.append_assoc] using hinf
            have ih' := ih (b :: t').length hlt (b :: t') rfl hg'
            have hbf_pos : 1 ≤ ((b :: t').filter (fun x => decide (P x))).length := by
              simp [hPb]
            have ih_num : K * (((b :: t').filter (fun x => decide (P x))).length - 1) + 1 ≤
                (b :: t').length := by
              rcases ih' with h0 | h1
              · omega
              · exact h1
            have hfilt_eq : ((a :: t).filter (fun x => decide (P x))).length =
                1 + ((b :: t').filter (fun x => decide (P x))).length := by
              simp only [List.filter_cons, hPa, decide_true, ↓reduceIte,
                ← happ, hrest, List.filter_append, hmid_filt, List.nil_append, List.length_cons]
              omega
            have hlen_eq : n = 1 + mid.length + (b :: t').length := by
              rw [← hn, ← happ, hrest, List.length_cons, List.length_append]; omega
            rw [hfilt_eq, hlen_eq]
            have hmul : K * ((1 + ((b :: t').filter (fun x => decide (P x))).length) - 1) =
                K + K * (((b :: t').filter (fun x => decide (P x))).length - 1) := by
              have : 1 + ((b :: t').filter (fun x => decide (P x))).length - 1 =
                  1 + (((b :: t').filter (fun x => decide (P x))).length - 1) := by omega
              rw [this, Nat.mul_add, Nat.mul_one]
            omega
        · have hg' : ∀ x m y, P x → P y → (x :: m ++ [y]) <:+: t → K ≤ m.length := by
            intro x m y hx hy ⟨s, u, hinf⟩
            exact hg x m y hx hy ⟨a :: s, u, by simpa [List.cons_append] using hinf⟩
          have ih' := ih t.length (by simp at hn; omega) t rfl hg'
          have hfilt_eq : ((a :: t).filter (fun x => decide (P x))).length =
              (t.filter (fun x => decide (P x))).length := by
            simp [hPa]
          rw [hfilt_eq]
          rcases ih' with h0 | h1
          · exact Or.inl h0
          · right; rw [← hn, List.length_cons]; omega
  rcases haux l hgap with h0 | h1
  · rw [h0]; simp
  · by_cases hpos : (l.filter (fun x => decide (P x))).length = 0
    · rw [hpos]; simp
    · have : K * (l.filter (fun x => decide (P x))).length =
          K + K * ((l.filter (fun x => decide (P x))).length - 1) := by
        have h1' : (l.filter (fun x => decide (P x))).length =
            1 + ((l.filter (fun x => decide (P x))).length - 1) := by omega
        conv_lhs => rw [h1']
        rw [Nat.mul_add, Nat.mul_one]
      omega

end Lemma53Helpers

open Classical in
structure PieceSequence (V : Type*) [Fintype V] [DecidableEq V] (D k s : ℕ) where
  H : SimpleGraph V
  Z : Finset V
  A : Fin s → Finset V
  B : Fin s → Finset V
  Z_i : Fin s → Finset V
  hZ_indep : ∀ u ∈ Z, ∀ v ∈ Z, ¬ H.Adj u v
  hZi_sub : ∀ i, Z_i i ⊆ Z
  hdisj_ZA : ∀ i, Disjoint Z (A i)
  hdisj_ZB : ∀ i, Disjoint Z (B i)
  hdisj_AB : ∀ i, Disjoint (A i) (B i)
  hdisj_pieces : ∀ i j, i ≠ j → Disjoint (A i ∪ B i) (A j ∪ B j)
  hA_pos : ∀ i, 1 ≤ (A i).card
  hA_dec : ∀ (i j : Fin s), i.val + 1 = j.val → 2 * (A j).card ≤ (A i).card
  hedges : ∀ u v, H.Adj u v →
    ∃ i : Fin s, (u ∈ A i ∧ v ∈ B i) ∨ (v ∈ A i ∧ u ∈ B i) ∨
                 (u ∈ B i ∧ v ∈ Z_i i) ∨ (v ∈ B i ∧ u ∈ Z_i i)
  hmatch_B : ∀ i, ∀ b ∈ B i, ∀ z₁ ∈ Z_i i, ∀ z₂ ∈ Z_i i, H.Adj b z₁ → H.Adj b z₂ → z₁ = z₂
  hmatch_Z : ∀ i, ∀ z ∈ Z_i i, ∀ b₁ ∈ B i, ∀ b₂ ∈ B i, H.Adj b₁ z → H.Adj b₂ z → b₁ = b₂
  hright_deg : ∀ i, ∀ b ∈ B i, (H.neighborFinset b ∩ A i).card ≤ k - 1
  hpiece_pcs : ∀ i, PathCoverSparse (H.induce ((A i ∪ B i : Finset V) : Set V))
      (τ_param D (k - 1)) (C_param (k - 1))
  hdist : ∀ i, ∀ z₁ ∈ Z_i i, ∀ z₂ ∈ Z_i i, z₁ ≠ z₂ →
      ∀ w : H.Walk z₁ z₂,
        (∀ v ∈ w.support, v ∈ Z ∪ (univ.filter fun r : Fin s => r.val < i.val).biUnion (fun r => A r ∪ B r)) →
        K_param k < w.length
  hloc_before : ∀ i, ∀ W : Finset V,
      W ⊆ Z ∪ (univ.filter fun r : Fin s => r.val < i.val).biUnion (fun r => A r ∪ B r) →
      1 ≤ W.card → W.card ≤ 8 * D * C_nat k * (A i).card →
      (inducedEdgeCount H W : ℝ) ≤ (1 + η_param D k) * (W.card : ℝ) - 1

section Lemma53Proof
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {D k s : ℕ}

private def pfx (P : PieceSequence V D k s) (m : ℕ) : Finset V :=
  P.Z ∪ (univ.filter fun r : Fin s => r.val < m).biUnion (fun r => P.A r ∪ P.B r)

private def matchSet (P : PieceSequence V D k s) (i : Fin s) (W : Finset V) : Set (Sym2 V) :=
  {e ∈ inducedEdgeSet P.H W | ∃ b ∈ P.B i, ∃ z ∈ P.Z_i i, e = s(b, z)}

private lemma pfx_succ (P : PieceSequence V D k s) (i : Fin s) :
    pfx P (i.val + 1) = pfx P i.val ∪ (P.A i ∪ P.B i) := by
  ext v; simp only [pfx, mem_union, mem_biUnion, mem_filter, mem_univ, true_and]
  constructor
  · rintro (hZ | ⟨r, hr, hrv⟩)
    · exact Or.inl (Or.inl hZ)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hlt | heq
      · exact Or.inl (Or.inr ⟨r, hlt, hrv⟩)
      · exact Or.inr (by rwa [Fin.ext heq] at hrv)
  · rintro ((hZ | ⟨r, hr, hrv⟩) | hv)
    · exact Or.inl hZ
    · exact Or.inr ⟨r, Nat.lt_succ_of_lt hr, hrv⟩
    · exact Or.inr ⟨i, Nat.lt_succ_self _, hv⟩

private lemma disj_pfx_piece (P : PieceSequence V D k s) (i : Fin s) :
    Disjoint (pfx P i.val) (P.A i ∪ P.B i) := by
  rw [pfx, disjoint_union_left]
  refine ⟨disjoint_union_right.2 ⟨P.hdisj_ZA i, P.hdisj_ZB i⟩, (Finset.disjoint_biUnion_left _ _ _).2 ?_⟩
  intro r hr
  exact P.hdisj_pieces r i (fun h => by simp [h] at hr)

private lemma geom_sum_A_le (P : PieceSequence V D k s) :
    ∀ d m (hm : m < s), s - m = d →
      ((univ.filter fun j : Fin s => m ≤ j.val).sum fun j => (P.A j).card) ≤ 2 * (P.A ⟨m, hm⟩).card
  | 0, m, hm, hd => by omega
  | d + 1, m, hm, hd => by
    let j₀ : Fin s := ⟨m, hm⟩
    have hsplit : (univ.filter fun j : Fin s => m ≤ j.val) =
        insert j₀ (univ.filter fun j : Fin s => m + 1 ≤ j.val) := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, j₀]; omega
    have hnot : j₀ ∉ univ.filter fun j : Fin s => m + 1 ≤ j.val := by simp [j₀]
    rw [hsplit, sum_insert hnot]
    by_cases hm1 : m + 1 < s
    · have ih := geom_sum_A_le P d (m + 1) hm1 (by omega)
      have hdec := P.hA_dec j₀ ⟨m + 1, hm1⟩ rfl
      dsimp only [j₀] at hdec ⊢; omega
    · have hempty : (univ.filter fun j : Fin s => m + 1 ≤ j.val) = ∅ := by
        ext j; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]; omega
      rw [hempty, sum_empty]; dsimp only [j₀]; omega

private lemma matchSet_ncard_le_B (P : PieceSequence V D k s) (i : Fin s) (W : Finset V) :
    (matchSet P i W).ncard ≤ (W ∩ P.B i).card := by
  have hsub : matchSet P i W ⊆
      (fun b => s(b, (if h : ∃ z ∈ P.Z_i i, P.H.Adj b z then h.choose else b))) ''
        ((W ∩ P.B i : Finset V) : Set V) := by
    rintro e ⟨⟨heG, heW⟩, b, hb, z, hz, rfl⟩
    have hadj : P.H.Adj b z := by rwa [SimpleGraph.mem_edgeSet] at heG
    have hex : ∃ z' ∈ P.Z_i i, P.H.Adj b z' := ⟨z, hz, hadj⟩
    refine ⟨b, mem_coe.2 (mem_inter.2 ⟨heW b (Sym2.mem_mk_left _ _), hb⟩), ?_⟩
    simp only [dite_eq_left hex]
    congr 1; exact P.hmatch_B i b hb hex.choose hex.choose_spec.1 z hz hex.choose_spec.2 hadj
  calc (matchSet P i W).ncard
      ≤ _ := Set.ncard_le_ncard hsub ((W ∩ P.B i).finite_toSet.image _)
    _ ≤ ((W ∩ P.B i : Finset V) : Set V).ncard := Set.ncard_image_le (W ∩ P.B i).finite_toSet
    _ = (W ∩ P.B i).card := Set.ncard_coe_finset _

private lemma matchSet_ncard_le_Z (P : PieceSequence V D k s) (i : Fin s) (W : Finset V) :
    (matchSet P i W).ncard ≤ (W ∩ P.Z_i i).card := by
  have hsub : matchSet P i W ⊆
      (fun z => s((if h : ∃ b ∈ P.B i, P.H.Adj b z then h.choose else z), z)) ''
        ((W ∩ P.Z_i i : Finset V) : Set V) := by
    rintro e ⟨⟨heG, heW⟩, b, hb, z, hz, rfl⟩
    have hadj : P.H.Adj b z := by rwa [SimpleGraph.mem_edgeSet] at heG
    have hex : ∃ b' ∈ P.B i, P.H.Adj b' z := ⟨b, hb, hadj⟩
    refine ⟨z, mem_coe.2 (mem_inter.2 ⟨heW z (Sym2.mem_mk_right _ _), hz⟩), ?_⟩
    simp only [dite_eq_left hex]
    congr 1; exact P.hmatch_Z i z hz hex.choose hex.choose_spec.1 b hb hex.choose_spec.2 hadj
  calc (matchSet P i W).ncard
      ≤ _ := Set.ncard_le_ncard hsub ((W ∩ P.Z_i i).finite_toSet.image _)
    _ ≤ ((W ∩ P.Z_i i : Finset V) : Set V).ncard := Set.ncard_image_le (W ∩ P.Z_i i).finite_toSet
    _ = (W ∩ P.Z_i i).card := Set.ncard_coe_finset _

private lemma inducedEdgeCount_piece_le (P : PieceSequence V D k s) (i : Fin s) (W : Finset V) :
    inducedEdgeCount P.H (W ∩ (P.A i ∪ P.B i)) ≤ (k - 1) * (W ∩ P.B i).card := by
  let S := (W ∩ P.B i).biUnion fun b => (P.H.neighborFinset b ∩ P.A i).image fun a => s(a, b)
  have hsub : inducedEdgeSet P.H (W ∩ (P.A i ∪ P.B i)) ⊆ (S : Set (Sym2 V)) := by
    intro e ⟨heG, heW⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : P.H.Adj u v := heG
      have hu := (mem_inter.1 (heW u (Sym2.mem_mk_left _ _))).2
      have hv := (mem_inter.1 (heW v (Sym2.mem_mk_right _ _))).2
      obtain ⟨j, hj⟩ := P.hedges u v hadj
      have hji : j = i := by
        by_contra hne
        have hd := P.hdisj_pieces j i hne
        rcases hj with ⟨h1, _⟩ | ⟨_, h1⟩ | ⟨h1, _⟩ | ⟨_, h1⟩
        · exact Finset.disjoint_left.1 hd (mem_union_left _ h1) hu
        · exact Finset.disjoint_left.1 hd (mem_union_right _ h1) hu
        · exact Finset.disjoint_left.1 hd (mem_union_right _ h1) hu
        · exact Finset.disjoint_left.1 (disjoint_union_right.2 ⟨P.hdisj_ZA i, P.hdisj_ZB i⟩) (P.hZi_sub j h1) hu
      subst hji
      rcases hj with ⟨huA, hvB⟩ | ⟨hvA, huB⟩ | ⟨_, hvZ⟩ | ⟨_, huZ⟩
      · simp only [S, mem_coe, mem_biUnion, mem_image]
        exact ⟨v, mem_inter.2 ⟨(mem_inter.1 (heW v (Sym2.mem_mk_right _ _))).1, hvB⟩,
          u, mem_inter.2 ⟨(P.H.mem_neighborFinset v u).2 hadj.symm, huA⟩, rfl⟩
      · simp only [S, mem_coe, mem_biUnion, mem_image]
        exact ⟨u, mem_inter.2 ⟨(mem_inter.1 (heW u (Sym2.mem_mk_left _ _))).1, huB⟩,
          v, mem_inter.2 ⟨(P.H.mem_neighborFinset u v).2 hadj, hvA⟩, Sym2.eq_swap⟩
      · exact absurd hv (Finset.disjoint_left.1 (disjoint_union_right.2 ⟨P.hdisj_ZA j, P.hdisj_ZB j⟩) (P.hZi_sub j hvZ))
      · exact absurd hu (Finset.disjoint_left.1 (disjoint_union_right.2 ⟨P.hdisj_ZA j, P.hdisj_ZB j⟩) (P.hZi_sub j huZ))
  calc inducedEdgeCount P.H (W ∩ (P.A i ∪ P.B i))
      ≤ S.card := (Set.ncard_le_ncard hsub S.finite_toSet).trans_eq (Set.ncard_coe_finset S)
    _ ≤ ∑ b ∈ W ∩ P.B i, ((P.H.neighborFinset b ∩ P.A i).image fun a => s(a, b)).card := card_biUnion_le
    _ ≤ ∑ _b ∈ W ∩ P.B i, (k - 1) := sum_le_sum fun b hb =>
        card_image_le.trans (P.hright_deg i b (mem_inter.1 hb).2)
    _ = (k - 1) * (W ∩ P.B i).card := by simp [mul_comm]

private lemma inducedEdgeCount_pfx_succ_le (P : PieceSequence V D k s) (i : Fin s) (W : Finset V) :
    inducedEdgeCount P.H (W ∩ pfx P (i.val + 1)) ≤
      inducedEdgeCount P.H (W ∩ pfx P i.val) +
      inducedEdgeCount P.H (W ∩ (P.A i ∪ P.B i)) + (matchSet P i W).ncard := by
  have hsub : inducedEdgeSet P.H (W ∩ pfx P (i.val + 1)) ⊆
      inducedEdgeSet P.H (W ∩ pfx P i.val) ∪ inducedEdgeSet P.H (W ∩ (P.A i ∪ P.B i)) ∪ matchSet P i W := by
    intro e ⟨heG, heW⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : P.H.Adj u v := heG
      have hu := mem_inter.1 (heW u (Sym2.mem_mk_left _ _))
      have hv := mem_inter.1 (heW v (Sym2.mem_mk_right _ _))
      rw [pfx_succ] at hu hv
      have heW' : ∀ x ∈ s(u, v), x ∈ W := fun x hx => (mem_inter.1 (heW x hx)).1
      rcases mem_union.1 hu.2 with hu1 | hu2 <;> rcases mem_union.1 hv.2 with hv1 | hv2
      · exact Or.inl (Or.inl ⟨heG, fun x hx => by
          rcases Sym2.mem_iff.1 hx with rfl | rfl
          · exact mem_inter.2 ⟨hu.1, hu1⟩
          · exact mem_inter.2 ⟨hv.1, hv1⟩⟩)
      · obtain ⟨j, hj⟩ := P.hedges u v hadj
        have hji : j = i := by
          by_contra hne
          rcases hj with ⟨_, h2⟩ | ⟨h2, _⟩ | ⟨_, h2⟩ | ⟨h2, _⟩
          · exact Finset.disjoint_left.1 (P.hdisj_pieces j i hne) (mem_union_right _ h2) hv2
          · exact Finset.disjoint_left.1 (P.hdisj_pieces j i hne) (mem_union_left _ h2) hv2
          · exact Finset.disjoint_left.1 (disjoint_union_right.2 ⟨P.hdisj_ZA i, P.hdisj_ZB i⟩) (P.hZi_sub j h2) hv2
          · exact Finset.disjoint_left.1 (P.hdisj_pieces j i hne) (mem_union_right _ h2) hv2
        subst hji
        rcases hj with ⟨h1, _⟩ | ⟨_, h1⟩ | ⟨h1, _⟩ | ⟨hvB, huZ⟩
        · exact absurd hu1 (Finset.disjoint_right.1 (disj_pfx_piece P j) (mem_union_left _ h1))
        · exact absurd hu1 (Finset.disjoint_right.1 (disj_pfx_piece P j) (mem_union_right _ h1))
        · exact absurd hu1 (Finset.disjoint_right.1 (disj_pfx_piece P j) (mem_union_right _ h1))
        · exact Or.inr ⟨⟨heG, heW'⟩, v, hvB, u, huZ, Sym2.eq_swap⟩
      · obtain ⟨j, hj⟩ := P.hedges u v hadj
        have hji : j = i := by
          by_contra hne
          rcases hj with ⟨h1, _⟩ | ⟨_, h1⟩ | ⟨h1, _⟩ | ⟨_, h1⟩
          · exact Finset.disjoint_left.1 (P.hdisj_pieces j i hne) (mem_union_left _ h1) hu2
          · exact Finset.disjoint_left.1 (P.hdisj_pieces j i hne) (mem_union_right _ h1) hu2
          · exact Finset.disjoint_left.1 (P.hdisj_pieces j i hne) (mem_union_right _ h1) hu2
          · exact Finset.disjoint_left.1 (disjoint_union_right.2 ⟨P.hdisj_ZA i, P.hdisj_ZB i⟩) (P.hZi_sub j h1) hu2
        subst hji
        rcases hj with ⟨_, h2⟩ | ⟨h2, _⟩ | ⟨huB, hvZ⟩ | ⟨hvB, _⟩
        · exact absurd hv1 (Finset.disjoint_right.1 (disj_pfx_piece P j) (mem_union_right _ h2))
        · exact absurd hv1 (Finset.disjoint_right.1 (disj_pfx_piece P j) (mem_union_left _ h2))
        · exact Or.inr ⟨⟨heG, heW'⟩, u, huB, v, hvZ, rfl⟩
        · exact absurd hv1 (Finset.disjoint_right.1 (disj_pfx_piece P j) (mem_union_right _ hvB))
      · exact Or.inl (Or.inr ⟨heG, fun x hx => by
          rcases Sym2.mem_iff.1 hx with rfl | rfl
          · exact mem_inter.2 ⟨hu.1, hu2⟩
          · exact mem_inter.2 ⟨hv.1, hv2⟩⟩)
  have hf1 := inducedEdgeSet_finite P.H (W ∩ pfx P i.val)
  have hf2 := inducedEdgeSet_finite P.H (W ∩ (P.A i ∪ P.B i))
  have hf3 : (matchSet P i W).Finite := (inducedEdgeSet_finite P.H W).subset (fun _ h => h.1)
  calc inducedEdgeCount P.H (W ∩ pfx P (i.val + 1))
      ≤ _ := Set.ncard_le_ncard hsub ((hf1.union hf2).union hf3)
    _ ≤ (inducedEdgeSet P.H (W ∩ pfx P i.val) ∪ inducedEdgeSet P.H (W ∩ (P.A i ∪ P.B i))).ncard + (matchSet P i W).ncard :=
        Set.ncard_union_le _ _
    _ ≤ _ := Nat.add_le_add_right (Set.ncard_union_le _ _) _

private lemma inducedEdgeCount_decomp (P : PieceSequence V D k s) (W : Finset V) (m : ℕ) (hm : m ≤ s) :
    inducedEdgeCount P.H (W ∩ pfx P s) ≤ inducedEdgeCount P.H (W ∩ pfx P m) +
      (univ.filter fun j : Fin s => m ≤ j.val).sum fun j =>
        inducedEdgeCount P.H (W ∩ (P.A j ∪ P.B j)) + (matchSet P j W).ncard := by
  induction d : s - m generalizing m with
  | zero =>
    have hms : m = s := by omega
    subst hms; simp
  | succ d ih =>
    have hlt : m < s := by omega
    let i : Fin s := ⟨m, hlt⟩
    have h1 := ih (m + 1) (by omega) (by omega)
    have h2 := inducedEdgeCount_pfx_succ_le P i W
    have hsp : (univ.filter fun j : Fin s => m ≤ j.val) =
        insert i (univ.filter fun j : Fin s => m + 1 ≤ j.val) := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, i]; omega
    rw [hsp, sum_insert (by simp [i])]
    dsimp only [i] at h2 ⊢; omega

private lemma internal_neg_pfx_has_A (P : PieceSequence V D k s) (m : ℕ) {l : List V}
    (hl : IsSimplePathList P.H l) {r : List V} (hr_ne : r ≠ [])
    (hr_neg : ∀ x ∈ r, x ∉ pfx P m) {a b : V} (ha : a ∈ pfx P m) (hb : b ∈ pfx P m)
    (hinf : (a :: r ++ [b]) <:+: l) : ∃ x ∈ r, ∃ j : Fin s, m ≤ j.val ∧ x ∈ P.A j := by
  cases r with
  | nil => exact absurd rfl hr_ne
  | cons c r' =>
    have hch := isChain_of_infix hl.2.2 hinf
    have hac : P.H.Adj a c := (List.isChain_cons_cons.1 hch).1
    obtain ⟨j, hj⟩ := P.hedges a c hac
    have hc_not := hr_neg c (List.mem_cons_self ..)
    have hjm : m ≤ j.val := by
      by_contra hlt; push Not at hlt
      apply hc_not; simp only [pfx, mem_union, mem_biUnion, mem_filter, mem_univ, true_and]
      rcases hj with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
      · exact Or.inr ⟨j, hlt, Or.inr h⟩
      · exact Or.inr ⟨j, hlt, Or.inl h⟩
      · exact Or.inl (P.hZi_sub j h)
      · exact Or.inr ⟨j, hlt, Or.inr h⟩
    have haZ_hcB : a ∈ P.Z_i j ∧ c ∈ P.B j := by
      rcases hj with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨hcB, haZ⟩
      · exfalso; rcases mem_union.1 ha with hZ | hbi
        · exact Finset.disjoint_left.1 (P.hdisj_ZA j) hZ h
        · simp only [mem_biUnion, mem_filter, mem_univ, true_and] at hbi
          obtain ⟨q, hq, hqa⟩ := hbi
          exact Finset.disjoint_left.1 (P.hdisj_pieces q j (by intro e; subst e; omega)) hqa (mem_union_left _ h)
      · exfalso; rcases mem_union.1 ha with hZ | hbi
        · exact Finset.disjoint_left.1 (P.hdisj_ZB j) hZ h
        · simp only [mem_biUnion, mem_filter, mem_univ, true_and] at hbi
          obtain ⟨q, hq, hqa⟩ := hbi
          exact Finset.disjoint_left.1 (P.hdisj_pieces q j (by intro e; subst e; omega)) hqa (mem_union_right _ h)
      · exfalso; rcases mem_union.1 ha with hZ | hbi
        · exact Finset.disjoint_left.1 (P.hdisj_ZB j) hZ h
        · simp only [mem_biUnion, mem_filter, mem_univ, true_and] at hbi
          obtain ⟨q, hq, hqa⟩ := hbi
          exact Finset.disjoint_left.1 (P.hdisj_pieces q j (by intro e; subst e; omega)) hqa (mem_union_right _ h)
      · exact ⟨haZ, hcB⟩
    cases r' with
    | nil =>
      have hcb : P.H.Adj c b := (List.isChain_cons_cons.1 (List.isChain_cons_cons.1 hch).2).1
      obtain ⟨j', hj'⟩ := P.hedges c b hcb
      have hbZ : b ∈ P.Z_i j := by
        rcases hj' with ⟨h, _⟩ | ⟨hbA, hcB'⟩ | ⟨hcB', hZ⟩ | ⟨_, h⟩
        · exfalso
          by_cases e : j' = j
          · subst e; exact Finset.disjoint_left.1 (P.hdisj_AB j') h haZ_hcB.2
          · exact Finset.disjoint_left.1 (P.hdisj_pieces j' j e) (mem_union_left _ h) (mem_union_right _ haZ_hcB.2)
        · exfalso
          have hjj : j' = j := by
            by_contra e; exact Finset.disjoint_left.1 (P.hdisj_pieces j' j e) (mem_union_right _ hcB') (mem_union_right _ haZ_hcB.2)
          subst hjj
          rcases mem_union.1 hb with hZ | hbi
          · exact Finset.disjoint_left.1 (P.hdisj_ZA j') hZ hbA
          · simp only [mem_biUnion, mem_filter, mem_univ, true_and] at hbi
            obtain ⟨q, hq, hqb⟩ := hbi
            exact Finset.disjoint_left.1 (P.hdisj_pieces q j' (by intro e; subst e; omega)) hqb (mem_union_left _ hbA)
        · have hjj : j' = j := by
            by_contra e; exact Finset.disjoint_left.1 (P.hdisj_pieces j' j e) (mem_union_right _ hcB') (mem_union_right _ haZ_hcB.2)
          rwa [← hjj]
        · exact absurd (mem_union_left _ (P.hZi_sub j' h)) hc_not
      have hab : a = b := P.hmatch_B j c haZ_hcB.2 a haZ_hcB.1 b hbZ hac.symm hcb
      obtain ⟨s1, s2, hs⟩ := hinf
      have hnod := hl.2.1; rw [← hs] at hnod
      have hnod_mid := (List.nodup_append.1 (List.nodup_append.1 hnod).1).2.1
      simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnod_mid
      exact absurd (Or.inr hab) hnod_mid.1
    | cons d r'' =>
      have hcd : P.H.Adj c d := (List.isChain_cons_cons.1 (List.isChain_cons_cons.1 hch).2).1
      have hd_not := hr_neg d (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      obtain ⟨j', hj'⟩ := P.hedges c d hcd
      rcases hj' with ⟨h, _⟩ | ⟨hdA, hcB'⟩ | ⟨_, hdZ⟩ | ⟨_, hcZ⟩
      · have : j' = j := by
          by_contra e; exact Finset.disjoint_left.1 (P.hdisj_pieces j' j e) (mem_union_left _ h) (mem_union_right _ haZ_hcB.2)
        subst this; exact absurd h (Finset.disjoint_right.1 (P.hdisj_AB j') haZ_hcB.2)
      · have : j' = j := by
          by_contra e; exact Finset.disjoint_left.1 (P.hdisj_pieces j' j e) (mem_union_right _ hcB') (mem_union_right _ haZ_hcB.2)
        subst this; exact ⟨d, List.mem_cons_of_mem _ (List.mem_cons_self ..), j', hjm, hdA⟩
      · exact absurd (mem_union_left _ (P.hZi_sub j' hdZ)) hd_not
      · exact absurd (mem_union_left _ (P.hZi_sub j' hcZ)) hc_not

private lemma internal_neg_piece_len_ge_K (P : PieceSequence V D k s) (i : Fin s) {l : List V}
    (hl : IsSimplePathList P.H l) {q : List V} (hq_ne : q ≠ [])
    (hq_in : ∀ x ∈ q, x ∈ pfx P i.val) {a b : V} (ha : a ∈ P.A i ∪ P.B i) (hb : b ∈ P.A i ∪ P.B i)
    (hinf : (a :: q ++ [b]) <:+: l) : K_param k ≤ q.length := by
  have hch_all := isChain_of_infix hl.2.2 hinf
  have hnod_all : (a :: q ++ [b]).Nodup := by
    obtain ⟨s1, s2, hs⟩ := hinf; have := hl.2.1; rw [← hs] at this
    exact (List.nodup_append.1 (List.nodup_append.1 this).1).2.1
  have hq_nod : q.Nodup := by
    rw [List.cons_append] at hnod_all
    exact (List.nodup_append.1 (List.nodup_cons.1 hnod_all).2).1
  have hq_ch : q.IsChain P.H.Adj := isChain_of_infix hl.2.2
    (by obtain ⟨s1, s2, hs⟩ := hinf; exact ⟨s1 ++ [a], b :: s2, by simpa [List.append_assoc] using hs⟩)
  let z1 := q.head hq_ne
  let z2 := q.getLast hq_ne
  have hz1_mem : z1 ∈ q := List.head_mem hq_ne
  have hz2_mem : z2 ∈ q := List.getLast_mem hq_ne
  have h_edge_Zi : ∀ u ∈ P.A i ∪ P.B i, ∀ z ∈ pfx P i.val, P.H.Adj u z → u ∈ P.B i ∧ z ∈ P.Z_i i := by
    intro u hu z hz hadj; obtain ⟨j, hj⟩ := P.hedges u z hadj
    have hji : j = i := by
      by_contra hne; rcases hj with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · exact Finset.disjoint_left.1 (P.hdisj_pieces j i hne) (mem_union_left _ h) hu
      · exact Finset.disjoint_left.1 (P.hdisj_pieces j i hne) (mem_union_right _ h) hu
      · exact Finset.disjoint_left.1 (P.hdisj_pieces j i hne) (mem_union_right _ h) hu
      · exact Finset.disjoint_left.1 (disjoint_union_right.2 ⟨P.hdisj_ZA i, P.hdisj_ZB i⟩) (P.hZi_sub j h) hu
    subst hji
    rcases hj with ⟨_, h⟩ | ⟨h, _⟩ | ⟨huB, hzZ⟩ | ⟨hzB, _⟩
    · exact absurd hz (Finset.disjoint_right.1 (disj_pfx_piece P j) (mem_union_right _ h))
    · exact absurd hz (Finset.disjoint_right.1 (disj_pfx_piece P j) (mem_union_left _ h))
    · exact ⟨huB, hzZ⟩
    · exact absurd hz (Finset.disjoint_right.1 (disj_pfx_piece P j) (mem_union_right _ hzB))
  have h_a_z1 : P.H.Adj a z1 := by
    cases hq : q with
    | nil => exact absurd hq hq_ne
    | cons c r' =>
      simp only [z1, hq, List.head_cons] at hch_all ⊢
      exact (List.isChain_cons_cons.1 hch_all).1
  have h_z2_b : P.H.Adj z2 b := by
    have hinf2 : [z2, b] <:+: (a :: q ++ [b]) := ⟨a :: q.dropLast, [], by
      rw [List.append_nil, List.cons_append, List.cons_append]
      congr 1
      calc q.dropLast ++ [z2, b] = (q.dropLast ++ [z2]) ++ [b] := by simp [List.append_assoc]
        _ = q ++ [b] := by rw [List.dropLast_append_getLast hq_ne]⟩
    exact (List.isChain_cons_cons.1 (isChain_of_infix hch_all hinf2)).1
  obtain ⟨haB, hz1Z⟩ := h_edge_Zi a ha z1 (hq_in z1 hz1_mem) h_a_z1
  obtain ⟨hbB, hz2Z⟩ := h_edge_Zi b hb z2 (hq_in z2 hz2_mem) h_z2_b.symm
  have hne : z1 ≠ z2 := by
    intro heq
    have hql : q = [z1] := by
      cases hq : q with
      | nil => exact absurd hq hq_ne
      | cons c r' =>
        simp only [z1, z2, hq, List.head_cons] at heq hq_nod ⊢
        cases r' with
        | nil => rfl
        | cons d r'' =>
          have hgl : (c :: d :: r'').getLast (List.cons_ne_nil _ _) ∈ d :: r'' :=
            List.getLast_mem (List.cons_ne_nil _ _)
          exact absurd (heq ▸ hgl) (List.nodup_cons.1 hq_nod).1
    have hab : a = b := P.hmatch_Z i z1 hz1Z a haB b hbB h_a_z1 (heq ▸ h_z2_b.symm)
    rw [hql] at hnod_all
    simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnod_all
    exact absurd (Or.inr hab) hnod_all.1
  obtain ⟨Q, _, hQsup⟩ := exists_gPath_of_isSimplePathList ⟨hq_ne, hq_nod, hq_ch⟩
  have hQu : Q.u = z1 := by
    have := congrArg List.head? hQsup
    rw [walk_head?_support] at this
    simpa [z1, List.head?_eq_some_head hq_ne] using this
  have hQv : Q.v = z2 := by
    have := congrArg List.getLast? hQsup
    rw [show Q.walk.support.getLast? = some Q.v by
      rw [List.getLast?_eq_some_getLast Q.walk.support_ne_nil, Walk.getLast_support]] at this
    simpa [z2, List.getLast?_eq_some_getLast hq_ne] using this
  have hlt := P.hdist i Q.u (hQu ▸ hz1Z) Q.v (hQv ▸ hz2Z) (by rwa [hQu, hQv]) Q.walk
    (fun v hv => hq_in v (by rwa [← hQsup]))
  have hlen : Q.walk.length + 1 = q.length := by rw [← hQsup, Walk.length_support]
  omega

private lemma sum_filter_length_eq_card {α : Type*} [DecidableEq α]
    (Q : α → Prop) [DecidablePred Q] :
    ∀ (L : List (List α)),
      (∀ l ∈ L, l.Nodup) →
      (L.Pairwise fun l₁ l₂ => Disjoint l₁.toFinset l₂.toFinset) →
      (L.map fun l => (l.filter fun x => decide (Q x)).length).sum =
        ((L.foldr (fun (l : List α) (acc : Finset α) => l.toFinset ∪ acc) (∅ : Finset α)).filter Q).card
  | [], _, _ => by simp
  | l :: ls, hnod, hpw => by
    have hpw' := List.pairwise_cons.1 hpw
    have ih := sum_filter_length_eq_card Q ls
      (fun x hx => hnod x (List.mem_cons_of_mem _ hx)) hpw'.2
    have hdisj : Disjoint (l.toFinset.filter Q)
        ((ls.foldr (fun (x : List α) (acc : Finset α) => x.toFinset ∪ acc) (∅ : Finset α)).filter Q) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hxl : x ∈ l.toFinset := (mem_filter.1 hx1).1
      have hxls : x ∈ ls.foldr (fun (y : List α) (acc : Finset α) => y.toFinset ∪ acc) (∅ : Finset α) :=
        (mem_filter.1 hx2).1
      have : ∃ l' ∈ ls, x ∈ l'.toFinset := by
        have hmf : ∀ (M : List (List α)),
            x ∈ M.foldr (fun (y : List α) (acc : Finset α) => y.toFinset ∪ acc) (∅ : Finset α) →
            ∃ l' ∈ M, x ∈ l'.toFinset := by
          intro M hM; induction M with
          | nil => simp at hM
          | cons y ys ihy =>
            simp only [List.foldr_cons, mem_union] at hM
            rcases hM with hxy | hxys
            · exact ⟨y, List.mem_cons_self .., hxy⟩
            · obtain ⟨l', hl', hx'⟩ := ihy hxys; exact ⟨l', List.mem_cons_of_mem _ hl', hx'⟩
        exact hmf ls hxls
      obtain ⟨l', hl', hxl'⟩ := this
      exact Finset.disjoint_left.1 (hpw'.1 l' hl') hxl hxl'
    have hfilt_card : (l.filter fun x => decide (Q x)).length = (l.toFinset.filter Q).card := by
      have hnod_f : (l.filter fun x => decide (Q x)).Nodup :=
        (hnod l (List.mem_cons_self ..)).filter _
      rw [← List.toFinset_card_of_nodup hnod_f]
      congr 1; ext x; simp
    simp only [List.map_cons, List.sum_cons, List.foldr_cons, filter_union]
    rw [card_union_of_disjoint hdisj, hfilt_card, ih]

private lemma flatMap_splitRuns_props {α : Type*} [DecidableEq α]
    (Q : α → Prop) [DecidablePred Q] {G : SimpleGraph α} :
    ∀ (L : List (List α)),
      (∀ l ∈ L, IsSimplePathList G l) →
      (L.Pairwise fun l₁ l₂ => Disjoint l₁.toFinset l₂.toFinset) →
      (∀ q ∈ L.flatMap (splitRuns Q), IsSimplePathList G q ∧ ∀ x ∈ q, Q x) ∧
      ((L.flatMap (splitRuns Q)).Pairwise fun q₁ q₂ => Disjoint q₁.toFinset q₂.toFinset) ∧
      ((L.flatMap (splitRuns Q)).foldr (fun (q : List α) (acc : Finset α) => q.toFinset ∪ acc) (∅ : Finset α) =
        (L.foldr (fun (l : List α) (acc : Finset α) => l.toFinset ∪ acc) (∅ : Finset α)).filter Q)
  | [], _, _ => by simp
  | l :: ls, hval, hpw => by
    have hpw' := List.pairwise_cons.1 hpw
    have hl := hval l (List.mem_cons_self ..)
    have ⟨ih_val, ih_pw, ih_cov⟩ := flatMap_splitRuns_props Q ls
      (fun x hx => hval x (List.mem_cons_of_mem _ hx)) hpw'.2
    obtain ⟨hsr_mem, hsr_cov, hsr_nod, hsr_ch⟩ := splitRuns_props Q l
    obtain ⟨hsr_rnod, hsr_rpw⟩ := hsr_nod hl.2.1
    have hsr_val : ∀ q ∈ splitRuns Q l, IsSimplePathList G q ∧ ∀ x ∈ q, Q x := by
      intro q hq
      exact ⟨⟨(hsr_mem q hq).1, hsr_rnod q hq, hsr_ch G.Adj hl.2.2 q hq⟩, (hsr_mem q hq).2⟩
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      rw [List.flatMap_cons, List.mem_append] at hq
      rcases hq with h1 | h2
      · exact hsr_val q h1
      · exact ih_val q h2
    · rw [List.flatMap_cons, List.pairwise_append]
      refine ⟨?_, ih_pw, ?_⟩
      · exact hsr_rpw.imp fun h => by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          exact h x (List.mem_toFinset.1 hx1) (List.mem_toFinset.1 hx2)
      · intro q1 hq1 q2 hq2
        have hq1_sub : ∀ x ∈ q1, x ∈ l := fun x hx =>
          ((hsr_cov x).1 ⟨q1, hq1, hx⟩).1
        obtain ⟨l2, hl2, hq2_in⟩ := List.mem_flatMap.1 hq2
        have hq2_sub : ∀ x ∈ q2, x ∈ l2 := fun x hx =>
          (((splitRuns_props Q l2).2.1 x).1 ⟨q2, hq2_in, hx⟩).1
        rw [Finset.disjoint_left]; intro x hx1 hx2
        exact Finset.disjoint_left.1 (hpw'.1 l2 hl2)
          (List.mem_toFinset.2 (hq1_sub x (List.mem_toFinset.1 hx1)))
          (List.mem_toFinset.2 (hq2_sub x (List.mem_toFinset.1 hx2)))
    · rw [List.flatMap_cons, List.foldr_append, ih_cov, List.foldr_cons, filter_union]
      have hfold_l : ∀ (rs : List (List α)) (acc : Finset α),
          rs.foldr (fun q a => q.toFinset ∪ a) acc =
          (rs.foldr (fun q a => q.toFinset ∪ a) ∅) ∪ acc := by
        intro rs acc; induction rs with
        | nil => simp
        | cons r rs' ihr => simp [ihr, union_assoc]
      rw [hfold_l]
      congr 1; ext x
      simp only [mem_filter, List.mem_toFinset]
      have hmem_fold : x ∈ (splitRuns Q l).foldr (fun q a => q.toFinset ∪ a) ∅ ↔
          ∃ q ∈ splitRuns Q l, x ∈ q := by
        induction splitRuns Q l with
        | nil => simp
        | cons r rs' ihr => simp [ihr]
      rw [hmem_fold, hsr_cov]

private lemma length_flatMap_splitRuns_le {α : Type*} (Q : α → Prop) [DecidablePred Q] :
    ∀ L : List (List α),
      (L.flatMap (splitRuns Q)).length ≤ L.length + (L.map fun l => (internalNegRuns Q l).length).sum
  | [] => by simp
  | l :: ls => by
    have h1 := splitRuns_length_le_one_add_internal Q l
    have h2 := length_flatMap_splitRuns_le Q ls
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, List.length_cons]
    omega

private lemma length_flatMap_splitRuns_neg_le {α : Type*} (Q : α → Prop) [DecidablePred Q] :
    ∀ L : List (List α),
      (L.flatMap (splitRuns fun x => ¬ Q x)).length ≤
        2 * L.length + (L.map fun l => (internalNegRuns Q l).length).sum
  | [] => by simp
  | l :: ls => by
    have h1 := splitRuns_neg_length_le_two_add_internal Q l
    have h2 := length_flatMap_splitRuns_neg_le Q ls
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, List.length_cons]
    omega

private lemma piece_step_bound (hD : 32 ≤ D) (hk2 : 2 ≤ k) (hkD : k ≤ D)
    (P : PieceSequence V D k s) (i : Fin s) {W : Finset V} (hW : W ⊆ pfx P (i.val + 1))
    (hsmall : (W ∩ pfx P i.val).card ≤ 8 * D * C_nat k * (P.A i).card)
    {L : List (List V)} (hvalid : ∀ l ∈ L, IsSimplePathList P.H l)
    (hdisj : L.Pairwise fun l₁ l₂ => Disjoint l₁.toFinset l₂.toFinset)
    (hcov : L.foldr (fun l acc => l.toFinset ∪ acc) ∅ = W) :
    (inducedEdgeCount P.H W : ℝ) ≤
      (1 + τ_param D (k - 1)) * (W.card : ℝ) + (C_param (k - 1) + 2) * (L.length : ℝ) := by
  let W1 := W ∩ pfx P i.val
  let W2 := W ∩ (P.A i ∪ P.B i)
  have hdisj_12 : Disjoint W1 W2 := (disj_pfx_piece P i).mono inter_subset_right inter_subset_right
  have hunion : W = W1 ∪ W2 := by
    ext v
    constructor
    · intro hv
      rcases mem_union.1 (pfx_succ P i ▸ hW hv) with h1 | h2
      · exact mem_union_left _ (mem_inter.2 ⟨hv, h1⟩)
      · exact mem_union_right _ (mem_inter.2 ⟨hv, h2⟩)
    · intro hv
      rcases mem_union.1 hv with h1 | h2
      · exact (mem_inter.1 h1).1
      · exact (mem_inter.1 h2).1
  have hcardW : W.card = W1.card + W2.card := by rw [hunion, card_union_of_disjoint hdisj_12]
  have h_e1 : (inducedEdgeCount P.H W1 : ℝ) ≤ (1 + η_param D k) * (W1.card : ℝ) := by
    by_cases h0 : W1.card = 0
    · have hem : W1 = ∅ := card_eq_zero.1 h0
      have : inducedEdgeCount P.H W1 = 0 := by
        unfold inducedEdgeCount inducedEdgeSet
        have : {e : Sym2 V | e ∈ P.H.edgeSet ∧ ∀ v ∈ e, v ∈ W1} = ∅ := by
          ext e; induction e using Sym2.ind with
          | _ u v =>
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
            intro _ h; exact absurd (h u (Sym2.mem_mk_left _ _)) (by simp [hem])
        rw [this, Set.ncard_empty]
      simp [h0, this]
    · linarith [P.hloc_before i W1 inter_subset_right (by omega) hsmall]
  let isG (x : V) : Prop := x ∈ P.A i ∪ P.B i
  let R2 := L.flatMap (splitRuns isG)
  let R1 := L.flatMap (splitRuns (fun x => ¬ isG x))
  let rInt := (L.map fun l => (internalNegRuns isG l).length).sum
  have hr2_len : R2.length ≤ L.length + rInt := length_flatMap_splitRuns_le isG L
  have hr1_len : R1.length ≤ 2 * L.length + rInt := length_flatMap_splitRuns_neg_le isG L
  have hW_filt_neg : W.filter (fun x => ¬ isG x) = W1 := by
    ext x; simp only [W1, isG, mem_filter, mem_inter]
    constructor
    · rintro ⟨hxW, hnot⟩
      rcases mem_union.1 (pfx_succ P i ▸ hW hxW) with h1 | h2
      · exact ⟨hxW, h1⟩
      · exact absurd h2 hnot
    · rintro ⟨hxW, h1⟩
      exact ⟨hxW, Finset.disjoint_left.1 (disj_pfx_piece P i) h1⟩
  have hW_filt_pos : W.filter isG = W2 := by
    ext x; simp [W2, isG]
  have hmem_fold : ∀ (M : List (List V)) (x : V),
      x ∈ M.foldr (fun (l : List V) (acc : Finset V) => l.toFinset ∪ acc) ∅ ↔ ∃ l ∈ M, x ∈ l := by
    intro M x; induction M with | nil => simp | cons y ys ih => simp [ih]
  have h_rInt_K : K_param k * rInt ≤ W1.card := by
    have hpt : ∀ l ∈ L, K_param k * (internalNegRuns isG l).length ≤
        (l.filter fun x => decide (¬ isG x)).length := by
      intro l hl
      have hpr := internalNegRuns_props isG l
      have hmul_le : ∀ rs : List (List V), (∀ r ∈ rs, K_param k ≤ r.length) →
          K_param k * rs.length ≤ (rs.map List.length).sum := by
        intro rs hrs; induction rs with
        | nil => simp
        | cons r rs' ih =>
          have h1 := hrs r (List.mem_cons_self ..)
          have h2 := ih fun x hx => hrs x (List.mem_cons_of_mem _ hx)
          simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ]; omega
      refine (hmul_le (internalNegRuns isG l) ?_).trans hpr.2.2
      intro r hr
      obtain ⟨hr_ne, hr_neg, a, b, ha, hb, hinf⟩ := hpr.1 r hr
      have hr_in : ∀ x ∈ r, x ∈ pfx P i.val := by
        intro x hx
        have hxl : x ∈ l := hinf.subset (by simp [hx])
        have hxW : x ∈ W := by rw [← hcov, hmem_fold]; exact ⟨l, hl, hxl⟩
        rcases mem_union.1 (pfx_succ P i ▸ hW hxW) with h1 | h2
        · exact h1
        · exact absurd h2 (hr_neg x hx)
      exact internal_neg_piece_len_ge_K P i (hvalid l hl) hr_ne hr_in ha hb hinf
    have hsum_le : ∀ (M : List (List V)),
        (∀ l ∈ M, K_param k * (internalNegRuns isG l).length ≤ (l.filter fun x => decide (¬ isG x)).length) →
        K_param k * (M.map fun l => (internalNegRuns isG l).length).sum ≤
        (M.map fun l => (l.filter fun x => decide (¬ isG x)).length).sum := by
      intro M hM; induction M with
      | nil => simp
      | cons l ls ih =>
        have h1 := hM l (List.mem_cons_self ..)
        have h2 := ih fun x hx => hM x (List.mem_cons_of_mem _ hx)
        simp only [List.map_cons, List.sum_cons, Nat.mul_add]; omega
    have h1 := hsum_le L hpt
    have hfilt := sum_filter_length_eq_card (fun x => ¬ isG x) L (fun l hl => (hvalid l hl).2.1) hdisj
    rw [hcov, hW_filt_neg] at hfilt
    exact h1.trans_eq hfilt
  -- Bound e(W2) via P.hpiece_pcs i
  obtain ⟨hR2_val, hR2_pw, hR2_cov⟩ := flatMap_splitRuns_props isG L hvalid hdisj
  rw [hcov, hW_filt_pos] at hR2_cov
  let S2 : Set V := ((P.A i ∪ P.B i : Finset V) : Set V)
  let W2_sub : Finset S2 := univ.filter fun x => x.1 ∈ W2
  have hW2_card : W2_sub.card = W2.card := by
    let f : S2 ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    have hmap : W2_sub.map f = W2 := by
      ext v; simp only [W2_sub, f, mem_map, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨x, hx, hxv⟩ => hxv ▸ hx, fun hv => ⟨⟨v, (mem_inter.1 hv).2⟩, hv, rfl⟩⟩
    rw [← hmap, card_map]
  have hW2_edges : inducedEdgeCount P.H W2 = inducedEdgeCount (P.H.induce S2) W2_sub := by
    unfold inducedEdgeCount
    have himg : Sym2.map (Subtype.val : S2 → V) '' inducedEdgeSet (P.H.induce S2) W2_sub =
        inducedEdgeSet P.H W2 := by
      ext e; induction e using Sym2.ind with
      | _ u v =>
        simp only [Set.mem_image, inducedEdgeSet, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet]
        constructor
        · rintro ⟨s, ⟨hsG, hsW⟩, hmap⟩
          induction s using Sym2.ind with
          | _ a b =>
            change s(a.1, b.1) = s(u, v) at hmap
            have hadj : P.H.Adj a.1 b.1 := hsG
            have haW : a.1 ∈ W2 := (mem_filter.1 (hsW a (Sym2.mem_mk_left _ _))).2
            have hbW : b.1 ∈ W2 := (mem_filter.1 (hsW b (Sym2.mem_mk_right _ _))).2
            rcases Sym2.eq_iff.1 hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hadj, fun z hz => by rcases Sym2.mem_iff.1 hz with rfl | rfl <;> assumption⟩
            · exact ⟨hadj.symm, fun z hz => by rcases Sym2.mem_iff.1 hz with rfl | rfl <;> assumption⟩
        · rintro ⟨huv, hWuv⟩
          have hu : u ∈ W2 := hWuv u (Sym2.mem_mk_left _ _)
          have hv : v ∈ W2 := hWuv v (Sym2.mem_mk_right _ _)
          refine ⟨s(⟨u, (mem_inter.1 hu).2⟩, ⟨v, (mem_inter.1 hv).2⟩), ⟨huv, fun z hz => ?_⟩, rfl⟩
          rcases Sym2.mem_iff.1 hz with rfl | rfl <;> exact mem_filter.2 ⟨mem_univ _, by assumption⟩
    rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  have hR2_cov_sub : HasPathCover (P.H.induce S2) W2_sub R2.length := by
    let liftQ (q : List V) (hq : ∀ x ∈ q, x ∈ S2) : List S2 :=
      q.pmap (fun x hx => ⟨x, hx⟩) hq
    let hR2_in : ∀ q ∈ R2, ∀ x ∈ q, x ∈ S2 := fun q hq x hx => (hR2_val q hq).2 x hx
    let R2_sub : List (List S2) := R2.pmap (fun q hq => liftQ q hq) hR2_in
    have hlen_sub : R2_sub.length = R2.length := List.length_pmap
    rw [← hlen_sub]
    apply hasPathCover_of_pathLists (G := P.H.induce S2) (W := W2_sub) (L := R2_sub)
    · intro q' hq'
      obtain ⟨q, hq, rfl⟩ := List.mem_pmap.1 hq'
      have ⟨hq_sp, hq_in⟩ := hR2_val q hq
      refine ⟨by simpa [liftQ] using hq_sp.1, ?_, ?_⟩
      · have hnod_lift : ∀ (l : List V) (hl : ∀ x ∈ l, x ∈ S2), l.Nodup → (liftQ l hl).Nodup := by
          intro l hl hnod; induction l with
          | nil => simp [liftQ]
          | cons x xs ih =>
            have ⟨hx, hxs⟩ := List.nodup_cons.1 hnod
            simp only [liftQ, List.pmap, List.nodup_cons]
            refine ⟨fun hmem => ?_, ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)) hxs⟩
            obtain ⟨y, hy, heq⟩ := List.mem_pmap.1 hmem
            exact hx (by cases heq; exact hy)
        exact hnod_lift q _ hq_sp.2.1
      · have hch_lift : ∀ (l : List V) (hl : ∀ x ∈ l, x ∈ S2), l.IsChain P.H.Adj →
            (liftQ l hl).IsChain (P.H.induce S2).Adj := by
          intro l hl hch; induction l with
          | nil => simp [liftQ]
          | cons x xs ih =>
            cases xs with
            | nil => simp [liftQ]
            | cons y ys =>
              simp only [liftQ, List.pmap, List.isChain_cons_cons] at hch ⊢
              exact ⟨hch.1, ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)) hch.2⟩
        exact hch_lift q _ hq_sp.2.2
    · have hpw_map : ∀ (M : List (List V)) (hM : ∀ q ∈ M, ∀ x ∈ q, x ∈ S2),
          (M.Pairwise fun q₁ q₂ => Disjoint q₁.toFinset q₂.toFinset) →
          (M.pmap (fun q hq => liftQ q hq) hM).Pairwise fun q₁ q₂ => Disjoint q₁.toFinset q₂.toFinset := by
        intro M hM hpwM; induction M with
        | nil => simp
        | cons q qs ih =>
          have hpwM' := List.pairwise_cons.1 hpwM
          simp only [List.pmap, List.pairwise_cons]
          refine ⟨fun q' hq' => ?_, ih (fun r hr => hM r (List.mem_cons_of_mem _ hr)) hpwM'.2⟩
          obtain ⟨r, hr, rfl⟩ := List.mem_pmap.1 hq'
          rw [Finset.disjoint_left]; intro x hx1 hx2
          obtain ⟨a, ha, hax⟩ := List.mem_pmap.1 (List.mem_toFinset.1 hx1)
          obtain ⟨b, hb, hbx⟩ := List.mem_pmap.1 (List.mem_toFinset.1 hx2)
          have h1 : x.1 ∈ q := by cases hax; exact ha
          have h2 : x.1 ∈ r := by cases hbx; exact hb
          exact Finset.disjoint_left.1 (hpwM'.1 r hr) (List.mem_toFinset.2 h1) (List.mem_toFinset.2 h2)
      exact hpw_map R2 hR2_in hR2_pw
    · ext x
      simp only [W2_sub, mem_filter, mem_univ, true_and, ← hR2_cov]
      have hfold_mem : ∀ (M : List (List S2)) (a : S2),
          a ∈ M.foldr (fun q acc => q.toFinset ∪ acc) ∅ ↔ ∃ q ∈ M, a ∈ q := by
        intro M a; induction M with | nil => simp | cons r rs ih => simp [ih]
      rw [hfold_mem, hmem_fold]
      constructor
      · rintro ⟨q', hq', hxq'⟩
        obtain ⟨q, hq, rfl⟩ := List.mem_pmap.1 hq'
        obtain ⟨y, hy, hyx⟩ := List.mem_pmap.1 hxq'
        exact ⟨q, hq, by cases hyx; exact hy⟩
      · rintro ⟨q, hq, hxq⟩
        exact ⟨liftQ q (hR2_in q hq),
          List.mem_pmap.2 ⟨q, hq, rfl⟩,
          List.mem_pmap.2 ⟨x.1, hxq, rfl⟩⟩
  have h_e2 : (inducedEdgeCount P.H W2 : ℝ) ≤
      (1 + τ_param D (k - 1)) * (W2.card : ℝ) + C_param (k - 1) * (R2.length : ℝ) := by
    rw [hW2_edges, ← hW2_card]
    exact P.hpiece_pcs i W2_sub R2.length hR2_cov_sub
  -- Bound matchSet via R1 and filter_length_le_of_gap
  obtain ⟨hR1_val, hR1_pw, hR1_cov⟩ := flatMap_splitRuns_props (fun x => ¬ isG x) L hvalid hdisj
  rw [hcov, hW_filt_neg] at hR1_cov
  have hmatch_gap : K_param k * (W1 ∩ P.Z_i i).card ≤ K_param k * R1.length + W1.card := by
    have hpt : ∀ q ∈ R1, K_param k * (q.filter fun x => decide (x ∈ P.Z_i i)).length ≤ K_param k + q.length := by
      intro q hq
      apply filter_length_le_of_gap (fun x => x ∈ P.Z_i i) (K_param k) q
      intro a mid b ha hb hinf
      have hnod_q := (hR1_val q hq).1.2.1
      have hch_q := (hR1_val q hq).1.2.2
      have hnod_sub : (a :: mid ++ [b]).Nodup := by
        obtain ⟨s1, s2, hs⟩ := hinf; rw [← hs] at hnod_q
        exact (List.nodup_append.1 (List.nodup_append.1 hnod_q).1).2.1
      have hab : a ≠ b := by
        rw [List.cons_append] at hnod_sub
        intro heq; subst heq
        exact (List.nodup_cons.1 hnod_sub).1 (by simp)
      have hch_sub : (a :: mid ++ [b]).IsChain P.H.Adj := isChain_of_infix hch_q hinf
      obtain ⟨Q, _, hQsup⟩ := exists_gPath_of_isSimplePathList ⟨List.cons_ne_nil _ _, hnod_sub, hch_sub⟩
      change Q.walk.support = a :: mid ++ [b] at hQsup
      have hQu : Q.u = a := by
        have := congrArg List.head? hQsup; rw [walk_head?_support] at this; simpa using this
      have hQv : Q.v = b := by
        have := congrArg List.getLast? hQsup
        rw [show Q.walk.support.getLast? = some Q.v by
          rw [List.getLast?_eq_some_getLast Q.walk.support_ne_nil, Walk.getLast_support]] at this
        have hlast : (a :: mid ++ [b]).getLast? = some b := by
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
        rw [hlast] at this
        exact Option.some.inj this
      have hsup_in : ∀ v ∈ Q.walk.support, v ∈ pfx P i.val := by
        intro v hv
        have hvq : v ∈ q := hinf.subset (by rwa [← hQsup])
        have hvW1 : v ∈ W1 := by rw [← hR1_cov, hmem_fold]; exact ⟨q, hq, hvq⟩
        exact (mem_inter.1 hvW1).2
      have hlt := P.hdist i Q.u (hQu ▸ ha) Q.v (hQv ▸ hb) (by rwa [hQu, hQv]) Q.walk hsup_in
      have hlen : Q.walk.length + 1 = mid.length + 2 := by
        have := congrArg List.length hQsup
        rw [Walk.length_support] at this; simp at this; omega
      omega
    have hsum_gap : ∀ (M : List (List V)),
        (∀ q ∈ M, K_param k * (q.filter fun x => decide (x ∈ P.Z_i i)).length ≤ K_param k + q.length) →
        K_param k * (M.map fun q => (q.filter fun x => decide (x ∈ P.Z_i i)).length).sum ≤
        K_param k * M.length + (M.map List.length).sum := by
      intro M hM; induction M with
      | nil => simp
      | cons q qs ih =>
        have h1 := hM q (List.mem_cons_self ..)
        have h2 := ih fun x hx => hM x (List.mem_cons_of_mem _ hx)
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_succ]; omega
    have hsum1 := hsum_gap R1 hpt
    have hfilt1 := sum_filter_length_eq_card (fun x => x ∈ P.Z_i i) R1 (fun q hq => (hR1_val q hq).1.2.1) hR1_pw
    have hfilt2 := sum_filter_length_eq_card (fun _ : V => True) R1 (fun q hq => (hR1_val q hq).1.2.1) hR1_pw
    rw [hR1_cov] at hfilt1 hfilt2
    have heq1 : W1.filter (fun x => x ∈ P.Z_i i) = W1 ∩ P.Z_i i := by ext x; simp
    have heq2 : (R1.map fun q => (q.filter fun _ => decide True).length).sum = (R1.map List.length).sum := by
      congr 1; exact List.map_congr_left fun q _ => by simp
    have heq3 : W1.filter (fun _ => True) = W1 := by ext x; simp
    rw [heq1] at hfilt1; rw [heq2, heq3] at hfilt2
    rw [hfilt1, hfilt2] at hsum1
    exact hsum1
  have hmatch_le_Z1 : (matchSet P i W).ncard ≤ (W1 ∩ P.Z_i i).card := by
    refine (matchSet_ncard_le_Z P i W).trans (card_le_card ?_)
    intro x hx; rcases mem_inter.1 hx with ⟨hxW, hxZi⟩
    exact mem_inter.2 ⟨mem_inter.2 ⟨hxW, mem_union_left _ (P.hZi_sub i hxZi)⟩, hxZi⟩
  -- Combine all real inequalities
  have hK_pos : (0 : ℝ) < (K_param k : ℝ) := by exact_mod_cast K_param_pos hk2
  have h_rInt_R : (rInt : ℝ) ≤ (W1.card : ℝ) / (K_param k : ℝ) := by
    rw [le_div_iff₀ hK_pos]; have : (K_param k : ℝ) * (rInt : ℝ) ≤ (W1.card : ℝ) := by exact_mod_cast h_rInt_K
    linarith
  have h_match_R : ((matchSet P i W).ncard : ℝ) ≤ (R1.length : ℝ) + (W1.card : ℝ) / (K_param k : ℝ) := by
    have h1 : (K_param k : ℝ) * ((matchSet P i W).ncard : ℝ) ≤
        (K_param k : ℝ) * (R1.length : ℝ) + (W1.card : ℝ) := by
      have : K_param k * (matchSet P i W).ncard ≤ K_param k * R1.length + W1.card :=
        (Nat.mul_le_mul_left _ hmatch_le_Z1).trans hmatch_gap
      exact_mod_cast this
    have h2 : ((matchSet P i W).ncard : ℝ) ≤ ((K_param k : ℝ) * (R1.length : ℝ) + (W1.card : ℝ)) / (K_param k : ℝ) := by
      rw [le_div_iff₀ hK_pos]; linarith
    have h3 : ((K_param k : ℝ) * (R1.length : ℝ) + (W1.card : ℝ)) / (K_param k : ℝ) =
        (R1.length : ℝ) + (W1.card : ℝ) / (K_param k : ℝ) := by
      rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt hK_pos)]
    linarith
  have h_decomp_nat : inducedEdgeCount P.H W ≤
      inducedEdgeCount P.H W1 + inducedEdgeCount P.H W2 + (matchSet P i W).ncard := by
    have hW_eq : W ∩ pfx P (i.val + 1) = W := inter_eq_left.2 hW
    have := inducedEdgeCount_pfx_succ_le P i W
    rwa [hW_eq] at this
  have h_decomp_R : (inducedEdgeCount P.H W : ℝ) ≤
      (inducedEdgeCount P.H W1 : ℝ) + (inducedEdgeCount P.H W2 : ℝ) + ((matchSet P i W).ncard : ℝ) := by
    exact_mod_cast h_decomp_nat
  have h_R2_R : (R2.length : ℝ) ≤ (L.length : ℝ) + (rInt : ℝ) := by exact_mod_cast hr2_len
  have h_R1_R : (R1.length : ℝ) ≤ 2 * (L.length : ℝ) + (rInt : ℝ) := by exact_mod_cast hr1_len
  have hC_pos : 0 ≤ C_param (k - 1) := (C_param_pos (by omega)).le
  have hK_tau := C_add_two_div_K_le_tau_sub_eta hD hk2 hkD
  have hcardW_R : (W.card : ℝ) = (W1.card : ℝ) + (W2.card : ℝ) := by exact_mod_cast hcardW
  have hW1_nn : (0 : ℝ) ≤ (W1.card : ℝ) := Nat.cast_nonneg _
  have h_coeff : (C_param (k - 1) + 1) * (rInt : ℝ) + (W1.card : ℝ) / (K_param k : ℝ) ≤
      (τ_param D (k - 1) - η_param D k) * (W1.card : ℝ) := by
    calc (C_param (k - 1) + 1) * (rInt : ℝ) + (W1.card : ℝ) / (K_param k : ℝ)
        ≤ (C_param (k - 1) + 1) * ((W1.card : ℝ) / (K_param k : ℝ)) + (W1.card : ℝ) / (K_param k : ℝ) := by
          nlinarith
      _ = ((C_param (k - 1) + 2) / (K_param k : ℝ)) * (W1.card : ℝ) := by ring
      _ ≤ (τ_param D (k - 1) - η_param D k) * (W1.card : ℝ) := by
          exact mul_le_mul_of_nonneg_right hK_tau hW1_nn
  have hCR2 : C_param (k - 1) * (R2.length : ℝ) ≤ C_param (k - 1) * ((L.length : ℝ) + (rInt : ℝ)) :=
    mul_le_mul_of_nonneg_left h_R2_R hC_pos
  have hW_id : (1 + η_param D k) * (W1.card : ℝ) + (1 + τ_param D (k - 1)) * (W2.card : ℝ) +
      (τ_param D (k - 1) - η_param D k) * (W1.card : ℝ) = (1 + τ_param D (k - 1)) * (W.card : ℝ) := by
    rw [hcardW_R]; ring
  have hC_id : C_param (k - 1) * ((L.length : ℝ) + (rInt : ℝ)) + (2 * (L.length : ℝ) + (rInt : ℝ)) =
      (C_param (k - 1) + 2) * (L.length : ℝ) + (C_param (k - 1) + 1) * (rInt : ℝ) := by ring
  linarith

end Lemma53Proof

/-- **Lemma 5.3** (Wang, arXiv:2612.28629): Path-cover sparsity of a piece sequence `H_s`. -/
theorem lemma_5_3 {V : Type*} [Fintype V] [DecidableEq V] {D k s : ℕ}
    (hD : 32 ≤ D) (hk2 : 2 ≤ k) (hkD : k ≤ D) (P : PieceSequence V D k s)
    (hV_cov : ∀ v : V, v ∈ P.Z ∪ univ.biUnion (fun i : Fin s => P.A i ∪ P.B i)) :
    PathCoverSparse P.H (τ_param D k) (C_param k) := by
  classical
  intro W p ⟨L, hlen, hpw, hcov⟩
  by_cases hW0 : W.card = 0
  · have hWe : W = ∅ := card_eq_zero.1 hW0
    subst hWe
    have he0 : inducedEdgeCount P.H ∅ = 0 := by
      unfold inducedEdgeCount inducedEdgeSet
      have : {e : Sym2 V | e ∈ P.H.edgeSet ∧ ∀ v ∈ e, v ∈ (∅ : Finset V)} = ∅ := by
        ext e; induction e using Sym2.ind with
        | _ u v =>
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro _ h; exact absurd (h u (Sym2.mem_mk_left _ _)) (by simp)
      rw [this, Set.ncard_empty]
    rw [he0]; simp only [Nat.cast_zero, card_empty, mul_zero, zero_add]
    have hC := (C_param_pos (by omega : 1 ≤ k)).le
    positivity
  have hW_pos : 1 ≤ W.card := by omega
  -- Convert `L : List (GPath P.H)` to `LL : List (List V)`
  let LL : List (List V) := L.map fun Q => Q.walk.support
  have hLL_len : LL.length ≤ p := by simpa [LL] using hlen
  have hLL_val : ∀ l ∈ LL, IsSimplePathList P.H l := by
    intro l hl; obtain ⟨Q, _, rfl⟩ := List.mem_map.1 hl
    exact isSimplePathList_of_gPath Q
  have hLL_pw : LL.Pairwise fun l₁ l₂ => Disjoint l₁.toFinset l₂.toFinset := by
    exact hpw.map (f := fun Q : GPath P.H => Q.walk.support) fun _ _ h => by simpa [GPath.verts] using h
  have hLL_cov : LL.foldr (fun l acc => l.toFinset ∪ acc) ∅ = W := by
    rw [← hcov]; dsimp [LL]
    clear hlen hpw hcov hLL_len hLL_val hLL_pw
    induction L with
    | nil => simp
    | cons Q Qs ih => simp only [List.map_cons, List.foldr_cons, ih]; rfl
  have hW_sub_s : W ⊆ pfx P s := by
    intro v _
    have hv := hV_cov v
    simp only [pfx, mem_union, mem_biUnion, mem_filter, mem_univ, true_and] at hv ⊢
    rcases hv with hZ | ⟨i, hi⟩
    · exact Or.inl hZ
    · exact Or.inr ⟨i, i.isLt, hi⟩
  -- Choose the cutoff `m ∈ [0, s]`
  let good : Finset (Fin s) := univ.filter fun j => W.card ≤ 8 * D * C_nat k * (P.A j).card
  let m : ℕ := if h : good.Nonempty then (good.max' h).val + 1 else 0
  have hm_le : m ≤ s := by
    dsimp [m]; split_ifs with h
    · exact (good.max' h).isLt
    · exact Nat.zero_le s
  have hm_tail_lt : ∀ r : Fin s, m ≤ r.val → 8 * D * C_nat k * (P.A r).card < W.card := by
    intro r hr
    by_contra hle; push Not at hle
    have hr_good : r ∈ good := mem_filter.2 ⟨mem_univ _, hle⟩
    have hne : good.Nonempty := ⟨r, hr_good⟩
    have hmax : r ≤ good.max' hne := le_max' good r hr_good
    have : m = (good.max' hne).val + 1 := by simp [m, hne]
    have : r.val ≤ (good.max' hne).val := hmax
    omega
  let tailIdx : Finset (Fin s) := univ.filter fun j => m ≤ j.val
  let U : ℕ := tailIdx.sum fun j => (P.A j).card
  let A_tail : Finset V := tailIdx.biUnion P.A
  let B_tail : Finset V := tailIdx.biUnion P.B
  have hAtail_card : A_tail.card ≤ U := card_biUnion_le
  have hU_bound : 4 * D * C_nat k * U ≤ W.card := by
    by_cases hms : m < s
    · have hgeom := geom_sum_A_le P (s - m) m hms rfl
      have hlt := hm_tail_lt ⟨m, hms⟩ le_rfl
      have h1 : 4 * D * C_nat k * U ≤ 4 * D * C_nat k * (2 * (P.A ⟨m, hms⟩).card) :=
        Nat.mul_le_mul_left _ hgeom
      have h2 : 4 * D * C_nat k * (2 * (P.A ⟨m, hms⟩).card) = 8 * D * C_nat k * (P.A ⟨m, hms⟩).card := by ring
      omega
    · have hem : tailIdx = ∅ := by
        ext j; simp only [tailIdx, mem_filter, mem_univ, true_and, notMem_empty, iff_false]; omega
      have hU0 : U = 0 := by simp [U, hem]
      rw [hU0]; simp
  -- Bound the number of paths in `LL' := LL.flatMap (splitRuns (· ∈ pfx P m))`
  let LL' := LL.flatMap (splitRuns fun x => x ∈ pfx P m)
  obtain ⟨hLL'_val, hLL'_pw, hLL'_cov⟩ := flatMap_splitRuns_props (fun x => x ∈ pfx P m) LL hLL_val hLL_pw
  rw [hLL_cov] at hLL'_cov
  have hLL'_cov' : LL'.foldr (fun q acc => q.toFinset ∪ acc) ∅ = W ∩ pfx P m := by
    rw [hLL'_cov]; ext x; simp
  have hLL'_len : LL'.length ≤ p + U := by
    let rInt := (LL.map fun l => (internalNegRuns (fun x => x ∈ pfx P m) l).length).sum
    have h1 : LL'.length ≤ LL.length + rInt := length_flatMap_splitRuns_le (fun x => x ∈ pfx P m) LL
    have h2 : rInt ≤ A_tail.card := by
      let allRuns : List (List V) := LL.flatMap (internalNegRuns fun x => x ∈ pfx P m)
      have hrInt_eq : rInt = allRuns.length := by
        have haux : ∀ M : List (List V),
            (M.map fun l => (internalNegRuns (fun x => x ∈ pfx P m) l).length).sum =
            (M.flatMap (internalNegRuns fun x => x ∈ pfx P m)).length := by
          intro M; induction M with | nil => simp | cons l ls ih => simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, ih]
        exact haux LL
      rw [hrInt_eq]
      have hall_hasA : ∀ r ∈ allRuns, ∃ x ∈ r, x ∈ A_tail := by
        intro r hr
        obtain ⟨l, hl, hr_in⟩ := List.mem_flatMap.1 hr
        obtain ⟨hr_ne, hr_neg, a, b, ha, hb, hinf⟩ := (internalNegRuns_props (fun x => x ∈ pfx P m) l).1 r hr_in
        obtain ⟨x, hxr, j, hjm, hxA⟩ := internal_neg_pfx_has_A P m (hLL_val l hl) hr_ne hr_neg ha hb hinf
        exact ⟨x, hxr, mem_biUnion.2 ⟨j, mem_filter.2 ⟨mem_univ _, hjm⟩, hxA⟩⟩
      have hall_pw : allRuns.Pairwise fun r₁ r₂ => ∀ x ∈ r₁, x ∉ r₂ := by
        have haux : ∀ (M : List (List V)),
            (∀ l ∈ M, IsSimplePathList P.H l) →
            (M.Pairwise fun l₁ l₂ => Disjoint l₁.toFinset l₂.toFinset) →
            (M.flatMap (internalNegRuns fun x => x ∈ pfx P m)).Pairwise fun r₁ r₂ => ∀ x ∈ r₁, x ∉ r₂ := by
          intro M hMv hMpw; induction M with
          | nil => simp
          | cons l ls ih =>
            have hpw' := List.pairwise_cons.1 hMpw
            rw [List.flatMap_cons, List.pairwise_append]
            refine ⟨(internalNegRuns_props _ l).2.1 (hMv l (List.mem_cons_self ..)).2.1,
              ih (fun x hx => hMv x (List.mem_cons_of_mem _ hx)) hpw'.2, ?_⟩
            intro r1 hr1 r2 hr2 x hx1 hx2
            obtain ⟨l2, hl2, hr2_in⟩ := List.mem_flatMap.1 hr2
            obtain ⟨_, _, a1, b1, _, _, hinf1⟩ := (internalNegRuns_props _ l).1 r1 hr1
            obtain ⟨_, _, a2, b2, _, _, hinf2⟩ := (internalNegRuns_props _ l2).1 r2 hr2_in
            have hxl : x ∈ l := hinf1.subset (by simp [hx1])
            have hxl2 : x ∈ l2 := hinf2.subset (by simp [hx2])
            exact Finset.disjoint_left.1 (hpw'.1 l2 hl2) (List.mem_toFinset.2 hxl) (List.mem_toFinset.2 hxl2)
        exact haux LL hLL_val hLL_pw
      have hcard_le : ∀ (rs : List (List V)),
          (∀ r ∈ rs, ∃ x ∈ r, x ∈ A_tail) →
          (rs.Pairwise fun r₁ r₂ => ∀ x ∈ r₁, x ∉ r₂) →
          rs.length ≤ A_tail.card := by
        intro rs hrs hpw_rs
        let f : Fin rs.length → V := fun t => (hrs (rs[t]) (List.getElem_mem t.isLt)).choose
        have hf_mem : ∀ t, f t ∈ A_tail := fun t => (hrs (rs[t]) (List.getElem_mem t.isLt)).choose_spec.2
        have hf_in : ∀ t, f t ∈ rs[t] := fun t => (hrs (rs[t]) (List.getElem_mem t.isLt)).choose_spec.1
        have hf_inj : Function.Injective f := by
          intro t1 t2 heq
          by_contra hne
          rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · exact (List.pairwise_iff_getElem.1 hpw_rs t1.val t2.val t1.isLt t2.isLt hlt)
              (f t1) (hf_in t1) (heq ▸ hf_in t2)
          · exact (List.pairwise_iff_getElem.1 hpw_rs t2.val t1.val t2.isLt t1.isLt hgt)
              (f t2) (hf_in t2) (heq.symm ▸ hf_in t1)
        have hsub : (univ.image f) ⊆ A_tail := by
          intro v hv; obtain ⟨t, _, rfl⟩ := mem_image.1 hv; exact hf_mem t
        calc rs.length = (univ : Finset (Fin rs.length)).card := by simp
          _ = (univ.image f).card := (card_image_of_injective _ hf_inj).symm
          _ ≤ A_tail.card := card_le_card hsub
      exact hcard_le allRuns hall_hasA hall_pw
    omega
  -- Bound `(W ∩ B_tail).card ≤ 2 * (U + p)`
  have hBtail_bound : (tailIdx.sum fun j => (W ∩ P.B j).card) ≤ 2 * (U + p) := by
    have hsum_eq : (tailIdx.sum fun j => (W ∩ P.B j).card) = (W ∩ B_tail).card := by
      have hbi : W ∩ B_tail = tailIdx.biUnion fun j => W ∩ P.B j := by
        ext x; simp only [B_tail, mem_inter, mem_biUnion]
        exact ⟨fun ⟨hxW, j, hj, hxB⟩ => ⟨j, hj, hxW, hxB⟩, fun ⟨j, hj, hxW, hxB⟩ => ⟨hxW, j, hj, hxB⟩⟩
      rw [hbi, card_biUnion]
      intro i _ j _ hij
      exact ((P.hdisj_pieces i j hij).mono subset_union_right subset_union_right).mono
        inter_subset_right inter_subset_right
    rw [hsum_eq]
    let adjSet (l : List V) (a : V) : Finset V :=
      if h : l.Nodup then (exists_finset_adjInList_card_le_two l h a).choose.filter (adjInList l a) else ∅
    have hadjSet_spec : ∀ l, l.Nodup → ∀ a, (∀ b, b ∈ adjSet l a ↔ adjInList l a b) ∧ (adjSet l a).card ≤ 2 := by
      intro l hl a
      have hspec := (exists_finset_adjInList_card_le_two l hl a).choose_spec
      simp only [adjSet, hl, ↓reduceDIte]
      refine ⟨fun b => ⟨fun hb => (mem_filter.1 hb).2, fun hab => mem_filter.2 ⟨hspec.2 b hab, hab⟩⟩,
        (card_filter_le _ _).trans hspec.1⟩
    let S_adj : Finset V := A_tail.biUnion fun a =>
      (LL.foldr (fun (l : List V) (acc : Finset V) => adjSet l a ∪ acc) ∅)
    let S_end : Finset V := LL.foldr (fun (l : List V) (acc : Finset V) =>
      (l.head?.toFinset ∪ l.getLast?.toFinset) ∪ acc) ∅
    have hcov_B : W ∩ B_tail ⊆ S_adj ∪ S_end := by
      intro b hb
      rcases mem_inter.1 hb with ⟨hbW, hbB⟩
      obtain ⟨j, hj_tail, hbBj⟩ := mem_biUnion.1 hbB
      have hb_in_LL : ∃ l ∈ LL, b ∈ l := by
        rw [← hLL_cov] at hbW
        have hmf : ∀ (M : List (List V)),
            b ∈ M.foldr (fun (l : List V) (acc : Finset V) => l.toFinset ∪ acc) ∅ → ∃ l ∈ M, b ∈ l := by
          intro M hM; induction M with
          | nil => simp at hM
          | cons y ys ih =>
            simp only [List.foldr_cons, mem_union, List.mem_toFinset] at hM
            rcases hM with h | h
            · exact ⟨y, List.mem_cons_self .., h⟩
            · obtain ⟨l', hl', hb'⟩ := ih h; exact ⟨l', List.mem_cons_of_mem _ hl', hb'⟩
        exact hmf LL hbW
      obtain ⟨l, hl, hbl⟩ := hb_in_LL
      by_cases hexA : ∃ a ∈ A_tail, adjInList l a b
      · obtain ⟨a, haA, hab⟩ := hexA
        refine mem_union_left _ (mem_biUnion.2 ⟨a, haA, ?_⟩)
        have hspec := hadjSet_spec l (hLL_val l hl).2.1 a
        have hbS : b ∈ adjSet l a := (hspec.1 b).2 hab
        have hmf : ∀ (M : List (List V)), l ∈ M →
            b ∈ M.foldr (fun (y : List V) (acc : Finset V) => adjSet y a ∪ acc) ∅ := by
          intro M hM; induction M with
          | nil => simp at hM
          | cons y ys ih =>
            rcases List.mem_cons.1 hM with rfl | hM'
            · exact mem_union_left _ hbS
            · exact mem_union_right _ (ih hM')
        exact hmf LL hl
      · push Not at hexA
        refine mem_union_right _ ?_
        have huniq : ∀ x y, adjInList l b x → adjInList l b y → x = y := by
          intro x y hbx hby
          have hadj_x : P.H.Adj b x := adj_of_adjInList (hLL_val l hl).2.2 hbx
          have hadj_y : P.H.Adj b y := adj_of_adjInList (hLL_val l hl).2.2 hby
          have h_to_Z : ∀ u, adjInList l b u → P.H.Adj b u → u ∈ P.Z_i j := by
            intro u hbu hadj_u
            obtain ⟨j', hj'⟩ := P.hedges b u hadj_u
            have hjj : j' = j := by
              by_contra hne; rcases hj' with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩
              · exact Finset.disjoint_left.1 (P.hdisj_pieces j' j hne) (mem_union_left _ h) (mem_union_right _ hbBj)
              · exact Finset.disjoint_left.1 (P.hdisj_pieces j' j hne) (mem_union_right _ h) (mem_union_right _ hbBj)
              · exact Finset.disjoint_left.1 (P.hdisj_pieces j' j hne) (mem_union_right _ h) (mem_union_right _ hbBj)
              · exact Finset.disjoint_left.1 (P.hdisj_ZB j) (P.hZi_sub j' h) hbBj
            subst hjj
            rcases hj' with ⟨hbA, _⟩ | ⟨huA, _⟩ | ⟨_, huZ⟩ | ⟨_, hbZ⟩
            · exact absurd hbA (Finset.disjoint_right.1 (P.hdisj_AB j') hbBj)
            · exfalso
              have huAt : u ∈ A_tail := mem_biUnion.2 ⟨j', hj_tail, huA⟩
              exact hexA u huAt (by rcases hbu with ⟨s1, s2, hs⟩ | ⟨s1, s2, hs⟩; exact Or.inr ⟨s1, s2, hs⟩; exact Or.inl ⟨s1, s2, hs⟩)
            · exact huZ
            · exact absurd hbBj (Finset.disjoint_left.1 (P.hdisj_ZB j') (P.hZi_sub j' hbZ))
          exact P.hmatch_B j b hbBj x (h_to_Z x hbx hadj_x) y (h_to_Z y hby hadj_y) hadj_x hadj_y
        have hend := endpoint_of_unique_adjInList (hLL_val l hl).2.1 hbl huniq
        have hb_end : b ∈ l.head?.toFinset ∪ l.getLast?.toFinset := by
          rcases hend with h1 | h2
          · exact mem_union_left _ (by simp [h1])
          · exact mem_union_right _ (by simp [h2])
        have hmf : ∀ (M : List (List V)), l ∈ M →
            b ∈ M.foldr (fun (y : List V) (acc : Finset V) => (y.head?.toFinset ∪ y.getLast?.toFinset) ∪ acc) ∅ := by
          intro M hM; induction M with
          | nil => simp at hM
          | cons y ys ih =>
            rcases List.mem_cons.1 hM with rfl | hM'
            · exact mem_union_left _ hb_end
            · exact mem_union_right _ (ih hM')
        exact hmf LL hl
    have hSadj_card : S_adj.card ≤ 2 * U := by
      calc S_adj.card
          ≤ ∑ a ∈ A_tail, (LL.foldr (fun (l : List V) (acc : Finset V) => adjSet l a ∪ acc) ∅).card :=
            card_biUnion_le
        _ ≤ ∑ _a ∈ A_tail, 2 := sum_le_sum fun a _ => by
            have hfold_le : ∀ (M : List (List V)),
                (∀ l ∈ M, l.Nodup) →
                (M.Pairwise fun l₁ l₂ => Disjoint l₁.toFinset l₂.toFinset) →
                (M.foldr (fun (l : List V) (acc : Finset V) => adjSet l a ∪ acc) ∅).card ≤ 2 := by
              intro M hMnod hpwM
              by_cases hex : ∃ l ∈ M, a ∈ l
              · obtain ⟨l0, hl0, hal0⟩ := hex
                have hsub : M.foldr (fun (l : List V) (acc : Finset V) => adjSet l a ∪ acc) ∅ ⊆
                    adjSet l0 a := by
                  intro x hx
                  have : ∃ l ∈ M, x ∈ adjSet l a := by
                    clear hMnod hpwM hl0 hal0; induction M with
                    | nil => simp at hx
                    | cons y ys ih =>
                      simp only [List.foldr_cons, mem_union] at hx
                      rcases hx with h | h
                      · exact ⟨y, List.mem_cons_self .., h⟩
                      · obtain ⟨l, hl, hxl⟩ := ih h; exact ⟨l, List.mem_cons_of_mem _ hl, hxl⟩
                  obtain ⟨l, hl, hxl⟩ := this
                  have hal : a ∈ l := by
                    have hax := ((hadjSet_spec l (hMnod l hl) a).1 x).1 hxl
                    rcases hax with ⟨s1, s2, hs⟩ | ⟨s1, s2, hs⟩ <;> (rw [← hs]; simp)
                  have heq : l = l0 := by
                    by_contra hne
                    have hdisj_ll0 : Disjoint l.toFinset l0.toFinset := by
                      clear hMnod hxl hx; induction M with
                      | nil => simp at hl
                      | cons y ys ih =>
                        have hpw' := List.pairwise_cons.1 hpwM
                        rcases List.mem_cons.1 hl with rfl | hl' <;> rcases List.mem_cons.1 hl0 with rfl | hl0'
                        · exact absurd rfl hne
                        · exact hpw'.1 l0 hl0'
                        · exact (hpw'.1 l hl').symm
                        · exact ih hpw'.2 hl0' hl'
                    exact Finset.disjoint_left.1 hdisj_ll0 (List.mem_toFinset.2 hal) (List.mem_toFinset.2 hal0)
                  subst heq; exact hxl
                exact (card_le_card hsub).trans (hadjSet_spec l0 (hMnod l0 hl0) a).2
              · push Not at hex
                have hem : M.foldr (fun (l : List V) (acc : Finset V) => adjSet l a ∪ acc) ∅ = ∅ := by
                  clear hpwM; induction M with
                  | nil => rfl
                  | cons y ys ih =>
                    have hay : a ∉ y := hex y (List.mem_cons_self ..)
                    have hy_em : adjSet y a = ∅ := by
                      ext x; simp only [notMem_empty, iff_false]
                      intro hx
                      have hax := ((hadjSet_spec y (hMnod y (List.mem_cons_self ..)) a).1 x).1 hx
                      exact hay (by rcases hax with ⟨s1, s2, hs⟩ | ⟨s1, s2, hs⟩ <;> (rw [← hs]; simp))
                    simp [List.foldr_cons, hy_em, ih (fun z hz => hMnod z (List.mem_cons_of_mem _ hz))
                      (fun z hz => hex z (List.mem_cons_of_mem _ hz))]
                rw [hem]; simp
            exact hfold_le LL (fun l hl => (hLL_val l hl).2.1) hLL_pw
        _ = 2 * A_tail.card := by simp [mul_comm]
        _ ≤ 2 * U := Nat.mul_le_mul_left 2 hAtail_card
    have hSend_card : S_end.card ≤ 2 * p := by
      have h1 : ∀ M : List (List V),
          (M.foldr (fun (l : List V) (acc : Finset V) => (l.head?.toFinset ∪ l.getLast?.toFinset) ∪ acc) ∅).card ≤ 2 * M.length := by
        intro M; induction M with
        | nil => simp
        | cons l ls ih =>
          simp only [List.foldr_cons, List.length_cons]
          have hc1 : (l.head?.toFinset ∪ l.getLast?.toFinset).card ≤ 2 := by
            have ha : l.head?.toFinset.card ≤ 1 := by cases l.head? <;> simp
            have hb : l.getLast?.toFinset.card ≤ 1 := by cases l.getLast? <;> simp
            exact (card_union_le _ _).trans (by omega)
          exact (card_union_le _ _).trans (by omega)
      exact (h1 LL).trans (by omega)
    exact (card_le_card hcov_B).trans ((card_union_le _ _).trans (by omega))
  -- Combine `inducedEdgeCount_decomp` with `hBtail_bound`
  have h_lost_edges : inducedEdgeCount P.H W ≤
      inducedEdgeCount P.H (W ∩ pfx P m) + 2 * k * (U + p) := by
    have hW_eq : W ∩ pfx P s = W := inter_eq_left.2 hW_sub_s
    have hdec := inducedEdgeCount_decomp P W m hm_le
    rw [hW_eq] at hdec
    have htail_le : (tailIdx.sum fun j =>
        inducedEdgeCount P.H (W ∩ (P.A j ∪ P.B j)) + (matchSet P j W).ncard) ≤
        k * (tailIdx.sum fun j => (W ∩ P.B j).card) := by
      calc (tailIdx.sum fun j =>
              inducedEdgeCount P.H (W ∩ (P.A j ∪ P.B j)) + (matchSet P j W).ncard)
          ≤ tailIdx.sum fun j => (k - 1) * (W ∩ P.B j).card + (W ∩ P.B j).card :=
            sum_le_sum fun j _ => Nat.add_le_add (inducedEdgeCount_piece_le P j W) (matchSet_ncard_le_B P j W)
        _ = tailIdx.sum fun j => k * (W ∩ P.B j).card := by
            refine sum_congr rfl fun j _ => ?_
            have : (k - 1) * (W ∩ P.B j).card + (W ∩ P.B j).card = (k - 1 + 1) * (W ∩ P.B j).card := by ring
            rw [this, Nat.sub_add_cancel (by omega)]
        _ = k * (tailIdx.sum fun j => (W ∩ P.B j).card) := (mul_sum ..).symm
    have hmul : k * (tailIdx.sum fun j => (W ∩ P.B j).card) ≤ 2 * k * (U + p) := by
      have := Nat.mul_le_mul_left k hBtail_bound
      linarith
    dsimp only [tailIdx] at htail_le hmul
    omega
  -- Final case split on `good.Nonempty`
  have hCU_bound : C_param k * (U : ℝ) ≤ (W.card : ℝ) / (4 * (D : ℝ)) := by
    have hD_pos : (0 : ℝ) < 4 * (D : ℝ) := by positivity
    rw [le_div_iff₀ hD_pos]
    rw [← C_nat_cast (by omega : 1 ≤ k)]
    have h1 : (4 * D * C_nat k * U : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hU_bound
    linarith
  by_cases hgood : good.Nonempty
  · let j : Fin s := good.max' hgood
    have hm_eq : m = j.val + 1 := by simp [m, hgood, j]
    have hj_mem : j ∈ good := max'_mem good hgood
    have hj_card : W.card ≤ 8 * D * C_nat k * (P.A j).card := (mem_filter.1 hj_mem).2
    have hsmall : ((W ∩ pfx P (j.val + 1)) ∩ pfx P j.val).card ≤ 8 * D * C_nat k * (P.A j).card := by
      exact (card_le_card (inter_subset_left.trans inter_subset_left)).trans hj_card
    have hstep := piece_step_bound hD hk2 hkD P j (W := W ∩ pfx P (j.val + 1)) inter_subset_right hsmall
      (L := LL') (fun q hq => (hLL'_val q hq).1) hLL'_pw (by rw [← hm_eq]; exact hLL'_cov')
    have hW_inter_le : ((W ∩ pfx P (j.val + 1)).card : ℝ) ≤ (W.card : ℝ) := by
      exact_mod_cast card_le_card inter_subset_left
    have hLL'_R : (LL'.length : ℝ) ≤ (p : ℝ) + (U : ℝ) := by exact_mod_cast hLL'_len
    have h_lost_R : (inducedEdgeCount P.H W : ℝ) ≤
        (inducedEdgeCount P.H (W ∩ pfx P (j.val + 1)) : ℝ) + 2 * (k : ℝ) * ((U : ℝ) + (p : ℝ)) := by
      rw [hm_eq] at h_lost_edges; exact_mod_cast h_lost_edges
    have hC_succ : C_param k = C_param (k - 1) + 2 + 2 * (k : ℝ) := by
      have := C_param_succ (k - 1)
      have h1 : k - 1 + 1 = k := by omega
      rwa [h1] at this
    have hτ_step : τ_param D (k - 1) + 1 / (4 * (D : ℝ)) = τ_param D k := by
      unfold τ_param
      have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
      have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hk_cast]
      field_simp; ring
    have hτ_nn : 0 ≤ 1 + τ_param D (k - 1) := by unfold τ_param; positivity
    have hC_nn : 0 ≤ C_param (k - 1) + 2 := by linarith [C_param_pos (by omega : 1 ≤ k - 1)]
    have hW_tau : (1 + τ_param D (k - 1)) * ((W ∩ pfx P (j.val + 1)).card : ℝ) ≤
        (1 + τ_param D (k - 1)) * (W.card : ℝ) := mul_le_mul_of_nonneg_left hW_inter_le hτ_nn
    have hC_LL' : (C_param (k - 1) + 2) * (LL'.length : ℝ) ≤
        (C_param (k - 1) + 2) * ((p : ℝ) + (U : ℝ)) := mul_le_mul_of_nonneg_left hLL'_R hC_nn
    have hW_div : (W.card : ℝ) / (4 * (D : ℝ)) = (1 / (4 * (D : ℝ))) * (W.card : ℝ) := by ring
    have hC_expand : (C_param (k - 1) + 2) * ((p : ℝ) + (U : ℝ)) + 2 * (k : ℝ) * ((U : ℝ) + (p : ℝ)) =
        C_param k * (U : ℝ) + C_param k * (p : ℝ) := by rw [hC_succ]; ring
    have hτ_expand : (1 + τ_param D (k - 1)) * (W.card : ℝ) + (1 / (4 * (D : ℝ))) * (W.card : ℝ) =
        (1 + τ_param D k) * (W.card : ℝ) := by rw [← hτ_step]; ring
    linarith
  · have hm_eq : m = 0 := by simp [m, hgood]
    have hpfx0 : pfx P 0 = P.Z := by
      ext x; simp [pfx]
    have he0 : inducedEdgeCount P.H (W ∩ pfx P m) = 0 := by
      rw [hm_eq, hpfx0]
      unfold inducedEdgeCount inducedEdgeSet
      have : {e : Sym2 V | e ∈ P.H.edgeSet ∧ ∀ v ∈ e, v ∈ W ∩ P.Z} = ∅ := by
        ext e; induction e using Sym2.ind with
        | _ u v =>
          simp only [Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet, Set.mem_empty_iff_false, iff_false, not_and]
          intro huv hmem
          exact P.hZ_indep u (mem_inter.1 (hmem u (Sym2.mem_mk_left _ _))).2
            v (mem_inter.1 (hmem v (Sym2.mem_mk_right _ _))).2 huv
      rw [this, Set.ncard_empty]
    have h_lost_R : (inducedEdgeCount P.H W : ℝ) ≤ 2 * (k : ℝ) * ((U : ℝ) + (p : ℝ)) := by
      rw [he0, zero_add] at h_lost_edges; exact_mod_cast h_lost_edges
    have h2k_le_C : 2 * (k : ℝ) ≤ C_param k := by
      have hC_succ : C_param k = C_param (k - 1) + 2 + 2 * (k : ℝ) := by
        have := C_param_succ (k - 1)
        have h1 : k - 1 + 1 = k := by omega
        rw [h1] at this
        exact this
      linarith [C_param_pos (by omega : 1 ≤ k - 1)]
    have hUp_nn : (0 : ℝ) ≤ (U : ℝ) + (p : ℝ) := by positivity
    have hD_ge : (1 : ℝ) / (4 * (D : ℝ)) ≤ 1 + τ_param D k := by
      unfold τ_param
      have : (0 : ℝ) ≤ (k : ℝ) / (4 * (D : ℝ)) := by positivity
      have : (1 : ℝ) / (4 * (D : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (32 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
        linarith
      linarith
    have hW_nn : (0 : ℝ) ≤ (W.card : ℝ) := Nat.cast_nonneg _
    have h2k_Up : 2 * (k : ℝ) * ((U : ℝ) + (p : ℝ)) ≤ C_param k * ((U : ℝ) + (p : ℝ)) :=
      mul_le_mul_of_nonneg_right h2k_le_C hUp_nn
    have hW_D : (W.card : ℝ) / (4 * (D : ℝ)) ≤ (1 + τ_param D k) * (W.card : ℝ) := by
      have h1 : (W.card : ℝ) / (4 * (D : ℝ)) = (1 / (4 * (D : ℝ))) * (W.card : ℝ) := by ring
      rw [h1]; exact mul_le_mul_of_nonneg_right hD_ge hW_nn
    linarith

end Erdos642
