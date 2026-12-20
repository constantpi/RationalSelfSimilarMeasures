import RationalSelfSimilarMeasures.Section13Prediction

/-!
# Section 13.3 (Stage 1): Exception Intervals, Marks, and Multiscale Bound (43)

This module formalizes the first stage of Section 13.3 of
`rational-self-similar-ac.md` (with the audit correction of §2.2 using
`max (group size) (neighbor count)`):

1. Exception intervals (`isEnvException`, `hasHeavyInfo`, `isExceptionInterval`)
   and canonical maximum-cardinality disjoint exception families
   (`maxExceptionFamily`).
2. First-candidate marks (`markOfStart`, `markSet`) and disjoint `δ L`
   information assignment (`sum_truncSelfInfo_ge_of_markSubset`).
3. Empty scales (`isEmptyScale`), neighbor counts (`neighborCount`),
   left-to-right greedy grouping (`greedyCenters`), leftmost anchors, and
   bounded overlap multiplicity (`≤ Nat.log 2 (16 * A) + 1`) of the prediction
   windows `[t(c) + R, t(c) + A * R)`.
4. **Equation (43)** (`expected_empty_scale_harmonic_le`):
   ```
   E[∑_{i ∈ P} ∑_{s empty, δ L m_i(s) ≥ C_* log(s+1)} L / s] ≤ C_43 * K_n
   ```
   with `C_43` depending only on `a, b, A, K, δ` (independent of `L, B, n, d`
   and the finite joint distribution).
-/

namespace RationalSelfSimilarMeasures.RoundedOrbit

open Finset MeasureTheory
open scoped BigOperators

noncomputable section

/-! ### Exception intervals and canonical maximum disjoint family -/

/-- Number of indices `j ∈ [0, L)` where `t + j < n` and `env (t + j) = true`. -/
def envExceptionCount {n : ℕ} (env : Fin n → Bool) (t L : ℕ) : ℕ :=
  ((range L).filter fun j => if h : t + j < n then env ⟨t + j, h⟩ = true else false).card

/-- Environment exception condition on `[t, t + L)`: it lies in `[0, n)` and has
at least `d * L` exceptional coordinates. -/
def isEnvException {n : ℕ} (env : Fin n → Bool) (d : ℝ) (t L : ℕ) : Prop :=
  t + L ≤ n ∧ d * (L : ℝ) ≤ (envExceptionCount env t L : ℝ)

/-- Heavy truncated self-information condition (41) on `[t, t + L)`. -/
def hasHeavyInfo {Ω : Type*} (a b n K : ℕ) (B : ℝ)
    (I : Finset Ω) (p : Ω → ℝ) (y : Ω → ℕ → ℤ) (δ : ℝ) (t L : ℕ) (w : Ω) : Prop :=
  δ * (L : ℝ) ≤ ∑ j ∈ range L, truncSelfInfo a b n K B I p y (t + j) w

/-- Full exception-interval condition combining the environment threshold `d`
and the truncated self-information threshold `δ` (41). -/
def isExceptionInterval {Ω : Type*} (a b n K : ℕ) (B : ℝ)
    (I : Finset Ω) (p : Ω → ℝ) (y : Ω → ℕ → ℤ) (env : Fin n → Bool)
    (d δ : ℝ) (t L : ℕ) (w : Ω) : Prop :=
  isEnvException env d t L ∧ hasHeavyInfo a b n K B I p y δ t L w

/-- A finite set `V` of starting indices of pairwise disjoint length-`L` intervals in `[0, n)`. -/
def IsDisjointIntervalFamily (n L : ℕ) (V : Finset ℕ) : Prop :=
  (∀ t ∈ V, t + L ≤ n) ∧
  (∀ t₁ ∈ V, ∀ t₂ ∈ V, t₁ ≠ t₂ → t₁ + L ≤ t₂ ∨ t₂ + L ≤ t₁)

/-- `V` is a disjoint family of length-`L` exception intervals for outcome `w`. -/
def IsExceptionFamily {Ω : Type*} (a b n K : ℕ) (B : ℝ)
    (I : Finset Ω) (p : Ω → ℝ) (y : Ω → ℕ → ℤ) (env : Fin n → Bool)
    (d δ : ℝ) (L : ℕ) (w : Ω) (V : Finset ℕ) : Prop :=
  IsDisjointIntervalFamily n L V ∧
  ∀ t ∈ V, isExceptionInterval a b n K B I p y env d δ t L w

/-- All valid disjoint exception families inside `(range n).powerset`. -/
def validExceptionFamilies {Ω : Type*} (a b n K : ℕ) (B : ℝ)
    (I : Finset Ω) (p : Ω → ℝ) (y : Ω → ℕ → ℤ) (env : Fin n → Bool)
    (d δ : ℝ) (L : ℕ) (w : Ω) : Finset (Finset ℕ) :=
  letI := Classical.decPred
    (IsExceptionFamily a b n K B I p y env d δ L w)
  (range n).powerset.filter (IsExceptionFamily a b n K B I p y env d δ L w)

theorem empty_mem_validExceptionFamilies {Ω : Type*} (a b n K : ℕ) (B : ℝ)
    (I : Finset Ω) (p : Ω → ℝ) (y : Ω → ℕ → ℤ) (env : Fin n → Bool)
    (d δ : ℝ) (L : ℕ) (w : Ω) :
    ∅ ∈ validExceptionFamilies a b n K B I p y env d δ L w := by
  classical
  unfold validExceptionFamilies
  refine mem_filter.mpr ⟨empty_mem_powerset _, ⟨⟨by simp, by simp⟩, by simp⟩⟩

theorem validExceptionFamilies_nonempty {Ω : Type*} (a b n K : ℕ) (B : ℝ)
    (I : Finset Ω) (p : Ω → ℝ) (y : Ω → ℕ → ℤ) (env : Fin n → Bool)
    (d δ : ℝ) (L : ℕ) (w : Ω) :
    (validExceptionFamilies a b n K B I p y env d δ L w).Nonempty :=
  ⟨∅, empty_mem_validExceptionFamilies a b n K B I p y env d δ L w⟩

/-- Canonical choice of a maximum-cardinality disjoint exception family `V`. -/
def maxExceptionFamily {Ω : Type*} (a b n K : ℕ) (B : ℝ)
    (I : Finset Ω) (p : Ω → ℝ) (y : Ω → ℕ → ℤ) (env : Fin n → Bool)
    (d δ : ℝ) (L : ℕ) (w : Ω) : Finset ℕ :=
  (Finset.exists_max_image (validExceptionFamilies a b n K B I p y env d δ L w)
    Finset.card (validExceptionFamilies_nonempty a b n K B I p y env d δ L w)).choose

theorem maxExceptionFamily_isExceptionFamily {Ω : Type*} (a b n K : ℕ) (B : ℝ)
    (I : Finset Ω) (p : Ω → ℝ) (y : Ω → ℕ → ℤ) (env : Fin n → Bool)
    (d δ : ℝ) (L : ℕ) (w : Ω) :
    IsExceptionFamily a b n K B I p y env d δ L w
      (maxExceptionFamily a b n K B I p y env d δ L w) := by
  classical
  have h := (Finset.exists_max_image (validExceptionFamilies a b n K B I p y env d δ L w)
    Finset.card (validExceptionFamilies_nonempty a b n K B I p y env d δ L w)).choose_spec.1
  exact (mem_filter.mp h).2

theorem card_le_maxExceptionFamily_card {Ω : Type*} (a b n K : ℕ) (B : ℝ)
    (I : Finset Ω) (p : Ω → ℝ) (y : Ω → ℕ → ℤ) (env : Fin n → Bool)
    (d δ : ℝ) {L : ℕ} (hL : 0 < L) (w : Ω) {V : Finset ℕ}
    (hV : IsExceptionFamily a b n K B I p y env d δ L w V) :
    V.card ≤ (maxExceptionFamily a b n K B I p y env d δ L w).card := by
  classical
  have hmem : V ∈ validExceptionFamilies a b n K B I p y env d δ L w := by
    unfold validExceptionFamilies
    refine mem_filter.mpr ⟨mem_powerset.mpr fun t ht => mem_range.mpr ?_, hV⟩
    have := hV.1.1 t ht
    omega
  exact (Finset.exists_max_image (validExceptionFamilies a b n K B I p y env d δ L w)
    Finset.card (validExceptionFamilies_nonempty a b n K B I p y env d δ L w)).choose_spec.2 V hmem

theorem validExceptionFamilies_eq_of_orbit_eq {Ω : Type*} (a b n K : ℕ) (B : ℝ)
    (I : Finset Ω) (p : Ω → ℝ) {y₁ y₂ : Ω → ℕ → ℤ}
    (h : ∀ u ∈ I, ∀ j ≤ n, y₁ u j = y₂ u j)
    (env : Fin n → Bool) (d δ : ℝ) (L : ℕ) {w : Ω} (hw : w ∈ I) :
    validExceptionFamilies a b n K B I p y₁ env d δ L w =
      validExceptionFamilies a b n K B I p y₂ env d δ L w := by
  classical
  unfold validExceptionFamilies
  refine filter_congr fun V _ => ?_
  unfold IsExceptionFamily isExceptionInterval hasHeavyInfo
  refine and_congr_right fun hdisj => forall₂_congr fun t ht => and_congr_right fun _ => ?_
  have hsum : (∑ j ∈ range L, truncSelfInfo a b n K B I p y₁ (t + j) w) =
      ∑ j ∈ range L, truncSelfInfo a b n K B I p y₂ (t + j) w := by
    refine sum_congr rfl fun j hj => ?_
    have htj : t + j < n := by
      have h1 := hdisj.1 t ht
      have h2 := mem_range.mp hj
      omega
    unfold truncSelfInfo
    rw [selfInfo_eq_of_orbit_eq a b n I p h htj hw,
      candidateWidth_eq_of_orbit_eq (a := a) (b := b) (h w hw) htj.le]
  rw [hsum]

theorem maxExceptionFamily_eq_of_orbit_eq {Ω : Type*} (a b n K : ℕ) (B : ℝ)
    (I : Finset Ω) (p : Ω → ℝ) {y₁ y₂ : Ω → ℕ → ℤ}
    (h : ∀ u ∈ I, ∀ j ≤ n, y₁ u j = y₂ u j)
    (env : Fin n → Bool) (d δ : ℝ) (L : ℕ) {w : Ω} (hw : w ∈ I) :
    maxExceptionFamily a b n K B I p y₁ env d δ L w =
      maxExceptionFamily a b n K B I p y₂ env d δ L w := by
  have hv := validExceptionFamilies_eq_of_orbit_eq a b n K B I p h env d δ L hw
  simp only [maxExceptionFamily, hv]

/-! ### First-candidate marks and disjoint information assignment -/

/-- First candidate position in `[t, t + L)` (or `t` if none exists). -/
def markOfStart (a b n K : ℕ) (y : ℕ → ℤ) (t L : ℕ) : ℕ :=
  if h : ((Ico t (t + L)).filter fun i => candidateWidth a b y n i ≤ K).Nonempty
  then ((Ico t (t + L)).filter fun i => candidateWidth a b y n i ≤ K).min' h
  else t

theorem markOfStart_eq_of_orbit_eq (a b n K : ℕ) {y₁ y₂ : ℕ → ℤ}
    (h : ∀ j ≤ n, y₁ j = y₂ j) {t L : ℕ} (htL : t + L ≤ n) :
    markOfStart a b n K y₁ t L = markOfStart a b n K y₂ t L := by
  have hfilt : ((Ico t (t + L)).filter fun i => candidateWidth a b y₁ n i ≤ K) =
      ((Ico t (t + L)).filter fun i => candidateWidth a b y₂ n i ≤ K) := by
    refine filter_congr fun i hi => ?_
    have hi_le : i ≤ n := by have := (mem_Ico.mp hi).2; omega
    rw [candidateWidth_eq_of_orbit_eq (a := a) (b := b) h hi_le]
  unfold markOfStart
  simp only [hfilt]

theorem markOfStart_spec {Ω : Type*} {a b n K : ℕ} {B δ : ℝ} (hδ : 0 < δ)
    {I : Finset Ω} {p : Ω → ℝ} {y : Ω → ℕ → ℤ} {t L : ℕ} (hL : 0 < L) {w : Ω}
    (hheavy : hasHeavyInfo a b n K B I p y δ t L w) :
    let m := markOfStart a b n K (y w) t L
    t ≤ m ∧ m < t + L ∧ candidateWidth a b (y w) n m ≤ K ∧
    ∀ j ∈ Ico t m, truncSelfInfo a b n K B I p y j w = 0 := by
  dsimp only
  have hpos_sum : 0 < ∑ j ∈ range L, truncSelfInfo a b n K B I p y (t + j) w :=
    lt_of_lt_of_le (mul_pos hδ (Nat.cast_pos.mpr hL)) hheavy
  have hne : ((Ico t (t + L)).filter fun i => candidateWidth a b (y w) n i ≤ K).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hzero : ∀ j ∈ range L, truncSelfInfo a b n K B I p y (t + j) w = 0 := by
      intro j hj
      have hmem : t + j ∈ Ico t (t + L) := mem_Ico.mpr ⟨Nat.le_add_right t j, by have := mem_range.mp hj; omega⟩
      have hnot : ¬ candidateWidth a b (y w) n (t + j) ≤ K := by
        intro hc
        have : t + j ∈ ((Ico t (t + L)).filter fun i => candidateWidth a b (y w) n i ≤ K) :=
          mem_filter.mpr ⟨hmem, hc⟩
        rw [hemp] at this
        exact notMem_empty _ this
      unfold truncSelfInfo
      exact if_neg hnot
    rw [sum_eq_zero hzero] at hpos_sum
    exact lt_irrefl 0 hpos_sum
  have hm_eq : markOfStart a b n K (y w) t L =
      ((Ico t (t + L)).filter fun i => candidateWidth a b (y w) n i ≤ K).min' hne :=
    dif_pos hne
  have hm_mem := min'_mem _ hne
  rw [← hm_eq] at hm_mem
  have hm_ico := mem_Ico.mp (mem_filter.mp hm_mem).1
  refine ⟨hm_ico.1, hm_ico.2, (mem_filter.mp hm_mem).2, fun j hj => ?_⟩
  have hj_ico := mem_Ico.mp hj
  have hnot : ¬ candidateWidth a b (y w) n j ≤ K := by
    intro hc
    have hmem : j ∈ ((Ico t (t + L)).filter fun i => candidateWidth a b (y w) n i ≤ K) :=
      mem_filter.mpr ⟨mem_Ico.mpr ⟨hj_ico.1, hj_ico.2.trans hm_ico.2⟩, hc⟩
    have hle := min'_le _ j hmem
    rw [← hm_eq] at hle
    omega
  unfold truncSelfInfo
  exact if_neg hnot

/-- The set of marks `P` associated to a family of intervals `V`. -/
def markSet (a b n K : ℕ) (y : ℕ → ℤ) (L : ℕ) (V : Finset ℕ) : Finset ℕ :=
  V.image fun t => markOfStart a b n K y t L

theorem markSet_eq_of_orbit_eq (a b n K : ℕ) {y₁ y₂ : ℕ → ℤ}
    (h : ∀ j ≤ n, y₁ j = y₂ j) {L : ℕ} {V : Finset ℕ} (hV : ∀ t ∈ V, t + L ≤ n) :
    markSet a b n K y₁ L V = markSet a b n K y₂ L V := by
  unfold markSet
  exact image_congr fun t ht => markOfStart_eq_of_orbit_eq a b n K h (hV t ht)

theorem markOfStart_injOn {Ω : Type*} {a b n K : ℕ} {B δ : ℝ} (hδ : 0 < δ)
    {I : Finset Ω} {p : Ω → ℝ} {y : Ω → ℕ → ℤ} {env : Fin n → Bool} {d : ℝ}
    {L : ℕ} (hL : 0 < L) {w : Ω} {V : Finset ℕ}
    (hV : IsExceptionFamily a b n K B I p y env d δ L w V) :
    Set.InjOn (fun t => markOfStart a b n K (y w) t L) (V : Set ℕ) := by
  intro t₁ ht₁ t₂ ht₂ heq
  dsimp only at heq
  by_contra hne
  have hm₁ := markOfStart_spec hδ hL (hV.2 t₁ ht₁).2
  have hm₂ := markOfStart_spec hδ hL (hV.2 t₂ ht₂).2
  rcases hV.1.2 t₁ ht₁ t₂ ht₂ hne with h12 | h21
  · omega
  · omega

theorem markSet_card_eq {Ω : Type*} {a b n K : ℕ} {B δ : ℝ} (hδ : 0 < δ)
    {I : Finset Ω} {p : Ω → ℝ} {y : Ω → ℕ → ℤ} {env : Fin n → Bool} {d : ℝ}
    {L : ℕ} (hL : 0 < L) {w : Ω} {V : Finset ℕ}
    (hV : IsExceptionFamily a b n K B I p y env d δ L w V) :
    (markSet a b n K (y w) L V).card = V.card :=
  card_image_of_injOn (markOfStart_injOn hδ hL hV)

theorem mark_candidateWidth_le {Ω : Type*} {a b n K : ℕ} {B δ : ℝ} (hδ : 0 < δ)
    {I : Finset Ω} {p : Ω → ℝ} {y : Ω → ℕ → ℤ} {env : Fin n → Bool} {d : ℝ}
    {L : ℕ} (hL : 0 < L) {w : Ω} {V : Finset ℕ}
    (hV : IsExceptionFamily a b n K B I p y env d δ L w V)
    {m : ℕ} (hm : m ∈ markSet a b n K (y w) L V) :
    m < n ∧ candidateWidth a b (y w) n m ≤ K := by
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hm
  have hspec := markOfStart_spec hδ hL (hV.2 t ht).2
  have htL := hV.1.1 t ht
  exact ⟨by omega, hspec.2.2.1⟩

/-- Key disjoint-information lower bound: for any subset `Q ⊆ markSet` such that
every `m ∈ Q` satisfies `T ≤ m` and `m + L ≤ T + R`, the window `[T, T + R)`
contains at least `Q.card * (δ * L)` truncated self-information. -/
theorem sum_truncSelfInfo_ge_of_markSubset {Ω : Type*} {a b n K : ℕ} {B δ : ℝ}
    (hB : 0 ≤ B) (hδ : 0 < δ) {I : Finset Ω} {p : Ω → ℝ} {y : Ω → ℕ → ℤ}
    (hp : ∀ u ∈ I, 0 ≤ p u) {env : Fin n → Bool} {d : ℝ}
    {L : ℕ} (hL : 0 < L) {w : Ω} {V : Finset ℕ}
    (hV : IsExceptionFamily a b n K B I p y env d δ L w V)
    {Q : Finset ℕ} (hQ : Q ⊆ markSet a b n K (y w) L V)
    {T R : ℕ} (hQ_in : ∀ m ∈ Q, T ≤ m ∧ m + L ≤ T + R) :
    (Q.card : ℝ) * (δ * (L : ℝ)) ≤
      ∑ j ∈ range R, truncSelfInfo a b n K B I p y (T + j) w := by
  let V_Q := V.filter fun t => markOfStart a b n K (y w) t L ∈ Q
  have hVQ_card : V_Q.card = Q.card := by
    have himg : V_Q.image (fun t => markOfStart a b n K (y w) t L) = Q := by
      ext m
      simp only [mem_image, mem_filter, V_Q]
      constructor
      · rintro ⟨t, ⟨_, hmt⟩, rfl⟩; exact hmt
      · intro hm
        obtain ⟨t, ht, rfl⟩ := mem_image.mp (hQ hm)
        exact ⟨t, ⟨ht, hm⟩, rfl⟩
    rw [← himg, card_image_of_injOn ((markOfStart_injOn hδ hL hV).mono (filter_subset _ _))]
  -- On each interval `t ∈ V_Q`, the subinterval `[mark(t), t + L)` has total `l* ≥ δ * L`
  -- and is contained in `Ico T (T + R)`.
  have hsub_disj : (V_Q : Set ℕ).PairwiseDisjoint
      (fun t => Ico (markOfStart a b n K (y w) t L) (t + L)) := by
    intro t₁ ht₁ t₂ ht₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    have hm₁ := markOfStart_spec hδ hL (hV.2 t₁ (mem_filter.mp ht₁).1).2
    have hm₂ := markOfStart_spec hδ hL (hV.2 t₂ (mem_filter.mp ht₂).1).2
    have hj₁' := mem_Ico.mp hj₁
    have hj₂' := mem_Ico.mp hj₂
    rcases hV.1.2 t₁ (mem_filter.mp ht₁).1 t₂ (mem_filter.mp ht₂).1 hne with h12 | h21
    · omega
    · omega
  have hsub_in : V_Q.biUnion (fun t => Ico (markOfStart a b n K (y w) t L) (t + L)) ⊆
      Ico T (T + R) := by
    intro j hj
    obtain ⟨t, ht, hj'⟩ := mem_biUnion.mp hj
    have hm_spec := markOfStart_spec hδ hL (hV.2 t (mem_filter.mp ht).1).2
    have hm_in := hQ_in _ (mem_filter.mp ht).2
    have hj_ico := mem_Ico.mp hj'
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  have hterm_ge (t : ℕ) (ht : t ∈ V_Q) :
      δ * (L : ℝ) ≤ ∑ j ∈ Ico (markOfStart a b n K (y w) t L) (t + L),
        truncSelfInfo a b n K B I p y j w := by
    have htV := (mem_filter.mp ht).1
    have hheavy := (hV.2 t htV).2
    have hspec := markOfStart_spec hδ hL hheavy
    have hsplit := Finset.sum_Ico_consecutive
      (f := fun j => truncSelfInfo a b n K B I p y j w) hspec.1 hspec.2.1.le
    have hleft0 : ∑ j ∈ Ico t (markOfStart a b n K (y w) t L),
        truncSelfInfo a b n K B I p y j w = 0 :=
      sum_eq_zero fun j hj => hspec.2.2.2 j hj
    have hrange : ∑ j ∈ Ico t (t + L), truncSelfInfo a b n K B I p y j w =
        ∑ j ∈ range L, truncSelfInfo a b n K B I p y (t + j) w := by
      rw [show Ico t (t + L) = Ico (0 + t) (L + t) by simp [add_comm],
        ← Finset.sum_Ico_add' (fun j => truncSelfInfo a b n K B I p y j w) 0 L t]
      simp [Nat.Ico_zero_eq_range, add_comm]
    unfold hasHeavyInfo at hheavy
    linarith
  have hrange_Ico : ∑ j ∈ range R, truncSelfInfo a b n K B I p y (T + j) w =
      ∑ j ∈ Ico T (T + R), truncSelfInfo a b n K B I p y j w := by
    rw [show Ico T (T + R) = Ico (0 + T) (R + T) by simp [add_comm],
      ← Finset.sum_Ico_add' (fun j => truncSelfInfo a b n K B I p y j w) 0 R T]
    simp [Nat.Ico_zero_eq_range, add_comm]
  rw [hrange_Ico, ← hVQ_card]
  calc
    (V_Q.card : ℝ) * (δ * (L : ℝ))
      = ∑ _t ∈ V_Q, (δ * (L : ℝ)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ t ∈ V_Q, ∑ j ∈ Ico (markOfStart a b n K (y w) t L) (t + L),
          truncSelfInfo a b n K B I p y j w := sum_le_sum hterm_ge
    _ = ∑ j ∈ V_Q.biUnion (fun t => Ico (markOfStart a b n K (y w) t L) (t + L)),
          truncSelfInfo a b n K B I p y j w := (sum_biUnion hsub_disj).symm
    _ ≤ ∑ j ∈ Ico T (T + R), truncSelfInfo a b n K B I p y j w :=
        sum_le_sum_of_subset_of_nonneg hsub_in fun j _ _ =>
          truncSelfInfo_nonneg a b n K hB I p y hp j w

/-! ### Empty scales, neighbor counts, greedy grouping, and bounded overlap -/

/-- Minimum dyadic scale `s₀ = ⌈log₂(64 L)⌉` so `2^s ≥ 64 L` for all `s ≥ s₀`. -/
def scaleMin (L : ℕ) : ℕ := Nat.clog 2 (64 * L)

theorem sixtyfour_mul_le_two_pow_of_scaleMin_le {L s : ℕ} (hs : scaleMin L ≤ s) :
    64 * L ≤ 2 ^ s :=
  (Nat.le_pow_clog (by norm_num : 1 < 2) (64 * L)).trans (Nat.pow_le_pow_right (by norm_num) hs)

theorem six_le_scaleMin {L : ℕ} (hL : 0 < L) : 6 ≤ scaleMin L := by
  unfold scaleMin
  have h1 : 2 ^ 6 ≤ 64 * L := by omega
  have h2 : 64 * L ≤ 2 ^ Nat.clog 2 (64 * L) := Nat.le_pow_clog (by norm_num) _
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (h1.trans h2)

/-- Scale `s` is empty for mark `i` (with respect to the full mark set `P`) if
`i + 4 A 2^s ≤ n` and no mark in `P` lies in `[i + 2^s / 4, i + 4 A 2^s]`. -/
def isEmptyScale (P : Finset ℕ) (n A i s : ℕ) : Prop :=
  i + 4 * A * 2 ^ s ≤ n ∧
  ∀ j ∈ P, ¬ (i + 2 ^ s / 4 ≤ j ∧ j ≤ i + 4 * A * 2 ^ s)

/-- Number of marks `j ∈ P` within distance `2^s / 32` of `i`: `m_i(s)`. -/
def neighborCount (P : Finset ℕ) (i s : ℕ) : ℕ :=
  (P.filter fun j => i ≤ j + 2 ^ s / 32 ∧ j ≤ i + 2 ^ s / 32).card

theorem neighborCount_pos {P : Finset ℕ} {i : ℕ} (hi : i ∈ P) (s : ℕ) :
    1 ≤ neighborCount P i s :=
  Finset.card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, Nat.le_add_right i _, Nat.le_add_right i _⟩⟩

/-- Active-scale condition in Eq (43): `s` is empty for `i` and
`δ L m_i(s) ≥ C_* log(s + 1)`. -/
def isActiveScale (P : Finset ℕ) (n A L : ℕ) (δ C_star : ℝ) (i s : ℕ) : Prop :=
  isEmptyScale P n A i s ∧
  C_star * Real.log ((s : ℝ) + 1) ≤ δ * (L : ℝ) * (neighborCount P i s : ℝ)

/-- Set of active scales `s ∈ [scaleMin L, n]` for mark `i` (with respect to `P`). -/
def activeScales (P : Finset ℕ) (n A L : ℕ) (δ C_star : ℝ) (i : ℕ) : Finset ℕ :=
  letI := Classical.decPred fun s => isActiveScale P n A L δ C_star i s
  (Ico (scaleMin L) (n + 1)).filter fun s => isActiveScale P n A L δ C_star i s

theorem mem_activeScales {P : Finset ℕ} {n A L : ℕ} {δ C_star : ℝ} {i s : ℕ} :
    s ∈ activeScales P n A L δ C_star i ↔
      s ∈ Ico (scaleMin L) (n + 1) ∧ isActiveScale P n A L δ C_star i s := by
  classical
  unfold activeScales
  simp only [mem_filter]

/-- Left-to-right greedy selection of centers from `E` at spacing `R / 4`. -/
def greedyCenters (R : ℕ) (E : Finset ℕ) : Finset ℕ :=
  if h : E.Nonempty then
    let c := E.min' h
    insert c (greedyCenters R (E.filter fun j => c + R / 4 < j))
  else ∅
termination_by E.card
decreasing_by
  have hmem := min'_mem E h
  exact card_lt_card (filter_ssubset.mpr ⟨E.min' h, hmem, by omega⟩)

theorem greedyCenters_subset (R : ℕ) (E : Finset ℕ) : greedyCenters R E ⊆ E := by
  induction hn : E.card using Nat.strong_induction_on generalizing E with
  | _ k ih =>
    unfold greedyCenters
    split_ifs with h
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      · exact min'_mem E h
      · have hlt : (E.filter fun j => E.min' h + R / 4 < j).card < k := by
          rw [← hn]
          exact card_lt_card (filter_ssubset.mpr ⟨E.min' h, min'_mem E h, by omega⟩)
        exact (filter_subset _ _) (ih _ hlt _ rfl hx')
    · exact empty_subset E

theorem greedyCenters_cover (R : ℕ) (E : Finset ℕ) :
    ∀ j ∈ E, ∃ c ∈ greedyCenters R E, c ≤ j ∧ j ≤ c + R / 4 := by
  induction hn : E.card using Nat.strong_induction_on generalizing E with
  | _ k ih =>
    intro j hj
    have hne : E.Nonempty := ⟨j, hj⟩
    unfold greedyCenters
    rw [dif_pos hne]
    let c := E.min' hne
    by_cases hle : j ≤ c + R / 4
    · exact ⟨c, mem_insert_self c _, min'_le E j hj, hle⟩
    · have hj' : j ∈ E.filter (fun x => c + R / 4 < x) := mem_filter.mpr ⟨hj, by omega⟩
      have hlt : (E.filter fun x => c + R / 4 < x).card < k := by
        rw [← hn]
        exact card_lt_card (filter_ssubset.mpr ⟨c, min'_mem E hne, by omega⟩)
      obtain ⟨c', hc', hc'1, hc'2⟩ := ih _ hlt _ rfl j hj'
      exact ⟨c', mem_insert_of_mem hc', hc'1, hc'2⟩

theorem greedyCenters_sep (R : ℕ) (E : Finset ℕ) :
    ∀ c₁ ∈ greedyCenters R E, ∀ c₂ ∈ greedyCenters R E, c₁ < c₂ → c₁ + R / 4 < c₂ := by
  induction hn : E.card using Nat.strong_induction_on generalizing E with
  | _ k ih =>
    intro c₁ hc₁ c₂ hc₂ hlt12
    by_cases hne : E.Nonempty
    · unfold greedyCenters at hc₁ hc₂
      rw [dif_pos hne] at hc₁ hc₂
      let c := E.min' hne
      have hcard : (E.filter fun j => c + R / 4 < j).card < k := by
        rw [← hn]
        exact card_lt_card (filter_ssubset.mpr ⟨c, min'_mem E hne, by omega⟩)
      rcases mem_insert.mp hc₁ with rfl | hc₁'
      · rcases mem_insert.mp hc₂ with rfl | hc₂'
        · exact absurd hlt12 (lt_irrefl _)
        · exact (mem_filter.mp (greedyCenters_subset R _ hc₂')).2
      · rcases mem_insert.mp hc₂ with rfl | hc₂'
        · have h1 := (mem_filter.mp (greedyCenters_subset R _ hc₁')).2
          omega
        · exact ih _ hcard _ rfl c₁ hc₁' c₂ hc₂' hlt12
    · unfold greedyCenters at hc₁
      rw [dif_neg hne] at hc₁
      exact absurd hc₁ (notMem_empty _)

/-- Leftmost mark in `P ∩ [c - R / 32, c]`, used as the anchor `t(c)` in Eq (40). -/
def leftAnchor (P : Finset ℕ) (R c : ℕ) : ℕ :=
  if h : (P.filter fun j => c ≤ j + R / 32 ∧ j ≤ c).Nonempty
  then (P.filter fun j => c ≤ j + R / 32 ∧ j ≤ c).min' h
  else c

theorem leftAnchor_spec {P : Finset ℕ} {R c : ℕ} (hc : c ∈ P) :
    let t := leftAnchor P R c
    t ∈ P ∧ c ≤ t + R / 32 ∧ t ≤ c ∧
    ∀ j ∈ P, c ≤ j + R / 32 → t ≤ j := by
  dsimp only
  have hne : (P.filter fun j => c ≤ j + R / 32 ∧ j ≤ c).Nonempty :=
    ⟨c, mem_filter.mpr ⟨hc, by omega, le_rfl⟩⟩
  have ht_eq : leftAnchor P R c = (P.filter fun j => c ≤ j + R / 32 ∧ j ≤ c).min' hne :=
    dif_pos hne
  have ht_mem := min'_mem _ hne
  rw [← ht_eq] at ht_mem
  have ht_f := mem_filter.mp ht_mem
  refine ⟨ht_f.1, ht_f.2.1, ht_f.2.2, fun j hj hjc => ?_⟩
  by_cases hjle : j ≤ c
  · have hmem : j ∈ P.filter (fun u => c ≤ u + R / 32 ∧ u ≤ c) := mem_filter.mpr ⟨hj, hjc, hjle⟩
    have := min'_le _ j hmem
    omega
  · omega

/-- Deterministic multiscale bound for Eq (43) (for a fixed realization `(α, w)`). -/
theorem empty_scale_harmonic_pointwise_le {a b A : ℕ} (ha : 1 < a) (hab : a < b) (hc : a.Coprime b)
    (hA : Real.log ((b : ℝ) / a) < ((A - 1 : ℕ) : ℝ) * Real.log (a : ℝ)) (hA2 : 2 ≤ A)
    (n K L : ℕ) (hL : 0 < L) {B δ d : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ)
    {α : ℝ} (hα : α ∈ alphaInterval)
    {Ω : Type*} (I : Finset Ω) (p x : Ω → ℝ) (env : Fin n → Bool)
    (hp : ∀ u ∈ I, 0 ≤ p u) {w : Ω} (_hw : w ∈ I) :
    let β := (b : ℝ) / a
    let y (u : Ω) := rounded β α (x u)
    let J_err := (((errorAlphabet (a + b)).erase 0).card : ℝ)
    let C := max (Real.log A + Real.log 2 + Real.log J_err) (7 + 2 / Real.log 2)
    let C_star := 2 * C
    let P := markSet a b n K (y w) L (maxExceptionFamily a b n K B I p y env d δ L w)
    (∑ i ∈ P, ∑ s ∈ activeScales P n A L δ C_star i, (L : ℝ) / (s : ℝ)) ≤
      (2 / δ) * (C * ((Nat.log 2 (16 * A) + 1 : ℕ) : ℝ) * (eventCount a b (y w) 0 n : ℝ) +
        ∑ t ∈ range n, ∑ s ∈ Ico 1 (n + 1),
          predExcess a b A n K (by omega) B I p x y α t s w) := by
  classical
  dsimp only
  let β := (b : ℝ) / a
  let y (u : Ω) := rounded β α (x u)
  let J_err := (((errorAlphabet (a + b)).erase 0).card : ℝ)
  let C := max (Real.log A + Real.log 2 + Real.log J_err) (7 + 2 / Real.log 2)
  let C_star := 2 * C
  let V := maxExceptionFamily a b n K B I p y env d δ L w
  let P := markSet a b n K (y w) L V
  have hV : IsExceptionFamily a b n K B I p y env d δ L w V :=
    maxExceptionFamily_isExceptionFamily a b n K B I p y env d δ L w
  have hA1 : 1 ≤ A := by omega
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let S_range := Ico (scaleMin L) (n + 1)
  let E (s : ℕ) : Finset ℕ := P.filter fun i => isActiveScale P n A L δ C_star i s
  let Ctr (s : ℕ) : Finset ℕ := greedyCenters (2 ^ s) (E s)
  let Grp (s c : ℕ) : Finset ℕ := (E s).filter fun j => c ≤ j ∧ j ≤ c + 2 ^ s / 4
  let anc (s c : ℕ) : ℕ := leftAnchor P (2 ^ s) c
  -- Strong separation of distinct centers at the same scale `s`: `c₁ + 4 A 2^s < c₂`.
  have hctr_sep (s : ℕ) (c₁ : ℕ) (hc₁ : c₁ ∈ Ctr s) (c₂ : ℕ) (hc₂ : c₂ ∈ Ctr s) (hlt : c₁ < c₂) :
      c₁ + 4 * A * 2 ^ s < c₂ := by
    have h1 := greedyCenters_sep (2 ^ s) (E s) c₁ hc₁ c₂ hc₂ hlt
    have hc₁_act := (mem_filter.mp (greedyCenters_subset (2 ^ s) (E s) hc₁)).2
    have hc₂_P := (mem_filter.mp (greedyCenters_subset (2 ^ s) (E s) hc₂)).1
    have hemp := hc₁_act.1.2 c₂ hc₂_P
    omega
  -- Per-center inequality from Eq (40).
  have hctr_bound (s : ℕ) (hs : s ∈ S_range) (c : ℕ) (hc_ctr : c ∈ Ctr s) :
      ((Grp s c).card : ℝ) * ((L : ℝ) / (s : ℝ)) ≤
        (2 / δ) * (C * (eventCount a b (y w) (anc s c + 2 ^ s) ((A - 1) * 2 ^ s) : ℝ) +
          predExcess a b A n K hA1 B I p x y α (anc s c) s w) := by
    have hs_ge : scaleMin L ≤ s := (mem_Ico.mp hs).1
    have hs6 : 6 ≤ s := (six_le_scaleMin hL).trans hs_ge
    have hs1 : 1 ≤ s := by omega
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have h64L : 64 * L ≤ 2 ^ s := sixtyfour_mul_le_two_pow_of_scaleMin_le hs_ge
    have hcE : c ∈ E s := greedyCenters_subset (2 ^ s) (E s) hc_ctr
    have hcP : c ∈ P := (mem_filter.mp hcE).1
    have hc_act : isActiveScale P n A L δ C_star c s := (mem_filter.mp hcE).2
    have hanc := leftAnchor_spec (R := 2 ^ s) hcP
    let t := anc s c
    have htP : t ∈ P := hanc.1
    have ht_cw : candidateWidth a b (y w) n t ≤ K := (mark_candidateWidth_le hδ hL hV htP).2
    have ht_le_n : t + A * 2 ^ s ≤ n := by
      have := hc_act.1.1
      have := hanc.2.2.1
      nlinarith
    have h64_div : 64 * (2 ^ s / 64) = 2 ^ s := by
      have hdvd : 64 ∣ 2 ^ s := by
        have : 2 ^ 6 ∣ 2 ^ s := Nat.pow_dvd_pow 2 hs6
        simpa using this
      exact Nat.mul_div_cancel' hdvd
    have hgrp_in : ∀ m ∈ Grp s c, t ≤ m ∧ m + L ≤ t + 2 ^ s := by
      intro m hm
      have hm' := (mem_filter.mp hm).2
      have htc := hanc.2.1
      have htc2 := hanc.2.2.1
      dsimp only [t, anc]
      omega
    have hnb_in : ∀ m ∈ P.filter (fun j => c ≤ j + 2 ^ s / 32 ∧ j ≤ c + 2 ^ s / 32),
        t ≤ m ∧ m + L ≤ t + 2 ^ s := by
      intro m hm
      have hmP := (mem_filter.mp hm).1
      have hm' := (mem_filter.mp hm).2
      have htm := hanc.2.2.2 m hmP hm'.1
      have htc := hanc.2.1
      dsimp only [t, anc]
      omega
    have hgrp_sub : Grp s c ⊆ P := (filter_subset _ _).trans (filter_subset _ _)
    have hnb_sub : P.filter (fun j => c ≤ j + 2 ^ s / 32 ∧ j ≤ c + 2 ^ s / 32) ⊆ P :=
      filter_subset _ _
    have hinfo_grp := sum_truncSelfInfo_ge_of_markSubset hB hδ hp hL hV hgrp_sub hgrp_in
    have hinfo_nb := sum_truncSelfInfo_ge_of_markSubset hB hδ hp hL hV hnb_sub hnb_in
    have h40 := truncSelfInfo_window_pointwise_le (B := B) ha hab hc hA hA2 hs1 ht_le_n hα I p x hp ht_cw
    -- Audit §2.2: use `max` of the two lower bounds; `C_star = 2 C` absorbs `C log(s + 1)`.
    have hmax_le : δ * (L : ℝ) * max ((Grp s c).card : ℝ) (neighborCount P c s : ℝ) ≤
        ∑ j ∈ range (2 ^ s), truncSelfInfo a b n K B I p y (t + j) w := by
      rw [mul_max_of_nonneg _ _ (by positivity)]
      exact max_le (by linarith) (by unfold neighborCount; linarith)
    have hlog_abs : 2 * C * Real.log ((s : ℝ) + 1) ≤
        δ * (L : ℝ) * max ((Grp s c).card : ℝ) (neighborCount P c s : ℝ) :=
      hc_act.2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
    have hhalf : (1 / 2 : ℝ) * (δ * (L : ℝ) * ((Grp s c).card : ℝ)) ≤
        C * (s : ℝ) * (eventCount a b (y w) (t + 2 ^ s) ((A - 1) * 2 ^ s) : ℝ) +
          predExcess a b A n K hA1 B I p x y α t s w := by
      have h1 : (1 / 2 : ℝ) * (δ * (L : ℝ) * max ((Grp s c).card : ℝ) (neighborCount P c s : ℝ)) ≤
          C * (s : ℝ) * (eventCount a b (y w) (t + 2 ^ s) ((A - 1) * 2 ^ s) : ℝ) +
            predExcess a b A n K hA1 B I p x y α t s w := by
        dsimp only [C, J_err, β] at h40 ⊢
        linarith
      have h2 : (1 / 2 : ℝ) * (δ * (L : ℝ) * ((Grp s c).card : ℝ)) ≤
          (1 / 2 : ℝ) * (δ * (L : ℝ) * max ((Grp s c).card : ℝ) (neighborCount P c s : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) (by norm_num)
      exact h2.trans h1
    have hU_nn : 0 ≤ predExcess a b A n K hA1 B I p x y α t s w :=
      predExcess_nonneg a b A n K hA1 hB I p x y hp α t s w
    have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
    have hdiv_s : ((1 / 2 : ℝ) * (δ * (L : ℝ) * ((Grp s c).card : ℝ))) / (s : ℝ) ≤
        C * (eventCount a b (y w) (t + 2 ^ s) ((A - 1) * 2 ^ s) : ℝ) +
          predExcess a b A n K hA1 B I p x y α t s w := by
      rw [div_le_iff₀ hs_pos]
      have hU_mul : predExcess a b A n K hA1 B I p x y α t s w ≤
          predExcess a b A n K hA1 B I p x y α t s w * (s : ℝ) :=
        le_mul_of_one_le_right hU_nn hs_ge1
      nlinarith
    have hmul_delta := mul_le_mul_of_nonneg_left hdiv_s (show 0 ≤ 2 / δ by positivity)
    refine le_trans ?_ hmul_delta
    have heq : (2 / δ) * (((1 / 2 : ℝ) * (δ * (L : ℝ) * ((Grp s c).card : ℝ))) / (s : ℝ)) =
        ((Grp s c).card : ℝ) * ((L : ℝ) / (s : ℝ)) := by
      field_simp [hδ.ne', hs_pos.ne']
    linarith
  -- Step 1: swap sums and cover `E s` by `Grp s c` (`c ∈ Ctr s`).
  have hstep1 :
      (∑ i ∈ P, ∑ s ∈ activeScales P n A L δ C_star i, (L : ℝ) / (s : ℝ)) ≤
      ∑ s ∈ S_range, ∑ c ∈ Ctr s, ((Grp s c).card : ℝ) * ((L : ℝ) / (s : ℝ)) := by
    have hswap :
        (∑ i ∈ P, ∑ s ∈ activeScales P n A L δ C_star i, (L : ℝ) / (s : ℝ)) =
        ∑ s ∈ S_range, ((E s).card : ℝ) * ((L : ℝ) / (s : ℝ)) := by
      trans ∑ i ∈ P, ∑ s ∈ S_range, if isActiveScale P n A L δ C_star i s then (L : ℝ) / (s : ℝ) else 0
      · refine sum_congr rfl fun i _ => ?_
        rw [← sum_filter]
        refine sum_congr ?_ (fun _ _ => rfl)
        ext s; simp only [mem_activeScales, mem_filter, S_range]
      · rw [sum_comm]
        refine sum_congr rfl fun s _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    rw [hswap]
    refine sum_le_sum fun s _ => ?_
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hcov : (E s).card ≤ ∑ c ∈ Ctr s, (Grp s c).card := by
      have hsub : E s ⊆ (Ctr s).biUnion (Grp s) := by
        intro j hj
        obtain ⟨c, hc, hc1, hc2⟩ := greedyCenters_cover (2 ^ s) (E s) j hj
        exact mem_biUnion.mpr ⟨c, hc, mem_filter.mpr ⟨hj, hc1, hc2⟩⟩
      exact (card_le_card hsub).trans card_biUnion_le
    exact_mod_cast hcov
  -- Step 2: injectivity of `c ↦ anc s c` at fixed `s`, bounding `∑_{s, c} U_{anc s c, s}`.
  have hU_sum :
      (∑ s ∈ S_range, ∑ c ∈ Ctr s, predExcess a b A n K hA1 B I p x y α (anc s c) s w) ≤
      ∑ t ∈ range n, ∑ s ∈ Ico 1 (n + 1), predExcess a b A n K hA1 B I p x y α t s w := by
    rw [sum_comm (s := range n)]
    have hS_sub : S_range ⊆ Ico 1 (n + 1) := by
      intro s hs
      have h1 := mem_Ico.mp hs
      have hs6 : 6 ≤ s := (six_le_scaleMin hL).trans h1.1
      exact mem_Ico.mpr ⟨by omega, h1.2⟩
    refine (sum_le_sum fun s hs => ?_).trans
      (sum_le_sum_of_subset_of_nonneg hS_sub fun s _ _ =>
        sum_nonneg fun t _ => predExcess_nonneg a b A n K hA1 hB I p x y hp α t s w)
    have hinj : Set.InjOn (anc s) (Ctr s : Set ℕ) := by
      intro c₁ hc₁ c₂ hc₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsep := hctr_sep s c₁ hc₁ c₂ hc₂ hlt
        have h1 := leftAnchor_spec (R := 2 ^ s) (mem_filter.mp (greedyCenters_subset _ _ hc₁)).1
        have h2 := leftAnchor_spec (R := 2 ^ s) (mem_filter.mp (greedyCenters_subset _ _ hc₂)).1
        have hanc_eq : leftAnchor P (2 ^ s) c₁ = leftAnchor P (2 ^ s) c₂ := heq
        have h4A : 2 ^ s ≤ 4 * A * 2 ^ s := Nat.le_mul_of_pos_left _ (by omega)
        omega
      · have hsep := hctr_sep s c₂ hc₂ c₁ hc₁ hgt
        have h1 := leftAnchor_spec (R := 2 ^ s) (mem_filter.mp (greedyCenters_subset _ _ hc₁)).1
        have h2 := leftAnchor_spec (R := 2 ^ s) (mem_filter.mp (greedyCenters_subset _ _ hc₂)).1
        have hanc_eq : leftAnchor P (2 ^ s) c₁ = leftAnchor P (2 ^ s) c₂ := heq
        have h4A : 2 ^ s ≤ 4 * A * 2 ^ s := Nat.le_mul_of_pos_left _ (by omega)
        omega
    have himg_sub : (Ctr s).image (anc s) ⊆ range n := by
      intro t ht
      obtain ⟨c, hc, rfl⟩ := mem_image.mp ht
      have htP := (leftAnchor_spec (R := 2 ^ s) (mem_filter.mp (greedyCenters_subset _ _ hc)).1).1
      exact mem_range.mpr (mark_candidateWidth_le hδ hL hV htP).1
    rw [← sum_image (f := fun t => predExcess a b A n K hA1 B I p x y α t s w) hinj]
    exact sum_le_sum_of_subset_of_nonneg himg_sub fun t _ _ =>
      predExcess_nonneg a b A n K hA1 hB I p x y hp α t s w
  -- Step 3: bounded overlap multiplicity of `[anc s c + 2^s, anc s c + A * 2^s)`.
  have hev_sum :
      (∑ s ∈ S_range, ∑ c ∈ Ctr s, (eventCount a b (y w) (anc s c + 2 ^ s) ((A - 1) * 2 ^ s) : ℝ)) ≤
      ((Nat.log 2 (16 * A) + 1 : ℕ) : ℝ) * (eventCount a b (y w) 0 n : ℝ) := by
    -- Rewrite each `eventCount` as a sum of indicators over `j ∈ range n`.
    have hev_rew (s : ℕ) (hs : s ∈ S_range) (c : ℕ) (hc_ctr : c ∈ Ctr s) :
        (eventCount a b (y w) (anc s c + 2 ^ s) ((A - 1) * 2 ^ s) : ℝ) =
        ∑ j ∈ range n,
          if anc s c + 2 ^ s ≤ j ∧ j < anc s c + A * 2 ^ s ∧ error a b (y w) j ≠ 0
          then (1 : ℝ) else 0 := by
      have hcE := greedyCenters_subset (2 ^ s) (E s) hc_ctr
      have hanc := leftAnchor_spec (R := 2 ^ s) (mem_filter.mp hcE).1
      have hcn := (mem_filter.mp hcE).2.1.1
      have hadd : anc s c + 2 ^ s + (A - 1) * 2 ^ s = anc s c + A * 2 ^ s := by
        have h1 : 2 ^ s + (A - 1) * 2 ^ s = A * 2 ^ s := by
          calc 2 ^ s + (A - 1) * 2 ^ s = 1 * 2 ^ s + (A - 1) * 2 ^ s := by rw [one_mul]
            _ = (1 + (A - 1)) * 2 ^ s := (add_mul ..).symm
            _ = A * 2 ^ s := by rw [Nat.add_sub_cancel' hA1]
        omega
      have hle_n : anc s c + A * 2 ^ s ≤ n := by
        have h1 : anc s c ≤ c := hanc.2.2.1
        have h4A : A * 2 ^ s ≤ 4 * A * 2 ^ s := by
          calc A * 2 ^ s = 1 * (A * 2 ^ s) := (one_mul _).symm
            _ ≤ 4 * (A * 2 ^ s) := Nat.mul_le_mul_right _ (by norm_num)
            _ = 4 * A * 2 ^ s := (mul_assoc ..).symm
        omega
      unfold eventCount
      rw [card_filter, Nat.cast_sum]
      have hico : ∑ j ∈ range ((A - 1) * 2 ^ s), (if error a b (y w) (anc s c + 2 ^ s + j) ≠ 0 then (1 : ℝ) else 0) =
          ∑ j ∈ Ico (anc s c + 2 ^ s) (anc s c + A * 2 ^ s),
            if error a b (y w) j ≠ 0 then (1 : ℝ) else 0 := by
        rw [← hadd, show Ico (anc s c + 2 ^ s) (anc s c + 2 ^ s + (A - 1) * 2 ^ s) =
            Ico (0 + (anc s c + 2 ^ s)) ((A - 1) * 2 ^ s + (anc s c + 2 ^ s)) by simp [add_comm],
          ← Finset.sum_Ico_add' (fun j => if error a b (y w) j ≠ 0 then (1 : ℝ) else 0)
            0 ((A - 1) * 2 ^ s) (anc s c + 2 ^ s)]
        simp [Nat.Ico_zero_eq_range, add_comm]
      have hcast_eq : (∑ j ∈ range ((A - 1) * 2 ^ s),
            ((if error a b (y w) (anc s c + 2 ^ s + j) ≠ 0 then 1 else 0 : ℕ) : ℝ)) =
          ∑ j ∈ range ((A - 1) * 2 ^ s),
            if error a b (y w) (anc s c + 2 ^ s + j) ≠ 0 then (1 : ℝ) else 0 :=
        sum_congr rfl fun _ _ => by split_ifs <;> simp
      rw [hcast_eq, hico]
      have hsub : Ico (anc s c + 2 ^ s) (anc s c + A * 2 ^ s) ⊆ range n := fun j hj =>
        mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hj).2 hle_n)
      have heq_on : (∑ j ∈ Ico (anc s c + 2 ^ s) (anc s c + A * 2 ^ s),
            if error a b (y w) j ≠ 0 then (1 : ℝ) else 0) =
          ∑ j ∈ Ico (anc s c + 2 ^ s) (anc s c + A * 2 ^ s),
            if anc s c + 2 ^ s ≤ j ∧ j < anc s c + A * 2 ^ s ∧ error a b (y w) j ≠ 0
            then (1 : ℝ) else 0 := by
        refine sum_congr rfl fun j hj => ?_
        have h1 := mem_Ico.mp hj
        by_cases h2 : error a b (y w) j ≠ 0
        · rw [if_pos h2, if_pos ⟨h1.1, h1.2, h2⟩]
        · rw [if_neg h2, if_neg (fun h => h2 h.2.2)]
      rw [heq_on]
      exact sum_subset hsub fun j _ hj => by
        rw [mem_Ico] at hj
        exact if_neg fun h => hj ⟨h.1, h.2.1⟩
    -- Swap sums and bound the overlap count at each `j ∈ range n`.
    have htotal_rew :
        (∑ s ∈ S_range, ∑ c ∈ Ctr s, (eventCount a b (y w) (anc s c + 2 ^ s) ((A - 1) * 2 ^ s) : ℝ)) =
        ∑ j ∈ range n,
          (if error a b (y w) j ≠ 0 then (1 : ℝ) else 0) *
            ∑ s ∈ S_range, ∑ c ∈ Ctr s,
              if anc s c + 2 ^ s ≤ j ∧ j < anc s c + A * 2 ^ s then (1 : ℝ) else 0 := by
      have h1 : (∑ s ∈ S_range, ∑ c ∈ Ctr s, (eventCount a b (y w) (anc s c + 2 ^ s) ((A - 1) * 2 ^ s) : ℝ)) =
          ∑ s ∈ S_range, ∑ c ∈ Ctr s, ∑ j ∈ range n,
            if anc s c + 2 ^ s ≤ j ∧ j < anc s c + A * 2 ^ s ∧ error a b (y w) j ≠ 0
            then (1 : ℝ) else 0 :=
        sum_congr rfl fun s hs => sum_congr rfl fun c hc => hev_rew s hs c hc
      rw [h1]
      trans ∑ j ∈ range n, ∑ s ∈ S_range, ∑ c ∈ Ctr s,
          if anc s c + 2 ^ s ≤ j ∧ j < anc s c + A * 2 ^ s ∧ error a b (y w) j ≠ 0
          then (1 : ℝ) else 0
      · trans ∑ s ∈ S_range, ∑ j ∈ range n, ∑ c ∈ Ctr s,
            if anc s c + 2 ^ s ≤ j ∧ j < anc s c + A * 2 ^ s ∧ error a b (y w) j ≠ 0
            then (1 : ℝ) else 0
        · exact sum_congr rfl fun s _ => sum_comm
        · exact sum_comm
      · refine sum_congr rfl fun j _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun s _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun c _ => ?_
        by_cases hne : error a b (y w) j ≠ 0
        · rw [if_pos hne, one_mul]
          by_cases hwin : anc s c + 2 ^ s ≤ j ∧ j < anc s c + A * 2 ^ s
          · rw [if_pos ⟨hwin.1, hwin.2, hne⟩, if_pos hwin]
          · rw [if_neg (fun h => hwin ⟨h.1, h.2.1⟩), if_neg hwin]
        · rw [if_neg hne, zero_mul, if_neg (fun h => hne h.2.2)]
    rw [htotal_rew]
    -- Prove overlap at any `j` is at most `Nat.log 2 (16 * A) + 1`.
    have hoverlap (j : ℕ) :
        (∑ s ∈ S_range, ∑ c ∈ Ctr s,
          if anc s c + 2 ^ s ≤ j ∧ j < anc s c + A * 2 ^ s then (1 : ℝ) else 0) ≤
        ((Nat.log 2 (16 * A) + 1 : ℕ) : ℝ) := by
      -- At a fixed scale `s`, at most 1 center `c ∈ Ctr s` covers `j`.
      have hscale_one (s : ℕ) (hs : s ∈ S_range) :
          (∑ c ∈ Ctr s, if anc s c + 2 ^ s ≤ j ∧ j < anc s c + A * 2 ^ s then (1 : ℝ) else 0) ≤
            if ∃ c ∈ Ctr s, anc s c + 2 ^ s ≤ j ∧ j < anc s c + A * 2 ^ s then 1 else 0 := by
        by_cases hex : ∃ c ∈ Ctr s, anc s c + 2 ^ s ≤ j ∧ j < anc s c + A * 2 ^ s
        · rw [if_pos hex]
          obtain ⟨c₀, hc₀, hcov₀⟩ := hex
          have huniq : ∀ c ∈ Ctr s, anc s c + 2 ^ s ≤ j ∧ j < anc s c + A * 2 ^ s → c = c₀ := by
            intro c hc hcov
            by_contra hne
            have h1 := leftAnchor_spec (R := 2 ^ s) (mem_filter.mp (greedyCenters_subset _ _ hc)).1
            have h0 := leftAnchor_spec (R := 2 ^ s) (mem_filter.mp (greedyCenters_subset _ _ hc₀)).1
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hsep := hctr_sep s c hc c₀ hc₀ hlt
              have hA4 : A * 2 ^ s ≤ 4 * A * 2 ^ s := by
                calc A * 2 ^ s = 1 * (A * 2 ^ s) := (one_mul _).symm
                  _ ≤ 4 * (A * 2 ^ s) := Nat.mul_le_mul_right _ (by norm_num)
                  _ = 4 * A * 2 ^ s := (mul_assoc ..).symm
              have hle1 : anc s c ≤ c := h1.2.2.1
              have hle2 : c₀ ≤ anc s c₀ + 2 ^ s / 32 := h0.2.1
              omega
            · have hsep := hctr_sep s c₀ hc₀ c hc hgt
              have hA4 : A * 2 ^ s ≤ 4 * A * 2 ^ s := by
                calc A * 2 ^ s = 1 * (A * 2 ^ s) := (one_mul _).symm
                  _ ≤ 4 * (A * 2 ^ s) := Nat.mul_le_mul_right _ (by norm_num)
                  _ = 4 * A * 2 ^ s := (mul_assoc ..).symm
              have hle1 : anc s c₀ ≤ c₀ := h0.2.2.1
              have hle2 : c ≤ anc s c + 2 ^ s / 32 := h1.2.1
              omega
          rw [sum_eq_single c₀]
          · rw [if_pos hcov₀]
          · intro c hc hne
            exact if_neg fun hcov => hne (huniq c hc hcov)
          · intro hc₀'; exact absurd hc₀ hc₀'
        · rw [if_neg hex]
          have h0 : ∀ c ∈ Ctr s, (if anc s c + 2 ^ s ≤ j ∧ j < anc s c + A * 2 ^ s then (1 : ℝ) else 0) = 0 :=
            fun c hc => if_neg fun hcov => hex ⟨c, hc, hcov⟩
          rw [sum_eq_zero h0]
      let S_hit := S_range.filter fun s => ∃ c ∈ Ctr s, anc s c + 2 ^ s ≤ j ∧ j < anc s c + A * 2 ^ s
      have hcard_hit : S_hit.card ≤ Nat.log 2 (16 * A) + 1 := by
        by_cases hne : S_hit.Nonempty
        · let s₀ := S_hit.min' hne
          have hs₀ : s₀ ∈ S_hit := min'_mem S_hit hne
          obtain ⟨c₀, hc₀, hcov₀⟩ := (mem_filter.mp hs₀).2
          have hsub : S_hit ⊆ Icc s₀ (s₀ + Nat.log 2 (16 * A)) := by
            intro s hs
            have hle : s₀ ≤ s := min'_le S_hit s hs
            refine mem_Icc.mpr ⟨hle, ?_⟩
            obtain ⟨c, hc, hcov⟩ := (mem_filter.mp hs).2
            have hs_ge : scaleMin L ≤ s := (mem_Ico.mp (mem_filter.mp hs).1).1
            have hs6 : 6 ≤ s := (six_le_scaleMin hL).trans hs_ge
            have h32_div : 32 * (2 ^ s / 32) = 2 ^ s := by
              have : 2 ^ 5 ∣ 2 ^ s := Nat.pow_dvd_pow 2 (by omega)
              exact Nat.mul_div_cancel' (by simpa using this)
            have h4_div : 4 * (2 ^ s / 4) = 2 ^ s := by
              have : 2 ^ 2 ∣ 2 ^ s := Nat.pow_dvd_pow 2 (by omega)
              exact Nat.mul_div_cancel' (by simpa using this)
            have hpow_le : 2 ^ s ≤ 16 * A * 2 ^ s₀ := by
              by_contra hgt
              push Not at hgt
              have hc₀P := (mem_filter.mp (greedyCenters_subset _ _ hc₀)).1
              have hcE := greedyCenters_subset _ _ hc
              have hanc₀ := leftAnchor_spec (R := 2 ^ s₀) hc₀P
              have hanc := leftAnchor_spec (R := 2 ^ s) (mem_filter.mp hcE).1
              have hemp := (mem_filter.mp hcE).2.1.2 c₀ hc₀P
              -- Show `c + 2^s / 4 ≤ c₀ ≤ c + 4 * A * 2^s`, contradicting emptiness at `(c, s)`.
              have hlo : c + 2 ^ s / 4 ≤ c₀ := by
                have h1 : anc s c + 2 ^ s < anc s₀ c₀ + A * 2 ^ s₀ := by omega
                have h2 : anc s₀ c₀ ≤ c₀ := hanc₀.2.2.1
                have h3 : c ≤ anc s c + 2 ^ s / 32 := hanc.2.1
                have h16 : 16 * (A * 2 ^ s₀) = 16 * A * 2 ^ s₀ := (mul_assoc ..).symm
                omega
              have hhi : c₀ ≤ c + 4 * A * 2 ^ s := by
                have h1 : anc s₀ c₀ + 2 ^ s₀ < anc s c + A * 2 ^ s := by omega
                have h2 : c₀ ≤ anc s₀ c₀ + 2 ^ s₀ / 32 := hanc₀.2.1
                have h3 : anc s c ≤ c := hanc.2.2.1
                have h4A : A * 2 ^ s ≤ 4 * A * 2 ^ s := by
                  calc A * 2 ^ s = 1 * (A * 2 ^ s) := (one_mul _).symm
                    _ ≤ 4 * (A * 2 ^ s) := Nat.mul_le_mul_right _ (by norm_num)
                    _ = 4 * A * 2 ^ s := (mul_assoc ..).symm
                omega
              exact hemp ⟨hlo, hhi⟩
            have hdiff_pow : 2 ^ (s - s₀) ≤ 16 * A := by
              have hmul : 2 ^ s₀ * 2 ^ (s - s₀) ≤ 2 ^ s₀ * (16 * A) := by
                rw [← pow_add, Nat.add_sub_of_le hle, mul_comm (2 ^ s₀)]
                exact hpow_le
              exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by norm_num) s₀)
            have hlog : s - s₀ ≤ Nat.log 2 (16 * A) :=
              (Nat.le_log_iff_pow_le (by norm_num : 1 < 2) (by omega)).mpr hdiff_pow
            omega
          exact (card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
        · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; omega
      calc
        (∑ s ∈ S_range, ∑ c ∈ Ctr s,
            if anc s c + 2 ^ s ≤ j ∧ j < anc s c + A * 2 ^ s then (1 : ℝ) else 0)
          ≤ ∑ s ∈ S_range, if ∃ c ∈ Ctr s, anc s c + 2 ^ s ≤ j ∧ j < anc s c + A * 2 ^ s then (1 : ℝ) else 0 :=
            sum_le_sum hscale_one
        _ = (S_hit.card : ℝ) := by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ((Nat.log 2 (16 * A) + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_hit
    calc
      (∑ j ∈ range n,
          (if error a b (y w) j ≠ 0 then (1 : ℝ) else 0) *
            ∑ s ∈ S_range, ∑ c ∈ Ctr s,
              if anc s c + 2 ^ s ≤ j ∧ j < anc s c + A * 2 ^ s then (1 : ℝ) else 0)
        ≤ ∑ j ∈ range n,
            (if error a b (y w) j ≠ 0 then (1 : ℝ) else 0) * ((Nat.log 2 (16 * A) + 1 : ℕ) : ℝ) :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hoverlap j) (by split_ifs <;> norm_num)
      _ = ((Nat.log 2 (16 * A) + 1 : ℕ) : ℝ) * (eventCount a b (y w) 0 n : ℝ) := by
          rw [← sum_mul, mul_comm]
          congr 1
          unfold eventCount
          rw [card_filter, Nat.cast_sum]
          refine sum_congr rfl fun j _ => by simp
  -- Combine Steps 1, 2, 3 and `hctr_bound`.
  calc
    (∑ i ∈ P, ∑ s ∈ activeScales P n A L δ C_star i, (L : ℝ) / (s : ℝ))
      ≤ ∑ s ∈ S_range, ∑ c ∈ Ctr s, ((Grp s c).card : ℝ) * ((L : ℝ) / (s : ℝ)) := hstep1
    _ ≤ ∑ s ∈ S_range, ∑ c ∈ Ctr s,
          (2 / δ) * (C * (eventCount a b (y w) (anc s c + 2 ^ s) ((A - 1) * 2 ^ s) : ℝ) +
            predExcess a b A n K hA1 B I p x y α (anc s c) s w) :=
        sum_le_sum fun s hs => sum_le_sum fun c hc => hctr_bound s hs c hc
    _ = (2 / δ) * (C * (∑ s ∈ S_range, ∑ c ∈ Ctr s,
            (eventCount a b (y w) (anc s c + 2 ^ s) ((A - 1) * 2 ^ s) : ℝ)) +
          ∑ s ∈ S_range, ∑ c ∈ Ctr s, predExcess a b A n K hA1 B I p x y α (anc s c) s w) := by
        simp_rw [← mul_sum, sum_add_distrib, ← mul_sum]
    _ ≤ (2 / δ) * (C * (((Nat.log 2 (16 * A) + 1 : ℕ) : ℝ) * (eventCount a b (y w) 0 n : ℝ)) +
          ∑ t ∈ range n, ∑ s ∈ Ico 1 (n + 1), predExcess a b A n K hA1 B I p x y α t s w) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ hU_sum) (by positivity)
        exact mul_le_mul_of_nonneg_left hev_sum hC_pos.le
    _ = (2 / δ) * (C * ((Nat.log 2 (16 * A) + 1 : ℕ) : ℝ) * (eventCount a b (y w) 0 n : ℝ) +
          ∑ t ∈ range n, ∑ s ∈ Ico 1 (n + 1), predExcess a b A n K hA1 B I p x y α t s w) := by ring

/-- Equation (43): expected sum of `L / s` over marks and active empty scales is bounded
by `C_43 * K_n`, with `C_43` depending only on `a, b, A, K, δ` (independent of `L, B, n, d`
and the finite joint distribution). -/
theorem expected_empty_scale_harmonic_le {a b A : ℕ} (ha : 1 < a) (hab : a < b) (hc : a.Coprime b)
    (hA : Real.log ((b : ℝ) / a) < ((A - 1 : ℕ) : ℝ) * Real.log (a : ℝ)) (hA2 : 2 ≤ A)
    (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    let β := (b : ℝ) / a
    let J_err := (((errorAlphabet (a + b)).erase 0).card : ℝ)
    let C := max (Real.log A + Real.log 2 + Real.log J_err) (7 + 2 / Real.log 2)
    let C_star := 2 * C
    let C_K := 2 * ((K : ℝ) + 1) * (8 * ((a : ℝ) + b) ^ 2 + 2) +
        (1 + 12 / (β - 1)) * (24 * ((K : ℝ) + 1) * ((a : ℝ) + b) ^ 2)
    let C_43 := (2 / δ) * (C * ((Nat.log 2 (16 * A) + 1 : ℕ) : ℝ) * (8 * ((a : ℝ) + b) ^ 2) + C_K)
    0 < C_star ∧ 0 < C_43 ∧
    ∀ (n L : ℕ), 0 < L → ∀ {B d : ℝ}, 0 ≤ B →
      ∀ {Ω : Type*} (I : Finset Ω) (p x : Ω → ℝ) (env : Ω → Fin n → Bool),
        (∀ w ∈ I, 0 ≤ p w) → (∑ w ∈ I, p w = 1) →
        IntegrableOn (fun α =>
          let y (u : Ω) := rounded β α (x u)
          ∑ w ∈ I, p w *
            let P := markSet a b n K (y w) L (maxExceptionFamily a b n K B I p y (env w) d δ L w)
            ∑ i ∈ P, ∑ s ∈ activeScales P n A L δ C_star i, (L : ℝ) / (s : ℝ)) alphaInterval volume ∧
        alphaAvg (fun α =>
          let y (u : Ω) := rounded β α (x u)
          ∑ w ∈ I, p w *
            let P := markSet a b n K (y w) L (maxExceptionFamily a b n K B I p y (env w) d δ L w)
            ∑ i ∈ P, ∑ s ∈ activeScales P n A L δ C_star i, (L : ℝ) / (s : ℝ)) ≤
          C_43 * meanDistSqCost β n I p x := by
  classical
  dsimp only
  let β := (b : ℝ) / a
  let J_err := (((errorAlphabet (a + b)).erase 0).card : ℝ)
  let C := max (Real.log A + Real.log 2 + Real.log J_err) (7 + 2 / Real.log 2)
  let C_star := 2 * C
  let C_K := 2 * ((K : ℝ) + 1) * (8 * ((a : ℝ) + b) ^ 2 + 2) +
      (1 + 12 / (β - 1)) * (24 * ((K : ℝ) + 1) * ((a : ℝ) + b) ^ 2)
  let C_43 := (2 / δ) * (C * ((Nat.log 2 (16 * A) + 1 : ℕ) : ℝ) * (8 * ((a : ℝ) + b) ^ 2) + C_K)
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hA1 : 1 ≤ A := by omega
  have hβ : 1 < β := (one_lt_div (Nat.cast_pos.mpr ha0)).mpr (Nat.cast_lt.mpr hab)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hCstar_pos : 0 < C_star := by dsimp [C_star]; positivity
  have hCK_pos : 0 < C_K := by
    have : 0 < β - 1 := sub_pos.mpr hβ
    dsimp [C_K]; positivity
  have hC43_pos : 0 < C_43 := by dsimp [C_43]; positivity
  refine ⟨hCstar_pos, hC43_pos, fun n L hL {B d} hB {Ω} I p x env hp hp₁ => ?_⟩
  let lhsFn (α : ℝ) : ℝ :=
    let y (u : Ω) := rounded β α (x u)
    ∑ w ∈ I, p w *
      let P := markSet a b n K (y w) L (maxExceptionFamily a b n K B I p y (env w) d δ L w)
      ∑ i ∈ P, ∑ s ∈ activeScales P n A L δ C_star i, (L : ℝ) / (s : ℝ)
  -- Integrability of `lhsFn` via `integrableOn_of_orbitProfile`.
  have hint_lhs : IntegrableOn lhsFn alphaInterval volume := by
    let lift (prof : I → Fin (n + 1) → ℤ) (w : Ω) (j : ℕ) : ℤ :=
      if hw : w ∈ I then
        if hj : j ≤ n then prof ⟨w, hw⟩ ⟨j, Nat.lt_succ_of_le hj⟩ else 0
      else 0
    let F (prof : I → Fin (n + 1) → ℤ) : ℝ :=
      ∑ w ∈ I, p w *
        let P := markSet a b n K (lift prof w) L
          (maxExceptionFamily a b n K B I p (lift prof) (env w) d δ L w)
        ∑ i ∈ P, ∑ s ∈ activeScales P n A L δ C_star i, (L : ℝ) / (s : ℝ)
    have hrew : lhsFn = fun α => F (orbitProfile β n I x α) := by
      ext α
      dsimp only [lhsFn, F]
      refine sum_congr rfl fun w hw => ?_
      have horb : ∀ u ∈ I, ∀ j ≤ n, rounded β α (x u) j = lift (orbitProfile β n I x α) u j := by
        intro u hu j hj; simp [lift, hu, hj, orbitProfile]
      have hV_eq := maxExceptionFamily_eq_of_orbit_eq a b n K B I p horb (env w) d δ L hw
      have hP_eq :
          markSet a b n K (rounded β α (x w)) L
            (maxExceptionFamily a b n K B I p (fun u => rounded β α (x u)) (env w) d δ L w) =
          markSet a b n K (lift (orbitProfile β n I x α) w) L
            (maxExceptionFamily a b n K B I p (lift (orbitProfile β n I x α)) (env w) d δ L w) := by
        rw [hV_eq]
        exact markSet_eq_of_orbit_eq a b n K (horb w hw)
          (maxExceptionFamily_isExceptionFamily a b n K B I p (lift (orbitProfile β n I x α))
            (env w) d δ L w).1.1
      rw [hP_eq]
    rw [hrew]
    exact integrableOn_of_orbitProfile β n I x F
  refine ⟨hint_lhs, ?_⟩
  -- Compare pointwise with the `alphaAvg`-integrable RHS from Eq (40).
  have ⟨_, _, h40_all⟩ := truncSelfInfo_window_le ha hab hc hA hA2 K
  obtain ⟨_, hint_U, havg_U⟩ := h40_all n hB I p x hp hp₁
  let cEv : ℝ := C * ((Nat.log 2 (16 * A) + 1 : ℕ) : ℝ) * (8 * ((a : ℝ) + b) ^ 2) * meanDistSqCost β n I p x
  let rhsFn (α : ℝ) : ℝ :=
    (2 / δ) * (cEv +
      ∑ w ∈ I, p w * ∑ t ∈ range n, ∑ s ∈ Ico 1 (n + 1),
        predExcess a b A n K hA1 B I p x (fun u => rounded β α (x u)) α t s w)
  have hint_cEv : IntegrableOn (fun _ : ℝ => cEv) alphaInterval volume :=
    integrableOn_const (by rw [volume_alphaInterval]; exact ENNReal.ofReal_ne_top)
  have hint_rhs : IntegrableOn rhsFn alphaInterval volume :=
    (hint_cEv.add hint_U).const_mul (2 / δ)
  have hdom (α : ℝ) (hα : α ∈ alphaInterval) : lhsFn α ≤ rhsFn α := by
    dsimp only [lhsFn, rhsFn]
    have hpt (w : Ω) (hw : w ∈ I) :
        p w *
          (let P := markSet a b n K (rounded β α (x w)) L
            (maxExceptionFamily a b n K B I p (fun u => rounded β α (x u)) (env w) d δ L w)
          ∑ i ∈ P, ∑ s ∈ activeScales P n A L δ C_star i, (L : ℝ) / (s : ℝ)) ≤
        p w * ((2 / δ) * (C * ((Nat.log 2 (16 * A) + 1 : ℕ) : ℝ) *
            (eventCount a b (rounded β α (x w)) 0 n : ℝ) +
          ∑ t ∈ range n, ∑ s ∈ Ico 1 (n + 1),
            predExcess a b A n K hA1 B I p x (fun u => rounded β α (x u)) α t s w)) :=
      mul_le_mul_of_nonneg_left
        (empty_scale_harmonic_pointwise_le ha hab hc hA hA2 n K L hL hB hδ hα I p x (env w) hp hw)
        (hp w hw)
    have hsum := sum_le_sum hpt
    have hsum_rew :
        (∑ w ∈ I, p w * ((2 / δ) * (C * ((Nat.log 2 (16 * A) + 1 : ℕ) : ℝ) *
            (eventCount a b (rounded β α (x w)) 0 n : ℝ) +
          ∑ t ∈ range n, ∑ s ∈ Ico 1 (n + 1),
            predExcess a b A n K hA1 B I p x (fun u => rounded β α (x u)) α t s w))) =
        (2 / δ) * (C * ((Nat.log 2 (16 * A) + 1 : ℕ) : ℝ) *
            (∑ w ∈ I, p w * (eventCount a b (rounded β α (x w)) 0 n : ℝ)) +
          ∑ w ∈ I, p w * ∑ t ∈ range n, ∑ s ∈ Ico 1 (n + 1),
            predExcess a b A n K hA1 B I p x (fun u => rounded β α (x u)) α t s w) := by
      have h1 : ∀ w ∈ I, p w * ((2 / δ) * (C * ((Nat.log 2 (16 * A) + 1 : ℕ) : ℝ) *
            (eventCount a b (rounded β α (x w)) 0 n : ℝ) +
          ∑ t ∈ range n, ∑ s ∈ Ico 1 (n + 1),
            predExcess a b A n K hA1 B I p x (fun u => rounded β α (x u)) α t s w)) =
          (2 / δ) * (C * ((Nat.log 2 (16 * A) + 1 : ℕ) : ℝ) *
              (p w * (eventCount a b (rounded β α (x w)) 0 n : ℝ)) +
            p w * ∑ t ∈ range n, ∑ s ∈ Ico 1 (n + 1),
              predExcess a b A n K hA1 B I p x (fun u => rounded β α (x u)) α t s w) := fun w _ => by ring
      rw [sum_congr rfl h1, ← mul_sum, sum_add_distrib, ← mul_sum]
    have hev_le : ∑ w ∈ I, p w * (eventCount a b (rounded β α (x w)) 0 n : ℝ) ≤
        8 * ((a : ℝ) + b) ^ 2 * meanDistSqCost β n I p x := by
      unfold meanDistSqCost
      rw [mul_sum]
      refine sum_le_sum fun w hw => ?_
      have hev := eventCount_le_distSqSum_add_one (b := b) ha0 hα n (x := x w)
      have hab1 : (1 : ℝ) ≤ 8 * ((a : ℝ) + b) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (a : ℝ) + b := by exact_mod_cast (show 1 ≤ a + b by omega)
        nlinarith
      have hle : (eventCount a b (rounded β α (x w)) 0 n : ℝ) ≤
          8 * ((a : ℝ) + b) ^ 2 * (distSqSum β n (x w) + 1) := by linarith
      calc
        p w * (eventCount a b (rounded β α (x w)) 0 n : ℝ)
          ≤ p w * (8 * ((a : ℝ) + b) ^ 2 * (distSqSum β n (x w) + 1)) :=
            mul_le_mul_of_nonneg_left hle (hp w hw)
        _ = 8 * ((a : ℝ) + b) ^ 2 * (p w * (distSqSum β n (x w) + 1)) := by ring
    refine hsum.trans ?_
    rw [hsum_rew]
    refine mul_le_mul_of_nonneg_left (by
      have hmul_ev : C * ((Nat.log 2 (16 * A) + 1 : ℕ) : ℝ) *
          (∑ w ∈ I, p w * (eventCount a b (rounded β α (x w)) 0 n : ℝ)) ≤ cEv := by
        dsimp [cEv]
        rw [show C * ((Nat.log 2 (16 * A) + 1 : ℕ) : ℝ) * (8 * ((a : ℝ) + b) ^ 2) * meanDistSqCost β n I p x =
            C * ((Nat.log 2 (16 * A) + 1 : ℕ) : ℝ) * (8 * ((a : ℝ) + b) ^ 2 * meanDistSqCost β n I p x) by ring]
        exact mul_le_mul_of_nonneg_left hev_le (by positivity)
      linarith) (by positivity)
  refine (alphaAvg_mono hint_lhs hint_rhs hdom).trans ?_
  dsimp only [rhsFn]
  rw [alphaAvg_const_mul, alphaAvg_add hint_cEv hint_U, alphaAvg_const]
  have h1 : (2 / δ) * (cEv + alphaAvg fun α =>
      ∑ w ∈ I, p w * ∑ t ∈ range n, ∑ s ∈ Ico 1 (n + 1),
        predExcess a b A n K hA1 B I p x (fun u => rounded β α (x u)) α t s w) ≤
      (2 / δ) * (cEv + C_K * meanDistSqCost β n I p x) :=
    mul_le_mul_of_nonneg_left (by linarith [havg_U]) (show 0 ≤ 2 / δ by positivity)
  refine h1.trans_eq ?_
  dsimp [cEv, C_43]
  ring

end
end RationalSelfSimilarMeasures.RoundedOrbit
