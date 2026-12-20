import RationalSelfSimilarMeasures.Section14NormalWindow
import RationalSelfSimilarMeasures.Section14Reduction
import RationalSelfSimilarMeasures.OrbitShiftEntropyLower

/-!
# Section 14 (Phase 3a): Subwindow Selector, Auxiliary Word, and Term 1 (Equation (54))

This module formalizes:
1. `sliceWord`, `sliceWordTotal`, and `sum_bernoulli_slice_eq`: projecting `π^m` onto `[t, t + L)`
   yields `π^L`.
2. `subwindowSelector`, `subwindowSelector_injective`, `subwindowAggWord`, `macroAuxWord`,
   and `hammingCount_subwindowAggWord_le` (Audit §4.2: agreement with the `L`- and offset-independent
   auxiliary word outside the last `R₀` positions).
3. Disjointness helpers `sum_offsetWindowStarts_inner_le` and `sum_offsetWindowStarts_closed_le`.
4. Term 1 bounds (`subwindow_term1_le` and `offset_complete_term1_sum_le`, Equation (54)).
-/

open Finset
open scoped BigOperators NNReal Classical

namespace RationalSelfSimilarMeasures.RoundedOrbit

open FiniteInformation

noncomputable section

/-! ### Part 0: Instance-independent product-mass helpers -/

theorem prodMass_nonneg {Ω : Type*} {M : ℕ} (F : Finset Ω) (q : Ω → ℝ)
    (hq : ∀ w ∈ F, 0 ≤ q w) {z : Fin M → Ω}
    (hz : z ∈ Fintype.piFinset (fun _ : Fin M => F)) :
    0 ≤ productMass (fun _ : Fin M => q) z := by
  unfold productMass
  exact Finset.prod_nonneg fun u _ => hq (z u) (Fintype.mem_piFinset.mp hz u)

theorem sum_prodMass {Ω : Type*} {M : ℕ} (F : Finset Ω) (q : Ω → ℝ) :
    (∑ z ∈ Fintype.piFinset (fun _ : Fin M => F), productMass (fun _ : Fin M => q) z) =
      (∑ w ∈ F, q w) ^ M := by
  unfold productMass
  rw [← Finset.prod_univ_sum (fun _ : Fin M => F) (fun _ w => q w)]
  simp

theorem sum_prodMass_mul_sum_coord {Ω : Type*} {M : ℕ} (F : Finset Ω) (q : Ω → ℝ)
    (hq₁ : ∑ w ∈ F, q w = 1) (f : Ω → ℝ) :
    (∑ z ∈ Fintype.piFinset (fun _ : Fin M => F),
      productMass (fun _ : Fin M => q) z * ∑ u : Fin M, f (z u)) =
      (M : ℝ) * ∑ w ∈ F, q w * f w := by
  conv_lhs => simp only [mul_sum]
  rw [sum_comm]
  have hcoord (u : Fin M) :
      (∑ z ∈ Fintype.piFinset (fun _ : Fin M => F),
        productMass (fun _ : Fin M => q) z * f (z u)) = ∑ w ∈ F, q w * f w := by
    let g : Fin M → Ω → ℝ := fun i w => if i = u then q w * f w else q w
    have hprod (z : Fin M → Ω) :
        productMass (fun _ : Fin M => q) z * f (z u) = ∏ i : Fin M, g i (z i) := by
      unfold productMass
      rw [← mul_prod_erase univ (fun i => q (z i)) (mem_univ u),
        ← mul_prod_erase univ (fun i => g i (z i)) (mem_univ u)]
      have hu : g u (z u) = q (z u) * f (z u) := by simp [g]
      have herase : ∏ i ∈ univ.erase u, g i (z i) = ∏ i ∈ univ.erase u, q (z i) :=
        prod_congr rfl fun i hi => by simp [g, (mem_erase.mp hi).1]
      rw [hu, herase]; ring
    simp_rw [hprod]
    rw [← Finset.prod_univ_sum (fun _ : Fin M => F) g,
      ← mul_prod_erase univ (fun i => ∑ w ∈ F, g i w) (mem_univ u)]
    have hu : (∑ w ∈ F, g u w) = ∑ w ∈ F, q w * f w := sum_congr rfl fun w _ => by simp [g]
    have herase : (∏ i ∈ univ.erase u, ∑ w ∈ F, g i w) = 1 :=
      prod_eq_one fun i hi => by
        have hgi : (∑ w ∈ F, g i w) = ∑ w ∈ F, q w :=
          sum_congr rfl fun w _ => by simp [g, (mem_erase.mp hi).1]
        rw [hgi, hq₁]
    rw [hu, herase, mul_one]
  simp_rw [hcoord]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### Part 1: Subwindow use-candidates, selector, and macro-window auxiliary word -/

/-- Slice a length-`m` binary word onto `[t, t + L)` (requiring `t + L ≤ m`). -/
def sliceWord {m t L : ℕ} (htL : t + L ≤ m) (r : Fin m → Bool) : Fin L → Bool :=
  fun j => r ⟨t + j.val, by omega⟩

/-- Total-function version of `sliceWord`, coinciding with `sliceWord htL` whenever `t + L ≤ m`. -/
def sliceWordTotal {m : ℕ} (t L : ℕ) (r : Fin m → Bool) : Fin L → Bool :=
  fun j => if h : t + j.val < m then r ⟨t + j.val, h⟩ else false

theorem sliceWordTotal_eq_sliceWord {m t L : ℕ} (htL : t + L ≤ m) (r : Fin m → Bool) :
    sliceWordTotal t L r = sliceWord htL r := by
  funext j
  unfold sliceWordTotal sliceWord
  rw [dif_pos (by omega)]

/-- The pushforward of `bernoulliProductMass p₀ m` under `sliceWord` is `bernoulliProductMass p₀ L`. -/
theorem sum_bernoulli_slice_eq {m t L : ℕ} (htL : t + L ≤ m) (p₀ : ℝ)
    (g : (Fin L → Bool) → ℝ) :
    (∑ r : Fin m → Bool, bernoulliProductMass p₀ m r * g (sliceWord htL r)) =
      ∑ r' : Fin L → Bool, bernoulliProductMass p₀ L r' * g r' := by
  rw [← sum_fiberwise_of_maps_to (t := (univ : Finset (Fin L → Bool)))
    (g := sliceWord htL) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun r' _ => ?_
  have hconst : (∑ r ∈ univ.filter (fun r => sliceWord htL r = r'),
      bernoulliProductMass p₀ m r * g (sliceWord htL r)) =
      (∑ r ∈ univ.filter (fun r => sliceWord htL r = r'),
        bernoulliProductMass p₀ m r) * g r' := by
    rw [sum_mul]
    refine sum_congr rfl fun r hr => ?_
    rw [(mem_filter.mp hr).2]
  rw [hconst]
  congr 1
  let S : Finset (Fin m) := univ.filter fun i : Fin m => t ≤ i.val ∧ i.val < t + L
  let target : Fin m → Bool := fun i =>
    if h : t ≤ i.val ∧ i.val < t + L then r' ⟨i.val - t, by omega⟩ else false
  have hfilt : (univ.filter fun r : Fin m → Bool => sliceWord htL r = r') =
      univ.filter fun r : Fin m → Bool => ∀ i ∈ S, r i = target i := by
    ext r
    simp only [mem_filter, mem_univ, true_and, S, target]
    constructor
    · intro h i hi
      rw [dif_pos hi]
      have hev := congrFun h ⟨i.val - t, by omega⟩
      dsimp only [sliceWord] at hev
      have hidx : (⟨t + (i.val - t), by omega⟩ : Fin m) = i := by
        apply Fin.ext; dsimp only; omega
      rwa [hidx] at hev
    · intro h
      funext j
      have hjlt : j.val < L := j.isLt
      have hi : t ≤ (⟨t + j.val, by omega⟩ : Fin m).val ∧
          (⟨t + j.val, by omega⟩ : Fin m).val < t + L := ⟨Nat.le_add_right _ _, by dsimp only; omega⟩
      have hev := h ⟨t + j.val, by omega⟩ hi
      rw [dif_pos hi] at hev
      have hj : (⟨t + j.val - t, by omega⟩ : Fin L) = j := by
        apply Fin.ext; dsimp only; omega
      simpa [sliceWord, hj] using hev
  rw [hfilt, sum_bernoulliProductMass_filter_eq p₀ S target, bernoulliProductMass_eq_prod_bit]
  symm
  refine Finset.prod_bij (fun (j : Fin L) _ => (⟨t + j.val, by omega⟩ : Fin m))
    (fun j _ => mem_filter.mpr ⟨mem_univ _, Nat.le_add_right _ _, by dsimp only; omega⟩)
    (fun j₁ _ j₂ _ h => Fin.ext (by
      have := congrArg Fin.val h; dsimp only at this; omega))
    (fun i hi => by
      have h := (mem_filter.mp hi).2
      refine ⟨⟨i.val - t, by omega⟩, mem_univ _, Fin.ext (by dsimp only; omega)⟩)
    (fun j _ => by
      dsimp only [target]
      rw [dif_pos ⟨Nat.le_add_right _ _, by have := j.isLt; omega⟩]
      congr 2
      apply Fin.ext; dsimp only; omega)

/-- Subwindow use-candidate predicate depending ONLY on the subwindow error table `v : Fin M → Fin L → ℤ`:
copy `u` is a use-candidate at position `j : Fin L` iff `s u ≤ t + j` and there is a nonzero
error of copy `u` within `[j, min(L, j + R₀))`. -/
def isSubwindowUseCand (M L R₀ t : ℕ) (s : Fin M → ℕ) (v : Fin M → Fin L → ℤ)
    (u : Fin M) (j : Fin L) : Prop :=
  s u ≤ t + j.val ∧ ∃ d : ℕ, d < R₀ ∧ ∃ hlt : j.val + d < L, v u ⟨j.val + d, hlt⟩ ≠ 0

/-- Macro-window use-candidate predicate at macro time `q < m` (independent of `L` and offset `r`). -/
def isMacroUseCand (a b a₀ m R₀ : ℕ) {M : ℕ} (s : Fin M → ℕ)
    (y_copies : Fin M → ℕ → ℤ) (u : Fin M) (q : ℕ) : Prop :=
  s u ≤ q ∧ ∃ d : ℕ, d < R₀ ∧ q + d < m ∧ shiftedMacroError a b a₀ (s u) (y_copies u) (q + d) ≠ 0

/-- Partial selector `sel : Fin L → Option (Fin (M * L))` choosing, at each `j : Fin L`,
the least copy `u : Fin M` satisfying `isSubwindowUseCand`, encoded as `finProdFinEquiv (u, j)`. -/
def subwindowSelector (M L R₀ t : ℕ) (s : Fin M → ℕ) (v : Fin M → Fin L → ℤ)
    (j : Fin L) : Option (Fin (M * L)) :=
  let cands := (univ : Finset (Fin M)).filter (fun u => isSubwindowUseCand M L R₀ t s v u j)
  if h : cands.Nonempty then
    some (finProdFinEquiv (cands.min' h, j))
  else
    none

/-- `subwindowSelector` is always injective on selected sites because `finProdFinEquiv (u, j)`
uniquely encodes the output time `j`. -/
theorem subwindowSelector_injective (M L R₀ t : ℕ) (s : Fin M → ℕ) (v : Fin M → Fin L → ℤ) :
    SelectorInjective (subwindowSelector M L R₀ t s v) := by
  intro j₁ j₂ idx h1 h2
  unfold subwindowSelector at h1 h2
  dsimp only at h1 h2
  split_ifs at h1 h2
  have heq := Option.some.inj (h1.trans h2.symm)
  exact congrArg Prod.snd (finProdFinEquiv.injective heq)

/-- Packed environment vector `Fin (M * L) → Bool` for `M` copies on subwindow `[t, t + L)`:
coordinate `finProdFinEquiv (u, j)` holds copy `u`'s environment at original time
`a₀ + (t + j - s u)` (or `false` if padded / out of range). -/
def packSubwindowEnv {Ω : Type*} {n M L : ℕ} (a₀ t : ℕ) (s : Fin M → ℕ)
    (env : Ω → Fin n → Bool) (z : Fin M → Ω) : Fin (M * L) → Bool :=
  fun idx =>
    let p := finProdFinEquiv.symm idx
    let u := p.1
    let j := p.2
    if h : s u ≤ t + j.val ∧ a₀ + (t + j.val - s u) < n then
      env (z u) ⟨a₀ + (t + j.val - s u), h.2⟩
    else
      false

theorem packSubwindowEnv_finProd {Ω : Type*} {n M L : ℕ} (a₀ t : ℕ) (s : Fin M → ℕ)
    (env : Ω → Fin n → Bool) (z : Fin M → Ω) (u : Fin M) (j : Fin L) :
    packSubwindowEnv a₀ t s env z (finProdFinEquiv (u, j)) =
      if h : s u ≤ t + j.val ∧ a₀ + (t + j.val - s u) < n then
        env (z u) ⟨a₀ + (t + j.val - s u), h.2⟩
      else false := by
  unfold packSubwindowEnv
  dsimp only
  simp only [finProdFinEquiv.symm_apply_apply]

/-- Aggregated subwindow environment word `W_sub : Fin L → Bool` on `[t, t + L)` using
`subwindowSelector` and supplement `r_sub : Fin L → Bool`. -/
def subwindowAggWord {Ω : Type*} {n M L : ℕ} (a b a₀ R₀ t : ℕ) (s : Fin M → ℕ)
    (y : Ω → ℕ → ℤ) (env : Ω → Fin n → Bool) (z : Fin M → Ω) (r_sub : Fin L → Bool) :
    Fin L → Bool :=
  let v : Fin M → Fin L → ℤ := fun u j => shiftedMacroError a b a₀ (s u) (y (z u)) (t + j.val)
  aggEnv (subwindowSelector M L R₀ t s v) (packSubwindowEnv a₀ t s env z) r_sub

/-- Macro-window auxiliary word `U_macro : ℕ → Bool` (Audit §4.2), completely independent of the
subwindow length `L` and grid offset `r`. -/
def macroAuxWord {Ω : Type*} {n M m : ℕ} (a b a₀ R₀ : ℕ) (s : Fin M → ℕ)
    (y : Ω → ℕ → ℤ) (env : Ω → Fin n → Bool) (z : Fin M → Ω) (r_full : Fin m → Bool) :
    ℕ → Bool :=
  fun q =>
    if hq : q < m then
      let cands := (univ : Finset (Fin M)).filter (fun u => isMacroUseCand a b a₀ m R₀ s (fun u => y (z u)) u q)
      if hc : cands.Nonempty then
        let u := cands.min' hc
        if h : s u ≤ q ∧ a₀ + (q - s u) < n then
          env (z u) ⟨a₀ + (q - s u), h.2⟩
        else
          false
      else
        r_full ⟨q, hq⟩
    else
      false

private theorem min'_eq_of_eq {α : Type*} [LinearOrder α] {s₁ s₂ : Finset α}
    (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty) (heq : s₁ = s₂) :
    s₁.min' h₁ = s₂.min' h₂ := by
  subst heq; rfl

/-- **Audit §4.2 agreement bound**: For any complete subwindow `[t, t + L)` in `[0, m)`,
`subwindowAggWord` agrees with `macroAuxWord` at all `j < L - R₀`, so their Hamming distance
is at most `R₀`. -/
theorem hammingCount_subwindowAggWord_le {Ω : Type*} {n M m R₀ t L : ℕ}
    (htL : t + L ≤ m) (a b a₀ : ℕ) (s : Fin M → ℕ)
    (y : Ω → ℕ → ℤ) (env : Ω → Fin n → Bool) (z : Fin M → Ω) (r_full : Fin m → Bool) :
    hammingCount
        (subwindowAggWord a b a₀ R₀ t s y env z (sliceWordTotal t L r_full))
        (windowWord (macroAuxWord a b a₀ R₀ s y env z r_full) t L) ≤ R₀ := by
  let v : Fin M → Fin L → ℤ := fun u j => shiftedMacroError a b a₀ (s u) (y (z u)) (t + j.val)
  have hagree (j : Fin L) (hj : j.val + R₀ ≤ L) :
      subwindowAggWord a b a₀ R₀ t s y env z (sliceWordTotal t L r_full) j =
        windowWord (macroAuxWord a b a₀ R₀ s y env z r_full) t L j := by
    have hq : t + j.val < m := by omega
    unfold subwindowAggWord windowWord macroAuxWord aggEnv subwindowSelector
    dsimp only
    rw [dif_pos hq]
    have hc1_eq : (univ.filter fun u : Fin M =>
        isSubwindowUseCand M L R₀ t s (fun u j => shiftedMacroError a b a₀ (s u) (y (z u)) (t + j.val)) u j) =
        (univ.filter fun u : Fin M => isMacroUseCand a b a₀ m R₀ s (fun u => y (z u)) u (t + j.val)) := by
      ext u
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, isSubwindowUseCand, isMacroUseCand]
      constructor
      · rintro ⟨hsu, d, hd, hlt, hne⟩
        refine ⟨hsu, d, hd, by omega, ?_⟩
        rwa [Nat.add_assoc]
      · rintro ⟨hsu, d, hd, _, hne⟩
        refine ⟨hsu, d, hd, by omega, ?_⟩
        rwa [← Nat.add_assoc]
    by_cases h1 : (univ.filter fun u : Fin M =>
        isSubwindowUseCand M L R₀ t s (fun u j => shiftedMacroError a b a₀ (s u) (y (z u)) (t + j.val)) u j).Nonempty
    · have h2 : (univ.filter fun u : Fin M =>
          isMacroUseCand a b a₀ m R₀ s (fun u => y (z u)) u (t + j.val)).Nonempty := hc1_eq ▸ h1
      rw [dif_pos h1, dif_pos h2]
      dsimp only
      rw [packSubwindowEnv_finProd, min'_eq_of_eq h1 h2 hc1_eq]
    · have h2 : ¬ (univ.filter fun u : Fin M =>
          isMacroUseCand a b a₀ m R₀ s (fun u => y (z u)) u (t + j.val)).Nonempty := by
        rwa [← hc1_eq]
      rw [dif_neg h1, dif_neg h2]
      dsimp only [sliceWordTotal]
      rw [dif_pos hq]
  unfold hammingCount
  have hsub : (univ.filter fun j : Fin L =>
      subwindowAggWord a b a₀ R₀ t s y env z (sliceWordTotal t L r_full) j ≠
        windowWord (macroAuxWord a b a₀ R₀ s y env z r_full) t L j) ⊆
      univ.filter (fun j : Fin L => L < j.val + R₀ + 1) := by
    intro j hj
    rw [Finset.mem_filter]
    refine ⟨mem_univ _, ?_⟩
    by_contra hle
    exact (Finset.mem_filter.mp hj).2 (hagree j (by omega))
  refine (card_le_card hsub).trans ?_
  have hinj : Set.InjOn (fun j : Fin L => L - 1 - j.val)
      (↑(univ.filter fun j : Fin L => L < j.val + R₀ + 1) : Set (Fin L)) := by
    intro j₁ _ j₂ _ heq
    dsimp only at heq
    apply Fin.ext
    have h1 := j₁.isLt
    have h2 := j₂.isLt
    omega
  calc
    (univ.filter fun j : Fin L => L < j.val + R₀ + 1).card
        = ((univ.filter fun j : Fin L => L < j.val + R₀ + 1).image
            (fun j : Fin L => L - 1 - j.val)).card := (card_image_of_injOn hinj).symm
    _ ≤ (range R₀).card := card_le_card fun k hk => by
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
      have h := (Finset.mem_filter.mp hj).2
      exact mem_range.mpr (by omega)
    _ = R₀ := card_range R₀

/-! ### Part 2: Complete-subwindow disjointness helpers -/

/-- Complete subwindows at a fixed offset `r` are pairwise disjoint subsets of `range m`. -/
theorem sum_offsetWindowStarts_inner_le (m L r : ℕ) (f : ℕ → ℝ) (hf : ∀ i < m, 0 ≤ f i) :
    (∑ t ∈ offsetWindowStarts m L r, ∑ j ∈ range L, f (t + j)) ≤ ∑ i ∈ range m, f i := by
  let S := (offsetWindowStarts m L r).biUnion (fun t => Ico t (t + L))
  have hdisj : (offsetWindowStarts m L r : Set ℕ).PairwiseDisjoint (fun t => Ico t (t + L)) := by
    intro t₁ ht₁ t₂ ht₂ hne
    change Disjoint (Ico t₁ (t₁ + L)) (Ico t₂ (t₂ + L))
    obtain ⟨q₁, _, rfl⟩ := mem_image.mp ht₁
    obtain ⟨q₂, _, rfl⟩ := mem_image.mp ht₂
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    have h1 := mem_Ico.mp hi₁
    have h2 := mem_Ico.mp hi₂
    have hqne : q₁ ≠ q₂ := fun h => hne (by rw [h])
    rcases lt_or_gt_of_ne hqne with hlt | hlt
    · have : (q₁ + 1) * L ≤ q₂ * L := Nat.mul_le_mul_right L hlt
      rw [Nat.succ_mul] at this
      omega
    · have : (q₂ + 1) * L ≤ q₁ * L := Nat.mul_le_mul_right L hlt
      rw [Nat.succ_mul] at this
      omega
  have hS_sub : S ⊆ range m := by
    intro i hi
    obtain ⟨t, ht, hi'⟩ := mem_biUnion.mp hi
    have htL := offsetWindowStarts_subset t ht
    have hlt := (mem_Ico.mp hi').2
    exact mem_range.mpr (by omega)
  have htrans (t : ℕ) : (∑ j ∈ range L, f (t + j)) = ∑ i ∈ Ico t (t + L), f i := by
    rw [← Nat.Ico_zero_eq_range, sum_window_translate f t, Nat.add_zero]
  simp_rw [htrans]
  rw [← sum_biUnion hdisj]
  exact sum_le_sum_of_subset_of_nonneg hS_sub fun i hi _ => hf i (mem_range.mp hi)

/-- Including the right endpoint of each complete subwindow at offset `r` counts each time in
`range (m + 1)` at most twice. -/
theorem sum_offsetWindowStarts_closed_le (m L r : ℕ) (f : ℕ → ℝ) (hf : ∀ i < m + 1, 0 ≤ f i) :
    (∑ t ∈ offsetWindowStarts m L r, ∑ j ∈ range (L + 1), f (t + j)) ≤
      2 * ∑ i ∈ range (m + 1), f i := by
  have hopen : (∑ t ∈ offsetWindowStarts m L r, ∑ j ∈ range L, f (t + j)) ≤
      ∑ i ∈ range (m + 1), f i :=
    (sum_offsetWindowStarts_inner_le m L r f (fun i hi => hf i (by omega))).trans
      (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ m)) fun i hi _ => hf i (mem_range.mp hi))
  have hend : (∑ t ∈ offsetWindowStarts m L r, f (t + L)) ≤ ∑ i ∈ range (m + 1), f i := by
    let g : ℕ ↪ ℕ := ⟨fun t => t + L, fun _ _ h => Nat.add_right_cancel h⟩
    have hsub : (offsetWindowStarts m L r).map g ⊆ range (m + 1) := by
      intro i hi
      obtain ⟨t, ht, rfl⟩ := mem_map.mp hi
      have htL := offsetWindowStarts_subset t ht
      rw [mem_range]
      change t + L < m + 1
      omega
    calc
      ∑ t ∈ offsetWindowStarts m L r, f (t + L)
          = ∑ i ∈ (offsetWindowStarts m L r).map g, f i := by rw [sum_map]; rfl
      _ ≤ ∑ i ∈ range (m + 1), f i :=
        sum_le_sum_of_subset_of_nonneg hsub fun i hi _ => hf i (mem_range.mp hi)
  have hsplit : (∑ t ∈ offsetWindowStarts m L r, ∑ j ∈ range (L + 1), f (t + j)) =
      (∑ t ∈ offsetWindowStarts m L r, ∑ j ∈ range L, f (t + j)) +
        ∑ t ∈ offsetWindowStarts m L r, f (t + L) := by
    simp_rw [sum_range_succ, sum_add_distrib]
  linarith

/-! ### Part 3: Term 1 bound (`H(V | Y)`, Equation (54)) -/

/-- Helper bridging `Fintype.piFinset` with different `DecidableEq` instances. -/
theorem piFinset_congr_decEq {ι α : Type*} [Fintype ι]
    (d₁ d₂ : DecidableEq ι) (F : ι → Finset α) :
    @Fintype.piFinset ι d₁ _ (fun _ => α) F = @Fintype.piFinset ι d₂ _ (fun _ => α) F := by
  ext z
  simp only [Fintype.mem_piFinset]

/-- Membership in `shiftConfigurations ell M` bounds each coordinate by `ell` (independent of
the `DecidableEq (Fin M)` instance). -/
theorem mem_shiftConfigurations {ell M : ℕ} {s : Fin M → ℕ}
    (hs : s ∈ shiftConfigurations ell M) (u : Fin M) : s u ≤ ell := by
  have h : s ∈ Fintype.piFinset (fun _ : Fin M => range (ell + 1)) := by
    unfold shiftConfigurations at hs
    rwa [piFinset_congr_decEq (ι := Fin M) _ _ _] at hs
  exact Nat.lt_succ_iff.mp (mem_range.mp (Fintype.mem_piFinset.mp h u))

/-- Subwindow Term 1 bound: for a fixed macro fiber `(F_macro, q_macro)`, fixed shifts `s`,
and a complete subwindow `[t, t + L)` in `[0, m)`, averaging `condEntropy P_H Q subErr subY`
over the subwindow past `ℋ` is bounded by the outside-candidate entropy in `[t, t + L)` plus
the candidate-pair overlap cost in `[t, t + L)`. -/
theorem subwindow_term1_le {Ω : Type*} {a b m M t L K : ℕ}
    (ha : 0 < a) (hab : a < b) (hc : a.Coprime b)
    (htL : t + L ≤ m)
    (F_macro : Finset Ω) (q_macro : Ω → ℝ) (x' : Ω → ℝ)
    {y_a0 : ℤ} {α : ℝ} (hα : α ∈ alphaInterval)
    (hq : ∀ w ∈ F_macro, 0 ≤ q_macro w) (hq₁ : ∑ w ∈ F_macro, q_macro w = 1)
    (hx' : ∀ w ∈ F_macro, rounded ((b : ℝ) / a) α (x' w) 0 = y_a0)
    (s : Fin M → ℕ) :
    let β := (b : ℝ) / a
    let y' (w : Ω) := rounded β α (x' w)
    let e' (w : Ω) := error a b (y' w)
    let P := Fintype.piFinset (fun _ : Fin M => F_macro)
    let Q := productMass (fun _ : Fin M => q_macro)
    let X := shiftedCopies ha hab hc hα y_a0 m x' (M := M)
    let subHist (z : Fin M → Ω) (u : Fin M) (j : Fin t) := shiftedDigit (s u) (e' (z u)) j.val
    let subErr (z : Fin M → Ω) (u : Fin M) (j : Fin L) := shiftedDigit (s u) (e' (z u)) (t + j.val)
    let subY (z : Fin M → Ω) (j : Fin (L + 1)) := ∑ u : Fin M, rounded β α (X s z u) (t + j.val)
    let c (i : ℕ) (h : Fin i → ℤ) := historyWidth a b m i F_macro y' h ≤ K
    let J := errorAlphabet (a + b)
    (∑ hv ∈ P.image subHist, condEntropy (P.filter (fun z => subHist z = hv)) Q subErr subY) ≤
      (∑ u : Fin M, ∑ j ∈ range L,
        if s u ≤ t + j then
          outsideConditionalEntropy F_macro q_macro (fun w => e' w (t + j - s u))
            (fun w (k : Fin (t + j - s u)) => e' w k.val) (c (t + j - s u))
        else 0) +
      2 * Real.log J.card *
        (∑ z ∈ P, Q z * ∑ j ∈ range L,
          pairInteraction univ (fun u : Fin M =>
            if s u ≤ t + j ∧ c (t + j - s u) (fun k => e' (z u) k.val) then (1 : ℝ) else 0)) := by
  dsimp only
  let β := (b : ℝ) / a
  let y' (w : Ω) := rounded β α (x' w)
  let e' (w : Ω) := error a b (y' w)
  let P := Fintype.piFinset (fun _ : Fin M => F_macro)
  let Q := productMass (fun _ : Fin M => q_macro)
  let X := shiftedCopies ha hab hc hα y_a0 m x' (M := M)
  let subHist (z : Fin M → Ω) (u : Fin M) (j : Fin t) := shiftedDigit (s u) (e' (z u)) j.val
  let subErr (z : Fin M → Ω) (u : Fin M) (j : Fin L) := shiftedDigit (s u) (e' (z u)) (t + j.val)
  let subY (z : Fin M → Ω) (j : Fin (L + 1)) := ∑ u : Fin M, rounded β α (X s z u) (t + j.val)
  let c (i : ℕ) (h : Fin i → ℤ) := historyWidth a b m i F_macro y' h ≤ K
  let J := errorAlphabet (a + b)
  have hQ (z : Fin M → Ω) (hz : z ∈ P) : 0 ≤ Q z := prodMass_nonneg F_macro q_macro hq hz
  have hJ0 : (0 : ℤ) ∈ J := mem_Icc.mpr ⟨by simp, by positivity⟩
  have heJ (w : Ω) (_ : w ∈ F_macro) (i : ℕ) : e' w i ∈ J := by
    have h := abs_error_le (b := b) ha.ne' (x := x' w) hα i
    have hh : |(e' w i : ℝ)| ≤ (a : ℝ) + b :=
      h.trans (mul_le_of_le_one_left (by positivity) (by norm_num))
    exact mem_Icc.mpr (abs_le.mp (by exact_mod_cast hh))
  have hchain :
      (∑ hv ∈ P.image subHist, condEntropy (P.filter (fun z => subHist z = hv)) Q subErr subY) ≤
        ∑ j ∈ range L,
          condEntropy P Q (fun z u => shiftedDigit (s u) (e' (z u)) (t + j))
            (fun z => ((fun u (k : Fin (t + j)) => shiftedDigit (s u) (e' (z u)) k.val),
              ∑ u : Fin M, shiftedDigit (s u) (e' (z u)) (t + j))) := by
    have hfib : (∑ hv ∈ P.image subHist, condEntropy (P.filter (fun z => subHist z = hv)) Q subErr subY) =
        condEntropy P Q subErr (fun z => (subHist z, subY z)) := by
      rw [← condEntropy_fibers P Q subErr subHist subY]
      refine sum_congr (by ext hv; simp only [mem_image]) fun hv _ => ?_
      congr 1; ext z; simp only [mem_filter]
    rw [hfib]
    have hreenc : condEntropy P Q subErr (fun z => (subHist z, subY z)) =
        condEntropy P Q (fun z (j : Fin L) => fun u => shiftedDigit (s u) (e' (z u)) (t + j.val))
          (fun z => (subHist z, subY z)) :=
      condEntropy_eq_of_same_information P Q _ _ _ _ hQ
        (fun z₁ _ z₂ _ => by
          simp only [funext_iff, subErr]
          exact ⟨fun h j u => h u j, fun h u j => h j u⟩)
        (fun _ _ _ _ => Iff.rfl)
    rw [hreenc, condEntropy_prefix P Q
      (fun z j u => shiftedDigit (s u) (e' (z u)) (t + j)) (fun z => (subHist z, subY z)) hQ L]
    refine sum_le_sum fun j hj => ?_
    have hjL : j < L := mem_range.mp hj
    let g_big (z : Fin M → Ω) :=
      ((subHist z, subY z), fun k : Fin j => fun u : Fin M => shiftedDigit (s u) (e' (z u)) (t + k.val))
    let g_small (z : Fin M → Ω) :=
      ((fun u (k : Fin (t + j)) => shiftedDigit (s u) (e' (z u)) k.val),
        ∑ u : Fin M, shiftedDigit (s u) (e' (z u)) (t + j))
    let proj :
        (((Fin M → Fin t → ℤ) × (Fin (L + 1) → ℤ)) × (Fin j → Fin M → ℤ)) →
        ((Fin M → Fin (t + j) → ℤ) × ℤ) :=
      fun ⟨⟨h_pre, y_sub⟩, h_mid⟩ =>
        (fun u k =>
          if hk : k.val < t then h_pre u ⟨k.val, hk⟩
          else h_mid ⟨k.val - t, by omega⟩ u,
         (a : ℤ) * y_sub ⟨j + 1, by omega⟩ - (b : ℤ) * y_sub ⟨j, by omega⟩)
    have hproj_eq (z : Fin M → Ω) (hz : z ∈ P) : proj (g_big z) = g_small z := by
      apply Prod.ext
      · funext u k
        dsimp only [proj, g_big, g_small, subHist]
        split_ifs with hk
        · rfl
        · congr 1; omega
      · dsimp only [proj, g_big, g_small, subY]
        have hsum_err :
            (a : ℤ) * (∑ u : Fin M, rounded β α (X s z u) (t + (j + 1))) -
              (b : ℤ) * (∑ u : Fin M, rounded β α (X s z u) (t + j)) =
            ∑ u : Fin M, error a b (rounded β α (X s z u)) (t + j) := by
          rw [mul_sum, mul_sum, ← sum_sub_distrib]
          refine sum_congr rfl fun u _ => ?_
          unfold error
          rw [Nat.add_assoc]
        rw [hsum_err]
        refine sum_congr rfl fun u _ => ?_
        have hzu : z u ∈ F_macro := Fintype.mem_piFinset.mp hz u
        have herr := error_shiftedStart (s := s u) (m := m) (j := t + j) ha hab hc hα (hx' (z u) hzu) (by omega)
        simpa only [X, shiftedCopies, shiftedDigit, e', y', β] using herr
    have hcomp := condEntropy_comp_le P Q
      (fun z u => shiftedDigit (s u) (e' (z u)) (t + j)) g_big proj hQ
    have hsame : condEntropy P Q (fun z u => shiftedDigit (s u) (e' (z u)) (t + j)) (proj ∘ g_big) =
        condEntropy P Q (fun z u => shiftedDigit (s u) (e' (z u)) (t + j)) g_small :=
      condEntropy_eq_of_same_information P Q _ _ _ _ hQ (fun _ _ _ _ => Iff.rfl)
        (fun z₁ hz₁ z₂ hz₂ => by simp only [Function.comp_apply, hproj_eq z₁ hz₁, hproj_eq z₂ hz₂])
    rw [hsame] at hcomp
    exact hcomp
  have hstep (j : ℕ) (_ : j ∈ range L) :
      condEntropy P Q (fun z u => shiftedDigit (s u) (e' (z u)) (t + j))
          (fun z => ((fun u (k : Fin (t + j)) => shiftedDigit (s u) (e' (z u)) k.val),
            ∑ u : Fin M, shiftedDigit (s u) (e' (z u)) (t + j))) ≤
        (∑ u : Fin M,
          if s u ≤ t + j then
            outsideConditionalEntropy F_macro q_macro (fun w => e' w (t + j - s u))
              (fun w (k : Fin (t + j - s u)) => e' w k.val) (c (t + j - s u))
          else 0) +
        2 * Real.log J.card *
          (∑ z ∈ P, Q z *
            pairInteraction univ (fun u : Fin M =>
              if s u ≤ t + j ∧ c (t + j - s u) (fun k => e' (z u) k.val) then (1 : ℝ) else 0)) := by
    let d_u (u : Fin M) (w : Ω) := shiftedDigit (s u) (e' w) (t + j)
    let g_u (u : Fin M) (w : Ω) (k : Fin (t + j)) := shiftedDigit (s u) (e' w) k.val
    let v (z : Fin M → Ω) (u : Fin M) := g_u u (z u)
    let d_vec (z : Fin M → Ω) (u : Fin M) := d_u u (z u)
    let d_sum (z : Fin M → Ω) := ∑ u : Fin M, d_vec z u
    let sel_u (u : Fin M) := shiftedCandidate (s u) (t + j) (c (t + j - s u))
    have hdiff_eq :
        condEntropy P Q d_vec (fun z => (v z, d_sum z)) =
          condEntropy P Q d_vec v - condEntropy P Q d_sum v := by
      have hj1 := entropy_joint P Q d_vec (fun z => (v z, d_sum z)) hQ
      have hj2 := entropy_joint P Q d_sum v hQ
      have hj3 := entropy_joint P Q d_vec v hQ
      have hsame_all : entropy P Q (fun z => ((v z, d_sum z), d_vec z)) =
          entropy P Q (fun z => (v z, d_vec z)) :=
        entropy_eq_of_same_information P Q _ _ hQ fun z₁ _ z₂ _ => by
          simp only [Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hv, _⟩, hd⟩; exact ⟨hv, hd⟩
          · rintro ⟨hv, hd⟩; refine ⟨⟨hv, ?_⟩, hd⟩; simp only [d_sum, hd]
      linarith only [hj1, hj2, hj3, hsame_all]
    have hloss := sum_condEntropy_digits_le (fun _ : Fin M => F_macro) (fun _ => q_macro)
      d_u g_u sel_u J hJ0
      (fun u w hw => by unfold d_u shiftedDigit; split_ifs; exacts [hJ0, heJ w hw _])
      (fun _ => hq) (fun _ => hq₁)
    dsimp only at hloss
    have hpi_raw := sum_entropy_history_pi (fun _ : Fin M => F_macro) (fun _ => q_macro)
      g_u (fun u _ => d_u u) (fun _ => hq) (fun _ => hq₁)
    have hP_bridge :
        @Fintype.piFinset (Fin M) (classicalEqIndependent (Fin M)) _ (fun _ => Ω) (fun _ => F_macro) = P :=
      piFinset_congr_decEq _ _ _
    rw [hP_bridge] at hloss hpi_raw
    have hpi : condEntropy P Q d_vec v =
        ∑ u : Fin M, condEntropy F_macro q_macro (d_u u) (g_u u) := by
      unfold condEntropy
      exact hpi_raw
    have hout_eq (u : Fin M) :
        outsideConditionalEntropy F_macro q_macro (d_u u) (g_u u) (sel_u u) =
          if s u ≤ t + j then
            outsideConditionalEntropy F_macro q_macro (fun w => e' w (t + j - s u))
              (fun w (k : Fin (t + j - s u)) => e' w k.val) (c (t + j - s u))
          else 0 := by
      have h := shiftedDigit_outsideCondEntropy F_macro q_macro e' hq (s u) (t + j) (c (t + j - s u))
      split_ifs with hsu
      · rwa [if_neg (not_lt_of_ge hsu)] at h
      · rwa [if_pos (Nat.lt_of_not_ge hsu)] at h
    have hcand_eq (z : Fin M → Ω) :
        (fun u : Fin M => if sel_u u (g_u u (z u)) then (1 : ℝ) else 0) =
        (fun u : Fin M =>
          if s u ≤ t + j ∧ c (t + j - s u) (fun k => e' (z u) k.val) then (1 : ℝ) else 0) := by
      funext u
      have hd := shiftedCandidate_eq (s u) (t + j) (e' (z u)) (c (t + j - s u))
      by_cases hC : s u ≤ t + j ∧ c (t + j - s u) (fun k => e' (z u) k.val)
      · rw [if_pos (hd.mpr hC), if_pos hC]
      · rw [if_neg (fun h => hC (hd.mp h)), if_neg hC]
    simp_rw [hout_eq, hcand_eq] at hloss
    change condEntropy P Q d_vec (fun z => (v z, d_sum z)) ≤ _
    rw [hdiff_eq, hpi]
    exact sub_le_iff_le_add'.mpr (by linarith only [hloss])
  refine hchain.trans ((sum_le_sum hstep).trans_eq ?_)
  rw [sum_add_distrib, ← mul_sum, sum_comm (s := range L) (t := (univ : Finset (Fin M)))]
  congr 1
  rw [sum_comm]
  simp only [mul_sum]
  rfl

/-- **Equation (54)**: Summing Term 1 over all disjoint complete subwindows `t ∈ offsetWindowStarts m L r`
(for any fixed offset `r < L`) and averaging over independent shifts `s`. -/
theorem offset_complete_term1_sum_le (subspace : External.SchlickeweiSubspaceTheorem)
    {a b : ℕ} (ha : 1 < a) (hab : a < b) (hc : a.Coprime b) {ε : ℝ} (hε : 0 < ε) :
    let β := (b : ℝ) / a
    ∃ D_cand : ℝ, 0 ≤ D_cand ∧
      ∀ {m ell M L r : ℕ}, ell ≤ m →
        ∀ {Ω : Type*} (F_macro : Finset Ω) (q_macro x' : Ω → ℝ)
          {y_a0 : ℤ} {α : ℝ} (hα : α ∈ alphaInterval),
          (∀ w ∈ F_macro, 0 ≤ q_macro w) → (∑ w ∈ F_macro, q_macro w = 1) →
          (∀ w ∈ F_macro, rounded β α (x' w) 0 = y_a0) →
          let y' (w : Ω) := rounded β α (x' w)
          let e' (w : Ω) := error a b (y' w)
          let P := Fintype.piFinset (fun _ : Fin M => F_macro)
          let Q := productMass (fun _ : Fin M => q_macro)
          let X := shiftedCopies (zero_lt_one.trans ha) hab hc hα y_a0 m x' (M := M)
          let k_bar := ∑ w ∈ F_macro, q_macro w * (eventCount a b (y' w) 0 m : ℝ)
          meanShifts ell M (fun s =>
            ∑ t ∈ offsetWindowStarts m L r,
              let subHist (z : Fin M → Ω) (u : Fin M) (j : Fin t) := shiftedDigit (s u) (e' (z u)) j.val
              let subErr (z : Fin M → Ω) (u : Fin M) (j : Fin L) := shiftedDigit (s u) (e' (z u)) (t + j.val)
              let subY (z : Fin M → Ω) (j : Fin (L + 1)) := ∑ u : Fin M, rounded β α (X s z u) (t + j.val)
              ∑ hv ∈ P.image subHist, condEntropy (P.filter (fun z => subHist z = hv)) Q subErr subY) ≤
            (M : ℝ) * ε * (k_bar + 1) +
              D_cand * ((M : ℝ) * ((M : ℝ) - 1) * (k_bar + 1) ^ 2 / ((ell : ℝ) + 1)) := by
  dsimp only
  let ha₀ := zero_lt_one.trans ha
  let β := (b : ℝ) / a
  let J := errorAlphabet (a + b)
  have hJ0 : (0 : ℤ) ∈ J := mem_Icc.mpr ⟨by simp, by positivity⟩
  have hlogJ : 0 ≤ Real.log (J.card : ℝ) := Real.log_nonneg (by exact_mod_cast card_pos.mpr ⟨0, hJ0⟩)
  obtain ⟨K, hK⟩ := noncandidate_conditional_entropy_uniform_le subspace ha hab hc ε hε
  let B : ℝ := 2 * ((K : ℝ) + 1)
  let D_cand := Real.log J.card * B ^ 2
  refine ⟨D_cand, mul_nonneg hlogJ (sq_nonneg B),
    fun {m ell M L r} hm {Ω} F_macro q_macro x' {y_a0} {α} hα hq hq₁ hx' => ?_⟩
  let y' (w : Ω) := rounded β α (x' w)
  let e' (w : Ω) := error a b (y' w)
  let P := Fintype.piFinset (fun _ : Fin M => F_macro)
  let Q := productMass (fun _ : Fin M => q_macro)
  let X := shiftedCopies ha₀ hab hc hα y_a0 m x' (M := M)
  let k_bar := ∑ w ∈ F_macro, q_macro w * (eventCount a b (y' w) 0 m : ℝ)
  let c (i : ℕ) (h : Fin i → ℤ) := historyWidth a b m i F_macro y' h ≤ K
  let c₀ (w : Ω) (i : ℕ) := c i (fun k => e' w k.val)
  have hQ (z : Fin M → Ω) (hz : z ∈ P) : 0 ≤ Q z := prodMass_nonneg F_macro q_macro hq hz
  have h0 (w : Ω) (hw : w ∈ F_macro) (w' : Ω) (hw' : w' ∈ F_macro) : y' w 0 = y' w' 0 :=
    (hx' w hw).trans (hx' w' hw').symm
  have heJ (w : Ω) (_ : w ∈ F_macro) (i : ℕ) : e' w i ∈ J := by
    have h := abs_error_le (b := b) ha₀.ne' (x := x' w) hα i
    have hh : |(e' w i : ℝ)| ≤ (a : ℝ) + b :=
      h.trans (mul_le_of_le_one_left (by positivity) (by norm_num))
    exact mem_Icc.mpr (abs_le.mp (by exact_mod_cast hh))
  have hLoc : (∑ i ∈ range m, outsideConditionalEntropy F_macro q_macro (fun w => e' w i)
      (fun w (k : Fin i) => e' w k.val) (c i)) ≤ ε * (k_bar + 1) := by
    have heq (i : ℕ) :
        outsideConditionalEntropy F_macro q_macro (fun w => e' w i)
          (fun w (k : Fin i) => e' w k.val) (c i) =
        noncandidateConditionalEntropy a b K m i F_macro q_macro y' := by
      unfold outsideConditionalEntropy noncandidateConditionalEntropy
      refine sum_congr (by ext h; simp only [mem_image, e']; rfl) fun h _ => ?_
      by_cases hh : historyWidth a b m i F_macro y' h ≤ K
      · simp only [c, if_pos hh, if_neg (not_lt_of_ge hh)]
      · simp only [c, if_neg hh, if_pos (Nat.lt_of_not_ge hh)]
        let E := F_macro.filter (fun w => errorHistory a b (y' w) i = h)
        have ho := entropy_eq_alphabet E q_macro (fun w => e' w i) J
          (fun w hw => heJ w (mem_filter.mp hw).1 i)
        trans entropy E q_macro (fun w => e' w i)
        · congr 1
        · rw [ho]
          congr 1
          funext t'
          unfold outputMass
          exact sum_congr (by ext w; simp only [E, mem_filter, e']) fun _ _ => rfl
    simp_rw [heq]
    exact hK m α hα F_macro q_macro x' hq hq₁ h0
  -- Fixed-shift bound:
  have hfixed (s : Fin M → ℕ) (hs : s ∈ shiftConfigurations ell M) :
      (∑ t ∈ offsetWindowStarts m L r,
        let subHist (z : Fin M → Ω) (u : Fin M) (j : Fin t) := shiftedDigit (s u) (e' (z u)) j.val
        let subErr (z : Fin M → Ω) (u : Fin M) (j : Fin L) := shiftedDigit (s u) (e' (z u)) (t + j.val)
        let subY (z : Fin M → Ω) (j : Fin (L + 1)) := ∑ u : Fin M, rounded β α (X s z u) (t + j.val)
        ∑ hv ∈ P.image subHist, condEntropy (P.filter (fun z => subHist z = hv)) Q subErr subY) ≤
      (M : ℝ) * ε * (k_bar + 1) +
        2 * Real.log J.card *
          (∑ z ∈ P, Q z * ∑ i ∈ range m,
            pairInteraction univ (fun u : Fin M =>
              if s u ≤ i ∧ c₀ (z u) (i - s u) then (1 : ℝ) else 0)) := by
    have hs' (u : Fin M) : s u ≤ ell := mem_shiftConfigurations hs u
    have hpt (t : ℕ) (ht : t ∈ offsetWindowStarts m L r) :=
      subwindow_term1_le (K := K) ha₀ hab hc (offsetWindowStarts_subset t ht)
        F_macro q_macro x' hα hq hq₁ hx' s
    have hsum := sum_le_sum hpt
    rw [sum_add_distrib, ← mul_sum] at hsum
    let g_out (k : ℕ) : ℝ :=
      outsideConditionalEntropy F_macro q_macro (fun w => e' w k)
        (fun w (t' : Fin k) => e' w t'.val) (c k)
    have hg_out_nonneg (k : ℕ) : 0 ≤ g_out k := by
      dsimp only [g_out]
      rw [outsideConditionalEntropy_eq_condEntropy]
      exact condEntropy_nonneg _ _ _ _ hq
    have h1 :
        (∑ t ∈ offsetWindowStarts m L r, ∑ u : Fin M, ∑ j ∈ range L,
          if s u ≤ t + j then g_out (t + j - s u) else 0) ≤ (M : ℝ) * ε * (k_bar + 1) := by
      rw [sum_comm]
      calc
        ∑ u : Fin M, ∑ t ∈ offsetWindowStarts m L r, ∑ j ∈ range L,
            (if s u ≤ t + j then g_out (t + j - s u) else 0)
            ≤ ∑ u : Fin M, ∑ i ∈ range m, (if s u ≤ i then g_out (i - s u) else 0) :=
          sum_le_sum fun u _ => sum_offsetWindowStarts_inner_le m L r
            (fun i => if s u ≤ i then g_out (i - s u) else 0) fun i _ => by
              split_ifs; exacts [hg_out_nonneg _, le_rfl]
        _ ≤ ∑ _u : Fin M, ε * (k_bar + 1) := by
          refine sum_le_sum fun u _ => ?_
          have hsu_m : s u ≤ m := (hs' u).trans hm
          have hshift_eq :
              (∑ i ∈ range m, if s u ≤ i then g_out (i - s u) else 0) =
              ∑ k ∈ range (m - s u), g_out k := by
            rw [← sum_range_add_sum_Ico (fun i => if s u ≤ i then g_out (i - s u) else 0) hsu_m]
            have hpre : ∑ i ∈ range (s u), (if s u ≤ i then g_out (i - s u) else 0) = 0 :=
              sum_eq_zero fun i hi => if_neg (not_le_of_gt (mem_range.mp hi))
            rw [hpre, zero_add]
            refine Finset.sum_bij (fun i _ => i - s u)
              (fun i hi => mem_range.mpr (by have := mem_Ico.mp hi; omega))
              (fun i₁ hi₁ i₂ hi₂ heq => by have := mem_Ico.mp hi₁; have := mem_Ico.mp hi₂; omega)
              (fun k hk => ⟨k + s u, mem_Ico.mpr ⟨by omega, by have := mem_range.mp hk; omega⟩, by omega⟩)
              (fun i hi => by rw [if_pos (mem_Ico.mp hi).1])
          rw [hshift_eq]
          exact (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le m (s u)))
            fun k _ _ => hg_out_nonneg k).trans hLoc
        _ = (M : ℝ) * ε * (k_bar + 1) := by simp [mul_assoc]
    have h2 :
        (∑ t ∈ offsetWindowStarts m L r, ∑ z ∈ P, Q z * ∑ j ∈ range L,
            pairInteraction univ (fun u : Fin M =>
              if s u ≤ t + j ∧ c (t + j - s u) (fun k => e' (z u) k.val) then (1 : ℝ) else 0)) ≤
        ∑ z ∈ P, Q z * ∑ i ∈ range m,
          pairInteraction univ (fun u : Fin M =>
            if s u ≤ i ∧ c₀ (z u) (i - s u) then (1 : ℝ) else 0) := by
      rw [sum_comm]
      refine sum_le_sum fun z hz => ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (hQ z hz)
      exact sum_offsetWindowStarts_inner_le m L r
        (fun i => pairInteraction univ (fun u : Fin M =>
          if s u ≤ i ∧ c₀ (z u) (i - s u) then (1 : ℝ) else 0))
        fun _ _ => pairInteraction_nonneg _ _
    have h2' := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * Real.log (J.card : ℝ))
    exact hsum.trans (add_le_add h1 h2')
  have hmean := meanShifts_le (ell := ell) (M := M) hfixed
  rw [meanShifts_add, meanShifts_const, meanShifts_mul] at hmean
  have hpairs := mean_candidatePairs_le F_macro q_macro c₀ hq hq₁ m ell M
  dsimp only at hpairs
  have hcand_card (w : Ω) (hw : w ∈ F_macro) :
      (((range m).filter (fun i => c₀ w i)).card : ℝ) ≤ B * ((eventCount a b (y' w) 0 m : ℝ) + 1) := by
    have hle := historyCandidate_card_le ha₀ hc m K F_macro y' h0 hw
    have hleR : (((range m).filter (fun i => c₀ w i)).card : ℝ) ≤
        ((2 * (K + 1) * (eventCount a b (y' w) 0 m + 1) : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at hleR
    dsimp only [B]
    linarith
  have hexp_cand :
      (∑ w ∈ F_macro, q_macro w * (((range m).filter (fun i => c₀ w i)).card : ℝ)) ≤
        B * (k_bar + 1) := by
    calc
      ∑ w ∈ F_macro, q_macro w * (((range m).filter (fun i => c₀ w i)).card : ℝ)
          ≤ ∑ w ∈ F_macro, q_macro w * (B * ((eventCount a b (y' w) 0 m : ℝ) + 1)) :=
        sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (hcand_card w hw) (hq w hw)
      _ = B * (k_bar + 1) := by
        simp only [mul_add, mul_one, sum_add_distrib, mul_left_comm (q_macro _) B, ← mul_sum, k_bar]
        rw [← sum_mul, hq₁, one_mul]
  have hsq : (∑ w ∈ F_macro, q_macro w * (((range m).filter (fun i => c₀ w i)).card : ℝ)) ^ 2 ≤
      B ^ 2 * (k_bar + 1) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (sum_nonneg fun w hw => mul_nonneg (hq w hw) (Nat.cast_nonneg _)) hexp_cand 2
  have hMcoef : 0 ≤ (M : ℝ) * ((M : ℝ) - 1) / 2 := by
    cases M with
    | zero => simp
    | succ k => simp only [Nat.cast_succ, add_sub_cancel_right]; positivity
  have hpairs' :
      meanShifts ell M (fun s => ∑ z ∈ P, Q z * ∑ i ∈ range m,
        pairInteraction univ (fun u : Fin M => if s u ≤ i ∧ c₀ (z u) (i - s u) then (1 : ℝ) else 0)) ≤
      (M : ℝ) * ((M : ℝ) - 1) / 2 * (B ^ 2 * (k_bar + 1) ^ 2 / ((ell : ℝ) + 1)) := by
    have hEq_pairs :
        meanShifts ell M (fun s => ∑ z ∈ P, Q z * ∑ i ∈ range m,
          pairInteraction univ (fun u : Fin M => if s u ≤ i ∧ c₀ (z u) (i - s u) then (1 : ℝ) else 0)) =
        meanShifts ell M (fun s =>
          ∑ z ∈ @Fintype.piFinset (Fin M) (shiftInteractionEq (Fin M)) _ (fun _ => Ω) (fun _ => F_macro),
            Q z * ∑ i ∈ range m, pairInteraction univ (fun u : Fin M =>
              @ite ℝ (s u ≤ i ∧ c₀ (z u) (i - s u)) (Classical.propDecidable _) 1 0)) := by
      unfold meanShifts
      congr 1
      refine sum_congr rfl fun s _ => sum_congr (piFinset_congr_decEq _ _ _) fun z _ => ?_
      congr 1
      refine sum_congr rfl fun i _ => ?_
      congr 1
      funext u
      by_cases hC : s u ≤ i ∧ c₀ (z u) (i - s u) <;> simp [hC]
    rw [hEq_pairs]
    refine hpairs.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity)) hMcoef)
    refine le_trans (le_of_eq ?_) hsq
    congr 1
    refine sum_congr rfl fun w _ => ?_
    congr 2
    exact congrArg Finset.card (by ext i; simp only [mem_filter])
  have hmul := mul_le_mul_of_nonneg_left hpairs' (by positivity : 0 ≤ 2 * Real.log (J.card : ℝ))
  have halg : 2 * Real.log J.card * ((M : ℝ) * ((M : ℝ) - 1) / 2 * (B ^ 2 * (k_bar + 1) ^ 2 / ((ell : ℝ) + 1))) =
      D_cand * ((M : ℝ) * ((M : ℝ) - 1) * (k_bar + 1) ^ 2 / ((ell : ℝ) + 1)) := by
    dsimp only [D_cand]; ring
  exact hmean.trans (add_le_add le_rfl (hmul.trans_eq halg))

end
end RationalSelfSimilarMeasures.RoundedOrbit
