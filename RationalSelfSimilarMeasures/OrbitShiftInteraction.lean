import RationalSelfSimilarMeasures.ShiftedOverlap

/-! The shift average for padded residuals, equation (17). -/

open Finset
open scoped Classical

namespace RationalSelfSimilarMeasures.RoundedOrbit

noncomputable section

private def pastTime : ℕ ↪ ℤ :=
  ⟨fun i => -((i + 1 : ℕ) : ℤ), by intro i j h; dsimp at h; omega⟩

private def futureTime : ℕ ↪ ℤ :=
  ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩

/-- The portion of the padded orbit that can be observed under shifts up to `ell`. -/
def retainedTimes (ell m : ℕ) : Finset ℤ := Finset.Icc (-(ell : ℤ)) m

private theorem retainedTimes_eq (ell m : ℕ) :
    retainedTimes ell m = (range ell).map pastTime ∪ (range (m + 1)).map futureTime := by
  ext i
  simp only [retainedTimes, mem_Icc, mem_union, mem_map, mem_range]
  change (-(ell : ℤ) ≤ i ∧ i ≤ (m : ℤ)) ↔
    (∃ j : ℕ, j < ell ∧ -((j + 1 : ℕ) : ℤ) = i) ∨
      (∃ j : ℕ, j < m + 1 ∧ (j : ℤ) = i)
  constructor
  · intro hi
    by_cases hh : i < 0
    · exact Or.inl ⟨(-i - 1).toNat, by omega, by omega⟩
    · exact Or.inr ⟨i.toNat, by omega, by omega⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> omega

/-- The finite backwards part of a padded orbit has uniformly bounded
absolute residual mass. -/
theorem sum_abs_extendedResidual_past_le {β α x : ℝ} (hβ : 1 < β)
    (hα : 1 / 3 ≤ α ∧ α ≤ 2 / 3) (ell : ℕ) :
    (∑ i ∈ range ell, |extendedResidual β α x (-((i + 1 : ℕ) : ℤ))|) ≤
      (2 / 3 : ℝ) / (1 - β⁻¹) := by
  have hβ₀ : 0 < β := zero_lt_one.trans hβ
  have hq : 0 ≤ β⁻¹ := (inv_pos.mpr hβ₀).le
  have hq₁ : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  have hf (i : ℕ) :
      |extendedResidual β α x (-((i + 1 : ℕ) : ℤ))| ≤ β⁻¹ ^ i * (2 / 3 : ℝ) := by
    rw [extendedResidual, if_pos (by omega), zpow_neg, zpow_natCast, ← inv_pow, abs_mul,
      abs_of_nonneg (pow_nonneg hq _), pow_succ]
    exact mul_le_mul (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hq₁.le (pow_nonneg hq i)) (abs_residual_le hα 0)
        (abs_nonneg _) (pow_nonneg hq i)
  refine (sum_le_sum fun i _ => hf i).trans ?_
  rw [← sum_mul, show (2 / 3 : ℝ) / (1 - β⁻¹) = (1 - β⁻¹)⁻¹ * (2 / 3) from div_eq_inv_mul ..]
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  rw [← tsum_geometric_of_lt_one hq hq₁]
  exact (summable_geometric_of_lt_one hq hq₁).sum_le_tsum _ (fun i _ => pow_nonneg hq i)

/-- Equation (13) with a finite backward geometric extension, uniformly in
both the prefix length and the maximum shift. -/
theorem sum_abs_extendedResidual_le {a b : ℕ} (ha : 0 < a) (hab : a < b)
    {α x : ℝ} (hα : 1 / 3 ≤ α ∧ α ≤ 2 / 3) (ell m : ℕ) :
    let β := (b : ℝ) / a
    let C := ((2 / 3 : ℝ) * (a + b) / ((b : ℝ) - a)) + (2 / 3 : ℝ) / (1 - β⁻¹)
    (∑ i ∈ retainedTimes ell m, |extendedResidual β α x i|) ≤
      C * ((eventCount a b (rounded β α x) 0 m : ℝ) + 1) := by
  dsimp only
  let β := (b : ℝ) / a
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have hβ : 1 < β := (one_lt_div haR).mpr (by exact_mod_cast hab)
  have hd : Disjoint ((range ell).map pastTime) ((range (m + 1)).map futureTime) := by
    rw [disjoint_left]
    intro i hp hf
    obtain ⟨v, _, hv⟩ := mem_map.mp hp
    obtain ⟨w, _, hw⟩ := mem_map.mp hf
    change -((v + 1 : ℕ) : ℤ) = i at hv
    change (w : ℤ) = i at hw
    omega
  rw [retainedTimes_eq, sum_union hd, sum_map, sum_map]
  have hp := sum_abs_extendedResidual_past_le (x := x) hβ hα ell
  have hf := sum_abs_residual_le (x := x) ha hab hα m
  change (∑ i ∈ range ell, |extendedResidual β α x (-((i + 1 : ℕ) : ℤ))|) +
    (∑ i ∈ range (m + 1), |extendedResidual β α x (i : ℤ)|) ≤ _
  simp_rw [extendedResidual_nat]
  change (∑ i ∈ range ell, |extendedResidual β α x (-((i + 1 : ℕ) : ℤ))|) +
    (∑ i ∈ range (m + 1), |residual β α x i|) ≤ _
  have hq : 0 ≤ (2 / 3 : ℝ) / (1 - β⁻¹) := by
    have := inv_lt_one_of_one_lt₀ hβ
    positivity
  have hk : (0 : ℝ) ≤ (eventCount a b (rounded β α x) 0 m : ℝ) := Nat.cast_nonneg _
  change (∑ i ∈ range (m + 1), |residual β α x i|) ≤ _ at hf
  have h := mul_nonneg hq hk
  change _ ≤ (((2 / 3 : ℝ) * (a + b) / ((b : ℝ) - a)) + (2 / 3 : ℝ) / (1 - β⁻¹)) *
    ((eventCount a b (rounded β α x) 0 m : ℝ) + 1)
  linarith only [hp, hf, h]

local instance (priority := high) orbitInteractionEq (M : ℕ) : DecidableEq (Fin M) := shiftInteractionEq (Fin M)

/-- Equation (17) for any number of independent copies of a finite law. -/
theorem shifted_residual_interaction_le {a b : ℕ} (ha : 0 < a) (hab : a < b)
    {α : ℝ} (hα : 1 / 3 ≤ α ∧ α ≤ 2 / 3) {Ω : Type*}
    (F : Finset Ω) (p : Ω → ℝ) (x : Ω → ℝ) (hp : ∀ w ∈ F, 0 ≤ p w)
    (hp₁ : ∑ w ∈ F, p w = 1) (m ell M : ℕ) :
    let β := (b : ℝ) / a
    let C := ((2 / 3 : ℝ) * (a + b) / ((b : ℝ) - a)) + (2 / 3 : ℝ) / (1 - β⁻¹)
    let k := ∑ w ∈ F, p w * (eventCount a b (rounded β α (x w)) 0 m : ℝ)
    let S := F ×ˢ range (ell + 1)
    let q := shiftSampleMass p ell
    (∑ z ∈ Fintype.piFinset (fun _ : Fin M => S), FiniteInformation.productMass (fun _ => q) z *
      ∑ j ∈ range (m + 1), pairInteraction univ (fun i =>
        extendedResidual β α (x (z i).1) ((j : ℤ) - (z i).2))) ≤
      (M : ℝ) * ((M : ℝ) - 1) / 2 * (C ^ 2 * (k + 1) ^ 2 / ((ell : ℝ) + 1)) := by
  classical
  dsimp only
  let β := (b : ℝ) / a
  let I := retainedTimes ell m
  let D := (range (m + 1)).map futureTime
  let A (w : Ω) (i : ℤ) := |extendedResidual β α (x w) i|
  let C := ((2 / 3 : ℝ) * (a + b) / ((b : ℝ) - a)) + (2 / 3 : ℝ) / (1 - β⁻¹)
  let k := ∑ w ∈ F, p w * (eventCount a b (rounded β α (x w)) 0 m : ℝ)
  let S := F ×ˢ range (ell + 1)
  let q := shiftSampleMass p ell
  let P := Fintype.piFinset (fun _ : Fin M => S)
  let Q : (Fin M → Ω × ℕ) → ℝ := FiniteInformation.productMass (fun _ => q)
  have h := sampled_shift_interaction_le (ι := Fin M) F p hp hp₁ D I A
      (fun _ _ _ _ => abs_nonneg _) ell
  simp only [Fintype.card_fin] at h
  have heq (z : Fin M → Ω × ℕ) (hz : z ∈ P) :
      (∑ j ∈ D, pairInteraction univ (fun i => shiftedWeight I (A (z i).1) (z i).2 j)) =
        ∑ j ∈ range (m + 1), pairInteraction univ (fun i =>
          extendedResidual β α (x (z i).1) ((j : ℤ) - (z i).2)) := by
    rw [show D = (range (m + 1)).map futureTime from rfl, sum_map]
    apply sum_congr rfl
    intro j hj
    have hi (i : Fin M) : (j : ℤ) - (z i).2 ∈ I := by
      have hs := mem_range.mp (mem_product.mp (Fintype.mem_piFinset.mp hz i)).2
      have hj' := mem_range.mp hj
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    unfold pairInteraction
    simp only [shiftedWeight, show ∀ i, futureTime j - (z i).2 ∈ I from hi, if_true, A, abs_abs]
    rfl
  have hA : (∑ w ∈ F, p w * ∑ j ∈ I, A w j) ≤ C * (k + 1) := by
    calc
      _ ≤ ∑ w ∈ F, p w * (C * (↑(eventCount a b (rounded β α (x w)) 0 m) + 1)) :=
        sum_le_sum fun w hw => mul_le_mul_of_nonneg_left
          (sum_abs_extendedResidual_le ha hab hα ell m) (hp w hw)
      _ = _ := by
        simp only [mul_left_comm (p _), ← mul_sum, mul_add, mul_one, sum_add_distrib, k]
        rw [← sum_mul, hp₁, one_mul]
  have hs : (∑ w ∈ F, p w * ∑ j ∈ I, A w j) ^ 2 ≤ C ^ 2 * (k + 1) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (sum_nonneg fun w hw => mul_nonneg (hp w hw)
      (sum_nonneg fun _ _ => abs_nonneg _)) hA _
  have hcoef : 0 ≤ (M : ℝ) * ((M : ℝ) - 1) / 2 := by
    cases M with
    | zero => simp
    | succ n => simp only [Nat.cast_succ, add_sub_cancel_right]; positivity
  change (∑ z ∈ P, Q z * ∑ j ∈ range (m + 1), pairInteraction univ
    (fun i => extendedResidual β α (x (z i).1) ((j : ℤ) - (z i).2))) ≤ _
  rw [← sum_congr rfl (fun z hz => congrArg (Q z * ·) (heq z hz))]
  exact h.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs (by positivity)) hcoef)

/-- A shift retains a subset of the original times and the finite backwards
extension. It cannot increase the sum of a nonnegative cost on that union. -/
theorem sum_extendedResidual_clip_le {β α x : ℝ} (f : ℝ → ℝ) (hf : ∀ t, 0 ≤ f t)
    {ell s : ℕ} (hs : s ≤ ell) (n : ℕ) :
    (∑ j ∈ range n, f (extendedResidual β α x ((j : ℤ) - s))) ≤
      (∑ j ∈ range ell, f (extendedResidual β α x (-((j + 1 : ℕ) : ℤ)))) +
        ∑ j ∈ range n, f (residual β α x j) := by
  let shift : ℕ ↪ ℤ := ⟨fun j => (j : ℤ) - s, by intro i j h; dsimp at h; omega⟩
  let B := (range ell).map pastTime
  let A := (range n).map futureTime
  have hsub : (range n).map shift ⊆ B ∪ A := by
    intro t ht
    obtain ⟨j, hj, rfl⟩ := mem_map.mp ht
    have hj' := mem_range.mp hj
    by_cases hjs : j < s
    · exact mem_union_left _ (mem_map.mpr ⟨s - j - 1, mem_range.mpr (by omega),
        show -((s - j - 1 + 1 : ℕ) : ℤ) = (j : ℤ) - s by omega⟩)
    · exact mem_union_right _ (mem_map.mpr ⟨j - s, mem_range.mpr (by omega),
        show ((j - s : ℕ) : ℤ) = (j : ℤ) - s by omega⟩)
  have hd : Disjoint B A := by
    rw [disjoint_left]
    intro i hp ha
    obtain ⟨v, _, hv⟩ := mem_map.mp hp
    obtain ⟨w, _, hw⟩ := mem_map.mp ha
    change -((v + 1 : ℕ) : ℤ) = i at hv
    change (w : ℤ) = i at hw
    omega
  have h := sum_le_sum_of_subset_of_nonneg hsub
    (f := fun t => f (extendedResidual β α x t)) (fun _ _ _ => hf _)
  rw [sum_union hd] at h
  simp only [B, A, sum_map] at h
  change (∑ j ∈ range n, f (extendedResidual β α x ((j : ℤ) - s))) ≤
      (∑ j ∈ range ell, f (extendedResidual β α x (-((j + 1 : ℕ) : ℤ)))) +
        ∑ j ∈ range n, f (extendedResidual β α x (j : ℤ)) at h
  simpa only [extendedResidual_nat] using h

/-- All backwards residuals stay a uniform positive distance away from
either rounding boundary. -/
theorem not_nearBoundary_extendedResidual_past {β α η x : ℝ} (hβ : 1 < β)
    (hα : 1 / 3 ≤ α ∧ α ≤ 2 / 3) (hη : η < (1 - β⁻¹) / 3) (j : ℕ) :
    ¬ nearBoundary α η (extendedResidual β α x (-((j + 1 : ℕ) : ℤ))) := by
  have hq := inv_pos.mpr (zero_lt_one.trans hβ)
  have hq₁ : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  have hdim : β⁻¹ ^ (j + 1) ≤ β⁻¹ := by
    rw [pow_succ]
    exact mul_le_of_le_one_left hq.le (pow_le_one₀ hq.le hq₁.le)
  have h₁ := residual_bounds β α x 0
  have h₂ : -(β⁻¹ * α) ≤ β⁻¹ ^ (j + 1) * residual β α x 0 := by
    have hmul := mul_le_mul_of_nonneg_left h₁.1 (pow_nonneg hq.le (j + 1))
    nlinarith only [hmul, mul_le_mul_of_nonneg_right hdim (show 0 ≤ α by linarith [hα.1])]
  have h₃ : β⁻¹ ^ (j + 1) * residual β α x 0 ≤ β⁻¹ * (1 - α) :=
    (mul_le_mul_of_nonneg_left h₁.2.le (pow_nonneg hq.le _)).trans
      (mul_le_mul_of_nonneg_right hdim (by linarith [hα.2]))
  have hfour := mul_le_mul_of_nonneg_left hα.1 (sub_nonneg.mpr hq₁.le)
  have hfive := mul_le_mul_of_nonneg_left (show 1 / 3 ≤ 1 - α by linarith [hα.2])
    (sub_nonneg.mpr hq₁.le)
  rw [extendedResidual, if_pos (by omega), zpow_neg, zpow_natCast, ← inv_pow]
  intro hv
  rcases hv with hv | hv <;> linarith only [hv, h₂, h₃, hfour, hfive, hη]

end
end RationalSelfSimilarMeasures.RoundedOrbit
