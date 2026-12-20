import RationalSelfSimilarMeasures.OrbitCellEntropy
import RationalSelfSimilarMeasures.IntegerEntropyCode
import RationalSelfSimilarMeasures.OrbitShiftInteraction

/-! Entropy of a superposition with its shifts fixed, as used in (18)–(19). -/

open Finset
open scoped NNReal Classical

namespace RationalSelfSimilarMeasures.RoundedOrbit

noncomputable section

/-- The number of retained residuals close to a rounding boundary. -/
def boundaryCount (β α η x : ℝ) (m : ℕ) : ℕ :=
  ((range (m + 1)).filter fun j => nearBoundary α η (residual β α x j)).card

/-- The interaction of the residuals of the retained trajectories. -/
def residualInteraction {ι : Type*} (I : Finset ι) (β α : ℝ) (x : ι → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ range (m + 1), pairInteraction I (fun i => residual β α (x i) j)

/-- The word obtained by rounding the sum and subtracting the sum of the
rounded words, one coordinate at a time. -/
def roundingDifference {ι : Type*} (I : Finset ι) (β α : ℝ) (x : ι → ℝ) (j : ℕ) : ℤ :=
  rounded β α (∑ i ∈ I, x i) j - ∑ i ∈ I, rounded β α (x i) j

theorem roundingDifference_eq_round_residual {ι : Type*} (I : Finset ι) (β α : ℝ)
    (x : ι → ℝ) (j : ℕ) :
    roundingDifference I β α x j = ⌊(∑ i ∈ I, residual β α (x i) j) + α⌋ := by
  have h : β ^ j * (∑ i ∈ I, x i) + α =
      ((∑ i ∈ I, residual β α (x i) j) + α) + (↑(∑ i ∈ I, rounded β α (x i) j) : ℝ) := by
    simp only [residual, mul_sum, Int.cast_sum, sum_sub_distrib]
    ring
  unfold roundingDifference
  conv_lhs => arg 1; unfold rounded; rw [h, Int.floor_add_intCast]
  exact add_sub_cancel_right _ _

/-- Pointwise bound on the absolute sum of all rounding differences. -/
theorem sum_abs_roundingDifference_le {ι : Type*} (I : Finset ι) (β : ℝ)
    {α η : ℝ} (x : ι → ℝ) (m : ℕ)
    (hα : 1 / 3 ≤ α ∧ α ≤ 2 / 3) (hη : 0 < η) (hη' : η ≤ 1 / 3) :
    (∑ j : Fin (m + 1), |(roundingDifference I β α x j : ℝ)|) ≤
      (∑ i ∈ I, (boundaryCount β α η (x i) m : ℝ)) + (8 / η) * residualInteraction I β α x m := by
  simp_rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => |(roundingDifference I β α x j : ℝ)|) (m + 1)]
  have hcount :
      (∑ j ∈ range (m + 1), ((I.filter (fun i => nearBoundary α η (residual β α (x i) j))).card : ℝ)) =
        ∑ i ∈ I, (boundaryCount β α η (x i) m : ℝ) := by
    simp only [boundaryCount, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact sum_comm
  calc
    _ ≤ ∑ j ∈ range (m + 1), (((I.filter
        (fun i => nearBoundary α η (residual β α (x i) j))).card : ℝ) +
        8 * pairInteraction I (fun i => residual β α (x i) j) / η) :=
      sum_le_sum fun j _ => by
        rw [roundingDifference_eq_round_residual]
        exact abs_round_sum_le I _ hα hη hη' (fun i _ => residual_bounds β α (x i) j)
    _ = _ := by
      rw [sum_add_distrib, hcount]
      simp only [residualInteraction, mul_sum, div_mul_eq_mul_div]

/-- Equation (18) before averaging over shifts. This holds for arbitrary
joint finite laws of the starts of the trajectories. -/
theorem roundingDifference_entropy_le {Ω ι : Type*} (F : Finset Ω) (p : Ω → ℝ)
    (I : Finset ι) (x : Ω → ι → ℝ) (m : ℕ) (β : ℝ)
    {α η ν : ℝ} (hα : 1 / 3 ≤ α ∧ α ≤ 2 / 3) (hη : 0 < η) (hη' : η ≤ 1 / 3) (hν : 1 ≤ ν)
    (hp : ∀ w ∈ F, 0 ≤ p w) (hp₁ : ∑ w ∈ F, p w = 1) :
    FiniteInformation.entropy F p (fun w (j : Fin (m + 1)) => roundingDifference I β α (x w) j) ≤
      ν * (∑ w ∈ F, p w * ∑ i ∈ I, (boundaryCount β α η (x w i) m : ℝ)) +
      (8 * ν / η) * (∑ w ∈ F, p w * residualInteraction I β α (x w) m) +
      4 * ((m : ℝ) + 1) * Real.exp (-ν) := by
  refine (FiniteInformation.entropy_integer_word_le F p _ hp hp₁ hν).trans ?_
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  have h := mul_le_mul_of_nonneg_left (sum_le_sum (s := F) fun w hw =>
    mul_le_mul_of_nonneg_left (sum_abs_roundingDifference_le I β (x w) m hα hη hη') (hp w hw))
      (zero_le_one.trans hν)
  simp only [mul_add, sum_add_distrib] at h
  simp_rw [mul_left_comm (p _) (8 / η), ← mul_sum] at h
  have hh : ν * (8 / η) = 8 * ν / η := by ring
  rw [← mul_assoc, hh] at h
  linarith only [h]

private theorem periodic_residual {G : ℝ → ℝ} (hG : Potential G) (β α x : ℝ) (j : ℕ) :
    G (residual β α x j) = G (β ^ j * x) := by
  simpa only [residual, mul_one, Int.cast_neg, sub_eq_add_neg] using
    hG.periodic.int_mul (-rounded β α x j) (β ^ j * x)

/-- The potential paid by the rounded sum is bounded by the individual
potentials and the interaction of the residuals. -/
theorem potentialSum_superposition_le {ι : Type*} (I : Finset ι) (β α : ℝ) (x : ι → ℝ)
    (m : ℕ) {G : ℝ → ℝ} (hG : Potential G) {K : ℝ≥0} (hK : LipschitzWith K (deriv G)) :
    potentialSum β G m (∑ i ∈ I, x i) ≤
      (∑ i ∈ I, potentialSum β G m (x i)) + (K : ℝ) * residualInteraction I β α x m := by
  have h (j : ℕ) :
      G (β ^ j * ∑ i ∈ I, x i) =
        G (∑ i ∈ I, residual β α (x i) j) := by
    have he : β ^ j * ∑ i ∈ I, x i =
        (∑ i ∈ I, residual β α (x i) j) + ↑(∑ i ∈ I, rounded β α (x i) j) := by
      simp only [residual, mul_sum, Int.cast_sum, sum_sub_distrib, sub_add_cancel]
    rw [he]
    simpa only [mul_one] using
      hG.periodic.int_mul (∑ i ∈ I, rounded β α (x i) j) (∑ i ∈ I, residual β α (x i) j)
  have hplus : (∑ j ∈ range m, pairInteraction I (fun i => residual β α (x i) j)) ≤
      residualInteraction I β α x m := by
    rw [residualInteraction, sum_range_succ]
    exact le_add_of_nonneg_right (pairInteraction_nonneg I _)
  calc
    _ ≤ ∑ j ∈ range m, ((∑ i ∈ I, G (β ^ j * x i)) +
        (K : ℝ) * pairInteraction I (fun i => residual β α (x i) j)) := by
      apply sum_le_sum
      intro j _
      rw [h j]
      simpa only [periodic_residual hG] using
        (potential_sum_le I (fun i => residual β α (x i) j) hG hK)
    _ ≤ _ := by
      simp only [potentialSum, residualInteraction, sum_add_distrib, ← mul_sum]
      rw [sum_comm (s := range m) (t := I)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hplus K.coe_nonneg)

/-- Fixed-shift upper estimate for the entropy of the superposed integer
trajectories. The span bound follows from the common initial rounded
integer when each trajectory is a CRT shift. -/
theorem sum_rounded_entropy_le_of_growth {β : ℝ} (hβ : 1 < β) {G : ℝ → ℝ}
    (hG : Potential G) (growth : SinglePotentialGrowth β G) {L K : ℝ≥0}
    (hL : LipschitzWith L G) (hK : LipschitzWith K (deriv G)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ {Ω ι : Type} (F : Finset Ω) (p : Ω → ℝ) (I : Finset ι)
      (x : Ω → ι → ℝ) (M : ℕ) (v : ℝ) {α η ν : ℝ},
      (1 / 3 ≤ α ∧ α ≤ 2 / 3) → (0 < η) → (η ≤ 1 / 3) → (1 ≤ ν) →
      (∀ w ∈ F, 0 ≤ p w) → (∑ w ∈ F, p w = 1) →
      (∀ w ∈ F, (∑ i ∈ I, x w i) ∈ Set.Icc v (v + M)) →
      FiniteInformation.entropy F p (fun w (j : Fin (m + 1)) => ∑ i ∈ I, rounded β α (x w i) j) ≤
        (∑ w ∈ F, p w * ∑ i ∈ I, potentialSum β G m (x w i)) +
        ν * (∑ w ∈ F, p w * ∑ i ∈ I, (boundaryCount β α η (x w i) m : ℝ)) +
        ((K : ℝ) + 8 * ν / η) * (∑ w ∈ F, p w * residualInteraction I β α (x w) m) +
        4 * ((m : ℝ) + 1) * Real.exp (-ν) + (L : ℝ) / (β - 1) + δ * m +
        Real.log ((M : ℝ) + 2) + Real.log ((m : ℝ) + 2) := by
  obtain ⟨m₀, h⟩ := rounded_orbit_entropy_le_of_growth hβ hG growth hL δ hδ
  refine ⟨m₀, fun m hm Ω ι F p I x M v α η ν hα hη hη' hν hp hp₁ hx => ?_⟩
  let W (w : Ω) := ∑ i ∈ I, x w i
  let Y (w : Ω) (j : Fin (m + 1)) := ∑ i ∈ I, rounded β α (x w i) j
  let Z (w : Ω) (j : Fin (m + 1)) := rounded β α (W w) j
  let d (w : Ω) (j : Fin (m + 1)) := roundingDifference I β α (x w) j
  have hYZ (w : Ω) (j : Fin (m + 1)) : Y w j = Z w j - d w j := by
    dsimp [Y, Z, d, W, roundingDifference]
    omega
  have hY := FiniteInformation.entropy_le_of_determines F p Y (fun w => (Z w, d w)) hp
    (fun w _ w' _ he => by
      funext j
      rw [hYZ, hYZ, (Prod.mk.inj he).1, (Prod.mk.inj he).2])
  have hJ := FiniteInformation.entropy_joint_le F p d Z hp
  have hZ := h m hm M v α F p W hp hp₁ hx
  have hd := roundingDifference_entropy_le F p I x m β hα hη hη' hν hp hp₁
  have hP := sum_le_sum (s := F) fun w hw => mul_le_mul_of_nonneg_left
    (potentialSum_superposition_le I β α (x w) m hG hK) (hp w hw)
  simp only [mul_add, sum_add_distrib] at hP
  simp_rw [mul_left_comm (p _) (K : ℝ), ← mul_sum] at hP
  change FiniteInformation.entropy F p Z ≤ _ at hZ
  change FiniteInformation.entropy F p d ≤ _ at hd
  change (∑ w ∈ F, p w * potentialSum β G m (W w)) ≤ _ at hP
  change FiniteInformation.entropy F p Y ≤ _
  linarith only [hY, hJ, hZ, hd, hP]

/-- The unshifted cost controls the retained shifted potential up to the
uniform geometric padding cost. -/
theorem potentialSum_shiftedStart_le {a b : ℕ} (ha : 0 < a) (hab : a < b) (hc : a.Coprime b)
    {α x : ℝ} (hα : 1 / 3 ≤ α ∧ α ≤ 2 / 3) {y₀ : ℤ} {m s : ℕ}
    (hx : rounded ((b : ℝ) / a) α x 0 = y₀)
    {G : ℝ → ℝ} (hG : Potential G) {L : ℝ≥0} (hL : LipschitzWith L G) :
    let β := (b : ℝ) / a
    potentialSum β G m (shiftedStart β α x (shiftOrigin ha hab hc hα y₀ m s) s) ≤
      potentialSum β G m x + (L : ℝ) * ((2 / 3 : ℝ) / (1 - β⁻¹)) := by
  dsimp only
  let β := (b : ℝ) / a
  let X := shiftedStart β α x (shiftOrigin ha hab hc hα y₀ m s) s
  have hβ : 1 < β := (one_lt_div (by exact_mod_cast ha)).mpr (by exact_mod_cast hab)
  have hg (u : ℝ) : G u ≤ (L : ℝ) * |u| := by
    simpa only [Real.dist_eq, hG.at_zero, sub_zero, abs_of_nonneg (hG.nonneg u)] using hL.dist_le_mul u 0
  calc
    _ = ∑ j ∈ range m, G (extendedResidual β α x ((j : ℤ) - s)) := by
      unfold potentialSum
      refine sum_congr rfl fun j hj => ?_
      rw [← periodic_residual hG _ α X j, residual_shiftedStart ha hab hc hα hx (mem_range.mp hj).le]
    _ ≤ (∑ j ∈ range s, G (extendedResidual β α x (-((j + 1 : ℕ) : ℤ)))) +
        ∑ j ∈ range m, G (residual β α x j) :=
      sum_extendedResidual_clip_le G hG.nonneg le_rfl m
    _ ≤ _ := by
      have hp := sum_le_sum (s := range s) fun j _ => hg (extendedResidual β α x (-((j + 1 : ℕ) : ℤ)))
      rw [← mul_sum] at hp
      simp only [periodic_residual hG, potentialSum]
      rw [add_comm]
      exact add_le_add le_rfl (hp.trans (mul_le_mul_of_nonneg_left
        (sum_abs_extendedResidual_past_le hβ hα s) L.coe_nonneg))

/-- Clipping a shift cannot add a boundary hit if the backwards padding
stays outside the boundary layer. -/
theorem boundaryCount_shiftedStart_le {a b : ℕ} (ha : 0 < a) (hab : a < b) (hc : a.Coprime b)
    {α η x : ℝ} (hα : 1 / 3 ≤ α ∧ α ≤ 2 / 3) {y₀ : ℤ} {m s : ℕ}
    (hx : rounded ((b : ℝ) / a) α x 0 = y₀)
    (hη : η < (1 - ((b : ℝ) / a)⁻¹) / 3) :
    let β := (b : ℝ) / a
    boundaryCount β α η (shiftedStart β α x (shiftOrigin ha hab hc hα y₀ m s) s) m ≤
      boundaryCount β α η x m := by
  dsimp only
  let β := (b : ℝ) / a
  let X := shiftedStart β α x (shiftOrigin ha hab hc hα y₀ m s) s
  let f (t : ℝ) : ℝ := if nearBoundary α η t then 1 else 0
  have hf (t : ℝ) : 0 ≤ f t := by unfold f; split <;> norm_num
  have hβ : 1 < β := (one_lt_div (by exact_mod_cast ha)).mpr (by exact_mod_cast hab)
  have hcount (x' : ℝ) : (boundaryCount β α η x' m : ℝ) = ∑ j ∈ range (m + 1), f (residual β α x' j) := by
    simp only [boundaryCount, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, f]
  have hpad : (∑ j ∈ range s, f (extendedResidual β α x (-((j + 1 : ℕ) : ℤ)))) = 0 :=
    sum_eq_zero fun j _ => if_neg (not_nearBoundary_extendedResidual_past hβ hα hη j)
  have h := sum_extendedResidual_clip_le (β := β) (α := α) (x := x) f hf (s := s) le_rfl (m + 1)
  rw [hpad, zero_add] at h
  suffices hreal : (boundaryCount β α η X m : ℝ) ≤ (boundaryCount β α η x m : ℝ) by exact_mod_cast hreal
  rw [hcount, hcount]
  refine (le_of_eq (sum_congr rfl fun j hj => ?_)).trans h
  rw [residual_shiftedStart ha hab hc hα hx (by have := mem_range.mp hj; omega)]

end
end RationalSelfSimilarMeasures.RoundedOrbit
