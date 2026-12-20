import RationalSelfSimilarMeasures.OrbitSuperpositionEntropy

/-! Equations (18) and (19) with the average taken over independent shifts. -/

open Finset
open scoped NNReal Classical

namespace RationalSelfSimilarMeasures.RoundedOrbit

noncomputable section

local instance (priority := high) orbitShiftEq (M : ℕ) : DecidableEq (Fin M) := shiftInteractionEq (Fin M)

/-- The finite collection of independently chosen shift configurations. -/
def shiftConfigurations (ell M : ℕ) : Finset (Fin M → ℕ) :=
  Fintype.piFinset (fun _ => range (ell + 1))

/-- Uniform average over the vector of shifts, taken after computing the
quantity for fixed shifts. -/
def meanShifts (ell M : ℕ) (f : (Fin M → ℕ) → ℝ) : ℝ :=
  (∑ s ∈ shiftConfigurations ell M, f s) / ((ell : ℝ) + 1) ^ M

theorem meanShifts_le {ell M : ℕ} {f g : (Fin M → ℕ) → ℝ}
    (h : ∀ s ∈ shiftConfigurations ell M, f s ≤ g s) : meanShifts ell M f ≤ meanShifts ell M g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

theorem meanShifts_add (ell M : ℕ) (f g : (Fin M → ℕ) → ℝ) :
    meanShifts ell M (fun s => f s + g s) = meanShifts ell M f + meanShifts ell M g := by
  simp only [meanShifts, sum_add_distrib, add_div]

theorem meanShifts_const (ell M : ℕ) (c : ℝ) : meanShifts ell M (fun _ => c) = c := by
  simp only [meanShifts, shiftConfigurations, sum_const, Fintype.card_piFinset, card_range,
    prod_const, Fintype.card_fin, card_univ, nsmul_eq_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  exact mul_div_cancel_left₀ _ (by positivity)

theorem meanShifts_mul (ell M : ℕ) (c : ℝ) (f : (Fin M → ℕ) → ℝ) :
    meanShifts ell M (fun s => c * f s) = c * meanShifts ell M f := by
  simp only [meanShifts, ← mul_sum, mul_div_assoc']

/-- Starting points obtained by applying a fixed CRT shift to each sample. -/
def shiftedCopies {Ω : Type*} {a b : ℕ} (ha : 0 < a) (hab : a < b) (hc : a.Coprime b)
    {α : ℝ} (hα : 1 / 3 ≤ α ∧ α ≤ 2 / 3) (y₀ : ℤ) (m : ℕ)
    (x : Ω → ℝ) {M : ℕ} (s : Fin M → ℕ) (w : Fin M → Ω) (i : Fin M) : ℝ :=
  shiftedStart ((b : ℝ) / a) α (x (w i)) (shiftOrigin ha hab hc hα y₀ m (s i)) (s i)

private theorem sum_weighted_copies {Ω : Type*} (F : Finset Ω) (p : Ω → ℝ)
    (hp₁ : ∑ w ∈ F, p w = 1) (M : ℕ) (f : Ω → ℝ) :
    (∑ w ∈ Fintype.piFinset (fun _ : Fin M => F),
      FiniteInformation.productMass (fun _ => p) w * ∑ i, f (w i)) =
        M * ∑ w ∈ F, p w * f w := by
  simp only [mul_sum]
  rw [sum_comm]
  simp only [FiniteInformation.sum_productMass_mul_coordinate, hp₁, prod_const_one, mul_one,
    sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  exact mul_sum ..

/-- Equation (19). The growth assumption is used uniformly over the
center of the enclosing interval, which depends on the shift vector. -/
theorem shifted_sum_entropy_le_of_growth {a b : ℕ} (ha : 0 < a) (hab : a < b) (hc : a.Coprime b)
    {G : ℝ → ℝ} (hG : Potential G) (growth : SinglePotentialGrowth ((b : ℝ) / a) G)
    {L K : ℝ≥0} (hL : LipschitzWith L G) (hK : LipschitzWith K (deriv G)) {δ : ℝ} (hδ : 0 < δ) :
    let β := (b : ℝ) / a
    let C := ((2 / 3 : ℝ) * (a + b) / ((b : ℝ) - a)) + (2 / 3 : ℝ) / (1 - β⁻¹)
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (ell M : ℕ) {Ω : Type} (F : Finset Ω) (p x : Ω → ℝ)
      {y₀ : ℤ} {α η ν : ℝ} (hα : 1 / 3 ≤ α ∧ α ≤ 2 / 3),
      (0 < η) → (η ≤ 1 / 3) → (η < (1 - β⁻¹) / 3) → (1 ≤ ν) →
      (∀ w ∈ F, 0 ≤ p w) → (∑ w ∈ F, p w = 1) →
      (∀ w ∈ F, rounded β α (x w) 0 = y₀) →
      let P := Fintype.piFinset (fun _ : Fin M => F)
      let Q := FiniteInformation.productMass (fun _ : Fin M => p)
      let X := shiftedCopies ha hab hc hα y₀ m x (M := M)
      let k := ∑ w ∈ F, p w * (eventCount a b (rounded β α (x w)) 0 m : ℝ)
      meanShifts ell M (fun s => FiniteInformation.entropy P Q
        (fun w (j : Fin (m + 1)) => ∑ i, rounded β α (X s w i) j)) ≤
        M * (∑ w ∈ F, p w * potentialSum β G m (x w)) +
        M * ((L : ℝ) * ((2 / 3 : ℝ) / (1 - β⁻¹))) +
        ν * (M * ∑ w ∈ F, p w * (boundaryCount β α η (x w) m : ℝ)) +
        ((K : ℝ) + 8 * ν / η) * ((M : ℝ) * ((M : ℝ) - 1) / 2 *
          (C ^ 2 * (k + 1) ^ 2 / ((ell : ℝ) + 1))) +
        4 * ((m : ℝ) + 1) * Real.exp (-ν) + (L : ℝ) / (β - 1) + δ * m +
        Real.log ((M : ℝ) + 2) + Real.log ((m : ℝ) + 2) := by
  dsimp only
  let β := (b : ℝ) / a
  have hβ : 1 < β := (one_lt_div (by exact_mod_cast ha)).mpr (by exact_mod_cast hab)
  obtain ⟨m₀, hU⟩ := sum_rounded_entropy_le_of_growth hβ hG growth hL hK hδ
  refine ⟨m₀, fun m hm ell M Ω F p x y₀ α η ν hα hη hη' hgap hν hp hp₁ hx => ?_⟩
  let P := Fintype.piFinset (fun _ : Fin M => F)
  let Q := FiniteInformation.productMass (fun _ : Fin M => p)
  let X := shiftedCopies ha hab hc hα y₀ m x (M := M)
  let k := ∑ w ∈ F, p w * (eventCount a b (rounded β α (x w)) 0 m : ℝ)
  let C := ((2 / 3 : ℝ) * (a + b) / ((b : ℝ) - a)) + (2 / 3 : ℝ) / (1 - β⁻¹)
  let H (s : Fin M → ℕ) := FiniteInformation.entropy P Q
        (fun w (j : Fin (m + 1)) => ∑ i, rounded β α (X s w i) j)
  let V (s : Fin M → ℕ) := ∑ w ∈ P, Q w * residualInteraction univ β α (X s w) m
  let R := (M : ℝ) * ((M : ℝ) - 1) / 2 * (C ^ 2 * (k + 1) ^ 2 / ((ell : ℝ) + 1))
  let A := M * (∑ w ∈ F, p w * potentialSum β G m (x w))
  let D := M * ((L : ℝ) * ((2 / 3 : ℝ) / (1 - β⁻¹)))
  let B := M * ∑ w ∈ F, p w * (boundaryCount β α η (x w) m : ℝ)
  let A₀ := 4 * ((m : ℝ) + 1) * Real.exp (-ν) + (L : ℝ) / (β - 1) + δ * m +
    Real.log ((M : ℝ) + 2) + Real.log ((m : ℝ) + 2)
  have hQ : ∀ w ∈ P, 0 ≤ Q w :=
    fun _ hw => FiniteInformation.productMass_nonneg _ _ (fun _ => hp) hw
  have hQ₁ : ∑ w ∈ P, Q w = 1 := by
    simp only [P, Q, FiniteInformation.sum_productMass, hp₁, prod_const_one]
  have hfixed (s : Fin M → ℕ) : H s ≤ A + D + ν * B + ((K : ℝ) + 8 * ν / η) * V s + A₀ := by
    let lo := ∑ i : Fin M, ((shiftOrigin ha hab hc hα y₀ m (s i) : ℝ) - α) / β ^ s i
    have hspan (w : Fin M → Ω) (_ : w ∈ P) : (∑ i, X s w i) ∈ Set.Icc lo (lo + M) := by
      simpa only [card_univ, Fintype.card_fin, lo, X, shiftedCopies, β] using
        sum_shiftedStart_mem_Icc univ hβ.le s
          (fun i => shiftOrigin ha hab hc hα y₀ m (s i)) (fun i => x (w i))
    have hh := hU m hm P Q univ (X s) M lo hα hη hη' hν hQ hQ₁ hspan
    have hA : (∑ w ∈ P, Q w * ∑ i, potentialSum β G m (X s w i)) ≤ A + D := by
      refine (sum_le_sum fun w hw => mul_le_mul_of_nonneg_left
        (sum_le_sum fun i _ => potentialSum_shiftedStart_le (s := s i) ha hab hc hα
          (hx _ (Fintype.mem_piFinset.mp hw i)) hG hL) (hQ w hw)).trans_eq ?_
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, mul_add]
      rw [← sum_mul, hQ₁, one_mul]
      exact congrArg (· + D) (sum_weighted_copies F p hp₁ M (fun t => potentialSum β G m (x t)))
    have hB : (∑ w ∈ P, Q w * ∑ i, (boundaryCount β α η (X s w i) m : ℝ)) ≤ B := by
      refine (sum_le_sum fun w hw => mul_le_mul_of_nonneg_left
        (sum_le_sum fun i _ => ?_) (hQ w hw)).trans_eq (sum_weighted_copies F p hp₁ M _)
      exact_mod_cast boundaryCount_shiftedStart_le (s := s i) ha hab hc hα
        (hx _ (Fintype.mem_piFinset.mp hw i)) hgap
    have hv := mul_le_mul_of_nonneg_left hB (zero_le_one.trans hν)
    change H s ≤ _ at hh
    change (∑ w ∈ P, Q w * ∑ i, potentialSum β G m (X s w i)) ≤ A + D at hA
    dsimp only [A₀]
    linarith only [hh, hA, hv]
  have hV : meanShifts ell M V ≤ R := by
    have hh := shifted_residual_interaction_le ha hab hα F p x hp hp₁ m ell M
    dsimp only at hh
    let f (w : Fin M → Ω) (s : Fin M → ℕ) :=
      ∑ j ∈ range (m + 1), pairInteraction univ (fun i => extendedResidual β α (x (w i)) ((j : ℤ) - s i))
    have hfe (s : Fin M → ℕ) : V s = ∑ w ∈ P, Q w * f w s := by
      apply sum_congr rfl
      intro w hw
      congr 1
      unfold residualInteraction f
      apply sum_congr rfl
      intro j hj
      congr 1
      funext i
      exact residual_shiftedStart ha hab hc hα (hx _ (Fintype.mem_piFinset.mp hw i))
        (Nat.lt_succ_iff.mp (mem_range.mp hj))
    unfold meanShifts
    simp_rw [hfe]
    change (∑ s ∈ shiftConfigurations ell M, ∑ w ∈ P, Q w * f w s) / ((ell : ℝ) + 1) ^ M ≤ R
    have hsplit := sum_shiftProduct_eq F p ell M f
    change _ = (∑ s ∈ shiftConfigurations ell M, ∑ w ∈ P, Q w * f w s) / ((ell : ℝ) + 1) ^ M at hsplit
    rw [← hsplit]
    exact hh
  have hsum := meanShifts_le (ell := ell) (M := M) (fun s _ => hfixed s)
  simp only [meanShifts_add, meanShifts_const, meanShifts_mul] at hsum
  have hVr := mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ (K : ℝ) + 8 * ν / η)
  change meanShifts ell M H ≤ _
  dsimp only [A, D, B, R, A₀] at *
  linarith only [hsum, hVr]

end
end RationalSelfSimilarMeasures.RoundedOrbit
