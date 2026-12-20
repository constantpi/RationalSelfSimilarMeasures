import RationalSelfSimilarMeasures.OrbitSuperposition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Instances.Real.Lemmas

/-! Smooth potential estimates and the cost of rounding a superposition. -/

open Finset
open scoped NNReal Classical

namespace RationalSelfSimilarMeasures.RoundedOrbit

noncomputable section

/-- The sum of absolute pair products over the unordered pairs of copies. -/
def pairInteraction {ι : Type*} (I : Finset ι) (z : ι → ℝ) : ℝ :=
  ((∑ i ∈ I, |z i|) ^ 2 - ∑ i ∈ I, |z i| ^ 2) / 2

theorem pairInteraction_eq_half_sum {ι : Type*} [DecidableEq ι] (I : Finset ι) (z : ι → ℝ) :
    pairInteraction I z = (∑ i ∈ I, ∑ j ∈ I.erase i, |z i| * |z j|) / 2 := by
  have h (i : ι) (hi : i ∈ I) :
      |z i| * (∑ j ∈ I, |z j|) = |z i| ^ 2 + ∑ j ∈ I.erase i, |z i| * |z j| := by
    rw [mul_sum, ← sum_erase_add _ _ hi, add_comm, pow_two]
  unfold pairInteraction
  rw [pow_two, sum_mul, sum_congr rfl h, sum_add_distrib, add_sub_cancel_left]

theorem pairInteraction_nonneg {ι : Type*} (I : Finset ι) (z : ι → ℝ) :
    0 ≤ pairInteraction I z := by
  classical
  rw [pairInteraction_eq_half_sum]
  positivity

private theorem periodic_deriv {G : ℝ → ℝ} (h : Function.Periodic G 1) :
    Function.Periodic (deriv G) 1 := by
  intro x
  rw [← deriv_comp_add_const, show (fun y => G (y + 1)) = G from funext h]

private theorem bounded_derivative {G : ℝ → ℝ} (hper : Function.Periodic G 1)
    (hC : Continuous (deriv G)) : ∃ K : ℝ≥0, ∀ x, ‖deriv G x‖₊ ≤ K := by
  obtain ⟨C, h⟩ := (periodic_deriv hper).isBounded_of_continuous one_ne_zero hC |>.exists_norm_le
  refine ⟨⟨C, (norm_nonneg _).trans (h _ ⟨0, rfl⟩)⟩, fun x => ?_⟩
  exact h _ ⟨x, rfl⟩

/-- Periodic C² potentials and their first derivatives are globally Lipschitz. -/
theorem potential_lipschitz {G : ℝ → ℝ} (h : Potential G) :
    ∃ L K : ℝ≥0, LipschitzWith L G ∧ LipschitzWith K (deriv G) := by
  have h₁ := h.smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hd2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) G := by norm_num; exact h.smooth
  have h₂ := hd2.deriv'
  obtain ⟨L, hL⟩ := bounded_derivative h.periodic h₁.continuous_deriv_one
  obtain ⟨K, hK⟩ := bounded_derivative (periodic_deriv h.periodic) h₂.continuous_deriv_one
  exact ⟨L, K, lipschitzWith_of_nnnorm_deriv_le (h₁.differentiable (by norm_num)) hL,
    lipschitzWith_of_nnnorm_deriv_le (h₂.differentiable (by norm_num)) hK⟩

private theorem potential_deriv_zero {G : ℝ → ℝ} (h : Potential G) : deriv G 0 = 0 := by
  have hm : IsLocalMin G 0 := Filter.Eventually.of_forall (fun t => by rw [h.at_zero]; exact h.nonneg t)
  exact hm.deriv_eq_zero

theorem potential_le_quadratic {G : ℝ → ℝ} (h : Potential G)
    {K : ℝ≥0} (hK : LipschitzWith K (deriv G)) (x : ℝ) :
    G x ≤ (K : ℝ) * |x| ^ 2 := by
  let L : ℝ≥0 := K * ‖x‖₊
  have hl : LipschitzOnWith L G (Set.uIcc 0 x) := by
    apply Convex.lipschitzOnWith_of_nnnorm_deriv_le
      (fun z _ => (h.smooth.differentiable (by norm_num)) z) _ (convex_uIcc _ _)
    intro z hz
    have hh := hK.dist_le_mul z 0
    rw [Real.dist_eq, potential_deriv_zero h, sub_zero, dist_zero_right] at hh
    have hz' : |z| ≤ |x| := by
      rcases le_total 0 x with hx | hx
      · rw [Set.uIcc_of_le hx] at hz
        simpa [abs_of_nonneg hz.1, abs_of_nonneg hx] using hz.2
      · rw [Set.uIcc_of_ge hx] at hz
        rw [abs_of_nonpos hz.2, abs_of_nonpos hx]
        linarith [hz.1]
    exact hh.trans (mul_le_mul_of_nonneg_left hz' K.coe_nonneg)
  have hbound := hl.dist_le_mul x (Set.right_mem_uIcc (a := 0) (b := x)) 0 Set.left_mem_uIcc
  rw [Real.dist_eq, h.at_zero, sub_zero, abs_of_nonneg (h.nonneg x), dist_zero_right,
    Real.norm_eq_abs] at hbound
  simpa only [L, NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs, pow_two, mul_assoc] using hbound

private theorem potential_add_le {G : ℝ → ℝ} (h : Potential G)
    {K : ℝ≥0} (hK : LipschitzWith K (deriv G)) (x y : ℝ) :
    G (x + y) ≤ G x + G y + (K : ℝ) * (|x| * |y|) := by
  let f (t : ℝ) := G (t + y) - G t
  let L : ℝ≥0 := K * ‖y‖₊
  have hdg := h.smooth.differentiable (by norm_num)
  have hd : Differentiable ℝ f := (hdg.comp (differentiable_id.add_const y)).sub hdg
  have hf (t : ℝ) : deriv f t = deriv G (t + y) - deriv G t := by
    have hs : DifferentiableAt ℝ (fun t : ℝ => G (t + y)) t :=
      (hdg.comp (differentiable_id.add_const y)) t
    exact (deriv_sub hs (hdg t)).trans (by rw [deriv_comp_add_const])
  have hL : LipschitzWith L f := by
    apply lipschitzWith_of_nnnorm_deriv_le hd
    intro t
    have hh := hK.dist_le_mul (t + y) t
    rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left] at hh
    exact_mod_cast (show ‖deriv f t‖ ≤ (L : ℝ) from by
      simpa only [hf, Real.norm_eq_abs, L, NNReal.coe_mul, coe_nnnorm] using hh)
  have hh := hL.dist_le_mul x 0
  rw [Real.dist_eq, dist_zero_right, Real.norm_eq_abs] at hh
  dsimp only [f, L, NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs] at hh
  simp only [zero_add] at hh
  rw [h.at_zero, sub_zero] at hh
  have h := (abs_le.mp hh).2
  linarith only [h, show (K : ℝ) * |y| * |x| = (K : ℝ) * (|x| * |y|) by ring]

/-- The defect of additivity on a superposition is controlled by the sum
of its absolute pair products. -/
theorem potential_sum_le {ι : Type*} (I : Finset ι) (z : ι → ℝ) {G : ℝ → ℝ}
    (h : Potential G) {K : ℝ≥0} (hK : LipschitzWith K (deriv G)) :
    G (∑ i ∈ I, z i) ≤ ∑ i ∈ I, G (z i) + (K : ℝ) * pairInteraction I z := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [h.at_zero, pairInteraction]
  | @insert i I hi ih =>
    simp only [sum_insert hi]
    have hp : pairInteraction (insert i I) z = pairInteraction I z + |z i| * ∑ j ∈ I, |z j| := by
      unfold pairInteraction
      simp only [sum_insert hi]
      ring
    rw [hp]
    have ht := potential_add_le h hK (z i) (∑ j ∈ I, z j)
    have ha := mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs z I) (abs_nonneg (z i))
    have hka := mul_le_mul_of_nonneg_left ha K.coe_nonneg
    linarith only [ih, ht, hka]

/-- A residual in the allowed interval is counted if it is within `η` of
either rounding boundary. -/
def nearBoundary (α η z : ℝ) : Prop := z ≤ -α + η ∨ 1 - α - η ≤ z

/-- Pointwise bound for the carry introduced by rounding the sum of
residuals rather than rounding the copies individually. -/
theorem abs_round_sum_le {ι : Type*} (I : Finset ι) (z : ι → ℝ) {α η : ℝ}
    (hα : 1 / 3 ≤ α ∧ α ≤ 2 / 3) (hη : 0 < η) (hη' : η ≤ 1 / 3)
    (hz : ∀ i ∈ I, -α ≤ z i ∧ z i < 1 - α) :
    |(⌊(∑ i ∈ I, z i) + α⌋ : ℝ)| ≤
      ((I.filter (fun i => nearBoundary α η (z i))).card : ℝ) + 8 * pairInteraction I z / η := by
  classical
  let T := (I.filter (fun i => nearBoundary α η (z i))).card
  let R := ∑ i ∈ I, |z i|
  let u := ∑ i ∈ I, z i
  have hR : |u| ≤ R := abs_sum_le_sum_abs _ _
  have hP := pairInteraction_nonneg I z
  have herr_pos : 0 ≤ 8 * pairInteraction I z / η := by positivity
  change |(⌊u + α⌋ : ℝ)| ≤ (T : ℝ) + _
  by_cases hI : I.Nonempty
  · obtain ⟨i, hi, hmax⟩ := exists_max_image I (fun j => |z j|) hI
    let S := ∑ j ∈ I.erase i, |z j|
    have hsplit : S + |z i| = R := sum_erase_add _ _ hi
    have hrem : |u - z i| ≤ S := by
      have hsum := sum_erase_add I z hi
      change (∑ j ∈ I.erase i, z j) + z i = u at hsum
      rw [← hsum, add_sub_cancel_right]
      exact abs_sum_le_sum_abs _ _
    by_cases hS : S < η
    · have hl := (abs_le.mp hrem).1
      have hr := (abs_le.mp hrem).2
      by_cases hb : nearBoundary α η (z i)
      · have hT : (1 : ℝ) ≤ T := by
          exact_mod_cast card_pos.mpr (show (I.filter (fun i => nearBoundary α η (z i))).Nonempty from
            ⟨i, mem_filter.mpr ⟨hi, hb⟩⟩)
        have hlow : (-1 : ℤ) ≤ ⌊u + α⌋ := Int.le_floor.mpr (by norm_num; linarith [(hz i hi).1])
        have hupp : ⌊u + α⌋ < (2 : ℤ) := Int.floor_lt.mpr (by norm_num; linarith [(hz i hi).2])
        have hbnd : |(⌊u + α⌋ : ℝ)| ≤ 1 := by
          apply abs_le.mpr
          exact ⟨by exact_mod_cast hlow, by exact_mod_cast (show ⌊u + α⌋ ≤ (1 : ℤ) by omega)⟩
        exact hbnd.trans (by linarith)
      · unfold nearBoundary at hb
        push Not at hb
        have hf : ⌊u + α⌋ = (0 : ℤ) := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
        rw [hf, Int.cast_zero, abs_zero]
        positivity
    · have hsq : (∑ j ∈ I, |z j| ^ 2) ≤ |z i| * R := by
        rw [mul_sum]
        exact sum_le_sum fun j hj => by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right (hmax j hj) (abs_nonneg _)
      have hprod : R * η ≤ 2 * pairInteraction I z := by
        change R * η ≤ 2 * ((R ^ 2 - ∑ j ∈ I, |z j| ^ 2) / 2)
        nlinarith only [hsq, congrArg (R * ·) hsplit, mul_le_mul_of_nonneg_left (le_of_not_gt hS)
          (show 0 ≤ R by positivity)]
      have hf : |(⌊u + α⌋ : ℝ)| ≤ 4 * R := by
        by_cases hz0 : ⌊u + α⌋ = 0
        · simp [hz0]; positivity
        have hl : (1 / 3 : ℝ) ≤ R := by
          by_contra! hn
          have h := abs_lt.mp (hR.trans_lt hn)
          exact hz0 (Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith [hα.1, hα.2]))
        have hfloor := Int.floor_le (u + α)
        have hfloor' := Int.lt_floor_add_one (u + α)
        obtain ⟨hlu, hru⟩ := abs_le.mp hR
        exact abs_le.mpr ⟨by linarith [hα.1], by linarith [hα.2]⟩
      have hc : 4 * R ≤ 8 * pairInteraction I z / η :=
        (le_div_iff₀ hη).mpr (by linarith only [show 4 * (R * η) ≤ 4 * (2 * pairInteraction I z) from
          mul_le_mul_of_nonneg_left hprod (by norm_num)])
      exact hf.trans (hc.trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  · have hempty := not_nonempty_iff_eq_empty.mp hI
    have hzero : ⌊α⌋ = (0 : ℤ) := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith [hα.1, hα.2])
    simp [hempty, u, T, pairInteraction, hzero]

end
end RationalSelfSimilarMeasures.RoundedOrbit
