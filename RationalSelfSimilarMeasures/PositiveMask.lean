import RationalSelfSimilarMeasures.Targets
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The mask regularization and comparison of products in §§8.1 and 8.3. -/

namespace RationalSelfSimilarMeasures

noncomputable section

/-- Mix a real Fourier factor with a positive constant. -/
def positiveMask (δ u : ℝ) : ℝ := (1 - δ) * u + δ

theorem positiveMask_pos {δ u : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hu : 0 ≤ u) :
    0 < positiveMask δ u :=
  add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hδ.2.le) hu) hδ.1

theorem positiveMask_le_one {δ u : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hu : u ≤ 1) :
    positiveMask δ u ≤ 1 := by
  unfold positiveMask
  simpa only [mul_one, sub_add_cancel] using
    add_le_add_left (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hδ.2.le)) δ

/-- Weighted AM–GM in the form that allows recovery of the original factors. -/
theorem le_positiveMask_rpow {δ u : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hu : 0 ≤ u) :
    u ≤ positiveMask δ u ^ (1 / (1 - δ)) := by
  have hw : 0 < 1 - δ := sub_pos.mpr hδ.2
  have h := Real.geom_mean_le_arith_mean2_weighted hw.le hδ.1.le
    hu (zero_le_one : (0 : ℝ) ≤ 1) (sub_add_cancel 1 δ)
  simp only [Real.one_rpow, mul_one] at h
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg hu _) h (one_div_nonneg.mpr hw.le)
  rw [← Real.rpow_mul hu, mul_one_div_cancel hw.ne', Real.rpow_one] at hr
  exact hr

/-- Replacing every unregularized factor by its masked bound gives the
strengthened exponent of §8.3, including the case when an original factor is zero. -/
theorem prod_le_exp_maskCost {δ β : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (u : ℝ → ℝ)
    (hu : ∀ x, 0 ≤ u x) (n : ℕ) (x : ℝ) :
    (∏ j : Fin n, u (β ^ j.val * x)) ≤
      Real.exp (-(1 / (1 - δ)) * orbitCost β
        (fun _ t => -Real.log (positiveMask δ (u t))) (fun _ : Fin n => false) x) := by
  unfold orbitCost
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod (fun j _ => hu _) fun j _ => ?_
  rw [show -(1 / (1 - δ)) * -Real.log (positiveMask δ (u (β ^ j.val * x))) =
      Real.log (positiveMask δ (u (β ^ j.val * x))) * (1 / (1 - δ)) by ring,
    ← Real.rpow_def_of_pos (positiveMask_pos hδ (hu _))]
  exact le_positiveMask_rpow hδ (hu _)

end
end RationalSelfSimilarMeasures
