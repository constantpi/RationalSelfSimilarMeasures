import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.IdentDistrib
import Mathlib.Algebra.Order.Group.MinMax

/-! The cancellation of the density-log difference in
[Strict necessity and the noninteger boundary](../PROOF.md#strict-necessity-and-the-noninteger-boundary). -/

open Filter Topology MeasureTheory ProbabilityTheory

namespace RationalSelfSimilarMeasures

private def clipped (n : ℕ) (x : ℝ) : ℝ := max (min x n) (-(n : ℝ))

private theorem measurable_clipped (n : ℕ) : Measurable (clipped n) :=
  (measurable_id.min measurable_const).max measurable_const

private theorem clipped_abs_le (n : ℕ) (x : ℝ) : |clipped n x| ≤ n := by
  unfold clipped
  exact abs_le.mpr ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩

private theorem clipped_abs_sub_le (n : ℕ) (x y : ℝ) :
    |clipped n x - clipped n y| ≤ |x - y| := by
  unfold clipped
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  simpa only [sub_self, abs_zero, max_eq_left (abs_nonneg (x-y))]
    using abs_min_sub_min_le_max x n y n

private theorem eventually_clipped_eq (x : ℝ) : ∀ᶠ n : ℕ in atTop, clipped n x = x := by
  obtain ⟨N, hN⟩ := exists_nat_gt |x|
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨hl, hu⟩ := abs_le.mp (hN.le.trans (Nat.cast_le.mpr hn))
  unfold clipped
  rw [min_eq_left hu, max_eq_left hl]

/-- If two real random variables have the same law and their difference is
integrable, its expectation is zero. The two variables may individually be
nonintegrable. This is the truncation step for `log f(X') - log f(X)`. -/
theorem integral_sub_eq_zero_of_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f g : Ω → ℝ}
    (h : IdentDistrib f g μ μ) (hd : Integrable (fun ω => f ω - g ω) μ) :
    ∫ ω, (f ω - g ω) ∂μ = 0 := by
  let F (n : ℕ) (ω : Ω) := clipped n (f ω) - clipped n (g ω)
  have hmf n := ((measurable_clipped n).comp_aemeasurable h.aemeasurable_fst).aestronglyMeasurable
  have hmg n := ((measurable_clipped n).comp_aemeasurable h.aemeasurable_snd).aestronglyMeasurable
  have hlimit : Tendsto (fun n => ∫ ω, F n ω ∂μ) atTop
      (𝓝 (∫ ω, (f ω - g ω) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun ω => ‖f ω - g ω‖)
      (fun n => (hmf n).sub (hmg n)) hd.norm
    · intro n
      exact ae_of_all μ fun ω => by
        simpa only [Pi.sub_apply, Function.comp_apply, Real.norm_eq_abs] using
          clipped_abs_sub_le n (f ω) (g ω)
    · refine ae_of_all _ fun ω => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_clipped_eq (f ω), eventually_clipped_eq (g ω)] with n hf hg
      simp [hf, hg]
  have hzero (n : ℕ) : (∫ ω, F n ω ∂μ) = 0 := by
    have hf := Integrable.of_bound (hmf n) (n : ℝ)
      (ae_of_all μ fun ω => by
        simpa only [Function.comp_apply, Real.norm_eq_abs] using clipped_abs_le n (f ω))
    have hg := Integrable.of_bound (hmg n) (n : ℝ)
      (ae_of_all μ fun ω => by
        simpa only [Function.comp_apply, Real.norm_eq_abs] using clipped_abs_le n (g ω))
    rw [show (∫ ω, F n ω ∂μ) = (∫ ω, clipped n (f ω) ∂μ) -
        (∫ ω, clipped n (g ω) ∂μ) from integral_sub hf hg]
    exact sub_eq_zero.mpr (h.comp (measurable_clipped n)).integral_eq
  simp only [hzero] at hlimit
  exact tendsto_nhds_unique hlimit tendsto_const_nhds

end RationalSelfSimilarMeasures
