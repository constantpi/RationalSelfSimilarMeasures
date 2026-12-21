import RationalSelfSimilarMeasures.ExternalResults
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The Fourier criterion for square-integrable densities of finite real measures. -/

open MeasureTheory
open scoped FourierTransform SchwartzMap ENNReal

namespace RationalSelfSimilarMeasures

noncomputable section

private def measureFourier (μ : Measure ℝ) (t : ℝ) : ℂ :=
  charFun μ (-(2 * Real.pi) * t)

private theorem measureFourier_memLp (μ : Measure ℝ) [IsFiniteMeasure μ]
    (h : MemLp (charFun μ) 2 volume) : MemLp (measureFourier μ) 2 volume := by
  have hc : -(2 * Real.pi) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  have hm : Measurable (measureFourier μ) := measurable_charFun.comp (by fun_prop)
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  exact (integrable_comp_mul_left_iff (fun t => ‖charFun μ t‖ ^ 2) hc).mpr
    ((memLp_two_iff_integrable_sq_norm h.1).mp h)

private theorem integral_fourier_schwartz_measure (μ : Measure ℝ) [IsFiniteMeasure μ]
    (ψ : 𝓢(ℝ, ℂ)) :
    (∫ x, (𝓕 ψ) x ∂μ) = ∫ t, ψ t * measureFourier μ t := by
  let K (x t : ℝ) : ℂ :=
    Complex.exp (↑(-(2 * Real.pi) * t * x : ℝ) * Complex.I) * ψ t
  have hnorm (x t : ℝ) : ‖K x t‖ = ‖ψ t‖ := by
    simp only [K, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hm : Continuous (Function.uncurry K) := by unfold K Function.uncurry; fun_prop
  have hK : Integrable (Function.uncurry K) (μ.prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact Filter.Eventually.of_forall fun x => (ψ.integrable.norm).mono'
        (by exact (show Continuous (K x) by unfold K; fun_prop).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun t => (hnorm x t).le)
    · have he : (fun x => ∫ y, ‖Function.uncurry K (x, y)‖) = fun _ : ℝ => ∫ y, ‖ψ y‖ := by
        funext x
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (hnorm x)
      rw [he]
      exact integrable_const _
  have hx (x : ℝ) : (𝓕 ψ) x = ∫ t, K x t := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun t => ?_
    exact congrArg (fun r : ℝ => Complex.exp ((r : ℂ) * Complex.I) * ψ t) (by rw [Real.inner_apply]; ring)
  have ht (t : ℝ) : (∫ x, K x t ∂μ) = ψ t * measureFourier μ t := by
    unfold K measureFourier
    rw [integral_mul_const, charFun_apply_real, mul_comm]
    congr 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by push_cast; rfl
  simp_rw [hx, ← ht]
  exact integral_integral_swap hK

/-- An inverse Fourier transform in `L²` represents the original measure
on all Schwartz test functions. -/
theorem exists_L2_schwartz_representation (μ : Measure ℝ) [IsFiniteMeasure μ]
    (h : MemLp (charFun μ) 2 volume) :
    ∃ g : Lp ℂ 2 (volume : Measure ℝ), ∀ ψ : 𝓢(ℝ, ℂ),
      (∫ x, ψ x ∂μ) = ∫ x, ψ x * g x := by
  let F : Lp ℂ 2 (volume : Measure ℝ) := (measureFourier_memLp μ h).toLp (measureFourier μ)
  let g : Lp ℂ 2 (volume : Measure ℝ) := 𝓕⁻ F
  have hep : (𝓕 μ.toTemperedDistribution : 𝓢'(ℝ, ℂ)) = Lp.toTemperedDistribution F := by
    ext ψ
    rw [TemperedDistribution.fourier_apply, Measure.toTemperedDistribution_apply μ,
      Lp.toTemperedDistribution_apply, integral_fourier_schwartz_measure]
    apply integral_congr_ae
    filter_upwards [(measureFourier_memLp μ h).coeFn_toLp] with x hx
    simp [F, hx, smul_eq_mul]
  have he : μ.toTemperedDistribution = Lp.toTemperedDistribution g := by
    calc
      _ = 𝓕⁻ (𝓕 μ.toTemperedDistribution) := (FourierTransform.fourierInv_fourier_eq _).symm
      _ = 𝓕⁻ (Lp.toTemperedDistribution F) := by rw [hep]
      _ = _ := Lp.fourierInv_toTemperedDistribution_eq F
  refine ⟨g, fun ψ => ?_⟩
  simpa only [Measure.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply, smul_eq_mul]
    using congrArg (fun T : 𝓢'(ℝ, ℂ) => T ψ) he

end
end RationalSelfSimilarMeasures
