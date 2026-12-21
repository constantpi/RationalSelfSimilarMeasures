import RationalSelfSimilarMeasures.ExternalResults
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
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

private theorem withDensity_re_of_schwartz_representation
    (μ : Measure ℝ) [IsFiniteMeasure μ] (g : ℝ → ℂ) (hg : Measurable g)
    (hgi : LocallyIntegrable g volume)
    (h : ∀ ψ : 𝓢(ℝ, ℂ), (∫ x, ψ x ∂μ) = ∫ x, ψ x * g x) :
    volume.withDensity (fun x => ENNReal.ofReal (g x).re) = μ := by
  let ν : Measure ℝ := μ + volume
  have hμ : μ ≪ ν := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hv : (volume : Measure ℝ) ≪ ν := Measure.absolutelyContinuous_of_le
    (Measure.le_add_left le_rfl)
  let p := μ.rnDeriv ν
  let q := (volume : Measure ℝ).rnDeriv ν
  have hp : Measurable p := Measure.measurable_rnDeriv _ _
  have hq : Measurable q := Measure.measurable_rnDeriv _ _
  have hpfin : ∀ᵐ x ∂ν, p x < ∞ := Measure.rnDeriv_lt_top _ _
  have hqfin : ∀ᵐ x ∂ν, q x < ∞ := Measure.rnDeriv_lt_top _ _
  have hpm : ν.withDensity p = μ := Measure.withDensity_rnDeriv_eq _ _ hμ
  have hqv : ν.withDensity q = volume := Measure.withDensity_rnDeriv_eq _ _ hv
  have hpint : Integrable (fun x => (p x).toReal • (1 : ℂ)) ν :=
    (integrable_rnDeriv_smul_iff hμ).mpr (integrable_const _)
  have hqint : LocallyIntegrable (fun x => (q x).toReal • g x) ν := by
    rw [locallyIntegrable_iff]
    intro K hK
    apply (integrable_withDensity_iff_integrable_smul' hq (ae_restrict_of_ae hqfin)).mp
    rw [← restrict_withDensity hK.measurableSet q, hqv]
    exact hgi.integrableOn_isCompact hK
  have he : (fun x => (p x).toReal • (1 : ℂ)) =ᵐ[ν] fun x => (q x).toReal • g x := by
    apply ae_eq_of_integral_contDiff_smul_eq hpint.locallyIntegrable hqint
    intro f hfs hfk
    have hfc : HasCompactSupport (Complex.ofRealCLM ∘ f) := hfk.comp_left rfl
    have hfd := Complex.ofRealCLM.contDiff.comp hfs
    have hψ := h (hfc.toSchwartzMap hfd)
    change (∫ x, (f x : ℂ) ∂μ) = ∫ x, (f x : ℂ) * g x at hψ
    simp only [smul_comm (f _) (_ : ℝ)]
    simpa only [Complex.real_smul, mul_one] using
      (integral_rnDeriv_smul (f := fun x => (f x : ℂ)) hμ).trans
        (hψ.trans (integral_rnDeriv_smul (f := fun x => (f x : ℂ) * g x) hv).symm)
  have hed : p =ᵐ[ν] fun x => q x * ENNReal.ofReal (g x).re := by
    filter_upwards [he, hpfin, hqfin] with x hx hx₁ hx₂
    have hh : (p x).toReal = (q x).toReal * (g x).re := by
      simpa only [Complex.smul_re, smul_eq_mul, Complex.one_re, mul_one] using congrArg Complex.re hx
    rw [← ENNReal.ofReal_toReal hx₁.ne, hh, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hx₂.ne]
  rw [← hqv, ← withDensity_mul _ hq (by fun_prop)]
  exact (withDensity_congr_ae hed.symm).trans hpm

/-- Plancherel for finite positive measures, in the characteristic-function
convention used by the self-similar measure arguments. -/
theorem finiteMeasureFourierCriterion : External.FiniteMeasureFourierCriterion := by
  intro μ hμ h
  obtain ⟨g, hg⟩ := exists_L2_schwartz_representation μ h
  let g₀ := (Lp.memLp g).1.mk g
  have hg₀ : StronglyMeasurable g₀ := (Lp.memLp g).1.stronglyMeasurable_mk
  have he : (g : ℝ → ℂ) =ᵐ[volume] g₀ := (Lp.memLp g).1.ae_eq_mk
  have hLp : MemLp g₀ 2 volume := (Lp.memLp g).ae_eq he
  let f (x : ℝ) := Real.toNNReal (g₀ x).re
  refine ⟨f, by unfold f; fun_prop, ?_, ?_⟩
  · refine hLp.of_le_mul (c := (1 : ℝ)) (show AEStronglyMeasurable (fun x => (f x : ℝ)) volume from
      (show Measurable (fun x => (f x : ℝ)) by unfold f; fun_prop).aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun x => ?_
    rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
    exact (Real.coe_toNNReal_le _).trans (Complex.abs_re_le_norm _)
  · have htest (ψ : 𝓢(ℝ, ℂ)) : (∫ x, ψ x ∂μ) = ∫ x, ψ x * g₀ x := by
      rw [hg ψ]
      apply integral_congr_ae
      filter_upwards [he] with x hx using congrArg (ψ x * ·) hx
    exact withDensity_re_of_schwartz_representation μ g₀ hg₀.measurable
      (hLp.locallyIntegrable (by norm_num)) htest

end
end RationalSelfSimilarMeasures
