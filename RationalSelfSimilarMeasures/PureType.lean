import RationalSelfSimilarMeasures.SelfSimilarity
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-! Pure type of the infinite-series law (Section 1). -/

open scoped BigOperators ENNReal NNReal
open MeasureTheory Filter Topology Finset Set

namespace RationalSelfSimilarMeasures.System

noncomputable section

variable (S : System)

/-- The affine change of coordinates for a cylinder of length `n`. -/
def affineEquiv (n : ℕ) (s : ℝ) : ℝ ≃ᵐ ℝ where
  toFun x := s + S.r ^ n * x
  invFun y := (y - s) / S.r ^ n
  left_inv x := by
    change (s + S.r ^ n * x - s) / S.r ^ n = x
    rw [add_sub_cancel_left, mul_comm, mul_div_cancel_right₀ _ (pow_pos S.r_pos n).ne']
  right_inv y := by
    change s + S.r ^ n * ((y - s) / S.r ^ n) = y
    rw [mul_comm, div_mul_cancel₀ _ (pow_pos S.r_pos n).ne']
    ring
  measurable_toFun := S.measurable_affine n s
  measurable_invFun := (measurable_id.sub measurable_const).div_const _

instance (n : ℕ) (s : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    IsFiniteMeasure (S.affinePart n s ν) := Measure.isFiniteMeasure_map ν _

private instance (n : ℕ) (s : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    IsFiniteMeasure (ENNReal.ofReal (S.prefixMass n s) • S.affinePart n s ν) :=
  ⟨by rw [Measure.smul_apply]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

theorem affinePart_volume (n : ℕ) (s : ℝ) :
    S.affinePart n s volume = ((S.r ^ n)⁻¹.toNNReal : ℝ≥0) • (volume : Measure ℝ) := by
  have hp := pow_pos S.r_pos n
  have hf : (fun x : ℝ => s + S.r ^ n * x) = (fun x => s + x) ∘ (fun x => S.r ^ n * x) := rfl
  rw [affinePart, hf, ← Measure.map_map (g := fun x : ℝ => s + x) (f := fun x : ℝ => S.r ^ n * x)
    (by fun_prop) (by fun_prop), Real.map_volume_mul_left hp.ne',
    Measure.map_smul, map_add_left_eq_self, abs_of_pos (inv_pos.mpr hp)]
  rfl

private theorem singularPart_affinePart (n : ℕ) (s : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    (S.affinePart n s ν).singularPart volume = S.affinePart n s (ν.singularPart volume) := by
  have he := (S.affineEquiv n s).measurableEmbedding.singularPart_map ν volume
  change (S.affinePart n s ν).singularPart (S.affinePart n s volume) =
    S.affinePart n s (ν.singularPart volume) at he
  rwa [S.affinePart_volume, Measure.singularPart_smul_right _ _ _
    (Real.toNNReal_pos.mpr (inv_pos.mpr (pow_pos S.r_pos n))).ne'] at he

/-- The singular part obeys the same cylinder mixture as the law. -/
theorem singularPart_eq_prefix_mixture (n : ℕ) :
    S.law.singularPart volume =
      ∑ s ∈ S.prefixValues n, ENNReal.ofReal (S.prefixMass n s) •
        S.affinePart n s (S.law.singularPart volume) := by
  classical
  nth_rw 1 [S.law_eq_prefix_mixture n]
  have hsum (I : Finset ℝ) :
      (∑ s ∈ I, ENNReal.ofReal (S.prefixMass n s) • S.affinePart n s S.law).singularPart volume =
        ∑ s ∈ I, ENNReal.ofReal (S.prefixMass n s) •
          S.affinePart n s (S.law.singularPart volume) := by
    induction I using Finset.induction_on with
    | empty => simp
    | insert s I hs ih =>
      simp only [sum_insert hs]
      have : IsFiniteMeasure (∑ s ∈ I, ENNReal.ofReal (S.prefixMass n s) •
          S.affinePart n s S.law) := ⟨by
        rw [Measure.finsetSum_apply]
        exact ENNReal.sum_lt_top.mpr fun s _ => measure_lt_top _ _⟩
      rw [Measure.singularPart_add, ih]
      change ((Real.toNNReal (S.prefixMass n s)) • S.affinePart n s S.law).singularPart volume + _ =
        (Real.toNNReal (S.prefixMass n s)) • S.affinePart n s (S.law.singularPart volume) + _
      rw [Measure.singularPart_smul, S.singularPart_affinePart]
  exact hsum _

private def prefixChar (n : ℕ) (t : ℝ) : ℂ :=
  ∑ s ∈ S.prefixValues n, (S.prefixMass n s : ℂ) * Complex.exp (↑(s * t) * Complex.I)

private theorem norm_prefixChar_le (n : ℕ) (t : ℝ) : ‖S.prefixChar n t‖ ≤ 1 := by
  unfold prefixChar
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_exp, Complex.mul_I_re, Complex.ofReal_im,
    neg_zero, Real.exp_zero, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [← S.sum_prefixMass n]
  exact sum_le_sum fun s _ => (abs_of_nonneg (S.prefixMass_nonneg n s)).le

private theorem charFun_prefix_mixture (ν : Measure ℝ) [IsFiniteMeasure ν] (n : ℕ)
    (t : ℝ)
    (h : ν = ∑ s ∈ S.prefixValues n,
      ENNReal.ofReal (S.prefixMass n s) • S.affinePart n s ν) :
    charFun ν t = S.prefixChar n t * charFun ν (S.r ^ n * t) := by
  nth_rw 1 [h]
  rw [charFun_apply_real, integral_finsetSum_measure]
  · unfold prefixChar
    rw [sum_mul]
    refine sum_congr rfl fun s _ => ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (S.prefixMass_nonneg n s)]
    rw [← charFun_apply_real]
    have hf : (fun x : ℝ => s + S.r ^ n * x) = (fun x => s + x) ∘ (fun x => S.r ^ n * x) := rfl
    rw [affinePart, hf, ← Measure.map_map (g := fun x : ℝ => s + x) (f := fun x : ℝ => S.r ^ n * x)
      (by fun_prop) (by fun_prop), charFun_map_const_add, charFun_map_mul]
    simp only [RCLike.real_smul_eq_coe_mul, RCLike.inner_apply, conj_trivial]
    change ((S.prefixMass n s : ℂ) *
      (charFun ν (S.r ^ n * t) * Complex.exp (↑(t * s) * Complex.I))) = _
    rw [mul_comm t s]
    ac_rfl
  · intro s _
    apply Integrable.of_bound (C := 1) (by fun_prop)
    exact ae_of_all _ fun x => by simp [Complex.norm_exp]

/-- The characteristic function of a single score, using Mathlib's
frequency convention. -/
def digitChar (t : ℝ) : ℂ := S.prefixChar 1 t

theorem continuous_digitChar : Continuous S.digitChar := by
  unfold digitChar prefixChar
  fun_prop

theorem norm_digitChar_le_one (t : ℝ) : ‖S.digitChar t‖ ≤ 1 :=
  S.norm_prefixChar_le 1 t

/-- The characteristic-function form of the first-digit self-similarity. -/
theorem charFun_law_eq_digitChar_mul (t : ℝ) :
    charFun S.law t = S.digitChar t * charFun S.law (S.r * t) := by
  simpa only [pow_one, digitChar] using S.charFun_prefix_mixture S.law 1 t
    (S.law_eq_prefix_mixture 1)

private theorem eq_of_prefix_mixtures {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ n, μ = ∑ s ∈ S.prefixValues n,
      ENNReal.ofReal (S.prefixMass n s) • S.affinePart n s μ)
    (hν : ∀ n, ν = ∑ s ∈ S.prefixValues n,
      ENNReal.ofReal (S.prefixMass n s) • S.affinePart n s ν)
    (hmass : μ Set.univ = ν Set.univ) : μ = ν := by
  apply Measure.ext_of_charFun
  funext t
  have hnorm (n : ℕ) : ‖charFun μ t - charFun ν t‖ ≤
      ‖charFun μ (S.r ^ n * t) - charFun ν (S.r ^ n * t)‖ := by
    rw [S.charFun_prefix_mixture μ n t (hμ n), S.charFun_prefix_mixture ν n t (hν n),
      ← mul_sub, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (S.norm_prefixChar_le n t)
  have ht : Tendsto (fun n : ℕ => S.r ^ n * t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one S.r_pos.le S.r_lt_one).mul_const t
  have hzero : charFun μ 0 = charFun ν 0 := by
    simp [charFun_zero, Measure.real, hmass]
  have hlim : Tendsto (fun n : ℕ => ‖charFun μ (S.r ^ n * t) -
      charFun ν (S.r ^ n * t)‖) atTop (𝓝 0) := by
    simpa [hzero] using (((continuous_charFun (μ := μ)).tendsto 0).comp ht).sub
      (((continuous_charFun (μ := ν)).tendsto 0).comp ht) |>.norm
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hnorm))

/-- The homogeneous self-similar law is either absolutely continuous or singular. -/
theorem law_pure_type : S.law ≪ volume ∨ S.law ⟂ₘ volume := by
  let ρ := S.law.singularPart volume
  let c : ℝ≥0∞ := ρ Set.univ
  have hc : c ≠ ⊤ := measure_ne_top ρ _
  by_cases hcz : c = 0
  · left
    exact (Measure.singularPart_eq_zero _ _).mp (Measure.measure_univ_eq_zero.mp hcz)
  · right
    have : IsFiniteMeasure (c • S.law) := ⟨by simp [Measure.smul_apply, hc.lt_top]⟩
    have hρ : ρ = c • S.law := by
      apply S.eq_of_prefix_mixtures S.singularPart_eq_prefix_mixture
      · intro n
        nth_rw 1 [S.law_eq_prefix_mixture n]
        simp only [affinePart, Measure.map_smul, smul_sum, smul_comm c]
      · change ρ Set.univ = _
        simp [c, Measure.smul_apply]
    have hs := S.law.mutuallySingular_singularPart volume
    change ρ ⟂ₘ volume at hs
    rw [hρ] at hs
    exact hs.mono_ac (Measure.absolutelyContinuous_smul hcz) Measure.AbsolutelyContinuous.rfl

end
end RationalSelfSimilarMeasures.System
