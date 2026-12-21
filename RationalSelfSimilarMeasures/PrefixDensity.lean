import RationalSelfSimilarMeasures.PureType
import RationalSelfSimilarMeasures.ConditionalEntropy
import RationalSelfSimilarMeasures.Truncation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The posterior entropy given the infinite sum, and the density-log cancellation in
[Strict necessity and the noninteger boundary](../PROOF.md#strict-necessity-and-the-noninteger-boundary). -/

open scoped ENNReal NNReal
open MeasureTheory Finset ProbabilityTheory

namespace RationalSelfSimilarMeasures.System

noncomputable section

variable (S : System)

/-- A finite-valued version of the Radon–Nikodym density. -/
def density (x : ℝ) : ℝ≥0 := (S.law.rnDeriv volume x).toNNReal

theorem measurable_density : Measurable S.density :=
  (Measure.measurable_rnDeriv _ _).ennreal_toNNReal

theorem withDensity_density (h : S.law ≪ volume) :
    volume.withDensity (fun x => (S.density x : ℝ≥0∞)) = S.law := by
  unfold density
  rw [withDensity_congr_ae (coe_toNNReal_ae_eq (Measure.rnDeriv_lt_top _ _)),
    Measure.withDensity_rnDeriv_eq _ _ h]

theorem density_pos_ae (h : S.law ≪ volume) :
    ∀ᵐ x ∂S.law, 0 < S.density x := by
  rw [← S.withDensity_density h, ae_withDensity_iff S.measurable_density.coe_nnreal_ennreal]
  exact ae_of_all _ fun x hx => pos_iff_ne_zero.mpr (by simpa using hx)

private theorem affinePart_withDensity (n : ℕ) (s : ℝ) (f : ℝ → ℝ≥0) (hf : Measurable f) :
    S.affinePart n s (volume.withDensity (fun x => (f x : ℝ≥0∞))) =
      volume.withDensity (fun y =>
        (((S.r ^ n)⁻¹.toNNReal * f ((S.affineEquiv n s).symm y) : ℝ≥0) : ℝ≥0∞)) := by
  let e := S.affineEquiv n s
  have he : volume.map e = ((S.r ^ n)⁻¹.toNNReal : ℝ≥0) • (volume : Measure ℝ) :=
    S.affinePart_volume n s
  ext t ht
  change ((volume.withDensity (fun x => (f x : ℝ≥0∞))).map e) t = _
  rw [Measure.map_apply e.measurable ht,
    withDensity_apply _ (e.measurable ht), withDensity_apply _ ht]
  have hmap := setLIntegral_map (μ := volume) ht
    (hf.coe_nnreal_ennreal.comp e.symm.measurable) e.measurable
  simp only [Function.comp_apply, e.symm_apply_apply] at hmap
  rw [← hmap, he, Measure.restrict_smul, lintegral_smul_measure]
  simp only [ENNReal.coe_mul, smul_eq_mul, ENNReal.smul_def]
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]

/-- Density of the length-`n` affine copy centered at prefix value `s`. -/
def affineDensity (n : ℕ) (s : ℝ) (x : ℝ) : ℝ≥0 :=
  (S.r ^ n)⁻¹.toNNReal * S.density ((S.affineEquiv n s).symm x)

theorem measurable_affineDensity (n : ℕ) (s : ℝ) : Measurable (S.affineDensity n s) :=
  measurable_const.mul (S.measurable_density.comp (S.affineEquiv n s).symm.measurable)

theorem withDensity_affineDensity (h : S.law ≪ volume) (n : ℕ) (s : ℝ) :
    volume.withDensity (fun x => (S.affineDensity n s x : ℝ≥0∞)) =
      S.affinePart n s S.law := by
  rw [← S.withDensity_density h]
  exact (S.affinePart_withDensity n s _ S.measurable_density).symm

/-- Joint density for a prefix value and the infinite sum. -/
def jointDensity (n : ℕ) (s : ℝ) (x : ℝ) : ℝ≥0 :=
  (S.prefixMass n s).toNNReal * S.affineDensity n s x

theorem measurable_jointDensity (n : ℕ) (s : ℝ) : Measurable (S.jointDensity n s) :=
  measurable_const.mul (S.measurable_affineDensity n s)

theorem withDensity_jointDensity (h : S.law ≪ volume) (n : ℕ) (s : ℝ) :
    volume.withDensity (fun x => (S.jointDensity n s x : ℝ≥0∞)) =
      ENNReal.ofReal (S.prefixMass n s) • S.affinePart n s S.law := by
  simp only [jointDensity, ENNReal.coe_mul]
  rw [← S.withDensity_affineDensity h]
  exact withDensity_smul _ (S.measurable_affineDensity n s).coe_nnreal_ennreal

private theorem withDensity_sum_nnreal {ι : Type*} (I : Finset ι) (f : ι → ℝ → ℝ≥0)
    (hf : ∀ i, Measurable (f i)) :
    volume.withDensity (fun x => ((∑ i ∈ I, f i x : ℝ≥0) : ℝ≥0∞)) =
      ∑ i ∈ I, volume.withDensity (fun x => (f i x : ℝ≥0∞)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    simp only [sum_insert hi, ENNReal.coe_add]
    change volume.withDensity ((fun x => (f i x : ℝ≥0∞)) +
      (fun x => ((∑ j ∈ I, f j x : ℝ≥0) : ℝ≥0∞))) = _
    rw [withDensity_add_left (hf i).coe_nnreal_ennreal, ih]

theorem ae_sum_jointDensity (h : S.law ≪ volume) (n : ℕ) :
    ∀ᵐ x ∂(volume : Measure ℝ), ∑ s ∈ S.prefixValues n, S.jointDensity n s x = S.density x := by
  have he : volume.withDensity (fun x => ((∑ s ∈ S.prefixValues n, S.jointDensity n s x : ℝ≥0) :
      ℝ≥0∞)) = volume.withDensity (fun x => (S.density x : ℝ≥0∞)) := by
    rw [withDensity_sum_nnreal _ _ (S.measurable_jointDensity n), S.withDensity_density h]
    simp_rw [S.withDensity_jointDensity h]
    exact (S.law_eq_prefix_mixture n).symm
  have hmeas : Measurable (fun x => ∑ s ∈ S.prefixValues n, S.jointDensity n s x) :=
    Finset.measurable_fun_sum _ (fun s _ => S.measurable_jointDensity n s)
  have hh := (withDensity_eq_iff_of_sigmaFinite hmeas.coe_nnreal_ennreal.aemeasurable
    S.measurable_density.coe_nnreal_ennreal.aemeasurable).mp he
  exact hh.mono fun _ hx => ENNReal.coe_inj.mp hx

theorem measurable_prefixMass (n : ℕ) : Measurable (S.prefixMass n) := by
  classical
  unfold prefixMass
  simp only [sum_filter]
  exact Finset.measurable_fun_sum _ fun _ _ =>
    Measurable.ite (measurableSet_eq_fun measurable_const measurable_id)
      measurable_const measurable_const

private def posteriorCost (n : ℕ) (s : ℝ) (x : ℝ) : ℝ :=
  Real.log ((S.density x : ℝ) / (S.jointDensity n s x : ℝ))

private theorem measurable_posteriorCost (n : ℕ) (s : ℝ) : Measurable (S.posteriorCost n s) :=
  (S.measurable_density.coe_nnreal_real.div (S.measurable_jointDensity n s).coe_nnreal_real).log

private theorem integrable_density (h : S.law ≪ volume) :
    Integrable (fun x => (S.density x : ℝ)) volume := by
  have h1 : Integrable (fun _ : ℝ => (1 : ℝ))
      (volume.withDensity fun x => (S.density x : ℝ≥0∞)) := by
    rw [S.withDensity_density h]
    exact integrable_const _
  have hi := (integrable_withDensity_iff_integrable_smul S.measurable_density).mp h1
  change Integrable (fun x => (S.density x : ℝ) * 1) volume at hi
  simpa only [mul_one] using hi

private theorem posterior_integrable (h : S.law ≪ volume) {n : ℕ} {s : ℝ}
    (hs : s ∈ S.prefixValues n) :
    Integrable (S.posteriorCost n s)
      (ENNReal.ofReal (S.prefixMass n s) • S.affinePart n s S.law) := by
  rw [← S.withDensity_jointDensity h]
  apply (integrable_withDensity_iff_integrable_smul (S.measurable_jointDensity n s)).mpr
  change Integrable (fun x => (S.jointDensity n s x : ℝ) * S.posteriorCost n s x) volume
  refine (S.integrable_density h).mono'
    (((S.measurable_jointDensity n s).coe_nnreal_real.mul
      (S.measurable_posteriorCost n s)).aestronglyMeasurable) ?_
  filter_upwards [S.ae_sum_jointDensity h n] with x hx
  simp only [posteriorCost, ← hx, NNReal.coe_sum]
  have hp (v : ℝ) (_ : v ∈ S.prefixValues n) : 0 ≤ (S.jointDensity n v x : ℝ) :=
    NNReal.coe_nonneg _
  have hnon : 0 ≤ (S.jointDensity n s x : ℝ) * Real.log
      ((∑ v ∈ S.prefixValues n, (S.jointDensity n v x : ℝ)) / (S.jointDensity n s x : ℝ)) := by
    by_cases h0 : (S.jointDensity n s x : ℝ) = 0
    · simp [h0]
    · have hpos := lt_of_le_of_ne (hp s hs) (Ne.symm h0)
      exact mul_nonneg hpos.le (Real.log_nonneg ((le_div_iff₀ hpos).mpr
        (by simpa using single_le_sum hp hs)))
  rw [Real.norm_eq_abs, abs_of_nonneg hnon]
  exact massEntropy_term_le _ _ hp hs

private def prefixTailMix (n : ℕ) : Measure (ℝ × ℝ) :=
  ∑ s ∈ S.prefixValues n, ENNReal.ofReal (S.prefixMass n s) •
    S.law.map (Prod.mk s)

private def observed (n : ℕ) (z : ℝ × ℝ) : ℝ := z.1 + S.r ^ n * z.2

private theorem measurable_observed (n : ℕ) : Measurable (S.observed n) :=
  measurable_fst.add (measurable_const.mul measurable_snd)

private theorem map_observed (n : ℕ) : (S.prefixTailMix n).map (S.observed n) = S.law := by
  calc
    _ = ∑ s ∈ S.prefixValues n, ENNReal.ofReal (S.prefixMass n s) •
        S.affinePart n s S.law := by
      unfold prefixTailMix
      rw [Measure.map_finset_sum (S.measurable_observed n).aemeasurable]
      refine sum_congr rfl fun s _ => ?_
      rw [Measure.map_smul, Measure.map_map (S.measurable_observed n) measurable_prodMk_left]
      rfl
    _ = _ := (S.law_eq_prefix_mixture n).symm

private theorem map_snd_mix (n : ℕ) : (S.prefixTailMix n).map Prod.snd = S.law := by
  unfold prefixTailMix
  rw [Measure.map_finset_sum measurable_snd.aemeasurable]
  simp_rw [Measure.map_smul, Measure.map_map measurable_snd measurable_prodMk_left,
    Prod.snd_comp_mk, Measure.map_id, ← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg
      (fun s _ => S.prefixMass_nonneg n s), S.sum_prefixMass, ENNReal.ofReal_one, one_smul]

private theorem log_density_difference_ae (h : S.law ≪ volume) (n : ℕ) :
    ∀ᵐ z ∂S.prefixTailMix n,
      Real.log (S.density (S.observed n z) : ℝ) - Real.log (S.density z.2 : ℝ) =
        S.posteriorCost n z.1 (S.observed n z) +
          Real.log (S.prefixMass n z.1) + (n : ℝ) * S.chi := by
  have hp1 : ∀ᵐ z ∂S.prefixTailMix n, 0 < (S.density (S.observed n z) : ℝ) := by
    have hp := S.density_pos_ae h
    rw [← S.map_observed n] at hp
    exact ((ae_map_iff (S.measurable_observed n).aemeasurable
      (measurableSet_lt measurable_const S.measurable_density)).mp hp).mono fun _ hz => by
        exact_mod_cast hz
  have hp2 : ∀ᵐ z ∂S.prefixTailMix n, 0 < (S.density z.2 : ℝ) := by
    have hp := S.density_pos_ae h
    rw [← S.map_snd_mix n] at hp
    exact ((ae_map_iff measurable_snd.aemeasurable
      (measurableSet_lt measurable_const S.measurable_density)).mp hp).mono fun _ hz => by
        exact_mod_cast hz
  have hp3 : ∀ᵐ z ∂S.prefixTailMix n, 0 < S.prefixMass n z.1 := by
    unfold prefixTailMix
    rw [ae_finsetSum_measure_iff]
    intro s _
    by_cases hs : S.prefixMass n s = 0
    · simp [hs]
    have hpos := lt_of_le_of_ne (S.prefixMass_nonneg n s) (Ne.symm hs)
    apply Measure.ae_smul_measure
    exact (ae_map_iff measurable_prodMk_left.aemeasurable
      (measurableSet_lt measurable_const
        ((S.measurable_prefixMass n).comp measurable_fst))).mpr
      (ae_of_all _ fun _ => hpos)
  filter_upwards [hp1, hp2, hp3] with z h1 h2 h3
  have he : (S.affineEquiv n z.1).symm (S.observed n z) = z.2 :=
    (S.affineEquiv n z.1).symm_apply_apply z.2
  have hinv := inv_pos.mpr (pow_pos S.r_pos n)
  have hmul : (S.jointDensity n z.1 (S.observed n z) : ℝ) =
      S.prefixMass n z.1 * ((S.r ^ n)⁻¹ * (S.density z.2 : ℝ)) := by
    simp only [jointDensity, affineDensity, he, NNReal.coe_mul,
      Real.coe_toNNReal _ h3.le, Real.coe_toNNReal _ hinv.le]
  rw [posteriorCost, hmul, Real.log_div h1.ne' (mul_pos h3 (mul_pos hinv h2)).ne',
    Real.log_mul h3.ne' (mul_pos hinv h2).ne', Real.log_mul hinv.ne' h2.ne',
    Real.log_inv, Real.log_pow, S.chi_eq_neg_log_r]
  ring

/-- The conditional Shannon entropy of the prefix value given the infinite sum. -/
def posteriorEntropy (n : ℕ) : ℝ :=
  ∫ x, massEntropy (S.prefixValues n) (fun s => (S.jointDensity n s x : ℝ)) ∂volume

theorem integrable_posteriorEntropy (h : S.law ≪ volume) (n : ℕ) :
    Integrable (fun x => massEntropy (S.prefixValues n)
      (fun s => (S.jointDensity n s x : ℝ))) volume := by
  have hi (s) (hs : s ∈ S.prefixValues n) :
      Integrable (fun x => (S.jointDensity n s x : ℝ) * S.posteriorCost n s x) volume := by
    have hpost := S.posterior_integrable h hs
    rw [← S.withDensity_jointDensity h] at hpost
    simpa only [NNReal.smul_def, smul_eq_mul] using
      (integrable_withDensity_iff_integrable_smul (S.measurable_jointDensity n s)).mp hpost
  refine (integrable_finsetSum _ hi).congr ?_
  filter_upwards [S.ae_sum_jointDensity h n] with x hx
  change (∑ s ∈ S.prefixValues n, (S.jointDensity n s x : ℝ) * S.posteriorCost n s x) = _
  unfold massEntropy posteriorCost
  rw [← hx]
  simp only [NNReal.coe_sum]

/-- Identity (2), expressed as prior entropy minus posterior entropy. -/
theorem prefixEntropy_sub_posteriorEntropy (h : S.law ≪ volume) (n : ℕ) :
    S.prefixEntropy n - S.posteriorEntropy n = (n : ℝ) * S.chi := by
  let μ := S.prefixTailMix n
  let cost (z : ℝ × ℝ) := S.posteriorCost n z.1 (S.observed n z)
  let prior (z : ℝ × ℝ) := Real.log (S.prefixMass n z.1)
  let observedLog (z : ℝ × ℝ) := Real.log (S.density (S.observed n z) : ℝ)
  let tailLog (z : ℝ × ℝ) := Real.log (S.density z.2 : ℝ)
  have hp := S.map_observed n
  have hq := S.map_snd_mix n
  have hm : Measurable (fun x => Real.log (S.density x : ℝ)) :=
    S.measurable_density.coe_nnreal_real.log
  have : IsFiniteMeasure ((S.prefixTailMix n).map (S.observed n)) := by rw [hp]; infer_instance
  have : IsFiniteMeasure μ := Measure.isFiniteMeasure_of_map (S.measurable_observed n).aemeasurable
  have hlaw : IdentDistrib observedLog tailLog μ μ :=
    ⟨(hm.comp (S.measurable_observed n)).aemeasurable,
      (hm.comp measurable_snd).aemeasurable, by
        change μ.map ((fun x => Real.log (S.density x : ℝ)) ∘ S.observed n) =
          μ.map ((fun x => Real.log (S.density x : ℝ)) ∘ Prod.snd)
        rw [← Measure.map_map hm (S.measurable_observed n), ← Measure.map_map hm measurable_snd,
          show μ.map _ = S.law from hp, show μ.map Prod.snd = S.law from hq]⟩
  have hJ : Measurable (fun z : ℝ × ℝ => S.jointDensity n z.1 (S.observed n z)) := by
    have he : (fun z : ℝ × ℝ => (S.affineEquiv n z.1).symm (S.observed n z)) = Prod.snd :=
      funext fun z => (S.affineEquiv n z.1).symm_apply_apply z.2
    unfold jointDensity affineDensity
    simp_rw [show ∀ z : ℝ × ℝ, (S.affineEquiv n z.1).symm (S.observed n z) = z.2
      from fun z => congrFun he z]
    exact ((S.measurable_prefixMass n).comp measurable_fst).real_toNNReal.mul
      (measurable_const.mul (S.measurable_density.comp measurable_snd))
  have hC : Measurable cost :=
    ((S.measurable_density.coe_nnreal_real.comp (S.measurable_observed n)).div hJ.coe_nnreal_real).log
  have hP : Measurable prior := ((S.measurable_prefixMass n).comp measurable_fst).log
  have hintC (s) (hs : s ∈ S.prefixValues n) :
      Integrable cost (ENNReal.ofReal (S.prefixMass n s) • S.law.map (Prod.mk s)) := by
    have hi := S.posterior_integrable h hs
    change Integrable (S.posteriorCost n s)
      (ENNReal.ofReal (S.prefixMass n s) • S.law.map
        (fun x => S.observed n (s, x))) at hi
    rw [← Measure.map_smul] at hi ⊢
    exact (integrable_map_measure hC.aestronglyMeasurable
      measurable_prodMk_left.aemeasurable).mpr
      ((integrable_map_measure (S.measurable_posteriorCost n s).aestronglyMeasurable
        ((S.measurable_observed n).comp measurable_prodMk_left).aemeasurable).mp hi)
  have hintP (s) (_ : s ∈ S.prefixValues n) :
      Integrable prior (ENNReal.ofReal (S.prefixMass n s) • S.law.map (Prod.mk s)) := by
    have : IsFiniteMeasure (S.law.map (Prod.mk s)) := Measure.isFiniteMeasure_map _ _
    rw [← Measure.map_smul]
    have hi : Integrable (fun _ : ℝ => Real.log (S.prefixMass n s))
        (ENNReal.ofReal (S.prefixMass n s) • S.law) :=
      (integrable_const _).smul_measure ENNReal.ofReal_ne_top
    exact (integrable_map_measure hP.aestronglyMeasurable
      measurable_prodMk_left.aemeasurable).mpr hi
  have hcInt : Integrable cost μ := integrable_finsetSum_measure.mpr hintC
  have hpInt : Integrable prior μ := integrable_finsetSum_measure.mpr hintP
  have hae : (fun z => observedLog z - tailLog z) =ᵐ[μ]
      (fun z => cost z + prior z + (n : ℝ) * S.chi) := S.log_density_difference_ae h n
  have hdiff := ((hcInt.add hpInt).add (integrable_const ((n : ℝ) * S.chi))).congr hae.symm
  have hzero := integral_sub_eq_zero_of_identDistrib hlaw hdiff
  rw [integral_congr_ae hae] at hzero
  have hadd : Integrable (fun z => cost z + prior z) μ := hcInt.add hpInt
  rw [integral_add hadd (integrable_const ((n : ℝ) * S.chi)),
    integral_add hcInt hpInt, integral_const] at hzero
  have hmass : μ Set.univ = 1 := by
    calc
      μ Set.univ = (μ.map (S.observed n)) Set.univ :=
        (Measure.map_apply (S.measurable_observed n) MeasurableSet.univ).symm
      _ = 1 := by rw [show μ.map (S.observed n) = S.law from hp, measure_univ]
  simp only [measureReal_def, hmass, ENNReal.toReal_one, one_smul] at hzero
  have hprior : (∫ z, prior z ∂μ) = -S.prefixEntropy n := by
    change (∫ z, prior z ∂(∑ s ∈ S.prefixValues n, ENNReal.ofReal (S.prefixMass n s) •
      S.law.map (Prod.mk s))) = _
    rw [integral_finsetSum_measure hintP, prefixEntropy, ← sum_neg_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (S.prefixMass_nonneg n s),
      integral_map measurable_prodMk_left.aemeasurable hP.aestronglyMeasurable]
    simp [prior, Real.negMulLog, smul_eq_mul]
  have hcost : (∫ z, cost z ∂μ) = S.posteriorEntropy n := by
    change (∫ z, cost z ∂(∑ s ∈ S.prefixValues n, ENNReal.ofReal (S.prefixMass n s) •
      S.law.map (Prod.mk s))) = _
    rw [integral_finsetSum_measure hintC, posteriorEntropy]
    have hint (s) (hs : s ∈ S.prefixValues n) :
        Integrable (fun x => (S.jointDensity n s x : ℝ) * S.posteriorCost n s x) volume := by
      have hp' := S.posterior_integrable h hs
      rw [← S.withDensity_jointDensity h] at hp'
      simpa only [NNReal.smul_def, smul_eq_mul] using
        (integrable_withDensity_iff_integrable_smul (S.measurable_jointDensity n s)).mp hp'
    rw [integral_congr_ae (f := fun x => massEntropy (S.prefixValues n)
        (fun s => (S.jointDensity n s x : ℝ))) (g := fun x =>
          ∑ s ∈ S.prefixValues n, (S.jointDensity n s x : ℝ) * S.posteriorCost n s x)
      (by
        filter_upwards [S.ae_sum_jointDensity h n] with x hx
        unfold massEntropy posteriorCost
        rw [← hx]
        simp only [NNReal.coe_sum]), integral_finsetSum _ hint]
    refine sum_congr rfl fun s _ => ?_
    change _ = ∫ x, S.jointDensity n s x • S.posteriorCost n s x ∂volume
    rw [← integral_withDensity_eq_integral_smul (S.measurable_jointDensity n s), S.withDensity_jointDensity h,
      integral_smul_measure, integral_smul_measure,
      integral_map measurable_prodMk_left.aemeasurable hC.aestronglyMeasurable,
      affinePart, integral_map (S.measurable_affine n s).aemeasurable
        (S.measurable_posteriorCost n s).aestronglyMeasurable]
    rfl
  linarith

/-- Shannon entropy of the entire initial word, before aggregating overlaps. -/
def prefixWordEntropy (n : ℕ) : ℝ :=
  ∑ w : Fin n → S.scores, Real.negMulLog (S.wordWeight n w)

/-- Conditional entropy of the initial word given the infinite sum. -/
def prefixWordPosteriorEntropy (n : ℕ) : ℝ :=
  ∫ x, massEntropy (univ : Finset (Fin n → S.scores))
    (fun w => S.wordWeight n w * (S.affineDensity n (S.prefixSum n w) x : ℝ)) ∂volume

private theorem affineDensity_integral_one (h : S.law ≪ volume) (n : ℕ) (s : ℝ) :
    Integrable (fun x => (S.affineDensity n s x : ℝ)) volume ∧
      (∫ x, (S.affineDensity n s x : ℝ) ∂volume) = 1 := by
  have h1 : Integrable (fun _ : ℝ => (1 : ℝ))
      (volume.withDensity fun x => (S.affineDensity n s x : ℝ≥0∞)) := by
    rw [S.withDensity_affineDensity h]
    exact integrable_const _
  have he := (integrable_withDensity_iff_integrable_smul (S.measurable_affineDensity n s)).mp h1
  have hI := integral_withDensity_eq_integral_smul (μ := volume)
    (S.measurable_affineDensity n s) (fun _ => (1 : ℝ))
  have : IsProbabilityMeasure (S.affinePart n s S.law) :=
    Measure.isProbabilityMeasure_map (S.measurable_affine n s).aemeasurable
  rw [S.withDensity_affineDensity h, integral_const] at hI
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one,
    NNReal.smul_def, smul_eq_mul, mul_one] at hI
  simp only [NNReal.smul_def, smul_eq_mul, mul_one] at he
  exact ⟨he, hI.symm⟩

/-- Equation (2) for the original prefix word. Grouping by the prefix value
subtracts the same within-fiber entropy before and after observing the sum. -/
theorem prefixWord_mutualInformation_eq (h : S.law ≪ volume) (n : ℕ) :
    S.prefixWordEntropy n - S.prefixWordPosteriorEntropy n = (n : ℝ) * S.chi := by
  classical
  let I : Finset (Fin n → S.scores) := univ
  let J := S.prefixValues n
  let F := S.prefixSum n
  let p := S.wordWeight n
  let C (s : ℝ) := massEntropy (I.filter (fun w => F w = s)) p
  have hm (w : Fin n → S.scores) (_ : w ∈ I) : F w ∈ J := mem_image_of_mem _ (mem_univ _)
  have hp (w : Fin n → S.scores) (_ : w ∈ I) : 0 ≤ p w := S.wordWeight_nonneg n w
  have hp0 (s : ℝ) : (∑ w ∈ I.filter (fun w => F w = s), p w) = S.prefixMass n s := rfl
  have hprior : S.prefixWordEntropy n = S.prefixEntropy n + ∑ s ∈ J, C s := by
    have he := massEntropy_fibers I J F p hm hp
    have hsum : (∑ w ∈ I, p w) = 1 := S.sum_wordWeight n
    rw [massEntropy_eq_sub I p hp, hsum, Real.negMulLog_one, sub_zero] at he
    simp only [hp0] at he
    rw [massEntropy_eq_sub J (S.prefixMass n) (fun s _ => S.prefixMass_nonneg n s),
      show (∑ s ∈ J, S.prefixMass n s) = 1 from S.sum_prefixMass n,
      Real.negMulLog_one, sub_zero] at he
    exact he
  have hpoint (x : ℝ) :
      massEntropy I (fun w => p w * (S.affineDensity n (F w) x : ℝ)) =
        massEntropy J (fun s => (S.jointDensity n s x : ℝ)) +
          ∑ s ∈ J, C s * (S.affineDensity n s x : ℝ) := by
    have hh (s : ℝ) (w : Fin n → S.scores) (hw : w ∈ I.filter (fun w => F w = s)) :
        p w * (S.affineDensity n (F w) x : ℝ) = (S.affineDensity n s x : ℝ) * p w := by
      rw [(mem_filter.mp hw).2, mul_comm]
    have hc (s : ℝ) :
        (∑ w ∈ I.filter (fun w => F w = s), p w * (S.affineDensity n (F w) x : ℝ)) =
          (S.jointDensity n s x : ℝ) := by
      rw [sum_congr rfl (hh s), ← mul_sum, hp0, jointDensity, NNReal.coe_mul,
        Real.coe_toNNReal _ (S.prefixMass_nonneg n s), mul_comm]
    have he (s : ℝ) :
        massEntropy (I.filter (fun w => F w = s)) (fun w => p w * (S.affineDensity n (F w) x : ℝ)) =
          C s * (S.affineDensity n s x : ℝ) := by
      unfold massEntropy C
      have hs := sum_congr rfl (hh s)
      dsimp only
      rw [hs]
      calc
        _ = ∑ w ∈ I.filter (fun w => F w = s), (S.affineDensity n s x : ℝ) * p w *
            Real.log ((∑ v ∈ I.filter (fun w => F w = s), (S.affineDensity n s x : ℝ) * p v) /
              ((S.affineDensity n s x : ℝ) * p w)) := by
          refine sum_congr rfl fun w hw => ?_
          rw [hh s w hw]
        _ = _ := by
          change massEntropy (I.filter (fun w => F w = s))
            (fun w => (S.affineDensity n s x : ℝ) * p w) = _
          rw [massEntropy_scale, mul_comm]
    rw [massEntropy_fibers I J F _ hm (fun w hw => mul_nonneg (hp w hw) (NNReal.coe_nonneg _))]
    simp only [hc, he]
  have hpost : S.prefixWordPosteriorEntropy n = S.posteriorEntropy n + ∑ s ∈ J, C s := by
    have hint (s : ℝ) (_ : s ∈ J) :=
      (S.affineDensity_integral_one h n s).1.const_mul (C s)
    change (∫ x, massEntropy I (fun w => p w * (S.affineDensity n (F w) x : ℝ)) ∂volume) = _
    have hfun := funext hpoint
    rw [hfun, posteriorEntropy]
    rw [integral_add (S.integrable_posteriorEntropy h n) (integrable_finsetSum J hint),
      integral_finsetSum J hint]
    congr 1
    refine sum_congr rfl fun s _ => ?_
    rw [integral_const_mul, (S.affineDensity_integral_one h n s).2, mul_one]
  rw [hprior, hpost]
  linarith [S.prefixEntropy_sub_posteriorEntropy h n]

end
end RationalSelfSimilarMeasures.System
