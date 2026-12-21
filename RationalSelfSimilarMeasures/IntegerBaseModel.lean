import RationalSelfSimilarMeasures.ExternalResults
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Subadditive
import Mathlib.Data.Int.Interval
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProductMeasure

/-!
# Integer-base self-similar measures (`r = 1 / b`, `b ≥ 2`): model, entropy upper bound, pure type

This module defines:
- `HasEssentiallyBoundedDensity`, together with its elementary consequences for probability
  measures (`HasEssentiallyBoundedDensity → HasSquareIntegrableDensity → HasDensity → ≪ volume`)
  without any external Fourier criterion;
- `IntegerBaseSystem`, keeping the existing noninteger-base `System` untouched;
- subadditivity and Fekete convergence of `prefixEntropy` to `h`;
- Main Lemma 1: `h ≤ χ = log b`;
- iterated self-similarity and pure type (`law ≪ volume ∨ law ⟂ₘ volume`).
-/

open scoped BigOperators ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory Finset Topology

namespace RationalSelfSimilarMeasures

noncomputable section

/-! ### Essentially bounded (`L^∞`) Lebesgue density and its consequences -/

/-- A measurable nonnegative Lebesgue density belonging to `L^∞(volume)`. -/
def HasEssentiallyBoundedDensity (μ : Measure ℝ) : Prop :=
  ∃ f : ℝ → ℝ≥0,
    Measurable f ∧
    MemLp (fun x => (f x : ℝ)) ⊤ volume ∧
    volume.withDensity (fun x => (f x : ℝ≥0∞)) = μ

/-- If a finite measure is bounded above by a constant multiple of Lebesgue measure, it admits an
essentially bounded (`L^∞`) Lebesgue density. -/
theorem hasEssentiallyBoundedDensity_of_le_smul_volume {μ : Measure ℝ} [IsFiniteMeasure μ]
    {M : ℝ≥0} (hle : μ ≤ (M : ℝ≥0∞) • (volume : Measure ℝ)) :
    HasEssentiallyBoundedDensity μ := by
  have hac : μ ≪ volume := Measure.absolutelyContinuous_of_le_smul hle
  have hwd : volume.withDensity (μ.rnDeriv volume) = μ := Measure.withDensity_rnDeriv_eq μ volume hac
  have hfinite_rn : ∀ᵐ x ∂volume, μ.rnDeriv volume x ≤ (M : ℝ≥0∞) := by
    rw [ae_iff]
    let E : ℕ → Set ℝ := fun n =>
      {x : ℝ | (M : ℝ≥0∞) + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ μ.rnDeriv volume x} ∩
        Set.Icc (-(n : ℝ)) (n : ℝ)
    have hsub : {x : ℝ | ¬ μ.rnDeriv volume x ≤ (M : ℝ≥0∞)} ⊆ ⋃ n : ℕ, E n := by
      intro x hx
      simp only [Set.mem_ofPred_eq, not_le] at hx
      obtain ⟨k, hk⟩ := exists_nat_gt |x|
      by_cases htop : μ.rnDeriv volume x = ⊤
      · refine Set.mem_iUnion.mpr ⟨k, ?_, ?_⟩
        · simp [htop]
        · exact abs_le.mp hk.le
      · have hpos : 0 < (μ.rnDeriv volume x).toReal - (M : ℝ) := by
          have hlt := (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top htop).mpr hx
          rw [ENNReal.coe_toReal] at hlt
          linarith
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
        let n := max k m
        refine Set.mem_iUnion.mpr ⟨n, ?_, ?_⟩
        · change (M : ℝ≥0∞) + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ μ.rnDeriv volume x
          have hstep : (M : ℝ) + 1 / ((n : ℝ) + 1) ≤ (μ.rnDeriv volume x).toReal := by
            have hmle : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
              apply one_div_le_one_div_of_le (by positivity)
              have : m ≤ n := le_max_right k m
              exact_mod_cast Nat.add_le_add_right this 1
            linarith
          have hcast : (M : ℝ≥0∞) + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ =
              ENNReal.ofReal ((M : ℝ) + 1 / ((n : ℝ) + 1)) := by
            rw [ENNReal.ofReal_add (NNReal.coe_nonneg M) (by positivity),
              ENNReal.ofReal_coe_nnreal, one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
            simp [ENNReal.ofReal_add, ENNReal.ofReal_natCast]
          rw [hcast, ← ENNReal.ofReal_toReal htop]
          exact ENNReal.ofReal_le_ofReal hstep
        · have hkn : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_left k m)
          exact abs_le.mp (hk.le.trans hkn)
    refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
    have hE_meas : MeasurableSet (E n) :=
      (measurableSet_le measurable_const (Measure.measurable_rnDeriv μ volume)).inter
        measurableSet_Icc
    have hE_fin : volume (E n) ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
        (measure_mono Set.inter_subset_right)
    have hlow : ((M : ℝ≥0∞) + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) * volume (E n) ≤ μ (E n) := by
      rw [← hwd, withDensity_apply _ hE_meas]
      calc
        ((M : ℝ≥0∞) + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) * volume (E n)
            = ∫⁻ _ in E n, ((M : ℝ≥0∞) + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ∂volume := by
              rw [setLIntegral_const]
        _ ≤ ∫⁻ x in E n, μ.rnDeriv volume x ∂volume :=
            setLIntegral_mono' hE_meas fun x hx => hx.1
    have hhigh : μ (E n) ≤ (M : ℝ≥0∞) * volume (E n) := by
      simpa [Measure.smul_apply] using hle (E n)
    have hcomb := hlow.trans hhigh
    rw [add_mul] at hcomb
    by_contra hne
    have hmul_ne : (M : ℝ≥0∞) * volume (E n) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top hE_fin
    have hzero : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * volume (E n) = 0 := by
      have hle0 : (M : ℝ≥0∞) * volume (E n) + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * volume (E n) ≤
          (M : ℝ≥0∞) * volume (E n) + 0 := by simpa using hcomb
      exact le_antisymm ((ENNReal.add_le_add_iff_left hmul_ne).mp hle0) zero_le
    have hinv_ne : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≠ 0 :=
      ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    exact hne ((mul_eq_zero.mp hzero).resolve_left hinv_ne)
  let f : ℝ → ℝ≥0 := fun x => (μ.rnDeriv volume x).toNNReal
  refine ⟨f, (Measure.measurable_rnDeriv μ volume).ennreal_toNNReal, ?_, ?_⟩
  · refine memLp_top_of_bound (Measurable.aestronglyMeasurable
      (by fun_prop)) (M : ℝ) ?_
    filter_upwards [hfinite_rn] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
    have hle' : f x ≤ M := by
      have := (ENNReal.toNNReal_le_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top hx)
        ENNReal.coe_ne_top).mpr hx
      simpa [f] using this
    exact_mod_cast hle'
  · have hae : (fun x => (f x : ℝ≥0∞)) =ᵐ[volume] μ.rnDeriv volume := by
      filter_upwards [hfinite_rn] with x hx
      exact ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top hx)
    rw [withDensity_congr_ae hae, hwd]

/-- For a probability measure, an `L^∞` density automatically lies in `L^2` (no Fourier
criterion needed, because `∫ f^2 ≤ M ∫ f = M`). -/
theorem HasEssentiallyBoundedDensity.hasSquareIntegrableDensity {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h : HasEssentiallyBoundedDensity μ) :
    HasSquareIntegrableDensity μ := by
  rcases h with ⟨f, hf_meas, hf_top, hdens⟩
  refine ⟨f, hf_meas, ?_, hdens⟩
  have h_ae_meas : AEStronglyMeasurable (fun x => (f x : ℝ)) volume :=
    (by fun_prop : Measurable fun x => (f x : ℝ)).aestronglyMeasurable
  -- Obtain a finite essential upper bound `M` on `f`.
  have h_ne_top : eLpNorm (fun x => (f x : ℝ)) ⊤ volume ≠ ⊤ := hf_top.eLpNorm_ne_top
  let M : ℝ≥0∞ := eLpNorm (fun x => (f x : ℝ)) ⊤ volume
  have hae_le : ∀ᵐ x ∂volume, (f x : ℝ≥0∞) ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := fun x => (f x : ℝ)) (μ := volume)] with x hx
    simpa [M, eLpNorm_exponent_top, Real.enorm_eq_ofReal (NNReal.coe_nonneg (f x)),
      ENNReal.ofReal_coe_nnreal] using hx
  -- Compute `∫⁻ f = 1`.
  have hint_one : ∫⁻ x, (f x : ℝ≥0∞) ∂volume = 1 := by
    have h1 := congrArg (fun ν : Measure ℝ => ν Set.univ) hdens
    simpa [withDensity_apply _ MeasurableSet.univ] using h1
  -- Show `∫⁻ (f x)^2 ≤ M * 1 < ⊤`, hence `MemLp f 2 volume`.
  have hsq_lt : ∫⁻ x, ‖(f x : ℝ)‖ₑ ^ (2 : ℝ) ∂volume < ⊤ := by
    have hle : ∫⁻ x, ‖(f x : ℝ)‖ₑ ^ (2 : ℝ) ∂volume ≤ ∫⁻ x, M * (f x : ℝ≥0∞) ∂volume := by
      refine lintegral_mono_ae ?_
      filter_upwards [hae_le] with x hx
      rw [Real.enorm_eq_ofReal (NNReal.coe_nonneg (f x)), ENNReal.ofReal_coe_nnreal,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, pow_two]
      exact mul_le_mul_left hx (f x : ℝ≥0∞)
    refine lt_of_le_of_lt hle ?_
    rw [lintegral_const_mul' M _ h_ne_top, hint_one, mul_one]
    exact lt_top_iff_ne_top.mpr h_ne_top
  refine ⟨h_ae_meas, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
  simpa using hsq_lt

/-- Every `L^2` density gives a Lebesgue-absolutely continuous measure. -/
theorem HasSquareIntegrableDensity.absolutelyContinuous' {μ : Measure ℝ}
    (h : HasSquareIntegrableDensity μ) : μ ≪ volume := by
  rcases h with ⟨f, _, _, hf⟩
  rw [← hf]
  exact withDensity_absolutelyContinuous _ _

/-- Every `L^∞` density gives a Lebesgue-absolutely continuous measure. -/
theorem HasEssentiallyBoundedDensity.absolutelyContinuous {μ : Measure ℝ}
    (h : HasEssentiallyBoundedDensity μ) : μ ≪ volume := by
  rcases h with ⟨f, _, _, hf⟩
  rw [← hf]
  exact withDensity_absolutelyContinuous _ _

/-- Pull back an `L^∞` density along a nonzero linear scaling `x ↦ c * x`. -/
theorem hasEssentiallyBoundedDensity_of_map_mul {μ : Measure ℝ} {c : ℝ} (hc : c ≠ 0)
    (h : HasEssentiallyBoundedDensity (μ.map (fun x => c * x))) :
    HasEssentiallyBoundedDensity μ := by
  rcases h with ⟨g, hg_meas, hg_top, hdens⟩
  let cNN : ℝ≥0 := Real.toNNReal |c|
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  have hcNN_pos : (0 : ℝ≥0) < cNN := Real.toNNReal_pos.mpr hc_pos
  have hcNN_coe : (cNN : ℝ) = |c| := Real.coe_toNNReal |c| (abs_nonneg c)
  let f : ℝ → ℝ≥0 := fun x => cNN * g (c * x)
  have hf_meas : Measurable f :=
    measurable_const.mul (hg_meas.comp (measurable_const.mul measurable_id))
  refine ⟨f, hf_meas, ?_, ?_⟩
  · -- `L^∞` bound: if `|g| ≤ M` a.e., then `|cNN * g(c*x)| ≤ |c| * M` a.e.
    have hM_ne : eLpNorm (fun y => (g y : ℝ)) ⊤ volume ≠ ⊤ := hg_top.eLpNorm_ne_top
    let M : ℝ := (eLpNorm (fun y => (g y : ℝ)) ⊤ volume).toReal
    have hg_le : ∀ᵐ y ∂volume, (g y : ℝ) ≤ M := by
      filter_upwards [ae_le_eLpNormEssSup (f := fun y => (g y : ℝ)) (μ := volume)] with y hy
      have hy' : ENNReal.ofReal (g y : ℝ) ≤ eLpNorm (fun z => (g z : ℝ)) ⊤ volume := by
        simpa [eLpNorm_exponent_top, Real.enorm_eq_ofReal (NNReal.coe_nonneg (g y))] using hy
      have h1 := ENNReal.toReal_mono hM_ne hy'
      rwa [ENNReal.toReal_ofReal (NNReal.coe_nonneg (g y))] at h1
    have hcomp_le : ∀ᵐ x ∂volume, (g (c * x) : ℝ) ≤ M := by
      have hmap_ac : (volume.map (fun x : ℝ => c * x)) ≪ volume := by
        rw [Real.map_volume_mul_left hc]
        exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
      exact ae_of_ae_map (measurable_const.mul measurable_id).aemeasurable (hmap_ac hg_le)
    refine memLp_top_of_bound (by fun_prop : Measurable fun x => (f x : ℝ)).aestronglyMeasurable
      (|c| * M) ?_
    filter_upwards [hcomp_le] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
    change (cNN : ℝ) * (g (c * x) : ℝ) ≤ |c| * M
    rw [hcNN_coe]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg c)
  · -- Verify `volume.withDensity f = μ`.
    ext s hs
    rw [withDensity_apply _ hs]
    let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.mulLeft₀ c hc
    have he_fun : (e : ℝ → ℝ) = fun x => c * x := rfl
    have hpre : μ s = (μ.map (fun x => c * x)) (e '' s) := by
      have hset : e ⁻¹' (e '' s) = s := e.preimage_image s
      have hs' : MeasurableSet (e '' s) := e.measurableSet_image.mpr hs
      rw [← he_fun, Measure.map_apply e.measurable hs', hset]
    rw [hpre, ← hdens, withDensity_apply _ (e.measurableSet_image.mpr hs)]
    have hscale : volume.map (fun x : ℝ => c * x) =
        ENNReal.ofReal (|c|⁻¹) • (volume : Measure ℝ) := by
      simpa [abs_inv] using Real.map_volume_mul_left hc
    have hmul_lint : ∫⁻ y in e '' s, (g y : ℝ≥0∞) ∂(volume.map (fun x : ℝ => c * x)) =
        ENNReal.ofReal (|c|⁻¹) * ∫⁻ y in e '' s, (g y : ℝ≥0∞) ∂volume := by
      rw [hscale, Measure.restrict_smul, lintegral_smul_measure]
      rfl
    have hmap_lint : ∫⁻ y in e '' s, (g y : ℝ≥0∞) ∂(volume.map (fun x : ℝ => c * x)) =
        ∫⁻ x in s, (g (c * x) : ℝ≥0∞) ∂volume := by
      rw [← he_fun, setLIntegral_map (e.measurableSet_image.mpr hs)
        (by fun_prop) e.measurable]
      have hset : e ⁻¹' (e '' s) = s := e.preimage_image s
      rw [hset]
      rfl
    have hmul_eq : ∫⁻ x in s, (f x : ℝ≥0∞) ∂volume =
        ENNReal.ofReal |c| * ∫⁻ x in s, (g (c * x) : ℝ≥0∞) ∂volume := by
      have hf_eq : ∀ x, (f x : ℝ≥0∞) = ENNReal.ofReal |c| * (g (c * x) : ℝ≥0∞) := fun x => by
        dsimp [f]
        rw [← ENNReal.ofReal_coe_nnreal, hcNN_coe]
      simp_rw [hf_eq]
      exact lintegral_const_mul _ (by fun_prop)
    rw [hmul_eq, ← hmap_lint, hmul_lint, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg c),
      mul_inv_cancel₀ hc_pos.ne', ENNReal.ofReal_one, one_mul]

/-! ### Integer-base self-similar system (`r = 1 / b`, `b ≥ 2`) -/

/-- An integer-base self-similar system with contraction `1 / b` (`b ≥ 2`) and a finite
distribution on rational scores. -/
structure IntegerBaseSystem where
  b : ℕ
  one_lt_b : 1 < b
  scores : Finset ℚ
  weights : PMF scores

namespace IntegerBaseSystem

variable (S : IntegerBaseSystem)

/-- Contraction ratio `1 / b`. -/
def r : ℝ := (1 : ℝ) / S.b

/-- Expansion exponent `χ = log b`, with natural logarithms. -/
def chi : ℝ := Real.log (S.b : ℝ)

theorem b_pos : 0 < S.b := Nat.zero_lt_of_lt S.one_lt_b

theorem r_pos : 0 < S.r := div_pos zero_lt_one (Nat.cast_pos.mpr S.b_pos)

theorem r_lt_one : S.r < 1 := by
  rw [r, div_lt_one (Nat.cast_pos.mpr S.b_pos)]
  exact_mod_cast S.one_lt_b

theorem chi_pos : 0 < S.chi :=
  Real.log_pos (by exact_mod_cast S.one_lt_b)

/-- The sample space measure of independent draws from the score distribution. -/
def scoreMeasure : Measure (ℕ → S.scores) :=
  Measure.infinitePi (fun _ => S.weights.toMeasure)

instance : IsProbabilityMeasure S.scoreMeasure := by
  unfold scoreMeasure
  infer_instance

/-- The random series `∑_{j=0}^∞ b^{-j} D_j`. -/
def randomSum (d : ℕ → S.scores) : ℝ :=
  ∑' j, S.r ^ j * ((d j : ℚ) : ℝ)

theorem summable_randomSum (d : ℕ → S.scores) :
    Summable (fun j => S.r ^ j * ((d j : ℚ) : ℝ)) := by
  let C : ℝ := ∑ q ∈ S.scores, |(q : ℝ)|
  have hg := (summable_geometric_of_lt_one S.r_pos.le S.r_lt_one).mul_right C
  refine Summable.of_norm_bounded hg fun j => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg S.r_pos.le _)]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun q : ℚ => |(q : ℝ)|)
      (fun _ _ => abs_nonneg _) (d j).property) (pow_nonneg S.r_pos.le _)

theorem measurable_randomSum : Measurable S.randomSum := by
  refine Measurable.tsum fun j => measurable_const.mul ?_
  exact (Measurable.of_discrete (f := fun d : S.scores => ((d : ℚ) : ℝ))).comp
    (measurable_pi_apply j)

/-- The law of `∑ j, b^{-j} D_j` for IID scores `D_j`. -/
def law : Measure ℝ := S.scoreMeasure.map S.randomSum

instance : IsProbabilityMeasure S.law :=
  Measure.isProbabilityMeasure_map S.measurable_randomSum.aemeasurable

/-- A Lebesgue probability density, represented by a measurable nonnegative function. -/
def HasDensity : Prop :=
  ∃ f : ℝ → ℝ≥0∞, Measurable f ∧ volume.withDensity f = S.law

theorem hasDensity_iff_absolutelyContinuous :
    S.HasDensity ↔ S.law ≪ volume := by
  constructor
  · rintro ⟨f, _, hf⟩
    rw [← hf]
    exact withDensity_absolutelyContinuous _ _
  · intro h
    exact ⟨S.law.rnDeriv volume, Measure.measurable_rnDeriv _ _,
      Measure.withDensity_rnDeriv_eq _ _ h⟩

/-- First `n` scores, summed with powers of `1 / b`. -/
def prefixSum (n : ℕ) (word : Fin n → S.scores) : ℝ :=
  ∑ j : Fin n, S.r ^ (j : ℕ) * ((word j : ℚ) : ℝ)

/-- Point probability of a length-`n` word. -/
def wordWeight (n : ℕ) (word : Fin n → S.scores) : ℝ :=
  ∏ j, (S.weights (word j)).toReal

/-- Finite set of prefix values, with exact overlaps aggregated. -/
def prefixValues (n : ℕ) : Finset ℝ :=
  Finset.univ.image (S.prefixSum n)

/-- Point mass of the finite sum, including all words giving the same value. -/
def prefixMass (n : ℕ) (x : ℝ) : ℝ :=
  ∑ word with S.prefixSum n word = x, S.wordWeight n word

/-- Values of positive mass in the finite prefix law. -/
def prefixSupport (n : ℕ) : Finset ℝ :=
  (S.prefixValues n).filter fun x => 0 < S.prefixMass n x

/-- Shannon entropy of the aggregated finite partial sum. -/
def prefixEntropy (n : ℕ) : ℝ :=
  ∑ x ∈ S.prefixValues n, Real.negMulLog (S.prefixMass n x)

/-- The Shannon entropy rate, defined as the infimum over positive lengths. -/
def h : ℝ :=
  sInf ((fun n : ℕ => S.prefixEntropy n / n) '' Set.Ici 1)

/-! ### Basic finite-entropy and subadditivity properties -/

private theorem negMulLog_sum_le {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hn : ∀ i ∈ s, 0 ≤ w i) :
    Real.negMulLog (∑ i ∈ s, w i) ≤ ∑ i ∈ s, Real.negMulLog (w i) := by
  let W := ∑ i ∈ s, w i
  change Real.negMulLog W ≤ _
  calc
    Real.negMulLog W = ∑ i ∈ s, -w i * Real.log W := by
      rw [← sum_mul, sum_neg_distrib]
      rfl
    _ ≤ _ := sum_le_sum fun i hi => ?_
  change -w i * Real.log W ≤ -w i * Real.log (w i)
  by_cases hz : w i = 0
  · simp [hz]
  have hw : 0 < w i := lt_of_le_of_ne (hn i hi) (Ne.symm hz)
  have hle : w i ≤ W := single_le_sum hn hi
  exact mul_le_mul_of_nonpos_left (Real.log_le_log hw hle) (neg_nonpos.mpr hw.le)

private theorem entropy_image_le {ι κ : Type*} [DecidableEq κ]
    (s : Finset ι) (f : ι → κ) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∑ x ∈ s.image f, Real.negMulLog (∑ i ∈ s.filter (fun i => f i = x), w i)
      ≤ ∑ i ∈ s, Real.negMulLog (w i) := by
  calc
    _ ≤ ∑ x ∈ s.image f, ∑ i ∈ s.filter (fun i => f i = x), Real.negMulLog (w i) :=
      sum_le_sum fun x _ => negMulLog_sum_le _ _ fun i hi => hw i (mem_filter.mp hi).1
    _ = _ := sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem f hi) _

private theorem entropy_sum_le_log_card {ι : Type*} (I : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ I, 0 ≤ p i) (hsum : ∑ i ∈ I, p i = 1) {C : ℕ} (hIC : I.card ≤ C) :
    (∑ i ∈ I, Real.negMulLog (p i)) ≤ Real.log C := by
  have hI : I.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty.mp hne, sum_empty] at hsum
    exact zero_ne_one hsum
  let k : ℝ := I.card
  have hk : 0 < k := Nat.cast_pos.mpr (card_pos.mpr hI)
  have hk' : k ≠ 0 := hk.ne'
  have wsum : ∑ _i ∈ I, k⁻¹ = 1 := by
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hk']
  have hj := Real.concaveOn_negMulLog.le_map_sum (t := I) (w := fun _ => k⁻¹)
    (p := p) (fun _ _ => inv_nonneg.mpr hk.le) wsum hp
  simp only [smul_eq_mul, ← mul_sum, hsum, mul_one] at hj
  change k⁻¹ * (∑ i ∈ I, Real.negMulLog (p i)) ≤ Real.negMulLog k⁻¹ at hj
  rw [Real.negMulLog, Real.log_inv] at hj
  have h1 : ∑ i ∈ I, Real.negMulLog (p i) ≤ Real.log k := by
    have hh := mul_le_mul_of_nonneg_left hj hk.le
    rw [← mul_assoc, mul_inv_cancel₀ hk', one_mul] at hh
    have hr : k * (-k⁻¹ * -Real.log k) = Real.log k := by
      field_simp [hk']
    exact hr ▸ hh
  exact h1.trans (Real.log_le_log hk (Nat.cast_le.mpr hIC))

theorem sum_weights_toReal : ∑ x : S.scores, (S.weights x).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun x _ => S.weights.apply_ne_top x),
    ← tsum_fintype (L := SummationFilter.unconditional _) (fun x : S.scores => S.weights x),
    S.weights.tsum_coe, ENNReal.toReal_one]

theorem wordWeight_nonneg (n : ℕ) (word : Fin n → S.scores) :
    0 ≤ S.wordWeight n word :=
  prod_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem sum_wordWeight (n : ℕ) : ∑ word, S.wordWeight n word = 1 := by
  have hp : Fintype.piFinset (fun _ : Fin n => (univ : Finset S.scores)) = univ := by
    ext
    simp
  unfold wordWeight
  rw [← hp, Finset.sum_prod_piFinset (ι := Fin n) univ
    (fun (_ : Fin n) (x : S.scores) => (S.weights x).toReal)]
  simp only [S.sum_weights_toReal, Finset.prod_const_one]

theorem prefixMass_nonneg (n : ℕ) (x : ℝ) : 0 ≤ S.prefixMass n x :=
  sum_nonneg fun _ _ => S.wordWeight_nonneg _ _

theorem sum_prefixMass (n : ℕ) : ∑ x ∈ S.prefixValues n, S.prefixMass n x = 1 := by
  unfold prefixValues prefixMass
  rw [sum_fiberwise_of_maps_to (fun w hw => mem_image_of_mem (S.prefixSum n) hw)]
  exact S.sum_wordWeight n

theorem prefixMass_le_one {n : ℕ} {x : ℝ} (hx : x ∈ S.prefixValues n) :
    S.prefixMass n x ≤ 1 := by
  rw [← S.sum_prefixMass n]
  exact single_le_sum (fun y _ => S.prefixMass_nonneg n y) hx

theorem prefixEntropy_nonneg (n : ℕ) : 0 ≤ S.prefixEntropy n :=
  sum_nonneg fun x hx => Real.negMulLog_nonneg (S.prefixMass_nonneg n x)
    (S.prefixMass_le_one hx)

theorem prefixEntropy_le_log_card_values (n : ℕ) :
    S.prefixEntropy n ≤ Real.log (S.prefixValues n).card :=
  entropy_sum_le_log_card (S.prefixValues n) (S.prefixMass n)
    (fun x _ => S.prefixMass_nonneg n x) (S.sum_prefixMass n) le_rfl

theorem prefixSum_append {n m : ℕ} (u : Fin n → S.scores) (v : Fin m → S.scores) :
    S.prefixSum (n + m) (Fin.append u v) = S.prefixSum n u + S.r ^ n * S.prefixSum m v := by
  simp only [prefixSum, Fin.sum_univ_add, Fin.val_castAdd, Fin.append_left,
    Fin.val_natAdd, Fin.append_right, pow_add, mul_assoc, mul_sum]

theorem wordWeight_append {n m : ℕ} (u : Fin n → S.scores) (v : Fin m → S.scores) :
    S.wordWeight (n + m) (Fin.append u v) = S.wordWeight n u * S.wordWeight m v := by
  simp only [wordWeight, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

/-- Combining two consecutive partial sums into one value. -/
def combine (n : ℕ) (xy : ℝ × ℝ) : ℝ := xy.1 + S.r ^ n * xy.2

theorem prefixValues_add (n m : ℕ) :
    S.prefixValues (n + m) = ((S.prefixValues n) ×ˢ (S.prefixValues m)).image (S.combine n) := by
  ext z
  simp only [prefixValues, mem_image, mem_univ, true_and, mem_product, Prod.exists]
  constructor
  · rintro ⟨word, rfl⟩
    obtain ⟨⟨u, v⟩, rfl⟩ := (Fin.appendEquiv n m).surjective word
    exact ⟨_, _, ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩, (S.prefixSum_append u v).symm⟩
  · rintro ⟨x, y, ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩, rfl⟩
    exact ⟨Fin.append u v, S.prefixSum_append u v⟩

theorem prefixMass_add (n m : ℕ) (z : ℝ) :
    S.prefixMass (n + m) z =
      ∑ xy ∈ ((S.prefixValues n) ×ˢ (S.prefixValues m)).filter (fun xy => S.combine n xy = z),
        S.prefixMass n xy.1 * S.prefixMass m xy.2 := by
  classical
  simp only [sum_filter, prefixMass]
  rw [← (Fin.appendEquiv n m).sum_comp
    (fun word => if S.prefixSum (n + m) word = z then S.wordWeight (n + m) word else 0)]
  change (∑ uv : (Fin n → S.scores) × (Fin m → S.scores),
    if S.prefixSum (n + m) (Fin.append uv.1 uv.2) = z
    then S.wordWeight (n + m) (Fin.append uv.1 uv.2) else 0) = _
  simp only [prefixSum_append, wordWeight_append]
  let f := fun uv : (Fin n → S.scores) × (Fin m → S.scores) =>
    (S.prefixSum n uv.1, S.prefixSum m uv.2)
  have hf : ∀ uv ∈ (univ : Finset ((Fin n → S.scores) × (Fin m → S.scores))),
      f uv ∈ S.prefixValues n ×ˢ S.prefixValues m :=
    fun uv _ => mem_product.mpr ⟨mem_image_of_mem _ (mem_univ uv.1),
      mem_image_of_mem _ (mem_univ uv.2)⟩
  rw [← sum_fiberwise_of_maps_to hf]
  refine sum_congr rfl fun xy _ => ?_
  have hfilter :
      univ.filter (fun uv => f uv = xy) =
        (univ.filter (fun u => S.prefixSum n u = xy.1)) ×ˢ
          (univ.filter (fun v => S.prefixSum m v = xy.2)) := by
    ext uv
    simp [f, Prod.ext_iff]
  rw [hfilter]
  have hchange (uv) (huv : uv ∈
      (univ.filter (fun u => S.prefixSum n u = xy.1)) ×ˢ
        (univ.filter (fun v => S.prefixSum m v = xy.2))) :
      (if S.prefixSum n uv.1 + S.r ^ n * S.prefixSum m uv.2 = z
        then S.wordWeight n uv.1 * S.wordWeight m uv.2 else 0) =
      if S.combine n xy = z then S.wordWeight n uv.1 * S.wordWeight m uv.2 else 0 := by
    obtain ⟨hu, hv⟩ := mem_product.mp huv
    have hu' := (mem_filter.mp hu).2
    have hv' := (mem_filter.mp hv).2
    by_cases he : S.combine n xy = z <;> simp [hu', hv', combine] at he ⊢ <;> simp [he]
  rw [sum_congr rfl hchange]
  split_ifs
  · simpa only [← sum_filter] using
      (show ∑ uv ∈ (univ.filter (fun u => S.prefixSum n u = xy.1)) ×ˢ
          (univ.filter (fun v => S.prefixSum m v = xy.2)),
          S.wordWeight n uv.1 * S.wordWeight m uv.2 =
        (∑ u with S.prefixSum n u = xy.1, S.wordWeight n u) *
          ∑ v with S.prefixSum m v = xy.2, S.wordWeight m v by
        rw [sum_product, sum_mul_sum])
  · simp

/-- Shannon entropy of aggregated partial sums is subadditive. -/
theorem prefixEntropy_subadditive : Subadditive S.prefixEntropy := by
  classical
  intro n m
  unfold prefixEntropy
  rw [S.prefixValues_add n m]
  simp_rw [S.prefixMass_add n m]
  refine (entropy_image_le _ (S.combine n) _ (fun xy _ => mul_nonneg
    (S.prefixMass_nonneg n xy.1) (S.prefixMass_nonneg m xy.2))).trans ?_
  rw [sum_product]
  have he (x : ℝ) :
      ∑ y ∈ S.prefixValues m, Real.negMulLog (S.prefixMass n x * S.prefixMass m y) =
        Real.negMulLog (S.prefixMass n x) + S.prefixMass n x * S.prefixEntropy m := by
    simp only [Real.negMulLog_mul, sum_add_distrib, ← sum_mul, ← mul_sum,
      S.sum_prefixMass, one_mul, prefixEntropy]
  simp_rw [he, sum_add_distrib]
  rw [← sum_mul, S.sum_prefixMass, one_mul]
  rfl

/-- Fekete's lemma: `H_n / n → h`. -/
theorem tendsto_prefixEntropy_div :
    Tendsto (fun n : ℕ => S.prefixEntropy n / n) atTop (𝓝 S.h) := by
  have hbounded : BddBelow (Set.range fun n : ℕ => S.prefixEntropy n / n) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (S.prefixEntropy_nonneg n) (Nat.cast_nonneg n)⟩
  simpa [h, Subadditive.lim] using S.prefixEntropy_subadditive.tendsto_lim hbounded

/-! ### Main Lemma 1: `h ≤ χ = log b` -/

/-- Common denominator of all rational scores. -/
def scale : ℕ := ∏ q ∈ S.scores, q.den

theorem scale_pos : 0 < S.scale := Finset.prod_pos fun q _ => q.den_pos

theorem scaled_digit (q : S.scores) : ∃ z : ℤ, (S.scale : ℚ) * (q : ℚ) = z := by
  obtain ⟨k, hk⟩ := dvd_prod_of_mem Rat.den q.property
  have hd : (↑((q : ℚ).den) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q : ℚ).den_ne_zero
  refine ⟨(q : ℚ).num * k, ?_⟩
  change (↑(∏ q ∈ S.scores, q.den) : ℚ) * (q : ℚ) = _
  rw [hk]
  conv_lhs => enter [2]; rw [← Rat.num_div_den (q : ℚ)]
  push_cast
  field_simp

/-- The integer digit `c * q` obtained by clearing denominators with `c = S.scale`. -/
def intDigit (q : S.scores) : ℤ := (S.scaled_digit q).choose

theorem intDigit_cast_rat (q : S.scores) :
    ((S.intDigit q : ℤ) : ℚ) = (S.scale : ℚ) * (q : ℚ) :=
  (S.scaled_digit q).choose_spec.symm

theorem intDigit_cast_real (q : S.scores) :
    ((S.intDigit q : ℤ) : ℝ) = (S.scale : ℝ) * ((q : ℚ) : ℝ) := by
  have hq := congrArg (fun x : ℚ => (x : ℝ)) (S.intDigit_cast_rat q)
  simpa using hq

/-- Uniform bound on `|x|` for all finite partial sums (and the infinite sum). -/
def prefixBound : ℝ := (∑ q ∈ S.scores, |(q : ℝ)|) / (1 - S.r)

theorem prefixBound_nonneg : 0 ≤ S.prefixBound :=
  div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (sub_nonneg.mpr S.r_lt_one.le)

theorem prefix_abs_le {n : ℕ} {x : ℝ} (hx : x ∈ S.prefixValues n) :
    |x| ≤ S.prefixBound := by
  obtain ⟨word, _, rfl⟩ := mem_image.mp hx
  let B := ∑ q ∈ S.scores, |(q : ℝ)|
  calc
    _ ≤ ∑ j : Fin n, |S.r ^ j.val * ((word j : ℚ) : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin n, S.r ^ j.val * B := by
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul, abs_of_nonneg (pow_nonneg S.r_pos.le _)]
      exact mul_le_mul_of_nonneg_left
        (single_le_sum (f := fun q : ℚ => |(q : ℝ)|)
          (fun _ _ => abs_nonneg _) (word j).property) (pow_nonneg S.r_pos.le _)
    _ ≤ _ := by
      rw [← sum_mul, Fin.sum_univ_eq_sum_range]
      have hgeom := (summable_geometric_of_lt_one S.r_pos.le S.r_lt_one).sum_le_tsum
        (range n) (fun (j : ℕ) _ => pow_nonneg S.r_pos.le j)
      rw [tsum_geometric_of_lt_one S.r_pos.le S.r_lt_one] at hgeom
      change (∑ i ∈ range n, S.r ^ i) * B ≤ B / (1 - S.r)
      rw [div_eq_mul_inv, mul_comm B]
      exact mul_le_mul_of_nonneg_right hgeom (sum_nonneg fun q _ => abs_nonneg (q : ℝ))

theorem randomSum_abs_le (d : ℕ → S.scores) : |S.randomSum d| ≤ S.prefixBound := by
  let B := ∑ q ∈ S.scores, |(q : ℝ)|
  have hB : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
  have hg : Summable (fun j : ℕ => S.r ^ j * B) :=
    (summable_geometric_of_lt_one S.r_pos.le S.r_lt_one).mul_right B
  have habs_le : ∀ j, ‖S.r ^ j * ((d j : ℚ) : ℝ)‖ ≤ S.r ^ j * B := fun j => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg S.r_pos.le _)]
    exact mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun q : ℚ => |(q : ℝ)|) (fun _ _ => abs_nonneg _) (d j).property)
      (pow_nonneg S.r_pos.le _)
  have h1 := norm_tsum_le_tsum_norm (S.summable_randomSum d).norm
  have h2 := Summable.tsum_le_tsum habs_le (S.summable_randomSum d).norm hg
  rw [Real.norm_eq_abs] at h1
  refine (h1.trans h2).trans_eq ?_
  rw [tsum_mul_right, tsum_geometric_of_lt_one S.r_pos.le S.r_lt_one]
  unfold prefixBound
  ring

/-- Scaled integer numerator `U_n(word) = ∑_{j<n} b^{n-1-j} A_j`. -/
def prefixInt (n : ℕ) (word : Fin n → S.scores) : ℤ :=
  ∑ j : Fin n, (S.b : ℤ) ^ (n - 1 - j.val) * S.intDigit (word j)

theorem prefixInt_cast_eq (n : ℕ) (word : Fin n → S.scores) :
    (S.scale : ℝ) * (S.b : ℝ) ^ (n - 1) * S.prefixSum n word = (S.prefixInt n word : ℝ) := by
  cases n with
  | zero => simp [prefixSum, prefixInt]
  | succ m =>
    have hb0 : (S.b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr S.b_pos.ne'
    simp only [Nat.add_sub_cancel, prefixSum, prefixInt, Int.cast_sum, Int.cast_mul,
      Int.cast_pow, Int.cast_natCast, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have hj : j.val ≤ m := Nat.lt_succ_iff.mp j.isLt
    rw [S.intDigit_cast_real, r, one_div, inv_pow]
    have hpow : (S.b : ℝ) ^ m * ((S.b : ℝ) ^ j.val)⁻¹ = (S.b : ℝ) ^ (m - j.val) := by
      have hm : (S.b : ℝ) ^ m = (S.b : ℝ) ^ (m - j.val) * (S.b : ℝ) ^ j.val := by
        rw [← pow_add, Nat.sub_add_cancel hj]
      rw [hm, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hb0), mul_one]
    calc
      (S.scale : ℝ) * (S.b : ℝ) ^ m * (((S.b : ℝ) ^ j.val)⁻¹ * ((word j : ℚ) : ℝ))
          = ((S.b : ℝ) ^ m * ((S.b : ℝ) ^ j.val)⁻¹) * ((S.scale : ℝ) * ((word j : ℚ) : ℝ)) := by
            ring
      _ = (S.b : ℝ) ^ (m - j.val) * ((S.scale : ℝ) * ((word j : ℚ) : ℝ)) := by rw [hpow]

/-- Support cardinality upper bound `|supp(S_n)| ≤ |prefixValues n| ≤ C * b^n`. -/
theorem card_prefixValues_le :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, (S.prefixValues n).card ≤ C * S.b ^ n := by
  let M : ℕ := ⌈(S.scale : ℝ) * S.prefixBound⌉₊
  let C : ℕ := 2 * M + 1
  refine ⟨C, by omega, fun n => ?_⟩
  let K : ℤ := (M : ℤ) * (S.b : ℤ) ^ n
  let f : ℝ → ℤ := fun x => ⌊(S.scale : ℝ) * (S.b : ℝ) ^ (n - 1) * x⌋
  have hcard_Icc : (Finset.Icc (-K) K).card ≤ C * S.b ^ n := by
    rw [Int.card_Icc]
    have h1 : (K + 1 - (-K)).toNat = 2 * M * S.b ^ n + 1 := by
      have : K + 1 - (-K) = ((2 * M * S.b ^ n + 1 : ℕ) : ℤ) := by
        dsimp [K]; ring
      rw [this, Int.toNat_natCast]
    rw [h1]
    have hbn_pos : 1 ≤ S.b ^ n := Nat.one_le_pow _ _ S.b_pos
    dsimp [C]
    nlinarith
  refine (card_le_card_of_injOn f ?_ ?_).trans hcard_Icc
  · intro x hx
    obtain ⟨w, _, rfl⟩ := mem_image.mp hx
    have hval := S.prefixInt_cast_eq n w
    have habs : |S.prefixSum n w| ≤ S.prefixBound := S.prefix_abs_le hx
    have hpow_le : (S.b : ℝ) ^ (n - 1) ≤ (S.b : ℝ) ^ n :=
      pow_le_pow_right₀ (by exact_mod_cast S.one_lt_b.le) (Nat.sub_le n 1)
    have hM_ge : (S.scale : ℝ) * S.prefixBound ≤ (M : ℝ) := Nat.le_ceil _
    have hbound : |(S.prefixInt n w : ℝ)| ≤ (K : ℝ) := by
      rw [← hval, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
      have hmul1 : (S.scale : ℝ) * (S.b : ℝ) ^ (n - 1) * |S.prefixSum n w| ≤
          ((S.scale : ℝ) * S.prefixBound) * (S.b : ℝ) ^ (n - 1) := by
        have := mul_le_mul_of_nonneg_left habs
          (mul_nonneg (Nat.cast_nonneg S.scale) (pow_nonneg (Nat.cast_nonneg S.b) (n - 1)))
        linarith
      have hmul2 : ((S.scale : ℝ) * S.prefixBound) * (S.b : ℝ) ^ (n - 1) ≤
          (M : ℝ) * (S.b : ℝ) ^ n :=
        mul_le_mul hM_ge hpow_le (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
      simpa [K] using hmul1.trans hmul2
    have hfx : f (S.prefixSum n w) = S.prefixInt n w := by
      dsimp [f]
      rw [hval, Int.floor_intCast]
    rw [hfx, Finset.mem_coe, mem_Icc]
    have hbound' : -(K : ℝ) ≤ (S.prefixInt n w : ℝ) ∧ (S.prefixInt n w : ℝ) ≤ (K : ℝ) :=
      abs_le.mp hbound
    exact ⟨by exact_mod_cast hbound'.1, by exact_mod_cast hbound'.2⟩
  · intro x hx y hy hxy
    obtain ⟨u, _, rfl⟩ := mem_image.mp hx
    obtain ⟨v, _, rfl⟩ := mem_image.mp hy
    have hfx : f (S.prefixSum n u) = S.prefixInt n u := by
      dsimp [f]; rw [S.prefixInt_cast_eq n u, Int.floor_intCast]
    have hfy : f (S.prefixSum n v) = S.prefixInt n v := by
      dsimp [f]; rw [S.prefixInt_cast_eq n v, Int.floor_intCast]
    rw [hfx, hfy] at hxy
    have hreal : (S.scale : ℝ) * (S.b : ℝ) ^ (n - 1) * S.prefixSum n u =
        (S.scale : ℝ) * (S.b : ℝ) ^ (n - 1) * S.prefixSum n v := by
      rw [S.prefixInt_cast_eq n u, S.prefixInt_cast_eq n v, hxy]
    have hne : (S.scale : ℝ) * (S.b : ℝ) ^ (n - 1) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr S.scale_pos.ne')
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr S.b_pos.ne'))
    exact mul_left_cancel₀ hne hreal

/-- **Main Lemma 1**: For every integer-base self-similar system, `h ≤ χ = log b`. -/
theorem h_le_chi : S.h ≤ S.chi := by
  obtain ⟨C, hC1, hcard⟩ := S.card_prefixValues_le
  have hCpos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr (by omega)
  have hupper : ∀ᶠ n : ℕ in atTop,
      S.prefixEntropy n / (n : ℝ) ≤ S.chi + Real.log (C : ℝ) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpos_val : 0 < ((S.prefixValues n).card : ℝ) := by
      have hne : (S.prefixValues n).Nonempty := by
        have hnonempty : Nonempty S.scores := by
          by_contra h
          rw [not_nonempty_iff] at h
          have h0 := S.sum_weights_toReal
          simp at h0
        exact ⟨S.prefixSum n (fun _ => Classical.choice hnonempty),
          mem_image_of_mem _ (mem_univ _)⟩
      exact Nat.cast_pos.mpr (card_pos.mpr hne)
    have hle1 : S.prefixEntropy n ≤ Real.log ((C * S.b ^ n : ℕ) : ℝ) :=
      (S.prefixEntropy_le_log_card_values n).trans
        (Real.log_le_log hpos_val (Nat.cast_le.mpr (hcard n)))
    have hlog_eq : Real.log ((C * S.b ^ n : ℕ) : ℝ) =
        Real.log (C : ℝ) + (n : ℝ) * S.chi := by
      rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul hCpos.ne'
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr S.b_pos.ne')), Real.log_pow, chi]
    rw [hlog_eq] at hle1
    rw [div_le_iff₀ hn_pos]
    have : (S.chi + Real.log (C : ℝ) / (n : ℝ)) * (n : ℝ) =
        Real.log (C : ℝ) + (n : ℝ) * S.chi := by
      field_simp [hn_pos.ne']
      ring
    linarith
  have ht_rhs : Tendsto (fun n : ℕ => S.chi + Real.log (C : ℝ) / (n : ℝ)) atTop (𝓝 S.chi) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (Real.log (C : ℝ)))
  exact le_of_tendsto_of_tendsto S.tendsto_prefixEntropy_div ht_rhs hupper

/-! ### Self-similarity and pure type for `IntegerBaseSystem` -/

/-- Projection onto the first `n` scores. -/
def prefixWord (n : ℕ) (d : ℕ → S.scores) : Fin n → S.scores := fun j => d j

theorem measurable_prefixWord (n : ℕ) : Measurable (S.prefixWord n) :=
  measurable_pi_iff.mpr fun j => measurable_pi_apply (j : ℕ)

/-- Deleting the first `n` entries of the IID sequence. -/
def tail (n : ℕ) (d : ℕ → S.scores) : ℕ → S.scores := fun j => d (j + n)

theorem measurable_tail (n : ℕ) : Measurable (S.tail n) :=
  measurable_pi_iff.mpr fun j => measurable_pi_apply (j + n)

theorem map_tail (n : ℕ) : S.scoreMeasure.map (S.tail n) = S.scoreMeasure :=
  Measure.map_infinitePi_infinitePi_of_inj (fun _ _ h => Nat.add_right_cancel h)

theorem prefixWord_singleton (n : ℕ) (w : Fin n → S.scores) :
    S.scoreMeasure ((S.prefixWord n) ⁻¹' {w}) = ∏ j, S.weights (w j) := by
  classical
  let t (i : ℕ) : Set S.scores := if hi : i < n then {w ⟨i, hi⟩} else Set.univ
  have hcyl : (S.prefixWord n) ⁻¹' ({w} : Set (Fin n → S.scores)) =
      (↑(Finset.range n) : Set ℕ).pi t := by
    ext d
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.mem_coe,
      Finset.mem_range]
    constructor
    · intro hd i hi
      have h := congrFun hd ⟨i, hi⟩
      simpa [t, hi, prefixWord] using h
    · intro hd
      funext j
      simpa [t, j.isLt, prefixWord] using hd j j.isLt
  rw [hcyl, scoreMeasure, Measure.infinitePi_pi _ (fun i _ => MeasurableSet.of_discrete)]
  rw [← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [t, j.isLt]

theorem prefixMass_eq_probability (n : ℕ) (x : ℝ) :
    S.prefixMass n x =
      (S.scoreMeasure {d | S.prefixSum n (S.prefixWord n d) = x}).toReal := by
  classical
  let fiber := Finset.univ.filter (fun w : Fin n → S.scores => S.prefixSum n w = x)
  have hset : {d | S.prefixSum n (S.prefixWord n d) = x} = S.prefixWord n ⁻¹' ↑fiber := by
    ext d
    simp [fiber]
  rw [hset, ← sum_measure_preimage_singleton fiber
    (fun _ _ => (S.measurable_prefixWord n) (measurableSet_singleton _))]
  have hfinite (w : Fin n → S.scores) : S.scoreMeasure (S.prefixWord n ⁻¹' {w}) ≠ ⊤ := by
    rw [prefixWord_singleton]
    exact ENNReal.prod_ne_top (fun j _ => S.weights.apply_ne_top (w j))
  rw [ENNReal.toReal_sum (fun w _ => hfinite w)]
  unfold prefixMass
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [S.prefixWord_singleton, ENNReal.toReal_prod]
  rfl

theorem randomSum_split (n : ℕ) (d : ℕ → S.scores) :
    S.randomSum d = S.prefixSum n (S.prefixWord n d) + S.r ^ n * S.randomSum (S.tail n d) := by
  rw [randomSum, randomSum, ← (S.summable_randomSum d).sum_add_tsum_nat_add n,
    prefixSum, ← tsum_mul_left]
  simp only [prefixWord, tail]
  rw [Fin.sum_univ_eq_sum_range (fun j => S.r ^ j * ((d j : ℚ) : ℝ))]
  congr 1
  congr with j
  rw [pow_add]
  ring

theorem indepFun_prefixWord_tail (n : ℕ) :
    IndepFun (S.prefixWord n) (S.tail n) S.scoreMeasure := by
  let A (i : ℕ) := MeasurableSpace.comap (fun d : ℕ → S.scores => d i) inferInstance
  have hA (i) : A i ≤ (inferInstance : MeasurableSpace (ℕ → S.scores)) :=
    measurable_iff_comap_le.mp (measurable_pi_apply i)
  have hind : iIndep A S.scoreMeasure :=
    (iIndepFun_infinitePi (X := fun _ (x : S.scores) => x) (fun _ => measurable_id)).iIndep
  let L : Set ℕ := {i | i < n}
  let R : Set ℕ := {i | n ≤ i}
  have hLR : Disjoint L R := Set.disjoint_left.mpr fun _ hi hj => Nat.not_lt_of_ge hj hi
  have hIndep := indep_iSup_of_disjoint hA hind hLR
  rw [IndepFun_iff_Indep]
  apply indep_of_indep_of_le hIndep
  · change MeasurableSpace.comap (S.prefixWord n)
        (⨆ j : Fin n, MeasurableSpace.comap (fun w : Fin n → S.scores => w j) inferInstance) ≤ _
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun j => ?_
    rw [MeasurableSpace.comap_comp]
    exact le_iSup_of_le j.val (le_iSup (fun _ : j.val ∈ L => A j.val) j.isLt)
  · change MeasurableSpace.comap (S.tail n)
        (⨆ j : ℕ, MeasurableSpace.comap (fun w : ℕ → S.scores => w j) inferInstance) ≤ _
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun j => ?_
    rw [MeasurableSpace.comap_comp]
    exact le_iSup_of_le (j + n) (le_iSup (fun _ : j + n ∈ R => A (j + n)) (by dsimp [R]; omega))

private theorem ofReal_wordWeight (n : ℕ) (w : Fin n → S.scores) :
    ENNReal.ofReal (S.wordWeight n w) = ∏ j, S.weights (w j) := by
  rw [wordWeight, ENNReal.ofReal_prod_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
  simp only [ENNReal.ofReal_toReal (S.weights.apply_ne_top _)]

private theorem prefixWord_map (n : ℕ) :
    S.scoreMeasure.map (S.prefixWord n) =
      Measure.sum (fun w => ENNReal.ofReal (S.wordWeight n w) • Measure.dirac w) := by
  classical
  apply Measure.ext_of_singleton
  intro w
  rw [Measure.map_apply (S.measurable_prefixWord n) (measurableSet_singleton _),
    S.prefixWord_singleton, Measure.sum_fintype, Measure.finsetSum_apply]
  simp [Measure.smul_apply, Measure.dirac_apply', S.ofReal_wordWeight, Set.indicator, eq_comm]

/-- Pushforward under `x ↦ s + b^{-n} x`. -/
def affinePart (n : ℕ) (s : ℝ) (ν : Measure ℝ) : Measure ℝ :=
  ν.map (fun x => s + S.r ^ n * x)

theorem measurable_affine (n : ℕ) (s : ℝ) : Measurable (fun x => s + S.r ^ n * x) :=
  measurable_const.add (measurable_const.mul measurable_id)

theorem law_eq_word_mixture (n : ℕ) :
    S.law = ∑ w : Fin n → S.scores,
      ENNReal.ofReal (S.wordWeight n w) • S.affinePart n (S.prefixSum n w) S.law := by
  let f : (Fin n → S.scores) × (ℕ → S.scores) → ℝ :=
    fun z => S.prefixSum n z.1 + S.r ^ n * S.randomSum z.2
  have hf : Measurable f :=
    ((Measurable.of_discrete (f := S.prefixSum n)).comp measurable_fst).add
      (measurable_const.mul (S.measurable_randomSum.comp measurable_snd))
  have h := (S.indepFun_prefixWord_tail n).map_prod_eq_prod_map_map
    (S.measurable_prefixWord n).aemeasurable (S.measurable_tail n).aemeasurable
  have hsplit : S.randomSum = f ∘ fun d => (S.prefixWord n d, S.tail n d) :=
    funext (S.randomSum_split n)
  change S.scoreMeasure.map S.randomSum = _
  rw [hsplit, ← Measure.map_map hf ((S.measurable_prefixWord n).prodMk (S.measurable_tail n)),
    h, map_tail, prefixWord_map, Measure.prod_sum_left, Measure.sum_fintype,
    Measure.map_finset_sum hf.aemeasurable]
  refine sum_congr rfl fun w _ => ?_
  rw [Measure.prod_smul_left, Measure.dirac_prod, Measure.map_smul,
    Measure.map_map hf measurable_prodMk_left]
  simp only [affinePart, law, Measure.map_map (S.measurable_affine n _) S.measurable_randomSum]
  rfl

theorem law_eq_prefix_mixture (n : ℕ) :
    S.law = ∑ s ∈ S.prefixValues n, ENNReal.ofReal (S.prefixMass n s) • S.affinePart n s S.law := by
  classical
  nth_rw 1 [S.law_eq_word_mixture n]
  conv_lhs => rw [← sum_fiberwise_of_maps_to (s := univ) (t := S.prefixValues n)
    (fun w hw => mem_image_of_mem (S.prefixSum n) hw)]
  refine sum_congr rfl fun s _ => ?_
  unfold prefixMass
  rw [ENNReal.ofReal_sum_of_nonneg (fun w _ => S.wordWeight_nonneg n w), Finset.sum_smul]
  exact sum_congr rfl fun w hw => by rw [(mem_filter.mp hw).2]

private def affineEquiv (n : ℕ) (s : ℝ) : ℝ ≃ᵐ ℝ where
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

private instance (n : ℕ) (s : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    IsFiniteMeasure (S.affinePart n s ν) := Measure.isFiniteMeasure_map ν _

private instance (n : ℕ) (s : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    IsFiniteMeasure (ENNReal.ofReal (S.prefixMass n s) • S.affinePart n s ν) :=
  ⟨by rw [Measure.smul_apply]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

private theorem affinePart_volume (n : ℕ) (s : ℝ) :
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

private theorem singularPart_eq_prefix_mixture (n : ℕ) :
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

private theorem charFun_prefix_mixture (ν : Measure ℝ) [IsFiniteMeasure ν] (n : ℕ) (t : ℝ)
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

/-- Pure type for integer-base self-similar laws: either `S.law ≪ volume` or `S.law ⟂ₘ volume`. -/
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

end IntegerBaseSystem
end
end RationalSelfSimilarMeasures
