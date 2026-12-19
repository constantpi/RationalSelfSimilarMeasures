import RationalSelfSimilarMeasures.Targets
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! The uniform Gaussian comparison for the finite Fourier products in §8.2. -/

open MeasureTheory Finset Complex

namespace RationalSelfSimilarMeasures

private noncomputable def translatedGaussian (v : ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(t - v) ^ 2)

private theorem gaussian_integrable (v : ℝ) : Integrable (translatedGaussian v) := by
  unfold translatedGaussian
  have h := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).comp_sub_right v
  simpa only [neg_mul, one_mul] using h

private theorem norm_integral_gaussian_character (v w : ℝ) :
    ‖∫ t : ℝ, (translatedGaussian v t : ℂ) * Complex.exp (Complex.I * (w : ℂ) * t)‖ ≤
      ‖(Real.pi : ℂ) ^ (1 / 2 : ℂ)‖ * Real.exp (-(w ^ 2) / 4) := by
  let f (t : ℝ) := (translatedGaussian v t : ℂ) * Complex.exp (Complex.I * (w : ℂ) * t)
  have hshift : ∫ t, f (t + v) = ∫ t, f t := integral_add_right_eq_self _ _
  change ‖∫ t, f t‖ ≤ _
  rw [← hshift]
  have he (t : ℝ) : f (t + v) =
      Complex.exp (Complex.I * (w : ℂ) * v) *
        (Complex.exp (Complex.I * (w : ℂ) * t) * Complex.exp (-(t : ℂ) ^ 2)) := by
    unfold f translatedGaussian
    rw [add_sub_cancel_right, Complex.ofReal_exp]
    push_cast
    rw [mul_add, Complex.exp_add]
    ring
  simp_rw [he, integral_const_mul]
  rw [show (∫ t : ℝ, Complex.exp (Complex.I * (w : ℂ) * t) * Complex.exp (-(t : ℂ) ^ 2)) =
      (Real.pi : ℂ) ^ (1 / 2 : ℂ) * Complex.exp (-(w : ℂ) ^ 2 / 4) by
        simpa only [neg_mul, one_mul, div_one, mul_one] using
          (fourierIntegral_gaussian (b := (1 : ℂ)) (by simp) (w : ℂ))]
  simp only [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, zero_sub, one_mul, mul_assoc]
  have hre : (-(w : ℂ) ^ 2 / 4).re = -(w ^ 2) / 4 := by exact_mod_cast rfl
  rw [hre]
  simp [Complex.mul_im]

/-- A nonnegative real part of a finite Fourier sum has a uniform interval
integral bound in terms of the Gaussian moment of the underlying frequencies.
The center `v` makes no contribution to the bound. -/
theorem integral_le_gaussian_frequency_moment {ι : Type*} (I : Finset ι) (p w : ι → ℝ)
    (hp : ∀ i ∈ I, 0 ≤ p i) (v : ℝ) {F : ℝ → ℝ} (hF : Continuous F)
    (hψ : ∀ t : ℝ, 0 ≤ (∑ i ∈ I, (p i : ℂ) * Complex.exp (Complex.I * (w i : ℂ) * t)).re)
    (hle : ∀ t, F t ≤ (∑ i ∈ I, (p i : ℂ) * Complex.exp (Complex.I * (w i : ℂ) * t)).re) :
    (∫ t in v - 2..v + 2, F t) ≤ Real.exp 4 * ‖(Real.pi : ℂ) ^ (1 / 2 : ℂ)‖ *
      (∑ i ∈ I, p i * Real.exp (-(w i) ^ 2 / 4)) := by
  let f (i : ι) (t : ℝ) := (translatedGaussian v t : ℂ) * Complex.exp (Complex.I * (w i : ℂ) * t)
  let g (t : ℝ) := ∑ i ∈ I, (p i : ℂ) * f i t
  have hf (i : ι) : Integrable (f i) := by
    refine Integrable.mono' (gaussian_integrable v) (by unfold f translatedGaussian; fun_prop) ?_
    exact ae_of_all _ fun t => by
      simp [f, Complex.norm_exp, Complex.mul_re, Complex.mul_im,
        abs_of_nonneg (show 0 ≤ translatedGaussian v t from (Real.exp_pos _).le)]
  have hg : Integrable g := integrable_finsetSum _ fun i _ => (hf i).const_mul _
  have hgre (t : ℝ) :
      (g t).re = translatedGaussian v t *
        (∑ i ∈ I, (p i : ℂ) * Complex.exp (Complex.I * (w i : ℂ) * t)).re := by
    unfold g f
    rw [← Complex.re_ofReal_mul, mul_sum]
    exact congrArg Complex.re (sum_congr rfl fun _ _ => by ring)
  have hgn (t : ℝ) : 0 ≤ (g t).re := by
    rw [hgre]
    exact mul_nonneg (Real.exp_pos _).le (hψ t)
  have hdom (t : ℝ) (ht : t ∈ Set.Ioc (v - 2) (v + 2)) : F t ≤ Real.exp 4 * (g t).re := by
    have hh : 1 ≤ Real.exp 4 * translatedGaussian v t := by
      unfold translatedGaussian
      rw [← Real.exp_add, ← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      obtain ⟨hl, hr⟩ := ht
      nlinarith only [mul_nonneg (show 0 ≤ 2 + (t - v) by linarith)
        (show 0 ≤ 2 - (t - v) by linarith)]
    rw [hgre, ← mul_assoc]
    exact (hle t).trans (le_mul_of_one_le_left (hψ t) hh)
  have hv : v - 2 ≤ v + 2 := by linarith
  rw [intervalIntegral.integral_of_le hv]
  calc
    _ ≤ ∫ t in Set.Ioc (v - 2) (v + 2), Real.exp 4 * (g t).re :=
      setIntegral_mono_on (hF.intervalIntegrable (μ := volume) _ _).1
        (hg.re.const_mul _).integrableOn measurableSet_Ioc hdom
    _ ≤ ∫ t, Real.exp 4 * (g t).re :=
      setIntegral_le_integral (hg.re.const_mul _) (ae_of_all _ fun t =>
        mul_nonneg (Real.exp_pos _).le (hgn t))
    _ ≤ Real.exp 4 * ‖∫ t, g t‖ := by
      have hr := integral_re hg
      change (∫ t, (g t).re) = (∫ t, g t).re at hr
      rw [integral_const_mul, hr]
      exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      unfold g
      rw [integral_finsetSum _ (fun i _ => (hf i).const_mul _)]
      refine (norm_sum_le _ _).trans ?_
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      rw [integral_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp i hi)]
      simpa only [f, mul_comm, mul_left_comm, mul_assoc] using
        mul_le_mul_of_nonneg_left (norm_integral_gaussian_character v (w i)) (hp i hi)


private theorem summable_gaussian_shell (α : ℝ) (hα : α ≤ 1) :
    Summable (fun j : ℕ => ((j : ℝ) + 1) ^ α * Real.exp (-(j : ℝ) ^ 2 / 4)) := by
  rw [← summable_nat_add_iff 8]
  have hg : Summable (fun j : ℕ => Real.exp (-(j : ℝ))) := by
    simpa only [← Real.exp_nat_mul, mul_neg, mul_one] using
      summable_geometric_of_lt_one (Real.exp_pos (-1)).le
        (Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num))
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (Real.exp_pos _).le) ?_ ((summable_nat_add_iff 8).mpr hg)
  intro j
  let t : ℝ := (j + 8 : ℕ)
  have ht : (8 : ℝ) ≤ t := by dsimp [t]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hge : 1 ≤ t + 1 := by linarith
  calc
    _ ≤ (t + 1) * Real.exp (-t ^ 2 / 4) := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hge hα
    _ ≤ Real.exp (t) * Real.exp (-t ^ 2 / 4) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp t]) (Real.exp_pos _).le
    _ ≤ Real.exp (-t) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg (show 0 ≤ t by linarith) (sub_nonneg.mpr ht)])

/-- Summing the Gaussian over unit-width shells converts small-ball bounds
for a rescaled finite law into its Gaussian moment bound. -/
theorem gaussian_moment_le_of_smallBall {α : ℝ} (hα : α ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (I : Finset ℝ) (p : ℝ → ℝ) {B R : ℝ},
      0 ≤ B → 0 < R → (∀ w ∈ I, 0 ≤ p w) →
      (∀ j : ℕ, (∑ w ∈ I.filter (fun w => |w| ≤ (j : ℝ) + 1), p w) ≤
        B * (((j : ℝ) + 1) / R) ^ α) →
      (∑ w ∈ I, p w * Real.exp (-w ^ 2 / 4)) ≤ B * R ^ (-α) * K := by
  let g (j : ℕ) := ((j : ℝ) + 1) ^ α * Real.exp (-(j : ℝ) ^ 2 / 4)
  have hg : Summable g := summable_gaussian_shell α hα
  have hg₀ (j : ℕ) : 0 ≤ g j :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
  refine ⟨∑' j, g j, tsum_nonneg hg₀, ?_⟩
  intro I p B R hB hR hp hsmall
  let bin (w : ℝ) : ℕ := ⌊|w|⌋₊
  let J := I.image bin
  rw [← sum_fiberwise_of_maps_to (t := J) (fun w hw => mem_image_of_mem bin hw)]
  calc
    _ ≤ ∑ j ∈ J, B * R ^ (-α) * g j := by
      refine sum_le_sum fun j _ => ?_
      have hlo (z : ℝ) (hz : bin z = j) : (j : ℝ) ≤ |z| := by
        rw [← hz]
        exact Nat.floor_le (abs_nonneg _)
      have hhi (z : ℝ) (hz : bin z = j) : |z| ≤ (j : ℝ) + 1 := by
        rw [← hz]
        exact (Nat.lt_floor_add_one _).le
      calc
        _ ≤ ∑ w ∈ I.filter (fun w => bin w = j), p w * Real.exp (-(j : ℝ) ^ 2 / 4) := by
          refine sum_le_sum fun w hw => ?_
          obtain ⟨hwI, hwj⟩ := mem_filter.mp hw
          apply mul_le_mul_of_nonneg_left _ (hp w hwI)
          apply Real.exp_le_exp.mpr
          have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) (hlo w hwj) 2
          rw [sq_abs] at hh
          linarith only [hh]
        _ ≤ ∑ w ∈ I.filter (fun w => |w| ≤ (j : ℝ) + 1), p w * Real.exp (-(j : ℝ) ^ 2 / 4) := by
          refine sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) ?_
          · exact mem_filter.mpr ⟨(mem_filter.mp hw).1, hhi w (mem_filter.mp hw).2⟩
          · exact fun w hw _ => mul_nonneg (hp w (mem_filter.mp hw).1) (Real.exp_pos _).le
        _ ≤ (B * (((j : ℝ) + 1) / R) ^ α) * Real.exp (-(j : ℝ) ^ 2 / 4) := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right (hsmall j) (Real.exp_pos _).le
        _ = _ := by
          unfold g
          rw [Real.div_rpow (by positivity) hR.le, Real.rpow_neg hR.le, div_eq_mul_inv]
          ring
    _ = (B * R ^ (-α)) * ∑ j ∈ J, g j := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hg.sum_le_tsum J fun j _ => hg₀ j)
      (mul_nonneg hB (Real.rpow_nonneg hR.le _))

/-- The Gaussian moment estimate used in §8.2 implies (P). Frequencies for
`m` are those of the finitely supported comparison law after rescaling
by the expanding ratio. -/
theorem singlePotentialGrowth_of_gaussian_moment {β : ℝ} {G : ℝ → ℝ}
    (hβ : 1 < β) (hG : Continuous G)
    (hmoment : ∀ θ : ℝ, 0 < θ → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ m ≥ N,
      ∃ (I : Finset ℝ) (p : ℝ → ℝ),
        (∀ w ∈ I, 0 ≤ p w) ∧
        (∀ t : ℝ, Real.exp (-orbitCost β (fun _ => G) (fun _ : Fin m => false) t) ≤
          (∑ w ∈ I, (p w : ℂ) * Complex.exp (Complex.I * (w : ℂ) * t)).re) ∧
        (∑ w ∈ I, p w * Real.exp (-w ^ 2 / 4)) ≤ C * (β ^ m) ^ (θ - 1)) :
    SinglePotentialGrowth β G := by
  intro ε hε
  have hβ₀ : 0 < β := zero_lt_one.trans hβ
  have hlog : 0 < Real.log β := Real.log_pos hβ
  let θ := ε / (2 * Real.log β)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  obtain ⟨C, hC, N, hN⟩ := hmoment θ hθ
  let D := Real.exp 4 * ‖(Real.pi : ℂ) ^ (1 / 2 : ℂ)‖
  have hD : 0 ≤ D := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  let K := 1 + D * C
  have hK : 0 < K := by dsimp [K]; positivity
  let M : ℕ := ⌈Real.log K / (ε / 2)⌉₊
  refine ⟨max N M, fun m hm v => ?_⟩
  obtain ⟨I, p, hp, hcompare, hsum⟩ := hN m ((le_max_left _ _).trans hm)
  let F (t : ℝ) := Real.exp (-orbitCost β (fun _ => G) (fun _ : Fin m => false) t)
  have hF : Continuous F := by
    apply Real.continuous_exp.comp
    unfold orbitCost
    exact (continuous_finsetSum _ fun j _ => hG.comp (continuous_const.mul continuous_id)).neg
  have hi := integral_le_gaussian_frequency_moment I p id hp v hF
    (fun t => (Real.exp_pos _).le.trans (hcompare t)) hcompare
  have hpow : 0 < β ^ m := pow_pos hβ₀ _
  have hsmall : Real.log K ≤ ε / 2 * (m : ℝ) := by
    have hh : (M : ℝ) ≤ m := Nat.cast_le.mpr ((le_max_right _ _).trans hm)
    have hceil := (Nat.le_ceil (Real.log K / (ε / 2))).trans hh
    rw [div_le_iff₀ (by positivity : 0 < ε / 2), mul_comm] at hceil
    exact hceil
  have hθlog : Real.log (β ^ m) * θ = ε / 2 * (m : ℝ) := by
    rw [Real.log_pow]
    dsimp [θ]
    field_simp
  change β ^ m * (∫ t in v - 2..v + 2, F t) ≤ _
  calc
    _ ≤ β ^ m * (D * (∑ w ∈ I, p w * Real.exp (-w ^ 2 / 4))) :=
      mul_le_mul_of_nonneg_left hi hpow.le
    _ ≤ β ^ m * (D * (C * (β ^ m) ^ (θ - 1))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hD) hpow.le
    _ = (D * C) * Real.exp (ε / 2 * (m : ℝ)) := by
      calc
        _ = (D * C) * ((β ^ m) ^ (θ - 1) * β ^ m) := by ring
        _ = _ := by
          have h := Real.rpow_add hpow (θ - 1) 1
          rw [Real.rpow_one, sub_add_cancel] at h
          rw [← h, Real.rpow_def_of_pos hpow, hθlog]
    _ ≤ K * Real.exp (ε / 2 * (m : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.exp_pos _).le
    _ ≤ Real.exp (ε * m) := by
      rw [← Real.exp_log hK, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hsmall])



/-- Extend a small-radius estimate to all positive radii using the
probability bound at larger radii. -/
theorem smallBall_all_radii_of_local {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) {α h₀ : ℝ} (hα : 0 ≤ α) (hh₀ : 0 < h₀)
    (hx : ∀ h : ℝ, 0 < h → h < h₀ → (μ {ω | |X ω| ≤ h}).toReal ≤ h ^ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → (μ {ω | |X ω| ≤ h}).toReal ≤ C * h ^ α := by
  let C : ℝ := max 1 (h₀ ^ (-α))
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨C, zero_lt_one.trans_le hC, fun h hh => ?_⟩
  by_cases hs : h < h₀
  · exact (hx h hh hs).trans (le_mul_of_one_le_left (Real.rpow_nonneg hh.le _) hC)
  · have hm := Real.rpow_le_rpow hh₀.le (le_of_not_gt hs) hα
    have hpow : 0 < h₀ ^ α := Real.rpow_pos_of_pos hh₀ _
    have hprod : 1 ≤ C * h ^ α := by
      have hmul := mul_le_mul (show h₀ ^ (-α) ≤ C from le_max_right _ _) hm
        hpow.le (zero_le_one.trans hC)
      rw [← Real.rpow_add hh₀, neg_add_cancel, Real.rpow_zero] at hmul
      exact hmul
    exact ((ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one :
      μ {ω | |X ω| ≤ h} ≤ 1)).trans_eq ENNReal.toReal_one).trans hprod

/-- A coupling whose error is at most `L/R` transfers a small-ball bound
to the finite law after frequency rescaling by `R`. The width `j+1` of a
Gaussian shell contributes at most the fixed factor `(1+L)^α`. -/
theorem scaled_smallBall_of_coupling {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X W : Ω → ℝ) {R L α C : ℝ}
    (hR : 0 < R) (hL : 0 ≤ L) (hα : 0 ≤ α)
    (hcouple : ∀ᵐ ω ∂μ, |X ω - W ω| ≤ L / R)
    (hx : ∀ h : ℝ, 0 < h → (μ {ω | |X ω| ≤ h}).toReal ≤ C * h ^ α)
    (hC : 0 ≤ C) (j : ℕ) :
    (μ {ω | |R * W ω| ≤ (j : ℝ) + 1}).toReal ≤
      (C * (1 + L) ^ α) * (((j : ℝ) + 1) / R) ^ α := by
  let u : ℝ := (j : ℝ) + 1
  have hu : 1 ≤ u := by dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have huR : 0 < (u + L) / R := div_pos (by linarith) hR
  have hsubset :
      {ω | |R * W ω| ≤ u} ≤ᵐ[μ] {ω | |X ω| ≤ (u + L) / R} := by
    filter_upwards [hcouple] with ω he hw
    change |R * W ω| ≤ u at hw
    change |X ω| ≤ (u + L) / R
    have hW : |W ω| ≤ u / R := by
      rw [le_div_iff₀ hR, mul_comm, ← abs_of_pos hR, ← abs_mul]
      simpa only [abs_abs] using hw
    calc
      |X ω| ≤ |X ω - W ω| + |W ω| := by
        simpa only [sub_zero] using abs_sub_le (X ω) (W ω) 0
      _ ≤ (u + L) / R := by rw [add_div]; linarith
  have hμ := measure_mono_ae hsubset
  have hh := (ENNReal.toReal_mono (measure_ne_top μ _) hμ).trans (hx _ huR)
  have hrad : (u + L) / R ≤ (1 + L) * (u / R) := by
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hR]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) hL]
  refine hh.trans ?_
  rw [mul_assoc, ← Real.mul_rpow (by linarith : 0 ≤ 1 + L)
    (div_nonneg (by linarith : 0 ≤ u) hR.le)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow huR.le hrad hα) hC

/-- Uniform Frostman estimates for the finite comparison laws imply the
growth hypothesis (P) via Gaussian integration. This phrasing only needs
balls about zero at the shell radii used in the Gaussian sum. -/
theorem singlePotentialGrowth_of_smallBall_comparison {β : ℝ} {G : ℝ → ℝ}
    (hβ : 1 < β) (hG : Continuous G)
    (hsmall : ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∃ B : ℝ, 0 < B ∧ ∃ N : ℕ, ∀ m ≥ N,
      ∃ (I : Finset ℝ) (p : ℝ → ℝ),
        (∀ w ∈ I, 0 ≤ p w) ∧
        (∀ t : ℝ, Real.exp (-orbitCost β (fun _ => G) (fun _ : Fin m => false) t) ≤
          (∑ w ∈ I, (p w : ℂ) * Complex.exp (Complex.I * (w : ℂ) * t)).re) ∧
        (∀ j : ℕ, (∑ w ∈ I.filter (fun w => |w| ≤ (j : ℝ) + 1), p w) ≤
          B * (((j : ℝ) + 1) / (β ^ m)) ^ α)) :
    SinglePotentialGrowth β G := by
  apply singlePotentialGrowth_of_gaussian_moment hβ hG
  intro θ hθ
  let α : ℝ := 1 - min θ (1 / 2)
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor
    · dsimp [α]
      linarith [min_le_right θ (1 / 2 : ℝ)]
    · dsimp [α]
      linarith [lt_min hθ (by norm_num : (0 : ℝ) < 1 / 2)]
  obtain ⟨K, hK, hmoment⟩ := gaussian_moment_le_of_smallBall hα.2.le
  obtain ⟨B, hB, N, hN⟩ := hsmall α hα
  refine ⟨1 + B * K, by positivity, N, fun m hm => ?_⟩
  obtain ⟨I, p, hp, hcompare, hsmall'⟩ := hN m hm
  refine ⟨I, p, hp, hcompare, ?_⟩
  have hpow := pow_pos (zero_lt_one.trans hβ) m
  refine (hmoment I p hB.le hpow hp hsmall').trans ?_
  have hexp : -α ≤ θ - 1 := by dsimp [α]; linarith [min_le_left θ (1 / 2 : ℝ)]
  have hmono := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hβ.le (n := m)) hexp
  calc
    _ = (B * K) * (β ^ m) ^ (-α) := by ring
    _ ≤ (B * K) * (β ^ m) ^ (θ - 1) := mul_le_mul_of_nonneg_left hmono (mul_nonneg hB.le hK)
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (Real.rpow_nonneg hpow.le _)

end RationalSelfSimilarMeasures
