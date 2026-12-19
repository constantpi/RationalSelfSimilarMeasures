import RationalSelfSimilarMeasures.PositiveMask
import RationalSelfSimilarMeasures.PureType
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The return from masked factors to an L² density in §8.3. -/

open Filter MeasureTheory Set Finset

namespace RationalSelfSimilarMeasures

private theorem integrable_of_summable_shells {β : ℝ} (hβ : 1 < β) {f : ℝ → ℝ}
    (hf : Continuous f) (hf₀ : ∀ x, 0 ≤ f x) (heven : Function.Even f)
    (hs : Summable fun n : ℕ => ∫ t in β ^ n..β ^ (n + 1), f t) :
    Integrable f := by
  let shell : ℕ → ℝ := fun n => ∫ t in β ^ n..β ^ (n + 1), f t
  have hβ₀ : 0 < β := zero_lt_one.trans hβ
  have hnonneg (n : ℕ) : 0 ≤ shell n :=
    intervalIntegral.integral_nonneg_of_forall
      (pow_le_pow_right₀ hβ.le (Nat.le_succ _)) hf₀
  have hsum (n : ℕ) : (∫ t in 1..β ^ n, f t) = ∑ j ∈ range n, shell j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ← ih]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm
  have hhalf (n : ℕ) : (∫ t in 0..β ^ n, f t) ≤
      (∫ t in 0..1, f t) + ∑' j, shell j := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 1) (hf.intervalIntegrable 1 (β ^ n)), hsum]
    exact add_le_add_right (hs.sum_le_tsum (range n) fun i _ => hnonneg i) _
  have hsymm (b : ℝ) : (∫ t in -b..b, f t) = 2 * (∫ t in 0..b, f t) := by
    have hneg : (∫ t in -b..0, f t) = ∫ t in 0..b, f t := by
      have h := intervalIntegral.integral_comp_neg (f := f) (a := -b) (b := 0)
      have hfun : (fun x => f (-x)) = f := funext heven
      rw [hfun, neg_zero, neg_neg] at h
      exact h
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (-b) 0) (hf.intervalIntegrable 0 b), hneg, two_mul]
  have hpow : Tendsto (fun n : ℕ => β ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hβ
  refine integrable_of_intervalIntegral_norm_bounded
    (2 * ((∫ t in 0..1, f t) + ∑' j, shell j))
    (fun n => (hf.intervalIntegrable (μ := volume) (-(β ^ n)) (β ^ n)).1)
    (tendsto_neg_atTop_atBot.comp hpow) hpow ?_
  refine Filter.Eventually.of_forall fun n => ?_
  simp only [Real.norm_eq_abs, abs_of_nonneg (hf₀ _)]
  rw [hsymm]
  exact mul_le_mul_of_nonneg_left (hhalf n) (by norm_num)

namespace System

noncomputable section

variable (S : System)

/-- The regularized potential of the original score law in the characteristic-function
convention of Mathlib. For integer scores use a (2π) frequency rescaling to
obtain the unit period in the source. -/
def maskedDigitPotential (δ : ℝ) (t : ℝ) : ℝ :=
  -Real.log (positiveMask δ (‖S.digitChar t‖ ^ 2))

private theorem norm_charFun_sq_le_shell_prod (n : ℕ) (x : ℝ) :
    let β := (S.b : ℝ) / S.a
    ‖charFun S.law (β ^ n * x)‖ ^ 2 ≤ ∏ j : Fin (n + 1), ‖S.digitChar (β ^ j.val * x)‖ ^ 2 := by
  dsimp only
  let β := (S.b : ℝ) / S.a
  have hrβ : S.r * β = 1 := by
    have hab : (S.a : ℝ) ≠ 0 := by exact_mod_cast (show S.a ≠ 0 by have := S.one_lt_a; omega)
    have hbb : (S.b : ℝ) ≠ 0 := by exact_mod_cast (show S.b ≠ 0 by
      have := S.one_lt_a; have := S.a_lt_b; omega)
    unfold System.r
    dsimp [β]
    field_simp
  change ‖charFun S.law (β ^ n * x)‖ ^ 2 ≤ ∏ j : Fin (n + 1), ‖S.digitChar (β ^ j.val * x)‖ ^ 2
  induction n with
  | zero =>
    rw [Fin.prod_univ_one]
    change ‖charFun S.law (β ^ 0 * x)‖ ^ 2 ≤ ‖S.digitChar (β ^ 0 * x)‖ ^ 2
    rw [pow_zero, one_mul, S.charFun_law_eq_digitChar_mul, norm_mul, mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one (μ := S.law) _))
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, S.charFun_law_eq_digitChar_mul, norm_mul, mul_pow]
    have ht : S.r * (β ^ (n + 1) * x) = β ^ n * x := by
      rw [pow_succ', ← mul_assoc, ← mul_assoc, hrβ, one_mul]
    rw [ht]
    simpa only [mul_comm, Fin.val_castSucc, Fin.val_last] using
      mul_le_mul_of_nonneg_right ih (sq_nonneg ‖S.digitChar (β ^ (n + 1) * x)‖)

/-- The final implication of §8.3, using (S) for the masked score law after
a nonzero rescaling of frequency. -/
theorem hasSquareIntegrableDensity_of_maskedDigitSummability
    (fourier : External.FiniteMeasureFourierCriterion) {δ c : ℝ}
    (hδ : δ ∈ Set.Ioo 0 1) (hc : 0 < c)
    (hS : SinglePotentialSummability ((S.b : ℝ) / S.a)
      (fun t => S.maskedDigitPotential δ (c * t))) :
    HasSquareIntegrableDensity S.law := by
  let β := (S.b : ℝ) / S.a
  have hβ : 1 < β := by
    apply (one_lt_div (Nat.cast_pos.mpr (S.one_lt_a.trans' Nat.zero_lt_one))).mpr
    exact_mod_cast S.a_lt_b
  let f (t : ℝ) := ‖charFun S.law (c * t)‖ ^ 2
  have hf : Continuous f := (continuous_charFun.comp (continuous_const.mul continuous_id)).norm.pow 2
  have hf₀ (t : ℝ) : 0 ≤ f t := sq_nonneg _
  have heven : Function.Even f := by
    intro t
    simp only [f, mul_neg, charFun_neg, Complex.norm_conj]
  let γ : ℝ := 1 / (1 - δ) - 1
  have hγ : 0 < γ := sub_pos.mpr ((one_lt_div (sub_pos.mpr hδ.2)).mpr (by linarith [hδ.1]))
  have hγeq : 1 + γ = 1 / (1 - δ) := by dsimp [γ]; ring
  let G (t : ℝ) := S.maskedDigitPotential δ (c * t)
  let F (n : ℕ) (x : ℝ) :=
    Real.exp (-(1 + γ) * orbitCost β (fun _ => G) (fun _ : Fin (n + 1) => false) x)
  have hG : Continuous G := by
    have hm : Continuous (fun t => positiveMask δ (‖S.digitChar (c * t)‖ ^ 2)) := by
      unfold positiveMask
      exact (continuous_const.mul ((S.continuous_digitChar.comp
        (continuous_const.mul continuous_id)).norm.pow 2)).add continuous_const
    exact (hm.log (fun _ => (positiveMask_pos hδ (sq_nonneg _)).ne')).neg
  have hF (n : ℕ) : Continuous (F n) := by
    apply Real.continuous_exp.comp (continuous_const.mul ?_)
    unfold orbitCost
    exact continuous_finsetSum _ fun j _ => hG.comp (continuous_const.mul continuous_id)
  have hpoint (n : ℕ) (x : ℝ) : f (β ^ n * x) ≤ F n x := by
    have hp := S.norm_charFun_sq_le_shell_prod n (c * x)
    dsimp only at hp
    change ‖charFun S.law (β ^ n * (c * x))‖ ^ 2 ≤ _ at hp
    unfold f F
    rw [hγeq, mul_left_comm c]
    refine hp.trans ?_
    have hm := prod_le_exp_maskCost (β := β) hδ (fun t => ‖S.digitChar (c * t)‖ ^ 2)
      (fun _ => sq_nonneg _) (n + 1) x
    simpa only [G, maskedDigitPotential, mul_left_comm c] using hm
  have hs : Summable (fun n : ℕ => β ^ (n + 1) * ∫ x in 1..β, F n x) := by
    simpa only [F] using (summable_nat_add_iff 1).mpr (hS γ hγ)
  have hsh : Summable (fun n : ℕ => ∫ t in β ^ n..β ^ (n + 1), f t) := by
    refine Summable.of_nonneg_of_le
      (fun n => intervalIntegral.integral_nonneg_of_forall
        (pow_le_pow_right₀ hβ.le (Nat.le_succ _)) hf₀) ?_ hs
    intro n
    have heq : β ^ n * (∫ x in 1..β, f (β ^ n * x)) =
        ∫ t in β ^ n..β ^ (n + 1), f t := by
      simpa only [smul_eq_mul, mul_one, ← pow_succ] using
        (intervalIntegral.smul_integral_comp_mul_left (f := f) (a := 1) (b := β) (β ^ n))
    rw [← heq]
    have hi := intervalIntegral.integral_mono_on (μ := volume) hβ.le
      ((hf.comp (continuous_const.mul continuous_id)).intervalIntegrable 1 β)
      ((hF n).intervalIntegrable 1 β) (fun x _ => hpoint n x)
    exact (mul_le_mul_of_nonneg_left hi (pow_nonneg (zero_lt_one.trans hβ).le _)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hβ.le (Nat.le_succ _))
        (intervalIntegral.integral_nonneg_of_forall hβ.le (fun _ => (Real.exp_pos _).le)))
  have hint := integrable_of_summable_shells hβ hf hf₀ heven hsh
  apply fourier S.law inferInstance
  apply (memLp_two_iff_integrable_sq_norm continuous_charFun.aestronglyMeasurable).mpr
  exact (integrable_comp_mul_left_iff (fun t => ‖charFun S.law t‖ ^ 2) hc.ne').mp hint

end
end System
end RationalSelfSimilarMeasures
