import RationalSelfSimilarMeasures.FiniteInformation
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.SpecificLimits.Normed

/-! Exponentially decaying codes for finite laws on integer vectors. -/

open Finset Fintype

namespace RationalSelfSimilarMeasures.FiniteInformation

noncomputable section

open scoped Classical

/-- A finite restriction of the integer exponential code has normalizer at
most `1 + 4 exp(-ν)` for `ν ≥ 1`. -/
theorem integer_exp_weight_sum_le (J : Finset ℤ) {ν : ℝ} (hν : 1 ≤ ν) :
    (∑ d ∈ J, Real.exp (-ν * |(d : ℝ)|)) ≤ 1 + 4 * Real.exp (-ν) := by
  let r := Real.exp (-ν)
  have hr : 0 < r := Real.exp_pos _
  have hr₁ : r ≤ 1 / 2 := by
    have hex := Real.add_one_le_exp ν
    have hh : (2 : ℝ) ≤ Real.exp ν := by linarith
    rw [show r = (Real.exp ν)⁻¹ by simp [r, Real.exp_neg], ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hh
  have hrlt : r < 1 := by linarith
  let f (d : ℤ) := Real.exp (-ν * |(d : ℝ)|)
  have hnat (n : ℕ) : f n = r ^ n := by
    simp only [f, r, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    rw [← Real.exp_nat_mul]; ring_nf
  have heven : Function.Even f := by intro d; simp [f]
  have hsum : Summable f := by
    apply summable_int_iff_summable_nat_and_neg.mpr
    constructor
    · simpa only [hnat] using summable_geometric_of_lt_one hr.le hrlt
    · rw [show (fun n : ℕ => f (-(n : ℤ))) = (fun n : ℕ => r ^ n) by
          funext n; exact (heven (n : ℤ)).trans (hnat n)]
      exact summable_geometric_of_lt_one hr.le hrlt
  have hpnat : (∑' n : ℕ+, f n) = r * (1 - r)⁻¹ := by
    change (∑' n : ℕ+, (fun k : ℕ => f (k : ℤ)) (n : ℕ)) = _
    calc
      _ = ∑' k : ℕ, f ((k + 1 : ℕ) : ℤ) := tsum_pnat_eq_tsum_succ (f := fun k => f (k : ℤ))
      _ = _ := by simp_rw [hnat, pow_succ', tsum_mul_left, tsum_geometric_of_lt_one hr.le hrlt]
  have hzero : f 0 = 1 := by simp [f]
  calc
    _ ≤ ∑' d, f d := hsum.sum_le_tsum _ (fun _ _ => (Real.exp_pos _).le)
    _ = 1 + 2 * (r * (1 - r)⁻¹) := by
      rw [tsum_int_eq_zero_add_two_mul_tsum_pnat heven hsum, hzero, hpnat, nsmul_eq_mul]
      norm_num
    _ ≤ _ := by
      have hm : (1 - r)⁻¹ ≤ 2 := by
        rw [← one_div, div_le_iff₀ (by linarith : 0 < 1 - r)]
        linarith
      have hh := mul_le_mul_of_nonneg_left hm hr.le
      linarith only [hh]

/-- Coding an integer word by independent exponential weights costs at
most `ν` times its expected absolute sum plus the normalizer bound. -/
theorem entropy_integer_word_le {Ω ι : Type*} [Fintype ι] (I : Finset Ω) (p : Ω → ℝ)
    (z : Ω → ι → ℤ) (hp : ∀ ω ∈ I, 0 ≤ p ω) (hp₁ : ∑ ω ∈ I, p ω = 1)
    {ν : ℝ} (hν : 1 ≤ ν) :
    entropy I p z ≤ ν * (∑ ω ∈ I, p ω * ∑ i, |(z ω i : ℝ)|) +
      4 * (Fintype.card ι : ℝ) * Real.exp (-ν) := by
  let A (i : ι) := insert (0 : ℤ) (I.image (fun ω => z ω i))
  let J := piFinset A
  let q (w : ι → ℤ) := Real.exp (-ν * ∑ i, |(w i : ℝ)|)
  have hJ : J.Nonempty := ⟨fun _ => 0, mem_piFinset.mpr (fun _ => mem_insert_self _ _)⟩
  have hz (ω : Ω) (hω : ω ∈ I) : z ω ∈ J :=
    mem_piFinset.mpr (fun _ => mem_insert_of_mem (mem_image_of_mem _ hω))
  have hc := entropy_le_gibbs_weight I p z J q hz hp (fun _ _ => Real.exp_pos _) hJ
  rw [hp₁, one_mul] at hc
  have hsum : (∑ w ∈ J, q w) ≤ (1 + 4 * Real.exp (-ν)) ^ Fintype.card ι := by
    unfold J q
    simp only [mul_sum, Real.exp_sum]
    let weight (_i : ι) (d : ℤ) := Real.exp (-ν * |(d : ℝ)|)
    rw [show (∑ x ∈ piFinset A, ∏ i, weight i (x i)) = ∏ i, ∑ d ∈ A i, weight i d from
      (prod_univ_sum A weight).symm]
    calc
      _ ≤ ∏ _i : ι, (1 + 4 * Real.exp (-ν)) :=
        prod_le_prod (fun _ _ => sum_nonneg fun _ _ => (Real.exp_pos _).le)
          (fun i _ => integer_exp_weight_sum_le (A i) hν)
      _ = _ := by simp
  have hlog : Real.log (∑ w ∈ J, q w) ≤ 4 * (Fintype.card ι : ℝ) * Real.exp (-ν) := by
    have h := Real.log_le_log (sum_pos (fun w hw => Real.exp_pos _) hJ) hsum
    rw [Real.log_pow] at h
    have hl := Real.log_le_sub_one_of_pos (show 0 < 1 + 4 * Real.exp (-ν) by positivity)
    have hm := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
    linarith only [h, hm]
  have hcost : (∑ w ∈ I, p w * -Real.log (q (z w))) =
      ν * ∑ w ∈ I, p w * ∑ i, |(z w i : ℝ)| := by
    rw [mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    simp only [q, Real.log_exp, neg_mul, neg_neg]
    ring
  rw [hcost] at hc
  linarith only [hc, hlog]

end
end RationalSelfSimilarMeasures.FiniteInformation
