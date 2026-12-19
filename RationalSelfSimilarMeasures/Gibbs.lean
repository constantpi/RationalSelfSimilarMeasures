import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The finite Gibbs tilt used in §15.1. -/

open Finset

namespace RationalSelfSimilarMeasures

noncomputable section

/-- Relative entropy on a finite space. The reference law is positive in the
Gibbs estimate below. -/
def finiteKL {ι : Type*} (I : Finset ι) (ν π : ι → ℝ) : ℝ :=
  ∑ i ∈ I, ν i * (Real.log (ν i) - Real.log (π i))

private theorem finiteKL_nonneg {ι : Type*} (I : Finset ι) {ν π : ι → ℝ}
    (hν : ∀ i ∈ I, 0 < ν i) (hπ : ∀ i ∈ I, 0 < π i)
    (hνsum : ∑ i ∈ I, ν i = 1) (hπsum : ∑ i ∈ I, π i = 1) :
    0 ≤ finiteKL I ν π := by
  calc
    0 = ∑ i ∈ I, (ν i - π i) := by rw [sum_sub_distrib, hνsum, hπsum, sub_self]
    _ ≤ _ := by
      refine sum_le_sum fun i hi => ?_
      have h := Real.log_le_sub_one_of_pos (div_pos (hπ i hi) (hν i hi))
      rw [Real.log_div (hπ i hi).ne' (hν i hi).ne'] at h
      have hm := mul_le_mul_of_nonneg_left h (hν i hi).le
      have hc : ν i * (π i / ν i) = π i := by field_simp [(hν i hi).ne']
      simp only [mul_sub, hc, mul_one] at hm ⊢
      linarith

/-- If all tilted expectations of `g` are controlled by `E + C*KL`, the
logarithm of the reference expectation of `exp(s*g)` is at most `s*E` for
positive `s` with `s*C ≤ 1`. -/
theorem log_exp_moment_le {ι : Type*} (I : Finset ι) (π g : ι → ℝ) {C E s : ℝ}
    (hπ : ∀ i ∈ I, 0 < π i) (hπsum : ∑ i ∈ I, π i = 1)
    (hs : 0 < s) (hC : s * C ≤ 1)
    (hest : ∀ ν : ι → ℝ, (∀ i ∈ I, 0 < ν i) → (∑ i ∈ I, ν i) = 1 →
      (∑ i ∈ I, ν i * g i) ≤ E + C * finiteKL I ν π) :
    Real.log (∑ i ∈ I, π i * Real.exp (s * g i)) ≤ s * E := by
  let Z := ∑ i ∈ I, π i * Real.exp (s * g i)
  have hI : I.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty.mp hempty, sum_empty] at hπsum
    exact zero_ne_one hπsum
  have hZ : 0 < Z := sum_pos (fun i hi => mul_pos (hπ i hi) (Real.exp_pos _)) hI
  let ν (i : ι) := π i * Real.exp (s * g i) / Z
  have hν : ∀ i ∈ I, 0 < ν i := fun i hi => div_pos (mul_pos (hπ i hi) (Real.exp_pos _)) hZ
  have hνsum : ∑ i ∈ I, ν i = 1 := by
    simp only [ν, div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv]
    exact div_self hZ.ne'
  have hcost : finiteKL I ν π = s * (∑ i ∈ I, ν i * g i) - Real.log Z := by
    have ht (i) (hi : i ∈ I) :
        ν i * (Real.log (ν i) - Real.log (π i)) =
          s * (ν i * g i) - ν i * Real.log Z := by
      have hl : Real.log (ν i) = Real.log (π i) + s * g i - Real.log Z := by
        dsimp only [ν]
        rw [Real.log_div (mul_pos (hπ i hi) (Real.exp_pos _)).ne' hZ.ne',
          Real.log_mul (hπ i hi).ne' (Real.exp_pos _).ne', Real.log_exp]
      rw [hl]
      ring
    unfold finiteKL
    rw [sum_congr rfl ht, sum_sub_distrib, ← mul_sum, ← sum_mul, hνsum, one_mul]
  have hKL := finiteKL_nonneg I hν hπ hνsum hπsum
  have hE := mul_le_mul_of_nonneg_left (hest ν hν hνsum) hs.le
  have herr := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hC) hKL
  change Real.log Z ≤ s * E
  rw [mul_add] at hE
  rw [sub_mul, one_mul, mul_assoc] at herr
  linarith

/-- The Gibbs distribution realizes the logarithm of the partition sum as
its entropy minus its mean cost. This is the finite step of §7.3. -/
theorem log_sum_exp_eq_entropy_sub_cost {ι : Type*} {I : Finset ι} (hI : I.Nonempty)
    (cost : ι → ℝ) :
    let Z := ∑ i ∈ I, Real.exp (-cost i)
    let p := fun i => Real.exp (-cost i) / Z
    (∀ i, 0 < p i) ∧ (∑ i ∈ I, p i = 1) ∧
      Real.log Z = -(∑ i ∈ I, p i * Real.log (p i)) - ∑ i ∈ I, p i * cost i := by
  dsimp
  set Z := ∑ i ∈ I, Real.exp (-cost i)
  let p : ι → ℝ := fun i => Real.exp (-cost i) / Z
  have hZ : 0 < Z := sum_pos (fun _ _ => Real.exp_pos _) hI
  have hp : ∀ i, 0 < p i := fun i => div_pos (Real.exp_pos _) hZ
  have hsum : ∑ i ∈ I, p i = 1 := by
    simp only [p, div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ hZ.ne'
  refine ⟨hp, hsum, ?_⟩
  change Real.log Z = -(∑ i ∈ I, p i * Real.log (p i)) - ∑ i ∈ I, p i * cost i
  have hlp (i : ι) : Real.log (p i) = -cost i - Real.log Z := by
    dsimp only [p]
    rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
  rw [sum_congr rfl (fun i _ => congrArg (p i * ·) (hlp i))]
  simp only [mul_sub, mul_neg, sum_sub_distrib, sum_neg_distrib, ← sum_mul, hsum, one_mul]
  ring

end
end RationalSelfSimilarMeasures
