import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp

/-! Shift averaging for two fixed nonnegative sequences, used in [Local entropy by superposition](../PROOF.md#local-entropy-by-superposition). -/

open Finset

namespace RationalSelfSimilarMeasures

private theorem card_shiftsWithin (i j : ℤ) (t ell d : ℕ) :
    ((range (ell + 1)).filter (fun s : ℕ => |i + (s : ℤ) - j - t| ≤ (d : ℤ))).card ≤
      2 * d + 1 := by
  let lo : ℤ := j + t - i - d
  let hi : ℤ := j + t - i + d
  have hcard : (Icc lo hi).card = 2 * d + 1 := by
    rw [Int.card_Icc]
    dsimp [hi, lo]
    omega
  rw [← hcard]
  apply card_le_card_of_injOn (fun s : ℕ => (s : ℤ))
  · intro s hs
    obtain ⟨hl, hr⟩ := abs_le.mp (mem_filter.mp hs).2
    apply mem_Icc.mpr
    dsimp [lo, hi]
    exact ⟨by omega, by omega⟩
  · intro s _ u _ h
    exact Int.ofNat.inj h

/-- Weighted overlap of two finite sequences after fixed shifts. -/
def shiftedOverlap (I J : Finset ℤ) (a b : ℤ → ℝ) (s t d : ℕ) : ℝ :=
  ∑ i ∈ I, ∑ j ∈ J, if |i + (s : ℤ) - j - t| ≤ (d : ℤ) then a i * b j else 0

/-- Averaging two independent uniform shifts in `{0,…,ell}` makes the expected
weighted overlap at distance at most `d` at most
`(2*d+1)/(ell+1) * (∑ i, a i) * (∑ j, b j)`.
Both sequences are fixed before the shifts. -/
theorem shift_average_le (I J : Finset ℤ) (a b : ℤ → ℝ)
    (ha : ∀ i ∈ I, 0 ≤ a i) (hb : ∀ j ∈ J, 0 ≤ b j) (ell d : ℕ) :
    ((∑ t ∈ range (ell + 1), ∑ s ∈ range (ell + 1), shiftedOverlap I J a b s t d) /
      ((ell : ℝ) + 1) ^ (2 : ℕ)) ≤
      ((2 * (d : ℝ) + 1) / ((ell : ℝ) + 1)) * (∑ i ∈ I, a i) * (∑ j ∈ J, b j) := by
  have hS (i j : ℤ) (t : ℕ) (hi : i ∈ I) (hj : j ∈ J) :
      (∑ s ∈ range (ell + 1),
        if |i + (s : ℤ) - j - t| ≤ (d : ℤ) then a i * b j else 0) ≤
          (2 * (d : ℝ) + 1) * (a i * b j) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (ha i hi) (hb j hj))
    exact_mod_cast card_shiftsWithin i j t ell d
  have hT (t : ℕ) :
      ∑ s ∈ range (ell + 1), shiftedOverlap I J a b s t d ≤
        (2 * (d : ℝ) + 1) * ((∑ i ∈ I, a i) * ∑ j ∈ J, b j) := by
    unfold shiftedOverlap
    rw [sum_comm, sum_mul_sum, mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [sum_comm, mul_sum]
    exact sum_le_sum fun j hj => hS i j t hi hj
  have hsum := sum_le_sum (s := range (ell + 1)) (fun t _ => hT t)
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hsum
  have hpos : 0 < (ell : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  apply (div_le_iff₀ (pow_pos hpos _)).2
  convert hsum using 1
  field_simp [hpos.ne']

end RationalSelfSimilarMeasures
