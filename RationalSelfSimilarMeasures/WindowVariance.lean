import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The variance estimate used in [Averaging the ordinary-window cost](../PROOF.md#averaging-the-ordinary-window-cost). -/

open Finset

namespace RationalSelfSimilarMeasures

/-- If the whole window has mean at most `d₁`, the fraction of subwindows
with mean above `θ` is bounded by the variance divided by `(θ-d₁)^2`. -/
theorem bad_window_fraction_le_variance {k : ℕ} (hk : 0 < k)
    (y : Fin k → ℝ) {d₁ θ : ℝ} (hgap : d₁ < θ)
    (hmean : (∑ j, y j) / k ≤ d₁) :
    ((univ.filter (fun j => θ < y j)).card : ℝ) / k ≤
      ((∑ j, (y j) ^ 2) / k - ((∑ j, y j) / k) ^ 2) / (θ - d₁) ^ 2 := by
  let m := (∑ j, y j) / k
  have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hg : 0 < θ - d₁ := sub_pos.mpr hgap
  have hm : (∑ j, y j) = (k : ℝ) * m := by
    dsimp [m]
    field_simp
  have hvar : ∑ j, (y j - m) ^ 2 = (∑ j, (y j) ^ 2) - (k : ℝ) * m ^ 2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum,
      ← sum_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hm]
    ring
  have hcount : ((univ.filter (fun j => θ < y j)).card : ℝ) * (θ - d₁) ^ 2 ≤
      ∑ j, (y j - m) ^ 2 := by
    calc
      _ = ∑ j ∈ univ.filter (fun j => θ < y j), (θ - d₁) ^ 2 := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ univ.filter (fun j => θ < y j), (y j - m) ^ 2 := by
        refine sum_le_sum fun j hj => ?_
        have h := (mem_filter.mp hj).2
        exact pow_le_pow_left₀ hg.le (by dsimp [m]; linarith) _
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ => sq_nonneg _
  rw [hvar] at hcount
  change _ ≤ ((∑ j, (y j) ^ 2) / k - m ^ 2) / (θ - d₁) ^ 2
  apply (le_div_iff₀ (sq_pos_of_pos hg)).2
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hkR).2
  rw [sub_mul, div_mul_cancel₀ _ hkR.ne']
  simpa only [mul_comm (m ^ 2) (k : ℝ)] using hcount

/-- The sum of the successive variance losses in the finite-window averaging argument
is the difference between the initial and the final square sums. -/
theorem window_variance_telescope (B : ℕ → ℝ) (J : ℕ) :
    (∑ j ∈ range J, (B j - B (j + 1))) = B 0 - B J := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, ih]
    ring

end RationalSelfSimilarMeasures
