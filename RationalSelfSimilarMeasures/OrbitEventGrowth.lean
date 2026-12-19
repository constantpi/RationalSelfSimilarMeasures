import RationalSelfSimilarMeasures.RoundedOrbit
import Mathlib.Data.Nat.Log

/-! From proportional windows to the uniform logarithmic growth in (10). -/

open Filter

namespace RationalSelfSimilarMeasures.RoundedOrbit

/-- A uniform lower bound tending to infinity on each proportional window
implies growth faster than `log(n+2)` for the whole prefix. This implication
is independent of how the bound on proportional windows was obtained. -/
theorem eventCount_eventually_ge_mul_log {a b A : ℕ} (hA : 1 < A)
    {X : Type*} (y : X → ℕ → ℤ)
    (hw : ∀ q : ℕ, ∃ L : ℕ, ∀ l ≥ L, ∀ x : X,
      q ≤ eventCount a b (y x) l ((A - 1) * l)) (T : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ x : X,
      T * Real.log ((n : ℝ) + 2) ≤ (eventCount a b (y x) 0 n : ℝ) := by
  by_cases hT : 0 ≤ T
  · have hAR : 1 < (A : ℝ) := by exact_mod_cast hA
    let q := ⌈2 * T * Real.log A⌉₊
    have hq : 2 * T * Real.log A ≤ (q : ℝ) := Nat.le_ceil _
    obtain ⟨L, hL⟩ := hw q
    have hpow (j : ℕ) : j ≤ A ^ j := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hpos := Nat.pow_pos (zero_lt_one.trans hA) (n := j)
        rw [pow_succ]
        have h2 := Nat.mul_le_mul_left (A ^ j) (show 2 ≤ A by omega)
        omega
    have hblocks (k : ℕ) (x : X) : q * k ≤ eventCount a b (y x) 0 (A ^ (L + k)) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hAk : A ^ (L + k + 1) = A ^ (L + k) + (A - 1) * A ^ (L + k) := by
          rw [pow_succ', ← one_add_mul, Nat.add_sub_of_le hA.le]
        rw [← Nat.add_assoc, hAk, eventCount_add, zero_add, Nat.mul_succ]
        exact Nat.add_le_add ih (hL _ ((Nat.le_add_right ..).trans (hpow _)) x)
    filter_upwards [eventually_ge_atTop (A ^ (2 * L + 2))] with n hn x
    let J := Nat.log A n
    have hnpos : 0 < n := (Nat.pow_pos (zero_lt_one.trans hA)).trans_le hn
    have hJ : 2 * L + 2 ≤ J := (Nat.le_log_iff_pow_le hA (ne_of_gt hnpos)).mpr hn
    have hnum : n + 2 ≤ A ^ (J + 2) := by
      have hnlt := Nat.lt_pow_succ_log_self hA n
      change n < A ^ (J + 1) at hnlt
      have hpos := Nat.pow_pos (zero_lt_one.trans hA) (n := J + 1)
      rw [show J + 2 = J + 1 + 1 by omega, pow_succ]
      have h2 := Nat.mul_le_mul_left (A ^ (J + 1)) (show 2 ≤ A by omega)
      omega
    have hlog : Real.log ((n : ℝ) + 2) ≤ (J + 2 : ℕ) * Real.log A := by
      have hnR : (n : ℝ) + 2 ≤ (A : ℝ) ^ (J + 2) := by exact_mod_cast hnum
      simpa only [Real.log_pow, Nat.cast_add, Nat.cast_ofNat] using
        Real.log_le_log (by positivity) hnR
    have hk : q * (J - L) ≤ eventCount a b (y x) 0 n := by
      have hh := hblocks (J - L) x
      rw [Nat.add_sub_of_le (show L ≤ J by omega)] at hh
      exact hh.trans (eventCount_mono a b (y x) 0 (Nat.pow_log_le_self _ (ne_of_gt hnpos)))
    have hJR : ((J + 2 : ℕ) : ℝ) ≤ 2 * ((J - L : ℕ) : ℝ) := by
      exact_mod_cast (show J + 2 ≤ 2 * (J - L) by omega)
    have hqR : (q : ℝ) * ((J - L : ℕ) : ℝ) ≤ (eventCount a b (y x) 0 n : ℝ) := by
      exact_mod_cast hk
    calc
      _ ≤ T * ((J + 2 : ℕ) * Real.log A) := mul_le_mul_of_nonneg_left hlog hT
      _ ≤ (2 * T * Real.log A) * ((J - L : ℕ) : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hJR (mul_nonneg hT (Real.log_nonneg hAR.le))
        nlinarith only [h]
      _ ≤ _ := (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)).trans hqR
  · refine Eventually.of_forall fun n x => ?_
    exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hT)
      (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))).trans (Nat.cast_nonneg _)

end RationalSelfSimilarMeasures.RoundedOrbit
