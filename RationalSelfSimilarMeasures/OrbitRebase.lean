import RationalSelfSimilarMeasures.OrbitCandidates
import RationalSelfSimilarMeasures.OrbitUniformGrowth

/-! Integer baseline subtraction at a nonzero error. -/

open Finset

namespace RationalSelfSimilarMeasures.RoundedOrbit

private theorem pow_dvd_y_of_runCutoff {a b : ℕ} (ha : a ≠ 0) (hc : a.Coprime b)
    (y : ℕ → ℤ) (i m : ℕ) (hi : i ≤ m) :
    (a : ℤ) ^ (runCutoff a b y m i - i) ∣ y i := by
  let u := runStart a b y i
  let T := runCutoff a b y m i
  have hui : u ≤ i := runStart_le _ _ _ _
  have hiT : i ≤ T := le_runCutoff hc y hi
  have hcut : (a : ℤ) ^ (T - u) ∣ y u := by
    have h := Nat.findGreatest_spec (P := fun d => (a : ℤ) ^ d ∣ y u)
      (Nat.zero_le (m - u)) (by simp : (a : ℤ) ^ 0 ∣ y u)
    simpa [T, runCutoff, u] using h
  obtain ⟨z, hz⟩ := hcut
  have hidentity := error_sum_identity a b y u (i - u)
  have hzero : (∑ j ∈ range (i - u), error a b y (u + j) * (a : ℤ) ^ j *
      (b : ℤ) ^ (i - u - 1 - j)) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    have hji := mem_range.mp hj
    rw [error_eq_zero_of_runStart_le (Nat.le_add_right u j) (by omega : u + j < i),
      zero_mul, zero_mul]
  have hpow : (a : ℤ) ^ (T - u) = (a : ℤ) ^ (i - u) * (a : ℤ) ^ (T - i) := by
    rw [← pow_add, show (i - u) + (T - i) = T - u by omega]
  rw [hzero, add_zero, Nat.add_sub_of_le hui, hz, hpow] at hidentity
  have hcancel : (a : ℤ) ^ (i - u) * y i = (a : ℤ) ^ (i - u) *
      ((a : ℤ) ^ (T - i) * ((b : ℤ) ^ (i - u) * z)) := by
    rw [hidentity]
    ring
  exact ⟨_, mul_left_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr ha)) hcancel⟩

private theorem exists_integral_baseline {a b i m : ℕ} (ha : 0 < a) (hc : a.Coprime b)
    (y : ℕ → ℤ) (hi : i ≤ m) :
    ∃ B : ℕ → ℤ, ∀ j ≤ runCutoff a b y m i - i,
      (B j : ℝ) = ((b : ℝ) / a) ^ j * (y i : ℝ) := by
  let d := runCutoff a b y m i - i
  obtain ⟨k, hk⟩ := pow_dvd_y_of_runCutoff ha.ne' hc y i m hi
  refine ⟨fun j => (b : ℤ) ^ j * (a : ℤ) ^ (d - j) * k, fun j hj => ?_⟩
  have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hpow : (a : ℝ) ^ d = (a : ℝ) ^ j * (a : ℝ) ^ (d - j) := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  rw [hk, div_pow]
  push_cast
  change _ = (b : ℝ) ^ j / (a : ℝ) ^ j * ((a : ℝ) ^ d * (k : ℝ))
  rw [hpow]
  field_simp

/-- The new starting point after subtracting the integer baseline lies in
the compact annulus of Lemma 6.1, and the following errors agree up to
the cutoff. -/
theorem rebase_eventWindow {a b : ℕ} (ha : 1 < a) (hc : a.Coprime b)
    {α x : ℝ} (hα : 1 / 3 ≤ α ∧ α ≤ 2 / 3) (m i : ℕ) (hi : i ≤ m)
    (hne : error a b (rounded ((b : ℝ) / a) α x) i ≠ 0)
    (hiT : i < runCutoff a b (rounded ((b : ℝ) / a) α x) m i) :
    let β := (b : ℝ) / a
    let x' := β * residual β α x i
    (1 / 3 ≤ |x'| ∧ |x'| ≤ 2 * (b : ℝ) + 3) ∧
    ∀ l k : ℕ, l + k + 1 ≤ runCutoff a b (rounded β α x) m i - i →
      eventCount a b (rounded β α x') l k =
        eventCount a b (rounded β α x) (i + 1 + l) k := by
  dsimp only
  let β := (b : ℝ) / a
  let y := rounded β α x
  let T := runCutoff a b y m i
  let x' := β * residual β α x i
  change i < T at hiT
  change (1 / 3 ≤ |x'| ∧ |x'| ≤ 2 * (b : ℝ) + 3) ∧
    ∀ l k : ℕ, l + k + 1 ≤ T - i →
      eventCount a b (rounded β α x') l k = eventCount a b y (i + 1 + l) k
  have ha₀ : 0 < a := by omega
  have haR : 0 < (a : ℝ) := Nat.cast_pos.mpr ha₀
  have hbR : 0 ≤ (b : ℝ) := Nat.cast_nonneg _
  have hβ : 0 ≤ β := div_nonneg hbR haR.le
  have hβa : (a : ℝ) * β = b := by dsimp [β]; field_simp
  obtain ⟨B, hB⟩ := exists_integral_baseline ha₀ hc y hi
  change ∀ j ≤ T - i, (B j : ℝ) = β ^ j * (y i : ℝ) at hB
  have hshift (j : ℕ) : β ^ j * x' = β ^ (i + 1 + j) * x - β ^ (j + 1) * (y i : ℝ) := by
    dsimp [x', residual, y]
    rw [pow_add, pow_succ β i, pow_succ β j]
    ring
  have hfirst : x' = ((y (i + 1) - B 1 : ℤ) : ℝ) + residual β α x (i + 1) := by
    have h := hshift 0
    simp only [pow_zero, one_mul, Nat.add_zero, zero_add, pow_one] at h
    have hB₁ := hB 1 (by omega : 1 ≤ T - i)
    rw [pow_one] at hB₁
    dsimp [residual, y]
    push_cast
    linarith only [h, hB₁]
  have hdiff : y (i + 1) - B 1 ≠ 0 := by
    intro hz
    have he : (y (i + 1) : ℝ) = (B 1 : ℝ) := by exact_mod_cast sub_eq_zero.mp hz
    apply hne
    have h' : (error a b y i : ℝ) = 0 := by
      unfold error
      push_cast
      rw [he, hB 1 (by omega), pow_one]
      rw [← mul_assoc, hβa, sub_self]
    exact Int.cast_eq_zero.mp h'
  constructor
  · have hlo : (1 : ℝ) ≤ |((y (i + 1) - B 1 : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast (show (1 : ℤ) ≤ |y (i + 1) - B 1| by have := abs_pos.mpr hdiff; omega)
    have ht := abs_sub_le x' (0 : ℝ) (residual β α x (i + 1))
    have ht' : x' - residual β α x (i + 1) = ((y (i + 1) - B 1 : ℤ) : ℝ) := by linarith
    simp only [sub_zero, zero_sub, abs_neg, ht'] at ht
    constructor
    · linarith only [hlo, ht, abs_residual_le hα (β := β) (x := x) (i + 1)]
    · change |β * residual β α x i| ≤ _
      rw [abs_mul, abs_of_nonneg hβ]
      have hβb : β ≤ b := div_le_self hbR (by exact_mod_cast ha₀)
      nlinarith only [mul_le_mul_of_nonneg_left (abs_residual_le hα (β := β) (x := x) i) hβ,
        hβb, hbR]
  · intro l k hk
    have hy' (j : ℕ) (hj : j + 1 ≤ T - i) :
        rounded β α x' j = y (i + 1 + j) - B (j + 1) := by
      unfold rounded y
      rw [hshift, ← hB _ hj, sub_add_eq_add_sub, Int.floor_sub_intCast]
      rfl
    have hBstep (j : ℕ) (hj : j + 2 ≤ T - i) : (a : ℤ) * B (j + 2) = (b : ℤ) * B (j + 1) := by
      have h₁ := hB (j + 1) (by omega)
      have h₂ := hB (j + 2) hj
      apply Int.cast_injective (α := ℝ)
      push_cast
      rw [h₁, h₂, show β ^ (j + 2) = β * β ^ (j + 1) by rw [pow_succ']]
      linear_combination (β ^ (j + 1) * (y i : ℝ)) * hβa
    have herr (j : ℕ) (hj : j + 2 ≤ T - i) :
        error a b (rounded β α x') j = error a b y (i + 1 + j) := by
      unfold error
      rw [hy' (j + 1) hj, hy' j (by omega), Nat.add_assoc (i + 1) j 1]
      linear_combination -(hBstep j hj)
    unfold eventCount
    congr 1
    refine filter_congr fun j hj => ?_
    rw [herr _ (by have := mem_range.mp hj; omega)]
    simp only [Nat.add_assoc]

end RationalSelfSimilarMeasures.RoundedOrbit
