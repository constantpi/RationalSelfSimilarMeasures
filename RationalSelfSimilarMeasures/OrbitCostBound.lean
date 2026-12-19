import RationalSelfSimilarMeasures.RoundedOrbit

/-! The quadratic potential controls how often the rounded orbit has a nonzero error. -/

open Finset

namespace RationalSelfSimilarMeasures.RoundedOrbit

private theorem abs_le_two_distanceToInteger {z : ℝ} (hz : |z| ≤ 2 / 3) :
    |z| ≤ 2 * distanceToInteger z := by
  obtain ⟨hl, hr⟩ := abs_le.mp hz
  have h1 : (-1 : ℤ) ≤ ⌊z + 1 / 2⌋ := Int.le_floor.mpr (by norm_num; linarith)
  have h2 : ⌊z + 1 / 2⌋ < (2 : ℤ) := Int.floor_lt.mpr (by norm_num; linarith)
  have he : ⌊z + 1 / 2⌋ = -1 ∨ ⌊z + 1 / 2⌋ = 0 ∨ ⌊z + 1 / 2⌋ = 1 := by omega
  unfold distanceToInteger
  rcases he with he | he | he
  · rw [he]
    push_cast
    rw [abs_of_nonneg (by linarith : 0 ≤ z - (-1 : ℝ))]
    linarith
  · simpa only [he, Int.cast_zero, sub_zero, two_mul] using
      (le_add_of_nonneg_right (abs_nonneg z) : |z| ≤ |z| + |z|)
  · rw [he]
    push_cast
    rw [abs_of_nonpos (by linarith : z - (1 : ℝ) ≤ 0)]
    linarith

private theorem distanceToInteger_residual (β α x : ℝ) (j : ℕ) :
    distanceToInteger (residual β α x j) = distanceToInteger (β ^ j * x) := by
  unfold distanceToInteger residual
  rw [show β ^ j * x - ↑(rounded β α x j) + 1 / 2 =
      β ^ j * x + 1 / 2 - ↑(rounded β α x j) by ring,
    Int.floor_sub_intCast, Int.cast_sub]
  congr 1
  ring

/-- The contribution of all nonzero errors except the final step is bounded
by the sum of the potentials within the same horizon. This is the count
estimate used in §§7.2–7.3. -/
theorem eventCount_le_cost_add_one {a b : ℕ} (ha : 0 < a) {G : ℝ → ℝ}
    (hG : Potential G) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α x : ℝ), 1 / 3 ≤ α ∧ α ≤ 2 / 3 → ∀ n : ℕ,
      let β := (b : ℝ) / a
      (eventCount a b (rounded β α x) 0 n : ℝ) ≤
        C * orbitCost β (fun _ => G) (fun _ : Fin n => false) x + 1 := by
  obtain ⟨c, hc, hquad⟩ := hG.quadratic
  let β := (b : ℝ) / a
  have hA : 0 < (a : ℝ) + b := by positivity
  let B : ℝ := 4 * ((a : ℝ) + b) ^ 2 / c
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨2 * B, by positivity, fun α x hα n => ?_⟩
  let e := error a b (rounded β α x)
  let z := residual β α x
  let F (j : ℕ) := G (β ^ j * x)
  have hf₀ (j : ℕ) : 0 ≤ F j := hG.nonneg _
  have hpoint (j : ℕ) : (if e j ≠ 0 then (1 : ℝ) else 0) ≤ B * (F j + F (j + 1)) := by
    by_cases he : e j = 0
    · simpa only [he, ne_self_iff_false, if_false] using
        mul_nonneg hB.le (add_nonneg (hf₀ j) (hf₀ (j + 1)))
    rw [if_pos he]
    have haR : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    have hbR : (0 : ℝ) ≤ b := Nat.cast_nonneg _
    have he₁ : (1 : ℝ) ≤ |(e j : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast (show (1 : ℤ) ≤ |e j| from by
        have := abs_pos.mpr he
        omega)
    have ht := abs_sub_le ((b : ℝ) * z j) (0 : ℝ) ((a : ℝ) * z (j + 1))
    simp only [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg haR,
      abs_of_nonneg hbR] at ht
    have heq := error_eq_residual (b := b) (ne_of_gt ha) α x j
    change (e j : ℝ) = (b : ℝ) * z j - (a : ℝ) * z (j + 1) at heq
    rw [← heq] at ht
    have hlarge : 1 / ((a : ℝ) + b) ≤ |z j| ∨ 1 / ((a : ℝ) + b) ≤ |z (j + 1)| := by
      by_contra h
      push Not at h
      obtain ⟨h₁, h₂⟩ := h
      have hmul₁ := mul_le_mul_of_nonneg_left h₁.le hbR
      have hmul₂ := mul_lt_mul_of_pos_left h₂ (Nat.cast_pos.mpr ha : 0 < (a : ℝ))
      have hu : ((a : ℝ) + b) * (1 / ((a : ℝ) + b)) = 1 := by field_simp
      nlinarith only [he₁, ht, hmul₁, hmul₂, hu]
    have hlargeCost (k : ℕ) (hk : 1 / ((a : ℝ) + b) ≤ |z k|) : 1 ≤ B * F k := by
      have hz := abs_le_two_distanceToInteger (abs_residual_le (β := β) (x := x) hα k)
      rw [distanceToInteger_residual] at hz
      have hf := hquad (β ^ k * x)
      change _ ≤ F k at hf
      have hd : 1 ≤ (2 * ((a : ℝ) + b)) * distanceToInteger (β ^ k * x) := by
        have h := (div_le_iff₀ hA).mp (hk.trans hz)
        nlinarith only [h]
      have hd' := pow_le_pow_left₀ zero_le_one hd 2
      have hBc : B * c = 4 * ((a : ℝ) + b) ^ 2 := by dsimp [B]; field_simp
      calc
        1 ≤ (2 * ((a : ℝ) + b) * distanceToInteger (β ^ k * x)) ^ 2 := by simpa using hd'
        _ = B * (c * distanceToInteger (β ^ k * x) ^ 2) := by
          rw [← mul_assoc, hBc]
          ring
        _ ≤ B * F k := mul_le_mul_of_nonneg_left hf hB.le
    rcases hlarge with h | h
    · exact (hlargeCost j h).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (hf₀ (j + 1))) hB.le)
    · exact (hlargeCost (j + 1) h).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (hf₀ j)) hB.le)
  cases n with
  | zero => simp [eventCount, orbitCost]
  | succ m =>
    have hsum := sum_le_sum (s := range m) fun i _ => hpoint i
    simp only [mul_add, sum_add_distrib, ← mul_sum] at hsum
    have hpre : (∑ i ∈ range m, F i) ≤ ∑ i ∈ range (m + 1), F i := by
      rw [sum_range_succ]
      exact le_add_of_nonneg_right (hf₀ _)
    have hpost : (∑ i ∈ range m, F (i + 1)) ≤ ∑ i ∈ range (m + 1), F i := by
      rw [sum_range_succ']
      exact le_add_of_nonneg_right (hf₀ _)
    have hcSum : ((eventCount a b (rounded β α x) 0 (m + 1) : ℕ) : ℝ) ≤
        (∑ i ∈ range m, if e i ≠ 0 then (1 : ℝ) else 0) + 1 := by
      have hcast : (eventCount a b (rounded β α x) 0 (m + 1) : ℝ) =
          ∑ i ∈ range (m + 1), if e i ≠ 0 then (1 : ℝ) else 0 := by
        rw [eventCount, card_filter, Nat.cast_sum]
        refine sum_congr rfl fun i _ => ?_
        by_cases h : e i = 0 <;> simp [e] at h ⊢
      rw [hcast, sum_range_succ]
      have he : (if e m ≠ 0 then (1 : ℝ) else 0) ≤ 1 := by split <;> norm_num
      exact add_le_add_right he _
    change (eventCount a b (rounded β α x) 0 (m + 1) : ℝ) ≤ _
    unfold orbitCost
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => F j) (m + 1)]
    nlinarith only [hcSum, hsum, mul_le_mul_of_nonneg_left hpre hB.le,
      mul_le_mul_of_nonneg_left hpost hB.le]

end RationalSelfSimilarMeasures.RoundedOrbit
