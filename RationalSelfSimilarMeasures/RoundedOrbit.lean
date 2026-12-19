import RationalSelfSimilarMeasures.Targets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Rounded orbits of the expanding rational ratio, as in §§6–7. -/

open scoped BigOperators

namespace RationalSelfSimilarMeasures
namespace RoundedOrbit

/-- The rounded integer at time `j`. -/
noncomputable def rounded (β α x : ℝ) (j : ℕ) : ℤ :=
  ⌊β ^ j * x + α⌋

/-- The real residual at time `j`. -/
noncomputable def residual (β α x : ℝ) (j : ℕ) : ℝ :=
  β ^ j * x - rounded β α x j

/-- The integer error of a rounded orbit at the step from `j` to `j+1`. -/
def error (a b : ℕ) (y : ℕ → ℤ) (j : ℕ) : ℤ :=
  (a : ℤ) * y (j + 1) - (b : ℤ) * y j

/-- The number of nonzero error entries in the specified time interval. -/
def eventCount (a b : ℕ) (y : ℕ → ℤ) (l m : ℕ) : ℕ :=
  ((Finset.range m).filter fun i => error a b y (l + i) ≠ 0).card

/-- Counts add under concatenation of consecutive time intervals. -/
theorem eventCount_add (a b : ℕ) (y : ℕ → ℤ) (l m n : ℕ) :
    eventCount a b y l (m + n) = eventCount a b y l m + eventCount a b y (l + m) n := by
  simp only [eventCount, Finset.card_filter, Finset.sum_range_add, Nat.add_assoc]

theorem eventCount_mono (a b : ℕ) (y : ℕ → ℤ) (l : ℕ) :
    Monotone (eventCount a b y l) := by
  intro m n h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [eventCount_add]
  exact Nat.le_add_right _ _

theorem residual_bounds (β α x : ℝ) (j : ℕ) :
    -α ≤ residual β α x j ∧ residual β α x j < 1 - α := by
  unfold residual rounded
  constructor
  · linarith [Int.floor_le (β ^ j * x + α)]
  · linarith [Int.lt_floor_add_one (β ^ j * x + α)]

theorem abs_residual_le {β α x : ℝ} (hα : 1 / 3 ≤ α ∧ α ≤ 2 / 3) (j : ℕ) :
    |residual β α x j| ≤ 2 / 3 := by
  obtain ⟨hl, hr⟩ := residual_bounds β α x j
  exact abs_le.mpr ⟨by linarith [hα.2], by linarith [hα.1]⟩

/-- The residual recurrence, in a form without denominators. -/
theorem error_eq_residual {a b : ℕ} (ha : a ≠ 0) (α x : ℝ) (j : ℕ) :
    (error a b (rounded ((b : ℝ) / a) α x) j : ℝ) =
      (b : ℝ) * residual ((b : ℝ) / a) α x j -
        (a : ℝ) * residual ((b : ℝ) / a) α x (j + 1) := by
  have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha
  unfold error residual
  push_cast
  rw [pow_succ]
  field_simp
  ring

theorem abs_error_le {a b : ℕ} (ha : a ≠ 0) {α x : ℝ}
    (hα : 1 / 3 ≤ α ∧ α ≤ 2 / 3) (j : ℕ) :
    |(error a b (rounded ((b : ℝ) / a) α x) j : ℝ)| ≤
      (2 / 3 : ℝ) * (a + b) := by
  rw [error_eq_residual ha]
  calc
    _ ≤ |(b : ℝ) * residual ((b : ℝ) / a) α x j| +
        |(a : ℝ) * residual ((b : ℝ) / a) α x (j + 1)| := by
      simpa only [sub_zero, zero_sub, abs_neg] using
        abs_sub_le ((b : ℝ) * residual ((b : ℝ) / a) α x j) (0 : ℝ)
          ((a : ℝ) * residual ((b : ℝ) / a) α x (j + 1))
    _ ≤ (2 / 3 : ℝ) * (a + b) := by
      simp only [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) b),
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) a)]
      nlinarith [mul_le_mul_of_nonneg_left (abs_residual_le (β := (b : ℝ) / a)
        (x := x) hα j) (Nat.cast_nonneg (α := ℝ) b),
        mul_le_mul_of_nonneg_left (abs_residual_le (β := (b : ℝ) / a)
        (x := x) hα (j + 1)) (Nat.cast_nonneg (α := ℝ) a)]

/-- The iteration identity (9) holds for every integer sequence. -/
theorem error_sum_identity (a b : ℕ) (y : ℕ → ℤ) (l m : ℕ) :
    (a : ℤ) ^ m * y (l + m) =
      (b : ℤ) ^ m * y l +
        ∑ i ∈ Finset.range m,
          error a b y (l + i) * (a : ℤ) ^ i * (b : ℤ) ^ (m - 1 - i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsum : (∑ i ∈ Finset.range m,
        error a b y (l + i) * (a : ℤ) ^ i * (b : ℤ) ^ (m + 1 - 1 - i)) =
        (∑ i ∈ Finset.range m,
          error a b y (l + i) * (a : ℤ) ^ i * (b : ℤ) ^ (m - 1 - i)) * b := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hil : i < m := Finset.mem_range.mp hi
      rw [show m + 1 - 1 - i = (m - 1 - i) + 1 by omega, pow_succ, ← mul_assoc]
    rw [Finset.sum_range_succ, hsum]
    rw [show m + 1 - 1 - m = 0 by omega, pow_zero, mul_one,
      show l + (m + 1) = l + m + 1 by omega, pow_succ]
    unfold error at *
    rw [show (b : ℤ) ^ (m + 1) = (b : ℤ) ^ m * b by rw [pow_succ]]
    linear_combination (b : ℤ) * ih

/-- On a run of zero errors the starting integer is divisible by the
corresponding power of `a`. -/
theorem pow_dvd_of_no_events {a b : ℕ} (hc : a.Coprime b) (y : ℕ → ℤ) (l m : ℕ)
    (hz : ∀ i < m, error a b y (l + i) = 0) :
    (a : ℤ) ^ m ∣ y l := by
  have hsum := error_sum_identity a b y l m
  have hzero : (∑ i ∈ Finset.range m,
      error a b y (l + i) * (a : ℤ) ^ i * (b : ℤ) ^ (m - 1 - i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [hz i (Finset.mem_range.mp hi), zero_mul, zero_mul]
  rw [hzero, add_zero] at hsum
  have hcop : IsCoprime ((a : ℤ) ^ m) ((b : ℤ) ^ m) := hc.isCoprime.pow
  apply hcop.dvd_of_dvd_mul_left
  rw [← hsum]
  exact dvd_mul_right _ _

/-- Integer lift for the time shift of §7.1. -/
theorem exists_shift_origin {a b : ℕ} (hc : a.Coprime b) (m s : ℕ) (y₀ : ℤ) :
    ∃ u : ℤ, (a : ℤ) ^ m ∣ u - y₀ ∧ (b : ℤ) ^ s ∣ u := by
  have hcop : IsCoprime ((a : ℤ) ^ m) ((b : ℤ) ^ s) := hc.isCoprime.pow
  obtain ⟨k, v, he⟩ := hcop
  refine ⟨v * (b : ℤ) ^ s * y₀, ⟨-k * y₀, ?_⟩, ⟨v * y₀, by ring⟩⟩
  linear_combination y₀ * he

/-- The residual sum estimate (13), with an explicit constant. -/
theorem sum_abs_residual_le {a b : ℕ} (ha : 0 < a) (hab : a < b) {α x : ℝ}
    (hα : 1 / 3 ≤ α ∧ α ≤ 2 / 3) (m : ℕ) :
    let β := (b : ℝ) / a
    (∑ i ∈ Finset.range (m + 1), |residual β α x i|) ≤
      ((2 / 3 : ℝ) * (a + b) / ((b : ℝ) - a)) *
        (eventCount a b (rounded β α x) 0 m + 1) := by
  dsimp only
  let β := (b : ℝ) / a
  let z := residual β α x
  let e := error a b (rounded β α x)
  have habR : (a : ℝ) < b := by exact_mod_cast hab
  have hbR : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have haR : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hstep (i : ℕ) : (b : ℝ) * |z i| ≤ (a : ℝ) * |z (i + 1)| + |(e i : ℝ)| := by
    have he : (b : ℝ) * z i = (a : ℝ) * z (i + 1) + (e i : ℝ) := by
      dsimp [z, e, β]
      linarith only [error_eq_residual (b := b) (ne_of_gt ha) α x i]
    have ht := abs_add_le ((a : ℝ) * z (i + 1)) (e i : ℝ)
    rw [← he, abs_mul, abs_of_nonneg hbR, abs_mul, abs_of_nonneg haR] at ht
    exact ht
  have hs := Finset.sum_le_sum (s := Finset.range m) fun i _ => hstep i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  have htail : (∑ i ∈ Finset.range m, |z (i + 1)|) ≤
      ∑ i ∈ Finset.range (m + 1), |z i| := by
    rw [Finset.sum_range_succ']
    linarith [abs_nonneg (z 0)]
  have heSum : (∑ i ∈ Finset.range m, |(e i : ℝ)|) ≤
      (eventCount a b (rounded β α x) 0 m : ℝ) * ((2 / 3 : ℝ) * (a + b)) := by
    unfold eventCount
    simp only [zero_add]
    calc
      _ = ∑ i ∈ (Finset.range m).filter (fun i => e i ≠ 0), |(e i : ℝ)| := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : e i = 0 <;> simp [hi]
      _ ≤ _ := by
        simpa only [Finset.sum_const, nsmul_eq_mul] using
          (Finset.sum_le_sum
            (s := (Finset.range m).filter fun i => e i ≠ 0)
            (fun i _ => abs_error_le (b := b) (ne_of_gt ha) (x := x) hα i))
  have hlast : (b : ℝ) * |z m| ≤ (b : ℝ) * (2 / 3) :=
    mul_le_mul_of_nonneg_left (abs_residual_le (β := β) (x := x) hα m) hbR
  change (∑ i ∈ Finset.range (m + 1), |z i|) ≤ _
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr habR)]
  have htail' := mul_le_mul_of_nonneg_left htail haR
  rw [Finset.sum_range_succ] at htail' ⊢
  nlinarith only [hs, heSum, hlast, htail', haR]

private theorem residual_of_int_add {β α x z : ℝ} {j : ℕ} (k : ℤ)
    (hx : β ^ j * x = (k : ℝ) + z) (hlo : -α ≤ z) (hhi : z < 1 - α) :
    residual β α x j = z := by
  have hr : ⌊β ^ j * x + α⌋ = k := by
    apply Int.floor_eq_iff.mpr
    constructor <;> linarith
  unfold residual rounded
  rw [hr, hx]
  ring

/-- The CRT lift realizes a shifted copy of the residuals. Before the start,
the initial residual decays geometrically toward earlier times. -/
theorem exists_shifted_residuals {a b : ℕ} (ha : 0 < a) (hab : a < b) (hc : a.Coprime b)
    {α : ℝ} (hα : 1 / 3 ≤ α ∧ α ≤ 2 / 3) (y₀ : ℤ) (m s : ℕ) :
    ∃ u : ℤ, ∀ x : ℝ, rounded ((b : ℝ) / a) α x 0 = y₀ →
      let β := (b : ℝ) / a
      let x' := ((u : ℝ) + residual β α x 0) / β ^ s
      (∀ j ≤ s, residual β α x' j = residual β α x 0 / β ^ (s - j)) ∧
        (∀ j, s ≤ j → j ≤ m → residual β α x' j = residual β α x (j - s)) := by
  obtain ⟨u, ⟨q, hq⟩, ⟨v, hv⟩⟩ := exists_shift_origin hc m s y₀
  refine ⟨u, fun x hx => ?_⟩
  dsimp only
  let β := (b : ℝ) / a
  let z₀ := residual β α x 0
  let x' := ((u : ℝ) + z₀) / β ^ s
  have haR : 0 < (a : ℝ) := Nat.cast_pos.mpr ha
  have habR : (a : ℝ) < b := Nat.cast_lt.mpr hab
  have hβ : 1 < β := (one_lt_div haR).mpr habR
  obtain ⟨hlo, hhi⟩ := residual_bounds β α x 0
  change (∀ j ≤ s, residual β α x' j = z₀ / β ^ (s - j)) ∧
    (∀ j, s ≤ j → j ≤ m → residual β α x' j = residual β α x (j - s))
  constructor
  · intro j hj
    let d := s - j
    let k : ℤ := (a : ℤ) ^ d * (b : ℤ) ^ j * v
    have hpow : β ^ s = β ^ j * β ^ d := by rw [← pow_add, Nat.add_sub_of_le hj]
    have hk : β ^ d * (k : ℝ) = u := by
      dsimp only [β, k]
      rw [hv, div_pow]
      push_cast
      rw [← show d + j = s by exact Nat.sub_add_cancel hj, pow_add]
      field_simp
    have he : β ^ j * x' = (k : ℝ) + z₀ / β ^ d := by
      dsimp only [x']
      rw [hpow, ← hk]
      field_simp
    apply residual_of_int_add k he
    · apply (le_div_iff₀ (pow_pos (zero_lt_one.trans hβ) _)).mpr
      have h := mul_le_mul_of_nonneg_left (one_le_pow₀ hβ.le (n := d))
        (show 0 ≤ α by linarith [hα.1])
      change -α ≤ z₀ at hlo
      linarith
    · apply (div_lt_iff₀ (pow_pos (zero_lt_one.trans hβ) _)).mpr
      have h := mul_le_mul_of_nonneg_left (one_le_pow₀ hβ.le (n := d))
        (show 0 ≤ 1 - α by linarith [hα.2])
      change z₀ < 1 - α at hhi
      linarith
  · intro j hj hjm
    let d := j - s
    let k : ℤ := (b : ℤ) ^ d * (a : ℤ) ^ (m - d) * q
    have hd : d ≤ m := (Nat.sub_le ..).trans hjm
    have hpow : β ^ j = β ^ d * β ^ s := by rw [← pow_add, Nat.sub_add_cancel hj]
    have hx₀ : x = (y₀ : ℝ) + z₀ := by
      dsimp [z₀, residual]
      rw [hx]
      ring
    have hqR : (u : ℝ) - y₀ = (a : ℝ) ^ m * q := by exact_mod_cast hq
    have hk : β ^ d * ((u : ℝ) - y₀) = (k : ℝ) := by
      dsimp only [β, k]
      have hapow : (a : ℝ) ^ m = (a : ℝ) ^ (m - d) * (a : ℝ) ^ d := by
        rw [← pow_add, Nat.sub_add_cancel hd]
      rw [hqR, div_pow, hapow]
      push_cast
      field_simp
    have he : β ^ j * x' = (k : ℝ) + β ^ d * x := by
      dsimp only [x']
      rw [hpow, ← hk, hx₀]
      field_simp
      ring
    obtain ⟨hl, hr⟩ := residual_bounds β α x d
    apply residual_of_int_add (k + rounded β α x d) _ hl hr
    push_cast
    rw [he]
    unfold residual
    ring

end RoundedOrbit
end RationalSelfSimilarMeasures
