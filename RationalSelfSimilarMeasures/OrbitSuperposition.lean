import RationalSelfSimilarMeasures.OrbitEntropyLocalization
import RationalSelfSimilarMeasures.ShiftAverage
import Mathlib.Analysis.SpecificLimits.Normed

/-! Fixed time shifts and superposition of rounded orbits in §7.1. -/

open Finset

namespace RationalSelfSimilarMeasures.RoundedOrbit

noncomputable section

/-- A common CRT lift for every initial point with the rounded value `y₀`. -/
def shiftOrigin {a b : ℕ} (ha : 0 < a) (hab : a < b) (hc : a.Coprime b) {α : ℝ}
    (hα : 1 / 3 ≤ α ∧ α ≤ 2 / 3) (y₀ : ℤ) (m s : ℕ) : ℤ :=
  Classical.choose (exists_shifted_residuals ha hab hc hα y₀ m s)

/-- The start of a time-shifted orbit for a fixed integer lift. -/
def shiftedStart (β α x : ℝ) (u : ℤ) (s : ℕ) : ℝ :=
  ((u : ℝ) + residual β α x 0) / β ^ s

/-- Residuals before a shift are padded by the backward geometric orbit. -/
def extendedResidual (β α x : ℝ) (j : ℤ) : ℝ :=
  if j < 0 then β ^ j * residual β α x 0 else residual β α x j.toNat

theorem extendedResidual_nat (β α x : ℝ) (j : ℕ) :
    extendedResidual β α x j = residual β α x j := by
  simp [extendedResidual]

/-- The CRT realization agrees with the padded residuals at all retained times. -/
theorem residual_shiftedStart {a b : ℕ} (ha : 0 < a) (hab : a < b) (hc : a.Coprime b)
    {α x : ℝ} (hα : 1 / 3 ≤ α ∧ α ≤ 2 / 3) {y₀ : ℤ} {m s j : ℕ}
    (hx : rounded ((b : ℝ) / a) α x 0 = y₀) (hj : j ≤ m) :
    let β := (b : ℝ) / a
    residual β α (shiftedStart β α x (shiftOrigin ha hab hc hα y₀ m s) s) j =
      extendedResidual β α x ((j : ℤ) - s) := by
  dsimp only
  let β := (b : ℝ) / a
  obtain ⟨hpre, hpost⟩ := Classical.choose_spec
    (exists_shifted_residuals ha hab hc hα y₀ m s) x hx
  change residual β α (shiftedStart β α x (shiftOrigin ha hab hc hα y₀ m s) s) j = _
  unfold extendedResidual
  by_cases h : j < s
  · rw [if_pos (by omega : (j : ℤ) - s < 0)]
    have hpre' := hpre j h.le
    change residual β α (shiftedStart β α x (shiftOrigin ha hab hc hα y₀ m s) s) j =
      residual β α x 0 / β ^ (s - j) at hpre'
    rw [hpre', show (j : ℤ) - s = -((s - j : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, div_eq_mul_inv]
    ring
  · rw [if_neg (by omega : ¬ (j : ℤ) - s < 0), show ((j : ℤ) - s).toNat = j - s by omega]
    exact hpost j (by omega) hj

/-- The padded steps have zero error. After the shift the errors agree with
the retained prefix of the original orbit. -/
theorem error_shiftedStart {a b : ℕ} (ha : 0 < a) (hab : a < b) (hc : a.Coprime b)
    {α x : ℝ} (hα : 1 / 3 ≤ α ∧ α ≤ 2 / 3) {y₀ : ℤ} {m s j : ℕ}
    (hx : rounded ((b : ℝ) / a) α x 0 = y₀) (hj : j < m) :
    let β := (b : ℝ) / a
    error a b (rounded β α (shiftedStart β α x (shiftOrigin ha hab hc hα y₀ m s) s)) j =
      if j < s then 0 else error a b (rounded β α x) (j - s) := by
  dsimp only
  let β := (b : ℝ) / a
  let z := shiftedStart β α x (shiftOrigin ha hab hc hα y₀ m s) s
  apply Int.cast_injective (α := ℝ)
  rw [error_eq_residual ha.ne', residual_shiftedStart ha hab hc hα hx hj.le,
    residual_shiftedStart ha hab hc hα hx (by omega : j + 1 ≤ m)]
  by_cases h : j < s
  · obtain ⟨hpre, _⟩ := Classical.choose_spec
      (exists_shifted_residuals ha hab hc hα y₀ m s) x hx
    have e₁ := residual_shiftedStart (s := s) (j := j) ha hab hc hα hx hj.le
    have e₂ := residual_shiftedStart (s := s) (j := j + 1) ha hab hc hα hx (by omega : j + 1 ≤ m)
    have p₁ := hpre j h.le
    have p₂ := hpre (j + 1) (by omega)
    change residual β α z j = _ at p₁ e₁
    change residual β α z (j + 1) = _ at p₂ e₂
    rw [← e₁, ← e₂, p₁, p₂, if_pos h, Int.cast_zero,
      show s - j = s - (j + 1) + 1 by omega, pow_succ]
    have hb : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ha.trans hab).ne'
    field_simp [hb]; ring
  · rw [if_neg h, error_eq_residual ha.ne']
    rw [show (j : ℤ) - s = ((j - s : ℕ) : ℤ) by omega,
      show ((j + 1 : ℕ) : ℤ) - s = ((j - s + 1 : ℕ) : ℤ) by omega,
      extendedResidual_nat, extendedResidual_nat]


/-- Under a fixed shift, all starts from the same initial rounding cell
have the same shifted initial integer. -/
theorem rounded_shiftedStart_zero_eq {a b : ℕ} (ha : 0 < a) (hab : a < b) (hc : a.Coprime b)
    {α x x' : ℝ} (hα : 1 / 3 ≤ α ∧ α ≤ 2 / 3) {y₀ : ℤ} {m s : ℕ}
    (hx : rounded ((b : ℝ) / a) α x 0 = y₀) (hx' : rounded ((b : ℝ) / a) α x' 0 = y₀) :
    let β := (b : ℝ) / a
    let u := shiftOrigin ha hab hc hα y₀ m s
    rounded β α (shiftedStart β α x u s) 0 = rounded β α (shiftedStart β α x' u s) 0 := by
  dsimp only
  let β := (b : ℝ) / a
  let u := shiftOrigin ha hab hc hα y₀ m s
  have h₁ := residual_shiftedStart (m := m) (s := s) ha hab hc hα hx (Nat.zero_le m)
  have h₂ := residual_shiftedStart (m := m) (s := s) ha hab hc hα hx' (Nat.zero_le m)
  have h (z : ℝ) : extendedResidual β α z (-(s : ℤ)) = residual β α z 0 / β ^ s := by
    cases s with
    | zero => simpa using extendedResidual_nat β α z 0
    | succ s =>
      rw [extendedResidual, if_pos (by omega), zpow_neg, zpow_natCast, div_eq_mul_inv, mul_comm]
  have hh (z : ℝ) (hz : residual β α (shiftedStart β α z u s) 0 =
      extendedResidual β α z (-(s : ℤ))) :
      (rounded β α (shiftedStart β α z u s) 0 : ℝ) = (u : ℝ) / β ^ s := by
    rw [h z] at hz
    have he : shiftedStart β α z u s = (u : ℝ) / β ^ s + residual β α z 0 / β ^ s := by
      rw [shiftedStart, add_div]
    change β ^ 0 * shiftedStart β α z u s - (rounded β α (shiftedStart β α z u s) 0 : ℝ) = _ at hz
    rw [pow_zero, one_mul] at hz
    linarith only [hz, he]
  apply Int.cast_injective (α := ℝ)
  exact (hh x (by simpa only [Nat.cast_zero, zero_sub] using h₁)).trans
    (hh x' (by simpa only [Nat.cast_zero, zero_sub] using h₂)).symm

/-- Fixing the shifts fixes an enclosing interval for the sum of starts.
Its length is at most the number of copies. -/
theorem sum_shiftedStart_mem_Icc {ι : Type*} (I : Finset ι)
    {β α : ℝ} (hβ : 1 ≤ β) (s : ι → ℕ) (u : ι → ℤ) (x : ι → ℝ) :
    let lo := ∑ i ∈ I, ((u i : ℝ) - α) / β ^ s i
    (∑ i ∈ I, shiftedStart β α (x i) (u i) (s i)) ∈ Set.Icc lo (lo + I.card) := by
  dsimp only
  constructor
  · refine sum_le_sum fun i _ => ?_
    exact div_le_div_of_nonneg_right (by linarith [(residual_bounds β α (x i) 0).1])
      (pow_nonneg (zero_le_one.trans hβ) _)
  · have h (i : ι) : shiftedStart β α (x i) (u i) (s i) ≤
          ((u i : ℝ) - α) / β ^ s i + 1 := by
      unfold shiftedStart
      rw [div_le_iff₀ (pow_pos (zero_lt_one.trans_le hβ) _)] -- the shared positive denominator
      have hr := (residual_bounds β α (x i) 0).2
      have hd : (↑(u i) - α) / β ^ s i * β ^ s i = ↑(u i) - α :=
        div_mul_cancel₀ _ (pow_pos (zero_lt_one.trans_le hβ) _).ne'
      rw [add_mul, hd, one_mul]
      linarith [one_le_pow₀ hβ (n := s i)]
    simpa only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] using
      (sum_le_sum (s := I) fun i _ => h i)

/-- Rounded integer sequences with a shared initial value encode the same
information as their error sequences. -/
theorem intOrbit_eq_of_errors {a b m : ℕ} (ha : 0 < a)
    {y z : ℕ → ℤ} (h₀ : y 0 = z 0)
    (he : ∀ j < m, error a b y j = error a b z j) :
    ∀ j ≤ m, y j = z j := by
  intro j
  induction j with
  | zero => exact fun _ => h₀
  | succ j ih =>
    intro hj
    have h := he j (by omega)
    unfold error at h
    rw [ih (by omega)] at h
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr ha.ne' : (a : ℤ) ≠ 0) (sub_left_inj.mp h)

/-- The error of the sum of rounded integer trajectories is the sum of the errors. -/
theorem error_sum_orbits {ι : Type*} (I : Finset ι) (a b : ℕ) (y : ι → ℕ → ℤ) (j : ℕ) :
    error a b (fun k => ∑ i ∈ I, y i k) j = ∑ i ∈ I, error a b (y i) j := by
  simp only [error, mul_sum, sum_sub_distrib]

end
end RationalSelfSimilarMeasures.RoundedOrbit
