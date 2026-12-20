import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Phase averaging for the right-end dyadic partition in §7.2. -/

open MeasureTheory Set

namespace RationalSelfSimilarMeasures

/-- For a uniform phase in `[0,1)`, a fractional part lies below `θ`
with probability at most `θ`. The proof clips the two possible translates
at the endpoints of the phase interval. -/
theorem volume_small_dyadic_phase (q θ : ℝ) :
    volume {u : ℝ | u ∈ Ico 0 1 ∧ Int.fract (q - u) < θ} ≤ ENNReal.ofReal θ := by
  let r := Int.fract q
  have hr₀ : 0 ≤ r := Int.fract_nonneg _
  have hr₁ : r < 1 := Int.fract_lt_one _
  have hfrac (u : ℝ) (hu : u ∈ Ico (0 : ℝ) 1) :
      Int.fract (q - u) = if u ≤ r then r - u else r + 1 - u := by
    have he : q - u = (r - u) + (⌊q⌋ : ℝ) := by unfold r Int.fract; ring
    rw [he, Int.fract_add_intCast]
    by_cases h : u ≤ r
    · rw [if_pos h, Int.fract_eq_self.mpr ⟨sub_nonneg.mpr h, by linarith [hu.1]⟩]
    · rw [if_neg h, Int.fract]
      have hfloor : ⌊r - u⌋ = -1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hu.2],
        by norm_num; linarith⟩
      rw [hfloor]; push_cast; ring
  let S := {u : ℝ | u ∈ Ico 0 1 ∧ Int.fract (q - u) < θ}
  change volume S ≤ _
  by_cases h : θ ≤ r
  · have hs : S ⊆ Icc (r - θ) r := by
      intro u hu
      have hu₀ := hu.1
      have hu₁ := hu.2
      rw [hfrac u hu₀] at hu₁
      by_cases hr : u ≤ r
      · rw [if_pos hr] at hu₁
        exact ⟨by linarith, hr⟩
      · rw [if_neg hr] at hu₁
        have := hu₀.2
        linarith
    refine (measure_mono hs).trans_eq ?_
    rw [Real.volume_Icc, sub_sub_cancel]
  · have hs : S ⊆ Icc 0 r ∪ Icc (r + 1 - θ) 1 := by
      intro u hu
      have hu₁ := hu.2
      rw [hfrac u hu.1] at hu₁
      by_cases hr : u ≤ r
      · exact Or.inl ⟨hu.1.1, hr⟩
      · rw [if_neg hr] at hu₁
        exact Or.inr ⟨by linarith, hu.1.2.le⟩
    refine (measure_mono hs).trans ((measure_union_le _ _).trans ?_)
    rw [Real.volume_Icc, Real.volume_Icc, sub_zero, show 1 - (r + 1 - θ) = θ - r by ring,
      ← ENNReal.ofReal_add hr₀ (sub_nonneg.mpr (le_of_not_ge h)), add_sub_cancel]
/-- Lower endpoint of the dyadic phase interval containing distance `d`. -/
noncomputable def dyadicPhaseStart (u : ℝ) (d : ℕ) : ℝ :=
  (2 : ℝ) ^ ((⌊Real.logb 2 (d : ℝ) - u⌋ : ℤ) + u)

theorem dyadicPhaseStart_bounds (u : ℝ) {d : ℕ} (hd : 0 < d) :
    dyadicPhaseStart u d ≤ d ∧ (d : ℝ) < 2 * dyadicPhaseStart u d := by
  let q := Real.logb 2 (d : ℝ)
  have hq : (2 : ℝ) ^ q = d := Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hd)
  have he₁ : (⌊q - u⌋ : ℝ) + u ≤ q := by linarith [Int.floor_le (q - u)]
  have he₂ : q < (⌊q - u⌋ : ℝ) + u + 1 := by linarith [Int.lt_floor_add_one (q - u)]
  change (2 : ℝ) ^ ((⌊q - u⌋ : ℝ) + u) ≤ d ∧
    (d : ℝ) < 2 * (2 : ℝ) ^ ((⌊q - u⌋ : ℝ) + u)
  rw [← hq]
  refine ⟨Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2) |>.mpr he₁, ?_⟩
  have h := (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr he₂
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, mul_comm] at h
  exact h

/-- If a distance belongs to the short tail next to the right endpoint,
the corresponding phase is in a set of measure at most `log₂(1+2τ)`.
The tail index is counted from the smallest integer in the dyadic block.
The length is allowed to be clipped by the largest available distance. -/
theorem volume_dyadic_tail_le {d : ℕ} (hd : 0 < d) {τ : ℝ}
    (hτ : 0 < τ) (hτ' : τ < 1 / 4) :
    volume {u : ℝ | u ∈ Ico 0 1 ∧
      ∃ m : ℕ, (m : ℝ) ≤ dyadicPhaseStart u d + 1 ∧
        ⌈dyadicPhaseStart u d⌉₊ ≤ d ∧ d - ⌈dyadicPhaseStart u d⌉₊ < ⌊τ * (m : ℝ)⌋₊} ≤
        ENNReal.ofReal (Real.logb 2 (1 + 2 * τ)) := by
  let q := Real.logb 2 (d : ℝ)
  refine (measure_mono (show _ ⊆ {u : ℝ | u ∈ Ico 0 1 ∧ Int.fract (q - u) < Real.logb 2 (1 + 2 * τ)} from ?_)).trans
    (volume_small_dyadic_phase q _)
  intro u hu
  obtain ⟨hu, m, hm, hc, ht⟩ := hu
  let R := dyadicPhaseStart u d
  have hR : 0 < R := Real.rpow_pos_of_pos (by norm_num) _
  have hR₁ : 1 ≤ R := by
    by_contra! h
    have hm' : (m : ℝ) < 2 := by linarith
    have hx : τ * (m : ℝ) < 1 := by
      have hh := mul_lt_mul_of_pos_left hm' hτ
      linarith
    have hf : ⌊τ * (m : ℝ)⌋₊ < 1 := Nat.floor_lt (by positivity) |>.mpr (by exact_mod_cast hx)
    omega
  have hd' : (d : ℝ) < (1 + 2 * τ) * R := by
    have hc' : (⌈R⌉₊ : ℝ) < R + 1 := Nat.ceil_lt_add_one hR.le
    -- The integer tail index is strictly smaller than its floor length.
    have hi : (d : ℝ) - (⌈R⌉₊ : ℕ) + 1 ≤ τ * (m : ℝ) := by
      have hh : d - ⌈R⌉₊ + 1 ≤ ⌊τ * (m : ℝ)⌋₊ := ht
      have hhR : ((d - ⌈R⌉₊ : ℕ) : ℝ) + 1 ≤ (⌊τ * (m : ℝ)⌋₊ : ℕ) := by exact_mod_cast hh
      rw [Nat.cast_sub hc] at hhR
      exact hhR.trans (Nat.floor_le (by positivity))
    nlinarith only [hi, hc', mul_le_mul_of_nonneg_left hm hτ.le, mul_nonneg hτ.le (sub_nonneg.mpr hR₁)]
  have hq : (2 : ℝ) ^ q = d := Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hd)
  have hprod : (2 : ℝ) ^ (Int.fract (q - u)) * R = d := by
    unfold R dyadicPhaseStart
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    convert hq using 2
    unfold Int.fract
    ring
  have hrpow := (lt_of_mul_lt_mul_right (hprod ▸ hd') hR.le)
  have hpos : 0 < 1 + 2 * τ := by positivity
  refine ⟨hu, (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp ?_⟩
  rw [Real.rpow_logb (by norm_num) (by norm_num) hpos]
  exact hrpow

end RationalSelfSimilarMeasures
