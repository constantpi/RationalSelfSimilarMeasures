import RationalSelfSimilarMeasures.OrbitSuperpositionEntropy
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Averaging the rounding-boundary cost in §7.2. -/

open Finset MeasureTheory
open scoped Classical

namespace RationalSelfSimilarMeasures.RoundedOrbit

private theorem boundary_hit_integer {t α η : ℝ} (hη : 0 ≤ η)
    (h : nearBoundary α η (t - (⌊t + α⌋ : ℝ))) :
    ∃ z : ℤ, |t + α - (z : ℝ)| ≤ η := by
  rcases h with h | h
  · refine ⟨⌊t + α⌋, abs_le.mpr ⟨?_, by linarith⟩⟩
    linarith [Int.floor_le (t + α)]
  · refine ⟨⌊t + α⌋ + 1, abs_le.mpr ⟨?_, ?_⟩⟩
    · push_cast
      linarith
    · push_cast
      linarith [Int.lt_floor_add_one (t + α)]

private theorem boundary_hit_distance {t α η : ℝ} (hη : η ≤ 1 / 12)
    (hα : 1 / 3 ≤ α ∧ α ≤ 2 / 3) {z : ℤ} (hz : |t + α - (z : ℝ)| ≤ η) :
    1 / 4 ≤ distanceToInteger t := by
  let q := ⌊t + 1 / 2⌋
  have hlo : (1 / 4 : ℝ) ≤ (z : ℝ) - t := by linarith [(abs_le.mp hz).2, hα.1]
  have hhi : (z : ℝ) - t ≤ 3 / 4 := by linarith [(abs_le.mp hz).1, hα.2]
  change 1 / 4 ≤ |t - (q : ℝ)|
  by_cases h : z ≤ q
  · have hcast : (z : ℝ) ≤ q := by exact_mod_cast h
    exact (show 1 / 4 ≤ - (t - (q : ℝ)) by linarith).trans (neg_le_abs _)
  · have h' : q + 1 ≤ z := Int.add_one_le_iff.mpr (lt_of_not_ge h)
    have hcast : (q : ℝ) + 1 ≤ z := by exact_mod_cast h'
    exact (show 1 / 4 ≤ t - (q : ℝ) by linarith).trans (le_abs_self _)

private noncomputable def roundingBoundaryEnvelope (t η : ℝ) : Set ℝ :=
  if (1 / 4 : ℝ) ≤ distanceToInteger t then
    let z := (⌈t + 1 / 3 - η⌉ : ℤ)
    Set.Icc ((z : ℝ) - t - η) ((z : ℝ) - t + η)
  else ∅

private theorem measurableSet_roundingBoundaryEnvelope (t η : ℝ) :
    MeasurableSet (roundingBoundaryEnvelope t η) := by
  unfold roundingBoundaryEnvelope
  split <;> simp

private theorem mem_roundingBoundaryEnvelope {t α η : ℝ}
    (hη : 0 ≤ η) (hη' : η ≤ 1 / 12) (hα : 1 / 3 ≤ α ∧ α ≤ 2 / 3)
    (h : nearBoundary α η (t - (⌊t + α⌋ : ℝ))) :
    α ∈ roundingBoundaryEnvelope t η := by
  obtain ⟨z, hz⟩ := boundary_hit_integer hη h
  have hdist := boundary_hit_distance hη' hα hz
  rw [roundingBoundaryEnvelope, if_pos hdist]
  let u := t + 1 / 3 - η
  have hj : ⌈u⌉ ≤ z := Int.ceil_le.mpr (by
    dsimp only [u]
    linarith [(abs_le.mp hz).2, hα.1])
  have hj' : z ≤ ⌈u⌉ := by
    by_contra! hc
    have hn : ⌈u⌉ + 1 ≤ z := Int.add_one_le_iff.mpr hc
    have hcast : (⌈u⌉ : ℝ) + 1 ≤ z := by exact_mod_cast hn
    have hl := Int.le_ceil u
    dsimp only [u] at hl
    linarith [(abs_le.mp hz).1, hα.2]
  rw [show ⌈u⌉ = z from le_antisymm hj hj']
  exact ⟨by linarith [(abs_le.mp hz).1], by linarith [(abs_le.mp hz).2]⟩

private theorem volume_roundingBoundaryEnvelope (t η : ℝ) :
    volume (roundingBoundaryEnvelope t η) ≤ ENNReal.ofReal (2 * η) := by
  unfold roundingBoundaryEnvelope
  split
  · rw [Real.volume_Icc, show (↑⌈t + 1 / 3 - η⌉ - t + η) - (↑⌈t + 1 / 3 - η⌉ - t - η) = 2 * η by ring]
  · simp

/-- A rounding boundary hit is supported in an interval of length at most
`2η` in the rounding parameter. Such a hit requires the original point
to be a definite distance from the integers. -/
theorem exists_rounding_boundary_cover (t η : ℝ) (hη : 0 ≤ η) (hη' : η ≤ 1 / 12) :
    ∃ B : Set ℝ, MeasurableSet B ∧ volume B ≤ ENNReal.ofReal (2 * η) ∧
      (B.Nonempty → 1 / 4 ≤ distanceToInteger t) ∧
      ∀ α, 1 / 3 ≤ α → α ≤ 2 / 3 →
        nearBoundary α η (t - (⌊t + α⌋ : ℝ)) → α ∈ B := by
  refine ⟨roundingBoundaryEnvelope t η, measurableSet_roundingBoundaryEnvelope t η,
    volume_roundingBoundaryEnvelope t η, ?_, fun α h₁ h₂ h => ?_⟩
  · unfold roundingBoundaryEnvelope
    split
    · exact fun _ => ‹_›
    · simp
  · exact mem_roundingBoundaryEnvelope hη hη' ⟨h₁, h₂⟩ h

/-- There is a common rounding parameter for which the finite law's
expected boundary count is controlled by the potential. The last residual
is paid for by the additive constant. -/
theorem exists_rounding_with_boundaryCount_le {β : ℝ} {G : ℝ → ℝ} (hG : Potential G) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} (F : Finset Ω) (p x : Ω → ℝ)
      (n : ℕ) {η : ℝ}, 0 < η → η ≤ 1 / 12 →
      (∀ w ∈ F, 0 ≤ p w) → (∑ w ∈ F, p w = 1) →
      ∃ α : ℝ, (1 / 3 ≤ α ∧ α ≤ 2 / 3) ∧
        (∑ w ∈ F, p w * (boundaryCount β α η (x w) n : ℝ)) ≤
          C * η * ((∑ w ∈ F, p w * potentialSum β G n (x w)) + 1) := by
  obtain ⟨c, hc, hcG⟩ := hG.quadratic
  let C := max 1 (16 / c)
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨12 * C, by positivity, fun {Ω} F p x n {η} hη hη' hp hp₁ => ?_⟩
  let E := ∑ w ∈ F, p w * potentialSum β G n (x w)
  have hE : 0 ≤ E := sum_nonneg fun w hw => mul_nonneg (hp w hw) (sum_nonneg fun _ _ => hG.nonneg _)
  let B (w : Ω) (j : ℕ) := roundingBoundaryEnvelope (β ^ j * x w) η
  let f (w : Ω) (j : ℕ) : ℝ → ℝ := (B w j).indicator 1
  let u (α : ℝ) := ∑ w ∈ F, p w * ∑ j ∈ range (n + 1), f w j α
  let A := 12 * η * (C * E + 1)
  have hB (w : Ω) (j : ℕ) : MeasurableSet (B w j) := measurableSet_roundingBoundaryEnvelope _ _
  have hf₀ (w : Ω) (j : ℕ) (α : ℝ) : 0 ≤ f w j α :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hf (w : Ω) (j : ℕ) : Integrable (f w j) volume := by
    apply (integrable_indicator_iff (hB w j)).mpr
    exact integrableOn_const (ne_of_lt ((volume_roundingBoundaryEnvelope _ _).trans_lt ENNReal.ofReal_lt_top))
  have hInt (w : Ω) (j : ℕ) : (∫ α, f w j α) ≤ 2 * η := by
    have hh : (∫ α, f w j α) = (volume (B w j)).toReal :=
      integral_indicator_one (μ := volume) (hB w j)
    rw [hh]
    exact (ENNReal.toReal_le_toReal
      (ne_of_lt ((volume_roundingBoundaryEnvelope _ _).trans_lt ENNReal.ofReal_lt_top))
      ENNReal.ofReal_ne_top).mpr (volume_roundingBoundaryEnvelope _ _) |>.trans_eq
        (ENNReal.toReal_ofReal (by positivity))
  have hIntG (w : Ω) (j : ℕ) : (∫ α, f w j α) ≤ 2 * η * C * G (β ^ j * x w) := by
    by_cases h : (1 / 4 : ℝ) ≤ distanceToInteger (β ^ j * x w)
    · have hG' : c / 16 ≤ G (β ^ j * x w) := by
        have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h 2) hc.le
        linarith only [hh, hcG (β ^ j * x w)]
      have hOne : 1 ≤ C * G (β ^ j * x w) := by
        have hh := mul_le_mul (le_max_right (1 : ℝ) (16 / c)) hG'
          (by positivity : 0 ≤ c / 16) (show 0 ≤ C from zero_le_one.trans hC)
        have hprod : (16 / c) * (c / 16) = 1 := by field_simp
        rwa [hprod] at hh
      exact (hInt w j).trans (by
        simpa only [mul_one, mul_assoc] using mul_le_mul_of_nonneg_left hOne (show 0 ≤ 2 * η by positivity))
    · have he : f w j = 0 := by
        unfold f B roundingBoundaryEnvelope
        rw [if_neg h, Set.indicator_empty']
      simp only [he, Pi.zero_apply, integral_zero]
      exact mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * η) (zero_le_one.trans hC)) (hG.nonneg _)
  have hu : Integrable u volume :=
    integrable_finsetSum _ fun w _ => (integrable_finsetSum _ fun j _ => hf w j).const_mul _
  have hEval : (∫ α, u α) ≤ 2 * η * (C * E + 1) := by
    unfold u
    rw [integral_finsetSum _ (fun w _ => (integrable_finsetSum _ fun j _ => hf w j).const_mul _)]
    have hh (w : Ω) : (∫ α, p w * ∑ j ∈ range (n + 1), f w j α) =
        p w * ∑ j ∈ range (n + 1), ∫ α, f w j α := by
      rw [integral_const_mul, integral_finsetSum _ (fun j _ => hf w j)]
    simp_rw [hh, sum_range_succ]
    calc
      _ ≤ ∑ w ∈ F, p w * (2 * η * C * potentialSum β G n (x w) + 2 * η) := by
        refine sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (add_le_add ?_ (hInt w n)) (hp w hw)
        simp only [potentialSum, mul_sum]
        exact sum_le_sum fun j _ => hIntG w j
      _ = _ := by
        rw [mul_add, mul_one]
        simp only [E, mul_sum, mul_add, sum_add_distrib]
        rw [← sum_mul (s := F) (f := p), hp₁, one_mul]
        congr 1
        exact Finset.sum_congr rfl fun w _ => by ring
  have hObs (α : ℝ) (hα : 1 / 3 ≤ α ∧ α ≤ 2 / 3) :
      (∑ w ∈ F, p w * (boundaryCount β α η (x w) n : ℝ)) ≤ u α := by
    refine sum_le_sum fun w hw => mul_le_mul_of_nonneg_left ?_ (hp w hw)
    simp only [boundaryCount, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    refine sum_le_sum fun j _ => ?_
    split
    · have hmem := mem_roundingBoundaryEnvelope hη.le hη' hα
        (show nearBoundary α η (residual β α (x w) j) from ‹_›)
      exact le_of_eq (Set.indicator_of_mem hmem (fun _ => (1 : ℝ))).symm
    · exact hf₀ w j α
  let I := Set.Icc (1 / 3 : ℝ) (2 / 3)
  have hI : volume I = ENNReal.ofReal (1 / 3) := by dsimp [I]; rw [Real.volume_Icc]; norm_num
  have hA : 0 < A := by positivity
  have hchoice : ∃ α ∈ I, u α ≤ A := by
    by_contra! h
    have hv : Integrable (I.indicator (fun _ => A)) volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by rw [hI]; exact ENNReal.ofReal_ne_top))
    have hle (α : ℝ) : I.indicator (fun _ => A) α ≤ u α := by
      by_cases hi : α ∈ I
      · rw [Set.indicator_of_mem hi]
        exact (h α hi).le
      · rw [Set.indicator_of_notMem hi]
        exact sum_nonneg fun w hw => mul_nonneg (hp w hw) (sum_nonneg fun j _ => hf₀ w j α)
    have hh := (integral_mono hv hu hle).trans hEval
    rw [integral_indicator_const _ measurableSet_Icc, measureReal_def, hI,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 3), smul_eq_mul] at hh
    dsimp only [A] at hh
    have hpos : 0 < η * (C * E + 1) := by positivity
    linarith only [hh, hpos]
  obtain ⟨α, hα, huα⟩ := hchoice
  refine ⟨α, hα, (hObs α hα).trans (huα.trans ?_)⟩
  have hh := mul_nonneg (sub_nonneg.mpr hC) hη.le
  dsimp only [A]
  linarith only [hh]

end RationalSelfSimilarMeasures.RoundedOrbit
