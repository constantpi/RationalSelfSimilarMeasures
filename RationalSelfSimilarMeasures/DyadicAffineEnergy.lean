import RationalSelfSimilarMeasures.ExternalResults
import Mathlib.Analysis.MeanInequalities

/-! Uniform comparison of dyadic energies under fixed affine changes of variable. -/

open MeasureTheory Finset Set
open scoped Classical ENNReal

namespace RationalSelfSimilarMeasures
namespace DyadicAffineEnergy

noncomputable section

private def cell (a b : ℝ) (i : ℤ) : Set ℝ :=
  {x | ⌊a * x + b⌋ = i}

private theorem measurable_cell (a b : ℝ) (i : ℤ) : MeasurableSet (cell a b i) := by
  have hm : Measurable (fun x : ℝ => a * x + b) :=
    (measurable_const.mul measurable_id).add measurable_const
  convert hm (measurableSet_Ico (a := (i : ℝ)) (b := (i : ℝ) + 1)) using 1
  ext x
  exact Int.floor_eq_iff

private theorem cell_disjoint (a b : ℝ) : Pairwise (fun i j => Disjoint (cell a b i) (cell a b j)) :=
  fun _ _ hij => Set.disjoint_left.mpr fun _ hi hj => hij (hi.symm.trans hj)

private theorem cell_cover (a b : ℝ) : ⋃ i : ℤ, cell a b i = Set.univ :=
  Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨⌊a * x + b⌋, rfl⟩

private def energy (μ : Measure ℝ) (q a b : ℝ) : ℝ≥0∞ :=
  ∑' i, μ (cell a b i) ^ q

private theorem energy_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] {q : ℝ}
    (hq : 1 ≤ q) (a b : ℝ) : energy μ q a b ≤ 1 := by
  have hs : ∑' i, μ (cell a b i) = 1 := by
    rw [← measure_iUnion (cell_disjoint a b) (measurable_cell a b), cell_cover, measure_univ]
  rw [energy, ← hs]
  refine ENNReal.tsum_le_tsum fun i => ?_
  simpa only [ENNReal.rpow_one] using ENNReal.rpow_le_rpow_of_exponent_ge prob_le_one hq

private theorem energy_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] {q : ℝ}
    (a b : ℝ) : 0 < energy μ q a b := by
  have hs : ∑' i, μ (cell a b i) = 1 := by
    rw [← measure_iUnion (cell_disjoint a b) (measurable_cell a b), cell_cover, measure_univ]
  obtain ⟨i, hi⟩ : ∃ i, μ (cell a b i) ≠ 0 := by
    by_contra! h
    simp [h] at hs
  exact (ENNReal.rpow_pos (bot_lt_iff_ne_bot.mpr hi) (measure_ne_top _ _)).trans_le
    (ENNReal.le_tsum i)

/-- Indices of cells of the second grid that can meet a given cell of the first. -/
private def neighbors (a b c d : ℝ) (K : ℕ) (i : ℤ) : Finset ℤ :=
  let j := ⌊c * (((i : ℝ) - b) / a) + d⌋
  Finset.Icc j (j + K)

private theorem card_neighbors (a b c d : ℝ) (K : ℕ) (i : ℤ) :
    (neighbors a b c d K i).card = K + 1 := by
  unfold neighbors
  rw [Int.card_Icc]
  omega

private theorem mem_neighbors {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c) {K : ℕ}
    (hK : c / a ≤ K) {i j : ℤ} {x : ℝ}
    (hi : x ∈ cell a b i) (hj : x ∈ cell c d j) : j ∈ neighbors a b c d K i := by
  let t := c * (((i : ℝ) - b) / a) + d
  have hi' := Int.floor_eq_iff.mp hi
  have h₁ : ((i : ℝ) - b) / a ≤ x := by
    rw [div_le_iff₀ ha]
    linarith
  have h₂ : x < ((i : ℝ) - b) / a + 1 / a := by
    rw [← add_div, lt_div_iff₀ ha]
    linarith
  have hlo : t ≤ c * x + d := by
    dsimp only [t]
    exact add_le_add_left (mul_le_mul_of_nonneg_left h₁ hc.le) _
  have hhi : c * x + d < t + K := by
    have hm := mul_lt_mul_of_pos_left h₂ hc
    dsimp only [t]
    rw [mul_add, mul_one_div] at hm
    linarith
  change ⌊c * x + d⌋ = j at hj
  change j ∈ Finset.Icc ⌊t⌋ (⌊t⌋ + K)
  rw [← hj, Finset.mem_Icc, ← Int.floor_add_natCast]
  exact ⟨Int.floor_mono hlo, Int.floor_mono hhi.le⟩

private theorem tsum_rpow_le {ι : Type*} (f : ι → ℝ≥0∞) {q : ℝ} (hq : 1 ≤ q) :
    ∑' i, f i ^ q ≤ (∑' i, f i) ^ q := by
  have hnonneg := zero_le_one.trans hq
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  refine le_trans ?_ (ENNReal.rpow_le_rpow (ENNReal.sum_le_tsum s) hnonneg)
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (add_le_add_right ih (f i ^ q)).trans (ENNReal.add_rpow_le_rpow_add _ _ hq)

private theorem energy_compare (μ : Measure ℝ) {q a b c d : ℝ} (hq : 1 ≤ q)
    (ha : 0 < a) (hc : 0 < c) {K : ℕ} (hK : c / a ≤ K) :
    energy μ q a b ≤ ((K + 1 : ℕ) : ℝ≥0∞) ^ (q - 1) * energy μ q c d := by
  let S (i j : ℤ) := cell a b i ∩ cell c d j
  let C : ℝ≥0∞ := ((K + 1 : ℕ) : ℝ≥0∞) ^ (q - 1)
  have hrow (i : ℤ) :
      cell a b i = ⋃ j ∈ neighbors a b c d K i, S i j := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, S]
    exact ⟨fun hi => ⟨⌊c * x + d⌋, mem_neighbors ha hc hK hi rfl, hi, rfl⟩,
      fun ⟨_, _, hi, _⟩ => hi⟩
  have hrowM (i : ℤ) : μ (cell a b i) = ∑ j ∈ neighbors a b c d K i, μ (S i j) := by
    conv_lhs => rw [hrow i]
    apply measure_biUnion_finset
    · intro j _ k _ hjk
      exact (cell_disjoint c d hjk).mono inter_subset_right inter_subset_right
    · exact fun j _ => (measurable_cell a b i).inter (measurable_cell c d j)
  have hcol (j : ℤ) : ∑' i, μ (S i j) = μ (cell c d j) := by
    rw [← measure_iUnion]
    · simp only [S, ← Set.iUnion_inter, cell_cover, univ_inter]
    · exact fun i k hik =>
        (cell_disjoint a b hik).mono inter_subset_left inter_subset_left
    · exact fun i => (measurable_cell a b i).inter (measurable_cell c d j)
  calc
    energy μ q a b ≤ ∑' i, C * ∑' j, μ (S i j) ^ q := by
      refine ENNReal.tsum_le_tsum fun i => ?_
      rw [hrowM]
      refine ((ENNReal.rpow_sum_le_const_mul_sum_rpow (neighbors a b c d K i)
        (fun j => μ (S i j)) hq).trans_eq (by rw [card_neighbors])).trans ?_
      gcongr
      exact ENNReal.sum_le_tsum _
    _ = C * ∑' j, ∑' i, μ (S i j) ^ q := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
    _ ≤ C * energy μ q c d := by
      gcongr
      exact ENNReal.tsum_le_tsum fun j => by
        simpa only [hcol] using tsum_rpow_le (fun i => μ (S i j)) hq

private theorem energy_eq_real (μ : Measure ℝ) [IsProbabilityMeasure μ] {q : ℝ}
    (hq : 1 ≤ q) (a b : ℝ) :
    (energy μ q a b).toReal = ∑' i, (μ (cell a b i)).toReal ^ q := by
  rw [energy, ENNReal.tsum_toReal_eq]
  · simp only [ENNReal.toReal_rpow]
  · intro i
    exact ne_top_of_le_ne_top ENNReal.one_ne_top
      ((ENNReal.le_tsum (f := fun i => μ (cell a b i) ^ q) i).trans (energy_le_one μ hq a b))

private theorem dyadicEnergy_map (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {q : ℝ} (hq : 1 ≤ q) (m : ℕ) (r t : ℝ) :
    External.dyadicEnergy (μ.map (fun x => t + r * x)) q m =
      (energy μ q (2 ^ m * r) (2 ^ m * t)).toReal := by
  rw [energy_eq_real μ hq, External.dyadicEnergy]
  have hf : Measurable (fun x : ℝ => t + r * x) :=
    measurable_const.add (measurable_const.mul measurable_id)
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  congr 1
  funext i
  rw [Measure.map_apply hf measurableSet_Ico]
  congr 3
  ext x
  change ((i : ℝ) / 2 ^ m ≤ t + r * x ∧ t + r * x < ((i : ℝ) + 1) / 2 ^ m) ↔ _
  rw [div_le_iff₀ h2, lt_div_iff₀ h2]
  change _ ↔ ⌊(2 ^ m * r) * x + 2 ^ m * t⌋ = i
  rw [Int.floor_eq_iff]
  have he : (t + r * x) * (2 : ℝ) ^ m = (2 ^ m * r) * x + 2 ^ m * t := by ring
  rw [he]

private theorem dyadicEnergy_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {q : ℝ} (hq : 1 ≤ q) (m : ℕ) :
    External.dyadicEnergy μ q m = (energy μ q (2 ^ m) 0).toReal := by
  simpa using dyadicEnergy_map μ hq m 1 0

/-- The dyadic q-energy is strictly positive and bounded by one for
probability measures. -/
theorem dyadicEnergy_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {q : ℝ} (hq : 1 ≤ q) (m : ℕ) :
    0 < External.dyadicEnergy μ q m ∧ External.dyadicEnergy μ q m ≤ 1 := by
  rw [dyadicEnergy_eq μ hq]
  have hle := energy_le_one μ hq (2 ^ m) 0
  exact ⟨ENNReal.toReal_pos (ne_of_gt (energy_pos μ (q := q) (2 ^ m) 0))
    (ne_top_of_le_ne_top ENNReal.one_ne_top hle),
    (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one⟩

/-- For a fixed positive scale the dyadic q-energies before and after
affine pushforward differ by at most a uniform multiplicative factor. -/
theorem affine_comparison {r q : ℝ} (hr : 0 < r) (hq : 1 ≤ q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ) (t : ℝ),
      External.dyadicEnergy (μ.map (fun x => t + r * x)) q m ≤ C * External.dyadicEnergy μ q m ∧
      External.dyadicEnergy μ q m ≤ C * External.dyadicEnergy (μ.map (fun x => t + r * x)) q m := by
  obtain ⟨K, hK⟩ := exists_nat_ge (max r (1 / r))
  let C : ℝ≥0∞ := ((K + 1 : ℕ) : ℝ≥0∞) ^ (q - 1)
  have hC : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hq) (by simp)
  have hC1 : 1 ≤ C := by
    dsimp only [C]
    exact (ENNReal.one_rpow _).symm.trans_le
      (ENNReal.rpow_le_rpow (by exact_mod_cast Nat.succ_pos K) (sub_nonneg.mpr hq))
  refine ⟨C.toReal, (ENNReal.toReal_mono hC hC1).trans_eq' ENNReal.toReal_one, ?_⟩
  intro μ _ m t
  rw [dyadicEnergy_eq μ hq, dyadicEnergy_map μ hq]
  let a : ℝ := 2 ^ m
  have ha : 0 < a := by positivity
  have har : 0 < a * r := mul_pos ha hr
  have h₁ : a / (a * r) ≤ K := by
    rw [div_mul_eq_div_div, div_self ha.ne']
    exact (le_max_right _ _).trans hK
  have h₂ : a * r / a ≤ K := by
    rw [mul_comm a r, mul_div_cancel_right₀ _ ha.ne']
    exact (le_max_left _ _).trans hK
  constructor
  · have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top hC
      (ne_top_of_le_ne_top ENNReal.one_ne_top (energy_le_one μ hq a 0)))
      (energy_compare μ hq har ha (b := a * t) (d := 0) h₁)
    rwa [ENNReal.toReal_mul] at hh
  · have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top hC
      (ne_top_of_le_ne_top ENNReal.one_ne_top (energy_le_one μ hq (a * r) (a * t))))
      (energy_compare μ hq ha har (b := 0) (d := a * t) h₂)
    rwa [ENNReal.toReal_mul] at hh

end
end DyadicAffineEnergy
end RationalSelfSimilarMeasures
