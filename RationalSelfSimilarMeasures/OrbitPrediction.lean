import RationalSelfSimilarMeasures.OrbitPacking
import RationalSelfSimilarMeasures.ConditionalEntropy

/-! The prediction law for §6.3 and the cost of the zero-error runs. -/

open Finset

namespace RationalSelfSimilarMeasures.RoundedOrbit

/-- The common finite alphabet of rounded orbit errors. -/
noncomputable def errorAlphabet (B : ℕ) : Finset ℤ := Icc (- (B : ℤ)) (B : ℤ)

/-- The total probability assigned to the nonzero errors at width `w`. -/
noncomputable def nonzeroPredictionMass (w : ℕ) : ℝ := (((w : ℝ) + 2) ^ 2)⁻¹

private theorem nonzeroPredictionMass_pos (w : ℕ) : 0 < nonzeroPredictionMass w := by
  unfold nonzeroPredictionMass
  positivity

private theorem nonzeroPredictionMass_le_half (w : ℕ) : nonzeroPredictionMass w ≤ 1 / 2 := by
  unfold nonzeroPredictionMass
  rw [← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  nlinarith only [Nat.cast_nonneg (α := ℝ) w, sq_nonneg (w : ℝ)]

/-- The prediction law gives mass `1-(2+w)⁻²` to zero and distributes the
remaining mass uniformly over the nonzero alphabet. -/
noncomputable def errorPrediction (B w : ℕ) (e : ℤ) : ℝ :=
  if e = 0 then 1 - nonzeroPredictionMass w
  else nonzeroPredictionMass w / ((errorAlphabet B).erase 0).card

theorem errorAlphabet_nonzero_card_pos {B : ℕ} (hB : 0 < B) :
    0 < ((errorAlphabet B).erase 0).card := by
  apply card_pos.mpr
  refine ⟨1, mem_erase.mpr ⟨by norm_num, mem_Icc.mpr ⟨?_, ?_⟩⟩⟩
  · have := Int.natCast_nonneg B
    omega
  · exact_mod_cast hB

theorem errorPrediction_pos {B : ℕ} (hB : 0 < B) (w : ℕ) (e : ℤ) :
    0 < errorPrediction B w e := by
  unfold errorPrediction
  split
  · linarith only [nonzeroPredictionMass_le_half w]
  · exact div_pos (nonzeroPredictionMass_pos w) (Nat.cast_pos.mpr (errorAlphabet_nonzero_card_pos hB))

theorem sum_errorPrediction {B : ℕ} (hB : 0 < B) (w : ℕ) :
    ∑ e ∈ errorAlphabet B, errorPrediction B w e = 1 := by
  have h0 : (0 : ℤ) ∈ errorAlphabet B := by simp [errorAlphabet]
  rw [← sum_erase_add _ _ h0]
  unfold errorPrediction
  rw [sum_congr rfl (fun e he => if_neg (mem_erase.mp he).1)]
  simp only [if_true, sum_const, nsmul_eq_mul]
  rw [mul_comm ((↑((errorAlphabet B).erase 0).card : ℝ)),
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (errorAlphabet_nonzero_card_pos hB).ne')]
  ring

theorem prediction_cost_zero (B w : ℕ) :
    -Real.log (errorPrediction B w 0) ≤ 2 * nonzeroPredictionMass w := by
  let q := nonzeroPredictionMass w
  have hq := nonzeroPredictionMass_pos w
  have hhalf := nonzeroPredictionMass_le_half w
  have hp : 0 < 1 - q := by linarith only [hhalf]
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  have heq : (1 - q)⁻¹ - 1 = q / (1 - q) := by field_simp; ring
  rw [heq] at h
  change -Real.log (errorPrediction B w 0) ≤ _
  rw [errorPrediction, if_pos rfl]
  apply h.trans
  rw [div_le_iff₀ hp]
  nlinarith only [mul_nonneg hq.le (show 0 ≤ 1 - 2 * q by linarith only [hhalf])]

theorem prediction_cost_nonzero {B : ℕ} (hB : 0 < B) (w : ℕ) {e : ℤ} (he : e ≠ 0) :
    -Real.log (errorPrediction B w e) =
      2 * Real.log (2 + (w : ℝ)) + Real.log (((errorAlphabet B).erase 0).card : ℝ) := by
  rw [errorPrediction, if_neg he,
    Real.log_div (nonzeroPredictionMass_pos w).ne'
      (Nat.cast_ne_zero.mpr (errorAlphabet_nonzero_card_pos hB).ne')]
  unfold nonzeroPredictionMass
  rw [Real.log_inv, Real.log_pow, add_comm (w : ℝ)]
  norm_num
  ring

private theorem sum_nonzeroPredictionMass_Ico_le (K m : ℕ) :
    (∑ w ∈ Ico (K + 1) (m + 1), nonzeroPredictionMass w) ≤ ((K : ℝ) + 2)⁻¹ := by
  have hterm (w : ℕ) : nonzeroPredictionMass w ≤
      ((w : ℝ) + 1)⁻¹ - ((w : ℝ) + 2)⁻¹ := by
    let t : ℝ := (w : ℝ) + 2
    have ht : 0 < t := by positivity
    have ht' : 0 < t - 1 := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) w]
    change (t ^ 2)⁻¹ ≤ ((w : ℝ) + 1)⁻¹ - t⁻¹
    rw [show (w : ℝ) + 1 = t - 1 by dsimp [t]; ring]
    have hh : (t - 1)⁻¹ - t⁻¹ = 1 / ((t - 1) * t) := by field_simp; ring
    rw [hh, ← one_div]
    exact one_div_le_one_div_of_le (mul_pos ht' ht)
      (by nlinarith only [ht.le])
  have htel (f : ℕ → ℝ) (n : ℕ) : (∑ j ∈ range n, (f j - f (j + 1))) = f 0 - f n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; ring
  apply (sum_le_sum fun w _ => hterm w).trans
  rw [sum_Ico_eq_sum_range]
  let f (n : ℕ) : ℝ := ((K : ℝ) + n + 2)⁻¹
  have hform (j : ℕ) : ((↑(K + 1 + j) : ℝ) + 1)⁻¹ - ((↑(K + 1 + j) : ℝ) + 2)⁻¹ =
      f j - f (j + 1) := by
    dsimp [f]
    push_cast
    ring
  simp_rw [hform]
  rw [htel]
  dsimp [f]
  simp only [Nat.cast_zero, add_zero]
  exact sub_le_self _ (inv_nonneg.mpr (by positivity))

/-- Widths contribute at most two copies of each inverse-square cost per
run. This bound includes all times away from the candidates. -/
theorem noncandidate_prediction_mass_sum_le {a b : ℕ} (hc : a.Coprime b)
    (y : ℕ → ℤ) (m K : ℕ) :
    (∑ i ∈ (range m).filter (fun i => K < candidateWidth a b y m i),
      nonzeroPredictionMass (candidateWidth a b y m i)) ≤
      2 * (eventCount a b y 0 m + 1 : ℝ) * ((K : ℝ) + 2)⁻¹ := by
  classical
  let w := candidateWidth a b y m
  let u := runStart a b y
  let T := runCutoff a b y m
  let E := (range m).filter fun i => error a b y i ≠ 0
  let U := insert 0 (E.image (· + 1))
  let W := Ico (K + 1) (m + 1)
  let I := (range m).filter (fun i => K < w i)
  let L (i : ℕ) := i - u i ≤ T i - i
  let f (i : ℕ) := (u i, w i)
  let c (p : ℕ × ℕ) := nonzeroPredictionMass p.2
  have hu (i : ℕ) (hi : i ∈ I) : u i ∈ U := by
    have him := mem_range.mp (mem_filter.mp hi).1
    rcases runStart_eq_zero_or_event y i with h | ⟨j, hj, he, h⟩
    · exact mem_insert.mpr (Or.inl h)
    · exact mem_insert_of_mem (mem_image.mpr ⟨j, mem_filter.mpr
        ⟨mem_range.mpr (hj.trans him), he⟩, h.symm⟩)
  have hf (i : ℕ) (hi : i ∈ I) : f i ∈ U ×ˢ W := by
    have hm := (mem_range.mp (mem_filter.mp hi).1).le
    exact mem_product.mpr ⟨hu i hi, mem_Ico.mpr ⟨(mem_filter.mp hi).2,
      Nat.lt_succ_of_le (candidateWidth_le_horizon y m i hm)⟩⟩
  have huT (i j : ℕ) (h : u i = u j) : T i = T j := by
    dsimp only [T, runCutoff]
    exact congrArg (fun u => u + Nat.findGreatest (fun d => (a : ℤ) ^ d ∣ y u) (m - u)) h
  have hleft : Set.InjOn f (↑(I.filter L) : Set ℕ) := by
    intro i hi j hj he
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    have hu_eq : u i = u j := congrArg Prod.fst he
    have hw_eq : w i = w j := congrArg Prod.snd he
    have hu_i : u i ≤ i := runStart_le _ _ _ _
    have hu_j : u j ≤ j := runStart_le _ _ _ _
    change i - u i ≤ T i - i at hi'
    change j - u j ≤ T j - j at hj'
    change min (i - u i) (T i - i) = min (j - u j) (T j - j) at hw_eq
    rw [min_eq_left hi', min_eq_left hj'] at hw_eq
    omega
  have hright : Set.InjOn f (↑(I.filter (fun i => ¬ L i)) : Set ℕ) := by
    intro i hi j hj he
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    have hm_i := (mem_range.mp (mem_filter.mp (mem_filter.mp hi).1).1).le
    have hm_j := (mem_range.mp (mem_filter.mp (mem_filter.mp hj).1).1).le
    have hTi : i ≤ T i := le_runCutoff hc y hm_i
    have hTj : j ≤ T j := le_runCutoff hc y hm_j
    have hT := huT i j (congrArg Prod.fst he)
    have hw_eq : w i = w j := congrArg Prod.snd he
    change ¬ (i - u i ≤ T i - i) at hi'
    change ¬ (j - u j ≤ T j - j) at hj'
    change min (i - u i) (T i - i) = min (j - u j) (T j - j) at hw_eq
    rw [min_eq_right (le_of_lt (lt_of_not_ge hi')), min_eq_right (le_of_lt (lt_of_not_ge hj'))] at hw_eq
    omega
  have hsum {J : Finset ℕ} (hJI : J ⊆ I) (hJ : Set.InjOn f (↑J : Set ℕ)) :
      ∑ i ∈ J, nonzeroPredictionMass (w i) ≤ (U.card : ℝ) * ((K : ℝ) + 2)⁻¹ := by
    have hsub : J.image f ⊆ U ×ˢ W := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
      exact hf i (hJI hi)
    calc
      _ = ∑ p ∈ J.image f, c p := (sum_image (fun _ hi _ hj h => hJ hi hj h)).symm
      _ ≤ ∑ p ∈ U ×ˢ W, c p :=
        sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => (nonzeroPredictionMass_pos _).le)
      _ = (U.card : ℝ) * ∑ t ∈ W, nonzeroPredictionMass t := by
        rw [sum_product]
        simp [c, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_nonzeroPredictionMass_Ico_le K m) (Nat.cast_nonneg _)
  have hU := (card_insert_le 0 (E.image (· + 1))).trans (Nat.add_le_add_right card_image_le 1)
  have hER : (U.card : ℝ) ≤ (eventCount a b y 0 m + 1 : ℝ) := by
    have hh : E.card = eventCount a b y 0 m := by simp [E, eventCount]
    change U.card ≤ E.card + 1 at hU
    rw [hh] at hU
    exact_mod_cast hU
  change (∑ i ∈ I, nonzeroPredictionMass (w i)) ≤ _
  rw [← sum_filter_add_sum_filter_not I L]
  nlinarith only [hsum (filter_subset _ _) hleft, hsum (filter_subset _ _) hright,
    mul_le_mul_of_nonneg_right hER (show 0 ≤ ((K : ℝ) + 2)⁻¹ by positivity)]

/-- Per-orbit charge for coding the errors outside candidate positions.
This is the deterministic bound averaged over histories in (12). -/
theorem noncandidate_prediction_cost_le (subspace : External.SchlickeweiSubspaceTheorem)
    {a b : ℕ} (ha : 1 < a) (hab : a < b) (hc : a.Coprime b)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ (m : ℕ) (α x : ℝ), (1 / 3 ≤ α ∧ α ≤ 2 / 3) →
      let y := rounded ((b : ℝ) / a) α x
      (∑ i ∈ (range m).filter (fun i => K < candidateWidth a b y m i),
        -Real.log (errorPrediction (a + b) (candidateWidth a b y m i) (error a b y i))) ≤
        ε * (eventCount a b y 0 m + 1 : ℝ) := by
  classical
  have hB : 0 < a + b := by omega
  let J : ℕ := ((errorAlphabet (a + b)).erase 0).card
  have hJ : 1 ≤ J := errorAlphabet_nonzero_card_pos hB
  have hlogJ : 0 ≤ Real.log (J : ℝ) := Real.log_nonneg (by exact_mod_cast hJ)
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let D := 2 + Real.log (J : ℝ) / Real.log 2
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨K₀, hK₀⟩ := noncandidate_event_log_sum_le subspace ha hab hc
    (ε / (2 * D)) (by positivity)
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (8 / ε)
  let K := max K₀ K₁
  have hK : (K₁ : ℝ) ≤ K := Nat.cast_le.mpr (le_max_right ..)
  have hKε : 4 * ((K : ℝ) + 2)⁻¹ ≤ ε / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have hh := (div_lt_iff₀ hε).mp (hK₁.trans_le hK)
    nlinarith only [hh, hε]
  refine ⟨K, fun m α x hα => ?_⟩
  let y := rounded ((b : ℝ) / a) α x
  let w := candidateWidth a b y m
  let E := (range m).filter (fun i => K < w i)
  let P := E.filter (fun i => error a b y i ≠ 0)
  let P₀ := (range m).filter (fun i => error a b y i ≠ 0 ∧ K₀ < w i)
  let k := eventCount a b y 0 m
  have hlog (t : ℕ) : 0 ≤ Real.log (2 + (t : ℝ)) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) t])
  have hmarks : (∑ i ∈ P, Real.log (2 + (w i : ℝ))) ≤ ε / (2 * D) * (k : ℝ) := by
    refine (sum_le_sum_of_subset_of_nonneg (show P ⊆ P₀ from ?_)
      (fun i _ _ => hlog (w i))).trans (hK₀ m α x hα)
    intro i hi
    obtain ⟨hi, he⟩ := mem_filter.mp hi
    obtain ⟨him, hw⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨him, he, (le_max_left K₀ K₁).trans_lt hw⟩
  have hne (t : ℕ) (e : ℤ) (he : e ≠ 0) :
      -Real.log (errorPrediction (a + b) t e) ≤ D * Real.log (2 + (t : ℝ)) := by
    rw [prediction_cost_nonzero hB t he]
    change 2 * Real.log (2 + (t : ℝ)) + Real.log (J : ℝ) ≤ _
    have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (show (2 : ℝ) ≤ 2 + t from le_add_of_nonneg_right (Nat.cast_nonneg _))
    dsimp only [D]
    rw [add_mul]
    have h' := mul_le_mul_of_nonneg_left hl (div_nonneg hlogJ hlog2.le)
    rw [div_mul_cancel₀ _ hlog2.ne'] at h'
    exact add_le_add_right h' _
  change (∑ i ∈ E, -Real.log (errorPrediction (a + b) (w i) (error a b y i))) ≤
    ε * ((k : ℝ) + 1)
  calc
    _ ≤ (∑ i ∈ E, 2 * nonzeroPredictionMass (w i)) +
        ∑ i ∈ P, D * Real.log (2 + (w i : ℝ)) := by
      have hs : (∑ i ∈ P, D * Real.log (2 + (w i : ℝ))) =
          ∑ i ∈ E, if error a b y i ≠ 0 then D * Real.log (2 + (w i : ℝ)) else 0 := sum_filter ..
      rw [hs, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      by_cases he : error a b y i = 0
      · rw [he]
        simpa using prediction_cost_zero (a + b) (w i)
      · simp only [if_pos he]
        exact (hne _ _ he).trans (le_add_of_nonneg_left (by
          have := nonzeroPredictionMass_pos (w i); positivity))
    _ ≤ 4 * ((k : ℝ) + 1) * ((K : ℝ) + 2)⁻¹ + D * (ε / (2 * D) * (k : ℝ)) := by
      rw [← mul_sum, ← mul_sum]
      have hsum := mul_le_mul_of_nonneg_left (noncandidate_prediction_mass_sum_le hc y m K)
        (show (0 : ℝ) ≤ 2 by norm_num)
      change 2 * (∑ i ∈ E, nonzeroPredictionMass (w i)) ≤
        2 * (2 * ((k : ℝ) + 1) * ((K : ℝ) + 2)⁻¹) at hsum
      exact add_le_add (hsum.trans_eq (by ring)) (mul_le_mul_of_nonneg_left hmarks hD.le)
    _ ≤ _ := by
      have hDε : D * (ε / (2 * D) * (k : ℝ)) = ε / 2 * (k : ℝ) := by
        field_simp
      rw [hDε]
      have hh := mul_le_mul_of_nonneg_right hKε (show 0 ≤ (k : ℝ) + 1 by positivity)
      linarith only [hh, hε]

end RationalSelfSimilarMeasures.RoundedOrbit
