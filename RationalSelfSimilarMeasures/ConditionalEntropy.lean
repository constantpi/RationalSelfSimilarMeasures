import RationalSelfSimilarMeasures.Entropy

/-! Finite entropy of a nonnegative mass vector, with its total mass as weight. -/

open Finset

namespace RationalSelfSimilarMeasures

noncomputable section

/-- The entropy of the normalized mass vector multiplied by its total mass. -/
def massEntropy {ι : Type*} (I : Finset ι) (p : ι → ℝ) : ℝ :=
  let W := ∑ i ∈ I, p i
  ∑ i ∈ I, p i * Real.log (W / p i)

theorem massEntropy_eq_sub {ι : Type*} (I : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ I, 0 ≤ p i) :
    massEntropy I p = (∑ i ∈ I, Real.negMulLog (p i)) -
      Real.negMulLog (∑ i ∈ I, p i) := by
  let W := ∑ i ∈ I, p i
  have h (i) (hi : i ∈ I) :
      p i * Real.log (W / p i) = p i * Real.log W + Real.negMulLog (p i) := by
    by_cases hi0 : p i = 0
    · simp [hi0]
    · have hpos := lt_of_le_of_ne (hp i hi) (Ne.symm hi0)
      rw [Real.log_div (hpos.trans_le (single_le_sum hp hi)).ne' hi0, Real.negMulLog]
      ring
  change (∑ i ∈ I, p i * Real.log (W / p i)) = _
  rw [sum_congr rfl h, sum_add_distrib, ← sum_mul, Real.negMulLog]
  ring

theorem massEntropy_nonneg {ι : Type*} (I : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ I, 0 ≤ p i) : 0 ≤ massEntropy I p := by
  apply sum_nonneg
  intro i hi
  by_cases hi0 : p i = 0
  · simp [hi0]
  · have hpos := lt_of_le_of_ne (hp i hi) (Ne.symm hi0)
    exact mul_nonneg hpos.le (Real.log_nonneg ((le_div_iff₀ hpos).mpr
      (by simpa using single_le_sum hp hi)))

theorem massEntropy_pos_of_two_pos {ι : Type*} (I : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ I, 0 ≤ p i) {i j : ι} (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j)
    (hpi : 0 < p i) (hpj : 0 < p j) : 0 < massEntropy I p := by
  classical
  let W := ∑ k ∈ I, p k
  have hW : p i < W := by
    have h2 : ∑ k ∈ ({i, j} : Finset ι), p k ≤ W :=
      sum_le_sum_of_subset_of_nonneg (by
        intro k hk
        rcases mem_insert.mp hk with rfl | hk
        · exact hi
        · rw [mem_singleton.mp hk]; exact hj) fun k hk _ => hp k hk
    rw [sum_pair hne] at h2
    linarith
  have hh : 0 < p i * Real.log (W / p i) :=
    mul_pos hpi (Real.log_pos ((lt_div_iff₀ hpi).mpr (by simpa using hW)))
  change 0 < ∑ k ∈ I, p k * Real.log (W / p k)
  refine hh.trans_le (single_le_sum (f := fun k => p k * Real.log (W / p k))
    (fun k hk => ?_) hi)
  by_cases hk0 : p k = 0
  · simp [hk0]
  · have hpos := lt_of_le_of_ne (hp k hk) (Ne.symm hk0)
    exact mul_nonneg hpos.le (Real.log_nonneg ((le_div_iff₀ hpos).mpr
      (by simpa using single_le_sum hp hk)))

theorem massEntropy_term_le {ι : Type*} (I : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ I, 0 ≤ p i) {i : ι} (hi : i ∈ I) :
    p i * Real.log ((∑ j ∈ I, p j) / p i) ≤ ∑ j ∈ I, p j := by
  let W := ∑ j ∈ I, p j
  have hW : p i ≤ W := single_le_sum hp hi
  by_cases hi0 : p i = 0
  · simpa [hi0] using (hp i hi).trans hW
  · have hpos := lt_of_le_of_ne (hp i hi) (Ne.symm hi0)
    have hh := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (hpos.trans_le hW) hpos)) hpos.le
    have he : p i * (W / p i - 1) = W - p i := by field_simp
    exact hh.trans (he ▸ sub_le_self W hpos.le)

theorem massEntropy_scale {ι : Type*} (I : Finset ι) (p : ι → ℝ)
    (c : ℝ) :
    massEntropy I (fun i => c * p i) = c * massEntropy I p := by
  by_cases hc0 : c = 0
  · simp [hc0, massEntropy]
  · unfold massEntropy
    dsimp only
    have hW : (∑ i ∈ I, c * p i) = c * ∑ i ∈ I, p i := (mul_sum I p c).symm
    rw [hW, mul_sum I (fun i => p i * Real.log ((∑ j ∈ I, p j) / p i)) c]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_div_mul_left _ _ hc0, mul_assoc]

/-- Entropy separates into the entropy of fiber masses and the sum of the
weighted entropies within the fibers. -/
theorem massEntropy_fibers {ι κ : Type*} [DecidableEq κ]
    (I : Finset ι) (J : Finset κ) (f : ι → κ) (p : ι → ℝ)
    (hf : ∀ i ∈ I, f i ∈ J) (hp : ∀ i ∈ I, 0 ≤ p i) :
    massEntropy I p =
      massEntropy J (fun j => ∑ i ∈ I.filter (fun i => f i = j), p i) +
        ∑ j ∈ J, massEntropy (I.filter fun i => f i = j) p := by
  rw [massEntropy_eq_sub I p hp,
    massEntropy_eq_sub _ _ (fun _ _ => sum_nonneg fun i hi => hp i (mem_filter.mp hi).1)]
  simp_rw [massEntropy_eq_sub _ _ (fun i hi => hp i (mem_filter.mp hi).1)]
  rw [sum_sub_distrib, sum_fiberwise_of_maps_to hf, sum_fiberwise_of_maps_to hf]
  ring

/-- Log-sum inequality in the form for comparing nonnegative weighted
conditional entropies. Zero masses give zero terms. -/
theorem logSum_le {ι : Type*} (I : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ I, 0 ≤ p i) (hpq : ∀ i ∈ I, p i ≤ q i) :
    ∑ i ∈ I, p i * Real.log (q i / p i) ≤
      (∑ i ∈ I, p i) * Real.log ((∑ i ∈ I, q i) / (∑ i ∈ I, p i)) := by
  let P := ∑ i ∈ I, p i
  let Q := ∑ i ∈ I, q i
  have hP : 0 ≤ P := sum_nonneg hp
  have hPQ : P ≤ Q := sum_le_sum hpq
  by_cases h0 : P = 0
  · have hpi := (sum_eq_zero_iff_of_nonneg hp).mp h0
    have hL : ∑ i ∈ I, p i * Real.log (q i / p i) = 0 :=
      sum_eq_zero fun i hi => by rw [hpi i hi, zero_mul]
    rw [hL]
    change _ ≤ P * _
    simp [h0]
  have hp' : 0 < P := lt_of_le_of_ne hP (Ne.symm h0)
  have hq' : 0 < Q := hp'.trans_le hPQ
  have ht (i) (hi : i ∈ I) : p i * Real.log (q i / p i) ≤
      p i * Real.log (Q / P) + (P / Q * q i - p i) := by
    by_cases hi0 : p i = 0
    · simpa [hi0] using mul_nonneg (div_nonneg hP hq'.le) ((hp i hi).trans (hpq i hi))
    · have hi' := lt_of_le_of_ne (hp i hi) (Ne.symm hi0)
      have hqi := hi'.trans_le (hpq i hi)
      have hr := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos (div_pos hqi hi') (div_pos hq' hp'))) hi'.le
      rw [Real.log_div (div_pos hqi hi').ne' (div_pos hq' hp').ne'] at hr
      have he : p i * ((q i / p i) / (Q / P) - 1) = P / Q * q i - p i := by
        field_simp
      rw [he] at hr
      linarith [mul_sub (p i) (Real.log (q i / p i)) (Real.log (Q / P))]
  refine (sum_le_sum ht).trans_eq ?_
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    div_mul_cancel₀ _ hq'.ne', sub_self, add_zero]


/-- The entropy of a probability vector is at most the cross entropy with
any positive prediction vector of total mass one. -/
theorem massEntropy_le_crossEntropy {ι : Type*} (I : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ I, 0 ≤ p i) (hq : ∀ i ∈ I, 0 < q i)
    (hp₁ : ∑ i ∈ I, p i = 1) (hq₁ : ∑ i ∈ I, q i = 1) :
    massEntropy I p ≤ -(∑ i ∈ I, p i * Real.log (q i)) := by
  have ht (i : ι) (hi : i ∈ I) :
      p i * (Real.log (q i) - Real.log (p i)) ≤ q i - p i := by
    by_cases hz : p i = 0
    · simpa [hz] using (hq i hi).le
    · have hp' : 0 < p i := lt_of_le_of_ne (hp i hi) (Ne.symm hz)
      have h := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos (hq i hi) hp')) hp'.le
      have he : p i * (q i / p i) = q i := by rw [mul_comm, div_mul_cancel₀ _ hp'.ne']
      rw [Real.log_div (hq i hi).ne' hp'.ne', mul_sub, mul_sub _ (q i / p i), mul_one, he] at h
      simpa only [mul_sub] using h
  have hs := sum_le_sum (s := I) ht
  simp only [mul_sub, sum_sub_distrib, hp₁, hq₁, sub_self] at hs
  rw [massEntropy_eq_sub _ _ hp, hp₁]
  simp only [Real.negMulLog, Real.log_one, mul_zero, sub_zero, neg_mul, sum_neg_distrib]
  linarith only [hs]

/-- A cross-entropy bound for a finite vector of nonnegative masses.
An empty or zero-mass history contributes zero. -/
theorem massEntropy_le_weighted_crossEntropy {ι : Type*} (I : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ I, 0 ≤ p i) (hq : ∀ i ∈ I, 0 < q i)
    (hq₁ : ∑ i ∈ I, q i = 1) :
    massEntropy I p ≤ ∑ i ∈ I, p i * (-Real.log (q i)) := by
  let W := ∑ i ∈ I, p i
  have hW : 0 ≤ W := sum_nonneg hp
  by_cases h0 : W = 0
  · have hz := (sum_eq_zero_iff_of_nonneg hp).mp h0
    unfold massEntropy
    simp only [sum_congr rfl (fun i hi => by rw [hz i hi, zero_mul] :
      ∀ i ∈ I, p i * Real.log ((∑ i ∈ I, p i) / p i) = 0), sum_const_zero]
    exact le_of_eq (sum_eq_zero (fun i hi => by rw [hz i hi, zero_mul])).symm
  · let p' (i : ι) := W⁻¹ * p i
    have hp' (i : ι) (hi : i ∈ I) : 0 ≤ p' i := mul_nonneg (inv_nonneg.mpr hW) (hp i hi)
    have hs : ∑ i ∈ I, p' i = 1 := by
      simp only [p', ← mul_sum]
      exact inv_mul_cancel₀ h0
    have hh := mul_le_mul_of_nonneg_left (massEntropy_le_crossEntropy I p' q hp' hq hs hq₁) hW
    rw [massEntropy_scale, ← mul_assoc, mul_inv_cancel₀ h0, one_mul] at hh
    refine hh.trans_eq ?_
    have hsneg : -(∑ i ∈ I, p' i * Real.log (q i)) =
        ∑ i ∈ I, p' i * (-Real.log (q i)) := by simp only [mul_neg, sum_neg_distrib]
    rw [hsneg, mul_sum]
    exact sum_congr rfl fun j _ => by
      dsimp only [p']
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]

/-- Combining mass vectors on the same set increases their total weighted entropy. -/
theorem sum_massEntropy_le {ι κ : Type*} (I : Finset ι) (J : Finset κ) (p : ι → κ → ℝ)
    (hp : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ p i j) :
    ∑ i ∈ I, massEntropy J (p i) ≤ massEntropy J (fun j => ∑ i ∈ I, p i j) := by
  unfold massEntropy
  dsimp only
  rw [sum_comm]
  refine sum_le_sum fun j hj => ?_
  rw [sum_comm (s := J) (t := I)]
  exact logSum_le I (fun i => p i j) (fun i => ∑ k ∈ J, p i k)
    (fun i hi => hp i hi j hj) (fun i hi => single_le_sum (hp i hi) hj)

/-- A mass vector supported on one index has zero weighted entropy. -/
theorem massEntropy_eq_zero_of_single {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (p : ι → ℝ) (j : ι) (hp : ∀ i ∈ I, i ≠ j → p i = 0) :
    massEntropy I p = 0 := by
  unfold massEntropy
  apply sum_eq_zero
  intro i hi
  by_cases he : i = j
  · have ht := sum_eq_single_of_mem i hi (fun k hk hki => hp k hk (he ▸ hki))
    rw [ht]
    by_cases hz : p i = 0
    · simp [hz]
    · simp [div_self hz]
  · simp [hp i hi he]

/-- Restricting to a subset containing the support preserves weighted entropy. -/
theorem massEntropy_subset_of_zero {ι : Type*} (I J : Finset ι) (p : ι → ℝ)
    (hs : I ⊆ J) (hp : ∀ j ∈ J, j ∉ I → p j = 0) :
    massEntropy I p = massEntropy J p := by
  unfold massEntropy
  rw [sum_subset hs hp]
  exact sum_subset hs (fun j hj hji => by simp [hp j hj hji])

/-- Splitting a label shared by the row and column before combining rows gives
the entropy of that label plus the sum of the weighted row entropies. -/
theorem massEntropy_shared_label {ι κ τ : Type*} [DecidableEq τ]
    (I : Finset ι) (J : Finset κ) (T : Finset τ) (p : ι → κ → ℝ)
    (a : ι → τ) (b : κ → τ) (ha : ∀ i ∈ I, a i ∈ T) (hb : ∀ j ∈ J, b j ∈ T)
    (hp : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ p i j)
    (hzero : ∀ i ∈ I, ∀ j ∈ J, a i ≠ b j → p i j = 0) :
    massEntropy T (fun t => ∑ i ∈ I.filter (fun i => a i = t), ∑ j ∈ J, p i j) +
      (∑ i ∈ I, massEntropy J (p i)) ≤ massEntropy J (fun j => ∑ i ∈ I, p i j) := by
  classical
  have hlabel (t : τ) :
      (∑ j ∈ J.filter (fun j => b j = t), ∑ i ∈ I, p i j) =
        ∑ i ∈ I.filter (fun i => a i = t), ∑ j ∈ J, p i j := by
    rw [sum_comm, sum_filter]
    refine sum_congr rfl fun i hi => ?_
    by_cases h : a i = t
    · rw [if_pos h]
      exact sum_subset (filter_subset _ _) (fun j hj hn =>
        hzero i hi j hj fun he => hn (mem_filter.mpr ⟨hj, he.symm.trans h⟩))
    · rw [if_neg h]
      exact sum_eq_zero fun j hj =>
        hzero i hi j (mem_filter.mp hj).1 fun he => h (he.trans (mem_filter.mp hj).2)
  rw [massEntropy_fibers J T b _ hb (fun j hj => sum_nonneg fun i hi => hp i hi j hj)]
  simp_rw [hlabel]
  apply add_le_add_right
  calc
    _ = ∑ t ∈ T, ∑ i ∈ I.filter (fun i => a i = t),
        massEntropy (J.filter fun j => b j = t) (p i) := by
      rw [← sum_fiberwise_of_maps_to ha (fun i => massEntropy J (p i))]
      refine sum_congr rfl fun t _ => sum_congr rfl fun i hi => ?_
      refine (massEntropy_subset_of_zero _ _ _ (filter_subset _ _) fun j hj hn => ?_).symm
      exact hzero i (mem_filter.mp hi).1 j hj fun he =>
        hn (mem_filter.mpr ⟨hj, he.symm.trans (mem_filter.mp hi).2⟩)
    _ ≤ _ := by
      refine sum_le_sum fun t _ => ?_
      refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i hi _ =>
        massEntropy_nonneg _ _ fun j hj => hp i hi j (mem_filter.mp hj).1)).trans ?_
      exact sum_massEntropy_le _ _ p (fun i hi j hj => hp i hi j (mem_filter.mp hj).1)

/-- Relabeling by an injection preserves weighted entropy. -/
theorem massEntropy_injective_image {ι κ : Type*} [DecidableEq κ]
    (I : Finset ι) (J : Finset κ) (f : ι → κ) (p : ι → ℝ)
    (hf : ∀ i ∈ I, f i ∈ J) (hinj : Set.InjOn f I) (hp : ∀ i ∈ I, 0 ≤ p i) :
    massEntropy J (fun j => ∑ i ∈ I.filter (fun i => f i = j), p i) =
      massEntropy I p := by
  classical
  rw [massEntropy_fibers I J f p hf hp]
  have h (j : κ) : massEntropy (I.filter (fun i => f i = j)) p = 0 := by
    by_cases hne : (I.filter (fun i => f i = j)).Nonempty
    · obtain ⟨i, hi⟩ := hne
      refine massEntropy_eq_zero_of_single _ _ i fun k hk hki => ?_
      have h' := hinj (mem_filter.mp hk).1 (mem_filter.mp hi).1
        ((mem_filter.mp hk).2.trans (mem_filter.mp hi).2.symm)
      exact (hki h').elim
    · simp [not_nonempty_iff_eq_empty.mp hne, massEntropy]
  simp only [h, sum_const_zero, add_zero]

end
end RationalSelfSimilarMeasures
