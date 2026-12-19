import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Elimination of a fixed linear relation after the subspace theorem in §6.1. -/

open Filter Finset Topology

namespace RationalSelfSimilarMeasures

/-- An eventual fixed relation between a diverging rounded coordinate and
powers at increasingly separated exponents has only zero coefficients. The
equation here is the relation after division by `b^m` in §6.1. -/
theorem sparse_orbit_relation_trivial {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (I : Finset ℕ) (d₀ : ℝ) (d : ℕ → ℝ) (y : ℕ → ℝ) (e : ℕ → ℕ → ℕ)
    (hy : Tendsto (fun n => |y n|) atTop atTop)
    (hmono : ∀ n, Monotone (e n))
    (hgap : ∀ i ∈ I, ∀ j ∈ I, i < j →
      Tendsto (fun n => e n j - e n i) atTop atTop)
    (hrel : ∀ᶠ n in atTop, d₀ * y n + ∑ j ∈ I, d j * r ^ e n j = 0) :
    d₀ = 0 ∧ ∀ j ∈ I, d j = 0 := by
  classical
  have hsum (n : ℕ) : |∑ j ∈ I, d j * r ^ e n j| ≤ ∑ j ∈ I, |d j| := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg (pow_nonneg hr₀.le _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hr₀.le hr₁.le)
  have hd₀ : d₀ = 0 := by
    by_contra hn
    have hpos : 0 < |d₀| := abs_pos.mpr hn
    have hlarge : ∀ᶠ n : ℕ in atTop, (∑ j ∈ I, |d j|) / |d₀| + 1 ≤ |y n| :=
      hy.eventually_ge_atTop _
    have hbad : ∀ᶠ _ : ℕ in atTop, False := by
      filter_upwards [hrel, hlarge] with n hnrel hnlarge
      have hbound := hsum n
      have hneg : (∑ j ∈ I, d j * r ^ e n j) = -(d₀ * y n) := by linarith only [hnrel]
      rw [hneg, abs_neg, abs_mul] at hbound
      have h := mul_le_mul_of_nonneg_left hnlarge hpos.le
      rw [mul_add, mul_one] at h
      have hcancel : |d₀| * ((∑ j ∈ I, |d j|) / |d₀|) = ∑ j ∈ I, |d j| := by
        rw [mul_comm, div_mul_cancel₀ _ hpos.ne']
      rw [hcancel] at h
      linarith
    obtain ⟨_, hFalse⟩ := hbad.exists
    exact hFalse
  refine ⟨hd₀, ?_⟩
  let J := I.filter fun j => d j ≠ 0
  by_contra hzero
  push Not at hzero
  obtain ⟨j, hjI, hj⟩ := hzero
  have hJ : J.Nonempty := ⟨j, mem_filter.mpr ⟨hjI, hj⟩⟩
  let i := J.min' hJ
  have hiJ : i ∈ J := min'_mem _ _
  have hiI : i ∈ I := (mem_filter.mp hiJ).1
  have hi : d i ≠ 0 := (mem_filter.mp hiJ).2
  have hless (j) (hj : j ∈ J.erase i) : i < j :=
    lt_of_le_of_ne (min'_le _ _ (mem_erase.mp hj).2) (mem_erase.mp hj).1.symm
  let tail (n : ℕ) := ∑ j ∈ J.erase i, d j * r ^ (e n j - e n i)
  have htail : Tendsto tail atTop (𝓝 0) := by
    have hs (j) (hj : j ∈ J.erase i) :
        Tendsto (fun n => d j * r ^ (e n j - e n i)) atTop (𝓝 0) := by
      have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀.le hr₁).comp
        (hgap i hiI j (filter_subset _ _ (mem_erase.mp hj).2) (hless j hj))
      simpa only [mul_zero, Function.comp_apply] using tendsto_const_nhds.mul ht
    simpa only [sum_const_zero] using tendsto_finsetSum (J.erase i) hs
  have hfactor : ∀ᶠ n in atTop, d i + tail n = 0 := by
    filter_upwards [hrel] with n hnrel
    rw [hd₀, zero_mul, zero_add] at hnrel
    have hsumJ : (∑ j ∈ J, d j * r ^ e n j) = 0 := by
      rw [show J = I.filter (fun j => d j ≠ 0) from rfl, sum_filter]
      calc
        _ = ∑ j ∈ I, d j * r ^ e n j :=
          sum_congr rfl fun j _ => by by_cases h : d j = 0 <;> simp [h]
        _ = 0 := hnrel
    have heq (j) (hj : j ∈ J.erase i) :
        d j * r ^ e n j = r ^ e n i * (d j * r ^ (e n j - e n i)) := by
      rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le (hmono n (hless j hj).le)]
    rw [← sum_erase_add _ _ hiJ, sum_congr rfl heq, ← mul_sum, mul_comm (d i), ← mul_add] at hsumJ
    exact add_comm (tail n) (d i) ▸ (mul_eq_zero.mp hsumJ).resolve_left (pow_ne_zero _ hr₀.ne')
  have hlim : Tendsto (fun n => d i + tail n) atTop (𝓝 (d i)) := by
    simpa only [add_zero] using tendsto_const_nhds.add htail
  have hlim₀ : Tendsto (fun n => d i + tail n) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (hfactor.mono fun n hn => hn.symm)
  exact hi (tendsto_nhds_unique hlim hlim₀)

end RationalSelfSimilarMeasures
