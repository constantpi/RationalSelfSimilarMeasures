import RationalSelfSimilarMeasures.FiniteInformation
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Independent finite copies, including their conditional mass vectors. -/

open Finset Fintype
open scoped Classical

namespace RationalSelfSimilarMeasures.FiniteInformation

noncomputable section

local instance (priority := high) classicalEqIndependent (T : Type*) : DecidableEq T := Classical.decEq T

variable {ι : Type*} [Fintype ι] {Ω A : Type*}

/-- The weight of a tuple under the independent product law. -/
def productMass (p : ι → Ω → ℝ) (w : ι → Ω) : ℝ := ∏ i, p i (w i)

theorem productMass_nonneg (I : ι → Finset Ω) (p : ι → Ω → ℝ)
    (hp : ∀ i w, w ∈ I i → 0 ≤ p i w) {w : ι → Ω} (hw : w ∈ piFinset I) :
    0 ≤ productMass p w :=
  prod_nonneg fun i _ => hp i (w i) (mem_piFinset.mp hw i)

theorem sum_productMass (I : ι → Finset Ω) (p : ι → Ω → ℝ) :
    ∑ w ∈ piFinset I, productMass p w = ∏ i, ∑ v ∈ I i, p i v :=
  (prod_univ_sum I p).symm

/-- Coordinatewise observations of independent inputs are independent. -/
theorem outputMass_pi (I : ι → Finset Ω) (p : ι → Ω → ℝ)
    (f : ι → Ω → A) (v : ι → A) :
    outputMass (piFinset I) (productMass p) (fun w i => f i (w i)) v =
      ∏ i, outputMass (I i) (p i) (f i) (v i) := by
  unfold outputMass
  rw [prod_univ_sum]
  congr 1
  ext w
  simp only [mem_filter, mem_piFinset, funext_iff, ← forall_and]

theorem sum_productMass_mul_coordinate (I : ι → Finset Ω) (p : ι → Ω → ℝ)
    (i : ι) (f : Ω → ℝ) :
    (∑ w ∈ piFinset I, productMass p w * f (w i)) =
      (∑ z ∈ I i, p i z * f z) * ∏ j ∈ univ.erase i, ∑ z ∈ I j, p j z := by
  let q (j : ι) (z : Ω) := p j z * if j = i then f z else 1
  have hq (w : ι → Ω) : productMass q w = productMass p w * f (w i) := by
    unfold productMass q
    rw [prod_mul_distrib, Fintype.prod_eq_single i (fun k hk => if_neg hk), if_pos rfl]
  simp_rw [← hq, sum_productMass]
  rw [← mul_prod_erase _ _ (mem_univ i)]
  congr 1
  · simp [q]
  · exact prod_congr rfl fun j hj => by simp [q, (mem_erase.mp hj).1]

/-- Any two distinct copies are independent even after applying separate
functions to their samples. -/
theorem sum_productMass_mul_pair (I : ι → Finset Ω) (p : ι → Ω → ℝ)
    {i j : ι} (hij : i ≠ j) (f g : Ω → ℝ)
    (hp : ∀ k, ∑ z ∈ I k, p k z = 1) :
    (∑ w ∈ piFinset I, productMass p w * f (w i) * g (w j)) =
      (∑ z ∈ I i, p i z * f z) * ∑ z ∈ I j, p j z * g z := by
  let q (k : ι) (z : Ω) := p k z * if k = i then f z else 1
  have hq (w : ι → Ω) : productMass q w = productMass p w * f (w i) := by
    unfold productMass q
    rw [prod_mul_distrib, Fintype.prod_eq_single i (fun k hk => if_neg hk), if_pos rfl]
  simp_rw [← hq]
  rw [sum_productMass_mul_coordinate I q, ← mul_prod_erase _ _ (mem_erase.mpr ⟨hij, mem_univ i⟩)]
  rw [show (∑ z ∈ I j, q j z * g z) = ∑ z ∈ I j, p j z * g z by simp [q, hij.symm],
    show (∑ z ∈ I i, q i z) = ∑ z ∈ I i, p i z * f z by simp [q]]
  have hh : (∏ k ∈ (univ.erase j).erase i, ∑ z ∈ I k, q k z) = 1 := by
    refine prod_eq_one fun k hk => ?_
    simp [q, (mem_erase.mp hk).1, hp]
  rw [hh, mul_one, mul_comm]

/-- The entropy of independent finite coordinates is the sum of the
coordinate entropies, with the other coordinates' total masses as weights.
In particular this applies to unnormalized masses in a history fiber. -/
theorem massEntropy_pi (I : ι → Finset Ω) (p : ι → Ω → ℝ)
    (hp : ∀ i w, w ∈ I i → 0 ≤ p i w) :
    massEntropy (piFinset I) (productMass p) =
      ∑ i, massEntropy (I i) (p i) * ∏ j ∈ univ.erase i, ∑ w ∈ I j, p j w := by
  let m (i : ι) := ∑ w ∈ I i, p i w
  let c (i : ι) (w : Ω) := Real.log (m i / p i w)
  unfold massEntropy
  rw [sum_productMass]
  have he (w : ι → Ω) (hw : w ∈ piFinset I) :
      productMass p w * Real.log ((∏ i, m i) / productMass p w) =
        ∑ i, productMass p w * c i (w i) := by
    rw [← mul_sum]
    by_cases h : ∃ i, p i (w i) = 0
    · obtain ⟨i, hi⟩ := h
      have hz : productMass p w = 0 := prod_eq_zero (mem_univ i) hi
      rw [hz, zero_mul, zero_mul]
    · push Not at h
      unfold productMass
      rw [← prod_div_distrib]
      have hn (i : ι) : m i ≠ 0 := by
        have hm := single_le_sum (s := I i) (hp i) (mem_piFinset.mp hw i)
        exact ((lt_of_le_of_ne (hp i _ (mem_piFinset.mp hw i)) (h i).symm).trans_le hm).ne'
      rw [Real.log_prod (fun i _ => div_ne_zero (hn i) (h i))]
  rw [sum_congr rfl he, sum_comm]
  exact sum_congr rfl fun i _ => sum_productMass_mul_coordinate I p i (c i)

end
end RationalSelfSimilarMeasures.FiniteInformation
