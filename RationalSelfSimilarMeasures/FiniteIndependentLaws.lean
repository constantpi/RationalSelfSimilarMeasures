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

/-- The entropy of independent coordinatewise observations, with total mass
factors retained for use inside history fibers. -/
theorem entropy_pi (I : ι → Finset Ω) (p : ι → Ω → ℝ)
    (f : ι → Ω → A) (hp : ∀ i w, w ∈ I i → 0 ≤ p i w) :
    entropy (piFinset I) (productMass p) (fun w i => f i (w i)) =
      ∑ i, entropy (I i) (p i) (f i) * ∏ j ∈ univ.erase i, ∑ w ∈ I j, p j w := by
  let J (i : ι) := (I i).image (f i)
  let q (i : ι) := outputMass (I i) (p i) (f i)
  rw [entropy_eq_alphabet _ _ _ (piFinset J) (fun w hw => mem_piFinset.mpr
    (fun i => mem_image_of_mem (f i) (mem_piFinset.mp hw i)))]
  have hq : outputMass (piFinset I) (productMass p) (fun w i => f i (w i)) = productMass q :=
    funext (outputMass_pi I p f)
  rw [hq, massEntropy_pi _ _ (fun i v _ => outputMass_nonneg (I i) (p i) (f i) (hp i) v)]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact prod_congr rfl fun j _ => sum_outputMass (I j) (p j) (f j) (J j)
    (fun _ hw => mem_image_of_mem _ hw)

/-- A product law restricted by all the coordinate histories is still a
product of the corresponding individual history fibers. -/
theorem filter_piFinset_histories {B : ι → Type*} (I : ι → Finset Ω)
    (g : (i : ι) → Ω → B i) (h : ∀ i, B i) :
    (piFinset I).filter (fun w => (fun i => g i (w i)) = h) =
      piFinset (fun i => (I i).filter (fun w => g i w = h i)) := by
  ext v
  simp only [mem_filter, mem_piFinset, funext_iff, ← forall_and]

/-- The image of a product under coordinatewise observations is the
product of the coordinate images. -/
theorem image_piFinset_histories {B : ι → Type*} (I : ι → Finset Ω)
    (g : (i : ι) → Ω → B i) :
    (piFinset I).image (fun w i => g i (w i)) = piFinset (fun i => (I i).image (g i)) := by
  ext h
  simp only [mem_image, mem_piFinset, funext_iff]
  exact ⟨fun ⟨w, hw, hh⟩ i => ⟨w i, hw i, hh i⟩, fun hp => by
    choose w hw hh using hp
    exact ⟨w, hw, hh⟩⟩

/-- Summing a distinguished coordinate against the weights of all the
other coordinates in a product. -/
theorem sum_prod_erase_mul_coordinate (I : ι → Finset Ω) (p : ι → Ω → ℝ)
    (i : ι) (f : Ω → ℝ) :
    (∑ w ∈ piFinset I, f (w i) * ∏ j ∈ univ.erase i, p j (w j)) =
      (∑ v ∈ I i, f v) * ∏ j ∈ univ.erase i, ∑ v ∈ I j, p j v := by
  let q (j : ι) (v : Ω) := if j = i then f v else p j v
  have h (w : ι → Ω) : f (w i) * (∏ j ∈ univ.erase i, p j (w j)) = productMass q w := by
    rw [productMass, ← mul_prod_erase _ _ (mem_univ i)]
    congr 1
    · simp only [q, if_pos rfl]
    · exact prod_congr rfl fun j hj => by simp only [q, if_neg (mem_erase.mp hj).1]
  simp_rw [h, sum_productMass]
  rw [← mul_prod_erase _ _ (mem_univ i)]
  congr 1
  · simp only [q, if_pos rfl]
  · exact prod_congr rfl fun j hj => by simp only [q, if_neg (mem_erase.mp hj).1]

/-- The sum of joint entropies in history fibers with product inputs
decomposes into the coordinate conditional entropies. Each next observation
may also depend on its own history. -/
theorem sum_entropy_history_pi {B : Type*} (I : ι → Finset Ω) (p : ι → Ω → ℝ)
    (g : ι → Ω → B) (f : ι → B → Ω → A)
    (hp : ∀ i w, w ∈ I i → 0 ≤ p i w) (hp₁ : ∀ i, ∑ w ∈ I i, p i w = 1) :
    (∑ h ∈ (piFinset I).image (fun w i => g i (w i)),
      entropy ((piFinset I).filter (fun w => (fun i => g i (w i)) = h))
        (productMass p) (fun w i => f i (h i) (w i))) =
      ∑ i, ∑ h ∈ (I i).image (g i),
        entropy ((I i).filter (fun w => g i w = h)) (p i) (f i h) := by
  rw [image_piFinset_histories I g]
  let J (i : ι) := (I i).image (g i)
  let E (i : ι) (h : B) := (I i).filter (fun w => g i w = h)
  let m (i : ι) (h : B) := ∑ w ∈ E i h, p i w
  let H (i : ι) (h : B) := entropy (E i h) (p i) (f i h)
  have hh (h : ι → B) :
      entropy ((piFinset I).filter (fun w => (fun i => g i (w i)) = h))
        (productMass p) (fun w i => f i (h i) (w i)) =
        ∑ i, H i (h i) * ∏ j ∈ univ.erase i, m j (h j) := by
    rw [filter_piFinset_histories I g h]
    exact entropy_pi (fun i => E i (h i)) p _ (fun i w hw => hp i w (mem_filter.mp hw).1)
  simp_rw [hh]
  rw [sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_prod_erase_mul_coordinate J m i (H i)]
  have hm (j : ι) : ∑ h ∈ J j, m j h = 1 :=
    (sum_outputMass (I j) (p j) (g j) (J j) (fun _ hw => mem_image_of_mem _ hw)).trans (hp₁ j)
  simp only [hm, prod_const_one, mul_one]
  rfl

end
end RationalSelfSimilarMeasures.FiniteInformation
