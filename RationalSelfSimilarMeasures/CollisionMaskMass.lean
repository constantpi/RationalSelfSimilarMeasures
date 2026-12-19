import RationalSelfSimilarMeasures.Entropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The collision estimate for the unregularized difference law in §8.1. -/

open Finset

namespace RationalSelfSimilarMeasures
namespace System

noncomputable section

variable (S : System)

/-- Point mass of the difference of two independent copies of a length-`n`
prefix sum. The prefix probabilities have already been aggregated by value. -/
def prefixDifferenceMass (n : ℕ) (t : ℝ) : ℝ :=
  ∑ x ∈ S.prefixValues n, S.prefixMass n x * S.prefixMass n (x - t)

private theorem prefixMass_zero_outside {n : ℕ} {x : ℝ} (hx : x ∉ S.prefixValues n) :
    S.prefixMass n x = 0 := by
  classical
  unfold prefixMass
  refine sum_eq_zero fun w hw => ?_
  have he := (mem_filter.mp hw).2
  exact (hx (mem_image.mpr ⟨w, mem_univ _, he⟩)).elim

/-- Every difference atom is at most the collision probability. -/
theorem prefixDifferenceMass_le_collisionProbability (n : ℕ) (t : ℝ) :
    S.prefixDifferenceMass n t ≤ S.collisionProbability n := by
  classical
  let A := S.prefixValues n
  let B := A.filter fun x => x - t ∈ A
  let q := S.prefixMass n
  have hsupport : S.prefixDifferenceMass n t = ∑ x ∈ B, q x * q (x - t) := by
    rw [prefixDifferenceMass, show B = A.filter (fun x => x - t ∈ A) from rfl, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x - t ∈ A
    · simp [hx, q]
    · simp [hx, S.prefixMass_zero_outside hx]
  have hsq₁ : (∑ x ∈ B, q x ^ 2) ≤ S.collisionProbability n :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x _ _ => sq_nonneg (q x))
  have hsq₂ : (∑ x ∈ B, q (x - t) ^ 2) ≤ S.collisionProbability n := by
    have hmap : B.image (· - t) ⊆ A := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hy).2
    have hinj : Function.Injective (fun x : ℝ => x - t) := fun x y h => sub_left_inj.mp h
    rw [← sum_image (f := fun x => q x ^ 2) (g := fun x => x - t)
      (fun _ _ _ _ h => hinj h)]
    exact sum_le_sum_of_subset_of_nonneg hmap (fun x _ _ => sq_nonneg (q x))
  have hpair : 2 * (∑ x ∈ B, q x * q (x - t)) ≤
      (∑ x ∈ B, q x ^ 2) + ∑ x ∈ B, q (x - t) ^ 2 := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun x _ => by nlinarith only [sq_nonneg (q x - q (x - t))]
  linarith only [hsupport, hsq₁, hsq₂, hpair]

/-- Zero attains the collision bound. This includes exact overlaps and
zero-weight scores since the bound uses the aggregated prefix mass. -/
theorem prefixDifferenceMass_zero (n : ℕ) :
    S.prefixDifferenceMass n 0 = S.collisionProbability n := by
  unfold prefixDifferenceMass collisionProbability
  simp only [sub_zero, pow_two]

end
end System
end RationalSelfSimilarMeasures
