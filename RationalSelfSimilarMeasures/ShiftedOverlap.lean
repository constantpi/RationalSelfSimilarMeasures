import RationalSelfSimilarMeasures.OrbitPotential
import RationalSelfSimilarMeasures.FiniteIndependentLaws

/-! Shift averages apply to fixed supported sequences restricted to an
arbitrary common observation window. -/

open Finset

namespace RationalSelfSimilarMeasures

noncomputable section

/-- Observe a translated finite sequence, filling outside its support with zero. -/
def shiftedWeight (I : Finset ℤ) (a : ℤ → ℝ) (s : ℕ) (k : ℤ) : ℝ :=
  if k - (s : ℤ) ∈ I then a (k - s) else 0

theorem shiftedWeight_nonneg (I : Finset ℤ) (a : ℤ → ℝ)
    (ha : ∀ i ∈ I, 0 ≤ a i) (s : ℕ) (k : ℤ) : 0 ≤ shiftedWeight I a s k := by
  unfold shiftedWeight
  split
  · exact ha _ ‹_›
  · exact le_rfl

/-- The overlap clipped at both ends is controlled by the original
independent uniform shift average. -/
theorem clipped_shift_average_le (D I J : Finset ℤ) (a b : ℤ → ℝ)
    (ha : ∀ i ∈ I, 0 ≤ a i) (hb : ∀ j ∈ J, 0 ≤ b j) (ell : ℕ) :
    ((∑ t ∈ range (ell + 1), ∑ s ∈ range (ell + 1),
        ∑ k ∈ D, shiftedWeight I a s k * shiftedWeight J b t k) / ((ell : ℝ) + 1) ^ 2) ≤
      (1 / ((ell : ℝ) + 1)) * (∑ i ∈ I, a i) * (∑ j ∈ J, b j) := by
  classical
  have hbound (s t : ℕ) :
      (∑ k ∈ D, shiftedWeight I a s k * shiftedWeight J b t k) ≤
        ∑ i ∈ I, ∑ j ∈ J, if |i + (s : ℤ) - j - t| ≤ (0 : ℤ) then a i * b j else 0 := by
    let E := D.filter fun k => k - (s : ℤ) ∈ I ∧ k - (t : ℤ) ∈ J
    let f (k : ℤ) := (k - (s : ℤ), k - (t : ℤ))
    let g (p : ℤ × ℤ) := if |p.1 + (s : ℤ) - p.2 - t| ≤ (0 : ℤ) then a p.1 * b p.2 else 0
    have hf : Function.Injective f := fun _ _ h => sub_left_inj.mp (congrArg Prod.fst h)
    have hsub : E.image f ⊆ I ×ˢ J := by
      intro p hp
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hp
      exact mem_product.mpr (mem_filter.mp hk).2
    calc
      _ = ∑ k ∈ E, g (f k) := by
        simp only [E, sum_filter, shiftedWeight]
        refine sum_congr rfl fun k _ => ?_
        by_cases h₁ : k - (s : ℤ) ∈ I <;> by_cases h₂ : k - (t : ℤ) ∈ J <;>
          simp [h₁, h₂, g, f]
      _ = ∑ p ∈ E.image f, g p := (sum_image (fun _ _ _ _ h => hf h)).symm
      _ ≤ ∑ p ∈ I ×ˢ J, g p :=
        sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => by
          obtain ⟨hi, hj⟩ := mem_product.mp hp
          unfold g
          split
          · exact mul_nonneg (ha _ hi) (hb _ hj)
          · exact le_rfl)
      _ = _ := sum_product ..
  have hh := sum_le_sum (s := range (ell + 1)) fun t _ =>
    sum_le_sum (s := range (ell + 1)) fun s _ => hbound s t
  have hv := div_le_div_of_nonneg_right hh (show 0 ≤ ((ell : ℝ) + 1) ^ 2 by positivity)
  refine hv.trans ?_
  simpa only [shiftedOverlap, Nat.cast_zero, mul_zero, zero_add] using shift_average_le I J a b ha hb ell 0

/-- First sample a sequence, then choose its independent uniform time shift. -/
def shiftSampleMass {Ω : Type*} (p : Ω → ℝ) (ell : ℕ) (z : Ω × ℕ) : ℝ :=
  p z.1 / ((ell : ℝ) + 1)

theorem sum_shiftSampleMass {Ω : Type*} (F : Finset Ω) (p : Ω → ℝ)
    (hp : ∑ w ∈ F, p w = 1) (ell : ℕ) :
    ∑ z ∈ F ×ˢ range (ell + 1), shiftSampleMass p ell z = 1 := by
  rw [sum_product]
  simp only [shiftSampleMass, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hd : (ell : ℝ) + 1 ≠ 0 := by positivity
  simp only [mul_div_cancel₀ _ hd, hp]

/-- The mean clipped overlap of two independent samples and shifts.
The supports and the arrays associated with each sample are fixed before shifting. -/
theorem sampled_shift_overlap_le {Ω : Type*} (F : Finset Ω) (p : Ω → ℝ)
    (hp : ∀ w ∈ F, 0 ≤ p w) (D I J : Finset ℤ) (a b : Ω → ℤ → ℝ)
    (ha : ∀ w ∈ F, ∀ k ∈ I, 0 ≤ a w k) (hb : ∀ w ∈ F, ∀ k ∈ J, 0 ≤ b w k) (ell : ℕ) :
    let S := F ×ˢ range (ell + 1)
    let q := shiftSampleMass p ell
    (∑ k ∈ D, (∑ v ∈ S, q v * shiftedWeight I (a v.1) v.2 k) *
      (∑ w ∈ S, q w * shiftedWeight J (b w.1) w.2 k)) ≤
      ((∑ v ∈ F, p v * ∑ i ∈ I, a v i) * (∑ w ∈ F, p w * ∑ j ∈ J, b w j)) /
        ((ell : ℝ) + 1) := by
  classical
  dsimp only
  let L := (ell : ℝ) + 1
  let T := range (ell + 1)
  let A (v : Ω) (s : ℕ) (k : ℤ) := shiftedWeight I (a v) s k
  let B (w : Ω) (t : ℕ) (k : ℤ) := shiftedWeight J (b w) t k
  have hA (k : ℤ) :
      (∑ z ∈ F ×ˢ T, shiftSampleMass p ell z * A z.1 z.2 k) =
        (∑ v ∈ F, p v * ∑ s ∈ T, A v s k) / L := by
    rw [sum_product, sum_div]
    simp only [shiftSampleMass, mul_sum, sum_div, div_mul_eq_mul_div, L]
  have hB (k : ℤ) :
      (∑ z ∈ F ×ˢ T, shiftSampleMass p ell z * B z.1 z.2 k) =
        (∑ w ∈ F, p w * ∑ t ∈ T, B w t k) / L := by
    rw [sum_product, sum_div]
    simp only [shiftSampleMass, mul_sum, sum_div, div_mul_eq_mul_div, L]
  change (∑ k ∈ D, (∑ z ∈ F ×ˢ T, shiftSampleMass p ell z * A z.1 z.2 k) *
    (∑ z ∈ F ×ˢ T, shiftSampleMass p ell z * B z.1 z.2 k)) ≤ _
  simp_rw [hA, hB, div_mul_div_comm, ← pow_two]
  calc
    _ = ∑ v ∈ F, ∑ w ∈ F, (p v * p w) *
      ((∑ t ∈ T, ∑ s ∈ T, ∑ k ∈ D, A v s k * B w t k) / L ^ 2) := by
        simp only [mul_div_assoc', sum_div, sum_mul, mul_sum]
        rw [sum_comm (s := D) (t := F)]
        conv_rhs => rw [sum_comm (s := F) (t := F)]
        refine sum_congr rfl fun w _ => ?_
        rw [sum_comm (s := D) (t := T), sum_comm (s := F) (t := T)]
        refine sum_congr rfl fun t _ => ?_
        rw [sum_comm (s := D) (t := F)]
        refine sum_congr rfl fun v _ => ?_
        rw [sum_comm (s := D) (t := T)]
        exact sum_congr rfl fun s _ => sum_congr rfl fun k _ => by ring
    _ ≤ ∑ v ∈ F, ∑ w ∈ F, (p v * p w) *
      ((1 / L) * (∑ i ∈ I, a v i) * (∑ j ∈ J, b w j)) :=
        sum_le_sum fun v hv => sum_le_sum fun w hw => mul_le_mul_of_nonneg_left
          (clipped_shift_average_le D I J (a v) (b w) (ha v hv) (hb w hw) ell)
          (mul_nonneg (hp v hv) (hp w hw))
    _ = _ := by
      simp only [mul_sum, sum_mul, sum_div]
      conv_rhs =>
        arg 2
        intro w
        rw [sum_comm (s := J) (t := F)]
      conv_rhs => rw [sum_comm (s := F) (t := F)]
      refine sum_congr rfl fun v _ => ?_
      exact sum_congr rfl fun w _ => sum_congr rfl fun j _ =>
        sum_congr rfl fun i _ => by unfold L; ring

local instance (priority := high) shiftInteractionEq (T : Type*) : DecidableEq T :=
  FiniteInformation.classicalEqIndependent T

/-- Pair interactions of independently sampled and shifted arrays, summed over a
fixed observation window. The factor counts unordered pairs of distinct copies. -/
theorem sampled_shift_interaction_le {Ω ι : Type*} [Fintype ι]
    (F : Finset Ω) (p : Ω → ℝ) (hp : ∀ w ∈ F, 0 ≤ p w) (hp₁ : ∑ w ∈ F, p w = 1)
    (D I : Finset ℤ) (a : Ω → ℤ → ℝ) (ha : ∀ w ∈ F, ∀ k ∈ I, 0 ≤ a w k) (ell : ℕ) :
    let S := F ×ˢ range (ell + 1)
    let q := shiftSampleMass p ell
    (∑ z ∈ Fintype.piFinset (fun _ : ι => S), FiniteInformation.productMass (fun _ => q) z *
      ∑ k ∈ D, RoundedOrbit.pairInteraction univ
        (fun i => shiftedWeight I (a (z i).1) (z i).2 k)) ≤
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) / 2 *
        ((∑ w ∈ F, p w * ∑ j ∈ I, a w j) ^ 2 / ((ell : ℝ) + 1)) := by
  classical
  dsimp only
  let S := F ×ˢ range (ell + 1)
  let q := shiftSampleMass p ell
  let P := Fintype.piFinset (fun _ : ι => S)
  let Q : (ι → Ω × ℕ) → ℝ := FiniteInformation.productMass (fun _ => q)
  let v (z : Ω × ℕ) (k : ℤ) := shiftedWeight I (a z.1) z.2 k
  let C := (∑ w ∈ F, p w * ∑ j ∈ I, a w j) ^ 2 / ((ell : ℝ) + 1)
  have hpair (i j : ι) (hij : i ≠ j) :
      (∑ z ∈ P, Q z * ∑ k ∈ D, |v (z i) k| * |v (z j) k|) ≤ C := by
    rw [show (∑ z ∈ P, Q z * ∑ k ∈ D, |v (z i) k| * |v (z j) k|) =
        ∑ k ∈ D, ∑ z ∈ P, Q z * |v (z i) k| * |v (z j) k| by
      simp only [mul_sum, mul_assoc]
      exact sum_comm]
    have hv (z : Ω × ℕ) (hz : z ∈ S) (k : ℤ) : |v z k| = v z k :=
      abs_of_nonneg (shiftedWeight_nonneg _ _ (ha z.1 (mem_product.mp hz).1) _ _)
    have he (k : ℤ) : (∑ z ∈ P, Q z * |v (z i) k| * |v (z j) k|) =
        (∑ z ∈ S, q z * v z k) * ∑ z ∈ S, q z * v z k := by
      calc
        _ = ∑ z ∈ P, Q z * v (z i) k * v (z j) k := by
          apply sum_congr rfl
          intro z hz
          rw [hv _ (Fintype.mem_piFinset.mp hz i), hv _ (Fintype.mem_piFinset.mp hz j)]
        _ = _ := FiniteInformation.sum_productMass_mul_pair (fun _ : ι => S) (fun _ => q) hij
          (fun v' => v v' k) (fun v' => v v' k)
          (fun _ => sum_shiftSampleMass F p hp₁ ell)
    simp_rw [he]
    simpa only [C, pow_two] using sampled_shift_overlap_le F p hp D I I a a ha ha ell
  change (∑ z ∈ P, Q z * ∑ k ∈ D, RoundedOrbit.pairInteraction univ fun i => v (z i) k) ≤ _
  have hswap : (∑ z ∈ P, Q z * ∑ k ∈ D,
      RoundedOrbit.pairInteraction univ (fun i : ι => v (z i) k)) =
      (∑ i : ι, ∑ j ∈ univ.erase i, ∑ z ∈ P, Q z *
        ∑ k ∈ D, |v (z i) k| * |v (z j) k|) / 2 := by
    simp only [RoundedOrbit.pairInteraction_eq_half_sum, ← sum_div, mul_div_assoc', mul_sum]
    congr 1
    have hs (z : ι → Ω × ℕ) :
        (∑ k ∈ D, ∑ i : ι, ∑ j ∈ univ.erase i, Q z * (|v (z i) k| * |v (z j) k|)) =
          ∑ i : ι, ∑ j ∈ univ.erase i, ∑ k ∈ D, Q z * (|v (z i) k| * |v (z j) k|) := by
      rw [sum_comm (s := D) (t := (univ : Finset ι))]
      exact sum_congr rfl fun i _ => sum_comm
    simp_rw [hs]
    rw [sum_comm (s := P) (t := (univ : Finset ι))]
    exact sum_congr rfl fun i _ => sum_comm
  rw [hswap]
  refine (div_le_div_of_nonneg_right (sum_le_sum fun i _ =>
    sum_le_sum fun j hj => hpair i j (mem_erase.mp hj).1.symm) (by norm_num)).trans_eq ?_
  by_cases hι : Fintype.card ι = 0
  · have he : (univ : Finset ι) = ∅ := card_eq_zero.mp hι
    simp [he, hι]
  · simp only [sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul]
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hι)]
    push_cast
    unfold C
    ring

/-- Unpacking independent pairs into the vector of samples and the vector
of shifts preserves the uniform weighted sum. -/
theorem sum_shiftProduct_eq {Ω : Type*} (F : Finset Ω) (p : Ω → ℝ)
    (ell M : ℕ) (f : (Fin M → Ω) → (Fin M → ℕ) → ℝ) :
    (∑ w ∈ Fintype.piFinset (fun _ : Fin M => F ×ˢ range (ell + 1)),
      FiniteInformation.productMass (fun _ => shiftSampleMass p ell) w *
        f (fun i => (w i).1) (fun i => (w i).2)) =
      (∑ s ∈ Fintype.piFinset (fun _ : Fin M => range (ell + 1)),
        ∑ v ∈ Fintype.piFinset (fun _ : Fin M => F), FiniteInformation.productMass (fun _ => p) v *
          f v s) / ((ell : ℝ) + 1) ^ M := by
  classical
  let A := Fintype.piFinset (fun _ : Fin M => F)
  let B := Fintype.piFinset (fun _ : Fin M => range (ell + 1))
  let P := Fintype.piFinset (fun _ : Fin M => F ×ˢ range (ell + 1))
  let L := ((ell : ℝ) + 1) ^ M
  let pack (z : (Fin M → ℕ) × (Fin M → Ω)) (i : Fin M) := (z.2 i, z.1 i)
  let split (w : Fin M → Ω × ℕ) := (fun i => (w i).2, fun i => (w i).1)
  change (∑ w ∈ P, FiniteInformation.productMass (fun _ => shiftSampleMass p ell) w *
      f (fun i => (w i).1) (fun i => (w i).2)) =
    (∑ s ∈ B, ∑ v ∈ A, FiniteInformation.productMass (fun _ => p) v * f v s) / L
  simp only [sum_div]
  rw [← show (∑ z ∈ B ×ˢ A, FiniteInformation.productMass (fun _ => p) z.2 * f z.2 z.1 / L) =
      ∑ s ∈ B, ∑ v ∈ A, FiniteInformation.productMass (fun _ => p) v * f v s / L from
    sum_product B A (fun z => FiniteInformation.productMass (fun _ => p) z.2 * f z.2 z.1 / L)]
  refine sum_bij' (fun w _ => split w) (fun z _ => pack z) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    rw [mem_product]
    have hh := Fintype.mem_piFinset.mp hw
    exact ⟨Fintype.mem_piFinset.mpr (fun i => (mem_product.mp (hh i)).2),
      Fintype.mem_piFinset.mpr (fun i => (mem_product.mp (hh i)).1)⟩
  · intro z hz
    have hh := mem_product.mp hz
    exact Fintype.mem_piFinset.mpr fun i =>
      mem_product.mpr ⟨Fintype.mem_piFinset.mp hh.2 i, Fintype.mem_piFinset.mp hh.1 i⟩
  · intro w _
    funext i
    exact Prod.eta _
  · intro z _
    rfl
  · intro w _
    simp only [FiniteInformation.productMass, shiftSampleMass, prod_div_distrib,
      prod_const, card_univ, Fintype.card_fin, div_mul_eq_mul_div, split, L]

end
end RationalSelfSimilarMeasures
