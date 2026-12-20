import RationalSelfSimilarMeasures.OrbitPotential
import RationalSelfSimilarMeasures.FiniteIndependentLaws

/-! The entropy lost by summing copy digits when the candidate set is known. -/

open Finset Fintype
open scoped Classical

namespace RationalSelfSimilarMeasures.RoundedOrbit

open FiniteInformation

noncomputable section

local instance (priority := high) lossEq (T : Type*) : DecidableEq T :=
  FiniteInformation.classicalEqIndependent T

/-- The interaction of indicator vectors counts the unordered pairs. -/
theorem pairInteraction_indicator {ι : Type*} [Fintype ι] (C : Finset ι) :
    pairInteraction univ (fun i : ι => if i ∈ C then 1 else 0) =
      (C.card : ℝ) * ((C.card : ℝ) - 1) / 2 := by
  unfold pairInteraction
  have h (n : ℕ) (hn : n ≠ 0) :
      (∑ i : ι, |(if i ∈ C then (1 : ℝ) else 0)| ^ n) = C.card := by
    simp only [apply_ite (fun t : ℝ => |t|), abs_one, abs_zero,
      apply_ite (fun t : ℝ => t ^ n), one_pow, zero_pow hn, ← sum_filter]
    rw [filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  have h₁ := h 1 one_ne_zero
  simp only [pow_one] at h₁
  rw [h₁, h 2 (Nat.succ_ne_zero 1)]
  ring

/-- A sum of digits retains all remaining information when at most one
candidate's digit is hidden. With more candidates the entropy loss is
bounded by the number of ordered candidate pairs times the alphabet cost. -/
theorem entropy_sum_digits_loss_le {Ω ι : Type*} [Fintype ι]
    (I : Finset Ω) (p : Ω → ℝ) (d : Ω → ι → ℤ) (C : Finset ι) (J : Finset ℤ)
    (hJ : (0 : ℤ) ∈ J) (hd : ∀ w ∈ I, ∀ i, d w i ∈ J)
    (hp : ∀ w ∈ I, 0 ≤ p w) :
    entropy I p d ≤ entropy I p (fun w => ∑ i, d w i) +
      entropy I p (fun w i => if i ∈ C then 0 else d w i) +
      (∑ w ∈ I, p w) * (2 * Real.log J.card * pairInteraction univ (fun i => if i ∈ C then 1 else 0)) := by
  let outside (w : Ω) (i : ι) := if i ∈ C then 0 else d w i
  let inside (w : Ω) (i : ι) := if i ∈ C then d w i else 0
  let total (w : Ω) := ∑ i, d w i
  let P := ∑ w ∈ I, p w
  let q : ℝ := C.card
  have hP : 0 ≤ P := sum_nonneg hp
  have hJ₀ : 1 ≤ J.card := card_pos.mpr ⟨0, hJ⟩
  have hlog : 0 ≤ Real.log (J.card : ℝ) := Real.log_nonneg (by exact_mod_cast hJ₀)
  change entropy I p d ≤ entropy I p total + entropy I p outside + _
  by_cases hC : C.card ≤ 1
  · have hdet (w : Ω) (_hw : w ∈ I) (z : Ω) (_hz : z ∈ I)
        (h : (total w, outside w) = (total z, outside z)) : d w = d z := by
      obtain ⟨hs, ho⟩ := Prod.mk.inj h
      funext i
      by_cases hi : i ∈ C
      · have he (j : ι) (hj : j ∈ univ.erase i) : d w j = d z j := by
          have hjC : j ∉ C :=
            fun hj' => (mem_erase.mp hj).1 (card_le_one.mp hC j hj' i hi)
          exact by simpa only [outside, if_neg hjC] using congrFun ho j
        have hE : ∑ j ∈ univ.erase i, d w j = ∑ j ∈ univ.erase i, d z j :=
          Finset.sum_congr rfl he
        unfold total at hs
        rw [← sum_erase_add univ (d w) (mem_univ i), ← sum_erase_add univ (d z) (mem_univ i), hE] at hs
        exact add_left_cancel hs
      · simpa only [outside, if_neg hi] using congrFun ho i
    refine ((entropy_le_of_determines I p d (fun w => (total w, outside w)) hp hdet).trans
      (entropy_joint_le I p outside total hp)).trans ?_
    have hnonneg : 0 ≤ P * (2 * Real.log J.card * pairInteraction univ (fun i => if i ∈ C then 1 else 0)) :=
      mul_nonneg hP (mul_nonneg (mul_nonneg (by norm_num) hlog) (pairInteraction_nonneg _ _))
    exact le_add_of_nonneg_right hnonneg
  · have hC₂ : 2 ≤ C.card := Nat.lt_of_not_ge hC
    have hq : 2 ≤ q := by dsimp [q]; exact_mod_cast hC₂
    let JS (i : ι) := if i ∈ C then J else {0}
    have hcard : (piFinset JS).card = J.card ^ C.card := by
      rw [card_piFinset]
      simp only [JS, apply_ite Finset.card, card_singleton, ← prod_filter,
        filter_mem_eq_inter, univ_inter, prod_const]
    have hj (w : Ω) (hw : w ∈ I) : inside w ∈ piFinset JS := by
      apply mem_piFinset.mpr
      intro i
      by_cases hi : i ∈ C <;> simp [inside, JS, hi, hd w hw]
    have hInside := entropy_le_log_card I p inside (piFinset JS) hj hp
    rw [hcard, Nat.cast_pow, Real.log_pow] at hInside
    have hdet (w : Ω) (_hw : w ∈ I) (z : Ω) (_hz : z ∈ I)
        (h : (outside w, inside w) = (outside z, inside z)) : d w = d z := by
      funext i
      by_cases hi : i ∈ C
      · simpa only [inside, if_pos hi] using congrFun (Prod.mk.inj h).2 i
      · simpa only [outside, if_neg hi] using congrFun (Prod.mk.inj h).1 i
    have hEnt := (entropy_le_of_determines I p d (fun w => (outside w, inside w)) hp hdet).trans
      (entropy_joint_le I p inside outside hp)
    have hTotal := entropy_nonneg I p total hp
    rw [pairInteraction_indicator]
    have hqle : q ≤ q * (q - 1) := by
      have hmul := mul_nonneg (show 0 ≤ q by linarith) (sub_nonneg.mpr hq)
      linarith only [hmul]
    have hcost : P * (q * Real.log J.card) ≤ P * (2 * Real.log J.card * (q * (q - 1) / 2)) := by
      have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hqle hlog) hP
      linarith only [hh]
    linarith only [hEnt, hTotal, hInside, hcost]

/-- The conditional entropy of the next digit contributed by histories
at which this copy is outside the candidate set. -/
def outsideConditionalEntropy {Ω B : Type*} (F : Finset Ω) (p : Ω → ℝ)
    (e : Ω → ℤ) (g : Ω → B) (candidate : B → Prop) : ℝ :=
  ∑ h ∈ F.image g, if candidate h then 0 else entropy (F.filter (fun w => g w = h)) p e


/-- The same outside-candidate contribution obtained by masking the digit
on each history where a copy is a candidate. -/
theorem outsideConditionalEntropy_eq_condEntropy {Ω B : Type*} (F : Finset Ω) (p : Ω → ℝ)
    (e : Ω → ℤ) (g : Ω → B) (candidate : B → Prop) :
    outsideConditionalEntropy F p e g candidate =
      condEntropy F p (fun w => if candidate (g w) then 0 else e w) g := by
  unfold outsideConditionalEntropy condEntropy
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases h' : candidate h
  · rw [if_pos h', ← entropy_constant (F.filter (fun w => g w = h)) p (0 : ℤ)]
    apply entropy_eq_of_eq_on
    intro w hw
    rw [(mem_filter.mp hw).2, if_pos h']
  · rw [if_neg h']
    apply entropy_eq_of_eq_on
    intro w hw
    rw [(mem_filter.mp hw).2, if_neg h']

/-- Lower bound at a single time after conditioning on all copy histories.
The copies are independent, and each candidate test is a function of its
own history. -/
theorem sum_condEntropy_digits_le {Ω B ι : Type*} [Fintype ι]
    (F : ι → Finset Ω) (p : ι → Ω → ℝ) (e : ι → Ω → ℤ) (g : ι → Ω → B)
    (candidate : ι → B → Prop) (J : Finset ℤ) (hJ : (0 : ℤ) ∈ J)
    (he : ∀ i w, w ∈ F i → e i w ∈ J)
    (hp : ∀ i w, w ∈ F i → 0 ≤ p i w) (hp₁ : ∀ i, ∑ w ∈ F i, p i w = 1) :
    let P := piFinset F
    let Q := productMass p
    let v (w : ι → Ω) := fun i => g i (w i)
    (∑ i, condEntropy (F i) (p i) (e i) (g i)) ≤
      condEntropy P Q (fun w => ∑ i, e i (w i)) v +
      (∑ i, outsideConditionalEntropy (F i) (p i) (e i) (g i) (candidate i)) +
      2 * Real.log J.card * (∑ w ∈ P, Q w *
        pairInteraction univ (fun i => if candidate i (v w i) then 1 else 0)) := by
  dsimp only
  let P := piFinset F
  let Q := productMass p
  let d (w : ι → Ω) (i : ι) := e i (w i)
  let v (w : ι → Ω) (i : ι) := g i (w i)
  let H := P.image v
  let E (h : ι → B) := P.filter (fun w => v w = h)
  let C (h : ι → B) := univ.filter (fun i => candidate i (h i))
  let f (i : ι) (h : B) (w : Ω) := if candidate i h then 0 else e i w
  let c (h : ι → B) := pairInteraction univ (fun i => if candidate i (h i) then 1 else 0)
  have hpoint (h : ι → B) :
      entropy (E h) Q d ≤ entropy (E h) Q (fun w => ∑ i, d w i) +
        entropy (E h) Q (fun w i => f i (h i) (w i)) +
        (∑ w ∈ E h, Q w) * (2 * Real.log J.card * c h) := by
    simpa only [C, mem_filter, mem_univ, true_and, f, c] using
      entropy_sum_digits_loss_le (E h) Q d (C h) J hJ
        (fun w hw i => he i (w i) (mem_piFinset.mp (mem_filter.mp hw).1 i))
        (fun w hw => productMass_nonneg F p hp (mem_filter.mp hw).1)
  have hleft : (∑ h ∈ H, entropy (E h) Q d) = ∑ i, condEntropy (F i) (p i) (e i) (g i) :=
    sum_entropy_history_pi F p g (fun i _ => e i) hp hp₁
  have hout : (∑ h ∈ H, entropy (E h) Q (fun w i => f i (h i) (w i))) =
      ∑ i, outsideConditionalEntropy (F i) (p i) (e i) (g i) (candidate i) := by
    rw [sum_entropy_history_pi F p g f hp hp₁]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun h _ => ?_
    by_cases hh : candidate i h
    · simp only [f, if_pos hh, entropy_constant]
    · simp only [f, if_neg hh]
  have hcost : (∑ h ∈ H, (∑ w ∈ E h, Q w) * (2 * Real.log J.card * c h)) =
      2 * Real.log J.card * (∑ w ∈ P, Q w * c (v w)) := by
    rw [← sum_fiberwise_of_maps_to (fun w hw => mem_image_of_mem v hw)]
    simp only [mul_sum, sum_mul]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun w hw => ?_
    have hh := (mem_filter.mp hw).2
    rw [hh]
    ring
  have hh := sum_le_sum (s := H) fun h _ => hpoint h
  rw [sum_add_distrib, sum_add_distrib, hleft, hout, hcost] at hh
  exact hh

end
end RationalSelfSimilarMeasures.RoundedOrbit
