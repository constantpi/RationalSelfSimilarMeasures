import RationalSelfSimilarMeasures.OrbitShiftEntropyUpper
import RationalSelfSimilarMeasures.OrbitShiftHistory

/-! The lower entropy bound for the sum of padded and clipped copies. -/

open Finset
open scoped Classical

namespace RationalSelfSimilarMeasures.RoundedOrbit

open FiniteInformation

noncomputable section

local instance (priority := high) lowerEq (M : ℕ) : DecidableEq (Fin M) := shiftInteractionEq (Fin M)

/-- The conditional entropy increment at one position of a finite word. -/
def entropyIncrement {Ω : Type*} (F : Finset Ω) (p : Ω → ℝ) (e : Ω → ℕ → ℤ) (j : ℕ) : ℝ :=
  condEntropy F p (fun w => e w j) (fun w (k : Fin j) => e w k)

/-- The retained prefix entropy and the discarded conditional entropy
increments together give the full prefix entropy. -/
theorem entropy_prefix_add_tail {Ω : Type*} (F : Finset Ω) (p : Ω → ℝ) (e : Ω → ℕ → ℤ)
    (hp : ∀ w ∈ F, 0 ≤ p w) {n m : ℕ} (hn : n ≤ m) :
    entropy F p (fun w (j : Fin n) => e w j) +
      (∑ j ∈ Finset.Ico n m, entropyIncrement F p e j) =
        entropy F p (fun w (j : Fin m) => e w j) := by
  rw [entropy_prefix F p e hp n, entropy_prefix F p e hp m]
  exact sum_range_add_sum_Ico _ hn

/-- Indicator of a candidate at a retained time. -/
private def candidateBit (s j : ℕ) (c : Prop) : ℝ :=
  @ite ℝ (s ≤ j ∧ c) (Classical.propDecidable _) 1 0

/-- Cardinality of the original candidate set. -/
private def candidateCount (m : ℕ) (c : ℕ → Prop) : ℕ :=
  (@Finset.filter ℕ c (fun j => Classical.propDecidable (c j)) (range m)).card

/-- Lower entropy estimate for fixed shifts, expressed through the entropy
of the commonly retained prefix and the loss from coincident candidates. -/
theorem sum_shiftedDigit_entropy_lower {Ω : Type*} (F : Finset Ω) (p : Ω → ℝ)
    (e : Ω → ℕ → ℤ) (c : (i : ℕ) → (Fin i → ℤ) → Prop) (J : Finset ℤ) (hJ : (0 : ℤ) ∈ J)
    (he : ∀ w ∈ F, ∀ j, e w j ∈ J) (hp : ∀ w ∈ F, 0 ≤ p w) (hp₁ : ∑ w ∈ F, p w = 1)
    {m ell M : ℕ} (hm : ell ≤ m) (s : Fin M → ℕ) (hs : ∀ i, s i ≤ ell) :
    let P := Fintype.piFinset (fun _ : Fin M => F)
    let Q := productMass (fun _ : Fin M => p)
    let d (w : Fin M → Ω) (j : ℕ) := ∑ i, shiftedDigit (s i) (e (w i)) j
    let b (w : Fin M → Ω) (j : ℕ) (i : Fin M) : ℝ :=
      candidateBit (s i) j (c (j - s i) (fun k => e (w i) k))
    (M : ℝ) * entropy F p (fun w (j : Fin (m - ell)) => e w j) ≤
      entropy P Q (fun w (j : Fin m) => d w j) +
      M * (∑ j ∈ range m, outsideConditionalEntropy F p (fun w => e w j)
        (fun w (k : Fin j) => e w k) (c j)) +
      2 * Real.log J.card * (∑ w ∈ P, Q w * ∑ j ∈ range m, pairInteraction univ (b w j)) := by
  dsimp only
  let P := Fintype.piFinset (fun _ : Fin M => F)
  let Q := productMass (fun _ : Fin M => p)
  let d₀ (i : Fin M) (w : Ω) (j : ℕ) := shiftedDigit (s i) (e w) j
  let d (w : Fin M → Ω) (j : ℕ) := ∑ i, d₀ i (w i) j
  let A (j : ℕ) (i : Fin M) := entropyIncrement F p (d₀ i) j
  let B (j : ℕ) (i : Fin M) := outsideConditionalEntropy F p (fun w => d₀ i w j)
    (fun w (k : Fin j) => d₀ i w k) (shiftedCandidate (s i) j (c (j - s i)))
  let B₀ (j : ℕ) := outsideConditionalEntropy F p (fun w => e w j) (fun w (k : Fin j) => e w k) (c j)
  let b (w : Fin M → Ω) (j : ℕ) (i : Fin M) : ℝ :=
    candidateBit (s i) j (c (j - s i) (fun k => e (w i) k))
  have hQ (w : Fin M → Ω) (hw : w ∈ P) : 0 ≤ Q w :=
    productMass_nonneg _ _ (fun _ => hp) hw
  have hpoint (j : ℕ) :
      (∑ i, A j i) ≤ entropyIncrement P Q d j + (∑ i, B j i) +
        2 * Real.log J.card * (∑ w ∈ P, Q w * pairInteraction univ (b w j)) := by
    let g (i : Fin M) (w : Ω) (k : Fin j) := d₀ i w k
    let v (w : Fin M → Ω) (i : Fin M) := g i (w i)
    let select (i : Fin M) := shiftedCandidate (s i) j (c (j - s i))
    have hj (i : Fin M) (w : Ω) (hw : w ∈ F) : d₀ i w j ∈ J := by
      unfold d₀ shiftedDigit
      split
      · exact hJ
      · exact he w hw _
    have h := sum_condEntropy_digits_le (fun _ => F) (fun _ => p) (fun i w => d₀ i w j)
        g select J hJ hj (fun _ => hp) (fun _ => hp₁)
    dsimp only at h
    have hd (w : Fin M → Ω) (i : Fin M) : select i (v w i) ↔
        s i ≤ j ∧ c (j - s i) (fun k => e (w i) k) :=
      shiftedCandidate_eq (s i) j (e (w i)) (c (j - s i))
    have h₁ := condEntropy_comp_le P Q (fun w => d w j) v
      (fun hist (k : Fin j) => ∑ i, hist i k) hQ
    have hbits (w : Fin M → Ω) :
        (fun i => if select i (g i (w i)) then (1 : ℝ) else 0) = b w j := by
      funext i
      change (if select i (v w i) then (1 : ℝ) else 0) = _
      by_cases hC : s i ≤ j ∧ c (j - s i) (fun k => e (w i) k) <;>
        simp only [hd, b, candidateBit, hC, if_false]
    simp_rw [hbits] at h
    change (∑ i, A j i) ≤ condEntropy P Q (fun w => d w j) v + (∑ i, B j i) +
      2 * Real.log J.card * (∑ w ∈ P, Q w * pairInteraction univ (b w j)) at h
    change _ ≤ entropyIncrement P Q d j at h₁
    linarith only [h, h₁]
  have hsum := sum_le_sum (s := range m) fun j _ => hpoint j
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at hsum
  have hA (i : Fin M) : (∑ j ∈ range m, A j i) =
        ∑ j ∈ range (m - s i), entropyIncrement F p e j := by
    unfold A entropyIncrement
    simp_rw [d₀, shiftedDigit_condEntropy F p e hp]
    exact sum_shifted_prefix (entropyIncrement F p e) m (s i) ((hs i).trans hm)
  have hB (i : Fin M) : (∑ j ∈ range m, B j i) = ∑ j ∈ range (m - s i), B₀ j := by
    unfold B
    simp_rw [d₀, shiftedDigit_outsideCondEntropy F p e hp]
    exact sum_shifted_prefix B₀ m (s i) ((hs i).trans hm)
  have hprefix : (M : ℝ) * entropy F p (fun w (j : Fin (m - ell)) => e w j) ≤
      ∑ j ∈ range m, ∑ i, A j i := by
    rw [sum_comm, show (M : ℝ) * entropy F p (fun w (j : Fin (m - ell)) => e w j) =
      ∑ _i : Fin M, entropy F p (fun w (j : Fin (m - ell)) => e w j) by
        simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [entropy_prefix F p e hp (m - ell), hA i]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le_sub_left (hs i) m))
      (fun _ _ _ => condEntropy_nonneg _ _ _ _ hp)
  have htail : (∑ j ∈ range m, ∑ i, B j i) ≤ (M : ℝ) * ∑ j ∈ range m, B₀ j := by
    rw [sum_comm, ← show (∑ _i : Fin M, ∑ j ∈ range m, B₀ j) = (M : ℝ) * ∑ j ∈ range m, B₀ j by
      simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hB i]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _))
      (fun j _ _ => by
        unfold B₀
        rw [outsideConditionalEntropy_eq_condEntropy]
        exact condEntropy_nonneg _ _ _ _ hp)
  have hswap :
      (∑ j ∈ range m, ∑ w ∈ P, Q w * pairInteraction univ (b w j)) =
        ∑ w ∈ P, Q w * ∑ j ∈ range m, pairInteraction univ (b w j) := by
    rw [sum_comm]
    simp only [mul_sum]
  have hE := entropy_prefix P Q d hQ m
  change _ = ∑ j ∈ range m, entropyIncrement P Q d j at hE
  rw [← hE, hswap] at hsum
  change (M : ℝ) * entropy F p (fun w (j : Fin (m - ell)) => e w j) ≤
      entropy P Q (fun w (j : Fin m) => d w j) +
      (M : ℝ) * (∑ j ∈ range m, B₀ j) +
        2 * Real.log J.card * (∑ w ∈ P, Q w * ∑ j ∈ range m, pairInteraction univ (b w j))
  linarith only [hsum, hprefix, htail]

private def timeToInt : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩

/-- The expected number of overlapping unordered candidate pairs. The test
on an original time and sample is fixed before drawing the shifts. -/
theorem mean_candidatePairs_le {Ω : Type*} (F : Finset Ω) (p : Ω → ℝ)
    (c : Ω → ℕ → Prop) (hp : ∀ w ∈ F, 0 ≤ p w) (hp₁ : ∑ w ∈ F, p w = 1)
    (m ell M : ℕ) :
    let P := Fintype.piFinset (fun _ : Fin M => F)
    let Q := productMass (fun _ : Fin M => p)
    let b (s : Fin M → ℕ) (w : Fin M → Ω) (j : ℕ) (i : Fin M) : ℝ :=
      candidateBit (s i) j (c (w i) (j - s i))
    meanShifts ell M (fun s => ∑ w ∈ P, Q w * ∑ j ∈ range m, pairInteraction univ (b s w j)) ≤
      (M : ℝ) * ((M : ℝ) - 1) / 2 *
        ((∑ w ∈ F, p w * (candidateCount m (c w) : ℝ)) ^ 2 / ((ell : ℝ) + 1)) := by
  dsimp only
  let P := Fintype.piFinset (fun _ : Fin M => F)
  let Q := productMass (fun _ : Fin M => p)
  let D := (range m).map timeToInt
  let S := F ×ˢ range (ell + 1)
  let a (w : Ω) (j : ℤ) : ℝ := if c w j.toNat then 1 else 0
  let b (s : Fin M → ℕ) (w : Fin M → Ω) (j : ℕ) (i : Fin M) : ℝ :=
    candidateBit (s i) j (c (w i) (j - s i))
  let f (w : Fin M → Ω) (s : Fin M → ℕ) := ∑ j ∈ range m, pairInteraction univ (b s w j)
  have ha (w : Ω) (j : ℤ) : 0 ≤ a w j := by unfold a; split <;> norm_num
  have h := sampled_shift_interaction_le (ι := Fin M) F p hp hp₁ D D a (fun w _ j _ => ha w j) ell
  have hA (w : Ω) : (∑ j ∈ D, a w j) = (candidateCount m (c w)) := by
    rw [show D = (range m).map timeToInt from rfl, sum_map]
    change (∑ j ∈ range m, if c w j then (1 : ℝ) else 0) = _
    simp only [candidateCount, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hpoint (w : Fin M → Ω × ℕ) :
      (∑ j ∈ D, pairInteraction univ (fun i => shiftedWeight D (a (w i).1) (w i).2 j)) =
        f (fun i => (w i).1) (fun i => (w i).2) := by
    rw [show D = (range m).map timeToInt from rfl, sum_map]
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    funext i
    let s := (w i).2
    change shiftedWeight D (a (w i).1) s (j : ℤ) =
      candidateBit s j (c (w i).1 (j - s))
    unfold candidateBit
    by_cases hs : s ≤ j
    · have hd : (j : ℤ) - s ∈ D := by
        have hj' := mem_range.mp hj
        exact mem_map.mpr ⟨j - s, mem_range.mpr (by omega), by
          change ((j - s : ℕ) : ℤ) = (j : ℤ) - s
          omega⟩
      rw [shiftedWeight, if_pos hd]
      unfold a
      rw [show ((j : ℤ) - s).toNat = j - s by omega]
      simp only [hs, true_and]
    · have hd : (j : ℤ) - s ∉ D := by
        intro hh
        obtain ⟨n, _, hn⟩ := mem_map.mp hh
        change (n : ℤ) = (j : ℤ) - s at hn
        omega
      simp only [shiftedWeight, if_neg hd, hs, false_and, if_false]
  simp only [hA, hpoint, Fintype.card_fin] at h
  have hsplit := sum_shiftProduct_eq F p ell M f
  change _ = meanShifts ell M (fun s => ∑ w ∈ P, Q w * f w s) at hsplit
  rw [← hsplit]
  exact h

private theorem outside_eq_noncandidate {a b K m j : ℕ} {Ω : Type*}
    (F : Finset Ω) (p : Ω → ℝ) (y : Ω → ℕ → ℤ)
    (he : ∀ w ∈ F, error a b (y w) j ∈ errorAlphabet (a + b)) :
    outsideConditionalEntropy F p (fun w => error a b (y w) j) (fun w => errorHistory a b (y w) j)
      (fun h => historyWidth a b m j F y h ≤ K) =
        noncandidateConditionalEntropy a b K m j F p y := by
  classical
  unfold outsideConditionalEntropy noncandidateConditionalEntropy
  refine Finset.sum_congr (by ext h; simp only [mem_image]) fun h _ => ?_
  by_cases hh : historyWidth a b m j F y h ≤ K
  · simp only [if_pos hh, if_neg (not_lt_of_ge hh)]
  · simp only [if_neg hh, if_pos (Nat.lt_of_not_ge hh)]
    let E := F.filter (fun w => errorHistory a b (y w) j = h)
    have ho := entropy_eq_alphabet E p (fun w => error a b (y w) j) (errorAlphabet (a + b))
      (fun w hw => he w (mem_filter.mp hw).1)
    rw [show ({w ∈ F | errorHistory a b (y w) j = h}) = E by ext w; simp only [E, mem_filter]]
    refine ho.trans ?_
    congr 1
    funext t
    unfold outputMass
    exact Finset.sum_congr (by ext w; simp only [mem_filter]) (fun _ _ => rfl)

/-- Equation (15). Conditional losses outside candidates are bounded by
(12); overlapping candidates cost at most the alphabet cost per ordered
pair. The discarded tail is represented by its conditional increments. -/
theorem shifted_sum_entropy_lower (subspace : External.SchlickeweiSubspaceTheorem)
    {a b : ℕ} (ha : 1 < a) (hab : a < b) (hc : a.Coprime b) {ε : ℝ} (hε : 0 < ε) :
    let β := (b : ℝ) / a
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ {m ell M : ℕ}, ell ≤ m → ∀ {Ω : Type} (F : Finset Ω) (p x : Ω → ℝ)
        {y₀ : ℤ} {α : ℝ} (hα : 1 / 3 ≤ α ∧ α ≤ 2 / 3),
        (∀ w ∈ F, 0 ≤ p w) → (∑ w ∈ F, p w = 1) →
        (∀ w ∈ F, rounded β α (x w) 0 = y₀) →
        let P := Fintype.piFinset (fun _ : Fin M => F)
        let Q := productMass (fun _ : Fin M => p)
        let X := shiftedCopies (zero_lt_one.trans ha) hab hc hα y₀ m x (M := M)
        let y (w : Ω) := rounded β α (x w)
        let e (w : Ω) := error a b (y w)
        let k := ∑ w ∈ F, p w * (eventCount a b (y w) 0 m : ℝ)
        (M : ℝ) * (entropy F p (fun w (j : Fin m) => e w j) -
          (∑ j ∈ Finset.Ico (m - ell) m, entropyIncrement F p e j) - ε * (k + 1)) ≤
          meanShifts ell M (fun s => entropy P Q
            (fun w (j : Fin (m + 1)) => ∑ i, rounded β α (X s w i) j)) +
          D * ((M : ℝ) * ((M : ℝ) - 1) * (k + 1) ^ 2 / ((ell : ℝ) + 1)) := by
  dsimp only
  let ha₀ := zero_lt_one.trans ha
  let β := (b : ℝ) / a
  let J := errorAlphabet (a + b)
  have hJ : (0 : ℤ) ∈ J := by
    exact mem_Icc.mpr ⟨by simp, by positivity⟩
  have hlog : 0 ≤ Real.log (J.card : ℝ) := Real.log_nonneg (by
    exact_mod_cast card_pos.mpr ⟨0, hJ⟩)
  obtain ⟨K, hK⟩ := noncandidate_conditional_entropy_uniform_le subspace ha hab hc ε hε
  let B : ℝ := 2 * ((K : ℝ) + 1)
  let D := Real.log J.card * B ^ 2
  refine ⟨D, mul_nonneg hlog (sq_nonneg B), fun {m ell M} hm {Ω} F p x {y₀} {α} hα hp hp₁ hx => ?_⟩
  let P := Fintype.piFinset (fun _ : Fin M => F)
  let Q := productMass (fun _ : Fin M => p)
  let X := shiftedCopies ha₀ hab hc hα y₀ m x (M := M)
  let y (w : Ω) := rounded β α (x w)
  let e (w : Ω) := error a b (y w)
  let k := ∑ w ∈ F, p w * (eventCount a b (y w) 0 m : ℝ)
  let c (j : ℕ) (h : Fin j → ℤ) := historyWidth a b m j F y h ≤ K
  let c₀ (w : Ω) (j : ℕ) := c j (fun k => e w k)
  let Loss (s : Fin M → ℕ) := ∑ w ∈ P, Q w * ∑ j ∈ range m,
    pairInteraction univ (fun i => candidateBit (s i) j (c₀ (w i) (j - s i)))
  let Y (s : Fin M → ℕ) (w : Fin M → Ω) (j : ℕ) := ∑ i, rounded β α (X s w i) j
  let H (s : Fin M → ℕ) := entropy P Q (fun w (j : Fin (m + 1)) => Y s w j)
  have hQ (w : Fin M → Ω) (hw : w ∈ P) : 0 ≤ Q w :=
    productMass_nonneg _ _ (fun _ => hp) hw
  have h₀ (w : Ω) (hw : w ∈ F) (w' : Ω) (hw' : w' ∈ F) : y w 0 = y w' 0 :=
    (hx w hw).trans (hx w' hw').symm
  have he (w : Ω) (_ : w ∈ F) (j : ℕ) : e w j ∈ J := by
    have h := abs_error_le (b := b) ha₀.ne' (x := x w) hα j
    have hh : |(e w j : ℝ)| ≤ (a : ℝ) + b :=
      h.trans (mul_le_of_le_one_left (by positivity) (by norm_num))
    exact mem_Icc.mpr (abs_le.mp (by exact_mod_cast hh))
  have hLoc : (∑ j ∈ range m, outsideConditionalEntropy F p (fun w => e w j)
      (fun w (t : Fin j) => e w t) (c j)) ≤ ε * (k + 1) := by
    simp_rw [show ∀ j, outsideConditionalEntropy F p (fun w => e w j)
      (fun w (t : Fin j) => e w t) (c j) = noncandidateConditionalEntropy a b K m j F p y from
        fun j => outside_eq_noncandidate F p y (fun w hw => he w hw j)]
    exact hK m α hα F p x hp hp₁ h₀
  have hfixed (s : Fin M → ℕ) (hs : s ∈ shiftConfigurations ell M) :
      (M : ℝ) * (entropy F p (fun w (j : Fin m) => e w j) -
        (∑ j ∈ Finset.Ico (m - ell) m, entropyIncrement F p e j) - ε * (k + 1)) ≤
        H s + 2 * Real.log J.card * Loss s := by
    have hs' (i : Fin M) : s i ≤ ell := Nat.lt_succ_iff.mp (mem_range.mp (Fintype.mem_piFinset.mp hs i))
    let d (w : Fin M → Ω) (j : ℕ) := ∑ i, shiftedDigit (s i) (e (w i)) j
    have h₁ (w : Fin M → Ω) (hw : w ∈ P) (j : ℕ) (hj : j < m) : d w j = error a b (Y s w) j := by
      rw [show error a b (Y s w) j =
        error a b (fun k => ∑ i : Fin M, rounded β α (X s w i) k) j from rfl, error_sum_orbits]
      exact Finset.sum_congr rfl fun i _ => (error_shiftedStart ha₀ hab hc hα
        (hx _ (Fintype.mem_piFinset.mp hw i)) hj).symm
    have hY : entropy P Q (fun w (j : Fin m) => d w j) = H s := by
      apply entropy_eq_of_same_information _ _ _ _ hQ
      intro w hw w' hw'
      constructor
      · intro h
        have hY₀ : Y s w 0 = Y s w' 0 := Finset.sum_congr rfl fun i _ =>
          rounded_shiftedStart_zero_eq ha₀ hab hc hα
            (hx _ (Fintype.mem_piFinset.mp hw i)) (hx _ (Fintype.mem_piFinset.mp hw' i))
        funext j
        refine intOrbit_eq_of_errors (b := b) ha₀ hY₀ (m := m) (fun t ht => ?_) j (Nat.lt_succ_iff.mp j.isLt)
        rw [← h₁ w hw t ht, ← h₁ w' hw' t ht]
        exact congrFun h ⟨t, ht⟩
      · intro h
        funext j
        have hj : j.val + 1 ≤ m := j.isLt
        rw [h₁ w hw j j.isLt, h₁ w' hw' j j.isLt, error, error]
        rw [show Y s w (j.val + 1) = Y s w' (j.val + 1) from congrFun h ⟨j.val + 1, Nat.lt_succ_of_le hj⟩,
          show Y s w j = Y s w' j from congrFun h j.castSucc]
    have hh : (M : ℝ) * entropy F p (fun w (j : Fin (m - ell)) => e w j) ≤
        entropy P Q (fun w (j : Fin m) => d w j) +
        (M : ℝ) * (∑ j ∈ range m, outsideConditionalEntropy F p (fun w => e w j)
          (fun w (t : Fin j) => e w t) (c j)) + 2 * Real.log J.card * Loss s :=
      sum_shiftedDigit_entropy_lower F p e c J hJ he hp hp₁ hm s hs'
    rw [hY] at hh
    have hTail := entropy_prefix_add_tail F p e hp (Nat.sub_le m ell)
    have hh' := mul_le_mul_of_nonneg_left hLoc (Nat.cast_nonneg (α := ℝ) M)
    have hmTail := congrArg (fun t : ℝ => (M : ℝ) * t) hTail
    linarith only [hh, hmTail, hh']
  have hC : (∑ w ∈ F, p w * (candidateCount m (c₀ w) : ℝ)) ≤ B * (k + 1) := by
    calc
      _ ≤ ∑ w ∈ F, p w * (B * (↑(eventCount a b (y w) 0 m) + 1)) :=
        sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (by
          have hh := historyCandidate_card_le ha₀ hc m K F y h₀ hw
          have hh' : candidateCount m (c₀ w) ≤ 2 * (K + 1) * (eventCount a b (y w) 0 m + 1) := by
            unfold candidateCount
            rw [show (@Finset.filter ℕ (c₀ w) (fun j => Classical.propDecidable (c₀ w j)) (range m)) =
              (range m).filter (fun i => historyWidth a b m i F y (errorHistory a b (y w) i) ≤ K) by
              ext i
              simp only [mem_filter]
              rfl]
            exact hh
          dsimp only [B]
          exact_mod_cast hh') (hp w hw)
      _ = _ := by
        simp only [mul_left_comm (p _), ← mul_sum, mul_add, mul_one, sum_add_distrib, k]
        rw [← sum_mul, hp₁, one_mul]
  have hC₂ : (∑ w ∈ F, p w * (candidateCount m (c₀ w) : ℝ)) ^ 2 ≤ B ^ 2 * (k + 1) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (sum_nonneg fun w hw => mul_nonneg (hp w hw) (Nat.cast_nonneg _)) hC _
  have hcoef : 0 ≤ (M : ℝ) * ((M : ℝ) - 1) / 2 := by
    cases M with
    | zero => simp
    | succ M => simp only [Nat.cast_succ, add_sub_cancel_right]; positivity
  have hLoss := (mean_candidatePairs_le F p c₀ hp hp₁ m ell M).trans
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hC₂ (by positivity)) hcoef)
  change meanShifts ell M Loss ≤ _ at hLoss
  have hMean := meanShifts_le hfixed
  simp only [meanShifts_const, meanShifts_add, meanShifts_mul] at hMean
  have hFinal := mul_le_mul_of_nonneg_left hLoss (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hlog)
  change _ ≤ meanShifts ell M H +
    D * ((M : ℝ) * ((M : ℝ) - 1) * (k + 1) ^ 2 / ((ell : ℝ) + 1))
  have hfactor : 2 * Real.log J.card * ((M : ℝ) * ((M : ℝ) - 1) / 2 *
      (B ^ 2 * (k + 1) ^ 2 / ((ell : ℝ) + 1))) =
      D * ((M : ℝ) * ((M : ℝ) - 1) * (k + 1) ^ 2 / ((ell : ℝ) + 1)) := by
    unfold D
    ring
  rw [hfactor] at hFinal
  exact hMean.trans (add_le_add le_rfl hFinal)

end
end RationalSelfSimilarMeasures.RoundedOrbit
