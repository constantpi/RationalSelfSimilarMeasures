import RationalSelfSimilarMeasures.OrbitEntropyLoss

/-! Conditioning and clipping the padded copy histories. -/

open Finset
open scoped Classical

namespace RationalSelfSimilarMeasures.RoundedOrbit

open FiniteInformation

noncomputable section

/-- Pad the error word before its shift by zeros. -/
def shiftedDigit (s : ℕ) (e : ℕ → ℤ) (j : ℕ) : ℤ :=
  if j < s then 0 else e (j - s)

/-- Candidate test on a padded history. The test is false before the shift,
and afterwards uses the original history with the zero padding removed. -/
def shiftedCandidate (s j : ℕ) (c : (Fin (j - s) → ℤ) → Prop) (h : Fin j → ℤ) : Prop :=
  if hs : s ≤ j then c (fun t => h ⟨s + t, by have := t.isLt; omega⟩) else False

theorem shiftedCandidate_eq (s j : ℕ) (e : ℕ → ℤ) (c : (Fin (j - s) → ℤ) → Prop) :
    shiftedCandidate s j c (fun k => shiftedDigit s e k) ↔
      s ≤ j ∧ c (fun k => e k) := by
  by_cases hs : s ≤ j
  · rw [shiftedCandidate, dif_pos hs]
    simp only [hs, true_and, shiftedDigit]
    have he (t : Fin (j - s)) : ¬ s + (t : ℕ) < s := by omega
    simp only [he, if_false, Nat.add_sub_cancel_left]
  · rw [shiftedCandidate, dif_neg hs, show (s ≤ j ∧ c (fun k => e k)) ↔ False by simp [hs]]

theorem shiftedHistory_eq_iff {s j : ℕ} (e e' : ℕ → ℤ) :
    (fun k : Fin j => shiftedDigit s e k) = (fun k : Fin j => shiftedDigit s e' k) ↔
      (fun k : Fin (j - s) => e k) = (fun k : Fin (j - s) => e' k) := by
  constructor
  · intro h
    funext k
    have hks : s + (k : ℕ) < j := by have := k.isLt; omega
    have hh := congrFun h ⟨s + k, hks⟩
    have hle : ¬s + (k : ℕ) < s := by omega
    simpa only [shiftedDigit, hle, if_false, Nat.add_sub_cancel_left] using hh
  · intro h
    funext k
    by_cases hks : (k : ℕ) < s
    · simp only [shiftedDigit, hks, if_true]
    · have hh : (k : ℕ) - s < j - s := by have := k.isLt; omega
      exact (by simpa only [shiftedDigit, hks, if_false] using congrFun h ⟨(k : ℕ) - s, hh⟩)

/-- A conditional entropy contribution before the shift is zero, and every
retained contribution is the corresponding original conditional entropy. -/
theorem shiftedDigit_condEntropy {Ω : Type*} (F : Finset Ω) (p : Ω → ℝ) (e : Ω → ℕ → ℤ)
    (hp : ∀ w ∈ F, 0 ≤ p w) (s j : ℕ) :
    condEntropy F p (fun w => shiftedDigit s (e w) j)
      (fun w (k : Fin j) => shiftedDigit s (e w) k) =
      if j < s then 0 else condEntropy F p (fun w => e w (j - s))
        (fun w (k : Fin (j - s)) => e w k) := by
  by_cases hs : j < s
  · simp only [if_pos hs, shiftedDigit, condEntropy, entropy_constant, sum_const_zero]
  · rw [if_neg hs]
    apply condEntropy_eq_of_same_information _ _ _ _ _ _ hp
    · intro w _ w' _
      simp only [shiftedDigit, if_neg hs]
    · intro w _ w' _
      exact shiftedHistory_eq_iff (e w) (e w')

theorem shiftedDigit_outsideCondEntropy {Ω : Type*} (F : Finset Ω) (p : Ω → ℝ) (e : Ω → ℕ → ℤ)
    (hp : ∀ w ∈ F, 0 ≤ p w) (s j : ℕ) (c : (Fin (j - s) → ℤ) → Prop) :
    outsideConditionalEntropy F p (fun w => shiftedDigit s (e w) j)
      (fun w (k : Fin j) => shiftedDigit s (e w) k) (shiftedCandidate s j c) =
      if j < s then 0 else outsideConditionalEntropy F p (fun w => e w (j - s))
        (fun w (k : Fin (j - s)) => e w k) c := by
  simp only [outsideConditionalEntropy_eq_condEntropy]
  by_cases hs : j < s
  · simp only [if_pos hs, shiftedDigit, ite_self, condEntropy, entropy_constant, sum_const_zero]
  · rw [if_neg hs]
    have h (w : Ω) : shiftedCandidate s j c (fun k => shiftedDigit s (e w) k) ↔
        c (fun k => e w k) := by
      simp only [shiftedCandidate_eq, Nat.le_of_not_gt hs, true_and]
    apply condEntropy_eq_of_same_information _ _ _ _ _ _ hp
    · intro w _ w' _
      simp only [h w, h w']
      simp only [shiftedDigit, if_neg hs]
    · intro w _ w' _
      exact shiftedHistory_eq_iff (e w) (e w')

/-- Moving a sum past padding retains exactly the prefix of length `m-s`. -/
theorem sum_shifted_prefix (f : ℕ → ℝ) (m s : ℕ) (hs : s ≤ m) :
    (∑ j ∈ range m, if j < s then 0 else f (j - s)) = ∑ j ∈ range (m - s), f j := by
  conv_lhs => rw [← Nat.add_sub_of_le hs, sum_range_add]
  have hn : (∑ j ∈ range s, if j < s then 0 else f (j - s)) = 0 :=
    sum_eq_zero fun j hj => if_pos (mem_range.mp hj)
  rw [hn, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  rw [if_neg (by omega), Nat.add_sub_cancel_left]

end
end RationalSelfSimilarMeasures.RoundedOrbit
