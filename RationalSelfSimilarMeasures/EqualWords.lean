import RationalSelfSimilarMeasures.Arithmetic
import Mathlib.Computability.DFA
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Floor

/-! The finite carry automaton of §3.5. -/

open Finset

namespace RationalSelfSimilarMeasures

noncomputable section

private theorem digitSum_inversePowers {α : Type*} {a b : ℕ} (hb : b ≠ 0)
    (digit : α → ℤ) (w : List α) :
    InversePowers b (blockSum ((a : ℚ) / b) (w.map fun z => (digit z : ℚ))) := by
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  induction w with
  | nil => exact ⟨0, 0, by simp [blockSum]⟩
  | cons z w ih =>
    obtain ⟨m, u, hu⟩ := ih
    refine ⟨m + 1, digit z * (b : ℤ) ^ (m + 1) + (a : ℤ) * u, ?_⟩
    change (digit z : ℚ) + ((a : ℚ) / b) * blockSum ((a : ℚ) / b)
      (w.map fun z => (digit z : ℚ)) = _
    rw [hu]
    push_cast
    rw [pow_succ]
    field_simp

private theorem blockSum_abs_le {r B : ℚ} (hr : 0 ≤ r) (hB : 0 ≤ B) (w : List ℚ)
    (hw : ∀ x ∈ w, |x| ≤ (1 - r) * B) : |blockSum r w| ≤ B := by
  induction w with
  | nil => simpa [blockSum] using hB
  | cons x w ih =>
    simp only [blockSum]
    calc
      _ ≤ |x| + |r * blockSum r w| := abs_add_le _ _
      _ ≤ (1 - r) * B + r * B := by
        rw [abs_mul, abs_of_nonneg hr]
        exact add_le_add (hw _ (by simp))
          (mul_le_mul_of_nonneg_left (ih fun y hy => hw y (List.mem_cons_of_mem _ hy)) hr)
      _ = _ := by ring

private theorem blockSum_pair_difference {α : Type*} (r : ℚ) (score : α → ℚ)
    (w : List (α × α)) :
    blockSum r (w.map (fun p => score p.1 - score p.2)) =
      blockSum r (w.map (fun p => score p.1)) - blockSum r (w.map (fun p => score p.2)) := by
  induction w with
  | nil => simp [blockSum]
  | cons p w ih =>
    simp only [List.map_cons, blockSum, ih]
    ring

/-- Finite integral carries, with a dedicated failure state. -/
abbrev CarryState (K : ℕ) := Option ↥(Icc (-(K : ℤ)) (K : ℤ))

private def zeroCarry (K : ℕ) : ↥(Icc (-(K : ℤ)) (K : ℤ)) :=
  ⟨0, mem_Icc.mpr ⟨by omega, by omega⟩⟩

private def acceptedCarry (K : ℕ) (z : ℚ) : CarryState K :=
  if hz : ⌊z⌋ ∈ Icc (-(K : ℤ)) (K : ℤ) ∧ (⌊z⌋ : ℚ) = z then
    some ⟨⌊z⌋, hz.1⟩ else none

private theorem acceptedCarry_eq_some {K : ℕ} {z : ℚ}
    {c : ↥(Icc (-(K : ℤ)) (K : ℤ))} :
    acceptedCarry K z = some c ↔ (c.val : ℚ) = z := by
  constructor
  · unfold acceptedCarry
    split_ifs with hc
    · intro h
      simpa [← Option.some.inj h] using hc.2
    · simp
  · intro h
    have hf : ⌊z⌋ = c.val := by rw [← h, Int.floor_intCast]
    unfold acceptedCarry
    rw [dif_pos ⟨by rw [hf]; exact c.property, by rw [hf, h]⟩]
    exact congrArg some (Subtype.ext hf)

private def carryDFA {α : Type*} (a b K : ℕ) (score : α → ℤ) :
    DFA (α × α) (CarryState K) where
  start := some (zeroCarry K)
  accept := {some (zeroCarry K)}
  step
    | none, _ => none
    | some c, p => acceptedCarry K (((c.val : ℚ) + ((score p.1 - score p.2 : ℤ) : ℚ)) *
        ((b : ℚ) / a))

private theorem carryDFA_eval_none {α : Type*} (a b K : ℕ) (score : α → ℤ)
    (w : List (α × α)) :
    (carryDFA a b K score).evalFrom none w = none := by
  induction w with
  | nil => rfl
  | cons p w ih => simpa only [DFA.evalFrom_cons, carryDFA] using ih

private theorem carryDFA_eval_eq_zero {α : Type*} {a b K : ℕ} (ha : 0 < a)
    (hb : 0 < b) (hab : a.Coprime b) (score : α → ℤ)
    (hsize : ∀ x y, |((score x - score y : ℤ) : ℚ)| ≤
        (1 - (a : ℚ) / b) * K)
    (c : ↥(Icc (-(K : ℤ)) (K : ℤ))) (w : List (α × α)) :
    (carryDFA a b K score).evalFrom (some c) w = some (zeroCarry K) ↔
      (c.val : ℚ) + blockSum ((a : ℚ) / b) (w.map fun p => ((score p.1 - score p.2 : ℤ) : ℚ)) = 0 := by
  let r := (a : ℚ) / b
  have haQ : 0 < (a : ℚ) := Nat.cast_pos.mpr ha
  have hbQ : 0 < (b : ℚ) := Nat.cast_pos.mpr hb
  have hr : 0 < r := div_pos haQ hbQ
  induction w generalizing c with
  | nil =>
    simp only [DFA.evalFrom_nil, Option.some.injEq, List.map_nil, blockSum, add_zero]
    constructor
    · rintro rfl
      rfl
    · intro h
      exact Subtype.ext (show c.val = 0 by exact_mod_cast h)
  | cons p w ih =>
    let tailValue := blockSum r (w.map fun p => ((score p.1 - score p.2 : ℤ) : ℚ))
    let next := ((c.val : ℚ) + ((score p.1 - score p.2 : ℤ) : ℚ)) * ((b : ℚ) / a)
    have hq : next * r = (c.val : ℚ) + ((score p.1 - score p.2 : ℤ) : ℚ) := by
      dsimp [next, r]
      field_simp
    have he : ((c.val : ℚ) + (((score p.1 - score p.2 : ℤ) : ℚ) + r * tailValue)) = 0 ↔
        next + tailValue = 0 := by
      have he' : r * (next + tailValue) =
          (c.val : ℚ) + (((score p.1 - score p.2 : ℤ) : ℚ) + r * tailValue) := by
        rw [mul_add, mul_comm r next, hq]
        ring
      rw [← he', mul_eq_zero, or_iff_right hr.ne']
    change (carryDFA a b K score).evalFrom (some c) (p :: w) = some (zeroCarry K) ↔
      (c.val : ℚ) + (((score p.1 - score p.2 : ℤ) : ℚ) + r * tailValue) = 0
    rw [he, DFA.evalFrom_cons]
    change (carryDFA a b K score).evalFrom (acceptedCarry K next) w =
      some (zeroCarry K) ↔ next + tailValue = 0
    constructor
    · intro h
      cases hn : acceptedCarry K next with
      | none => simp [hn, carryDFA_eval_none] at h
      | some k =>
        have hk := acceptedCarry_eq_some.mp hn
        rw [hn] at h
        simpa [tailValue, hk] using (ih k).mp h
    · intro h
      have hnext : next = -tailValue := eq_neg_of_add_eq_zero_left h
      have haloc : InversePowers a next := ⟨1, (c.val + (score p.1 - score p.2)) * b, by
        dsimp [next]
        push_cast
        rw [pow_one, ← mul_div_assoc]⟩
      have hbloc : InversePowers b next := by
        obtain ⟨m, k, hk⟩ := digitSum_inversePowers (a := a) hb.ne'
          (fun p => score p.1 - score p.2) w
        exact ⟨m, -k, by rw [hnext, show tailValue = _ from hk, Int.cast_neg, neg_div]⟩
      obtain ⟨k, hk⟩ := exists_int_of_inversePowers_of_coprime ha.ne' hb.ne' hab haloc hbloc
      have ht : |tailValue| ≤ (K : ℚ) :=
        blockSum_abs_le hr.le (Nat.cast_nonneg _) _ (by
          intro y hy
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp hy
          exact hsize p.1 p.2)
      have hkb : |(k : ℚ)| ≤ (K : ℚ) := by rwa [← hk, hnext, abs_neg]
      have hkm : k ∈ Icc (-(K : ℤ)) (K : ℤ) := by
        obtain ⟨hl, hh⟩ := abs_le.mp hkb
        exact mem_Icc.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hh⟩
      let c' : ↥(Icc (-(K : ℤ)) (K : ℤ)) := ⟨k, hkm⟩
      rw [(acceptedCarry_eq_some (c := c')).mpr hk.symm]
      apply (ih c').mpr
      change (k : ℚ) + tailValue = 0
      rw [← hk, h]

/-- Words with equal sums form a regular language on the paired alphabet. -/
theorem equal_blockSum_isRegular {α : Type*} {a b K : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (score : α → ℤ)
    (hsize : ∀ x y, |((score x - score y : ℤ) : ℚ)| ≤
      (1 - (a : ℚ) / b) * K) :
    Language.IsRegular {w : List (α × α) |
      blockSum ((a : ℚ) / b) (w.map fun p => (score p.1 : ℚ)) =
      blockSum ((a : ℚ) / b) (w.map fun p => (score p.2 : ℚ))} := by
  refine ⟨CarryState K, inferInstance, carryDFA a b K score, ?_⟩
  ext w
  change (carryDFA a b K score).evalFrom (some (zeroCarry K)) w = some (zeroCarry K) ↔ _
  rw [carryDFA_eval_eq_zero ha hb hab score hsize]
  change 0 + blockSum ((a : ℚ) / b)
      (w.map fun p => ((score p.1 - score p.2 : ℤ) : ℚ)) = 0 ↔ _
  rw [zero_add]
  simp only [Int.cast_sub]
  rw [blockSum_pair_difference _ (fun x => (score x : ℚ)), sub_eq_zero]
  rfl

end
end RationalSelfSimilarMeasures
