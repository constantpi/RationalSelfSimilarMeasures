import RationalSelfSimilarMeasures.EqualWords
import Mathlib.Computability.NFA
import Mathlib.Data.List.Lex
import Mathlib.Data.List.OfFn

/-! Least representatives of the prefix values form a regular language. -/

open Finset Set

namespace RationalSelfSimilarMeasures

noncomputable section

private def projectFirst {α σ : Type*} (M : DFA (α × α) σ) : NFA α σ where
  start := {M.start}
  accept := M.accept
  step s x := {t | ∃ y, t = M.step s (x, y)}

private theorem mem_projectFirst_from {α σ : Type*} (M : DFA (α × α) σ)
    (u : List α) (s t : σ) :
    t ∈ (projectFirst M).evalFrom {s} u ↔
      ∃ v : List α, v.length = u.length ∧ t = M.evalFrom s (u.zip v) := by
  induction u generalizing s with
  | nil =>
    constructor
    · intro h
      exact ⟨[], rfl, h⟩
    · rintro ⟨v, hv, ht⟩
      simpa using ht
  | cons x u ih =>
    rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists]
    constructor
    · rintro ⟨s', ⟨y, rfl⟩, h⟩
      obtain ⟨v, hv, ht⟩ := (ih _).mp h
      exact ⟨y :: v, by simp [hv], by simpa only [List.zip_cons_cons, DFA.evalFrom_cons] using ht⟩
    · rintro ⟨v, hv, ht⟩
      cases v with
      | nil => simp at hv
      | cons y v =>
        refine ⟨M.step s (x, y), ⟨y, rfl⟩, (ih _).mpr ⟨v, by simpa using hv, ?_⟩⟩
        simpa only [List.zip_cons_cons, DFA.evalFrom_cons] using ht

private theorem mem_projectFirst {α σ : Type*} (M : DFA (α × α) σ) (u : List α) :
    u ∈ (projectFirst M).accepts ↔
      ∃ v : List α, v.length = u.length ∧ u.zip v ∈ M.accepts := by
  rw [NFA.mem_accepts]
  constructor
  · rintro ⟨t, ht, he⟩
    obtain ⟨v, hv, rfl⟩ := (mem_projectFirst_from M u M.start t).mp he
    exact ⟨v, hv, ht⟩
  · rintro ⟨v, hv, ht⟩
    exact ⟨_, ht, (mem_projectFirst_from M u M.start _).mpr ⟨v, hv, rfl⟩⟩

private def lexDFA (α : Type*) [LinearOrder α] : DFA (α × α) Ordering where
  start := .eq
  accept := {.lt}
  step
    | .eq, (x, y) => if y < x then .lt else if x < y then .gt else .eq
    | .lt, _ => .lt
    | .gt, _ => .gt

private theorem lexDFA_evalFrom_lt {α : Type*} [LinearOrder α] (w : List (α × α)) :
    (lexDFA α).evalFrom .lt w = .lt := by
  induction w with
  | nil => rfl
  | cons x w ih => exact ih

private theorem lexDFA_evalFrom_gt {α : Type*} [LinearOrder α] (w : List (α × α)) :
    (lexDFA α).evalFrom .gt w = .gt := by
  induction w with
  | nil => rfl
  | cons x w ih => exact ih

private theorem lexDFA_accepts_zip {α : Type*} [LinearOrder α] (u v : List α)
    (h : v.length = u.length) :
    u.zip v ∈ (lexDFA α).accepts ↔ v < u := by
  change (lexDFA α).evalFrom .eq (u.zip v) = .lt ↔ v < u
  induction u generalizing v with
  | nil =>
    have hv : v = [] := List.length_eq_zero_iff.mp h
    simp [hv]
  | cons x u ih =>
    cases v with
    | nil => simp at h
    | cons y v =>
      have hl : v.length = u.length := by simpa using h
      rw [List.zip_cons_cons, DFA.evalFrom_cons]
      change (lexDFA α).evalFrom (if y < x then .lt else if x < y then .gt else .eq)
        (u.zip v) = .lt ↔ y :: v < x :: u
      rcases lt_trichotomy y x with hy | rfl | hx
      · simp only [if_pos hy, lexDFA_evalFrom_lt, true_iff]
        exact List.Lex.rel hy
      · rw [if_neg (lt_irrefl _), if_neg (lt_irrefl _), ih _ hl]
        exact List.lex_cons_iff.symm
      · rw [if_neg (not_lt_of_gt hx), if_pos hx, lexDFA_evalFrom_gt]
        constructor
        · intro h
          cases h
        · intro hh
          exact (hx.not_ge (List.head_le_of_lt hh)).elim

private theorem fst_zip_of_length {α : Type*} (u v : List α) (h : v.length = u.length) :
    (u.zip v).map Prod.fst = u := by
  induction u generalizing v with
  | nil => rfl
  | cons x u ih =>
    cases v with
    | nil => simp at h
    | cons y v =>
      simp only [List.zip_cons_cons, List.map_cons, List.cons.injEq, true_and]
      exact ih v (by simpa using h)

private theorem snd_zip_of_length {α : Type*} (u v : List α) (h : v.length = u.length) :
    (u.zip v).map Prod.snd = v := by
  induction u generalizing v with
  | nil =>
    have hv : v = [] := List.length_eq_zero_iff.mp h
    simp [hv]
  | cons x u ih =>
    cases v with
    | nil => simp at h
    | cons y v =>
      simp only [List.zip_cons_cons, List.map_cons, List.cons.injEq, true_and]
      exact ih v (by simpa using h)

/-- The lexicographically least word among the equal-length words of the
same scalar value. -/
def leastWords {α : Type*} [LinearOrder α] (value : List α → ℚ) : Language α :=
  {u | ¬ ∃ v : List α, v.length = u.length ∧ value v = value u ∧ v < u}

/-- Equality testing, lexicographic comparison, projection and complement
give a finite automaton for the representative language. -/
theorem leastWords_isRegular {α : Type*} [LinearOrder α] {a b K : ℕ} (ha : 0 < a)
    (hb : 0 < b) (hab : a.Coprime b) (score : α → ℤ)
    (hsize : ∀ x y, |((score x - score y : ℤ) : ℚ)| ≤ (1 - (a : ℚ) / b) * K) :
    Language.IsRegular (leastWords (fun w => blockSum ((a : ℚ) / b) (w.map fun x => (score x : ℚ)))) := by
  classical
  obtain ⟨σ, _, M, hM⟩ := equal_blockSum_isRegular ha hb hab score hsize
  let N := projectFirst (M.inter (lexDFA α))
  have hregular : Language.IsRegular N.accepts := ⟨_, inferInstance, N.toDFA, NFA.toDFA_correct⟩
  have heq : N.acceptsᶜ = leastWords (fun w => blockSum ((a : ℚ) / b)
      (w.map fun x => (score x : ℚ))) := by
    ext u
    change (¬ u ∈ (projectFirst (M.inter (lexDFA α))).accepts) ↔
      ¬ ∃ v : List α, v.length = u.length ∧
        blockSum ((a : ℚ) / b) (v.map fun x => (score x : ℚ)) =
          blockSum ((a : ℚ) / b) (u.map fun x => (score x : ℚ)) ∧ v < u
    rw [mem_projectFirst, DFA.accepts_inter]
    apply not_congr
    apply exists_congr
    intro v
    apply and_congr_right
    intro hl
    change (u.zip v ∈ M.accepts ∧ u.zip v ∈ (lexDFA α).accepts) ↔ _
    rw [hM, lexDFA_accepts_zip u v hl]
    change ((blockSum ((a : ℚ) / b) ((u.zip v).map fun p => (score p.1 : ℚ)) =
      blockSum ((a : ℚ) / b) ((u.zip v).map fun p => (score p.2 : ℚ))) ∧ v < u) ↔ _
    have hf := congrArg (List.map fun x : α => (score x : ℚ)) (fst_zip_of_length u v hl)
    have hs := congrArg (List.map fun x : α => (score x : ℚ)) (snd_zip_of_length u v hl)
    simp only [List.map_map, Function.comp_def] at hf hs
    rw [hf, hs, eq_comm]
  exact heq ▸ hregular.compl

end
end RationalSelfSimilarMeasures
