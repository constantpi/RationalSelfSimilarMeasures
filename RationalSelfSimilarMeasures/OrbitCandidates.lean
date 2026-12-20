import RationalSelfSimilarMeasures.RoundedOrbit
import Mathlib.Data.Nat.Find

/-! Candidate positions from the past of an integer orbit, as in §6.2. -/

open scoped BigOperators

namespace RationalSelfSimilarMeasures.RoundedOrbit

/-- One past the most recent nonzero error strictly before the current time,
or zero if the errors observed so far all vanish. -/
def runStart (a b : ℕ) (y : ℕ → ℤ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if error a b y i = 0 then runStart a b y i else i + 1

theorem runStart_le (a b : ℕ) (y : ℕ → ℤ) (i : ℕ) : runStart a b y i ≤ i := by
  induction i with
  | zero => simp [runStart]
  | succ i ih =>
    unfold runStart
    split
    · exact ih.trans (Nat.le_succ i)
    · exact le_rfl

theorem error_eq_zero_of_runStart_le {a b : ℕ} {y : ℕ → ℤ} {i j : ℕ}
    (hj : runStart a b y i ≤ j) (hji : j < i) : error a b y j = 0 := by
  induction i with
  | zero => omega
  | succ i ih =>
    unfold runStart at hj
    split at hj
    · rename_i h
      by_cases he : j = i
      · simpa [he] using h
      · exact ih hj (by omega)
    · omega

theorem runStart_eq_of_past_eq {a b : ℕ} {y y' : ℕ → ℤ} {i : ℕ}
    (h : ∀ j < i, error a b y j = error a b y' j) :
    runStart a b y i = runStart a b y' i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [runStart, h i (Nat.lt_succ_self _), ih fun j hj => h j (hj.trans (Nat.lt_succ_self _))]

/-- The first constraints on a continuation without errors are the horizon
and the largest power of `a` dividing the starting integer. The maximum is
taken over exponents below the horizon, which also handles a zero integer. -/
def runCutoff (a b : ℕ) (y : ℕ → ℤ) (m i : ℕ) : ℕ :=
  let u := runStart a b y i
  u + Nat.findGreatest (fun d => (a : ℤ) ^ d ∣ y u) (m - u)

/-- Distance to the closer end of the possible continuation without a
nonzero error. A candidate for threshold `K` has width at most `K`. -/
def candidateWidth (a b : ℕ) (y : ℕ → ℤ) (m i : ℕ) : ℕ :=
  min (i - runStart a b y i) (runCutoff a b y m i - i)

theorem le_runCutoff {a b : ℕ} (hc : a.Coprime b) (y : ℕ → ℤ) {m i : ℕ} (hi : i ≤ m) :
    i ≤ runCutoff a b y m i := by
  let u := runStart a b y i
  have hui : u ≤ i := runStart_le _ _ _ _
  have hdiv := pow_dvd_of_no_events hc y u (i - u) (fun j hj =>
    error_eq_zero_of_runStart_le (Nat.le_add_right _ _) (by omega : u + j < i))
  have hmax : i - u ≤ Nat.findGreatest (fun d => (a : ℤ) ^ d ∣ y u) (m - u) :=
    Nat.le_findGreatest (by omega) hdiv
  dsimp only [runCutoff]
  change i ≤ u + Nat.findGreatest (fun d => (a : ℤ) ^ d ∣ y u) (m - u)
  omega

private theorem orbit_eq_of_past_eq {a b : ℕ} (ha : 0 < a) {y y' : ℕ → ℤ}
    (h₀ : y 0 = y' 0) {i : ℕ} (h : ∀ j < i, error a b y j = error a b y' j) :
    ∀ j ≤ i, y j = y' j := by
  have haZ : (a : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt ha)
  intro j hj
  induction j with
  | zero => exact h₀
  | succ j ih =>
    have he := h j (by omega)
    unfold error at he
    rw [ih (by omega)] at he
    exact mul_left_cancel₀ haZ (sub_left_inj.mp he)

/-- The candidate test can be run before the current error is known. -/
theorem candidateWidth_eq_of_past_eq {a b : ℕ} (ha : 0 < a) {y y' : ℕ → ℤ}
    (h₀ : y 0 = y' 0) {m i : ℕ} (h : ∀ j < i, error a b y j = error a b y' j) :
    candidateWidth a b y m i = candidateWidth a b y' m i := by
  have hu := runStart_eq_of_past_eq h
  have hy := orbit_eq_of_past_eq ha h₀ h (runStart a b y' i) (runStart_le _ _ _ _)
  simp only [candidateWidth, runCutoff, hu, hy]

theorem runStart_eq_zero_or_event {a b : ℕ} (y : ℕ → ℤ) (i : ℕ) :
    runStart a b y i = 0 ∨ ∃ j < i, error a b y j ≠ 0 ∧ runStart a b y i = j + 1 := by
  induction i with
  | zero => exact Or.inl rfl
  | succ i ih =>
    unfold runStart
    split
    · rcases ih with h | ⟨j, hj, he, hstart⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, hj.trans (Nat.lt_succ_self _), he, hstart⟩
    · exact Or.inr ⟨i, Nat.lt_succ_self _, ‹_›, rfl⟩

/-- At most `2 * (K+1)` candidate positions per run, with at most one
more run than there are nonzero errors. -/
theorem candidate_card_le {a b : ℕ} (hc : a.Coprime b) (y : ℕ → ℤ) (m K : ℕ) :
    ((Finset.range m).filter (fun i => candidateWidth a b y m i ≤ K)).card ≤
      2 * (K + 1) * (eventCount a b y 0 m + 1) := by
  classical
  let E := (Finset.range m).filter (fun i => error a b y i ≠ 0)
  let U := insert 0 (E.image (· + 1))
  let B := U ×ˢ Finset.range (K + 1)
  let cutoff (u : ℕ) := u + Nat.findGreatest (fun d => (a : ℤ) ^ d ∣ y u) (m - u)
  let left (p : ℕ × ℕ) := p.1 + p.2
  let right (p : ℕ × ℕ) := cutoff p.1 - p.2
  have hcover : (Finset.range m).filter (fun i => candidateWidth a b y m i ≤ K) ⊆
      B.image left ∪ B.image right := by
    intro i hi
    obtain ⟨him, hiwidth⟩ := Finset.mem_filter.mp hi
    have him' := Finset.mem_range.mp him
    let u := runStart a b y i
    have hu : u ∈ U := by
      rcases runStart_eq_zero_or_event y i with h | ⟨j, hj, he, hj'⟩
      · exact Finset.mem_insert.mpr (Or.inl h)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hj.trans him'), he⟩, hj'.symm⟩))
    have hu_le : u ≤ i := runStart_le _ _ _ _
    have hi_le : i ≤ cutoff u := le_runCutoff hc y him'.le
    change min (i - u) (cutoff u - i) ≤ K at hiwidth
    rcases min_le_iff.mp hiwidth with hl | hr
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨(u, i - u),
        Finset.mem_product.mpr ⟨hu, Finset.mem_range.mpr (by omega)⟩,
        Nat.add_sub_of_le hu_le⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨(u, cutoff u - i),
        Finset.mem_product.mpr ⟨hu, Finset.mem_range.mpr (by omega)⟩,
        by dsimp [right]; omega⟩))
  have hU : U.card ≤ E.card + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
  have hE : E.card = eventCount a b y 0 m := by simp [E, eventCount]
  calc
    _ ≤ (B.image left ∪ B.image right).card := Finset.card_le_card hcover
    _ ≤ (B.image left).card + (B.image right).card := Finset.card_union_le _ _
    _ ≤ B.card + B.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * (K + 1) * U.card := by rw [Finset.card_product, Finset.card_range]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (hE ▸ hU)

theorem runCutoff_le {a b : ℕ} (y : ℕ → ℤ) {i m : ℕ} (hi : i ≤ m) :
    runCutoff a b y m i ≤ m := by
  have hu : runStart a b y i ≤ m := (runStart_le a b y i).trans hi
  dsimp only [runCutoff]
  have h := Nat.findGreatest_le (P := fun d => (a : ℤ) ^ d ∣ y (runStart a b y i))
    (m - runStart a b y i)
  omega

/-- An earlier event forces the current run to start strictly after it. -/
theorem lt_runStart_of_event {a b : ℕ} {y : ℕ → ℤ} {i j : ℕ}
    (hij : i < j) (hi : error a b y i ≠ 0) : i < runStart a b y j :=
  lt_of_not_ge fun h => hi (error_eq_zero_of_runStart_le h hij)

theorem candidateWidth_le_horizon {a b : ℕ} (y : ℕ → ℤ) (m i : ℕ) (hi : i ≤ m) :
    candidateWidth a b y m i ≤ m :=
  (min_le_left _ _).trans ((Nat.sub_le ..).trans hi)

end RationalSelfSimilarMeasures.RoundedOrbit
