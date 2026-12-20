import RationalSelfSimilarMeasures.Section13Marks
import RationalSelfSimilarMeasures.FinitePacking
import RationalSelfSimilarMeasures.FiniteInformation

/-!
# Section 13.3 (Stages 2–3): Good Marks (44) and Prefix Coding (45)

This module formalizes the second and third stages of Section 13.3 of
`rational-self-similar-ac.md`, incorporating the finite-packing proof of
Eq (45) from audit §2.1 and the mark-offset coding remarks of audit §2.2:

1. **Good and bad marks**:
   - `emptyHarmonicSum`, `goodMarks`, `badMarks`, `goodFamily`.
   - Markov bound on discarded marks from Eq (43):
     `L * E[|badMarks|] ≤ (C_43 / J) * K_n`.
2. **Structure of good marks — Eq (44)**:
   - Elementary harmonic-sum lower bound `∑_{u ∈ [u₁, u₂]} 1/u ≥ log((u₂ + 1) / u₁)`.
   - First-failure contradiction (`goodMark_neighborCount_ge`, Eq (44)) for all
     sufficiently large `L ≥ L₁(A, δ, C_star, J)`.
   - Non-empty scale density (`goodMark_nonempty_scales_ge`): for every good mark
     `i` and scale `s ≥ S_base` with `i + 4 A 2^s ≤ n`, there are at least
     `c_J * s` non-empty scales in `[⌈c_J s⌉, s / 2]`.
3. **Dyadic cell count via `FinitePacking.sum_card_dyadic_pairs_le`** (audit §2.1):
   - Total occupied dyadic cells across all levels `0 ≤ s ≤ H = ⌈log₂(max 1 n)⌉`
     is bounded by `C_{A, J} * (M * log(L + 2) + log(n + 2))`.
4. **Explicit self-delimiting prefix code and Kraft's inequality — Eq (45)**:
   - Binary tree encoding `encodeSet` + fixed-width offset encoding `encodeNatBits`
     yielding `encodePair` recovering `(goodMarks, goodFamily)` with length
     `≤ 1 + 2 * totalCells + M * ⌈log₂(L + 1)⌉`.
   - `kraft_inequality` and `entropy_le_prefixCode_length`.
   - **Equation (45)** (`goodFamily_entropy_le`):
     `H(goodFamily) ≤ C_{A, J} * (E[M] * log(L + 2) + log(n + 2))`.
-/

namespace RationalSelfSimilarMeasures.RoundedOrbit

open Finset MeasureTheory
open scoped BigOperators

noncomputable section

/-! ### Part 1: Good marks, bad marks, and the Markov bound from Eq (43) -/

/-- Sum of `1 / s` over active empty scales `s` for mark `i` (measured against the
full pre-filtering mark set `P`). -/
def emptyHarmonicSum (P : Finset ℕ) (n A L : ℕ) (δ C_star : ℝ) (i : ℕ) : ℝ :=
  ∑ s ∈ activeScales P n A L δ C_star i, (s : ℝ)⁻¹

/-- Good marks: marks `i ∈ P` whose active-empty-scale harmonic sum is at most `J`. -/
def goodMarks (P : Finset ℕ) (n A L : ℕ) (δ C_star J : ℝ) : Finset ℕ :=
  letI := Classical.decPred fun i => emptyHarmonicSum P n A L δ C_star i ≤ J
  P.filter fun i => emptyHarmonicSum P n A L δ C_star i ≤ J

/-- Bad (discarded) marks: marks `i ∈ P` whose active-empty-scale harmonic sum exceeds `J`. -/
def badMarks (P : Finset ℕ) (n A L : ℕ) (δ C_star J : ℝ) : Finset ℕ :=
  letI := Classical.decPred fun i => J < emptyHarmonicSum P n A L δ C_star i
  P.filter fun i => J < emptyHarmonicSum P n A L δ C_star i

/-- Subfamily of `V` consisting of exception intervals whose mark is good. -/
def goodFamily (a b n K A L : ℕ) (y : ℕ → ℤ) (δ C_star J : ℝ) (V : Finset ℕ) : Finset ℕ :=
  let P := markSet a b n K y L V
  V.filter fun t => markOfStart a b n K y t L ∈ goodMarks P n A L δ C_star J

theorem goodMarks_subset (P : Finset ℕ) (n A L : ℕ) (δ C_star J : ℝ) :
    goodMarks P n A L δ C_star J ⊆ P := by
  classical
  exact filter_subset _ _

theorem badMarks_subset (P : Finset ℕ) (n A L : ℕ) (δ C_star J : ℝ) :
    badMarks P n A L δ C_star J ⊆ P := by
  classical
  exact filter_subset _ _

theorem goodMarks_card_add_badMarks_card (P : Finset ℕ) (n A L : ℕ) (δ C_star J : ℝ) :
    (goodMarks P n A L δ C_star J).card + (badMarks P n A L δ C_star J).card = P.card := by
  classical
  unfold goodMarks badMarks
  have hdisj : Disjoint (P.filter fun i => emptyHarmonicSum P n A L δ C_star i ≤ J)
      (P.filter fun i => J < emptyHarmonicSum P n A L δ C_star i) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    have := (mem_filter.mp h1).2
    have := (mem_filter.mp h2).2
    linarith
  rw [← card_union_of_disjoint hdisj]
  congr 1
  ext i
  simp only [mem_union, mem_filter]
  constructor
  · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
  · intro hi
    rcases le_or_gt (emptyHarmonicSum P n A L δ C_star i) J with h | h
    · exact Or.inl ⟨hi, h⟩
    · exact Or.inr ⟨hi, h⟩

theorem goodFamily_subset (a b n K A L : ℕ) (y : ℕ → ℤ) (δ C_star J : ℝ) (V : Finset ℕ) :
    goodFamily a b n K A L y δ C_star J V ⊆ V :=
  filter_subset _ _

theorem goodFamily_image_eq_goodMarks {a b n K A L : ℕ} {y : ℕ → ℤ} {δ C_star J : ℝ}
    {V : Finset ℕ} :
    (goodFamily a b n K A L y δ C_star J V).image (fun t => markOfStart a b n K y t L) =
      goodMarks (markSet a b n K y L V) n A L δ C_star J := by
  unfold goodFamily markSet
  dsimp only
  ext m
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨t, ⟨_, hm⟩, rfl⟩; exact hm
  · intro hm
    obtain ⟨t, ht, rfl⟩ := mem_image.mp (goodMarks_subset _ _ _ _ _ _ _ hm)
    exact ⟨t, ⟨ht, hm⟩, rfl⟩

theorem goodFamily_card_eq_goodMarks_card {Ω : Type*} {a b n K A L : ℕ} {B δ C_star J d : ℝ}
    (hδ : 0 < δ) (hL : 0 < L) {I : Finset Ω} {p : Ω → ℝ} {y : Ω → ℕ → ℤ}
    {env : Fin n → Bool} {w : Ω} {V : Finset ℕ}
    (hV : IsExceptionFamily a b n K B I p y env d δ L w V) :
    (goodFamily a b n K A L (y w) δ C_star J V).card =
      (goodMarks (markSet a b n K (y w) L V) n A L δ C_star J).card := by
  rw [← goodFamily_image_eq_goodMarks,
    card_image_of_injOn ((markOfStart_injOn hδ hL hV).mono (goodFamily_subset ..))]

/-- Pointwise Markov inequality for bad marks:
`L * |badMarks| ≤ (1 / J) * ∑_{i ∈ P} ∑_{s ∈ activeScales i} L / s`. -/
theorem badMarks_card_mul_le (P : Finset ℕ) (n A L : ℕ) {δ C_star J : ℝ} (hJ : 0 < J) :
    (L : ℝ) * ((badMarks P n A L δ C_star J).card : ℝ) ≤
      (1 / J) * ∑ i ∈ P, ∑ s ∈ activeScales P n A L δ C_star i, (L : ℝ) / (s : ℝ) := by
  classical
  have h1 : J * ((L : ℝ) * ((badMarks P n A L δ C_star J).card : ℝ)) ≤
      ∑ i ∈ P, ∑ s ∈ activeScales P n A L δ C_star i, (L : ℝ) / (s : ℝ) := by
    calc
      J * ((L : ℝ) * ((badMarks P n A L δ C_star J).card : ℝ))
        = ∑ _i ∈ badMarks P n A L δ C_star J, (L : ℝ) * J := by
            rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ badMarks P n A L δ C_star J,
            ∑ s ∈ activeScales P n A L δ C_star i, (L : ℝ) / (s : ℝ) := by
          refine sum_le_sum fun i hi => ?_
          have hgt : J < emptyHarmonicSum P n A L δ C_star i := by
            unfold badMarks at hi; exact (mem_filter.mp hi).2
          have hrew : ∑ s ∈ activeScales P n A L δ C_star i, (L : ℝ) / (s : ℝ) =
              (L : ℝ) * emptyHarmonicSum P n A L δ C_star i := by
            unfold emptyHarmonicSum
            rw [mul_sum]
            exact sum_congr rfl fun s _ => div_eq_mul_inv (L : ℝ) (s : ℝ)
          rw [hrew]
          exact mul_le_mul_of_nonneg_left hgt.le (Nat.cast_nonneg L)
      _ ≤ ∑ i ∈ P, ∑ s ∈ activeScales P n A L δ C_star i, (L : ℝ) / (s : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (badMarks_subset P n A L δ C_star J) fun _ _ _ =>
            sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg L) (Nat.cast_nonneg _)
  rw [one_div_mul_eq_div, le_div_iff₀ hJ]
  linarith

/-- Expected discarded marks bound from Eq (43) and Markov's inequality. -/
theorem expected_badMarks_le {a b A : ℕ} (ha : 1 < a) (hab : a < b) (hc : a.Coprime b)
    (hA : Real.log ((b : ℝ) / a) < ((A - 1 : ℕ) : ℝ) * Real.log (a : ℝ)) (hA2 : 2 ≤ A)
    (K : ℕ) {δ J : ℝ} (hδ : 0 < δ) (hJ : 0 < J) :
    let β := (b : ℝ) / a
    let J_err := (((errorAlphabet (a + b)).erase 0).card : ℝ)
    let C := max (Real.log A + Real.log 2 + Real.log J_err) (7 + 2 / Real.log 2)
    let C_star := 2 * C
    let C_K := 2 * ((K : ℝ) + 1) * (8 * ((a : ℝ) + b) ^ 2 + 2) +
        (1 + 12 / (β - 1)) * (24 * ((K : ℝ) + 1) * ((a : ℝ) + b) ^ 2)
    let C_43 := (2 / δ) * (C * ((Nat.log 2 (16 * A) + 1 : ℕ) : ℝ) * (8 * ((a : ℝ) + b) ^ 2) + C_K)
    ∀ (n L : ℕ), 0 < L → ∀ {B d : ℝ}, 0 ≤ B →
      ∀ {Ω : Type*} (I : Finset Ω) (p x : Ω → ℝ) (env : Ω → Fin n → Bool),
        (∀ w ∈ I, 0 ≤ p w) → (∑ w ∈ I, p w = 1) →
        IntegrableOn (fun α =>
          let y (u : Ω) := rounded β α (x u)
          ∑ w ∈ I, p w *
            ((badMarks (markSet a b n K (y w) L
                (maxExceptionFamily a b n K B I p y (env w) d δ L w))
              n A L δ C_star J).card : ℝ)) alphaInterval volume ∧
        (L : ℝ) * alphaAvg (fun α =>
          let y (u : Ω) := rounded β α (x u)
          ∑ w ∈ I, p w *
            ((badMarks (markSet a b n K (y w) L
                (maxExceptionFamily a b n K B I p y (env w) d δ L w))
              n A L δ C_star J).card : ℝ)) ≤
          (C_43 / J) * meanDistSqCost β n I p x := by
  classical
  dsimp only
  let β := (b : ℝ) / a
  let J_err := (((errorAlphabet (a + b)).erase 0).card : ℝ)
  let C := max (Real.log A + Real.log 2 + Real.log J_err) (7 + 2 / Real.log 2)
  let C_star := 2 * C
  let C_K := 2 * ((K : ℝ) + 1) * (8 * ((a : ℝ) + b) ^ 2 + 2) +
      (1 + 12 / (β - 1)) * (24 * ((K : ℝ) + 1) * ((a : ℝ) + b) ^ 2)
  let C_43 := (2 / δ) * (C * ((Nat.log 2 (16 * A) + 1 : ℕ) : ℝ) * (8 * ((a : ℝ) + b) ^ 2) + C_K)
  intro n L hL B d hB Ω I p x env hp hp₁
  let badFn (α : ℝ) : ℝ :=
    let y (u : Ω) := rounded β α (x u)
    ∑ w ∈ I, p w *
      ((badMarks (markSet a b n K (y w) L
          (maxExceptionFamily a b n K B I p y (env w) d δ L w))
        n A L δ C_star J).card : ℝ)
  have hint_bad : IntegrableOn badFn alphaInterval volume := by
    let lift (prof : I → Fin (n + 1) → ℤ) (w : Ω) (j : ℕ) : ℤ :=
      if hw : w ∈ I then
        if hj : j ≤ n then prof ⟨w, hw⟩ ⟨j, Nat.lt_succ_of_le hj⟩ else 0
      else 0
    let F (prof : I → Fin (n + 1) → ℤ) : ℝ :=
      ∑ w ∈ I, p w *
        ((badMarks (markSet a b n K (lift prof w) L
            (maxExceptionFamily a b n K B I p (lift prof) (env w) d δ L w))
          n A L δ C_star J).card : ℝ)
    have hrew : badFn = fun α => F (orbitProfile β n I x α) := by
      ext α
      dsimp only [badFn, F]
      refine sum_congr rfl fun w hw => ?_
      have horb : ∀ u ∈ I, ∀ j ≤ n, rounded β α (x u) j = lift (orbitProfile β n I x α) u j := by
        intro u hu j hj; simp [lift, hu, hj, orbitProfile]
      have hV_eq := maxExceptionFamily_eq_of_orbit_eq a b n K B I p horb (env w) d δ L hw
      have hP_eq :
          markSet a b n K (rounded β α (x w)) L
            (maxExceptionFamily a b n K B I p (fun u => rounded β α (x u)) (env w) d δ L w) =
          markSet a b n K (lift (orbitProfile β n I x α) w) L
            (maxExceptionFamily a b n K B I p (lift (orbitProfile β n I x α)) (env w) d δ L w) := by
        rw [hV_eq]
        exact markSet_eq_of_orbit_eq a b n K (horb w hw)
          (maxExceptionFamily_isExceptionFamily a b n K B I p (lift (orbitProfile β n I x α))
            (env w) d δ L w).1.1
      rw [hP_eq]
    rw [hrew]
    exact integrableOn_of_orbitProfile β n I x F
  refine ⟨hint_bad, ?_⟩
  have ⟨_, _, h43_all⟩ := expected_empty_scale_harmonic_le ha hab hc hA hA2 K hδ
  obtain ⟨hint_43, havg_43⟩ := h43_all n L hL hB I p x env hp hp₁
  have hdom (α : ℝ) (_ : α ∈ alphaInterval) :
      (L : ℝ) * badFn α ≤
        (1 / J) *
          (let y (u : Ω) := rounded β α (x u)
          ∑ w ∈ I, p w *
            let P := markSet a b n K (y w) L (maxExceptionFamily a b n K B I p y (env w) d δ L w)
            ∑ i ∈ P, ∑ s ∈ activeScales P n A L δ C_star i, (L : ℝ) / (s : ℝ)) := by
    dsimp only [badFn]
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun w hw => ?_
    have hpt := badMarks_card_mul_le (markSet a b n K (rounded β α (x w)) L
      (maxExceptionFamily a b n K B I p (fun u => rounded β α (x u)) (env w) d δ L w))
      n A L (δ := δ) (C_star := C_star) hJ
    calc
      (L : ℝ) * (p w * _) = p w * ((L : ℝ) * _) := by ring
      _ ≤ p w * ((1 / J) * _) := mul_le_mul_of_nonneg_left hpt (hp w hw)
      _ = (1 / J) * (p w * _) := by ring
  rw [← alphaAvg_const_mul (L : ℝ) badFn]
  refine (alphaAvg_mono (hint_bad.const_mul (L : ℝ)) (hint_43.const_mul (1 / J)) hdom).trans ?_
  rw [alphaAvg_const_mul]
  calc
    (1 / J) * alphaAvg _ ≤ (1 / J) * (C_43 * meanDistSqCost β n I p x) :=
      mul_le_mul_of_nonneg_left havg_43 (by positivity)
    _ = (C_43 / J) * meanDistSqCost β n I p x := by ring

/-! ### Part 2: Harmonic sum lower bound, Eq (44), and non-empty scale density -/

/-- Elementary harmonic sum lower bound: for `1 ≤ u₁ ≤ u₂`,
`log ((u₂ + 1) / u₁) ≤ ∑_{u = u₁}^{u₂} 1 / u`. -/
theorem log_div_le_harmonic_sum {u₁ u₂ : ℕ} (hu₁ : 1 ≤ u₁) (h12 : u₁ ≤ u₂) :
    Real.log (((u₂ : ℝ) + 1) / (u₁ : ℝ)) ≤ ∑ u ∈ Icc u₁ u₂, (u : ℝ)⁻¹ := by
  induction u₂, h12 using Nat.le_induction with
  | base =>
    rw [Icc_self, sum_singleton]
    have hu₁_pos : (0 : ℝ) < (u₁ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < (u₁ : ℝ) + 1) hu₁_pos)
    have heq : ((u₁ : ℝ) + 1) / (u₁ : ℝ) - 1 = (u₁ : ℝ)⁻¹ := by
      field_simp [hu₁_pos.ne']; ring
    linarith
  | succ k hle ih =>
    rw [show Icc u₁ (k + 1) = insert (k + 1) (Icc u₁ k) by
      ext x; simp only [mem_Icc, mem_insert]; omega]
    rw [sum_insert (by simp only [mem_Icc]; omega)]
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hu₁_pos : (0 : ℝ) < (u₁ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep := Real.log_le_sub_one_of_pos
      (div_pos (by linarith : (0 : ℝ) < (k : ℝ) + 2) hk_pos)
    have heq : ((k : ℝ) + 2) / ((k : ℝ) + 1) - 1 = ((k : ℝ) + 1)⁻¹ := by
      field_simp [hk_pos.ne']; ring
    have hlog_add : Real.log ((((k + 1 : ℕ) : ℝ) + 1) / (u₁ : ℝ)) =
        Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) + Real.log (((k : ℝ) + 1) / (u₁ : ℝ)) := by
      rw [← Real.log_mul (div_pos (by linarith) hk_pos).ne' (div_pos hk_pos hu₁_pos).ne']
      congr 1
      push_cast
      field_simp [hk_pos.ne', hu₁_pos.ne']
      ring
    rw [hlog_add]
    push_cast
    linarith

/-- Decay constant `c_J = exp(-2 J - 6)` used in Eq (44) and Eq (45). -/
def goodScaleRatio (J : ℝ) : ℝ := Real.exp (-2 * J - 6)

theorem goodScaleRatio_pos (J : ℝ) : 0 < goodScaleRatio J := Real.exp_pos _

theorem goodScaleRatio_le_quarter {J : ℝ} (hJ : 0 ≤ J) : goodScaleRatio J ≤ 1 / 4 := by
  unfold goodScaleRatio
  have h1 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
    linarith
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have h6 : (4 : ℝ) ≤ Real.exp (2 * J + 6) :=
    h4.trans (Real.exp_le_exp.mpr (by linarith))
  rw [show -2 * J - 6 = -(2 * J + 6) by ring, Real.exp_neg]
  rw [inv_eq_one_div, one_div_le_one_div (Real.exp_pos _) (by norm_num)]
  exact h6

/-- Scale gap `k_A = ⌈log₂(128 A)⌉` ensuring `4 A 2^u ≤ 2^s / 32` whenever `u + k_A ≤ s`. -/
def scaleGap (A : ℕ) : ℕ := Nat.clog 2 (128 * A)

/-- Base scale `S_base(A, J, L)` above which good marks have dense non-empty scales. -/
def goodBaseScale (A : ℕ) (J : ℝ) (L : ℕ) : ℕ :=
  max (Nat.ceil ((scaleMin L : ℝ) / goodScaleRatio J))
    (max (2 * scaleGap A) (Nat.ceil (2 / goodScaleRatio J)))

/-- Set of non-empty scales in `[⌈c_J s⌉, s / 2]` for mark `i` (with respect to `P`). -/
def nonemptyScales (P : Finset ℕ) (n A s : ℕ) (J : ℝ) (i : ℕ) : Finset ℕ :=
  letI := Classical.decPred fun u => ¬ isEmptyScale P n A i u
  (Icc (Nat.ceil (goodScaleRatio J * (s : ℝ))) (s / 2)).filter fun u => ¬ isEmptyScale P n A i u

theorem mem_nonemptyScales {P : Finset ℕ} {n A s u : ℕ} {J : ℝ} {i : ℕ} :
    u ∈ nonemptyScales P n A s J i ↔
      u ∈ Icc (Nat.ceil (goodScaleRatio J * (s : ℝ))) (s / 2) ∧ ¬ isEmptyScale P n A i u := by
  classical
  unfold nonemptyScales
  simp only [mem_filter]

/-- Helper: if `s ≥ goodBaseScale A J L` and every empty scale in `[⌈c_J s⌉, s / 2]`
is active for a good mark `i`, then at least `c_J * s` scales in `[⌈c_J s⌉, s / 2]`
are non-empty for `i`. -/
theorem nonempty_scales_card_ge_of_active {P : Finset ℕ} {n A L s i : ℕ}
    {δ C_star J : ℝ} (hJ : 0 ≤ J)
    (hi : i ∈ goodMarks P n A L δ C_star J)
    (hs : goodBaseScale A J L ≤ s)
    (hact : ∀ u ∈ Icc (Nat.ceil (goodScaleRatio J * (s : ℝ))) (s / 2),
      isEmptyScale P n A i u → u ∈ activeScales P n A L δ C_star i) :
    goodScaleRatio J * (s : ℝ) ≤ ((nonemptyScales P n A s J i).card : ℝ) := by
  classical
  let c := goodScaleRatio J
  have hc_pos : 0 < c := goodScaleRatio_pos J
  have hc_le : c ≤ 1 / 4 := goodScaleRatio_le_quarter hJ
  let u₁ := Nat.ceil (c * (s : ℝ))
  let u₂ := s / 2
  have hs_ge_2c : (2 / c : ℝ) ≤ (s : ℝ) := by
    have h1 : Nat.ceil (2 / c) ≤ s :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hs
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hcs_ge2 : (2 : ℝ) ≤ c * (s : ℝ) := by
    have := (div_le_iff₀ hc_pos).mp hs_ge_2c
    linarith
  have hu₁_ge1 : 1 ≤ u₁ := by
    have : (1 : ℝ) ≤ (u₁ : ℝ) := (by linarith : (1 : ℝ) ≤ c * (s : ℝ)).trans (Nat.le_ceil _)
    exact_mod_cast this
  have hu₁_le : (u₁ : ℝ) ≤ 2 * c * (s : ℝ) := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ c * (s : ℝ) by positivity)
    dsimp [u₁]
    linarith
  have hu₁_le_u₂ : u₁ ≤ u₂ := by
    have h1 : (u₁ : ℝ) ≤ (s : ℝ) / 2 := by nlinarith
    have h2 : 2 * u₁ ≤ s := by
      have : (2 * u₁ : ℝ) ≤ (s : ℝ) := by linarith
      exact_mod_cast this
    omega
  -- Harmonic sum lower bound on `Icc u₁ u₂`: `≥ 2 J + 4`.
  have hharm : 2 * J + 4 ≤ ∑ u ∈ Icc u₁ u₂, (u : ℝ)⁻¹ := by
    have hlog := log_div_le_harmonic_sum hu₁_ge1 hu₁_le_u₂
    have hu₂_ge : (s : ℝ) / 2 ≤ (u₂ : ℝ) + 1 := by
      have h1 : s ≤ 2 * (s / 2) + 1 := by omega
      have h2 : (s : ℝ) ≤ 2 * (u₂ : ℝ) + 1 := by exact_mod_cast h1
      linarith
    have hratio : Real.exp (2 * J + 6) / 4 ≤ ((u₂ : ℝ) + 1) / (u₁ : ℝ) := by
      have hu₁_pos : (0 : ℝ) < (u₁ : ℝ) := Nat.cast_pos.mpr (by omega)
      have hs_pos : (0 : ℝ) < (s : ℝ) := by nlinarith
      have hc_inv : (4 * c)⁻¹ = Real.exp (2 * J + 6) / 4 := by
        dsimp [c, goodScaleRatio]
        rw [show -2 * J - 6 = -(2 * J + 6) by ring, Real.exp_neg, mul_inv, inv_inv]
        ring
      calc
        Real.exp (2 * J + 6) / 4 = (4 * c)⁻¹ := hc_inv.symm
        _ = ((s : ℝ) / 2) / (2 * c * (s : ℝ)) := by field_simp [hs_pos.ne', hc_pos.ne']; ring
        _ ≤ ((u₂ : ℝ) + 1) / (2 * c * (s : ℝ)) := div_le_div_of_nonneg_right hu₂_ge (by positivity)
        _ ≤ ((u₂ : ℝ) + 1) / (u₁ : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hu₁_pos hu₁_le
    have hlog4 : Real.log 4 ≤ 2 := by
      have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
      calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h4
        _ = 2 := Real.log_exp 2
    have hlog_ge : 2 * J + 4 ≤ Real.log (((u₂ : ℝ) + 1) / (u₁ : ℝ)) := by
      calc
        2 * J + 4 = (2 * J + 6) - 2 := by ring
        _ ≤ (2 * J + 6) - Real.log 4 := by linarith
        _ = Real.log (Real.exp (2 * J + 6) / 4) := by
            rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp]
        _ ≤ Real.log (((u₂ : ℝ) + 1) / (u₁ : ℝ)) :=
            Real.log_le_log (by positivity) hratio
    exact hlog_ge.trans hlog
  -- Split `Icc u₁ u₂` into empty (hence active, sum ≤ J) and non-empty scales.
  let E_sub := (Icc u₁ u₂).filter fun u => isEmptyScale P n A i u
  let NE := (Icc u₁ u₂).filter fun u => ¬ isEmptyScale P n A i u
  have hsplit : ∑ u ∈ Icc u₁ u₂, (u : ℝ)⁻¹ =
      (∑ u ∈ E_sub, (u : ℝ)⁻¹) + ∑ u ∈ NE, (u : ℝ)⁻¹ := by
    exact (sum_filter_add_sum_filter_not (Icc u₁ u₂) (fun u => isEmptyScale P n A i u) _).symm
  have hE_le_J : ∑ u ∈ E_sub, (u : ℝ)⁻¹ ≤ J := by
    have hsub : E_sub ⊆ activeScales P n A L δ C_star i := fun u hu =>
      hact u (mem_filter.mp hu).1 (mem_filter.mp hu).2
    have hgood : emptyHarmonicSum P n A L δ C_star i ≤ J := by
      unfold goodMarks at hi; exact (mem_filter.mp hi).2
    exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)).trans hgood
  have hNE_sum : (1 : ℝ) ≤ ∑ u ∈ NE, (u : ℝ)⁻¹ := by linarith
  have hNE_upper : ∑ u ∈ NE, (u : ℝ)⁻¹ ≤ (NE.card : ℝ) * (c * (s : ℝ))⁻¹ := by
    calc
      ∑ u ∈ NE, (u : ℝ)⁻¹ ≤ ∑ _u ∈ NE, (c * (s : ℝ))⁻¹ := by
        refine sum_le_sum fun u hu => ?_
        have hu_ge : u₁ ≤ u := (mem_Icc.mp (mem_filter.mp hu).1).1
        have hcs_le_u : c * (s : ℝ) ≤ (u : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr hu_ge)
        exact inv_anti₀ (by linarith) hcs_le_u
      _ = (NE.card : ℝ) * (c * (s : ℝ))⁻¹ := by rw [sum_const, nsmul_eq_mul]
  have h1 : (1 : ℝ) ≤ (NE.card : ℝ) * (c * (s : ℝ))⁻¹ := hNE_sum.trans hNE_upper
  have hmul := mul_le_mul_of_nonneg_right h1 (show 0 ≤ c * (s : ℝ) by positivity)
  rw [one_mul, mul_assoc, inv_mul_cancel₀ (by linarith : c * (s : ℝ) ≠ 0), mul_one] at hmul
  have hNE_eq : NE = nonemptyScales P n A s J i := by
    ext u; simp only [NE, mem_nonemptyScales, mem_filter, u₁, u₂, c]
  rw [← hNE_eq]
  exact hmul

/-- Helper: from `NE` non-empty scales in `[u₁, s / 2]` (with `u₁ ≥ scaleMin L`, `s ≥ 2 * scaleGap A`,
`i + 4 A 2^s ≤ n`), we get `neighborCount P i s ≥ NE.card / (Nat.log 2 (16 * A) + 1)`. -/
theorem neighborCount_ge_of_nonempty_scales {P : Finset ℕ} {n A L s i : ℕ}
    (hL : 0 < L) (hA2 : 2 ≤ A) (hi_n : i + 4 * A * 2 ^ s ≤ n)
    (hs_gap : 2 * scaleGap A ≤ s)
    {U : Finset ℕ} (hU_ge : ∀ u ∈ U, scaleMin L ≤ u)
    (hU_le : ∀ u ∈ U, u ≤ s / 2)
    (hU_ne : ∀ u ∈ U, ¬ isEmptyScale P n A i u) :
    (U.card : ℝ) ≤ ((Nat.log 2 (16 * A) + 1 : ℕ) : ℝ) * (neighborCount P i s : ℝ) := by
  classical
  have hpart (u : ℕ) (hu : u ∈ U) :
      ∃ j ∈ P, i + 2 ^ u / 4 ≤ j ∧ j ≤ i + 4 * A * 2 ^ u := by
    have h4Au_le : 4 * A * 2 ^ u ≤ 2 ^ s / 32 := by
      have hu_gap : u + scaleGap A ≤ s := by have := hU_le u hu; omega
      have h128 : 128 * A ≤ 2 ^ scaleGap A := Nat.le_pow_clog (by norm_num) _
      have hpow : 128 * A * 2 ^ u ≤ 2 ^ s := by
        calc 128 * A * 2 ^ u ≤ 2 ^ scaleGap A * 2 ^ u := Nat.mul_le_mul_right _ h128
          _ = 2 ^ (scaleGap A + u) := (pow_add 2 _ _).symm
          _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h32 : 32 * (4 * A * 2 ^ u) = 128 * A * 2 ^ u := by ring
      omega
    have hle_n : i + 4 * A * 2 ^ u ≤ n := by
      have h4A : 2 ^ s / 32 ≤ 4 * A * 2 ^ s := by
        have : 2 ^ s ≤ 4 * A * 2 ^ s := Nat.le_mul_of_pos_left _ (by omega)
        omega
      omega
    have hne := hU_ne u hu
    unfold isEmptyScale at hne
    push Not at hne
    exact hne hle_n
  let partner (u : ℕ) : ℕ :=
    if h : ∃ j ∈ P, i + 2 ^ u / 4 ≤ j ∧ j ≤ i + 4 * A * 2 ^ u then h.choose else i
  let N := P.filter fun j => i ≤ j + 2 ^ s / 32 ∧ j ≤ i + 2 ^ s / 32
  have hmaps : ∀ u ∈ U, partner u ∈ N := by
    intro u hu
    have hex := hpart u hu
    have hp : partner u = hex.choose := dif_pos hex
    obtain ⟨hjP, hj1, hj2⟩ := hex.choose_spec
    rw [hp]
    have h4Au_le : 4 * A * 2 ^ u ≤ 2 ^ s / 32 := by
      have hu_gap : u + scaleGap A ≤ s := by have := hU_le u hu; omega
      have h128 : 128 * A ≤ 2 ^ scaleGap A := Nat.le_pow_clog (by norm_num) _
      have hpow : 128 * A * 2 ^ u ≤ 2 ^ s := by
        calc 128 * A * 2 ^ u ≤ 2 ^ scaleGap A * 2 ^ u := Nat.mul_le_mul_right _ h128
          _ = 2 ^ (scaleGap A + u) := (pow_add 2 _ _).symm
          _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h32 : 32 * (4 * A * 2 ^ u) = 128 * A * 2 ^ u := by ring
      omega
    exact mem_filter.mpr ⟨hjP, le_trans (Nat.le_add_right i _) (hj1.trans (Nat.le_add_right _ _)), by omega⟩
  -- Each fiber of `partner` has cardinality at most `Nat.log 2 (16 * A) + 1`.
  have hfib (j : ℕ) : (U.filter fun u => partner u = j).card ≤ Nat.log 2 (16 * A) + 1 := by
    let F := U.filter fun u => partner u = j
    by_cases hne : F.Nonempty
    · let u₀ := F.min' hne
      have hu₀F : u₀ ∈ F := min'_mem F hne
      have hu₀U : u₀ ∈ U := (mem_filter.mp hu₀F).1
      have hp₀ : i + 2 ^ u₀ / 4 ≤ j ∧ j ≤ i + 4 * A * 2 ^ u₀ := by
        have hex := hpart u₀ hu₀U
        have hpeq : partner u₀ = hex.choose := dif_pos hex
        have hj' : hex.choose = j := hpeq.symm.trans (mem_filter.mp hu₀F).2
        rw [← hj']; exact hex.choose_spec.2
      have hsub : F ⊆ Icc u₀ (u₀ + Nat.log 2 (16 * A)) := by
        intro u huF
        have hle : u₀ ≤ u := min'_le F u huF
        refine mem_Icc.mpr ⟨hle, ?_⟩
        have huU : u ∈ U := (mem_filter.mp huF).1
        have hp : i + 2 ^ u / 4 ≤ j ∧ j ≤ i + 4 * A * 2 ^ u := by
          have hex := hpart u huU
          have hpeq : partner u = hex.choose := dif_pos hex
          have hj' : hex.choose = j := hpeq.symm.trans (mem_filter.mp huF).2
          rw [← hj']; exact hex.choose_spec.2
        have hu6 : 6 ≤ u := (six_le_scaleMin hL).trans (hU_ge u huU)
        have h4div : 4 * (2 ^ u / 4) = 2 ^ u := by
          have : 2 ^ 2 ∣ 2 ^ u := Nat.pow_dvd_pow 2 (by omega)
          exact Nat.mul_div_cancel' (by simpa using this)
        have hpow_le : 2 ^ u ≤ 16 * A * 2 ^ u₀ := by
          have h1 : 2 ^ u / 4 ≤ 4 * A * 2 ^ u₀ := by omega
          have h2 : 4 * (2 ^ u / 4) ≤ 4 * (4 * A * 2 ^ u₀) := Nat.mul_le_mul_left 4 h1
          have h16 : 4 * (4 * A * 2 ^ u₀) = 16 * A * 2 ^ u₀ := by ring
          omega
        have hdiff_pow : 2 ^ (u - u₀) ≤ 16 * A := by
          have hmul : 2 ^ u₀ * 2 ^ (u - u₀) ≤ 2 ^ u₀ * (16 * A) := by
            rw [← pow_add, Nat.add_sub_of_le hle, mul_comm (2 ^ u₀)]
            exact hpow_le
          exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by norm_num) u₀)
        have hlog := (Nat.le_log_iff_pow_le (by norm_num : 1 < 2) (by omega)).mpr hdiff_pow
        omega
      exact (card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    · dsimp [F] at hne; rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; omega
  have hcard_nat : U.card ≤ (Nat.log 2 (16 * A) + 1) * N.card := by
    calc
      U.card = ∑ j ∈ N, (U.filter fun u => partner u = j).card := by
        rw [← card_biUnion]
        · congr 1; ext u; simp only [mem_biUnion, mem_filter]
          exact ⟨fun hu => ⟨partner u, hmaps u hu, hu, rfl⟩, fun ⟨_, _, hu, _⟩ => hu⟩
        · intro j₁ _ j₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro u h1 h2
          exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      _ ≤ ∑ _j ∈ N, (Nat.log 2 (16 * A) + 1) := sum_le_sum fun j _ => hfib j
      _ = N.card * (Nat.log 2 (16 * A) + 1) := by rw [sum_const, smul_eq_mul]
      _ = (Nat.log 2 (16 * A) + 1) * N.card := mul_comm _ _
  exact_mod_cast hcard_nat

/-- Explicit threshold `L₁(A, δ, C_star, J)` above which Eq (44) holds for all good marks. -/
def goodMarkLengthThreshold (A : ℕ) (δ C_star J : ℝ) : ℕ :=
  let c := goodScaleRatio J
  let M_A : ℝ := (Nat.log 2 (16 * A) + 1 : ℕ)
  max 1 <|
  max (Nat.ceil (128 * C_star ^ 2 / (c * δ ^ 2)) + 1) <|
  max (Nat.ceil (2 * (scaleGap A : ℝ) * C_star / δ) + 1) <|
  max (Nat.ceil (2 * C_star / (c * δ)) + 1)
      (Nat.ceil (C_star * M_A / (δ * c)) + 1)

/-- **Equation (44)**: for `L ≥ goodMarkLengthThreshold A δ C_star J`, every good mark `i`
and every scale `s ≥ scaleMin L` with `i + 4 A 2^s ≤ n` satisfies
`δ L m_i(s) ≥ C_* log(s + 1)`. -/
theorem goodMark_neighborCount_ge {P : Finset ℕ} {n A L : ℕ} {δ C_star J : ℝ}
    (hA2 : 2 ≤ A) (hδ : 0 < δ) (hCstar : 0 < C_star) (hJ : 0 ≤ J)
    (hL : goodMarkLengthThreshold A δ C_star J ≤ L)
    {i : ℕ} (hi : i ∈ goodMarks P n A L δ C_star J) :
    ∀ s : ℕ, scaleMin L ≤ s → i + 4 * A * 2 ^ s ≤ n →
      C_star * Real.log ((s : ℝ) + 1) ≤ δ * (L : ℝ) * (neighborCount P i s : ℝ) := by
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) ((le_max_left 1 _).trans hL)
  let c := goodScaleRatio J
  have hc_pos : 0 < c := goodScaleRatio_pos J
  have hc_le : c ≤ 1 / 4 := goodScaleRatio_le_quarter hJ
  let M_A : ℝ := (Nat.log 2 (16 * A) + 1 : ℕ)
  have hMA_pos : 0 < M_A := Nat.cast_pos.mpr (Nat.succ_pos _)
  -- Proof by strong induction on `s` (first-failure contradiction!).
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hs_min hi_n
    by_contra hfail
    push Not at hfail
    -- Since `i ∈ P`, `neighborCount P i s ≥ 1`, so `δ L < C_* log(s + 1)`.
    have hiP : i ∈ P := goodMarks_subset P n A L δ C_star J hi
    have hnb1 : (1 : ℝ) ≤ (neighborCount P i s : ℝ) := by exact_mod_cast neighborCount_pos hiP s
    have hlog_gt : δ * (L : ℝ) < C_star * Real.log ((s : ℝ) + 1) := by
      have : δ * (L : ℝ) ≤ δ * (L : ℝ) * (neighborCount P i s : ℝ) :=
        le_mul_of_one_le_right (by positivity) hnb1
      linarith
    -- Use `1 + x + x^2 / 2 ≤ exp x` for `x = δ L / C_star > 0` to lower bound `s`.
    let x : ℝ := δ * (L : ℝ) / C_star
    have hx_pos : 0 < x := by positivity
    have hx_lt_log : x < Real.log ((s : ℝ) + 1) := by
      dsimp [x]; rw [div_lt_iff₀ hCstar]; linarith
    have hexp_lt : Real.exp x < (s : ℝ) + 1 := by
      calc Real.exp x < Real.exp (Real.log ((s : ℝ) + 1)) := Real.exp_lt_exp.mpr hx_lt_log
        _ = (s : ℝ) + 1 := Real.exp_log (by positivity)
    have hquad : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
      have h := Real.sum_le_exp_of_nonneg hx_pos.le 3
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hs_gt_x : x < (s : ℝ) := by linarith [sq_nonneg x]
    have hs_gt_x2 : x ^ 2 / 2 < (s : ℝ) := by linarith
    -- Check `goodBaseScale A J L ≤ s` from the four bounds in `goodMarkLengthThreshold`.
    have hL1 : 128 * C_star ^ 2 / (c * δ ^ 2) < (L : ℝ) := by
      have h1 : Nat.ceil (128 * C_star ^ 2 / (c * δ ^ 2)) + 1 ≤ L :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hL
      have h2 : (Nat.ceil (128 * C_star ^ 2 / (c * δ ^ 2)) : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast h1
      linarith [Nat.le_ceil (128 * C_star ^ 2 / (c * δ ^ 2))]
    have hL2 : 2 * (scaleGap A : ℝ) * C_star / δ < (L : ℝ) := by
      have h1 : Nat.ceil (2 * (scaleGap A : ℝ) * C_star / δ) + 1 ≤ L :=
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL
      have h2 : (Nat.ceil (2 * (scaleGap A : ℝ) * C_star / δ) : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast h1
      linarith [Nat.le_ceil (2 * (scaleGap A : ℝ) * C_star / δ)]
    have hL3 : 2 * C_star / (c * δ) < (L : ℝ) := by
      have h1 : Nat.ceil (2 * C_star / (c * δ)) + 1 ≤ L :=
        ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hL
      have h2 : (Nat.ceil (2 * C_star / (c * δ)) : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast h1
      linarith [Nat.le_ceil (2 * C_star / (c * δ))]
    have hL4 : C_star * M_A / (δ * c) < (L : ℝ) := by
      have h1 : Nat.ceil (C_star * M_A / (δ * c)) + 1 ≤ L :=
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hL
      have h2 : (Nat.ceil (C_star * M_A / (δ * c)) : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast h1
      linarith [Nat.le_ceil (C_star * M_A / (δ * c))]
    have hs_ge_base : goodBaseScale A J L ≤ s := by
      unfold goodBaseScale
      refine max_le ?_ (max_le ?_ ?_)
      · apply Nat.ceil_le.mpr
        have hclog_le : scaleMin L ≤ 64 * L := by
          unfold scaleMin
          rw [Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)]
          exact Nat.lt_two_pow_self.le
        have hclog_R : (scaleMin L : ℝ) ≤ 64 * (L : ℝ) := by exact_mod_cast hclog_le
        have h1 : 64 * (L : ℝ) / c ≤ x ^ 2 / 2 := by
          have hL1' : 128 * C_star ^ 2 ≤ (L : ℝ) * (c * δ ^ 2) := (div_lt_iff₀ (by positivity)).mp hL1 |>.le
          have hx2 : x ^ 2 / 2 = δ ^ 2 * (L : ℝ) ^ 2 / (2 * C_star ^ 2) := by dsimp [x]; ring
          rw [hx2, div_le_div_iff₀ hc_pos (by positivity)]
          nlinarith [Nat.cast_nonneg (α := ℝ) L]
        have h2 : (scaleMin L : ℝ) / c ≤ 64 * (L : ℝ) / c := div_le_div_of_nonneg_right hclog_R hc_pos.le
        exact h2.trans (h1.trans hs_gt_x2.le)
      · have h1 : 2 * (scaleGap A : ℝ) < x := by
          have h2 := (div_lt_iff₀ hδ).mp hL2
          dsimp [x]; rw [lt_div_iff₀ hCstar]; linarith
        have h2 : ((2 * scaleGap A : ℕ) : ℝ) < (s : ℝ) := by push_cast; linarith
        exact_mod_cast h2.le
      · apply Nat.ceil_le.mpr
        have h1 : 2 / c < x := by
          have h2 := (div_lt_iff₀ (by positivity : 0 < c * δ)).mp hL3
          dsimp [x]; rw [div_lt_div_iff₀ hc_pos hCstar]; linarith
        exact h1.le.trans hs_gt_x.le
    -- Every `u ∈ Icc ⌈c * s⌉ (s / 2)` is strictly smaller than `s` and `≥ scaleMin L`,
    -- so by the induction hypothesis every empty `u` is active!
    have hs_gap : 2 * scaleGap A ≤ s :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hs_ge_base
    have hu₁_ge_smin : scaleMin L ≤ Nat.ceil (c * (s : ℝ)) := by
      have h1 : Nat.ceil ((scaleMin L : ℝ) / c) ≤ s := (le_max_left _ _).trans hs_ge_base
      have h2 : (scaleMin L : ℝ) / c ≤ (s : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
      have h3 : (scaleMin L : ℝ) ≤ c * (s : ℝ) := by
        have := (div_le_iff₀ hc_pos).mp h2; linarith
      exact Nat.le_ceil _ |> fun h4 => by exact_mod_cast h3.trans h4
    have hs_pos_nat : 0 < s := by
      have : 6 ≤ s := (six_le_scaleMin hL_pos).trans hs_min
      omega
    have hact : ∀ u ∈ Icc (Nat.ceil (c * (s : ℝ))) (s / 2),
        isEmptyScale P n A i u → u ∈ activeScales P n A L δ C_star i := by
      intro u hu hemp
      have hu_ge : scaleMin L ≤ u := hu₁_ge_smin.trans (mem_Icc.mp hu).1
      have hu_lt : u < s := by have := (mem_Icc.mp hu).2; omega
      have hu_n : i + 4 * A * 2 ^ u ≤ n := hemp.1
      have hu_le_n : u < n + 1 := by
        have h1 : u < 2 ^ u := Nat.lt_two_pow_self
        have h2 : 2 ^ u ≤ 4 * A * 2 ^ u := Nat.le_mul_of_pos_left _ (by omega)
        omega
      rw [mem_activeScales]
      exact ⟨mem_Ico.mpr ⟨hu_ge, hu_le_n⟩, hemp, ih u hu_lt hu_ge hu_n⟩
    -- Apply the non-empty scale lower bound and neighbor-count bound.
    have hne_card := nonempty_scales_card_ge_of_active hJ hi hs_ge_base hact
    let NE := nonemptyScales P n A s J i
    have hnb_ge := neighborCount_ge_of_nonempty_scales hL_pos hA2 hi_n hs_gap
      (U := NE)
      (fun u hu => hu₁_ge_smin.trans (mem_Icc.mp (mem_nonemptyScales.mp hu).1).1)
      (fun u hu => (mem_Icc.mp (mem_nonemptyScales.mp hu).1).2)
      (fun u hu => (mem_nonemptyScales.mp hu).2)
    -- Contradiction: `C_* log(s + 1) ≤ C_* s ≤ δ L (c / M_A) s ≤ δ L m_i(s)`.
    have hlog_le_s : Real.log ((s : ℝ) + 1) ≤ (s : ℝ) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (s : ℝ) + 1 by positivity)
      linarith
    have hL4' : C_star * M_A ≤ δ * (L : ℝ) * c := by
      have := (div_lt_iff₀ (by positivity : 0 < δ * c)).mp hL4
      linarith
    have hcontra : C_star * Real.log ((s : ℝ) + 1) ≤ δ * (L : ℝ) * (neighborCount P i s : ℝ) := by
      have hnb_low : c * (s : ℝ) / M_A ≤ (neighborCount P i s : ℝ) := by
        rw [div_le_iff₀ hMA_pos]
        have h1 : c * (s : ℝ) ≤ (NE.card : ℝ) := hne_card
        dsimp [M_A]
        linarith
      calc
        C_star * Real.log ((s : ℝ) + 1) ≤ C_star * (s : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_le_s hCstar.le
        _ = (C_star * M_A) * ((s : ℝ) / M_A) := by field_simp [hMA_pos.ne']
        _ ≤ (δ * (L : ℝ) * c) * ((s : ℝ) / M_A) :=
            mul_le_mul_of_nonneg_right hL4' (by positivity)
        _ = δ * (L : ℝ) * (c * (s : ℝ) / M_A) := by ring
        _ ≤ δ * (L : ℝ) * (neighborCount P i s : ℝ) :=
            mul_le_mul_of_nonneg_left hnb_low (by positivity)
    linarith

/-- Non-empty scale density for good marks above `goodBaseScale A J L`:
every good mark `i` and scale `s ≥ goodBaseScale A J L` with `i + 4 A 2^s ≤ n`
has at least `goodScaleRatio J * s` non-empty scales in `[⌈c_J s⌉, s / 2]`. -/
theorem goodMark_nonempty_scales_ge {P : Finset ℕ} {n A L : ℕ} {δ C_star J : ℝ}
    (hA2 : 2 ≤ A) (hδ : 0 < δ) (hCstar : 0 < C_star) (hJ : 0 ≤ J)
    (hL : goodMarkLengthThreshold A δ C_star J ≤ L)
    {i : ℕ} (hi : i ∈ goodMarks P n A L δ C_star J)
    {s : ℕ} (hs : goodBaseScale A J L ≤ s) (_hi_n : i + 4 * A * 2 ^ s ≤ n) :
    goodScaleRatio J * (s : ℝ) ≤ ((nonemptyScales P n A s J i).card : ℝ) := by
  have hc_pos : 0 < goodScaleRatio J := goodScaleRatio_pos J
  have hu₁_ge_smin : scaleMin L ≤ Nat.ceil (goodScaleRatio J * (s : ℝ)) := by
    have h1 : Nat.ceil ((scaleMin L : ℝ) / goodScaleRatio J) ≤ s := (le_max_left _ _).trans hs
    have h2 : (scaleMin L : ℝ) / goodScaleRatio J ≤ (s : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have h3 : (scaleMin L : ℝ) ≤ goodScaleRatio J * (s : ℝ) := by
      have := (div_le_iff₀ hc_pos).mp h2; linarith
    exact_mod_cast h3.trans (Nat.le_ceil _)
  refine nonempty_scales_card_ge_of_active hJ hi hs fun u hu hemp => ?_
  have hu_ge : scaleMin L ≤ u := hu₁_ge_smin.trans (mem_Icc.mp hu).1
  have hu_le_n : u < n + 1 := by
    have h1 : u < 2 ^ u := Nat.lt_two_pow_self
    have h2 : 2 ^ u ≤ 4 * A * 2 ^ u := Nat.le_mul_of_pos_left _ (by omega)
    have := hemp.1
    omega
  rw [mem_activeScales]
  exact ⟨mem_Ico.mpr ⟨hu_ge, hu_le_n⟩, hemp,
    goodMark_neighborCount_ge hA2 hδ hCstar hJ hL hi u hu_ge hemp.1⟩

/-! ### Part 3: Dyadic cell count bound via `FinitePacking.sum_card_dyadic_pairs_le` (Audit §2.1) -/

/-- Total number of occupied dyadic cells across levels `0 ≤ s ≤ H`. -/
def totalDyadicCells (H : ℕ) (G : Finset ℕ) : ℕ :=
  ∑ s ∈ range (H + 1), (G.image fun x => x / 2 ^ s).card

private theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h
  linarith

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  linarith

private theorem card_cells_in_interval_le_two {s u : ℕ} (hu : u ≤ s) (v : ℝ)
    (rep : ℕ → ℕ) (Q : Finset ℕ)
    (hrep : ∀ q ∈ Q, rep q / 2 ^ s = q)
    (hQ : ∀ q ∈ Q, v ≤ (rep q : ℝ) ∧ (rep q : ℝ) < v + (2 : ℝ) ^ u) :
    Q.card ≤ 2 := by
  by_cases hne : Q.Nonempty
  · let q₀ := Q.min' hne
    have hq₀ : q₀ ∈ Q := min'_mem Q hne
    have hsub : Q ⊆ Icc q₀ (q₀ + 1) := by
      intro q hq
      have hle : q₀ ≤ q := min'_le Q q hq
      refine mem_Icc.mpr ⟨hle, ?_⟩
      by_contra hgt
      push Not at hgt
      have hr₁ := hrep q₀ hq₀
      have hr₂ := hrep q hq
      have h1 := hQ q₀ hq₀
      have h2 := hQ q hq
      have hq₁_ub : rep q₀ < (q₀ + 1) * 2 ^ s := by
        have hlt := Nat.lt_div_mul_add (pow_pos (by norm_num : 0 < 2) s) (a := rep q₀)
        rw [hr₁] at hlt
        rw [add_mul, one_mul]
        omega
      have hq₂_lb : q * 2 ^ s ≤ rep q := by
        have hle' := Nat.div_mul_le_self (rep q) (2 ^ s)
        rwa [hr₂] at hle'
      have h2u_le : 2 ^ u ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hu
      have hgap_nat : rep q₀ + 2 ^ u < rep q := by
        have hq12 : (q₀ + 1) * 2 ^ s + 2 ^ s ≤ q * 2 ^ s := by
          have : (q₀ + 2) * 2 ^ s ≤ q * 2 ^ s := Nat.mul_le_mul_right _ (by omega)
          linarith
        omega
      have hgap_R : (rep q₀ : ℝ) + (2 : ℝ) ^ u < (rep q : ℝ) := by exact_mod_cast hgap_nat
      linarith
    exact (card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; omega

private theorem card_le_mul_of_fst_fibers {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : Finset (α × β)) (K : Finset α) (D : ℕ)
    (hK : ∀ p ∈ F, p.1 ∈ K)
    (hfib : ∀ k ∈ K, (F.filter fun p => p.1 = k).card ≤ D) :
    F.card ≤ D * K.card := by
  calc
    F.card = ∑ k ∈ K, (F.filter fun p => p.1 = k).card := by
      rw [← card_biUnion]
      · congr 1; ext p; simp only [mem_biUnion, mem_filter]
        exact ⟨fun hp => ⟨p.1, hK p hp, hp, rfl⟩, fun ⟨_, _, hp, _⟩ => hp⟩
      · intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro p h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    _ ≤ ∑ _k ∈ K, D := sum_le_sum hfib
    _ = K.card * D := by rw [sum_const, smul_eq_mul]
    _ = D * K.card := mul_comm _ _

private theorem card_doubling_scales_le {S H u : ℕ} {c : ℝ}
    (hc : 0 < c) (hS2 : (2 / c) ≤ (S : ℝ)) :
    let K_set := (range (H + 1)).filter fun k => S * 2 ^ k ≤ H
    (K_set.filter fun k => Nat.ceil (c * ((S * 2 ^ k : ℕ) : ℝ)) ≤ u ∧ u ≤ (S * 2 ^ k) / 2).card ≤
      Nat.clog 2 (Nat.ceil (1 / c) + 1) + 1 := by
  dsimp only
  let K_set := (range (H + 1)).filter fun k => S * 2 ^ k ≤ H
  let K_u := K_set.filter fun k => Nat.ceil (c * ((S * 2 ^ k : ℕ) : ℝ)) ≤ u ∧ u ≤ (S * 2 ^ k) / 2
  change K_u.card ≤ Nat.clog 2 (Nat.ceil (1 / c) + 1) + 1
  by_cases hne : K_u.Nonempty
  · let k₀ := K_u.min' hne
    have hk₀ : k₀ ∈ K_u := min'_mem K_u hne
    have hsub : K_u ⊆ Icc k₀ (k₀ + Nat.clog 2 (Nat.ceil (1 / c) + 1)) := by
      intro k hk
      have hle : k₀ ≤ k := min'_le K_u k hk
      refine mem_Icc.mpr ⟨hle, ?_⟩
      have h1 : 2 * u ≤ S * 2 ^ k₀ := by have := (mem_filter.mp hk₀).2.2; omega
      have h2 : c * ((S * 2 ^ k : ℕ) : ℝ) ≤ (u : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (mem_filter.mp hk).2.1)
      have hSk_ge : (2 / c) ≤ ((S * 2 ^ k : ℕ) : ℝ) := by
        have hS1 : S ≤ S * 2 ^ k := Nat.le_mul_of_pos_right S (pow_pos (by norm_num) _)
        exact hS2.trans (Nat.cast_le.mpr hS1)
      have huR_pos : (0 : ℝ) < (u : ℝ) := by
        have hcs : (2 : ℝ) ≤ c * ((S * 2 ^ k : ℕ) : ℝ) := by
          have := (div_le_iff₀ hc).mp hSk_ge; linarith
        linarith
      have hpow_R : ((2 ^ (k - k₀) : ℕ) : ℝ) ≤ 1 / c := by
        have hmul : ((S * 2 ^ k₀ : ℕ) : ℝ) * ((2 ^ (k - k₀) : ℕ) : ℝ) = ((S * 2 ^ k : ℕ) : ℝ) := by
          have hnat : S * 2 ^ k₀ * 2 ^ (k - k₀) = S * 2 ^ k := by
            rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hle]
          exact_mod_cast hnat
        have h1R : 2 * (u : ℝ) ≤ ((S * 2 ^ k₀ : ℕ) : ℝ) := by exact_mod_cast h1
        rw [le_div_iff₀ hc]
        have h3 : (2 * (u : ℝ)) * ((2 ^ (k - k₀) : ℕ) : ℝ) * c ≤ (u : ℝ) := by
          calc (2 * (u : ℝ)) * ((2 ^ (k - k₀) : ℕ) : ℝ) * c
            ≤ ((S * 2 ^ k₀ : ℕ) : ℝ) * ((2 ^ (k - k₀) : ℕ) : ℝ) * c :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1R (Nat.cast_nonneg _)) hc.le
            _ = c * ((S * 2 ^ k : ℕ) : ℝ) := by rw [hmul]; ring
            _ ≤ (u : ℝ) := h2
        nlinarith
      have hpow_nat : 2 ^ (k - k₀) ≤ Nat.ceil (1 / c) + 1 := by
        have hle_R : ((2 ^ (k - k₀) : ℕ) : ℝ) ≤ ((Nat.ceil (1 / c) + 1 : ℕ) : ℝ) := by
          rw [Nat.cast_add, Nat.cast_one]
          linarith [Nat.le_ceil (1 / c)]
        exact Nat.cast_le.mp hle_R
      have hclog : k - k₀ ≤ Nat.clog 2 (Nat.ceil (1 / c) + 1) := by
        have hle2 := hpow_nat.trans (Nat.le_pow_clog (by norm_num : 1 < 2) (Nat.ceil (1 / c) + 1))
        exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hle2
      omega
    exact (card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; omega

private theorem totalDyadicCells_le_small_add_doubling (G : Finset ℕ) (H S : ℕ) (hS_pos : 0 < S) :
    let K_set := (range (H + 1)).filter fun k => S * 2 ^ k ≤ H
    (totalDyadicCells H G : ℝ) ≤
      (S : ℝ) * (G.card : ℝ) +
      ∑ k ∈ K_set, ((S * 2 ^ k : ℕ) : ℝ) * ((G.image fun x => x / 2 ^ (S * 2 ^ k)).card : ℝ) := by
  dsimp only
  let K_set := (range (H + 1)).filter fun k => S * 2 ^ k ≤ H
  have hsmall_le :
      (∑ s ∈ (range (H + 1)).filter (· < S), ((G.image fun x => x / 2 ^ s).card : ℝ)) ≤
        (S : ℝ) * (G.card : ℝ) := by
    calc
      _ ≤ ∑ _s ∈ (range (H + 1)).filter (· < S), (G.card : ℝ) := by
        refine sum_le_sum fun s _ => ?_
        exact_mod_cast card_image_le
      _ = (((range (H + 1)).filter (· < S)).card : ℝ) * (G.card : ℝ) := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ (S : ℝ) * (G.card : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        have hsub : (range (H + 1)).filter (· < S) ⊆ range S := fun s hs =>
          mem_range.mpr (mem_filter.mp hs).2
        exact_mod_cast (card_le_card hsub).trans_eq (card_range S)
  have hcell_antitone : ∀ s₁ s₂ : ℕ, s₁ ≤ s₂ →
      (G.image fun x => x / 2 ^ s₂).card ≤ (G.image fun x => x / 2 ^ s₁).card := by
    intro s₁ s₂ hle
    have hcomp : (G.image fun x => x / 2 ^ s₂) =
        (G.image fun x => x / 2 ^ s₁).image fun q => q / 2 ^ (s₂ - s₁) := by
      rw [image_image]
      refine image_congr fun x _ => ?_
      dsimp only [Function.comp_apply]
      rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le hle]
    rw [hcomp]
    exact card_image_le
  have hlarge_le :
      (∑ s ∈ (range (H + 1)).filter (fun s => ¬ s < S), ((G.image fun x => x / 2 ^ s).card : ℝ)) ≤
        ∑ k ∈ K_set, ((S * 2 ^ k : ℕ) : ℝ) * ((G.image fun x => x / 2 ^ (S * 2 ^ k)).card : ℝ) := by
    have hcov : (range (H + 1)).filter (fun s => ¬ s < S) ⊆
        K_set.biUnion fun k => Ico (S * 2 ^ k) (2 * (S * 2 ^ k)) := by
      intro s hs
      have hsH : s ≤ H := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hs).1)
      have hsS : S ≤ s := not_lt.mp (mem_filter.mp hs).2
      let k := Nat.log 2 (s / S)
      have hsS_pos : 0 < s / S := Nat.div_pos hsS hS_pos
      have hpow_le : 2 ^ k ≤ s / S := Nat.pow_log_le_self 2 hsS_pos.ne'
      have hpow_gt : s / S < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (s / S)
      have hlo : S * 2 ^ k ≤ s := by
        calc S * 2 ^ k ≤ S * (s / S) := Nat.mul_le_mul_left S hpow_le
          _ ≤ s := Nat.mul_div_le s S
      have hhi : s < 2 * (S * 2 ^ k) := by
        have h1 : s / S + 1 ≤ 2 ^ (k + 1) := hpow_gt
        have h2 : s < S * (s / S + 1) := by
          have := Nat.lt_div_mul_add hS_pos (a := s)
          rw [mul_add, mul_one, mul_comm]; omega
        calc s < S * (s / S + 1) := h2
          _ ≤ S * 2 ^ (k + 1) := Nat.mul_le_mul_left S h1
          _ = 2 * (S * 2 ^ k) := by rw [pow_succ]; ring
      have hkH : k < H + 1 := by
        have : k < 2 ^ k := Nat.lt_two_pow_self
        have : 2 ^ k ≤ S * 2 ^ k := Nat.le_mul_of_pos_left _ hS_pos
        omega
      exact mem_biUnion.mpr ⟨k, mem_filter.mpr ⟨mem_range.mpr hkH, hlo.trans hsH⟩,
        mem_Ico.mpr ⟨hlo, hhi⟩⟩
    calc
      (∑ s ∈ (range (H + 1)).filter (fun s => ¬ s < S), ((G.image fun x => x / 2 ^ s).card : ℝ))
        ≤ ∑ s ∈ K_set.biUnion (fun k => Ico (S * 2 ^ k) (2 * (S * 2 ^ k))),
            ((G.image fun x => x / 2 ^ s).card : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => Nat.cast_nonneg _
      _ = ∑ k ∈ K_set, ∑ s ∈ Ico (S * 2 ^ k) (2 * (S * 2 ^ k)),
            ((G.image fun x => x / 2 ^ s).card : ℝ) := by
          refine sum_biUnion fun k₁ _ k₂ _ hne => ?_
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro s hs₁ hs₂
          have h1 := mem_Ico.mp hs₁
          have h2 := mem_Ico.mp hs₂
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hpow : 2 * (S * 2 ^ k₁) ≤ S * 2 ^ k₂ := by
              rw [show 2 * (S * 2 ^ k₁) = S * 2 ^ (k₁ + 1) by rw [pow_succ]; ring]
              exact Nat.mul_le_mul_left S (Nat.pow_le_pow_right (by norm_num) hlt)
            omega
          · have hpow : 2 * (S * 2 ^ k₂) ≤ S * 2 ^ k₁ := by
              rw [show 2 * (S * 2 ^ k₂) = S * 2 ^ (k₂ + 1) by rw [pow_succ]; ring]
              exact Nat.mul_le_mul_left S (Nat.pow_le_pow_right (by norm_num) hgt)
            omega
      _ ≤ ∑ k ∈ K_set, ((S * 2 ^ k : ℕ) : ℝ) * ((G.image fun x => x / 2 ^ (S * 2 ^ k)).card : ℝ) := by
          refine sum_le_sum fun k _ => ?_
          calc
            _ ≤ ∑ _s ∈ Ico (S * 2 ^ k) (2 * (S * 2 ^ k)),
                ((G.image fun x => x / 2 ^ (S * 2 ^ k)).card : ℝ) :=
              sum_le_sum fun s hs => by exact_mod_cast hcell_antitone _ _ (mem_Ico.mp hs).1
            _ = _ := by
              rw [sum_const, Nat.card_Ico, show 2 * (S * 2 ^ k) - S * 2 ^ k = S * 2 ^ k by omega,
                nsmul_eq_mul]
  have htotal_split : (totalDyadicCells H G : ℝ) =
      (∑ s ∈ (range (H + 1)).filter (· < S), ((G.image fun x => x / 2 ^ s).card : ℝ)) +
      (∑ s ∈ (range (H + 1)).filter (fun s => ¬ s < S), ((G.image fun x => x / 2 ^ s).card : ℝ)) := by
    unfold totalDyadicCells
    rw [Nat.cast_sum]
    exact (sum_filter_add_sum_filter_not (range (H + 1)) (· < S) _).symm
  linarith

private theorem sum_doubling_le_two_H (H S : ℕ) :
    ∑ k ∈ (range (H + 1)).filter (fun k => S * 2 ^ k ≤ H), ((S * 2 ^ k : ℕ) : ℝ) ≤ 2 * (H : ℝ) := by
  let K_set := (range (H + 1)).filter fun k => S * 2 ^ k ≤ H
  change ∑ k ∈ K_set, ((S * 2 ^ k : ℕ) : ℝ) ≤ 2 * (H : ℝ)
  by_cases hne : K_set.Nonempty
  · let kmax := K_set.max' hne
    have hkmax : kmax ∈ K_set := max'_mem K_set hne
    have hSkmax : S * 2 ^ kmax ≤ H := (mem_filter.mp hkmax).2
    have hsub : K_set ⊆ range (kmax + 1) := fun k hk =>
      mem_range.mpr (Nat.lt_succ_of_le (le_max' K_set k hk))
    have hgeom : ∑ k ∈ range (kmax + 1), 2 ^ k = 2 ^ (kmax + 1) - 1 := by
      induction kmax with
      | zero => simp
      | succ m ih =>
        rw [sum_range_succ, ih, pow_succ, pow_succ]
        have : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
        omega
    have hnat : ∑ k ∈ K_set, S * 2 ^ k ≤ 2 * H := by
      calc
        ∑ k ∈ K_set, S * 2 ^ k ≤ ∑ k ∈ range (kmax + 1), S * 2 ^ k :=
          sum_le_sum_of_subset hsub
        _ = S * ∑ k ∈ range (kmax + 1), 2 ^ k := (mul_sum ..).symm
        _ = S * (2 ^ (kmax + 1) - 1) := by rw [hgeom]
        _ ≤ S * (2 * 2 ^ kmax) := by rw [pow_succ]; exact Nat.mul_le_mul_left S (by omega)
        _ = 2 * (S * 2 ^ kmax) := by ring
        _ ≤ 2 * H := Nat.mul_le_mul_left 2 hSkmax
    exact_mod_cast hnat
  · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]; positivity

private theorem interior_cells_sum_le {A : ℕ} (hA2 : 2 ≤ A) {J : ℝ} (hJ : 0 ≤ J)
    {M_pack : ℕ}
    (hM_pack : ∀ (P : Finset ℝ) (I : ℕ → Finset (ℕ × ℕ)) (x y : ℕ → ℕ × ℕ → ℝ) (t₀ : ℤ) (n D : ℕ),
      (∀ j < n, ∀ i ∈ I j, x j i ∈ P ∧ y j i ∈ P) →
      (∀ j < n, ∀ i ∈ I j, (1 / 4 : ℝ) * (2 : ℝ) ^ (t₀ + (j : ℤ)) ≤ dist (x j i) (y j i) ∧
        dist (x j i) (y j i) ≤ (4 * (A : ℝ)) * (2 : ℝ) ^ (t₀ + (j : ℤ))) →
      (∀ j < n, ∀ v : ℝ, ((I j).filter (fun i => v ≤ x j i ∧
        x j i < v + (2 : ℝ) ^ (t₀ + (j : ℤ)))).card ≤ D) →
      (∑ j ∈ range n, (I j).card) ≤ M_pack * D * P.card)
    {n L : ℕ} {δ C_star : ℝ} (hδ : 0 < δ) (hCstar : 0 < C_star)
    (hL : goodMarkLengthThreshold A δ C_star J ≤ L)
    (P : Finset ℕ) :
    let c := goodScaleRatio J
    let K_J := Nat.clog 2 (Nat.ceil (1 / c) + 1) + 1
    let H := Nat.clog 2 (max 1 n)
    let G := goodMarks P n A L δ C_star J
    let S := max 1 (goodBaseScale A J L)
    let K_set := (range (H + 1)).filter fun k => S * 2 ^ k ≤ H
    letI := fun (s : ℕ) => Classical.decPred fun q => ∃ x ∈ G, x / 2 ^ s = q ∧ x + 4 * A * 2 ^ s ≤ n
    let IntCells (s : ℕ) := (G.image fun x => x / 2 ^ s).filter fun q =>
      ∃ x ∈ G, x / 2 ^ s = q ∧ x + 4 * A * 2 ^ s ≤ n
    (∑ k ∈ K_set, ((S * 2 ^ k : ℕ) : ℝ) * ((IntCells (S * 2 ^ k)).card : ℝ)) ≤
      (((M_pack * (2 * K_J) : ℕ) : ℝ) / c) * (P.card : ℝ) := by
  classical
  dsimp only
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) ((le_max_left 1 _).trans hL)
  let c := goodScaleRatio J
  have hcJ_pos : 0 < c := goodScaleRatio_pos J
  let K_J := Nat.clog 2 (Nat.ceil (1 / c) + 1) + 1
  let H := Nat.clog 2 (max 1 n)
  let G := goodMarks P n A L δ C_star J
  have hG_sub_P : G ⊆ P := goodMarks_subset P n A L δ C_star J
  let S := max 1 (goodBaseScale A J L)
  let K_set := (range (H + 1)).filter fun k => S * 2 ^ k ≤ H
  let IntCells (s : ℕ) := (G.image fun x => x / 2 ^ s).filter fun q =>
    ∃ x ∈ G, x / 2 ^ s = q ∧ x + 4 * A * 2 ^ s ≤ n
  let rep (s q : ℕ) : ℕ :=
    if h : ∃ x ∈ G, x / 2 ^ s = q ∧ x + 4 * A * 2 ^ s ≤ n then h.choose else 0
  have hrep_spec (s q : ℕ) (hq : q ∈ IntCells s) :
      rep s q ∈ G ∧ rep s q / 2 ^ s = q ∧ rep s q + 4 * A * 2 ^ s ≤ n := by
    have hex := (mem_filter.mp hq).2
    dsimp [rep]; rw [dif_pos hex]; exact hex.choose_spec
  let partner (x u : ℕ) : ℕ :=
    if h : ∃ y ∈ P, x + 2 ^ u / 4 ≤ y ∧ y ≤ x + 4 * A * 2 ^ u then h.choose else x
  let I_pack (u : ℕ) : Finset (ℕ × ℕ) :=
    (K_set.filter fun k => Nat.ceil (c * ((S * 2 ^ k : ℕ) : ℝ)) ≤ u ∧ u ≤ (S * 2 ^ k) / 2).biUnion
      fun k => ((IntCells (S * 2 ^ k)).filter fun q => ¬ isEmptyScale P n A (rep (S * 2 ^ k) q) u).image
        fun q => (k, q)
  let P_R : Finset ℝ := P.image (Nat.cast : ℕ → ℝ)
  let x_pack (_ : ℕ) (kq : ℕ × ℕ) : ℝ := (rep (S * 2 ^ kq.1) kq.2 : ℝ)
  let y_pack (u : ℕ) (kq : ℕ × ℕ) : ℝ := (partner (rep (S * 2 ^ kq.1) kq.2) u : ℝ)
  have hpair_mem (u : ℕ) (kq : ℕ × ℕ) (hkq : kq ∈ I_pack u) :
      kq.1 ∈ K_set ∧ Nat.ceil (c * ((S * 2 ^ kq.1 : ℕ) : ℝ)) ≤ u ∧ u ≤ (S * 2 ^ kq.1) / 2 ∧
      kq.2 ∈ IntCells (S * 2 ^ kq.1) ∧ ¬ isEmptyScale P n A (rep (S * 2 ^ kq.1) kq.2) u := by
    obtain ⟨k, hk, hq'⟩ := mem_biUnion.mp hkq
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hq'
    exact ⟨(mem_filter.mp hk).1, (mem_filter.mp hk).2.1, (mem_filter.mp hk).2.2,
      (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩
  have hpartner_spec (u : ℕ) (kq : ℕ × ℕ) (hkq : kq ∈ I_pack u) :
      let x := rep (S * 2 ^ kq.1) kq.2
      partner x u ∈ P ∧ x + 2 ^ u / 4 ≤ partner x u ∧ partner x u ≤ x + 4 * A * 2 ^ u := by
    dsimp only
    obtain ⟨_, _, hu_le, hqInt, hne⟩ := hpair_mem u kq hkq
    have hr := hrep_spec (S * 2 ^ kq.1) kq.2 hqInt
    have hle_n : rep (S * 2 ^ kq.1) kq.2 + 4 * A * 2 ^ u ≤ n := by
      have hpow : 2 ^ u ≤ 2 ^ (S * 2 ^ kq.1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have := Nat.mul_le_mul_left (4 * A) hpow
      omega
    have hex : ∃ y ∈ P, rep (S * 2 ^ kq.1) kq.2 + 2 ^ u / 4 ≤ y ∧
        y ≤ rep (S * 2 ^ kq.1) kq.2 + 4 * A * 2 ^ u := by
      unfold isEmptyScale at hne; push Not at hne; exact hne hle_n
    dsimp [partner]; rw [dif_pos hex]; exact hex.choose_spec
  have hpack_bound : (∑ u ∈ range (H + 1), (I_pack u).card) ≤ M_pack * (2 * K_J) * P_R.card := by
    refine hM_pack P_R I_pack x_pack y_pack 0 (H + 1) (2 * K_J) ?_ ?_ ?_
    · intro u _ kq hkq
      obtain ⟨_, _, _, hqInt, _⟩ := hpair_mem u kq hkq
      have hxP := hG_sub_P (hrep_spec _ _ hqInt).1
      have hyP := (hpartner_spec u kq hkq).1
      exact ⟨mem_image_of_mem _ hxP, mem_image_of_mem _ hyP⟩
    · intro u _ kq hkq
      obtain ⟨_, hu_lo, _, _, _⟩ := hpair_mem u kq hkq
      have hp := hpartner_spec u kq hkq
      have hS_base : goodBaseScale A J L ≤ S * 2 ^ kq.1 :=
        (le_max_right 1 _).trans (Nat.le_mul_of_pos_right S (pow_pos (by norm_num) _))
      have hu_smin : scaleMin L ≤ u := by
        have h1 : Nat.ceil ((scaleMin L : ℝ) / c) ≤ S * 2 ^ kq.1 := (le_max_left _ _).trans hS_base
        have h2 : (scaleMin L : ℝ) / c ≤ ((S * 2 ^ kq.1 : ℕ) : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
        have h3 : (scaleMin L : ℝ) ≤ c * ((S * 2 ^ kq.1 : ℕ) : ℝ) := by
          have := (div_le_iff₀ hcJ_pos).mp h2; linarith
        exact (by exact_mod_cast h3.trans (Nat.le_ceil _) : scaleMin L ≤ Nat.ceil (c * ((S * 2 ^ kq.1 : ℕ) : ℝ))).trans hu_lo
      have hu6 : 6 ≤ u := (six_le_scaleMin hL_pos).trans hu_smin
      have h4div : 4 * (2 ^ u / 4) = 2 ^ u := by
        have : 2 ^ 2 ∣ 2 ^ u := Nat.pow_dvd_pow 2 (by omega)
        exact Nat.mul_div_cancel' (by simpa using this)
      have hle_xy : rep (S * 2 ^ kq.1) kq.2 ≤ partner (rep (S * 2 ^ kq.1) kq.2) u := by omega
      have hdist_eq : dist (x_pack u kq) (y_pack u kq) =
          (partner (rep (S * 2 ^ kq.1) kq.2) u : ℝ) - (rep (S * 2 ^ kq.1) kq.2 : ℝ) := by
        rw [Real.dist_eq]
        dsimp only [x_pack, y_pack]
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle_xy))]
      rw [hdist_eq, zero_add, zpow_natCast]
      have hlo_R : ((2 ^ u / 4 : ℕ) : ℝ) = (1 / 4 : ℝ) * (2 : ℝ) ^ u := by
        have h1 : (4 : ℝ) * ((2 ^ u / 4 : ℕ) : ℝ) = (2 : ℝ) ^ u := by exact_mod_cast h4div
        linarith
      constructor
      · have h1 : ((rep (S * 2 ^ kq.1) kq.2 : ℝ) + ((2 ^ u / 4 : ℕ) : ℝ)) ≤
            (partner (rep (S * 2 ^ kq.1) kq.2) u : ℝ) := by exact_mod_cast hp.2.1
        linarith
      · have h1 : (partner (rep (S * 2 ^ kq.1) kq.2) u : ℝ) ≤
            (rep (S * 2 ^ kq.1) kq.2 : ℝ) + 4 * (A : ℝ) * (2 : ℝ) ^ u := by exact_mod_cast hp.2.2
        linarith
    · intro u _ v
      rw [zero_add, zpow_natCast]
      let K_u := K_set.filter fun k => Nat.ceil (c * ((S * 2 ^ k : ℕ) : ℝ)) ≤ u ∧ u ≤ (S * 2 ^ k) / 2
      have hS2 : (2 / c : ℝ) ≤ (S : ℝ) := by
        have h1 : Nat.ceil (2 / c) ≤ S :=
          ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right 1 _)
        exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
      have hKu_card : K_u.card ≤ K_J := card_doubling_scales_le hcJ_pos hS2
      set F_all := (I_pack u).filter fun kq => v ≤ x_pack u kq ∧ x_pack u kq < v + (2 : ℝ) ^ u
      have hfib_le2 (k : ℕ) (hk : k ∈ K_u) : (F_all.filter fun kq => kq.1 = k).card ≤ 2 := by
        set Qk := (F_all.filter fun kq => kq.1 = k).image Prod.snd
        have hcard_eq : (F_all.filter fun kq => kq.1 = k).card = Qk.card := by
          symm
          refine card_image_of_injOn fun a ha b hb hab => ?_
          exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hab
        rw [hcard_eq]
        have hu_le_s : u ≤ S * 2 ^ k := by have := (mem_filter.mp hk).2.2; omega
        refine card_cells_in_interval_le_two hu_le_s v (rep (S * 2 ^ k)) Qk ?_ ?_
        · intro q hq
          obtain ⟨⟨k₁, q₁⟩, h1, hq1⟩ := mem_image.mp hq
          dsimp only at hq1; subst hq1
          have hk1 : k₁ = k := (mem_filter.mp h1).2
          subst hk1
          have h1_int := (hpair_mem u (k₁, q₁) (mem_filter.mp (mem_filter.mp h1).1).1).2.2.2.1
          exact (hrep_spec (S * 2 ^ k₁) q₁ h1_int).2.1
        · intro q hq
          obtain ⟨⟨k₁, q₁⟩, h1, hq1⟩ := mem_image.mp hq
          dsimp only at hq1; subst hq1
          have hk1 : k₁ = k := (mem_filter.mp h1).2
          subst hk1
          exact (mem_filter.mp (mem_filter.mp h1).1).2
      have hmaps_Ku : ∀ kq ∈ F_all, kq.1 ∈ K_u := fun kq hkq => by
        have h := hpair_mem u kq (mem_filter.mp hkq).1
        exact mem_filter.mpr ⟨h.1, h.2.1, h.2.2.1⟩
      have hF_le : F_all.card ≤ 2 * K_J :=
        (card_le_mul_of_fst_fibers F_all K_u 2 hmaps_Ku hfib_le2).trans (Nat.mul_le_mul_left 2 hKu_card)
      convert hF_le using 2
  have hpack_lower :
      c * ∑ k ∈ K_set, ((S * 2 ^ k : ℕ) : ℝ) * ((IntCells (S * 2 ^ k)).card : ℝ) ≤
        ((∑ u ∈ range (H + 1), (I_pack u).card : ℕ) : ℝ) := by
    have hcount_eq :
        (∑ u ∈ range (H + 1), (I_pack u).card) =
          ∑ k ∈ K_set, ∑ q ∈ IntCells (S * 2 ^ k),
            ((Icc (Nat.ceil (c * ((S * 2 ^ k : ℕ) : ℝ))) ((S * 2 ^ k) / 2)).filter
              fun u => ¬ isEmptyScale P n A (rep (S * 2 ^ k) q) u).card := by
      have hcard_u' (u : ℕ) :
          (I_pack u).card =
            ∑ k ∈ K_set, ∑ q ∈ IntCells (S * 2 ^ k),
              if Nat.ceil (c * ((S * 2 ^ k : ℕ) : ℝ)) ≤ u ∧ u ≤ (S * 2 ^ k) / 2 ∧
                ¬ isEmptyScale P n A (rep (S * 2 ^ k) q) u then 1 else 0 := by
        dsimp only [I_pack]
        rw [card_biUnion]
        · rw [sum_filter]
          refine sum_congr rfl fun k _ => ?_
          by_cases hk : Nat.ceil (c * ((S * 2 ^ k : ℕ) : ℝ)) ≤ u ∧ u ≤ (S * 2 ^ k) / 2
          · rw [if_pos hk, card_image_of_injOn (fun q₁ _ q₂ _ h => (Prod.mk.inj h).2), card_filter]
            refine sum_congr rfl fun q _ => ?_
            by_cases hne : ¬ isEmptyScale P n A (rep (S * 2 ^ k) q) u
            · rw [if_pos hne, if_pos ⟨hk.1, hk.2, hne⟩]
            · rw [if_neg hne, if_neg fun h => hne h.2.2]
          · rw [if_neg hk]
            symm
            exact sum_eq_zero fun q _ => if_neg fun h => hk ⟨h.1, h.2.1⟩
        · intro k₁ _ k₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro kq h1 h2
          obtain ⟨_, _, rfl⟩ := mem_image.mp h1
          obtain ⟨_, _, h2'⟩ := mem_image.mp h2
          exact hne (congrArg Prod.fst h2').symm
      rw [sum_congr rfl fun u _ => hcard_u' u, sum_comm]
      refine sum_congr rfl fun k hk => ?_
      rw [sum_comm]
      refine sum_congr rfl fun q _ => ?_
      have hsub : Icc (Nat.ceil (c * ((S * 2 ^ k : ℕ) : ℝ))) ((S * 2 ^ k) / 2) ⊆ range (H + 1) := by
        intro u hu
        have hkH : S * 2 ^ k ≤ H := (mem_filter.mp hk).2
        have := (mem_Icc.mp hu).2
        exact mem_range.mpr (by omega)
      rw [card_filter, ← sum_subset hsub]
      · refine sum_congr rfl fun u hu => ?_
        have h1 := mem_Icc.mp hu
        by_cases hne : ¬ isEmptyScale P n A (rep (S * 2 ^ k) q) u
        · rw [if_pos ⟨h1.1, h1.2, hne⟩, if_pos hne]
        · rw [if_neg fun h => hne h.2.2, if_neg hne]
      · intro u _ hu
        rw [mem_Icc] at hu
        exact if_neg fun h => hu ⟨h.1, h.2.1⟩
    rw [hcount_eq, Nat.cast_sum, mul_sum]
    refine sum_le_sum fun k _ => ?_
    rw [Nat.cast_sum]
    calc
      c * (((S * 2 ^ k : ℕ) : ℝ) * ((IntCells (S * 2 ^ k)).card : ℝ))
        = ∑ _q ∈ IntCells (S * 2 ^ k), c * ((S * 2 ^ k : ℕ) : ℝ) := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ q ∈ IntCells (S * 2 ^ k),
            (((Icc (Nat.ceil (c * ((S * 2 ^ k : ℕ) : ℝ))) ((S * 2 ^ k) / 2)).filter
              fun u => ¬ isEmptyScale P n A (rep (S * 2 ^ k) q) u).card : ℝ) := by
          refine sum_le_sum fun q hq => ?_
          have hr := hrep_spec (S * 2 ^ k) q hq
          have hS_base : goodBaseScale A J L ≤ S * 2 ^ k :=
            (le_max_right 1 _).trans (Nat.le_mul_of_pos_right S (pow_pos (by norm_num) _))
          have hne_ge := goodMark_nonempty_scales_ge hA2 hδ hCstar hJ hL hr.1 hS_base hr.2.2
          have heq_ne : ((Icc (Nat.ceil (c * ((S * 2 ^ k : ℕ) : ℝ))) ((S * 2 ^ k) / 2)).filter
              fun u => ¬ isEmptyScale P n A (rep (S * 2 ^ k) q) u) =
              nonemptyScales P n A (S * 2 ^ k) J (rep (S * 2 ^ k) q) := by
            ext u; simp only [mem_nonemptyScales, mem_filter, c]
          rw [heq_ne]
          exact hne_ge
  have hPR_card : P_R.card = P.card :=
    card_image_of_injOn fun _ _ _ _ h => Nat.cast_injective h
  have hpack_R : ((∑ u ∈ range (H + 1), (I_pack u).card : ℕ) : ℝ) ≤
      ((M_pack * (2 * K_J) : ℕ) : ℝ) * (P.card : ℝ) := by
    rw [← hPR_card]; exact_mod_cast hpack_bound
  have h1 := hpack_lower.trans hpack_R
  have hgoal : (∑ k ∈ K_set, ((S * 2 ^ k : ℕ) : ℝ) * ((IntCells (S * 2 ^ k)).card : ℝ)) ≤
      (((M_pack * (2 * K_J) : ℕ) : ℝ) / c) * (P.card : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hcJ_pos]
    linarith
  refine le_trans (le_of_eq ?_) hgoal
  refine sum_congr rfl fun k _ => ?_
  congr 3
  ext q
  simp only [IntCells, G, S, mem_filter]

/-- Audit §2.1 bound on total occupied dyadic cells of `goodMarks` using
`FinitePacking.sum_card_dyadic_pairs_le`. -/
theorem totalDyadicCells_goodMarks_le {A : ℕ} (hA2 : 2 ≤ A) {J : ℝ} (hJ : 0 ≤ J) :
    ∃ C_cell : ℝ, 0 < C_cell ∧
    ∀ {n L : ℕ} {δ C_star : ℝ}, 0 < δ → 0 < C_star →
      goodMarkLengthThreshold A δ C_star J ≤ L →
      ∀ (P : Finset ℕ), (∀ x ∈ P, x < n) →
        let H := Nat.clog 2 (max 1 n)
        let G := goodMarks P n A L δ C_star J
        (totalDyadicCells H G : ℝ) ≤
          C_cell * ((P.card : ℝ) * Real.log ((L : ℝ) + 2) + Real.log ((n : ℝ) + 2)) := by
  classical
  -- Obtain the universal dyadic packing constant `M_pack` for `c = 1/4`, `C = 4 A`.
  have hc_pos : (0 : ℝ) < 1 / 4 := by norm_num
  have hcC : (1 / 4 : ℝ) ≤ 4 * (A : ℝ) := by
    have : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2
    linarith
  obtain ⟨M_pack, hM_pack⟩ := FinitePacking.sum_card_dyadic_pairs_le (ι := ℕ × ℕ) hc_pos hcC
  let c := goodScaleRatio J
  have hcJ_pos : 0 < c := goodScaleRatio_pos J
  have hcJ_le : c ≤ 1 / 4 := goodScaleRatio_le_quarter hJ
  let K_J : ℕ := Nat.clog 2 (Nat.ceil (1 / c) + 1) + 1
  -- Constant `C_base` bounding `max 1 (goodBaseScale A J L) ≤ C_base * log(L + 2)`.
  let C_base : ℝ := (28 / c) + 4 * (scaleGap A : ℝ) + (4 / c) + 8
  let C_int : ℝ := ((M_pack * (2 * K_J) : ℕ) : ℝ) / c
  let C_bdry : ℝ := (4 * (A : ℝ) + 2) * 8
  let C_cell : ℝ := max (C_base + 2 * C_int) C_bdry + 1
  have hCcell_pos : 0 < C_cell := by
    have : 0 ≤ max (C_base + 2 * C_int) C_bdry := le_trans (by positivity) (le_max_right _ _)
    linarith
  refine ⟨C_cell, hCcell_pos, fun {n L δ C_star} hδ hCstar hL P hPn => ?_⟩
  dsimp only
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) ((le_max_left 1 _).trans hL)
  let H := Nat.clog 2 (max 1 n)
  let G := goodMarks P n A L δ C_star J
  have hG_sub_P : G ⊆ P := goodMarks_subset P n A L δ C_star J
  let S := max 1 (goodBaseScale A J L)
  have hS_pos : 0 < S := lt_of_lt_of_le Nat.one_pos (le_max_left 1 _)
  -- Step 1: Bound `S ≤ C_base * Real.log (L + 2)`.
  have hlogL_ge : (1 / 2 : ℝ) ≤ Real.log ((L : ℝ) + 2) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) L]))
  have hsmin_le : (scaleMin L : ℝ) ≤ 28 * Real.log ((L : ℝ) + 2) := by
    have h64L : 1 < 64 * L := by omega
    have hsm1 : 1 ≤ scaleMin L := by
      have := six_le_scaleMin hL_pos; omega
    have hpow_lt : 2 ^ (scaleMin L - 1) < 64 * L :=
      Nat.pow_pred_clog_lt_self (by norm_num) h64L
    have hlog_pow : ((scaleMin L - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (64 * (L : ℝ)) := by
      have h1 : ((2 ^ (scaleMin L - 1) : ℕ) : ℝ) ≤ 64 * (L : ℝ) := by exact_mod_cast hpow_lt.le
      have h2 := Real.log_le_log (by positivity) h1
      rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h2
    have hlog64 : Real.log 64 ≤ 6 := by
      have h64 : (64 : ℝ) = 2 ^ 6 := by norm_num
      rw [h64, Real.log_pow]
      push_cast
      linarith [log_two_le_one]
    have hlog64L : Real.log (64 * (L : ℝ)) ≤ 6 + Real.log ((L : ℝ) + 2) := by
      rw [Real.log_mul (by norm_num) (Nat.cast_pos.mpr hL_pos).ne']
      have hL_le : Real.log (L : ℝ) ≤ Real.log ((L : ℝ) + 2) :=
        Real.log_le_log (Nat.cast_pos.mpr hL_pos) (by linarith)
      linarith
    have hcast : ((scaleMin L - 1 : ℕ) : ℝ) = (scaleMin L : ℝ) - 1 := by
      rw [Nat.cast_sub hsm1]; simp
    rw [hcast] at hlog_pow
    have hsm_ge1 : (1 : ℝ) ≤ (scaleMin L : ℝ) := by exact_mod_cast hsm1
    nlinarith [half_le_log_two]
  have hS_le : (S : ℝ) ≤ C_base * Real.log ((L : ℝ) + 2) := by
    have h1 : (Nat.ceil ((scaleMin L : ℝ) / c) : ℝ) ≤ (28 / c) * Real.log ((L : ℝ) + 2) + 1 := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ (scaleMin L : ℝ) / c by positivity)).le
      have hdiv : (scaleMin L : ℝ) / c ≤ 28 * Real.log ((L : ℝ) + 2) / c :=
        div_le_div_of_nonneg_right hsmin_le hcJ_pos.le
      linarith [show 28 * Real.log ((L : ℝ) + 2) / c = (28 / c) * Real.log ((L : ℝ) + 2) by ring]
    have h2 : (Nat.ceil (2 / c) : ℝ) ≤ (2 / c) + 1 :=
      (Nat.ceil_lt_add_one (show 0 ≤ 2 / c by positivity)).le
    have hbase : (goodBaseScale A J L : ℝ) ≤ C_base * Real.log ((L : ℝ) + 2) := by
      have hd28 : 0 ≤ 28 / c := div_nonneg (by norm_num) hcJ_pos.le
      have hd4 : 0 ≤ 4 / c := div_nonneg (by norm_num) hcJ_pos.le
      unfold goodBaseScale
      simp only [Nat.cast_max, Nat.cast_mul, Nat.cast_ofNat]
      refine max_le ?_ (max_le ?_ ?_)
      · dsimp [C_base, c] at h1 hd28 hd4 ⊢; nlinarith
      · dsimp [C_base, c] at hd28 hd4 ⊢; nlinarith
      · dsimp [C_base, c] at h2 hd28 hd4 ⊢
        have hhalf : 2 / goodScaleRatio J = (1 / 2) * (4 / goodScaleRatio J) := by ring
        nlinarith
    have hd28 : 0 ≤ 28 / c := div_nonneg (by norm_num) hcJ_pos.le
    have hd4 : 0 ≤ 4 / c := div_nonneg (by norm_num) hcJ_pos.le
    dsimp [S]
    simp only [Nat.cast_max, Nat.cast_one]
    exact max_le (by dsimp [C_base]; nlinarith) hbase
  -- Step 2: Bound `H ≤ 4 * Real.log (n + 2)`.
  have hH_le : (H : ℝ) ≤ 4 * Real.log ((n : ℝ) + 2) := by
    by_cases hn1 : max 1 n ≤ 1
    · have hH0 : H = 0 := by
        dsimp [H]
        have : max 1 n = 1 := le_antisymm hn1 (le_max_left 1 n)
        rw [this]; exact Nat.clog_one_right 2
      rw [hH0, Nat.cast_zero]
      exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    · push Not at hn1
      have hH1 : 1 ≤ H := by
        dsimp [H]
        have : 1 < max 1 n := hn1
        exact Nat.clog_pos (by norm_num) this
      have hpow_lt : 2 ^ (H - 1) < max 1 n := Nat.pow_pred_clog_lt_self (by norm_num) hn1
      have hmax_le : ((max 1 n : ℕ) : ℝ) ≤ (n : ℝ) + 2 := by
        simp only [Nat.cast_max, Nat.cast_one]
        exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
      have hlog_pow : ((H - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log ((n : ℝ) + 2) := by
        have h1 : ((2 ^ (H - 1) : ℕ) : ℝ) ≤ (n : ℝ) + 2 :=
          (Nat.cast_le.mpr hpow_lt.le).trans hmax_le
        have h2 := Real.log_le_log (by positivity) h1
        rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h2
      have hlogn : (1 / 2 : ℝ) ≤ Real.log ((n : ℝ) + 2) :=
        half_le_log_two.trans (Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      have hcast : ((H - 1 : ℕ) : ℝ) = (H : ℝ) - 1 := by rw [Nat.cast_sub hH1]; simp
      rw [hcast] at hlog_pow
      have hH_ge1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
      nlinarith [half_le_log_two]
  -- Step 3: Split `totalDyadicCells H G` into `s < S` and doubling blocks `s_k = S * 2^k ≤ H`.
  let K_set := (range (H + 1)).filter fun k => S * 2 ^ k ≤ H
  have hsplit_doub := totalDyadicCells_le_small_add_doubling G H S hS_pos
  have hGcard_le_P : (G.card : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast card_le_card hG_sub_P
  -- Step 4: At each block `k ∈ K_set`, split occupied cells at scale `s_k = S * 2^k` into
  -- interior cells (having a good mark `x` with `x + 4 A 2^{s_k} ≤ n`) and right-boundary cells.
  let Cells (s : ℕ) : Finset ℕ := G.image fun x => x / 2 ^ s
  let IntCells (s : ℕ) : Finset ℕ :=
    (Cells s).filter fun q => ∃ x ∈ G, x / 2 ^ s = q ∧ x + 4 * A * 2 ^ s ≤ n
  let BdryCells (s : ℕ) : Finset ℕ :=
    (Cells s).filter fun q => ¬ ∃ x ∈ G, x / 2 ^ s = q ∧ x + 4 * A * 2 ^ s ≤ n
  have hcell_split (s : ℕ) : ((Cells s).card : ℝ) = ((IntCells s).card : ℝ) + ((BdryCells s).card : ℝ) := by
    have hnat : (IntCells s).card + (BdryCells s).card = (Cells s).card :=
      Finset.card_filter_add_card_filter_not _
    exact_mod_cast hnat.symm
  -- Right-boundary cells per scale: at most `4 A + 2`.
  have hbdry_card (s : ℕ) : (BdryCells s).card ≤ 4 * A + 2 := by
    have hsub : BdryCells s ⊆ Icc (n / 2 ^ s - (4 * A + 1)) (n / 2 ^ s) := by
      intro q hq
      have hqC := (mem_filter.mp hq).1
      have hqnot := (mem_filter.mp hq).2
      obtain ⟨x, hxG, hxdiv⟩ := mem_image.mp hqC
      have hxn : x < n := hPn x (hG_sub_P hxG)
      have hq_le : q ≤ n / 2 ^ s := by
        rw [← hxdiv]; exact Nat.div_le_div_right hxn.le
      have hx_gt : n < x + 4 * A * 2 ^ s := by
        by_contra hle; push Not at hle
        exact hqnot ⟨x, hxG, hxdiv, hle⟩
      have hx_lt_q : x < (q + 1) * 2 ^ s := by
        rw [← hxdiv]
        have := Nat.lt_div_mul_add (pow_pos (by norm_num : 0 < 2) s) (a := x)
        rw [add_mul, one_mul]; omega
      have hn_lt : n < (q + 4 * A + 1) * 2 ^ s := by
        have : (q + 4 * A + 1) * 2 ^ s = (q + 1) * 2 ^ s + 4 * A * 2 ^ s := by ring
        omega
      have hdiv_lt : n / 2 ^ s < q + 4 * A + 1 :=
        (Nat.div_lt_iff_lt_mul (pow_pos (by norm_num) s)).mpr hn_lt
      exact mem_Icc.mpr ⟨by omega, hq_le⟩
    exact (card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  have hbdry_sum :
      (∑ k ∈ K_set, ((S * 2 ^ k : ℕ) : ℝ) * ((BdryCells (S * 2 ^ k)).card : ℝ)) ≤
        C_bdry * Real.log ((n : ℝ) + 2) := by
    calc
      _ ≤ ∑ k ∈ K_set, ((S * 2 ^ k : ℕ) : ℝ) * (4 * (A : ℝ) + 2) :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (by exact_mod_cast hbdry_card _) (Nat.cast_nonneg _)
      _ = (4 * (A : ℝ) + 2) * ∑ k ∈ K_set, ((S * 2 ^ k : ℕ) : ℝ) := by rw [← sum_mul, mul_comm]
      _ ≤ (4 * (A : ℝ) + 2) * (2 * (H : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_doubling_le_two_H H S) (by positivity)
      _ ≤ (4 * (A : ℝ) + 2) * (2 * (4 * Real.log ((n : ℝ) + 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH_le (by norm_num)) (by positivity)
      _ = C_bdry * Real.log ((n : ℝ) + 2) := by dsimp [C_bdry]; ring
  -- Step 5: Interior cells via `interior_cells_sum_le` (which applies `FinitePacking.sum_card_dyadic_pairs_le`).
  have hint_sum :
      (∑ k ∈ K_set, ((S * 2 ^ k : ℕ) : ℝ) * ((IntCells (S * 2 ^ k)).card : ℝ)) ≤
        C_int * (P.card : ℝ) := by
    have h := interior_cells_sum_le (n := n) hA2 hJ hM_pack hδ hCstar hL P
    refine le_trans (le_of_eq ?_) h
    refine sum_congr rfl fun k _ => ?_
    congr 3
    ext q
    simp only [IntCells, Cells, G, S, mem_filter]
  -- Step 6: Combine all parts!
  have hlarge_split :
      (∑ k ∈ K_set, ((S * 2 ^ k : ℕ) : ℝ) * ((Cells (S * 2 ^ k)).card : ℝ)) =
        (∑ k ∈ K_set, ((S * 2 ^ k : ℕ) : ℝ) * ((IntCells (S * 2 ^ k)).card : ℝ)) +
        (∑ k ∈ K_set, ((S * 2 ^ k : ℕ) : ℝ) * ((BdryCells (S * 2 ^ k)).card : ℝ)) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun k _ => by rw [hcell_split, mul_add]
  have hmain : (totalDyadicCells H G : ℝ) ≤
      (C_base + 2 * C_int) * ((P.card : ℝ) * Real.log ((L : ℝ) + 2)) + C_bdry * Real.log ((n : ℝ) + 2) := by
    have hSG : (S : ℝ) * (G.card : ℝ) ≤ (S : ℝ) * (P.card : ℝ) :=
      mul_le_mul_of_nonneg_left hGcard_le_P (Nat.cast_nonneg S)
    have h1 : (S : ℝ) * (P.card : ℝ) ≤ C_base * ((P.card : ℝ) * Real.log ((L : ℝ) + 2)) := by
      have := mul_le_mul_of_nonneg_right hS_le (Nat.cast_nonneg P.card)
      linarith
    have h2 : C_int * (P.card : ℝ) ≤ 2 * C_int * ((P.card : ℝ) * Real.log ((L : ℝ) + 2)) := by
      have hP : (P.card : ℝ) ≤ 2 * ((P.card : ℝ) * Real.log ((L : ℝ) + 2)) := by nlinarith [Nat.cast_nonneg (α := ℝ) P.card]
      have := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ C_int)
      linarith
    dsimp only [K_set, Cells] at hsplit_doub hlarge_split hint_sum hbdry_sum
    linarith [hsplit_doub, hSG, hlarge_split, hint_sum, hbdry_sum]
  have hlogn_nn : 0 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hPlogL_nn : 0 ≤ (P.card : ℝ) * Real.log ((L : ℝ) + 2) :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hC1 : C_base + 2 * C_int ≤ C_cell := (le_max_left _ _).trans (by linarith)
  have hC2 : C_bdry ≤ C_cell := (le_max_right _ _).trans (by linarith)
  nlinarith

/-! ### Part 4: Self-delimiting binary prefix code, Kraft's inequality, and Eq (45) -/

/-- Preorder binary-tree encoding of the nonempty intersection `G ∩ [base, base + 2^h)`. -/
def encodeTreeNonempty : ℕ → ℕ → Finset ℕ → List Bool
  | 0, _, _ => []
  | h + 1, base, G =>
      let bL := decide ((G.filter fun x => base ≤ x ∧ x < base + 2 ^ h).Nonempty)
      let bR := decide ((G.filter fun x => base + 2 ^ h ≤ x ∧ x < base + 2 ^ (h + 1)).Nonempty)
      bL :: bR ::
        ((if bL then encodeTreeNonempty h base G else []) ++
         (if bR then encodeTreeNonempty h (base + 2 ^ h) G else []))

/-- Self-delimiting binary encoding of any subset `G ⊆ range (2^H)`. -/
def encodeSet (H : ℕ) (G : Finset ℕ) : List Bool :=
  if G.Nonempty then true :: encodeTreeNonempty H 0 G else [false]

theorem encodeTreeNonempty_selfDelimiting :
    ∀ (h base : ℕ) (G₁ G₂ : Finset ℕ) (s₁ s₂ : List Bool),
      (G₁.filter fun x => base ≤ x ∧ x < base + 2 ^ h).Nonempty →
      (G₂.filter fun x => base ≤ x ∧ x < base + 2 ^ h).Nonempty →
      encodeTreeNonempty h base G₁ ++ s₁ = encodeTreeNonempty h base G₂ ++ s₂ →
      (G₁.filter fun x => base ≤ x ∧ x < base + 2 ^ h) =
        (G₂.filter fun x => base ≤ x ∧ x < base + 2 ^ h) ∧ s₁ = s₂
  | 0, base, G₁, G₂, s₁, s₂, h1, h2, heq => by
      simp only [encodeTreeNonempty, List.nil_append] at heq
      refine ⟨?_, heq⟩
      have hsub (G : Finset ℕ) (hG : (G.filter fun x => base ≤ x ∧ x < base + 2 ^ 0).Nonempty) :
          (G.filter fun x => base ≤ x ∧ x < base + 2 ^ 0) = {base} := by
        obtain ⟨x, hx⟩ := hG
        have hx' := (mem_filter.mp hx).2
        have hxbase : x = base := by simp at hx'; omega
        subst hxbase
        ext y
        simp only [mem_filter, mem_singleton]
        exact ⟨fun h => by simp at h; omega, fun h => by subst h; exact ⟨(mem_filter.mp hx).1, by omega, by simp⟩⟩
      rw [hsub G₁ h1, hsub G₂ h2]
  | h + 1, base, G₁, G₂, s₁, s₂, _, _, heq => by
      simp only [encodeTreeNonempty, List.cons_append, List.cons.injEq] at heq
      obtain ⟨hbL, hbR, hrest⟩ := heq
      rw [List.append_assoc, List.append_assoc] at hrest
      let L₁ := G₁.filter fun x => base ≤ x ∧ x < base + 2 ^ h
      let L₂ := G₂.filter fun x => base ≤ x ∧ x < base + 2 ^ h
      let R₁ := G₁.filter fun x => base + 2 ^ h ≤ x ∧ x < base + 2 ^ (h + 1)
      let R₂ := G₂.filter fun x => base + 2 ^ h ≤ x ∧ x < base + 2 ^ (h + 1)
      have hLiff : L₁.Nonempty ↔ L₂.Nonempty := by
        have := congrArg (· = true) hbL
        simpa [L₁, L₂] using this
      have hRiff : R₁.Nonempty ↔ R₂.Nonempty := by
        have := congrArg (· = true) hbR
        simpa [R₁, R₂] using this
      have hL_eq_rest : L₁ = L₂ ∧
          ((if decide R₁.Nonempty then encodeTreeNonempty h (base + 2 ^ h) G₁ else []) ++ s₁ =
           (if decide R₂.Nonempty then encodeTreeNonempty h (base + 2 ^ h) G₂ else []) ++ s₂) := by
        by_cases hL1 : L₁.Nonempty
        · have hL2 : L₂.Nonempty := hLiff.mp hL1
          rw [if_pos (decide_eq_true hL1), if_pos (decide_eq_true hL2)] at hrest
          exact encodeTreeNonempty_selfDelimiting h base G₁ G₂ _ _ hL1 hL2 hrest
        · have hL2 : ¬ L₂.Nonempty := fun h => hL1 (hLiff.mpr h)
          change (if decide L₁.Nonempty = true then encodeTreeNonempty h base G₁ else []) ++
            ((if decide R₁.Nonempty = true then encodeTreeNonempty h (base + 2 ^ h) G₁ else []) ++ s₁) =
            (if decide L₂.Nonempty = true then encodeTreeNonempty h base G₂ else []) ++
            ((if decide R₂.Nonempty = true then encodeTreeNonempty h (base + 2 ^ h) G₂ else []) ++ s₂) at hrest
          rw [decide_eq_false hL1, decide_eq_false hL2] at hrest
          simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append] at hrest
          exact ⟨(not_nonempty_iff_eq_empty.mp hL1).trans (not_nonempty_iff_eq_empty.mp hL2).symm, hrest⟩
      have hR_eq_s : R₁ = R₂ ∧ s₁ = s₂ := by
        have hrest2 := hL_eq_rest.2
        have hrew (G : Finset ℕ) : (G.filter fun x => base + 2 ^ h ≤ x ∧ x < base + 2 ^ (h + 1)) =
            (G.filter fun x => base + 2 ^ h ≤ x ∧ x < base + 2 ^ h + 2 ^ h) :=
          filter_congr fun x _ => by
            have h2 : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [pow_succ]; omega
            rw [h2, add_assoc]
        by_cases hR1 : R₁.Nonempty
        · have hR2 : R₂.Nonempty := hRiff.mp hR1
          rw [if_pos (decide_eq_true hR1), if_pos (decide_eq_true hR2)] at hrest2
          have h1' : (G₁.filter fun x => base + 2 ^ h ≤ x ∧ x < base + 2 ^ h + 2 ^ h).Nonempty :=
            hrew G₁ ▸ hR1
          have h2' : (G₂.filter fun x => base + 2 ^ h ≤ x ∧ x < base + 2 ^ h + 2 ^ h).Nonempty :=
            hrew G₂ ▸ hR2
          have hrec := encodeTreeNonempty_selfDelimiting h (base + 2 ^ h) G₁ G₂ s₁ s₂ h1' h2' hrest2
          refine ⟨?_, hrec.2⟩
          dsimp only [R₁, R₂]
          rw [hrew G₁, hrew G₂]
          exact hrec.1
        · have hR2 : ¬ R₂.Nonempty := fun h => hR1 (hRiff.mpr h)
          rw [decide_eq_false hR1, decide_eq_false hR2] at hrest2
          simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append] at hrest2
          exact ⟨(not_nonempty_iff_eq_empty.mp hR1).trans (not_nonempty_iff_eq_empty.mp hR2).symm, hrest2⟩
      refine ⟨?_, hR_eq_s.2⟩
      have hunion (G : Finset ℕ) :
          (G.filter fun x => base ≤ x ∧ x < base + 2 ^ (h + 1)) =
            (G.filter fun x => base ≤ x ∧ x < base + 2 ^ h) ∪
            (G.filter fun x => base + 2 ^ h ≤ x ∧ x < base + 2 ^ (h + 1)) := by
        ext x; simp only [mem_filter, mem_union]
        have h2 : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [pow_succ]; omega
        constructor
        · rintro ⟨hxG, hlo, hhi⟩
          by_cases hlt : x < base + 2 ^ h
          · exact Or.inl ⟨hxG, hlo, hlt⟩
          · exact Or.inr ⟨hxG, by omega, hhi⟩
        · rintro (⟨hxG, hlo, hhi⟩ | ⟨hxG, hlo, hhi⟩) <;> exact ⟨hxG, by omega, by omega⟩
      dsimp only [L₁, L₂, R₁, R₂] at hL_eq_rest hR_eq_s
      rw [hunion G₁, hunion G₂, hL_eq_rest.1, hR_eq_s.1]

theorem encodeSet_selfDelimiting {H : ℕ} {G₁ G₂ : Finset ℕ} {s₁ s₂ : List Bool}
    (h1 : ∀ x ∈ G₁, x < 2 ^ H) (h2 : ∀ x ∈ G₂, x < 2 ^ H)
    (heq : encodeSet H G₁ ++ s₁ = encodeSet H G₂ ++ s₂) :
    G₁ = G₂ ∧ s₁ = s₂ := by
  unfold encodeSet at heq
  by_cases hG1 : G₁.Nonempty <;> by_cases hG2 : G₂.Nonempty
  · rw [if_pos hG1, if_pos hG2] at heq
    simp only [List.cons_append, List.cons.injEq, true_and] at heq
    have hf1 : (G₁.filter fun x => 0 ≤ x ∧ x < 0 + 2 ^ H) = G₁ :=
      filter_true_of_mem fun x hx => ⟨Nat.zero_le _, by simpa using h1 x hx⟩
    have hf2 : (G₂.filter fun x => 0 ≤ x ∧ x < 0 + 2 ^ H) = G₂ :=
      filter_true_of_mem fun x hx => ⟨Nat.zero_le _, by simpa using h2 x hx⟩
    have hrec := encodeTreeNonempty_selfDelimiting H 0 G₁ G₂ s₁ s₂ (hf1.symm ▸ hG1) (hf2.symm ▸ hG2) heq
    rw [hf1, hf2] at hrec
    exact hrec
  · rw [if_pos hG1, if_neg hG2] at heq
    simp at heq
  · rw [if_neg hG1, if_pos hG2] at heq
    simp at heq
  · rw [if_neg hG1, if_neg hG2] at heq
    simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at heq
    exact ⟨(not_nonempty_iff_eq_empty.mp hG1).trans (not_nonempty_iff_eq_empty.mp hG2).symm, heq⟩

/-- Length of `encodeTreeNonempty h base G` when `2^h ∣ base` and `G` meets `[base, base + 2^h)`:
at most `2 * ∑_{s = 1}^{h} |((G ∩ [base, base + 2^h)).image (· / 2^s))|`. -/
private theorem encodeTreeNonempty_length_le_of_nonempty :
    ∀ (h base : ℕ) (G : Finset ℕ), 2 ^ h ∣ base →
      (G.filter fun x => base ≤ x ∧ x < base + 2 ^ h).Nonempty →
      (encodeTreeNonempty h base G).length ≤
        2 * ∑ s ∈ Ico 1 (h + 1),
          ((G.filter fun x => base ≤ x ∧ x < base + 2 ^ h).image fun x => x / 2 ^ s).card
  | 0, _, _, _, _ => by simp [encodeTreeNonempty]
  | h + 1, base, G, hdvd, hTne => by
      obtain ⟨q, rfl⟩ := hdvd
      let base' := 2 ^ (h + 1) * q
      let L := G.filter fun x => base' ≤ x ∧ x < base' + 2 ^ h
      let R := G.filter fun x => base' + 2 ^ h ≤ x ∧ x < base' + 2 ^ (h + 1)
      let T := G.filter fun x => base' ≤ x ∧ x < base' + 2 ^ (h + 1)
      have hdvdL : 2 ^ h ∣ base' := ⟨2 * q, by dsimp [base']; rw [pow_succ]; ring⟩
      have hdvdR : 2 ^ h ∣ base' + 2 ^ h := ⟨2 * q + 1, by dsimp [base']; rw [pow_succ]; ring⟩
      have hR_rew : (G.filter fun x => base' + 2 ^ h ≤ x ∧ x < base' + 2 ^ h + 2 ^ h) = R :=
        filter_congr fun x _ => by rw [pow_succ]; omega
      have hL_le : (if decide L.Nonempty then (encodeTreeNonempty h base' G).length else 0) ≤
          2 * ∑ s ∈ Ico 1 (h + 1), (L.image fun x => x / 2 ^ s).card := by
        by_cases hL : L.Nonempty
        · rw [if_pos (decide_eq_true hL)]
          exact encodeTreeNonempty_length_le_of_nonempty h base' G hdvdL hL
        · rw [if_neg (by simp [hL])]; exact Nat.zero_le _
      have hR_le : (if decide R.Nonempty then (encodeTreeNonempty h (base' + 2 ^ h) G).length else 0) ≤
          2 * ∑ s ∈ Ico 1 (h + 1), (R.image fun x => x / 2 ^ s).card := by
        by_cases hR : R.Nonempty
        · rw [if_pos (decide_eq_true hR)]
          have ihR := encodeTreeNonempty_length_le_of_nonempty h (base' + 2 ^ h) G hdvdR (hR_rew.symm ▸ hR)
          rwa [hR_rew] at ihR
        · rw [if_neg (by simp [hR])]; exact Nat.zero_le _
      have hdisj (s : ℕ) (hs : s ∈ Ico 1 (h + 1)) :
          Disjoint (L.image fun x => x / 2 ^ s) (R.image fun x => x / 2 ^ s) := by
        rw [Finset.disjoint_left]
        intro c hcL hcR
        obtain ⟨x, hxL, rfl⟩ := mem_image.mp hcL
        obtain ⟨y, hyR, hy⟩ := mem_image.mp hcR
        have hx' := (mem_filter.mp hxL).2
        have hy' := (mem_filter.mp hyR).2
        have hs_le : s ≤ h := by have := (mem_Ico.mp hs).2; omega
        have hdvd_s : 2 ^ s ∣ base' + 2 ^ h :=
          (Nat.pow_dvd_pow 2 hs_le).trans hdvdR
        obtain ⟨m, hm⟩ := hdvd_s
        have hx_div : x / 2 ^ s < m :=
          (Nat.div_lt_iff_lt_mul (pow_pos (by norm_num) s)).mpr (by rw [mul_comm, ← hm]; exact hx'.2)
        have hy_div : m ≤ y / 2 ^ s :=
          (Nat.le_div_iff_mul_le (pow_pos (by norm_num) s)).mpr (by rw [mul_comm, ← hm]; exact hy'.1)
        omega
      have hT_union : T = L ∪ R := by
        ext x; simp only [T, L, R, mem_filter, mem_union]
        have h2 : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [pow_succ]; omega
        constructor
        · rintro ⟨hxG, hlo, hhi⟩
          by_cases hlt : x < base' + 2 ^ h
          · exact Or.inl ⟨hxG, hlo, hlt⟩
          · exact Or.inr ⟨hxG, by omega, hhi⟩
        · rintro (⟨hxG, hlo, hhi⟩ | ⟨hxG, hlo, hhi⟩) <;> exact ⟨hxG, by omega, by omega⟩
      have hsum_step :
          (∑ s ∈ Ico 1 (h + 1), (L.image fun x => x / 2 ^ s).card) +
          (∑ s ∈ Ico 1 (h + 1), (R.image fun x => x / 2 ^ s).card) =
          ∑ s ∈ Ico 1 (h + 1), (T.image fun x => x / 2 ^ s).card := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun s hs => ?_
        rw [← card_union_of_disjoint (hdisj s hs), ← image_union, ← hT_union]
      have htop :
          ∑ s ∈ Ico 1 (h + 2), (T.image fun x => x / 2 ^ s).card =
            (∑ s ∈ Ico 1 (h + 1), (T.image fun x => x / 2 ^ s).card) +
              (T.image fun x => x / 2 ^ (h + 1)).card :=
        sum_Ico_succ_top (by omega : 1 ≤ h + 1) _
      have htop_ge1 : 1 ≤ (T.image fun x => x / 2 ^ (h + 1)).card :=
        card_pos.mpr (hTne.image _)
      have hlen : (encodeTreeNonempty (h + 1) base' G).length =
          2 + (if decide L.Nonempty then (encodeTreeNonempty h base' G).length else 0) +
              (if decide R.Nonempty then (encodeTreeNonempty h (base' + 2 ^ h) G).length else 0) := by
        simp only [encodeTreeNonempty, List.length_cons, List.length_append]
        split_ifs <;> (try simp only [List.length_nil]) <;> omega
      change (encodeTreeNonempty (h + 1) base' G).length ≤
        2 * ∑ s ∈ Ico 1 (h + 2), (T.image fun x => x / 2 ^ s).card
      rw [hlen, htop]
      omega

theorem encodeSet_length_le {H : ℕ} {G : Finset ℕ} (hG : ∀ x ∈ G, x < 2 ^ H) :
    (encodeSet H G).length ≤ 1 + 2 * totalDyadicCells H G := by
  unfold encodeSet
  by_cases hne : G.Nonempty
  · rw [if_pos hne, List.length_cons]
    have hf : (G.filter fun x => 0 ≤ x ∧ x < 0 + 2 ^ H) = G :=
      filter_true_of_mem fun x hx => ⟨Nat.zero_le _, by simpa using hG x hx⟩
    have hle := encodeTreeNonempty_length_le_of_nonempty H 0 G (dvd_zero _) (hf.symm ▸ hne)
    rw [hf] at hle
    have hsub : Ico 1 (H + 1) ⊆ range (H + 1) := fun s hs => mem_range.mpr (mem_Ico.mp hs).2
    have hsum_le : ∑ s ∈ Ico 1 (H + 1), (G.image fun x => x / 2 ^ s).card ≤ totalDyadicCells H G :=
      sum_le_sum_of_subset hsub
    omega
  · rw [if_neg hne]; simp only [List.length_cons, List.length_nil]; omega

/-- Fixed-width `k`-bit binary encoding of a natural number `r < 2^k`. -/
def encodeNatBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | k + 1, r => (r % 2 == 1) :: encodeNatBits k (r / 2)

theorem encodeNatBits_length : ∀ (k r : ℕ), (encodeNatBits k r).length = k
  | 0, _ => rfl
  | k + 1, r => by simp [encodeNatBits, encodeNatBits_length k (r / 2)]

theorem encodeNatBits_selfDelimiting :
    ∀ (k r₁ r₂ : ℕ) (s₁ s₂ : List Bool),
      r₁ < 2 ^ k → r₂ < 2 ^ k →
      encodeNatBits k r₁ ++ s₁ = encodeNatBits k r₂ ++ s₂ →
      r₁ = r₂ ∧ s₁ = s₂
  | 0, r₁, r₂, s₁, s₂, h1, h2, heq => by
      simp only [encodeNatBits, List.nil_append] at heq
      exact ⟨by simp at h1 h2; omega, heq⟩
  | k + 1, r₁, r₂, s₁, s₂, h1, h2, heq => by
      simp only [encodeNatBits, List.cons_append, List.cons.injEq] at heq
      obtain ⟨hbit, hrest⟩ := heq
      have hdiv1 : r₁ / 2 < 2 ^ k := by rw [pow_succ] at h1; omega
      have hdiv2 : r₂ / 2 < 2 ^ k := by rw [pow_succ] at h2; omega
      obtain ⟨hd, hs⟩ := encodeNatBits_selfDelimiting k (r₁ / 2) (r₂ / 2) s₁ s₂ hdiv1 hdiv2 hrest
      have hmod : r₁ % 2 = r₂ % 2 := by
        have h1' : r₁ % 2 = 0 ∨ r₁ % 2 = 1 := by omega
        have h2' : r₂ % 2 = 0 ∨ r₂ % 2 = 1 := by omega
        rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2'
        · omega
        · simp [h1', h2'] at hbit
        · simp [h1', h2'] at hbit
        · omega
      exact ⟨by omega, hs⟩

/-- Recover the unique starting point `t ∈ V` covering mark `m` (i.e. `t ≤ m < t + L`). -/
def startOfMark (L : ℕ) (V : Finset ℕ) (m : ℕ) : ℕ :=
  if h : (V.filter fun t => t ≤ m ∧ m < t + L).Nonempty
  then (V.filter fun t => t ≤ m ∧ m < t + L).min' h
  else m

theorem startOfMark_eq {n L : ℕ} {V : Finset ℕ} (hV : IsDisjointIntervalFamily n L V)
    {t m : ℕ} (ht : t ∈ V) (h1 : t ≤ m) (h2 : m < t + L) :
    startOfMark L V m = t := by
  have hne : (V.filter fun u => u ≤ m ∧ m < u + L).Nonempty := ⟨t, mem_filter.mpr ⟨ht, h1, h2⟩⟩
  unfold startOfMark
  rw [dif_pos hne]
  have hmem := min'_mem _ hne
  have htu := (mem_filter.mp hmem).1
  have hbounds := (mem_filter.mp hmem).2
  by_contra hne'
  rcases hV.2 _ htu t ht hne' with hlt | hgt <;> omega

/-- Self-delimiting binary encoding of `(G, V)` where `G` is the set of marks of a disjoint
length-`L` interval family `V` in `[0, n)`. -/
def encodePair (H L : ℕ) (GV : Finset ℕ × Finset ℕ) : List Bool :=
  let G := GV.1
  let V := GV.2
  let k := Nat.clog 2 (L + 1)
  encodeSet H G ++ (G.sort (· ≤ ·)).flatMap fun m => encodeNatBits k (m - startOfMark L V m)

theorem encodePair_length_le {H L : ℕ} {GV : Finset ℕ × Finset ℕ}
    (hG : ∀ x ∈ GV.1, x < 2 ^ H) :
    (encodePair H L GV).length ≤
      1 + 2 * totalDyadicCells H GV.1 + GV.1.card * Nat.clog 2 (L + 1) := by
  unfold encodePair
  rw [List.length_append, List.length_flatMap]
  have hmap : ((GV.1.sort (· ≤ ·)).map fun m => (encodeNatBits (Nat.clog 2 (L + 1)) (m - startOfMark L GV.2 m)).length).sum =
      GV.1.card * Nat.clog 2 (L + 1) := by
    have hconst : ((GV.1.sort (· ≤ ·)).map fun m => (encodeNatBits (Nat.clog 2 (L + 1)) (m - startOfMark L GV.2 m)).length) =
        List.replicate (GV.1.sort (· ≤ ·)).length (Nat.clog 2 (L + 1)) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp [encodeNatBits_length]
    rw [hconst, List.sum_replicate, smul_eq_mul, Finset.length_sort]
  rw [hmap]
  have hset := encodeSet_length_le hG
  omega

/-- Valid mark-family pairs: `V` is a disjoint length-`L` family in `[0, n)` and `G` is a
bijection of marks with `t ≤ m < t + L`. -/
def IsMarkFamilyPair (n L : ℕ) (GV : Finset ℕ × Finset ℕ) : Prop :=
  IsDisjointIntervalFamily n L GV.2 ∧
  (∀ m ∈ GV.1, ∃ t ∈ GV.2, t ≤ m ∧ m < t + L) ∧
  (∀ t ∈ GV.2, ∃ m ∈ GV.1, t ≤ m ∧ m < t + L)

theorem encodePair_prefixFree {n H L : ℕ} (hnH : n ≤ 2 ^ H)
    {GV₁ GV₂ : Finset ℕ × Finset ℕ}
    (h1 : IsMarkFamilyPair n L GV₁) (h2 : IsMarkFamilyPair n L GV₂)
    (hpre : encodePair H L GV₁ <+: encodePair H L GV₂) :
    GV₁ = GV₂ := by
  obtain ⟨suf, hsuf⟩ := hpre
  have hG1_lt : ∀ x ∈ GV₁.1, x < 2 ^ H := by
    intro x hx
    obtain ⟨t, ht, _, hxt⟩ := h1.2.1 x hx
    have := h1.1.1 t ht
    omega
  have hG2_lt : ∀ x ∈ GV₂.1, x < 2 ^ H := by
    intro x hx
    obtain ⟨t, ht, _, hxt⟩ := h2.2.1 x hx
    have := h2.1.1 t ht
    omega
  unfold encodePair at hsuf
  rw [List.append_assoc] at hsuf
  obtain ⟨hGeq, hrest⟩ := encodeSet_selfDelimiting hG1_lt hG2_lt hsuf
  -- Now `GV₁.1 = GV₂.1`, so the sorted mark lists coincide; decode every offset!
  have hoff_eq : ∀ (ms : List ℕ),
      (∀ m ∈ ms, m ∈ GV₁.1) →
      (ms.flatMap fun m => encodeNatBits (Nat.clog 2 (L + 1)) (m - startOfMark L GV₁.2 m)) ++ suf =
      (ms.flatMap fun m => encodeNatBits (Nat.clog 2 (L + 1)) (m - startOfMark L GV₂.2 m)) →
      ∀ m ∈ ms, startOfMark L GV₁.2 m = startOfMark L GV₂.2 m := by
    intro ms
    induction ms with
    | nil => intro _ _ m hm; exact absurd hm (List.not_mem_nil)
    | cons m tl ih =>
      intro hmem heq
      simp only [List.flatMap_cons, List.append_assoc] at heq
      have hm1 : m ∈ GV₁.1 := hmem m (List.mem_cons_self ..)
      have hm2 : m ∈ GV₂.1 := hGeq ▸ hm1
      obtain ⟨t₁, ht₁, ht₁1, ht₁2⟩ := h1.2.1 m hm1
      obtain ⟨t₂, ht₂, ht₂1, ht₂2⟩ := h2.2.1 m hm2
      have hs1 : startOfMark L GV₁.2 m = t₁ := startOfMark_eq h1.1 ht₁ ht₁1 ht₁2
      have hs2 : startOfMark L GV₂.2 m = t₂ := startOfMark_eq h2.1 ht₂ ht₂1 ht₂2
      have hpow : L + 1 ≤ 2 ^ Nat.clog 2 (L + 1) := Nat.le_pow_clog (by norm_num) _
      have hr1 : m - startOfMark L GV₁.2 m < 2 ^ Nat.clog 2 (L + 1) := by rw [hs1]; omega
      have hr2 : m - startOfMark L GV₂.2 m < 2 ^ Nat.clog 2 (L + 1) := by rw [hs2]; omega
      obtain ⟨hsub_eq, htl_eq⟩ := encodeNatBits_selfDelimiting (Nat.clog 2 (L + 1)) _ _ _ _ hr1 hr2 heq
      have hst_m : startOfMark L GV₁.2 m = startOfMark L GV₂.2 m := by rw [hs1, hs2] at hsub_eq ⊢; omega
      intro m' hm'
      rcases List.mem_cons.mp hm' with rfl | htl
      · exact hst_m
      · exact ih (fun x hx => hmem x (List.mem_cons_of_mem m hx)) htl_eq m' htl
  rw [← hGeq] at hrest
  have hst_all := hoff_eq (GV₁.1.sort (· ≤ ·))
    (fun m hm => (Finset.mem_sort (· ≤ ·)).mp hm) hrest
  have hVeq : GV₁.2 = GV₂.2 := by
    ext t
    constructor
    · intro ht
      obtain ⟨m, hm, hm1, hm2⟩ := h1.2.2 t ht
      have hsm := hst_all m ((Finset.mem_sort (· ≤ ·)).mpr hm)
      rw [startOfMark_eq h1.1 ht hm1 hm2] at hsm
      obtain ⟨t₂, ht₂, ht₂1, ht₂2⟩ := h2.2.1 m (hGeq ▸ hm)
      rw [startOfMark_eq h2.1 ht₂ ht₂1 ht₂2] at hsm
      exact hsm ▸ ht₂
    · intro ht
      obtain ⟨m, hm, hm1, hm2⟩ := h2.2.2 t ht
      have hm1' : m ∈ GV₁.1 := hGeq ▸ hm
      have hsm := hst_all m ((Finset.mem_sort (· ≤ ·)).mpr hm1')
      rw [startOfMark_eq h2.1 ht hm1 hm2] at hsm
      obtain ⟨t₁, ht₁, ht₁1, ht₁2⟩ := h1.2.1 m hm1'
      rw [startOfMark_eq h1.1 ht₁ ht₁1 ht₁2] at hsm
      exact hsm.symm ▸ ht₁
  exact Prod.ext hGeq hVeq

/-- **Kraft's inequality** for any prefix-free binary code on a finite set `S`. -/
theorem kraft_inequality {α : Type*} (S : Finset α) (code : α → List Bool)
    (hpre : ∀ a ∈ S, ∀ b ∈ S, code a <+: code b → a = b) :
    ∑ a ∈ S, (2 : ℝ) ^ (-(code a).length : ℤ) ≤ 1 := by
  classical
  let N := S.sup fun a => (code a).length
  let cyl (a : α) : Finset (Fin N → Bool) :=
    univ.filter fun w => (List.ofFn w).take (code a).length = code a
  have hcyl_card (a : α) (ha : a ∈ S) : (cyl a).card = 2 ^ (N - (code a).length) := by
    have hle : (code a).length ≤ N := le_sup (f := fun b => (code b).length) ha
    -- Bijection between `cyl a` and `Fin (N - (code a).length) → Bool`.
    let e : (Fin (N - (code a).length) → Bool) → (Fin N → Bool) := fun tail i =>
      if hi : i.val < (code a).length then (code a)[i.val]'(hi)
      else tail ⟨i.val - (code a).length, by omega⟩
    have himg : univ.image e = cyl a := by
      ext w
      simp only [mem_image, mem_univ, true_and, cyl, mem_filter]
      constructor
      · rintro ⟨tail, rfl⟩
        apply List.ext_getElem
        · simp [List.length_take, hle]
        · intro i hi1 hi2
          simp only [List.getElem_take, List.getElem_ofFn, e]
          rw [dif_pos hi2]
      · intro htake
        refine ⟨fun j => w ⟨(code a).length + j.val, by omega⟩, ?_⟩
        funext i
        dsimp [e]
        split_ifs with hi
        · have hget := congrArg (fun l => l[i.val]?) htake
          rw [List.getElem?_take_of_lt hi, List.getElem?_ofFn, dif_pos i.isLt,
            List.getElem?_eq_getElem hi] at hget
          exact (Option.some.inj hget).symm
        · congr 1; apply Fin.ext; dsimp; omega
    have hinj : Function.Injective e := by
      intro t₁ t₂ heq
      funext j
      have h := congrFun heq ⟨(code a).length + j.val, by omega⟩
      dsimp [e] at h
      rw [dif_neg (by omega), dif_neg (by omega)] at h
      simpa using h
    rw [← himg, card_image_of_injective _ hinj, card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hcyl_disj : (S : Set α).PairwiseDisjoint cyl := by
    intro a ha b hb hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hwa hwb
    have ha_eq := (mem_filter.mp hwa).2
    have hb_eq := (mem_filter.mp hwb).2
    rcases le_total (code a).length (code b).length with hle | hle
    · have hp : code a <+: code b := by
        rw [← ha_eq, ← hb_eq]
        exact List.take_prefix_take_left hle
      exact hne (hpre a ha b hb hp)
    · have hp : code b <+: code a := by
        rw [← ha_eq, ← hb_eq]
        exact List.take_prefix_take_left hle
      exact hne (hpre b hb a ha hp).symm
  have hnat : ∑ a ∈ S, 2 ^ (N - (code a).length) ≤ 2 ^ N := by
    calc
      ∑ a ∈ S, 2 ^ (N - (code a).length)
        = ∑ a ∈ S, (cyl a).card := sum_congr rfl fun a ha => (hcyl_card a ha).symm
      _ = (S.biUnion cyl).card := (card_biUnion hcyl_disj).symm
      _ ≤ (univ : Finset (Fin N → Bool)).card := card_le_card (subset_univ _)
      _ = 2 ^ N := by rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hreal : (∑ a ∈ S, ((2 ^ (N - (code a).length) : ℕ) : ℝ)) ≤ (2 : ℝ) ^ N := by
    exact_mod_cast hnat
  have h2N_pos : (0 : ℝ) < (2 : ℝ) ^ N := pow_pos (by norm_num) N
  rw [← div_le_one h2N_pos, sum_div] at hreal
  refine le_trans ?_ hreal
  refine le_of_eq (sum_congr rfl fun a ha => ?_)
  have hle : (code a).length ≤ N := le_sup (f := fun b => (code b).length) ha
  push_cast
  rw [← zpow_natCast (2 : ℝ) (N - (code a).length), ← zpow_natCast (2 : ℝ) N,
    ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1
  omega

/-- Entropy upper bound from any prefix-free binary code via Kraft's inequality. -/
theorem entropy_le_prefixCode_length {Ω α : Type*} [DecidableEq α] (I : Finset Ω) (p : Ω → ℝ)
    (f : Ω → α) (code : α → List Bool)
    (hp : ∀ w ∈ I, 0 ≤ p w) (hp₁ : ∑ w ∈ I, p w = 1)
    (hpre : ∀ a ∈ I.image f, ∀ b ∈ I.image f, code a <+: code b → a = b) :
    FiniteInformation.entropy I p f ≤
      (∑ w ∈ I, p w * ((code (f w)).length : ℝ)) * Real.log 2 := by
  let J := I.image f
  let q (v : α) := FiniteInformation.outputMass I p f v
  let r (v : α) : ℝ := (2 : ℝ) ^ (-(code v).length : ℤ)
  have hq_sum : ∑ v ∈ J, q v = 1 :=
    (FiniteInformation.sum_outputMass I p f J (fun w hw => mem_image_of_mem f hw)).trans hp₁
  have hkraft : ∑ v ∈ J, r v ≤ 1 := kraft_inequality J code hpre
  have hpt (v : α) :
      -(q v * Real.log (q v)) - q v * (((code v).length : ℝ) * Real.log 2) ≤ r v - q v := by
    have hq_nn : 0 ≤ q v := FiniteInformation.outputMass_nonneg I p f hp v
    have hr_pos : 0 < r v := zpow_pos (by norm_num) _
    by_cases hq0 : q v = 0
    · rw [hq0]; simp [hr_pos.le]
    · have hq_pos : 0 < q v := lt_of_le_of_ne hq_nn (Ne.symm hq0)
      have hlog_r : Real.log (r v) = -(((code v).length : ℝ) * Real.log 2) := by
        dsimp [r]
        rw [Real.log_zpow]
        push_cast; ring
      have h1 := Real.log_le_sub_one_of_pos (div_pos hr_pos hq_pos)
      rw [Real.log_div hr_pos.ne' hq_pos.ne', hlog_r] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hq_pos.le
      have hcancel : q v * (r v / q v - 1) = r v - q v := by field_simp [hq_pos.ne']
      rw [hcancel] at h2
      linarith
  have hsum := sum_le_sum fun v (_ : v ∈ J) => hpt v
  rw [sum_sub_distrib, sum_sub_distrib] at hsum
  have hent_eq : FiniteInformation.entropy I p f = ∑ v ∈ J, -(q v * Real.log (q v)) := by
    rw [FiniteInformation.entropy_eq_alphabet I p f J (fun w hw => mem_image_of_mem f hw)]
    unfold massEntropy
    dsimp only
    rw [hq_sum]
    refine sum_congr rfl fun v _ => ?_
    change q v * Real.log (1 / q v) = -(q v * Real.log (q v))
    rw [one_div, Real.log_inv]; ring
  have hlen_eq : ∑ v ∈ J, q v * (((code v).length : ℝ) * Real.log 2) =
      (∑ w ∈ I, p w * ((code (f w)).length : ℝ)) * Real.log 2 := by
    rw [sum_mul]
    rw [← sum_fiberwise_of_maps_to (t := J) (g := f) (fun w hw => mem_image_of_mem f hw)]
    refine sum_congr rfl fun v _ => ?_
    unfold q FiniteInformation.outputMass
    trans (∑ w ∈ I.filter (fun w => f w = v), p w) * (((code v).length : ℝ) * Real.log 2)
    · refine congrArg (· * _) (sum_congr (by ext w; simp only [mem_filter]) (fun _ _ => rfl))
    · rw [sum_mul]
      refine sum_congr rfl fun w hw => ?_
      rw [(mem_filter.mp hw).2]; ring
  linarith

/-- **Equation (45)**: entropy upper bound for `goodFamily` (for each fixed `α ∈ alphaInterval`),
with constant `C_45` depending only on `A` and `J` (independent of `n, L, δ, K, B, d` and the
finite joint distribution). -/
theorem goodFamily_entropy_le {A : ℕ} (hA2 : 2 ≤ A) {J : ℝ} (hJ : 0 ≤ J) :
    ∃ C_45 : ℝ, 0 < C_45 ∧
    ∀ {a b n K L : ℕ} {B δ C_star d : ℝ}, 0 < δ → 0 < C_star →
      goodMarkLengthThreshold A δ C_star J ≤ L →
      ∀ {Ω : Type*} (I : Finset Ω) (p : Ω → ℝ) (y : Ω → ℕ → ℤ) (env : Ω → Fin n → Bool),
        (∀ w ∈ I, 0 ≤ p w) → (∑ w ∈ I, p w = 1) →
        let V (w : Ω) := maxExceptionFamily a b n K B I p y (env w) d δ L w
        let V_good (w : Ω) := goodFamily a b n K A L (y w) δ C_star J (V w)
        FiniteInformation.entropy I p V_good ≤
          C_45 * ((∑ w ∈ I, p w * ((V w).card : ℝ)) * Real.log ((L : ℝ) + 2) +
            Real.log ((n : ℝ) + 2)) := by
  obtain ⟨C_cell, hCcell_pos, hcell_all⟩ := totalDyadicCells_goodMarks_le hA2 hJ
  let C_45 : ℝ := (2 * C_cell + 5) * Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C_45, by positivity, fun {a b n K L B δ C_star d} hδ hCstar hL {Ω} I p y env hp hp₁ => ?_⟩
  dsimp only
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) ((le_max_left 1 _).trans hL)
  let H := Nat.clog 2 (max 1 n)
  have hnH : n ≤ 2 ^ H := (le_max_right 1 n).trans (Nat.le_pow_clog (by norm_num) _)
  let V (w : Ω) := maxExceptionFamily a b n K B I p y (env w) d δ L w
  let P (w : Ω) := markSet a b n K (y w) L (V w)
  let G (w : Ω) := goodMarks (P w) n A L δ C_star J
  let V_good (w : Ω) := goodFamily a b n K A L (y w) δ C_star J (V w)
  let GV (w : Ω) : Finset ℕ × Finset ℕ := (G w, V_good w)
  -- `V_good = Prod.snd ∘ GV`, so `H(V_good) ≤ H(GV)`.
  have hcomp : FiniteInformation.entropy I p V_good ≤ FiniteInformation.entropy I p GV :=
    FiniteInformation.entropy_comp_le I p GV Prod.snd hp
  -- Every `GV w` is a valid `IsMarkFamilyPair n L`.
  have hvalid (w : Ω) : IsMarkFamilyPair n L (GV w) := by
    have hVw := maxExceptionFamily_isExceptionFamily a b n K B I p y (env w) d δ L w
    have hVsub := goodFamily_subset a b n K A L (y w) δ C_star J (V w)
    refine ⟨⟨fun t ht => hVw.1.1 t (hVsub ht),
      fun t₁ ht₁ t₂ ht₂ hne => hVw.1.2 t₁ (hVsub ht₁) t₂ (hVsub ht₂) hne⟩, ?_, ?_⟩
    · intro m hm
      dsimp only [GV, G, P] at hm
      rw [← goodFamily_image_eq_goodMarks] at hm
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hm
      have hspec := markOfStart_spec hδ hL_pos (hVw.2 t (hVsub ht)).2
      exact ⟨t, ht, hspec.1, hspec.2.1⟩
    · intro t ht
      have hspec := markOfStart_spec hδ hL_pos (hVw.2 t (hVsub ht)).2
      refine ⟨markOfStart a b n K (y w) t L, ?_, hspec.1, hspec.2.1⟩
      dsimp only [GV, G, P]
      rw [← goodFamily_image_eq_goodMarks]
      exact mem_image_of_mem _ ht
  -- Prefix-freeness of `encodePair H L` on `I.image GV`.
  have hpre : ∀ a ∈ I.image GV, ∀ b ∈ I.image GV,
      encodePair H L a <+: encodePair H L b → a = b := by
    intro a ha b hb hpr
    obtain ⟨w₁, _, rfl⟩ := mem_image.mp ha
    obtain ⟨w₂, _, rfl⟩ := mem_image.mp hb
    exact encodePair_prefixFree hnH (hvalid w₁) (hvalid w₂) hpr
  have hkraft := entropy_le_prefixCode_length I p GV (encodePair H L) hp hp₁ hpre
  -- Bound `(encodePair H L (GV w)).length` for each `w ∈ I`.
  have hclogL : (Nat.clog 2 (L + 1) : ℝ) ≤ 4 * Real.log ((L : ℝ) + 2) := by
    have hL1 : 1 < L + 1 := by omega
    have hc1 : 1 ≤ Nat.clog 2 (L + 1) := Nat.clog_pos (by norm_num) hL1
    have hpow : 2 ^ (Nat.clog 2 (L + 1) - 1) < L + 1 := Nat.pow_pred_clog_lt_self (by norm_num) hL1
    have h1 : ((2 ^ (Nat.clog 2 (L + 1) - 1) : ℕ) : ℝ) ≤ (L : ℝ) + 2 := by
      have : 2 ^ (Nat.clog 2 (L + 1) - 1) ≤ L + 2 := by omega
      exact_mod_cast this
    have h2 := Real.log_le_log (by positivity) h1
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h2
    have hlogL_ge : (1 / 2 : ℝ) ≤ Real.log ((L : ℝ) + 2) :=
      half_le_log_two.trans (Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) L]))
    have hcast : ((Nat.clog 2 (L + 1) - 1 : ℕ) : ℝ) = (Nat.clog 2 (L + 1) : ℝ) - 1 := by
      rw [Nat.cast_sub hc1]; simp
    rw [hcast] at h2
    have hc1R : (1 : ℝ) ≤ (Nat.clog 2 (L + 1) : ℝ) := by exact_mod_cast hc1
    nlinarith [half_le_log_two]
  have hlogn_ge : (1 / 2 : ℝ) ≤ Real.log ((n : ℝ) + 2) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hlen_w (w : Ω) :
      ((encodePair H L (GV w)).length : ℝ) ≤
        (2 * C_cell + 5) * (((V w).card : ℝ) * Real.log ((L : ℝ) + 2) + Real.log ((n : ℝ) + 2)) := by
    have hVw := maxExceptionFamily_isExceptionFamily a b n K B I p y (env w) d δ L w
    have hPn : ∀ x ∈ P w, x < n := fun x hx => (mark_candidateWidth_le hδ hL_pos hVw hx).1
    have hGlt : ∀ x ∈ (GV w).1, x < 2 ^ H := fun x hx =>
      (hPn x (goodMarks_subset _ _ _ _ _ _ _ hx)).trans_le hnH
    have hlen_nat := encodePair_length_le (H := H) (L := L) hGlt
    have hlen_R : ((encodePair H L (GV w)).length : ℝ) ≤
        1 + 2 * (totalDyadicCells H (G w) : ℝ) + ((G w).card : ℝ) * (Nat.clog 2 (L + 1) : ℝ) := by
      exact_mod_cast hlen_nat
    have hcell := hcell_all hδ hCstar hL (P w) hPn
    have hPcard : (P w).card = (V w).card := markSet_card_eq hδ hL_pos hVw
    have hGcard : ((G w).card : ℝ) ≤ ((V w).card : ℝ) := by
      rw [← hPcard]; exact_mod_cast card_le_card (goodMarks_subset _ _ _ _ _ _ _)
    rw [hPcard] at hcell
    have hmul_off : ((G w).card : ℝ) * (Nat.clog 2 (L + 1) : ℝ) ≤
        4 * (((V w).card : ℝ) * Real.log ((L : ℝ) + 2)) := by
      have := mul_le_mul hGcard hclogL (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      linarith
    have hVlogL_nn : 0 ≤ ((V w).card : ℝ) * Real.log ((L : ℝ) + 2) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) L]))
    linarith
  have hsum_len :
      (∑ w ∈ I, p w * ((encodePair H L (GV w)).length : ℝ)) ≤
        (2 * C_cell + 5) *
          ((∑ w ∈ I, p w * ((V w).card : ℝ)) * Real.log ((L : ℝ) + 2) + Real.log ((n : ℝ) + 2)) := by
    calc
      ∑ w ∈ I, p w * ((encodePair H L (GV w)).length : ℝ)
        ≤ ∑ w ∈ I, p w * ((2 * C_cell + 5) *
            (((V w).card : ℝ) * Real.log ((L : ℝ) + 2) + Real.log ((n : ℝ) + 2))) :=
          sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (hlen_w w) (hp w hw)
      _ = (2 * C_cell + 5) *
            ((∑ w ∈ I, p w * ((V w).card : ℝ)) * Real.log ((L : ℝ) + 2) + Real.log ((n : ℝ) + 2)) := by
          have h1 : ∀ w ∈ I,
              p w * ((2 * C_cell + 5) * (((V w).card : ℝ) * Real.log ((L : ℝ) + 2) + Real.log ((n : ℝ) + 2))) =
              (2 * C_cell + 5) * ((p w * ((V w).card : ℝ)) * Real.log ((L : ℝ) + 2) +
                p w * Real.log ((n : ℝ) + 2)) := fun w _ => by ring
          rw [sum_congr rfl h1, ← mul_sum, sum_add_distrib, ← sum_mul, ← sum_mul, hp₁, one_mul]
  calc
    FiniteInformation.entropy I p V_good ≤ FiniteInformation.entropy I p GV := hcomp
    _ ≤ (∑ w ∈ I, p w * ((encodePair H L (GV w)).length : ℝ)) * Real.log 2 := hkraft
    _ ≤ ((2 * C_cell + 5) *
          ((∑ w ∈ I, p w * ((V w).card : ℝ)) * Real.log ((L : ℝ) + 2) + Real.log ((n : ℝ) + 2))) *
          Real.log 2 := mul_le_mul_of_nonneg_right hsum_len hlog2.le
    _ = C_45 * ((∑ w ∈ I, p w * ((V w).card : ℝ)) * Real.log ((L : ℝ) + 2) +
          Real.log ((n : ℝ) + 2)) := by dsimp [C_45]; ring

end
end RationalSelfSimilarMeasures.RoundedOrbit
