import RationalSelfSimilarMeasures.FiberBound
import RationalSelfSimilarMeasures.Recurrence
import RationalSelfSimilarMeasures.RepresentativeWords

/-! Counting length-`n` representatives by integer matrix powers. -/

open Finset Matrix

namespace RationalSelfSimilarMeasures

noncomputable section

open Classical

private def acceptedWords {α σ : Type*} [Fintype α] (M : DFA α σ) (s : σ) (n : ℕ) :
    Finset (Fin n → α) := univ.filter fun w => M.evalFrom s (List.ofFn w) ∈ M.accept

private def adjacency {α σ : Type*} [Fintype α] (M : DFA α σ) : Matrix σ σ ℤ :=
  fun s t => ((univ.filter fun x => M.step s x = t).card : ℤ)

private def acceptVector {α σ : Type*} (M : DFA α σ) : σ → ℤ :=
  fun s => if s ∈ M.accept then 1 else 0

private def countFunctional {α σ : Type*} [Fintype σ] (M : DFA α σ) : Matrix σ σ ℤ →ₗ[ℤ] ℤ where
  toFun A := (A *ᵥ acceptVector M) M.start
  map_add' A B := by rw [Matrix.add_mulVec, Pi.add_apply]
  map_smul' c A := by rw [Matrix.smul_mulVec]; rfl

private theorem card_acceptedWords {α σ : Type*} [Fintype α] [Fintype σ]
    (M : DFA α σ) (n : ℕ) (s : σ) :
    ((acceptedWords M s n).card : ℤ) = (adjacency M ^ n *ᵥ acceptVector M) s := by
  classical
  have hcard {n} (s) :
      ((acceptedWords M s n).card : ℤ) =
      ∑ w : Fin n → α, if M.evalFrom s (List.ofFn w) ∈ M.accept then 1 else 0 := by
    simp [acceptedWords]
  induction n generalizing s with
  | zero =>
    rw [pow_zero, one_mulVec, hcard]
    simp [acceptVector]
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, hcard]
    let e : (α × (Fin n → α)) ≃ (Fin (n + 1) → α) :=
      (Fin.consEquiv (fun _ : Fin (n + 1) => α))
    rw [← e.sum_comp]
    change (∑ aw : α × (Fin n → α), if M.evalFrom s (List.ofFn (Fin.cons aw.1 aw.2)) ∈
      M.accept then (1 : ℤ) else 0) = _
    simp only [List.ofFn_cons, DFA.evalFrom_cons, Fintype.sum_prod_type, ← hcard, ih]
    let z := adjacency M ^ n *ᵥ acceptVector M
    change (∑ x, z (M.step s x)) = (adjacency M *ᵥ z) s
    simp only [Matrix.mulVec, dotProduct, adjacency]
    rw [← sum_fiberwise_of_maps_to (fun x _ => mem_univ (M.step s x))]
    refine sum_congr rfl fun t _ => ?_
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr (by ext x; simp) fun x hx => ?_
    rw [(mem_filter.mp hx).2]

private theorem card_leastWords_eq_image {α : Type*} [Fintype α] [LinearOrder α]
    (value : List α → ℚ) (n : ℕ) :
    ((univ.filter fun w : Fin n → α => List.ofFn w ∈ leastWords value).card) =
      (univ.image fun w : Fin n → α => value (List.ofFn w)).card := by
  classical
  let I := univ.filter fun w : Fin n → α => List.ofFn w ∈ leastWords value
  let f (w : Fin n → α) := value (List.ofFn w)
  have hinj : Set.InjOn f I := by
    intro u hu v hv he
    have hu' := (mem_filter.mp hu).2
    have hv' := (mem_filter.mp hv).2
    change (¬ ∃ v, v.length = (List.ofFn u).length ∧ value v = f u ∧ v < List.ofFn u) at hu'
    change (¬ ∃ u, u.length = (List.ofFn v).length ∧ value u = f v ∧ u < List.ofFn v) at hv'
    rcases lt_trichotomy (List.ofFn u) (List.ofFn v) with h | h | h
    · exact (hv' ⟨_, by simp, he, h⟩).elim
    · exact List.ofFn_inj.mp h
    · exact (hu' ⟨_, by simp, he.symm, h⟩).elim
  have himage : I.image f = univ.image f := by
    refine le_antisymm (image_subset_image (filter_subset _ _)) ?_
    intro s hs
    obtain ⟨w, _, rfl⟩ := mem_image.mp hs
    let J := (univ.filter (fun u : Fin n → α => f u = f w)).image List.ofFn
    have hJ : J.Nonempty := ⟨List.ofFn w, mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, rfl⟩)⟩
    obtain ⟨u, hu, hmin⟩ := J.exists_min_image id hJ
    obtain ⟨u', hu', rfl⟩ := mem_image.mp hu
    apply mem_image.mpr
    refine ⟨u', mem_filter.mpr ⟨mem_univ _, ?_⟩, (mem_filter.mp hu').2⟩
    rintro ⟨v, hv, he, hlt⟩
    have hlen : v.length = n := by simpa using hv
    let v' (i : Fin n) := v[i.val]'(hlen ▸ i.isLt)
    have hv' : List.ofFn v' = v := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi _
        simp [v']
    have hmem : v ∈ J := by
      refine mem_image.mpr ⟨v', mem_filter.mpr ⟨mem_univ _, ?_⟩, hv'⟩
      unfold f
      rw [hv', he]
      exact (mem_filter.mp hu').2
    exact (not_lt_of_ge (hmin _ hmem)) hlt
  calc
    I.card = (I.image f).card := (card_image_of_injOn hinj).symm
    _ = _ := congrArg card himage

/-- The number of different length-`n` sums is given by integer matrix powers. -/
theorem card_blockSum_matrix {α : Type*} [Fintype α] [LinearOrder α] {a b K : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (score : α → ℤ)
    (hsize : ∀ x y, |((score x - score y : ℤ) : ℚ)| ≤ (1 - (a : ℚ) / b) * K) :
    ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (M : Matrix σ σ ℤ)
      (L : Matrix σ σ ℤ →ₗ[ℤ] ℤ),
      ∀ n : ℕ, L (M ^ n) = ((univ.image (fun w : Fin n → α =>
        blockSum ((a : ℚ) / b) ((List.ofFn w).map fun x => (score x : ℚ)))).card : ℤ) := by
  classical
  obtain ⟨σ, hσ, M, hM⟩ := leastWords_isRegular ha hb hab score hsize
  refine ⟨σ, hσ, Classical.decEq σ, adjacency M, countFunctional M, fun n => ?_⟩
  change (adjacency M ^ n *ᵥ acceptVector M) M.start = _
  rw [← card_acceptedWords, acceptedWords]
  change ((univ.filter fun w : Fin n → α => List.ofFn w ∈ M.accepts).card : ℤ) = _
  rw [hM, card_leastWords_eq_image]

private theorem blockSum_ofFn {n : ℕ} (r : ℚ) (w : Fin n → ℚ) :
    blockSum r (List.ofFn w) = ∑ j : Fin n, r ^ j.val * w j := by
  induction n with
  | zero => simp [blockSum]
  | succ n ih =>
    rw [List.ofFn_succ, blockSum, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ, mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring

namespace System

variable (S : System)

private abbrev PositiveScore := {q : S.scores // 0 < (S.weights q).toReal}

private instance : Fintype S.PositiveScore := Fintype.ofFinite _

private theorem prefixSupport_eq_image (n : ℕ) :
    S.prefixSupport n =
      univ.image (fun w : Fin n → S.PositiveScore => S.prefixSum n fun j => (w j).val) := by
  classical
  ext s
  constructor
  · intro hs
    have hpos := (mem_filter.mp hs).2
    obtain ⟨w, hw, hwpos⟩ : ∃ w ∈ univ.filter (fun w => S.prefixSum n w = s),
        0 < S.wordWeight n w := by
      by_contra! h
      exact hpos.not_ge (sum_nonpos h)
    have hp (j : Fin n) : 0 < (S.weights (w j)).toReal := by
      by_contra! hz
      have he := le_antisymm hz ENNReal.toReal_nonneg
      have hfalse : S.wordWeight n w = 0 :=
        prod_eq_zero (f := fun k : Fin n => (S.weights (w k)).toReal) (mem_univ j) he
      exact hwpos.ne' hfalse
    exact mem_image.mpr ⟨fun j => ⟨w j, hp j⟩, mem_univ _, (mem_filter.mp hw).2⟩
  · intro hs
    obtain ⟨w, _, rfl⟩ := mem_image.mp hs
    refine mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), ?_⟩
    apply lt_of_lt_of_le (b := S.wordWeight n fun j => (w j).val)
    · exact prod_pos (fun j _ => (w j).property)
    · apply single_le_sum (fun u _ => S.wordWeight_nonneg n u)
      exact mem_filter.mpr ⟨mem_univ _, rfl⟩

/-- The support cardinalities of the actual positive masses come from the
representative language, even when the input lists some zero-weight scores. -/
theorem prefixSupport_card_matrix :
    ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (M : Matrix σ σ ℤ)
      (L : Matrix σ σ ℤ →ₗ[ℤ] ℤ),
      ∀ n : ℕ, L (M ^ n) = ((S.prefixSupport n).card : ℤ) := by
  classical
  let score (q : S.PositiveScore) := (S.scaled_digit q.val).choose
  let r := (S.a : ℚ) / S.b
  have ha := Nat.zero_lt_of_lt S.one_lt_a
  have hb := ha.trans S.a_lt_b
  have hr : r < 1 := (div_lt_one (Nat.cast_pos.mpr hb)).mpr (Nat.cast_lt.mpr S.a_lt_b)
  let I : Finset (S.PositiveScore × S.PositiveScore) := univ
  let d (p : S.PositiveScore × S.PositiveScore) : ℚ := |((score p.1 - score p.2 : ℤ) : ℚ)|
  let A : ℚ := ∑ p ∈ I, d p
  obtain ⟨K, hK⟩ := exists_nat_gt (A / (1 - r))
  have hK' : A < (K : ℚ) * (1 - r) := (div_lt_iff₀ (sub_pos.mpr hr)).mp hK
  have hh (x y : S.PositiveScore) : |((score x - score y : ℤ) : ℚ)| ≤ (1 - r) * (K : ℚ) := by
    have hd (p : S.PositiveScore × S.PositiveScore) : 0 ≤ d p := abs_nonneg _
    change d (x, y) ≤ _
    calc
      d (x, y) ≤ A := single_le_sum (s := I) (f := d) (fun j _ => hd j)
        (show (x, y) ∈ I from mem_univ _)
      _ ≤ _ := by rw [mul_comm (1 - r)]; exact hK'.le
  obtain ⟨σ, hσ, hd, M, L, hL⟩ := card_blockSum_matrix ha hb S.coprime score hh
  refine ⟨σ, hσ, hd, M, L, fun n => ?_⟩
  rw [hL]
  congr 1
  let scaleBack (q : ℚ) : ℝ := (q : ℝ) / (S.scale : ℝ)
  let f (w : Fin n → S.PositiveScore) : ℚ := blockSum r ((List.ofFn w).map fun q => (score q : ℚ))
  have hf (w : Fin n → S.PositiveScore) : scaleBack (f w) =
      S.prefixSum n (fun j => (w j).val) := by
    have hs : (S.scale : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr S.scale_pos.ne'
    change ((blockSum r ((List.ofFn w).map fun q => (score q : ℚ)) : ℚ) : ℝ) / S.scale = _
    rw [List.map_ofFn, blockSum_ofFn, Rat.cast_sum, div_eq_iff hs, prefixSum, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    have hdigit := congrArg (fun q : ℚ => (q : ℝ)) (S.scaled_digit (w j).val).choose_spec
    push_cast at hdigit ⊢
    have hrCast : (r : ℝ) = S.r := by simp [r, System.r]
    simp only [hrCast, Function.comp_apply, Rat.cast_intCast]
    change (S.scale : ℝ) * (((w j).val : ℚ) : ℝ) = (score (w j) : ℝ) at hdigit
    rw [← hdigit]
    ring
  have hI : (univ.image f).image scaleBack = S.prefixSupport n := by
    rw [S.prefixSupport_eq_image, image_image]
    exact image_congr (fun w _ => hf w)
  have hi : Function.Injective scaleBack := fun x y hxy =>
    Rat.cast_injective ((div_left_inj' (Nat.cast_ne_zero.mpr S.scale_pos.ne')).mp hxy)
  rw [← hI, card_image_of_injective (univ.image f) hi]

end System
end
end RationalSelfSimilarMeasures
