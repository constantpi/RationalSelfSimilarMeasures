import RationalSelfSimilarMeasures.IntegerBaseModel
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Function.Floor

/-!
# Integer-base self-similar measures: fractional-part shift invariance and partition entropy rate

This module formalizes Main Lemma 2 (§7):
- Integer scaling `Y = (c / b) X = ∑_{j=0}^∞ b^{-(j+1)} A_j` and fractional part `Z = {Y}`;
- Shift invariance of `Z` under `T_b(z) = {b z}`;
- Partition entropy `E_n = H(⌊b^n Z⌋)` on the `b^n` half-open intervals `[k/b^n, (k+1)/b^n)`,
  satisfying `0 ≤ E_n ≤ n log b` and subadditivity `E_{n+m} ≤ E_n + E_m` (without independence);
- Uniform comparison `|E_n - H_n| ≤ C₀`, yielding
  `h = lim_{n→∞} E_n / n = inf_{n≥1} E_n / n`.
-/

open scoped BigOperators ENNReal
open Filter MeasureTheory Finset Topology

namespace RationalSelfSimilarMeasures

noncomputable section

/-! ### Finite-range random variable entropy on a probability space -/

namespace FiniteRVEntropy

/-- Point probability of `X = a` under `μ`. -/
def mass {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → α) (a : α) : ℝ :=
  (μ (X ⁻¹' {a})).toReal

/-- Shannon entropy of `X` over a finite superset `I` of its range. -/
def entropy {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (I : Finset α) (X : Ω → α) : ℝ :=
  ∑ a ∈ I, Real.negMulLog (mass μ X a)

theorem mass_nonneg {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → α) (a : α) :
    0 ≤ mass μ X a :=
  ENNReal.toReal_nonneg

theorem sum_mass_eq_one {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {I : Finset α} {X : Ω → α}
    (hmem : ∀ ω, X ω ∈ I) (hmeas : ∀ a ∈ I, MeasurableSet (X ⁻¹' {a})) :
    ∑ a ∈ I, mass μ X a = 1 := by
  have hfin : ∀ a ∈ I, μ (X ⁻¹' {a}) ≠ ⊤ := fun a _ => measure_ne_top μ _
  unfold mass
  rw [← ENNReal.toReal_sum hfin]
  have hdisj : Set.PairwiseDisjoint (I : Set α) (fun a => X ⁻¹' {a}) := by
    intro a _ b _ hab
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact hab (h1.symm.trans h2)
  have hunion : (⋃ a ∈ I, X ⁻¹' {a}) = Set.univ := by
    ext ω
    simp [hmem ω]
  rw [← measure_biUnion_finset hdisj hmeas, hunion, measure_univ, ENNReal.toReal_one]

theorem mass_le_one {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : Ω → α) (a : α) : mass μ X a ≤ 1 := by
  unfold mass
  have hle : μ (X ⁻¹' {a}) ≤ 1 := by
    calc
      μ (X ⁻¹' {a}) ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle

theorem entropy_nonneg {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (I : Finset α) (X : Ω → α) : 0 ≤ entropy μ I X :=
  sum_nonneg fun a _ => Real.negMulLog_nonneg (mass_nonneg μ X a) (mass_le_one (μ := μ) X a)

theorem entropy_le_log_card {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {I : Finset α} {X : Ω → α}
    (hmem : ∀ ω, X ω ∈ I) (hmeas : ∀ a ∈ I, MeasurableSet (X ⁻¹' {a})) :
    entropy μ I X ≤ Real.log (I.card : ℝ) := by
  have hsum := sum_mass_eq_one (μ := μ) hmem hmeas
  have hI : I.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty.mp hne, sum_empty] at hsum
    exact zero_ne_one hsum
  let k : ℝ := I.card
  have hk : 0 < k := Nat.cast_pos.mpr (card_pos.mpr hI)
  have wsum : ∑ _a ∈ I, k⁻¹ = 1 := by
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hk.ne']
  have hj := Real.concaveOn_negMulLog.le_map_sum (t := I) (w := fun _ => k⁻¹)
    (p := mass μ X) (fun _ _ => inv_nonneg.mpr hk.le) wsum (fun a _ => mass_nonneg μ X a)
  simp only [smul_eq_mul, ← mul_sum, hsum, mul_one] at hj
  change k⁻¹ * entropy μ I X ≤ Real.negMulLog k⁻¹ at hj
  rw [Real.negMulLog, Real.log_inv] at hj
  have hh := mul_le_mul_of_nonneg_left hj hk.le
  rw [← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul] at hh
  have hr : k * (-k⁻¹ * -Real.log k) = Real.log k := by field_simp [hk.ne']
  exact hr ▸ hh

theorem mass_fiber_sum {Ω α β : Type*} [MeasurableSpace Ω] [DecidableEq β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {I : Finset α} {X : Ω → α}
    (f : α → β) (hmem : ∀ ω, X ω ∈ I) (hmeas : ∀ a ∈ I, MeasurableSet (X ⁻¹' {a})) (b : β) :
    mass μ (f ∘ X) b = ∑ a ∈ I.filter (fun a => f a = b), mass μ X a := by
  let F := I.filter (fun a => f a = b)
  have hfin : ∀ a ∈ F, μ (X ⁻¹' {a}) ≠ ⊤ := fun a _ => measure_ne_top μ _
  unfold mass
  rw [← ENNReal.toReal_sum hfin]
  have hdisj : Set.PairwiseDisjoint (F : Set α) (fun a => X ⁻¹' {a}) := by
    intro a _ a' _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact hne (h1.symm.trans h2)
  have hmeasF : ∀ a ∈ F, MeasurableSet (X ⁻¹' {a}) := fun a ha => hmeas a (mem_filter.mp ha).1
  have hunion : (⋃ a ∈ F, X ⁻¹' {a}) = (f ∘ X) ⁻¹' {b} := by
    ext ω
    simp [F, hmem ω]
  rw [← measure_biUnion_finset hdisj hmeasF, hunion]

theorem entropy_comp_le {Ω α β : Type*} [MeasurableSpace Ω] [DecidableEq β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {I : Finset α} {J : Finset β} {X : Ω → α}
    (f : α → β) (hmem : ∀ ω, X ω ∈ I) (hmap : ∀ a ∈ I, f a ∈ J)
    (hmeas : ∀ a ∈ I, MeasurableSet (X ⁻¹' {a})) :
    entropy μ J (f ∘ X) ≤ entropy μ I X := by
  have hnegMulLog_sum : ∀ (s : Finset α) (w : α → ℝ), (∀ a ∈ s, 0 ≤ w a) →
      Real.negMulLog (∑ a ∈ s, w a) ≤ ∑ a ∈ s, Real.negMulLog (w a) := by
    intro s w hw
    let W := ∑ a ∈ s, w a
    change Real.negMulLog W ≤ _
    calc
      Real.negMulLog W = ∑ a ∈ s, -w a * Real.log W := by
        rw [← sum_mul, sum_neg_distrib]; rfl
      _ ≤ _ := sum_le_sum fun a ha => ?_
    change -w a * Real.log W ≤ -w a * Real.log (w a)
    by_cases hz : w a = 0
    · simp [hz]
    have hpos : 0 < w a := lt_of_le_of_ne (hw a ha) (Ne.symm hz)
    exact mul_le_mul_of_nonpos_left (Real.log_le_log hpos (single_le_sum hw ha))
      (neg_nonpos.mpr hpos.le)
  unfold entropy
  calc
    ∑ b ∈ J, Real.negMulLog (mass μ (f ∘ X) b)
        = ∑ b ∈ J, Real.negMulLog (∑ a ∈ I.filter (fun a => f a = b), mass μ X a) := by
          refine sum_congr rfl fun b _ => ?_
          rw [mass_fiber_sum f hmem hmeas b]
    _ ≤ ∑ b ∈ J, ∑ a ∈ I.filter (fun a => f a = b), Real.negMulLog (mass μ X a) :=
          sum_le_sum fun b _ => hnegMulLog_sum _ _ fun a _ => mass_nonneg μ X a
    _ = ∑ a ∈ I, Real.negMulLog (mass μ X a) :=
          sum_fiberwise_of_maps_to hmap _

theorem entropy_comp_eq_of_injOn {Ω α β : Type*} [MeasurableSpace Ω] [DecidableEq β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {I : Finset α} {J : Finset β} {X : Ω → α}
    (f : α → β) (hmem : ∀ ω, X ω ∈ I) (hmap : ∀ a ∈ I, f a ∈ J)
    (hinj : Set.InjOn f I) (hmeas : ∀ a ∈ I, MeasurableSet (X ⁻¹' {a})) :
    entropy μ J (f ∘ X) = entropy μ I X := by
  have hmass_eq : ∀ b ∈ J, mass μ (f ∘ X) b =
      ∑ a ∈ I.filter (fun a => f a = b), mass μ X a := fun b _ => mass_fiber_sum f hmem hmeas b
  unfold entropy
  rw [← sum_fiberwise_of_maps_to hmap (fun a => Real.negMulLog (mass μ X a))]
  refine sum_congr rfl fun b hb => ?_
  rw [hmass_eq b hb]
  by_cases hne : (I.filter (fun a => f a = b)).Nonempty
  · obtain ⟨a₀, ha₀⟩ := hne
    have hsing : I.filter (fun a => f a = b) = {a₀} := by
      ext a
      simp only [mem_filter, mem_singleton]
      constructor
      · intro ⟨haI, hfa⟩
        exact hinj haI (mem_filter.mp ha₀).1 (hfa.trans (mem_filter.mp ha₀).2.symm)
      · rintro rfl
        exact mem_filter.mp ha₀
    rw [hsing, sum_singleton, sum_singleton]
  · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty, sum_empty, Real.negMulLog_zero]

/-- Subadditivity of joint Shannon entropy `H(X, Y) ≤ H(X) + H(Y)` for ANY pair of
finite-range random variables (no independence assumed). -/
theorem entropy_prod_le {Ω α β : Type*} [MeasurableSpace Ω] [DecidableEq α] [DecidableEq β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {I : Finset α} {J : Finset β}
    {X : Ω → α} {Y : Ω → β}
    (hX : ∀ ω, X ω ∈ I) (hY : ∀ ω, Y ω ∈ J)
    (hmeasX : ∀ a ∈ I, MeasurableSet (X ⁻¹' {a}))
    (hmeasY : ∀ b ∈ J, MeasurableSet (Y ⁻¹' {b})) :
    entropy μ (I ×ˢ J) (fun ω => (X ω, Y ω)) ≤ entropy μ I X + entropy μ J Y := by
  let XY : Ω → α × β := fun ω => (X ω, Y ω)
  have hmemXY : ∀ ω, XY ω ∈ I ×ˢ J := fun ω => mem_product.mpr ⟨hX ω, hY ω⟩
  have hmeasXY : ∀ ab ∈ I ×ˢ J, MeasurableSet (XY ⁻¹' {ab}) := by
    intro ab hab
    have heq : XY ⁻¹' {ab} = X ⁻¹' {ab.1} ∩ Y ⁻¹' {ab.2} := by
      ext ω; simp [XY, Prod.ext_iff]
    rw [heq]
    exact (hmeasX ab.1 (mem_product.mp hab).1).inter (hmeasY ab.2 (mem_product.mp hab).2)
  have hmargX : ∀ a ∈ I, mass μ X a = ∑ b ∈ J, mass μ XY (a, b) := by
    intro a ha
    have h1 := mass_fiber_sum (μ := μ) (I := I ×ˢ J) (X := XY) Prod.fst hmemXY hmeasXY a
    change mass μ X a = _ at h1
    rw [h1]
    refine sum_nbij (fun b => (a, b)) ?_ ?_ ?_ ?_ |>.symm
    · intro b hb; exact mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, rfl⟩
    · intro b₁ _ b₂ _ h; exact (Prod.mk.inj h).2
    · intro ab hab
      rcases mem_filter.mp hab with ⟨hab_prod, hab_eq⟩
      exact ⟨ab.2, (mem_product.mp hab_prod).2, Prod.ext hab_eq.symm rfl⟩
    · intro b _; rfl
  have hmargY : ∀ b ∈ J, mass μ Y b = ∑ a ∈ I, mass μ XY (a, b) := by
    intro b hb
    have h1 := mass_fiber_sum (μ := μ) (I := I ×ˢ J) (X := XY) Prod.snd hmemXY hmeasXY b
    change mass μ Y b = _ at h1
    rw [h1]
    refine sum_nbij (fun a => (a, b)) ?_ ?_ ?_ ?_ |>.symm
    · intro a ha; exact mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, rfl⟩
    · intro a₁ _ a₂ _ h; exact (Prod.mk.inj h).1
    · intro ab hab
      rcases mem_filter.mp hab with ⟨hab_prod, hab_eq⟩
      exact ⟨ab.1, (mem_product.mp hab_prod).1, Prod.ext rfl hab_eq.symm⟩
    · intro a _; rfl
  -- Pointwise KL inequality: `p(a,b) * (log(pX(a) pY(b)) - log p(a,b)) ≤ pX(a) pY(b) - p(a,b)`.
  have hpt : ∀ ab ∈ I ×ˢ J,
      mass μ XY ab * (Real.log (mass μ X ab.1) + Real.log (mass μ Y ab.2)) -
        mass μ XY ab * Real.log (mass μ XY ab) ≤
      mass μ X ab.1 * mass μ Y ab.2 - mass μ XY ab := by
    intro ab hab
    have hp_nn : 0 ≤ mass μ XY ab := mass_nonneg μ XY ab
    have hpx_nn : 0 ≤ mass μ X ab.1 := mass_nonneg μ X ab.1
    have hpy_nn : 0 ≤ mass μ Y ab.2 := mass_nonneg μ Y ab.2
    rcases hp_nn.eq_or_lt with hp0 | hp_pos
    · rw [← hp0]
      simp [mul_nonneg hpx_nn hpy_nn]
    · have hpx_pos : 0 < mass μ X ab.1 := by
        rw [hmargX ab.1 (mem_product.mp hab).1]
        exact hp_pos.trans_le (single_le_sum (fun b _ => mass_nonneg μ XY (ab.1, b))
          (mem_product.mp hab).2)
      have hpy_pos : 0 < mass μ Y ab.2 := by
        rw [hmargY ab.2 (mem_product.mp hab).2]
        exact hp_pos.trans_le (single_le_sum (fun a _ => mass_nonneg μ XY (a, ab.2))
          (mem_product.mp hab).1)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos hpx_pos hpy_pos) hp_pos)
      rw [Real.log_div (mul_pos hpx_pos hpy_pos).ne' hp_pos.ne',
        Real.log_mul hpx_pos.ne' hpy_pos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
      have hrhs : mass μ XY ab * (mass μ X ab.1 * mass μ Y ab.2 / mass μ XY ab - 1) =
          mass μ X ab.1 * mass μ Y ab.2 - mass μ XY ab := by
        field_simp [hp_pos.ne']
      linarith
  have hsum_le := sum_le_sum hpt
  have hrhs_zero : ∑ ab ∈ I ×ˢ J, (mass μ X ab.1 * mass μ Y ab.2 - mass μ XY ab) = 0 := by
    rw [sum_sub_distrib, sum_product, ← sum_mul_sum, sum_mass_eq_one hX hmeasX,
      sum_mass_eq_one hY hmeasY, mul_one, sum_mass_eq_one hmemXY hmeasXY, sub_self]
  rw [hrhs_zero] at hsum_le
  -- Rewrite the LHS sum as `entropy(X, Y) - entropy(X) - entropy(Y)`.
  have hlhs_eq :
      ∑ ab ∈ I ×ˢ J, (mass μ XY ab * (Real.log (mass μ X ab.1) + Real.log (mass μ Y ab.2)) -
          mass μ XY ab * Real.log (mass μ XY ab)) =
        entropy μ (I ×ˢ J) XY - entropy μ I X - entropy μ J Y := by
    have h1 : ∑ ab ∈ I ×ˢ J, mass μ XY ab * Real.log (mass μ X ab.1) = -entropy μ I X := by
      rw [sum_product]
      simp only [← sum_mul]
      unfold entropy
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun a ha => ?_
      rw [← hmargX a ha, Real.negMulLog]
      ring
    have h2 : ∑ ab ∈ I ×ˢ J, mass μ XY ab * Real.log (mass μ Y ab.2) = -entropy μ J Y := by
      rw [sum_product_right]
      simp only [← sum_mul]
      unfold entropy
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun b hb => ?_
      rw [← hmargY b hb, Real.negMulLog]
      ring
    have h3 : ∑ ab ∈ I ×ˢ J, (-(mass μ XY ab * Real.log (mass μ XY ab))) =
        entropy μ (I ×ˢ J) XY := by
      unfold entropy
      refine sum_congr rfl fun ab _ => ?_
      rw [Real.negMulLog]; ring
    have hsplit : ∑ ab ∈ I ×ˢ J,
        (mass μ XY ab * (Real.log (mass μ X ab.1) + Real.log (mass μ Y ab.2)) -
          mass μ XY ab * Real.log (mass μ XY ab)) =
        (∑ ab ∈ I ×ˢ J, mass μ XY ab * Real.log (mass μ X ab.1)) +
        (∑ ab ∈ I ×ˢ J, mass μ XY ab * Real.log (mass μ Y ab.2)) +
        (∑ ab ∈ I ×ˢ J, -(mass μ XY ab * Real.log (mass μ XY ab))) := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun ab _ => by ring
    rw [hsplit, h1, h2, h3]
    ring
  linarith

/-- Adding a finite-range integer perturbation `A` changes Shannon entropy by at most `log |J|`. -/
theorem abs_entropy_add_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {I J K : Finset ℤ} {X A : Ω → ℤ}
    (hX : ∀ ω, X ω ∈ I) (hA : ∀ ω, A ω ∈ J) (hXA : ∀ ω, X ω + A ω ∈ K)
    (hmeasX : ∀ z ∈ I, MeasurableSet (X ⁻¹' {z}))
    (hmeasA : ∀ z ∈ J, MeasurableSet (A ⁻¹' {z}))
    (hmeasXA : ∀ z ∈ K, MeasurableSet ((fun ω => X ω + A ω) ⁻¹' {z})) :
    |entropy μ K (fun ω => X ω + A ω) - entropy μ I X| ≤ Real.log (J.card : ℝ) := by
  have hA_ent : entropy μ J A ≤ Real.log (J.card : ℝ) := entropy_le_log_card hA hmeasA
  have h1 : entropy μ K (fun ω => X ω + A ω) ≤ entropy μ I X + Real.log (J.card : ℝ) := by
    let XA_pair : Ω → ℤ × ℤ := fun ω => (X ω, A ω)
    have hpair_mem : ∀ ω, XA_pair ω ∈ I ×ˢ J := fun ω => mem_product.mpr ⟨hX ω, hA ω⟩
    have hpair_meas : ∀ ab ∈ I ×ˢ J, MeasurableSet (XA_pair ⁻¹' {ab}) := by
      intro ab hab
      have : XA_pair ⁻¹' {ab} = X ⁻¹' {ab.1} ∩ A ⁻¹' {ab.2} := by ext ω; simp [XA_pair, Prod.ext_iff]
      rw [this]
      exact (hmeasX ab.1 (mem_product.mp hab).1).inter (hmeasA ab.2 (mem_product.mp hab).2)
    -- Map `(x, a) ↦ x + a` onto `I.image (...) ∪ K`; even simpler, restrict to `K` via `K ∪ ...`:
    let K' := K ∪ (I ×ˢ J).image (fun ab => ab.1 + ab.2)
    have hK_eq : entropy μ K (fun ω => X ω + A ω) = entropy μ K' (fun ω => X ω + A ω) := by
      unfold entropy
      refine sum_subset subset_union_left fun z _ hz => ?_
      have hempty : (fun ω => X ω + A ω) ⁻¹' {z} = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro heq
        exact hz (heq ▸ hXA ω)
      simp [mass, hempty]
    rw [hK_eq]
    have hcomp : entropy μ K' ((fun ab : ℤ × ℤ => ab.1 + ab.2) ∘ XA_pair) ≤
        entropy μ (I ×ˢ J) XA_pair :=
      entropy_comp_le (fun ab : ℤ × ℤ => ab.1 + ab.2) hpair_mem
        (fun ab hab => mem_union_right K (mem_image_of_mem _ hab)) hpair_meas
    exact hcomp.trans ((entropy_prod_le hX hA hmeasX hmeasA).trans (by linarith))
  have h2 : entropy μ I X ≤ entropy μ K (fun ω => X ω + A ω) + Real.log (J.card : ℝ) := by
    let Y : Ω → ℤ := fun ω => X ω + A ω
    let YA_pair : Ω → ℤ × ℤ := fun ω => (Y ω, A ω)
    have hpair_mem : ∀ ω, YA_pair ω ∈ K ×ˢ J := fun ω => mem_product.mpr ⟨hXA ω, hA ω⟩
    have hpair_meas : ∀ ab ∈ K ×ˢ J, MeasurableSet (YA_pair ⁻¹' {ab}) := by
      intro ab hab
      have : YA_pair ⁻¹' {ab} = Y ⁻¹' {ab.1} ∩ A ⁻¹' {ab.2} := by ext ω; simp [YA_pair, Prod.ext_iff]
      rw [this]
      exact (hmeasXA ab.1 (mem_product.mp hab).1).inter (hmeasA ab.2 (mem_product.mp hab).2)
    let I' := I ∪ (K ×ˢ J).image (fun ab => ab.1 - ab.2)
    have hI_eq : entropy μ I X = entropy μ I' X := by
      unfold entropy
      refine sum_subset subset_union_left fun z _ hz => ?_
      have hempty : X ⁻¹' {z} = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro heq
        exact hz (heq ▸ hX ω)
      simp [mass, hempty]
    have hX_eq : X = (fun ab : ℤ × ℤ => ab.1 - ab.2) ∘ YA_pair := by
      ext ω; simp [YA_pair, Y]
    have hcomp : entropy μ I' X ≤ entropy μ (K ×ˢ J) YA_pair := by
      conv_lhs => rw [hX_eq]
      exact entropy_comp_le (fun ab : ℤ × ℤ => ab.1 - ab.2) hpair_mem
        (fun ab hab => mem_union_right I (mem_image_of_mem _ hab)) hpair_meas
    have hprod : entropy μ (K ×ˢ J) YA_pair ≤ entropy μ K Y + entropy μ J A :=
      entropy_prod_le hXA hA hmeasXA hmeasA
    exact hI_eq.le.trans (hcomp.trans (hprod.trans (by linarith)))
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end FiniteRVEntropy

/-! ### Fractional-part process and partition entropy for `IntegerBaseSystem` -/

namespace IntegerBaseSystem

variable (S : IntegerBaseSystem)

/-- Scaled random variable `Y = (c / b) X = ∑_{j=0}^∞ b^{-(j+1)} A_j`. -/
def scaledSum (d : ℕ → S.scores) : ℝ :=
  ((S.scale : ℝ) / S.b) * S.randomSum d

theorem measurable_scaledSum : Measurable S.scaledSum :=
  measurable_const.mul S.measurable_randomSum

/-- Law of `Y = (c / b) X`. -/
def scaledLaw : Measure ℝ := S.scoreMeasure.map S.scaledSum

instance : IsProbabilityMeasure S.scaledLaw :=
  Measure.isProbabilityMeasure_map S.measurable_scaledSum.aemeasurable

theorem scaledLaw_eq_map_law :
    S.scaledLaw = S.law.map (fun x => ((S.scale : ℝ) / S.b) * x) := by
  unfold scaledLaw law scaledSum
  rw [Measure.map_map (by fun_prop) S.measurable_randomSum]
  rfl

/-- Uniform bound on `|Y|`. -/
def scaledBound : ℝ := ((S.scale : ℝ) / S.b) * S.prefixBound

theorem scaledSum_abs_le (d : ℕ → S.scores) : |S.scaledSum d| ≤ S.scaledBound := by
  unfold scaledSum scaledBound
  rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left (S.randomSum_abs_le d)
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- Fractional part `Z = {Y}`. -/
def fractVar (d : ℕ → S.scores) : ℝ := Int.fract (S.scaledSum d)

theorem measurable_fractVar : Measurable S.fractVar :=
  S.measurable_scaledSum.fract

/-- Law of the fractional part `Z = {Y}`. -/
def fractLaw : Measure ℝ := S.scaledLaw.map Int.fract

instance : IsProbabilityMeasure S.fractLaw :=
  Measure.isProbabilityMeasure_map measurable_id.fract.aemeasurable

theorem fractLaw_eq_map_scoreMeasure : S.fractLaw = S.scoreMeasure.map S.fractVar := by
  have hmf : Measurable (Int.fract : ℝ → ℝ) := measurable_id.fract
  unfold fractLaw scaledLaw fractVar
  rw [Measure.map_map hmf S.measurable_scaledSum]
  rfl

theorem fractLaw_Ico_zero_one : S.fractLaw (Set.Ico 0 1) = 1 := by
  rw [S.fractLaw_eq_map_scoreMeasure, Measure.map_apply S.measurable_fractVar measurableSet_Ico]
  have hpre : S.fractVar ⁻¹' Set.Ico 0 1 = Set.univ := by
    ext d
    simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_univ, iff_true]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  rw [hpre, measure_univ]

/-- The integer-base shift map `T_b(z) = {b z}`. -/
def Tb (z : ℝ) : ℝ := Int.fract ((S.b : ℝ) * z)

theorem measurable_Tb : Measurable S.Tb :=
  (measurable_const.mul measurable_id).fract

private theorem fract_nat_mul_fract (m : ℕ) (y : ℝ) :
    Int.fract ((m : ℝ) * Int.fract y) = Int.fract ((m : ℝ) * y) := by
  have h : (m : ℝ) * Int.fract y = (m : ℝ) * y + ((-((m : ℤ) * ⌊y⌋) : ℤ) : ℝ) := by
    rw [Int.fract]; push_cast; ring
  rw [h, Int.fract_add_intCast]

theorem scaledSum_split (n : ℕ) (d : ℕ → S.scores) :
    (S.b : ℝ) ^ n * S.scaledSum d =
      (S.prefixInt n (S.prefixWord n d) : ℝ) + S.scaledSum (S.tail n d) := by
  have hb0 : (S.b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr S.b_pos.ne'
  unfold scaledSum
  rw [S.randomSum_split n d]
  have hrpow : S.r ^ n = ((S.b : ℝ) ^ n)⁻¹ := by rw [r, one_div, inv_pow]
  rw [hrpow]
  cases n with
  | zero =>
    simp [prefixSum, prefixInt]
  | succ m =>
    have hpow_succ : (S.b : ℝ) ^ (m + 1) * ((S.scale : ℝ) / S.b) =
        (S.scale : ℝ) * (S.b : ℝ) ^ m := by
      rw [pow_succ]; field_simp [hb0]
    have h1 : (S.b : ℝ) ^ (m + 1) * (((S.scale : ℝ) / S.b) *
        (S.prefixSum (m + 1) (S.prefixWord (m + 1) d) +
          ((S.b : ℝ) ^ (m + 1))⁻¹ * S.randomSum (S.tail (m + 1) d))) =
        ((S.scale : ℝ) * (S.b : ℝ) ^ m * S.prefixSum (m + 1) (S.prefixWord (m + 1) d)) +
          ((S.scale : ℝ) / S.b) * S.randomSum (S.tail (m + 1) d) := by
      have hne : (S.b : ℝ) ^ (m + 1) ≠ 0 := pow_ne_zero _ hb0
      field_simp [hb0, hne]
      ring
    rw [h1]
    have hint := S.prefixInt_cast_eq (m + 1) (S.prefixWord (m + 1) d)
    simp only [Nat.add_sub_cancel] at hint
    rw [hint]

theorem scaledSum_step (d : ℕ → S.scores) :
    (S.b : ℝ) * S.scaledSum d = (S.intDigit (d 0) : ℝ) + S.scaledSum (S.tail 1 d) := by
  have h := S.scaledSum_split 1 d
  simpa [prefixInt, prefixWord] using h

theorem Tb_fractVar (d : ℕ → S.scores) : S.Tb (S.fractVar d) = S.fractVar (S.tail 1 d) := by
  unfold Tb fractVar
  rw [fract_nat_mul_fract, S.scaledSum_step d, Int.fract_intCast_add]

/-- **Shift invariance (§7.2)**: `T_b(Z)` has the same law as `Z`. -/
theorem map_Tb_fractLaw : S.fractLaw.map S.Tb = S.fractLaw := by
  rw [S.fractLaw_eq_map_scoreMeasure, Measure.map_map S.measurable_Tb S.measurable_fractVar]
  have hcomp : S.Tb ∘ S.fractVar = S.fractVar ∘ S.tail 1 := funext S.Tb_fractVar
  rw [hcomp, ← Measure.map_map S.measurable_fractVar (S.measurable_tail 1), S.map_tail 1]

theorem map_Tb_iterate_fractLaw (n : ℕ) : S.fractLaw.map (S.Tb^[n]) = S.fractLaw := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ', ← Measure.map_map S.measurable_Tb (S.measurable_Tb.iterate n),
      ih, S.map_Tb_fractLaw]

theorem Tb_iterate_eq_fract_pow_mul (n : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    S.Tb^[n] z = Int.fract ((S.b : ℝ) ^ n * z) := by
  induction n with
  | zero =>
    simp [Int.fract_eq_self.mpr ⟨hz0, hz1⟩]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold Tb
    rw [fract_nat_mul_fract, ← mul_assoc, pow_succ']

/-! ### Partition of `[0, 1)` into `b^n` half-open intervals and its entropy `E_n` (§7.3) -/

/-- The `k`-th `b`-adic half-open interval `[k / b^n, (k + 1) / b^n)`. -/
def cellInterval (n : ℕ) (k : Fin (S.b ^ n)) : Set ℝ :=
  Set.Ico ((k.val : ℝ) / (S.b : ℝ) ^ n) (((k.val : ℝ) + 1) / (S.b : ℝ) ^ n)

/-- Cell probability `Pr(Z ∈ [k / b^n, (k + 1) / b^n))`. -/
def cellProb (n : ℕ) (k : Fin (S.b ^ n)) : ℝ :=
  (S.fractLaw (S.cellInterval n k)).toReal

/-- Partition entropy `E_n = H(⌊b^n Z⌋)`. -/
def partEntropy (n : ℕ) : ℝ :=
  ∑ k : Fin (S.b ^ n), Real.negMulLog (S.cellProb n k)

/-- Integer cell index `⌊b^n z⌋₊` as an element of `Fin (b^n)` (clipped for `z ∉ [0, 1)`). -/
def cellIndex (n : ℕ) (z : ℝ) : Fin (S.b ^ n) :=
  if h : ⌊(S.b : ℝ) ^ n * z⌋₊ < S.b ^ n then ⟨⌊(S.b : ℝ) ^ n * z⌋₊, h⟩
  else ⟨0, pow_pos S.b_pos n⟩

theorem cellIndex_val_of_Ico (n : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    (S.cellIndex n z).val = ⌊(S.b : ℝ) ^ n * z⌋₊ := by
  have hlt : ⌊(S.b : ℝ) ^ n * z⌋₊ < S.b ^ n := by
    rw [Nat.floor_lt (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hz0)]
    have hbn : (0 : ℝ) < (S.b : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr S.b_pos) n
    simpa [Nat.cast_pow] using mul_lt_mul_of_pos_left hz1 hbn
  simp [cellIndex, hlt]

theorem cellIndex_preimage_eq_cellInterval (n : ℕ) (k : Fin (S.b ^ n)) :
    S.cellIndex n ⁻¹' {k} ∩ Set.Ico 0 1 = S.cellInterval n k := by
  have hbn : (0 : ℝ) < (S.b : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr S.b_pos) n
  ext z
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico, cellInterval]
  constructor
  · rintro ⟨hk, hz0, hz1⟩
    have hv : ⌊(S.b : ℝ) ^ n * z⌋₊ = k.val := by
      have := congrArg Fin.val hk
      rwa [S.cellIndex_val_of_Ico n hz0 hz1] at this
    have hnn : 0 ≤ (S.b : ℝ) ^ n * z := mul_nonneg hbn.le hz0
    have hle : (k.val : ℝ) ≤ (S.b : ℝ) ^ n * z := hv ▸ Nat.floor_le hnn
    have hlt : (S.b : ℝ) ^ n * z < (k.val : ℝ) + 1 := hv ▸ Nat.lt_floor_add_one _
    exact ⟨(div_le_iff₀ hbn).mpr (by linarith), (lt_div_iff₀ hbn).mpr (by linarith)⟩
  · rintro ⟨hlo, hhi⟩
    have hz0 : 0 ≤ z := (div_nonneg (Nat.cast_nonneg _) hbn.le).trans hlo
    have hz1 : z < 1 := by
      refine hhi.trans_le ?_
      rw [div_le_one hbn]
      have : k.val + 1 ≤ S.b ^ n := k.isLt
      exact_mod_cast this
    refine ⟨?_, hz0, hz1⟩
    apply Fin.ext
    rw [S.cellIndex_val_of_Ico n hz0 hz1]
    have h1 : (k.val : ℝ) ≤ (S.b : ℝ) ^ n * z := by
      have := (div_le_iff₀ hbn).mp hlo; linarith
    have h2 : (S.b : ℝ) ^ n * z < (k.val : ℝ) + 1 := by
      have := (lt_div_iff₀ hbn).mp hhi; linarith
    exact (Nat.floor_eq_iff (mul_nonneg hbn.le hz0)).mpr ⟨h1, h2⟩

theorem measurable_cellIndex (n : ℕ) : Measurable (S.cellIndex n) := by
  have hfl : Measurable (fun z : ℝ => ⌊(S.b : ℝ) ^ n * z⌋₊) :=
    (measurable_const.mul measurable_id).nat_floor
  refine measurable_to_countable' fun k => ?_
  have hset : S.cellIndex n ⁻¹' {k} =
      ({z : ℝ | ⌊(S.b : ℝ) ^ n * z⌋₊ < S.b ^ n} ∩ {z : ℝ | ⌊(S.b : ℝ) ^ n * z⌋₊ = k.val}) ∪
      ({z : ℝ | ¬ ⌊(S.b : ℝ) ^ n * z⌋₊ < S.b ^ n} ∩ {z : ℝ | 0 = k.val}) := by
    ext z
    by_cases h : ⌊(S.b : ℝ) ^ n * z⌋₊ < S.b ^ n
    · simp [cellIndex, h, Fin.ext_iff]
    · simp [cellIndex, h, Fin.ext_iff, le_of_not_gt h]
  rw [hset]
  exact ((measurableSet_lt hfl measurable_const).inter
      (measurableSet_eq_fun hfl measurable_const)).union
    ((measurableSet_lt hfl measurable_const).compl.inter (MeasurableSet.const _))

theorem cellProb_eq_rvMass (n : ℕ) (k : Fin (S.b ^ n)) :
    S.cellProb n k = FiniteRVEntropy.mass S.fractLaw (S.cellIndex n) k := by
  unfold cellProb FiniteRVEntropy.mass
  congr 1
  have hfull : S.fractLaw (Set.Ico (0 : ℝ) 1)ᶜ = 0 := by
    have h := measure_add_measure_compl (μ := S.fractLaw) (s := Set.Ico (0 : ℝ) 1) measurableSet_Ico
    rw [S.fractLaw_Ico_zero_one, measure_univ] at h
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa using h)
  have heq : S.fractLaw (S.cellIndex n ⁻¹' {k}) =
      S.fractLaw (S.cellIndex n ⁻¹' {k} ∩ Set.Ico 0 1) := by
    have h := measure_inter_add_sdiff (μ := S.fractLaw) (S.cellIndex n ⁻¹' {k})
      (t := Set.Ico (0 : ℝ) 1) measurableSet_Ico
    have hdiff0 : S.fractLaw (S.cellIndex n ⁻¹' {k} \ Set.Ico 0 1) = 0 :=
      measure_mono_null (fun _ hx => hx.2) hfull
    rw [hdiff0, add_zero] at h
    exact h.symm
  rw [heq, S.cellIndex_preimage_eq_cellInterval n k]

theorem partEntropy_eq_rvEntropy (n : ℕ) :
    S.partEntropy n = FiniteRVEntropy.entropy S.fractLaw univ (S.cellIndex n) := by
  unfold partEntropy FiniteRVEntropy.entropy
  refine sum_congr rfl fun k _ => ?_
  rw [S.cellProb_eq_rvMass n k]

theorem sum_cellProb (n : ℕ) : ∑ k : Fin (S.b ^ n), S.cellProb n k = 1 := by
  simp_rw [S.cellProb_eq_rvMass n]
  exact FiniteRVEntropy.sum_mass_eq_one (fun _ => mem_univ _)
    (fun k _ => S.measurable_cellIndex n (measurableSet_singleton k))

theorem cellProb_nonneg (n : ℕ) (k : Fin (S.b ^ n)) : 0 ≤ S.cellProb n k :=
  ENNReal.toReal_nonneg

theorem partEntropy_nonneg (n : ℕ) : 0 ≤ S.partEntropy n := by
  rw [S.partEntropy_eq_rvEntropy n]
  exact FiniteRVEntropy.entropy_nonneg _ _

/-- `E_n ≤ n log b` for every `n`. -/
theorem partEntropy_le (n : ℕ) : S.partEntropy n ≤ (n : ℝ) * Real.log S.b := by
  rw [S.partEntropy_eq_rvEntropy n]
  have h := FiniteRVEntropy.entropy_le_log_card (μ := S.fractLaw) (I := univ) (X := S.cellIndex n)
    (fun _ => mem_univ _) (fun k _ => S.measurable_cellIndex n (measurableSet_singleton k))
  simpa [Fintype.card_fin, Nat.cast_pow, Real.log_pow] using h

/-- Exact decomposition `K_{n+m}(z) = b^m K_n(z) + K_m(T_b^n z)` for `z ∈ [0, 1)`. -/
theorem cellIndex_add_eq (n m : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    (S.cellIndex (n + m) z).val =
      S.b ^ m * (S.cellIndex n z).val + (S.cellIndex m (S.Tb^[n] z)).val := by
  have hTb0 : 0 ≤ S.Tb^[n] z := by
    rw [S.Tb_iterate_eq_fract_pow_mul n hz0 hz1]; exact Int.fract_nonneg _
  have hTb1 : S.Tb^[n] z < 1 := by
    rw [S.Tb_iterate_eq_fract_pow_mul n hz0 hz1]; exact Int.fract_lt_one _
  rw [S.cellIndex_val_of_Ico (n + m) hz0 hz1, S.cellIndex_val_of_Ico n hz0 hz1,
    S.cellIndex_val_of_Ico m hTb0 hTb1, S.Tb_iterate_eq_fract_pow_mul n hz0 hz1]
  have hdecomp : (S.b : ℝ) ^ (n + m) * z =
      (S.b : ℝ) ^ m * Int.fract ((S.b : ℝ) ^ n * z) +
        ((S.b ^ m * ⌊(S.b : ℝ) ^ n * z⌋₊ : ℕ) : ℝ) := by
    have hfl : (S.b : ℝ) ^ n * z = (⌊(S.b : ℝ) ^ n * z⌋₊ : ℝ) +
        Int.fract ((S.b : ℝ) ^ n * z) := by
      have hcast : ((⌊(S.b : ℝ) ^ n * z⌋₊ : ℤ) : ℝ) = (⌊(S.b : ℝ) ^ n * z⌋ : ℝ) := by
        rw [Int.natCast_floor_eq_floor (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hz0)]
      rw [Int.fract]
      push_cast at hcast
      linarith
    calc
      (S.b : ℝ) ^ (n + m) * z = (S.b : ℝ) ^ m * ((S.b : ℝ) ^ n * z) := by
        rw [pow_add]; ring
      _ = (S.b : ℝ) ^ m * ((⌊(S.b : ℝ) ^ n * z⌋₊ : ℝ) + Int.fract ((S.b : ℝ) ^ n * z)) :=
        congrArg ((S.b : ℝ) ^ m * ·) hfl
      _ = (S.b : ℝ) ^ m * Int.fract ((S.b : ℝ) ^ n * z) +
            ((S.b ^ m * ⌊(S.b : ℝ) ^ n * z⌋₊ : ℕ) : ℝ) := by
        push_cast; ring
  rw [hdecomp, Nat.floor_add_natCast (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Int.fract_nonneg _)),
    add_comm]

/-- **Subadditivity of partition entropy (§7.3)**: `E_{n+m} ≤ E_n + E_m` without independence. -/
theorem partEntropy_subadditive : Subadditive S.partEntropy := by
  intro n m
  -- Work on `scoreMeasure` where `Z = fractVar d ∈ [0, 1)` holds everywhere.
  have hrv_eq (k : ℕ) : S.partEntropy k =
      FiniteRVEntropy.entropy S.scoreMeasure univ (fun d => S.cellIndex k (S.fractVar d)) := by
    rw [S.partEntropy_eq_rvEntropy k]
    unfold FiniteRVEntropy.entropy FiniteRVEntropy.mass
    refine sum_congr rfl fun j _ => ?_
    rw [S.fractLaw_eq_map_scoreMeasure, Measure.map_apply S.measurable_fractVar
      (S.measurable_cellIndex k (measurableSet_singleton j))]
    rfl
  let X : (ℕ → S.scores) → Fin (S.b ^ n) := fun d => S.cellIndex n (S.fractVar d)
  let Y : (ℕ → S.scores) → Fin (S.b ^ m) := fun d => S.cellIndex m (S.Tb^[n] (S.fractVar d))
  let combineIdx : Fin (S.b ^ n) × Fin (S.b ^ m) → Fin (S.b ^ (n + m)) := fun p =>
    ⟨S.b ^ m * p.1.val + p.2.val, by
      have h1 : p.1.val + 1 ≤ S.b ^ n := p.1.isLt
      have h2 : p.2.val < S.b ^ m := p.2.isLt
      calc
        S.b ^ m * p.1.val + p.2.val < S.b ^ m * p.1.val + S.b ^ m := Nat.add_lt_add_left h2 _
        _ = S.b ^ m * (p.1.val + 1) := by ring
        _ ≤ S.b ^ m * S.b ^ n := Nat.mul_le_mul_left _ h1
        _ = S.b ^ (n + m) := by rw [pow_add, mul_comm]⟩
  have hcomp_eq : (fun d => S.cellIndex (n + m) (S.fractVar d)) =
      combineIdx ∘ (fun d => (X d, Y d)) := by
    ext d
    exact S.cellIndex_add_eq n m (Int.fract_nonneg _) (Int.fract_lt_one _)
  have hmeasX : ∀ a ∈ (univ : Finset (Fin (S.b ^ n))), MeasurableSet (X ⁻¹' {a}) := fun a _ =>
    (S.measurable_cellIndex n).comp S.measurable_fractVar (measurableSet_singleton a)
  have hmeasY : ∀ b ∈ (univ : Finset (Fin (S.b ^ m))), MeasurableSet (Y ⁻¹' {b}) := fun b _ =>
    (S.measurable_cellIndex m).comp ((S.measurable_Tb.iterate n).comp S.measurable_fractVar)
      (measurableSet_singleton b)
  have hmeasXY : ∀ ab ∈ (univ ×ˢ univ : Finset (Fin (S.b ^ n) × Fin (S.b ^ m))),
      MeasurableSet ((fun d => (X d, Y d)) ⁻¹' {ab}) := by
    intro ab _
    have : (fun d => (X d, Y d)) ⁻¹' {ab} = X ⁻¹' {ab.1} ∩ Y ⁻¹' {ab.2} := by
      ext d; simp [Prod.ext_iff]
    rw [this]
    exact (hmeasX ab.1 (mem_univ _)).inter (hmeasY ab.2 (mem_univ _))
  have hY_ent : FiniteRVEntropy.entropy S.scoreMeasure univ Y = S.partEntropy m := by
    rw [S.partEntropy_eq_rvEntropy m]
    unfold FiniteRVEntropy.entropy FiniteRVEntropy.mass
    refine sum_congr rfl fun j _ => ?_
    have hpre : S.scoreMeasure (Y ⁻¹' {j}) = S.fractLaw (S.cellIndex m ⁻¹' {j}) := by
      have h1 : S.fractLaw (S.cellIndex m ⁻¹' {j}) =
          (S.fractLaw.map (S.Tb^[n])) (S.cellIndex m ⁻¹' {j}) := by
        rw [S.map_Tb_iterate_fractLaw n]
      rw [h1, Measure.map_apply (S.measurable_Tb.iterate n)
        (S.measurable_cellIndex m (measurableSet_singleton j)),
        S.fractLaw_eq_map_scoreMeasure,
        Measure.map_apply S.measurable_fractVar
          ((S.measurable_Tb.iterate n) (S.measurable_cellIndex m (measurableSet_singleton j)))]
      rfl
    rw [hpre]
  rw [hrv_eq (n + m), hcomp_eq]
  calc
    FiniteRVEntropy.entropy S.scoreMeasure univ (combineIdx ∘ fun d => (X d, Y d))
        ≤ FiniteRVEntropy.entropy S.scoreMeasure (univ ×ˢ univ) (fun d => (X d, Y d)) :=
          FiniteRVEntropy.entropy_comp_le combineIdx (fun _ => mem_univ _)
            (fun _ _ => mem_univ _) hmeasXY
    _ ≤ FiniteRVEntropy.entropy S.scoreMeasure univ X +
          FiniteRVEntropy.entropy S.scoreMeasure univ Y :=
          FiniteRVEntropy.entropy_prod_le (fun _ => mem_univ _) (fun _ => mem_univ _) hmeasX hmeasY
    _ = S.partEntropy n + S.partEntropy m := by rw [← hrv_eq n, hY_ent]

/-! ### Comparison `|E_n - H_n| ≤ C₀` and equality of entropy rates (§7.4) -/

/-- **Uniform comparison (§7.4)**: `|E_n - H_n| ≤ C₀` with `C₀` independent of `n`. -/
theorem exists_abs_partEntropy_sub_prefixEntropy_le :
    ∃ C₀ : ℝ, ∀ n : ℕ, |S.partEntropy n - S.prefixEntropy n| ≤ C₀ := by
  classical
  let M : ℕ := ⌈S.scaledBound⌉₊ + 1
  let I₀ : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hfloor_mem : ∀ d : ℕ → S.scores, ⌊S.scaledSum d⌋ ∈ I₀ := by
    intro d
    have habs : |S.scaledSum d| ≤ S.scaledBound := S.scaledSum_abs_le d
    have hM : S.scaledBound ≤ (M : ℝ) - 1 := by
      have : S.scaledBound ≤ (⌈S.scaledBound⌉₊ : ℝ) := Nat.le_ceil _
      dsimp [M]; push_cast; linarith
    have hlo : -(M : ℝ) ≤ S.scaledSum d := by
      have := (abs_le.mp habs).1; linarith
    have hhi : S.scaledSum d ≤ (M : ℝ) := by
      have := (abs_le.mp habs).2; linarith
    rw [mem_Icc]
    refine ⟨?_, ?_⟩
    · exact Int.le_floor.mpr (by exact_mod_cast hlo)
    · have hfl : (⌊S.scaledSum d⌋ : ℝ) ≤ (M : ℝ) := (Int.floor_le _).trans hhi
      exact_mod_cast hfl
  refine ⟨2 * Real.log (I₀.card : ℝ), fun n => ?_⟩
  let Un : (ℕ → S.scores) → ℤ := fun d => S.prefixInt n (S.prefixWord n d)
  let An : (ℕ → S.scores) → ℤ := fun d => ⌊S.scaledSum (S.tail n d)⌋
  let Fn : (ℕ → S.scores) → ℤ := fun d => ⌊(S.b : ℝ) ^ n * S.scaledSum d⌋
  let Kn : (ℕ → S.scores) → ℤ := fun d => ((S.cellIndex n (S.fractVar d)).val : ℤ)
  let Yfl : (ℕ → S.scores) → ℤ := fun d => ⌊S.scaledSum d⌋
  let IU : Finset ℤ := Finset.univ.image (S.prefixInt n)
  let IK : Finset ℤ := (Finset.univ : Finset (Fin (S.b ^ n))).image (fun k => (k.val : ℤ))
  let IFn : Finset ℤ :=
    (IU ×ˢ I₀).image (fun p => p.1 + p.2) ∪
    (IK ×ˢ I₀).image (fun p => p.1 + (S.b : ℤ) ^ n * p.2)
  have hUn_mem : ∀ d, Un d ∈ IU := fun d => mem_image_of_mem _ (mem_univ _)
  have hAn_mem : ∀ d, An d ∈ I₀ := fun d => hfloor_mem (S.tail n d)
  have hYfl_mem : ∀ d, Yfl d ∈ I₀ := fun d => hfloor_mem d
  have hKn_mem : ∀ d, Kn d ∈ IK := fun d => mem_image_of_mem _ (mem_univ _)
  have hFn_eq1 : ∀ d, Fn d = Un d + An d := fun d => by
    dsimp [Fn, Un, An]
    rw [S.scaledSum_split n d, Int.floor_intCast_add]
  have hFn_eq2 : ∀ d, Fn d = Kn d + (S.b : ℤ) ^ n * Yfl d := fun d => by
    dsimp [Fn, Kn, Yfl, fractVar]
    rw [S.cellIndex_val_of_Ico n (Int.fract_nonneg _) (Int.fract_lt_one _)]
    have hsplit : (S.b : ℝ) ^ n * S.scaledSum d =
        (((S.b : ℤ) ^ n * ⌊S.scaledSum d⌋ : ℤ) : ℝ) +
          (S.b : ℝ) ^ n * Int.fract (S.scaledSum d) := by
      have hdecomp : S.scaledSum d = (⌊S.scaledSum d⌋ : ℝ) + Int.fract (S.scaledSum d) := by
        rw [Int.fract]; ring
      calc
        (S.b : ℝ) ^ n * S.scaledSum d
            = (S.b : ℝ) ^ n * ((⌊S.scaledSum d⌋ : ℝ) + Int.fract (S.scaledSum d)) :=
              congrArg ((S.b : ℝ) ^ n * ·) hdecomp
        _ = (((S.b : ℤ) ^ n * ⌊S.scaledSum d⌋ : ℤ) : ℝ) +
              (S.b : ℝ) ^ n * Int.fract (S.scaledSum d) := by
              push_cast; ring
    rw [hsplit, Int.floor_intCast_add]
    have hnn : 0 ≤ (S.b : ℝ) ^ n * Int.fract (S.scaledSum d) :=
      mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Int.fract_nonneg _)
    rw [← Int.natCast_floor_eq_floor hnn]
    ring
  have hFn_mem : ∀ d, Fn d ∈ IFn := fun d => by
    rw [hFn_eq1 d]
    exact mem_union_left _ (mem_image.mpr ⟨(Un d, An d),
      mem_product.mpr ⟨hUn_mem d, hAn_mem d⟩, rfl⟩)
  -- Measurability of all 5 integer-valued functions.
  have hmeasUn : Measurable Un :=
    (Measurable.of_discrete (f := S.prefixInt n)).comp (S.measurable_prefixWord n)
  have hmeasAn : Measurable An :=
    (S.measurable_scaledSum.comp (S.measurable_tail n)).floor
  have hmeasFn : Measurable Fn :=
    (measurable_const.mul S.measurable_scaledSum).floor
  have hmeasYfl : Measurable Yfl :=
    S.measurable_scaledSum.floor
  have hmeasKn : Measurable Kn :=
    (Measurable.of_discrete (f := fun k : Fin (S.b ^ n) => (k.val : ℤ))).comp
      ((S.measurable_cellIndex n).comp S.measurable_fractVar)
  -- Step 1: `H(Un) = S.prefixEntropy n`.
  have hEntUn : FiniteRVEntropy.entropy S.scoreMeasure IU Un = S.prefixEntropy n := by
    let g : ℝ → ℤ := fun x => ⌊(S.scale : ℝ) * (S.b : ℝ) ^ (n - 1) * x⌋
    have hg_eq : ∀ w : Fin n → S.scores, g (S.prefixSum n w) = S.prefixInt n w := fun w => by
      dsimp [g]; rw [S.prefixInt_cast_eq n w, Int.floor_intCast]
    have hUn_comp : Un = g ∘ (fun d => S.prefixSum n (S.prefixWord n d)) := by
      ext d; exact (hg_eq _).symm
    have hg_map : ∀ x ∈ S.prefixValues n, g x ∈ IU := by
      intro x hx
      obtain ⟨w, _, rfl⟩ := mem_image.mp hx
      rw [hg_eq w]
      exact mem_image_of_mem _ (mem_univ w)
    have hg_inj : Set.InjOn g (S.prefixValues n) := by
      intro x hx y hy hxy
      obtain ⟨u, _, rfl⟩ := mem_image.mp hx
      obtain ⟨v, _, rfl⟩ := mem_image.mp hy
      rw [hg_eq u, hg_eq v] at hxy
      have hreal : (S.scale : ℝ) * (S.b : ℝ) ^ (n - 1) * S.prefixSum n u =
          (S.scale : ℝ) * (S.b : ℝ) ^ (n - 1) * S.prefixSum n v := by
        rw [S.prefixInt_cast_eq n u, S.prefixInt_cast_eq n v, hxy]
      have hne : (S.scale : ℝ) * (S.b : ℝ) ^ (n - 1) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr S.scale_pos.ne')
          (pow_ne_zero _ (Nat.cast_ne_zero.mpr S.b_pos.ne'))
      exact mul_left_cancel₀ hne hreal
    rw [hUn_comp, FiniteRVEntropy.entropy_comp_eq_of_injOn g
      (fun d => mem_image_of_mem _ (mem_univ _)) hg_map hg_inj
      (fun x _ => ((Measurable.of_discrete (f := S.prefixSum n)).comp
        (S.measurable_prefixWord n)) (measurableSet_singleton x))]
    unfold FiniteRVEntropy.entropy FiniteRVEntropy.mass prefixEntropy
    refine sum_congr rfl fun x _ => ?_
    rw [S.prefixMass_eq_probability n x]
    rfl
  -- Step 2: `H(Kn) = S.partEntropy n`.
  have hEntKn : FiniteRVEntropy.entropy S.scoreMeasure IK Kn = S.partEntropy n := by
    let castFin : Fin (S.b ^ n) → ℤ := fun k => (k.val : ℤ)
    have hKn_comp : Kn = castFin ∘ (S.cellIndex n ∘ S.fractVar) := rfl
    rw [hKn_comp, FiniteRVEntropy.entropy_comp_eq_of_injOn (I := univ) (J := IK) castFin
      (fun _ => mem_univ _) (fun k _ => mem_image_of_mem castFin (mem_univ k))
      (fun k₁ _ k₂ _ h => Fin.ext (Int.ofNat.inj h))
      (fun k _ => ((S.measurable_cellIndex n).comp S.measurable_fractVar)
        (measurableSet_singleton k))]
    rw [S.partEntropy_eq_rvEntropy n]
    unfold FiniteRVEntropy.entropy FiniteRVEntropy.mass
    refine sum_congr rfl fun k _ => ?_
    rw [S.fractLaw_eq_map_scoreMeasure, Measure.map_apply S.measurable_fractVar
      (S.measurable_cellIndex n (measurableSet_singleton k))]
    rfl
  -- Step 3: `|H(Fn) - H(Un)| ≤ log |I₀|`.
  have hdiff1 : |FiniteRVEntropy.entropy S.scoreMeasure IFn Fn -
      FiniteRVEntropy.entropy S.scoreMeasure IU Un| ≤ Real.log (I₀.card : ℝ) := by
    have hFn_fun : Fn = fun d => Un d + An d := funext hFn_eq1
    rw [hFn_fun]
    exact FiniteRVEntropy.abs_entropy_add_sub_le hUn_mem hAn_mem
      (fun d => hFn_eq1 d ▸ hFn_mem d)
      (fun z _ => hmeasUn (measurableSet_singleton z))
      (fun z _ => hmeasAn (measurableSet_singleton z))
      (fun z _ => (hFn_fun ▸ hmeasFn) (measurableSet_singleton z))
  -- Step 4: `|H(Fn) - H(Kn)| ≤ log |I₀|`.
  have hdiff2 : |FiniteRVEntropy.entropy S.scoreMeasure IFn Fn -
      FiniteRVEntropy.entropy S.scoreMeasure IK Kn| ≤ Real.log (I₀.card : ℝ) := by
    let Bn : (ℕ → S.scores) → ℤ := fun d => (S.b : ℤ) ^ n * Yfl d
    let JB : Finset ℤ := I₀.image (fun z => (S.b : ℤ) ^ n * z)
    have hFn_fun : Fn = fun d => Kn d + Bn d := funext hFn_eq2
    have hBn_mem : ∀ d, Bn d ∈ JB := fun d => mem_image_of_mem _ (hYfl_mem d)
    have hmeasBn : Measurable Bn := (Measurable.of_discrete (f := fun z : ℤ => (S.b : ℤ) ^ n * z)).comp hmeasYfl
    have hstep : |FiniteRVEntropy.entropy S.scoreMeasure IFn Fn -
        FiniteRVEntropy.entropy S.scoreMeasure IK Kn| ≤ Real.log (JB.card : ℝ) := by
      rw [hFn_fun]
      exact FiniteRVEntropy.abs_entropy_add_sub_le hKn_mem hBn_mem
        (fun d => hFn_eq2 d ▸ hFn_mem d)
        (fun z _ => hmeasKn (measurableSet_singleton z))
        (fun z _ => hmeasBn (measurableSet_singleton z))
        (fun z _ => (hFn_fun ▸ hmeasFn) (measurableSet_singleton z))
    have hJB_pos : (0 : ℝ) < (JB.card : ℝ) := by
      have hne : JB.Nonempty := by
        have h0 : (0 : ℤ) ∈ I₀ := mem_Icc.mpr ⟨by omega, by omega⟩
        exact ⟨_, mem_image_of_mem _ h0⟩
      exact Nat.cast_pos.mpr (card_pos.mpr hne)
    exact hstep.trans (Real.log_le_log hJB_pos (Nat.cast_le.mpr card_image_le))
  -- Combine Steps 1–4 by triangle inequality.
  rw [← hEntKn, ← hEntUn]
  have htri1 := abs_sub_le (FiniteRVEntropy.entropy S.scoreMeasure IK Kn)
    (FiniteRVEntropy.entropy S.scoreMeasure IFn Fn)
    (FiniteRVEntropy.entropy S.scoreMeasure IU Un)
  have hcomm := abs_sub_comm (FiniteRVEntropy.entropy S.scoreMeasure IK Kn)
    (FiniteRVEntropy.entropy S.scoreMeasure IFn Fn)
  linarith

/-- **Main Lemma 2 (§7.4)**: The partition entropy rate equals the Shannon entropy rate `h`. -/
theorem tendsto_partEntropy_div :
    Tendsto (fun n : ℕ => S.partEntropy n / (n : ℝ)) atTop (𝓝 S.h) := by
  obtain ⟨C₀, hC₀⟩ := S.exists_abs_partEntropy_sub_prefixEntropy_le
  have hdiff_zero : Tendsto (fun n : ℕ => (S.partEntropy n - S.prefixEntropy n) / (n : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat C₀)
    filter_upwards [eventually_ge_atTop 1] with n _
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (hC₀ n) (Nat.cast_nonneg n)
  have hsum := S.tendsto_prefixEntropy_div.add hdiff_zero
  rw [add_zero] at hsum
  refine hsum.congr fun n => ?_
  ring

/-- `h = inf_{n ≥ 1} E_n / n`, by Fekete's lemma applied to `E_n`. -/
theorem h_eq_sInf_partEntropy_div :
    S.h = sInf ((fun n : ℕ => S.partEntropy n / (n : ℝ)) '' Set.Ici 1) := by
  have hbounded : BddBelow (Set.range fun n : ℕ => S.partEntropy n / (n : ℝ)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (S.partEntropy_nonneg n) (Nat.cast_nonneg n)⟩
  have ht_fekete := S.partEntropy_subadditive.tendsto_lim hbounded
  simpa [Subadditive.lim] using tendsto_nhds_unique S.tendsto_partEntropy_div ht_fekete

theorem h_le_partEntropy_div {n : ℕ} (hn : 0 < n) :
    S.h ≤ S.partEntropy n / (n : ℝ) := by
  rw [S.h_eq_sInf_partEntropy_div]
  have hbounded : BddBelow ((fun n : ℕ => S.partEntropy n / (n : ℝ)) '' Set.Ici 1) :=
    ⟨0, by rintro _ ⟨k, _, rfl⟩; exact div_nonneg (S.partEntropy_nonneg k) (Nat.cast_nonneg k)⟩
  exact csInf_le hbounded ⟨n, hn, rfl⟩

end IntegerBaseSystem
end
end RationalSelfSimilarMeasures
