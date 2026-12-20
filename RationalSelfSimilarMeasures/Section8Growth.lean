import RationalSelfSimilarMeasures.ThinnedBlock
import RationalSelfSimilarMeasures.GaussianGrowth

/-! Section 8.2: coupling between the thinned finite sums and the thinned block
self-similar measure, Fourier comparison, and proof of `SinglePotentialGrowth` (P). -/

open scoped BigOperators ENNReal
open Finset Filter MeasureTheory Topology

namespace RationalSelfSimilarMeasures.System

noncomputable section

variable (S : System)

/-- The `k`-th digit term in the thinned difference series. -/
def thinnedTerm (ℓ g : ℕ) (ω : ℕ → S.diffAlphabet) (k : ℕ) : ℝ :=
  if k % (ℓ + g) < ℓ then S.r ^ k * ((ω k : ℚ) : ℝ) else 0

/-- Infinite thinned difference series on the IID digit space. -/
def thinnedSeries (ℓ g : ℕ) (ω : ℕ → S.diffAlphabet) : ℝ :=
  ∑' k : ℕ, S.thinnedTerm ℓ g ω k

/-- Length-`m` finite partial sum of the thinned difference series. -/
def thinnedPartial (ℓ g m : ℕ) (ω : ℕ → S.diffAlphabet) : ℝ :=
  ∑ k ∈ range m, S.thinnedTerm ℓ g ω k

/-- Projection from the digit sequence to the sequence of aggregated length-`ℓ` blocks. -/
def blockProjection (ℓ g : ℕ) (ω : ℕ → S.diffAlphabet) : ℕ → S.diffBlockAlphabet ℓ :=
  fun q => ⟨S.diffBlockSum ℓ (fun j : Fin ℓ => ω (q * (ℓ + g) + j.val)),
    mem_image_of_mem _ (mem_univ _)⟩

theorem abs_thinnedTerm_le (ℓ g : ℕ) (ω : ℕ → S.diffAlphabet) (k : ℕ) :
    |S.thinnedTerm ℓ g ω k| ≤ S.r ^ k * (S.diffAlphabetBound : ℝ) := by
  unfold thinnedTerm
  split_ifs
  · rw [abs_mul, abs_of_nonneg (pow_nonneg S.r_pos.le _)]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg S.r_pos.le _)
    have hq := Rat.cast_le (K := ℝ).mpr (S.abs_le_diffAlphabetBound (ω k).2)
    simpa only [Rat.cast_abs] using hq
  · rw [abs_zero]
    exact mul_nonneg (pow_nonneg S.r_pos.le _)
      (Rat.cast_nonneg.mpr S.diffAlphabetBound_nonneg)

theorem summable_thinnedTerm (ℓ g : ℕ) (ω : ℕ → S.diffAlphabet) :
    Summable (S.thinnedTerm ℓ g ω) := by
  have hg := (summable_geometric_of_lt_one S.r_pos.le S.r_lt_one).mul_right
    (S.diffAlphabetBound : ℝ)
  refine Summable.of_norm_bounded hg fun k => ?_
  rw [Real.norm_eq_abs]
  exact S.abs_thinnedTerm_le ℓ g ω k

theorem measurable_thinnedSeries (ℓ g : ℕ) : Measurable (S.thinnedSeries ℓ g) := by
  refine Measurable.tsum fun k => ?_
  unfold thinnedTerm
  split_ifs
  · exact measurable_const.mul
      ((Measurable.of_discrete (f := fun d : S.diffAlphabet => ((d : ℚ) : ℝ))).comp
        (measurable_pi_apply k))
  · exact measurable_const

theorem measurable_blockProjection (ℓ g : ℕ) : Measurable (S.blockProjection ℓ g) := by
  refine measurable_pi_iff.mpr fun q => ?_
  let f : (Fin ℓ → S.diffAlphabet) → S.diffBlockAlphabet ℓ :=
    fun w => ⟨S.diffBlockSum ℓ w, mem_image_of_mem _ (mem_univ _)⟩
  have hcomp : (fun ω : ℕ → S.diffAlphabet => S.blockProjection ℓ g ω q) =
      f ∘ fun ω (j : Fin ℓ) => ω (q * (ℓ + g) + j.val) := rfl
  rw [hcomp]
  exact (Measurable.of_discrete (f := f)).comp
    (measurable_pi_iff.mpr fun j => measurable_pi_apply _)

/-- Tail coupling bound between the infinite thinned series and its length-`m` partial sum. -/
theorem abs_thinnedSeries_sub_partial_le (ℓ g m : ℕ) (ω : ℕ → S.diffAlphabet) :
    |S.thinnedSeries ℓ g ω - S.thinnedPartial ℓ g m ω| ≤
      ((S.diffAlphabetBound : ℝ) / (1 - S.r)) * S.r ^ m := by
  have hsum := S.summable_thinnedTerm ℓ g ω
  have hsplit := hsum.sum_add_tsum_nat_add m
  change S.thinnedPartial ℓ g m ω + ∑' k : ℕ, S.thinnedTerm ℓ g ω (k + m) =
    S.thinnedSeries ℓ g ω at hsplit
  have hdiff : S.thinnedSeries ℓ g ω - S.thinnedPartial ℓ g m ω =
      ∑' k : ℕ, S.thinnedTerm ℓ g ω (k + m) := by linarith
  rw [hdiff]
  have hshift_norm : Summable (fun k : ℕ => ‖S.thinnedTerm ℓ g ω (k + m)‖) :=
    (hsum.comp_injective (fun _ _ h => Nat.add_right_cancel h)).norm
  have hgeom : Summable (fun k : ℕ => (S.r ^ m * (S.diffAlphabetBound : ℝ)) * S.r ^ k) :=
    (summable_geometric_of_lt_one S.r_pos.le S.r_lt_one).mul_left _
  calc
    |∑' k : ℕ, S.thinnedTerm ℓ g ω (k + m)|
      = ‖∑' k : ℕ, S.thinnedTerm ℓ g ω (k + m)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k : ℕ, ‖S.thinnedTerm ℓ g ω (k + m)‖ := norm_tsum_le_tsum_norm hshift_norm
    _ ≤ ∑' k : ℕ, (S.r ^ m * (S.diffAlphabetBound : ℝ)) * S.r ^ k := by
        refine Summable.tsum_le_tsum (fun k => ?_) hshift_norm hgeom
        rw [Real.norm_eq_abs]
        have hle := S.abs_thinnedTerm_le ℓ g ω (k + m)
        rw [pow_add] at hle
        linarith [hle, show S.r ^ k * S.r ^ m * (S.diffAlphabetBound : ℝ) =
            (S.r ^ m * (S.diffAlphabetBound : ℝ)) * S.r ^ k by ring]
    _ = (S.r ^ m * (S.diffAlphabetBound : ℝ)) * (1 - S.r)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one S.r_pos.le S.r_lt_one]
    _ = ((S.diffAlphabetBound : ℝ) / (1 - S.r)) * S.r ^ m := by
        rw [div_eq_mul_inv]; ring

/-- Regrouping the thinned digit series into length-`ℓ` blocks of contraction `r^(ℓ+g)`. -/
theorem thinnedSeries_eq_blockSeries {ℓ g : ℕ} (hℓ : 0 < ℓ) (ω : ℕ → S.diffAlphabet) :
    S.thinnedSeries ℓ g ω =
      ∑' q : ℕ, (S.r ^ (ℓ + g)) ^ q * ((S.blockProjection ℓ g ω q : ℚ) : ℝ) := by
  have hstep_pos : 0 < ℓ + g := by omega
  have hrB_lt : S.r ^ (ℓ + g) < 1 := pow_lt_one₀ S.r_pos.le S.r_lt_one hstep_pos.ne'
  have hrB_nonneg : 0 ≤ S.r ^ (ℓ + g) := pow_nonneg S.r_pos.le _
  have hpart (N : ℕ) :
      ∑ k ∈ range (N * (ℓ + g)), S.thinnedTerm ℓ g ω k =
        ∑ q ∈ range N, (S.r ^ (ℓ + g)) ^ q * ((S.blockProjection ℓ g ω q : ℚ) : ℝ) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
      congr 1
      rw [sum_range_add]
      have hzero : ∑ i ∈ range g, S.thinnedTerm ℓ g ω (N * (ℓ + g) + (ℓ + i)) = 0 := by
        refine sum_eq_zero fun i hi => ?_
        unfold thinnedTerm
        have hmod : (N * (ℓ + g) + (ℓ + i)) % (ℓ + g) = ℓ + i := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt]
          have := mem_range.mp hi
          omega
        rw [if_neg (by omega)]
      rw [hzero, add_zero]
      change ∑ i ∈ range ℓ, S.thinnedTerm ℓ g ω (N * (ℓ + g) + i) =
        (S.r ^ (ℓ + g)) ^ N * ((S.diffBlockSum ℓ (fun j : Fin ℓ => ω (N * (ℓ + g) + j.val)) : ℚ) : ℝ)
      unfold diffBlockSum
      rw [Rat.cast_sum, mul_sum, ← Fin.sum_univ_eq_sum_range]
      refine sum_congr rfl fun j _ => ?_
      unfold thinnedTerm
      have hmod : (N * (ℓ + g) + j.val) % (ℓ + g) = j.val := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
      rw [if_pos (by omega), Rat.cast_mul, Rat.cast_pow, S.rQ_cast, pow_add,
        mul_comm N (ℓ + g), pow_mul, mul_assoc]
  have hblock_summable :
      Summable (fun q : ℕ => (S.r ^ (ℓ + g)) ^ q * ((S.blockProjection ℓ g ω q : ℚ) : ℝ)) := by
    let B : ℝ := ∑ v ∈ S.diffBlockAlphabet ℓ, |(v : ℝ)|
    have hg := (summable_geometric_of_lt_one hrB_nonneg hrB_lt).mul_right B
    refine Summable.of_norm_bounded hg fun q => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hrB_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun v : ℚ => |(v : ℝ)|) (fun _ _ => abs_nonneg _)
        (S.blockProjection ℓ g ω q).2)
      (pow_nonneg hrB_nonneg _)
  have ht1 : Tendsto (fun N : ℕ => ∑ k ∈ range (N * (ℓ + g)), S.thinnedTerm ℓ g ω k)
      atTop (𝓝 (S.thinnedSeries ℓ g ω)) := by
    have hmul : Tendsto (fun N : ℕ => N * (ℓ + g)) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha =>
        le_trans ha (Nat.le_mul_of_pos_right a hstep_pos)⟩
    exact (S.summable_thinnedTerm ℓ g ω).hasSum.tendsto_sum_nat.comp hmul
  have ht2 : Tendsto (fun N : ℕ => ∑ q ∈ range N,
        (S.r ^ (ℓ + g)) ^ q * ((S.blockProjection ℓ g ω q : ℚ) : ℝ))
      atTop (𝓝 (∑' q : ℕ, (S.r ^ (ℓ + g)) ^ q * ((S.blockProjection ℓ g ω q : ℚ) : ℝ))) :=
    hblock_summable.hasSum.tendsto_sum_nat
  simp_rw [hpart] at ht1
  exact tendsto_nhds_unique ht1 ht2

/-- The IID digit measure with parameter `δ`. -/
def diffDigitMeasure (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) : Measure (ℕ → S.diffAlphabet) :=
  Measure.infinitePi (fun _ : ℕ => (S.maskedDiffPMF δ hδ).toMeasure)

instance (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (S.diffDigitMeasure δ hδ) := by
  unfold diffDigitMeasure
  infer_instance

/-- Pushing the IID digit measure forward by `blockProjection` produces the IID
block product measure. -/
theorem map_blockProjection_diffDigitMeasure {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    {ℓ g : ℕ} (hℓ : 0 < ℓ) :
    (S.diffDigitMeasure δ hδ).map (S.blockProjection ℓ g) =
      Measure.infinitePi (fun _ : ℕ => (S.diffBlockPMF δ hδ ℓ).toMeasure) := by
  classical
  have hstep_pos : 0 < ℓ + g := by omega
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply (S.measurable_blockProjection ℓ g) (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  -- Express the preimage of `Set.pi s t` as a finite disjoint union of digit cylinders.
  let allowed (q : s) : Finset (Fin ℓ → S.diffAlphabet) :=
    univ.filter fun w => (⟨S.diffBlockSum ℓ w, mem_image_of_mem _ (mem_univ _)⟩ : S.diffBlockAlphabet ℓ) ∈ t q.1
  let G : Finset ((q : s) → (Fin ℓ → S.diffAlphabet)) := Fintype.piFinset allowed
  let cyl (W : (q : s) → (Fin ℓ → S.diffAlphabet)) : Set (ℕ → S.diffAlphabet) :=
    {ω | ∀ (q : s) (j : Fin ℓ), ω (q.1 * (ℓ + g) + j.val) = W q j}
  -- Coordinates touched by blocks in `s`.
  let coord : s × Fin ℓ → ℕ := fun qj => qj.1.1 * (ℓ + g) + qj.2.val
  have hcoord_inj : Function.Injective coord := by
    rintro ⟨⟨q₁, hq₁⟩, j₁⟩ ⟨⟨q₂, hq₂⟩, j₂⟩ heq
    change q₁ * (ℓ + g) + j₁.val = q₂ * (ℓ + g) + j₂.val at heq
    have hmod : j₁.val = j₂.val := by
      have hm := congrArg (· % (ℓ + g)) heq
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt (by have := j₁.isLt; omega),
        Nat.mod_eq_of_lt (by have := j₂.isLt; omega)] at hm
      exact hm
    have hq : q₁ = q₂ := by
      have h1 : q₁ * (ℓ + g) = q₂ * (ℓ + g) := by omega
      exact Nat.eq_of_mul_eq_mul_right hstep_pos h1
    exact Prod.ext (Subtype.ext hq) (Fin.ext hmod)
  let I : Finset ℕ := univ.image coord
  have hcyl_box (W : (q : s) → (Fin ℓ → S.diffAlphabet)) :
      ∃ f : ℕ → Set S.diffAlphabet, cyl W = Set.pi (I : Set ℕ) f ∧
        ∀ qj : s × Fin ℓ, f (coord qj) = {W qj.1 qj.2} := by
    let f (k : ℕ) : Set S.diffAlphabet :=
      if h : ∃ qj : s × Fin ℓ, coord qj = k then {W h.choose.1 h.choose.2} else Set.univ
    refine ⟨f, ?_, ?_⟩
    · ext ω
      simp only [cyl, Set.mem_ofPred_eq, Set.mem_pi, mem_coe, I, mem_image, mem_univ, true_and]
      constructor
      · rintro hω k ⟨qj, rfl⟩
        have hex : ∃ qj' : s × Fin ℓ, coord qj' = coord qj := ⟨qj, rfl⟩
        have hch : hex.choose = qj := hcoord_inj hex.choose_spec
        change ω (coord qj) ∈ f (coord qj)
        simp only [f, dif_pos hex, Set.mem_singleton_iff, hch]
        exact hω qj.1 qj.2
      · intro hω q j
        have hmem := hω (coord (q, j)) ⟨(q, j), rfl⟩
        have hex : ∃ qj' : s × Fin ℓ, coord qj' = coord (q, j) := ⟨(q, j), rfl⟩
        have hch : hex.choose = (q, j) := hcoord_inj hex.choose_spec
        simp only [f, dif_pos hex, Set.mem_singleton_iff, hch] at hmem
        exact hmem
    · intro qj
      have hex : ∃ qj' : s × Fin ℓ, coord qj' = coord qj := ⟨qj, rfl⟩
      have hch : hex.choose = qj := hcoord_inj hex.choose_spec
      simp only [f, dif_pos hex, hch]
  have hcyl_meas (W : (q : s) → (Fin ℓ → S.diffAlphabet)) : MeasurableSet (cyl W) := by
    obtain ⟨f, hbox, _⟩ := hcyl_box W
    rw [hbox]
    exact MeasurableSet.pi I.countable_toSet fun _ _ => MeasurableSet.of_discrete
  have hcyl_measure (W : (q : s) → (Fin ℓ → S.diffAlphabet)) :
      S.diffDigitMeasure δ hδ (cyl W) = ∏ q : s, ∏ j : Fin ℓ, S.maskedDiffPMF δ hδ (W q j) := by
    obtain ⟨f, hbox, hf⟩ := hcyl_box W
    rw [hbox, diffDigitMeasure, Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
    rw [show I = univ.image coord from rfl,
      prod_image (fun a _ b _ h => hcoord_inj h), Fintype.prod_prod_type]
    refine prod_congr rfl fun q _ => prod_congr rfl fun j _ => ?_
    rw [hf (q, j), PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have hpre : (S.blockProjection ℓ g) ⁻¹' (Set.pi (s : Set ℕ) t) = ⋃ W ∈ G, cyl W := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, mem_coe, Set.mem_iUnion, cyl, Set.mem_ofPred_eq,
      G, Fintype.mem_piFinset, allowed, mem_filter, mem_univ, true_and]
    constructor
    · intro hω
      refine ⟨fun q j => ω (q.1 * (ℓ + g) + j.val), fun q => ?_, fun _ _ => rfl⟩
      exact hω q.1 q.2
    · rintro ⟨W, hW, hω⟩ q hq
      have hW' := hW ⟨q, hq⟩
      have heq : (fun j : Fin ℓ => ω (q * (ℓ + g) + j.val)) = W ⟨q, hq⟩ :=
        funext fun j => hω ⟨q, hq⟩ j
      simpa only [blockProjection, heq] using hW'
  have hdisj : Set.PairwiseDisjoint (G : Set ((q : s) → (Fin ℓ → S.diffAlphabet))) cyl := by
    intro W₁ _ W₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    apply hne
    funext q j
    exact (h1 q j).symm.trans (h2 q j)
  rw [hpre, measure_biUnion_finset hdisj (fun W _ => hcyl_meas W)]
  simp_rw [hcyl_measure]
  have hGsum : (∑ W ∈ G, ∏ q : s, ∏ j : Fin ℓ, S.maskedDiffPMF δ hδ (W q j)) =
      ∑ W : (q : s) → (Fin ℓ → S.diffAlphabet),
        ∏ q : s, if W q ∈ allowed q then ∏ j : Fin ℓ, S.maskedDiffPMF δ hδ (W q j) else 0 := by
    rw [show G = univ.filter (fun W => ∀ q : s, W q ∈ allowed q) by
      ext W; simp [G, Fintype.mem_piFinset], sum_filter]
    refine sum_congr rfl fun W _ => ?_
    by_cases hW : ∀ q : s, W q ∈ allowed q
    · rw [if_pos hW]
      exact prod_congr rfl fun q _ => (if_pos (hW q)).symm
    · rw [if_neg hW]
      push Not at hW
      obtain ⟨q, hq⟩ := hW
      exact (prod_eq_zero (mem_univ q) (if_neg hq)).symm
  rw [hGsum, ← Fintype.prod_sum (fun (q : s) (w : Fin ℓ → S.diffAlphabet) =>
      if w ∈ allowed q then ∏ j : Fin ℓ, S.maskedDiffPMF δ hδ (w j) else 0),
    ← prod_coe_sort s (fun q => (S.diffBlockPMF δ hδ ℓ).toMeasure (t q))]
  refine prod_congr rfl fun q _ => ?_
  rw [← sum_filter, show univ.filter (fun w => w ∈ allowed q) = allowed q by ext; simp]
  -- Evaluate the single-block sum as `(diffBlockPMF δ hδ ℓ).toMeasure (t q.1)`.
  have hword_pmf (w : Fin ℓ → S.diffAlphabet) :
      (∏ j : Fin ℓ, S.maskedDiffPMF δ hδ (w j)) =
        ENNReal.ofReal (S.diffBlockWordWeight δ ℓ w) := by
    unfold diffBlockWordWeight
    rw [ENNReal.ofReal_prod_of_nonneg (fun j _ => S.maskedDiffMass_nonneg hδ (w j).1)]
    refine prod_congr rfl fun j _ => ?_
    unfold maskedDiffPMF
    rw [PMF.ofFintype_apply]
  simp_rw [hword_pmf]
  let gmap (w : Fin ℓ → S.diffAlphabet) : S.diffBlockAlphabet ℓ :=
    ⟨S.diffBlockSum ℓ w, mem_image_of_mem _ (mem_univ _)⟩
  let T : Finset (S.diffBlockAlphabet ℓ) := univ.filter fun v => v ∈ t q.1
  rw [← sum_fiberwise_of_maps_to (s := allowed q) (t := T) (g := gmap)
    (fun w hw => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩)]
  have hT_eq (v : S.diffBlockAlphabet ℓ) (hv : v ∈ T) :
      (∑ w ∈ (allowed q).filter (fun w => gmap w = v),
          ENNReal.ofReal (S.diffBlockWordWeight δ ℓ w)) =
        S.diffBlockPMF δ hδ ℓ v := by
    have hfilt : (allowed q).filter (fun w => gmap w = v) =
        univ.filter (fun w : Fin ℓ → S.diffAlphabet => S.diffBlockSum ℓ w = v.1) := by
      ext w
      simp only [mem_filter, allowed, mem_univ, true_and, gmap, Subtype.ext_iff]
      constructor
      · intro h; exact h.2
      · intro h
        refine ⟨?_, h⟩
        have hv' := (mem_filter.mp hv).2
        have hsub : (⟨S.diffBlockSum ℓ w, mem_image_of_mem _ (mem_univ _)⟩ : S.diffBlockAlphabet ℓ) = v :=
          Subtype.ext h
        rwa [hsub]
    rw [hfilt, ← ENNReal.ofReal_sum_of_nonneg (fun w _ => S.diffBlockWordWeight_nonneg hδ ℓ w)]
    unfold diffBlockPMF
    rw [PMF.ofFintype_apply]
    rfl
  rw [sum_congr rfl hT_eq]
  rw [PMF.toMeasure_apply_fintype, sum_filter]
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : v ∈ t q.1 <;> simp [Set.indicator, hv]

/-- The pushforward of the IID digit measure by `thinnedSeries` equals
`External.seriesLaw` of the aggregated thinned block system. -/
theorem map_thinnedSeries_eq_seriesLaw {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    {ℓ g : ℕ} (hℓ : 0 < ℓ) :
    (S.diffDigitMeasure δ hδ).map (S.thinnedSeries ℓ g) =
      External.seriesLaw (S.diffBlockAlphabet ℓ) (S.r ^ (ℓ + g))
        (fun _ => S.diffBlockPMF δ hδ ℓ) := by
  let seriesOfBlocks : (ℕ → S.diffBlockAlphabet ℓ) → ℝ :=
    fun b => ∑' q : ℕ, (S.r ^ (ℓ + g)) ^ q * ((b q : ℚ) : ℝ)
  have hmeas_b : Measurable seriesOfBlocks := by
    refine Measurable.tsum fun q => measurable_const.mul ?_
    exact (Measurable.of_discrete (f := fun v : S.diffBlockAlphabet ℓ => ((v : ℚ) : ℝ))).comp
      (measurable_pi_apply q)
  have hcomp : S.thinnedSeries ℓ g = seriesOfBlocks ∘ S.blockProjection ℓ g :=
    funext (S.thinnedSeries_eq_blockSeries hℓ)
  rw [hcomp, ← Measure.map_map hmeas_b (S.measurable_blockProjection ℓ g),
    S.map_blockProjection_diffDigitMeasure hδ hℓ]
  rfl

/-- Finite probability mass of a single length-`m` word under `diffDigitMeasure`. -/
theorem diffDigitMeasure_prefixWord_singleton {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (m : ℕ) (w : Fin m → S.diffAlphabet) :
    S.diffDigitMeasure δ hδ ((fun ω (k : Fin m) => ω k.val) ⁻¹' {w}) =
      ENNReal.ofReal (∏ k : Fin m, S.maskedDiffMass δ (w k).1) := by
  classical
  let t (i : ℕ) : Set S.diffAlphabet := if hi : i < m then {w ⟨i, hi⟩} else Set.univ
  have hcyl : ((fun ω (k : Fin m) => ω k.val) ⁻¹' ({w} : Set (Fin m → S.diffAlphabet))) =
      Set.pi (range m : Set ℕ) t := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, mem_coe, mem_range]
    constructor
    · intro hω i hi
      have h := congrFun hω ⟨i, hi⟩
      simpa [t, hi] using h
    · intro hω
      funext k
      simpa [t, k.isLt] using hω k.val k.isLt
  rw [hcyl, diffDigitMeasure, Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete),
    ← Fin.prod_univ_eq_prod_range,
    ENNReal.ofReal_prod_of_nonneg (fun k _ => S.maskedDiffMass_nonneg hδ (w k).1)]
  refine prod_congr rfl fun k _ => ?_
  simp only [t, k.isLt, ↓reduceDIte, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  unfold maskedDiffPMF
  rw [PMF.ofFintype_apply]

/-- Equation (P) (`SinglePotentialGrowth`) for the normalized masked digit potential
of §8.1–8.2, derived from Shmerkin's small-ball estimate via Gaussian integration. -/
theorem maskedDigitPotential_singlePotentialGrowth
    (smallBall : External.ShmerkinSmallBallBound)
    (hh : S.chi < S.h₂) {g ℓ : ℕ} {δ : ℝ} (hℓ : 0 < ℓ)
    (hgap : S.diffBlockDiameter < (S.b : ℚ) ^ (g + 1))
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hmax : ∀ v ∈ S.diffBlockAlphabet ℓ, S.diffBlockMass δ ℓ v ≤ S.r ^ (ℓ + g)) :
    SinglePotentialGrowth ((S.b : ℝ) / S.a)
      (fun t => S.maskedDigitPotential δ (2 * Real.pi * (S.diffScale : ℝ) * t)) := by
  classical
  let β : ℝ := (S.b : ℝ) / S.a
  have ha_pos : (0 : ℝ) < (S.a : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans S.one_lt_a)
  have hb_pos : (0 : ℝ) < (S.b : ℝ) := Nat.cast_pos.mpr ((zero_lt_one.trans S.one_lt_a).trans S.a_lt_b)
  have hβ : 1 < β := (one_lt_div ha_pos).mpr (Nat.cast_lt.mpr S.a_lt_b)
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  have hrβ : S.r * β = 1 := by
    unfold r
    dsimp [β]
    field_simp [ha_pos.ne', hb_pos.ne']
  let G (t : ℝ) : ℝ := S.maskedDigitPotential δ (2 * Real.pi * (S.diffScale : ℝ) * t)
  have hG_pot : Potential G := S.maskedDigitPotential_potential hh hδ
  have hδ' : δ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hδ
  let μ := S.diffDigitMeasure δ hδ'
  apply singlePotentialGrowth_of_smallBall_comparison hβ hG_pot.smooth.continuous
  intro α hα
  -- Step 1: Small-ball bound on `thinnedSeries` for all radii `h > 0`.
  obtain ⟨h₀, hh₀, hlocal⟩ := S.diffBlock_smallBall smallBall hℓ hgap hδ' hmax hα
  have hlocal_X : ∀ h : ℝ, 0 < h → h < h₀ →
      (μ {ω | |S.thinnedSeries ℓ g ω| ≤ h}).toReal ≤ h ^ α := by
    intro h hh_pos hh_lt
    have hset : {ω | |S.thinnedSeries ℓ g ω| ≤ h} =
        S.thinnedSeries ℓ g ⁻¹' Set.Icc (-h) h := by
      ext ω
      simp [abs_le]
    rw [hset, ← Measure.map_apply (S.measurable_thinnedSeries ℓ g) measurableSet_Icc,
      S.map_thinnedSeries_eq_seriesLaw hδ' hℓ]
    simpa only [zero_sub, zero_add] using hlocal 0 h hh_pos hh_lt
  obtain ⟨C, hC, hall⟩ := smallBall_all_radii_of_local μ (S.thinnedSeries ℓ g)
    hα.1.le hh₀ hlocal_X
  -- Step 2: Coupling constant and frequency rescaling factor.
  let M_tail : ℝ := (S.diffAlphabetBound : ℝ) / (1 - S.r)
  have hM_tail : 0 ≤ M_tail :=
    div_nonneg (Rat.cast_nonneg.mpr S.diffAlphabetBound_nonneg) (sub_nonneg.mpr S.r_lt_one.le)
  let L_const : ℝ := (2 * Real.pi / β) * M_tail
  have hL_const : 0 ≤ L_const := mul_nonneg (div_nonneg (by positivity) hβ_pos.le) hM_tail
  let B : ℝ := (C * (1 + L_const) ^ α) * (β / (2 * Real.pi)) ^ α
  have hB : 0 < B := by
    dsimp [B]
    have h1L : 0 < 1 + L_const := by linarith
    have hbp : 0 < β / (2 * Real.pi) := div_pos hβ_pos (by positivity)
    exact mul_pos (mul_pos hC (Real.rpow_pos_of_pos h1L α)) (Real.rpow_pos_of_pos hbp α)
  refine ⟨B, hB, 1, fun m hm => ?_⟩
  let R : ℝ := 2 * Real.pi * β ^ (m - 1)
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hR_eq : R = (2 * Real.pi / β) * β ^ m := by
    dsimp [R]
    have hm' : m = (m - 1) + 1 := by omega
    conv_rhs => rw [hm', pow_succ]
    field_simp [hβ_pos.ne']
  -- Step 3: Build the finite frequency distribution `(I, p)` of `R * thinnedPartial ℓ g m`.
  let partialWord (w : Fin m → S.diffAlphabet) : ℝ :=
    ∑ k : Fin m, if k.val % (ℓ + g) < ℓ then S.r ^ k.val * ((w k : ℚ) : ℝ) else 0
  let freq (w : Fin m → S.diffAlphabet) : ℝ := R * partialWord w
  let wordProb (w : Fin m → S.diffAlphabet) : ℝ := ∏ k : Fin m, S.maskedDiffMass δ (w k).1
  let I : Finset ℝ := univ.image freq
  let p (x : ℝ) : ℝ := ∑ w ∈ univ.filter (fun w => freq w = x), wordProb w
  have hwp_nonneg (w : Fin m → S.diffAlphabet) : 0 ≤ wordProb w :=
    prod_nonneg fun k _ => S.maskedDiffMass_nonneg hδ' (w k).1
  refine ⟨I, p, fun x _ => sum_nonneg fun w _ => hwp_nonneg w, ?_, ?_⟩
  · -- Fourier comparison.
    intro t
    have hchar_eq :
        (∑ x ∈ I, (p x : ℂ) * Complex.exp (Complex.I * (x : ℂ) * t)) =
          ∏ k : Fin m,
            if k.val % (ℓ + g) < ℓ
            then ((Real.exp (-G (β ^ (m - 1 - k.val) * t)) : ℝ) : ℂ)
            else 1 := by
      have hfib : (∑ x ∈ I, (p x : ℂ) * Complex.exp (Complex.I * (x : ℂ) * t)) =
          ∑ w : Fin m → S.diffAlphabet,
            (wordProb w : ℂ) * Complex.exp (Complex.I * (freq w : ℂ) * t) := by
        unfold p
        simp_rw [Complex.ofReal_sum, sum_mul]
        refine (sum_congr rfl fun x _ => sum_congr rfl fun w hw => ?_).trans
          (sum_fiberwise_of_maps_to (t := I) (g := freq)
            (fun w hw => mem_image_of_mem freq hw) _)
        rw [(mem_filter.mp hw).2]
      rw [hfib]
      have hterm_prod (w : Fin m → S.diffAlphabet) :
          (wordProb w : ℂ) * Complex.exp (Complex.I * (freq w : ℂ) * t) =
            ∏ k : Fin m,
              ((S.maskedDiffMass δ (w k).1 : ℂ) *
                Complex.exp (Complex.I *
                  (((if k.val % (ℓ + g) < ℓ then S.r ^ k.val * ((w k : ℚ) : ℝ) else 0) *
                    (R * t) : ℝ) : ℂ))) := by
        unfold wordProb freq partialWord
        rw [Complex.ofReal_prod, prod_mul_distrib]
        congr 1
        rw [← Complex.exp_sum]
        congr 1
        push_cast
        rw [mul_sum, mul_sum, sum_mul]
        refine sum_congr rfl fun k _ => ?_
        split_ifs <;> push_cast <;> ring
      simp_rw [hterm_prod]
      rw [← Fintype.prod_sum (fun (k : Fin m) (d : S.diffAlphabet) =>
        (S.maskedDiffMass δ d.1 : ℂ) *
          Complex.exp (Complex.I *
            (((if k.val % (ℓ + g) < ℓ then S.r ^ k.val * ((d : ℚ) : ℝ) else 0) *
              (R * t) : ℝ) : ℂ)))]
      refine prod_congr rfl fun k _ => ?_
      split_ifs with hk
      · have hrb : S.r ^ k.val * β ^ (m - 1) = β ^ (m - 1 - k.val) := by
          have hkm : k.val ≤ m - 1 := by have := k.isLt; omega
          have hsplit : m - 1 = k.val + (m - 1 - k.val) := by omega
          conv_lhs => rw [hsplit, pow_add]
          rw [← mul_assoc, ← mul_pow, hrβ, one_pow, one_mul]
        have hcf := S.charFun_maskedDiffPMF hh hδ (β ^ (m - 1 - k.val) * t)
        rw [← hcf]
        refine sum_congr rfl fun d _ => ?_
        rw [S.maskedDiffPMF_toReal]
        congr 4
        dsimp [R]
        calc
          S.r ^ k.val * ((d : ℚ) : ℝ) * (2 * Real.pi * β ^ (m - 1) * t)
            = ((d : ℚ) : ℝ) * (2 * Real.pi * ((S.r ^ k.val * β ^ (m - 1)) * t)) := by ring
          _ = ((d : ℚ) : ℝ) * (2 * Real.pi * (β ^ (m - 1 - k.val) * t)) := by rw [hrb]
      · have hsum1 : ∑ d : S.diffAlphabet, (S.maskedDiffMass δ d.1 : ℂ) = 1 := by
          rw [← Complex.ofReal_sum, Finset.sum_coe_sort S.diffAlphabet (S.maskedDiffMass δ),
            S.sum_maskedDiffMass δ, Complex.ofReal_one]
        simpa only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] using hsum1
    rw [hchar_eq]
    have hre : (∏ k : Fin m,
        if k.val % (ℓ + g) < ℓ
        then ((Real.exp (-G (β ^ (m - 1 - k.val) * t)) : ℝ) : ℂ)
        else (1 : ℂ)).re =
      ∏ k : Fin m,
        if k.val % (ℓ + g) < ℓ then Real.exp (-G (β ^ (m - 1 - k.val) * t)) else 1 := by
      have hcast : (∏ k : Fin m,
          if k.val % (ℓ + g) < ℓ
          then ((Real.exp (-G (β ^ (m - 1 - k.val) * t)) : ℝ) : ℂ)
          else (1 : ℂ)) =
        ((∏ k : Fin m,
          if k.val % (ℓ + g) < ℓ then Real.exp (-G (β ^ (m - 1 - k.val) * t)) else 1 : ℝ) : ℂ) := by
        rw [Complex.ofReal_prod]
        refine prod_congr rfl fun k _ => ?_
        split_ifs <;> simp
      rw [hcast, Complex.ofReal_re]
    rw [hre]
    have hrev : Real.exp (-orbitCost β (fun _ => G) (fun _ : Fin m => false) t) =
        ∏ k : Fin m, Real.exp (-G (β ^ (m - 1 - k.val) * t)) := by
      unfold orbitCost
      rw [← sum_neg_distrib, Real.exp_sum]
      rw [← Equiv.prod_comp (Fin.revPerm (n := m))]
      refine prod_congr rfl fun k _ => ?_
      simp only [Fin.revPerm_apply, Fin.val_rev, show m - (k.val + 1) = m - 1 - k.val by omega]
    rw [hrev]
    refine prod_le_prod (fun k _ => (Real.exp_pos _).le) fun k _ => ?_
    split_ifs
    · exact le_rfl
    · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hG_pot.nonneg _))
  · -- Small-ball bound on `(I, p)` via `scaled_smallBall_of_coupling`.
    intro j
    have hcouple : ∀ᵐ ω ∂μ,
        |S.thinnedSeries ℓ g ω - S.thinnedPartial ℓ g m ω| ≤ L_const / R := by
      refine ae_of_all _ fun ω => ?_
      have hle := S.abs_thinnedSeries_sub_partial_le ℓ g m ω
      have hLR : L_const / R = M_tail * S.r ^ m := by
        rw [hR_eq]
        dsimp [L_const]
        have hrm : S.r ^ m = (β ^ m)⁻¹ := by
          have h1 : S.r ^ m * β ^ m = 1 := by rw [← mul_pow, hrβ, one_pow]
          exact eq_inv_of_mul_eq_one_left h1
        rw [hrm]
        field_simp [hβ_pos.ne', Real.pi_ne_zero]
      rw [hLR]
      exact hle
    have hsc := scaled_smallBall_of_coupling μ (S.thinnedSeries ℓ g) (S.thinnedPartial ℓ g m)
      hR_pos hL_const hα.1.le hcouple hall hC.le j
    -- Identify the measure `{ω | |R * thinnedPartial ℓ g m ω| ≤ j + 1}` with `∑ x ∈ I.filter ..., p x`.
    have hprob_eq :
        (∑ x ∈ I.filter (fun x => |x| ≤ (j : ℝ) + 1), p x) =
          (μ {ω | |R * S.thinnedPartial ℓ g m ω| ≤ (j : ℝ) + 1}).toReal := by
      let W : Finset (Fin m → S.diffAlphabet) :=
        univ.filter fun w => |freq w| ≤ (j : ℝ) + 1
      have hfib_sum : (∑ x ∈ I.filter (fun x => |x| ≤ (j : ℝ) + 1), p x) =
          ∑ w ∈ W, wordProb w := by
        unfold p
        have hfilt_eq : ∀ x ∈ I.filter (fun x => |x| ≤ (j : ℝ) + 1),
            univ.filter (fun w : Fin m → S.diffAlphabet => freq w = x) =
            W.filter (fun w => freq w = x) := by
          intro x hx
          have hxle : |x| ≤ (j : ℝ) + 1 := (mem_filter.mp hx).2
          ext w
          simp only [mem_filter, mem_univ, true_and, W]
          exact ⟨fun h => ⟨h.symm ▸ hxle, h⟩, fun h => h.2⟩
        rw [sum_congr rfl fun x hx => sum_congr (hfilt_eq x hx) (fun _ _ => rfl)]
        exact sum_fiberwise_of_maps_to (s := W) (t := I.filter (fun x => |x| ≤ (j : ℝ) + 1))
          (g := freq) (fun w hw => mem_filter.mpr ⟨mem_image_of_mem freq (mem_univ w),
            (mem_filter.mp hw).2⟩) wordProb
      rw [hfib_sum]
      let proj (ω : ℕ → S.diffAlphabet) : Fin m → S.diffAlphabet := fun k => ω k.val
      have hproj_meas : Measurable proj :=
        measurable_pi_iff.mpr fun k => measurable_pi_apply k.val
      have hpart_eq (ω : ℕ → S.diffAlphabet) :
          R * S.thinnedPartial ℓ g m ω = freq (proj ω) := by
        dsimp [freq, partialWord, thinnedPartial, proj]
        rw [← Fin.sum_univ_eq_sum_range]
        rfl
      have hset : {ω | |R * S.thinnedPartial ℓ g m ω| ≤ (j : ℝ) + 1} = proj ⁻¹' (W : Set _) := by
        ext ω
        simp [W, hpart_eq]
      rw [hset, ← sum_measure_preimage_singleton W (fun _ _ => hproj_meas (measurableSet_singleton _))]
      have hfin (w : Fin m → S.diffAlphabet) : μ (proj ⁻¹' {w}) ≠ ⊤ := measure_ne_top μ _
      rw [ENNReal.toReal_sum (fun w _ => hfin w)]
      refine sum_congr rfl fun w _ => ?_
      change wordProb w = (S.diffDigitMeasure δ hδ' (proj ⁻¹' {w})).toReal
      rw [S.diffDigitMeasure_prefixWord_singleton hδ' m w,
        ENNReal.toReal_ofReal (hwp_nonneg w)]
    rw [hprob_eq]
    refine hsc.trans_eq ?_
    have hdiv : ((j : ℝ) + 1) / R = (β / (2 * Real.pi)) * (((j : ℝ) + 1) / β ^ m) := by
      rw [hR_eq]
      field_simp [hβ_pos.ne', Real.pi_ne_zero]
    rw [hdiv, Real.mul_rpow (div_nonneg hβ_pos.le (by positivity))
      (div_nonneg (by positivity) (pow_nonneg hβ_pos.le _))]
    dsimp [B]
    ring

end
end RationalSelfSimilarMeasures.System
