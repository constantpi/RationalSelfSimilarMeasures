import RationalSelfSimilarMeasures.Section15MomentBound
import RationalSelfSimilarMeasures.Section15Growth
import RationalSelfSimilarMeasures.CollisionSufficiency
import RationalSelfSimilarMeasures.Mixture
import RationalSelfSimilarMeasures.Necessary
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Section 15.4 & Main Equivalence Theorems: Equations (38a) and (62)

This module completes [Application to the Shannon entropy](../PROOF.md#application-to-the-shannon-entropy):
1. **Independent thinned-block + gap decomposition (`System.absolutelyContinuous_of_blockSystem_ac`)**:
   Shows that for any normalized system `S`, absolute continuity of the aggregated block system
   `S.blockSystem N g hN` implies `S.law ≪ volume` by convolving with the independent gap digits.
2. **Conditional block measures and mixture identity (`Section 15.4`)**:
   Constructs the Bernoulli(`p`) environment measure `π_∞`, the measurable family of conditional
   block-series measures `μ_ω`, proves `π_∞.bind μ_ω` recovers the rescaled block-series law,
   and proves the conditional characteristic function factorization and band-integral bound.
3. **Almost-sure `L²` density and mixture absolute continuity**:
   Combines Equation (58) (`twoPotential_moment_summable`), reversal invariance of `π_∞`,
   `ae_summable_of_expected_rpow`, `External.FiniteMeasureFourierCriterion`, and
   `absolutelyContinuous_bind` to prove `S.law ≪ volume` (Equation (38a)) without claiming
   an `L²` density for the mixed measure.
4. **Final theorems**:
   - `shannonEntropySufficiency_of_external` (`ShannonEntropySufficiency`, Equation (38a)),
   - `entropyDensityEquivalence_of_external` (`EntropyDensityEquivalence`, Equation (62)),
   - `absolutelyContinuous_iff_chi_lt_h_of_external` (`S.law ≪ volume ↔ S.chi < S.h`),
   - `singular_iff_h_le_chi_of_external` (`S.law ⟂ₘ volume ↔ S.h ≤ S.chi`).
-/

open scoped BigOperators ENNReal NNReal Classical
open Finset Filter MeasureTheory Topology

namespace RationalSelfSimilarMeasures

noncomputable section

/-! ### Part 1: General measure-theoretic helpers (shells, convolution, Bernoulli PMF) -/

/-- Local copy of the shell-summability integrability criterion (matching `MaskedFourier.lean`). -/
private theorem integrable_of_summable_shells' {β : ℝ} (hβ : 1 < β) {f : ℝ → ℝ}
    (hf : Continuous f) (hf₀ : ∀ x, 0 ≤ f x) (heven : Function.Even f)
    (hs : Summable fun n : ℕ => ∫ t in β ^ n..β ^ (n + 1), f t) :
    Integrable f := by
  let shell : ℕ → ℝ := fun n => ∫ t in β ^ n..β ^ (n + 1), f t
  have hnonneg (n : ℕ) : 0 ≤ shell n :=
    intervalIntegral.integral_nonneg_of_forall
      (pow_le_pow_right₀ hβ.le (Nat.le_succ _)) hf₀
  have hsum (n : ℕ) : (∫ t in 1..β ^ n, f t) = ∑ j ∈ range n, shell j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ← ih]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm
  have hhalf (n : ℕ) : (∫ t in 0..β ^ n, f t) ≤
      (∫ t in 0..1, f t) + ∑' j, shell j := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 1) (hf.intervalIntegrable 1 (β ^ n)), hsum]
    exact add_le_add_right (hs.sum_le_tsum (range n) fun i _ => hnonneg i) _
  have hsymm (b : ℝ) : (∫ t in -b..b, f t) = 2 * (∫ t in 0..b, f t) := by
    have hneg : (∫ t in -b..0, f t) = ∫ t in 0..b, f t := by
      have h := intervalIntegral.integral_comp_neg (f := f) (a := -b) (b := 0)
      have hfun : (fun x => f (-x)) = f := funext heven
      rw [hfun, neg_zero, neg_neg] at h
      exact h
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (-b) 0) (hf.intervalIntegrable 0 b), hneg, two_mul]
  have hpow : Tendsto (fun n : ℕ => β ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hβ
  refine integrable_of_intervalIntegral_norm_bounded
    (2 * ((∫ t in 0..1, f t) + ∑' j, shell j))
    (fun n => (hf.intervalIntegrable (μ := volume) (-(β ^ n)) (β ^ n)).1)
    (tendsto_neg_atTop_atBot.comp hpow) hpow ?_
  refine Filter.Eventually.of_forall fun n => ?_
  simp only [Real.norm_eq_abs, abs_of_nonneg (hf₀ _)]
  rw [hsymm]
  exact mul_le_mul_of_nonneg_left (hhalf n) (by norm_num)

/-- Convolving an absolutely continuous finite measure with any finite measure on `ℝ`
preserves absolute continuity with respect to Lebesgue measure. -/
theorem absolutelyContinuous_add_of_ac_left {μ ν : Measure ℝ}
    [SFinite μ] [SFinite ν] (hμ : μ ≪ volume) :
    (μ.prod ν).map (fun p : ℝ × ℝ => p.1 + p.2) ≪ volume := by
  have hadd_meas : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := by fun_prop
  refine Measure.AbsolutelyContinuous.mk fun A hA hvol => ?_
  rw [Measure.map_apply hadd_meas hA, Measure.prod_apply_symm (hadd_meas hA)]
  refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun y => ?_)
  apply hμ
  have hset : (fun x => (x, y)) ⁻¹' ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' A) = (fun x => x + y) ⁻¹' A := rfl
  rw [hset]
  have hvol_shift : volume ((fun x : ℝ => x + y) ⁻¹' A) = volume A := by
    rw [← Measure.map_apply (by fun_prop) hA, map_add_right_eq_self]
  rw [hvol_shift, hvol]

/-- Bernoulli(`p`) `PMF` on `Bool` (`true ↦ p`, `false ↦ 1 - p`). -/
def bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool => ENNReal.ofReal (if b then p else 1 - p)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1),
      add_sub_cancel, ENNReal.ofReal_one])

theorem bernoulliPMF_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    bernoulliPMF p hp0 hp1 b = ENNReal.ofReal (if b then p else 1 - p) := rfl

/-! ### Part 2: Independent kept-block / gap splitting for a normalized `System` -/

namespace System

variable (S : System)

/-- Splitting `S.law` into the independent sum of the aggregated block law `S.blockSystem`
and the remaining gap-digit series: `SB.law ≪ volume → S.law ≪ volume`. -/
theorem absolutelyContinuous_of_blockSystem_ac (hnorm : S.IsNormalized)
    {N g : ℕ} (hN : 1 ≤ N)
    (hac : (S.blockSystem N g hN).law ≪ volume) : S.law ≪ volume := by
  let L : ℕ := N + g
  have hL_pos : 0 < L := by omega
  let SB := S.blockSystem N g hN
  let Kept := {k : ℕ // k % L < N}
  let Gap := {k : ℕ // ¬ k % L < N}
  let μK : Measure (Kept → S.scores) := Measure.infinitePi fun _ => S.weights.toMeasure
  let μG : Measure (Gap → S.scores) := Measure.infinitePi fun _ => S.weights.toMeasure
  have : IsProbabilityMeasure μK := by dsimp only [μK]; infer_instance
  have : IsProbabilityMeasure μG := by dsimp only [μG]; infer_instance
  -- Measurable equivalence splitting `ℕ → S.scores` into `(Kept → S.scores) × (Gap → S.scores)`.
  let unsplit : (Kept → S.scores) × (Gap → S.scores) → (ℕ → S.scores) :=
    fun p k => if hk : k % L < N then p.1 (⟨k, hk⟩ : Kept) else p.2 (⟨k, hk⟩ : Gap)
  have hunsplit_meas : Measurable unsplit := by
    refine measurable_pi_iff.mpr fun k => ?_
    dsimp only [unsplit]
    split_ifs with hk
    · exact (measurable_pi_apply (⟨k, hk⟩ : Kept)).comp measurable_fst
    · exact (measurable_pi_apply (⟨k, hk⟩ : Gap)).comp measurable_snd
  have hscore_eq : (μK.prod μG).map unsplit = S.scoreMeasure := by
    apply Measure.eq_infinitePi
    intro s t _
    rw [Measure.map_apply hunsplit_meas
      (MeasurableSet.pi s.countable_toSet fun _ _ => MeasurableSet.of_discrete)]
    let sK : Finset Kept := (s.filter fun k => k % L < N).attach.map
      ⟨fun x : {k // k ∈ s.filter fun k => k % L < N} => (⟨x.1, (mem_filter.mp x.2).2⟩ : Kept),
        fun x y h => Subtype.ext (congrArg (fun z : Kept => z.1) h)⟩
    let sG : Finset Gap := (s.filter fun k => ¬ k % L < N).attach.map
      ⟨fun x : {k // k ∈ s.filter fun k => ¬ k % L < N} => (⟨x.1, (mem_filter.mp x.2).2⟩ : Gap),
        fun x y h => Subtype.ext (congrArg (fun z : Gap => z.1) h)⟩
    let tK : Kept → Set S.scores := fun k => t k.1
    let tG : Gap → Set S.scores := fun k => t k.1
    have hpre : unsplit ⁻¹' Set.pi (s : Set ℕ) t =
        (Set.pi (sK : Set Kept) tK) ×ˢ (Set.pi (sG : Set Gap) tG) := by
      ext ⟨dK, dG⟩
      simp only [Set.mem_preimage, Set.mem_pi, mem_coe, Set.mem_prod, unsplit, tK, tG]
      constructor
      · intro h
        constructor
        · intro k hk
          obtain ⟨⟨m, hm⟩, _, rfl⟩ := Finset.mem_map.mp hk
          have hm1 := (mem_filter.mp hm).1
          have hm2 := (mem_filter.mp hm).2
          have h1 := h m hm1
          simp only [hm2, ↓reduceDIte] at h1
          exact h1
        · intro k hk
          obtain ⟨⟨m, hm⟩, _, rfl⟩ := Finset.mem_map.mp hk
          have hm1 := (mem_filter.mp hm).1
          have hm2 := (mem_filter.mp hm).2
          have h1 := h m hm1
          simp only [hm2, ↓reduceDIte] at h1
          exact h1
      · rintro ⟨hK, hG⟩ k hk
        split_ifs with hmod
        · exact hK ⟨k, hmod⟩ (Finset.mem_map.mpr ⟨⟨k, mem_filter.mpr ⟨hk, hmod⟩⟩, mem_attach _ _, rfl⟩)
        · exact hG ⟨k, hmod⟩ (Finset.mem_map.mpr ⟨⟨k, mem_filter.mpr ⟨hk, hmod⟩⟩, mem_attach _ _, rfl⟩)
    rw [hpre, Measure.prod_prod]
    dsimp only [μK, μG]
    rw [Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete),
      Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
    have hprodK : (∏ k ∈ sK, S.weights.toMeasure (tK k)) =
        ∏ k ∈ s.filter (fun k => k % L < N), S.weights.toMeasure (t k) := by
      dsimp only [sK, tK]
      rw [Finset.prod_map]
      exact Finset.prod_attach _ (fun k => S.weights.toMeasure (t k))
    have hprodG : (∏ k ∈ sG, S.weights.toMeasure (tG k)) =
        ∏ k ∈ s.filter (fun k => ¬ k % L < N), S.weights.toMeasure (t k) := by
      dsimp only [sG, tG]
      rw [Finset.prod_map]
      exact Finset.prod_attach _ (fun k => S.weights.toMeasure (t k))
    rw [hprodK, hprodG, Finset.prod_filter_mul_prod_filter_not]
  -- Define `blockProj : (Kept → S.scores) → (ℕ → SB.scores)` and `gapSum : (Gap → S.scores) → ℝ`.
  let blockProj (dK : Kept → S.scores) : ℕ → SB.scores := fun q =>
    ⟨(S.blockInt N (fun i : Fin N =>
        dK ⟨q * L + i.val, by
          dsimp only [L]
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
          exact i.isLt⟩) : ℚ) / (S.b : ℚ) ^ (N - 1),
      mem_image_of_mem (fun z : ℤ => (z : ℚ) / (S.b : ℚ) ^ (N - 1))
        (mem_image_of_mem _ (mem_univ _))⟩
  have hblockProj_meas : Measurable blockProj := by
    refine measurable_pi_iff.mpr fun q => ?_
    let f : (Fin N → S.scores) → SB.scores := fun w =>
      ⟨(S.blockInt N w : ℚ) / (S.b : ℚ) ^ (N - 1),
        mem_image_of_mem (fun z : ℤ => (z : ℚ) / (S.b : ℚ) ^ (N - 1))
          (mem_image_of_mem _ (mem_univ _))⟩
    have hcomp : (fun dK : Kept → S.scores => blockProj dK q) =
        f ∘ fun dK (i : Fin N) => dK ⟨q * L + i.val, by
          dsimp only [L]
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
          exact i.isLt⟩ := rfl
    rw [hcomp]
    exact (Measurable.of_discrete (f := f)).comp
      (measurable_pi_iff.mpr fun i => measurable_pi_apply _)
  let gapTerm (dG : Gap → S.scores) (k : ℕ) : ℝ :=
    if hk : k % L < N then 0 else S.r ^ k * ((dG ⟨k, hk⟩ : ℚ) : ℝ)
  let gapSum (dG : Gap → S.scores) : ℝ := ∑' k : ℕ, gapTerm dG k
  have hgapSum_meas : Measurable gapSum := by
    refine Measurable.tsum fun k => ?_
    dsimp only [gapTerm]
    split_ifs with hk
    · exact measurable_const
    · exact measurable_const.mul
        ((Measurable.of_discrete (f := fun d : S.scores => ((d : ℚ) : ℝ))).comp
          (measurable_pi_apply (⟨k, hk⟩ : Gap)))
  -- Show `μK.map blockProj = SB.scoreMeasure` via `Measure.eq_infinitePi`.
  have hmap_block : μK.map blockProj = SB.scoreMeasure := by
    apply Measure.eq_infinitePi
    intro s t _
    rw [Measure.map_apply hblockProj_meas
      (MeasurableSet.pi s.countable_toSet fun _ _ => MeasurableSet.of_discrete)]
    let fB : (Fin N → S.scores) → SB.scores := fun w =>
      ⟨(S.blockInt N w : ℚ) / (S.b : ℚ) ^ (N - 1),
        mem_image_of_mem (fun z : ℤ => (z : ℚ) / (S.b : ℚ) ^ (N - 1))
          (mem_image_of_mem _ (mem_univ _))⟩
    let allowed (q : s) : Finset (Fin N → S.scores) := univ.filter fun w => fB w ∈ t q.1
    let Gset : Finset ((q : s) → (Fin N → S.scores)) := Fintype.piFinset allowed
    let coord : s × Fin N → Kept := fun qi =>
      ⟨qi.1.1 * L + qi.2.val, by
        dsimp only [L]
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by have := qi.2.isLt; omega)]
        exact qi.2.isLt⟩
    have hcoord_inj : Function.Injective coord := by
      rintro ⟨⟨q₁, hq₁⟩, i₁⟩ ⟨⟨q₂, hq₂⟩, i₂⟩ heq
      have hval : q₁ * L + i₁.val = q₂ * L + i₂.val := congrArg Subtype.val heq
      have hmod : i₁.val = i₂.val := by
        have hm := congrArg (· % L) hval
        dsimp only [L] at hm
        rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
          Nat.mod_eq_of_lt (by have := i₁.isLt; omega),
          Nat.mod_eq_of_lt (by have := i₂.isLt; omega)] at hm
        exact hm
      have hq : q₁ = q₂ := Nat.eq_of_mul_eq_mul_right hL_pos (by omega)
      exact Prod.ext (Subtype.ext hq) (Fin.ext hmod)
    let cyl (W : (q : s) → (Fin N → S.scores)) : Set (Kept → S.scores) :=
      {dK | ∀ (q : s) (i : Fin N), dK (coord (q, i)) = W q i}
    let I : Finset Kept := univ.image coord
    have hcyl_box (W : (q : s) → (Fin N → S.scores)) :
        ∃ g_set : Kept → Set S.scores, cyl W = Set.pi (I : Set Kept) g_set ∧
          ∀ qi : s × Fin N, g_set (coord qi) = {W qi.1 qi.2} := by
      let g_set (k : Kept) : Set S.scores :=
        if h : ∃ qi : s × Fin N, coord qi = k then {W h.choose.1 h.choose.2} else Set.univ
      refine ⟨g_set, ?_, ?_⟩
      · ext dK
        simp only [cyl, Set.mem_ofPred_eq, Set.mem_pi, mem_coe, I, mem_image, mem_univ, true_and]
        constructor
        · rintro hd k ⟨qi, rfl⟩
          have hex : ∃ qi' : s × Fin N, coord qi' = coord qi := ⟨qi, rfl⟩
          have hch : hex.choose = qi := hcoord_inj hex.choose_spec
          change dK (coord qi) ∈ g_set (coord qi)
          simp only [g_set, dif_pos hex, Set.mem_singleton_iff, hch]
          exact hd qi.1 qi.2
        · intro hd q i
          have hmem := hd (coord (q, i)) ⟨(q, i), rfl⟩
          have hex : ∃ qi' : s × Fin N, coord qi' = coord (q, i) := ⟨(q, i), rfl⟩
          have hch : hex.choose = (q, i) := hcoord_inj hex.choose_spec
          simp only [g_set, dif_pos hex, Set.mem_singleton_iff, hch] at hmem
          exact hmem
      · intro qi
        have hex : ∃ qi' : s × Fin N, coord qi' = coord qi := ⟨qi, rfl⟩
        have hch : hex.choose = qi := hcoord_inj hex.choose_spec
        simp only [g_set, dif_pos hex, hch]
    have hcyl_meas (W) : MeasurableSet (cyl W) := by
      obtain ⟨g_set, hbox, _⟩ := hcyl_box W
      rw [hbox]; exact MeasurableSet.pi I.countable_toSet fun _ _ => MeasurableSet.of_discrete
    have hcyl_measure (W) : μK (cyl W) = ∏ q : s, ∏ i : Fin N, S.weights (W q i) := by
      obtain ⟨g_set, hbox, hg⟩ := hcyl_box W
      rw [hbox]; dsimp only [μK]
      rw [Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete),
        show I = univ.image coord from rfl,
        prod_image (fun a _ b _ h => hcoord_inj h), Fintype.prod_prod_type]
      refine prod_congr rfl fun q _ => prod_congr rfl fun i _ => ?_
      rw [hg (q, i), PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    have hpre : blockProj ⁻¹' Set.pi (s : Set ℕ) t = ⋃ W ∈ Gset, cyl W := by
      ext dK
      simp only [Set.mem_preimage, Set.mem_pi, mem_coe, Set.mem_iUnion, cyl, Set.mem_ofPred_eq,
        Gset, Fintype.mem_piFinset, allowed, mem_filter, mem_univ, true_and]
      constructor
      · intro hd
        refine ⟨fun q i => dK (coord (q, i)), fun q => hd q.1 q.2, fun _ _ => rfl⟩
      · rintro ⟨W, hW, hd⟩ q hq
        have heq : (fun i : Fin N => dK (coord (⟨q, hq⟩, i))) = W ⟨q, hq⟩ :=
          funext fun i => hd ⟨q, hq⟩ i
        simpa only [blockProj, fB, coord, heq] using hW ⟨q, hq⟩
    have hdisj : Set.PairwiseDisjoint (Gset : Set ((q : s) → (Fin N → S.scores))) cyl := by
      intro W₁ _ W₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro dK h1 h2; apply hne; funext q i; exact (h1 q i).symm.trans (h2 q i)
    rw [hpre, measure_biUnion_finset hdisj (fun W _ => hcyl_meas W)]
    simp_rw [hcyl_measure]
    have hGsum : (∑ W ∈ Gset, ∏ q : s, ∏ i : Fin N, S.weights (W q i)) =
        ∑ W : (q : s) → (Fin N → S.scores),
          ∏ q : s, if W q ∈ allowed q then ∏ i : Fin N, S.weights (W q i) else 0 := by
      rw [show Gset = univ.filter (fun W => ∀ q : s, W q ∈ allowed q) by
        ext W; simp [Gset, Fintype.mem_piFinset], sum_filter]
      refine sum_congr rfl fun W _ => ?_
      by_cases hW : ∀ q : s, W q ∈ allowed q
      · rw [if_pos hW]; exact prod_congr rfl fun q _ => (if_pos (hW q)).symm
      · rw [if_neg hW]; push Not at hW; obtain ⟨q, hq⟩ := hW
        exact (prod_eq_zero (mem_univ q) (if_neg hq)).symm
    rw [hGsum, ← Fintype.prod_sum (fun (q : s) (w : Fin N → S.scores) =>
        if w ∈ allowed q then ∏ i : Fin N, S.weights (w i) else 0),
      ← prod_coe_sort s (fun q => SB.weights.toMeasure (t q))]
    refine prod_congr rfl fun q _ => ?_
    rw [← sum_filter, show univ.filter (fun w => w ∈ allowed q) = allowed q by ext; simp]
    have hword_pmf (w : Fin N → S.scores) :
        (∏ i : Fin N, S.weights (w i)) = ENNReal.ofReal (S.wordWeight N w) := by
      unfold wordWeight
      rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
      exact prod_congr rfl fun i _ => (ENNReal.ofReal_toReal (S.weights.apply_ne_top _)).symm
    simp_rw [hword_pmf]
    let Tset : Finset SB.scores := univ.filter fun v => v ∈ t q.1
    rw [← sum_fiberwise_of_maps_to (s := allowed q) (t := Tset) (g := fB)
      (fun w hw => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩)]
    have hT_eq (v : SB.scores) (hv : v ∈ Tset) :
        (∑ w ∈ (allowed q).filter (fun w => fB w = v), ENNReal.ofReal (S.wordWeight N w)) =
          SB.weights v := by
      obtain ⟨z, hz, hzv⟩ := mem_image.mp v.2
      have hveq : v = ⟨(z : ℚ) / (S.b : ℚ) ^ (N - 1),
          mem_image_of_mem (fun u : ℤ => (u : ℚ) / (S.b : ℚ) ^ (N - 1)) hz⟩ := Subtype.ext hzv.symm
      have hfilt : (allowed q).filter (fun w => fB w = v) =
          univ.filter (fun w : Fin N → S.scores => S.blockInt N w = z) := by
        ext w
        simp only [mem_filter, allowed, mem_univ, true_and]
        constructor
        · rintro ⟨_, hfv⟩
          have hqeq : ((S.blockInt N w : ℚ) / (S.b : ℚ) ^ (N - 1)) = (z : ℚ) / (S.b : ℚ) ^ (N - 1) := by
            have := congrArg Subtype.val hfv
            rw [hveq] at this; exact this
          have hb : (S.b : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr ((zero_lt_one.trans S.one_lt_a).trans S.a_lt_b).ne'
          exact_mod_cast (div_left_inj' (pow_ne_zero _ hb)).mp hqeq
        · intro hbz
          have hfv : fB w = v := by rw [hveq]; exact Subtype.ext (by simp [fB, hbz])
          exact ⟨hfv.symm ▸ (mem_filter.mp hv).2, hfv⟩
      rw [hfilt, ← ENNReal.ofReal_sum_of_nonneg (fun w _ => S.wordWeight_nonneg N w),
        hveq, ← ENNReal.ofReal_toReal (SB.weights.apply_ne_top _),
        S.blockSystem_weight_toReal N g hN z hz]
      rfl
    rw [sum_congr rfl hT_eq, PMF.toMeasure_apply_fintype, sum_filter]
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ t q.1 <;> simp [Set.indicator, hv]
  -- Pointwise identity: `S.randomSum (unsplit (dK, dG)) = SB.randomSum (blockProj dK) + gapSum dG`.
  have hsum_split (p : (Kept → S.scores) × (Gap → S.scores)) :
      S.randomSum (unsplit p) = SB.randomSum (blockProj p.1) + gapSum p.2 := by
    let keptTerm (k : ℕ) : ℝ :=
      if hk : k % L < N then S.r ^ k * ((p.1 ⟨k, hk⟩ : ℚ) : ℝ) else 0
    have hterm_add (k : ℕ) :
        S.r ^ k * ((unsplit p k : ℚ) : ℝ) = keptTerm k + gapTerm p.2 k := by
      dsimp only [unsplit, keptTerm, gapTerm]
      split_ifs <;> ring
    have hsumm_K : Summable keptTerm := by
      let B : ℝ := ∑ q ∈ S.scores, |(q : ℝ)|
      have hg := (summable_geometric_of_lt_one S.r_pos.le S.r_lt_one).mul_right B
      refine Summable.of_norm_bounded hg fun k => ?_
      dsimp only [keptTerm]
      split_ifs
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg S.r_pos.le _)]
        exact mul_le_mul_of_nonneg_left
          (single_le_sum (f := fun q : ℚ => |(q : ℝ)|) (fun _ _ => abs_nonneg _) (p.1 _).2)
          (pow_nonneg S.r_pos.le _)
      · rw [norm_zero]
        exact mul_nonneg (pow_nonneg S.r_pos.le _) (sum_nonneg fun _ _ => abs_nonneg _)
    have hsumm_G : Summable (gapTerm p.2) := by
      let B : ℝ := ∑ q ∈ S.scores, |(q : ℝ)|
      have hg := (summable_geometric_of_lt_one S.r_pos.le S.r_lt_one).mul_right B
      refine Summable.of_norm_bounded hg fun k => ?_
      dsimp only [gapTerm]
      split_ifs
      · rw [norm_zero]
        exact mul_nonneg (pow_nonneg S.r_pos.le _) (sum_nonneg fun _ _ => abs_nonneg _)
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg S.r_pos.le _)]
        exact mul_le_mul_of_nonneg_left
          (single_le_sum (f := fun q : ℚ => |(q : ℝ)|) (fun _ _ => abs_nonneg _) (p.2 _).2)
          (pow_nonneg S.r_pos.le _)
    have hkept_eq : ∑' k : ℕ, keptTerm k = SB.randomSum (blockProj p.1) := by
      have hpart (M : ℕ) :
          ∑ k ∈ range (M * L), keptTerm k =
            ∑ q ∈ range M, SB.r ^ q * ((blockProj p.1 q : ℚ) : ℝ) := by
        induction M with
        | zero => simp
        | succ M ih =>
          rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
          congr 1
          rw [show L = N + g from rfl, sum_range_add]
          have hzero : ∑ j ∈ range g, keptTerm (M * L + (N + j)) = 0 := by
            refine sum_eq_zero fun j hj => ?_
            have hmod : (M * L + (N + j)) % L = N + j := by
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by have := mem_range.mp hj; omega)]
            dsimp only [keptTerm]; rw [dif_neg (by omega)]
          rw [hzero, add_zero]
          have hblk_cast : ((blockProj p.1 M : ℚ) : ℝ) =
              ∑ i : Fin N, S.r ^ i.val * ((p.1 ⟨M * L + i.val, by
                dsimp only [L]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by have := i.isLt; omega)]; exact i.isLt⟩ : ℚ) : ℝ) := by
            change (((S.blockInt N _ : ℚ) / (S.b : ℚ) ^ (N - 1) : ℚ) : ℝ) = _
            rw [S.blockInt_cast_div hnorm N, Rat.cast_sum]
            refine sum_congr rfl fun i _ => ?_
            rw [Rat.cast_mul, Rat.cast_pow, S.rQ_cast]
          rw [hblk_cast, S.blockSystem_r N g hN, mul_sum, ← Fin.sum_univ_eq_sum_range]
          refine sum_congr rfl fun i _ => ?_
          have hmod : (M * L + i.val) % L = i.val := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
          have hlt : (M * L + i.val) % L < N := by rw [hmod]; exact i.isLt
          have hpow : S.r ^ (M * L + i.val) = (S.r ^ L) ^ M * S.r ^ i.val := by
            rw [pow_add, mul_comm M L, pow_mul]
          dsimp only [keptTerm]
          rw [dif_pos hlt, hpow, mul_assoc]
      have ht1 : Tendsto (fun M : ℕ => ∑ k ∈ range (M * L), keptTerm k)
          atTop (𝓝 (∑' k : ℕ, keptTerm k)) := by
        have hmul : Tendsto (fun M : ℕ => M * L) atTop atTop :=
          tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => le_trans ha (Nat.le_mul_of_pos_right a hL_pos)⟩
        exact hsumm_K.hasSum.tendsto_sum_nat.comp hmul
      have ht2 : Tendsto (fun M : ℕ => ∑ q ∈ range M, SB.r ^ q * ((blockProj p.1 q : ℚ) : ℝ))
          atTop (𝓝 (SB.randomSum (blockProj p.1))) :=
        (SB.summable_randomSum (blockProj p.1)).hasSum.tendsto_sum_nat
      simp_rw [hpart] at ht1
      exact tendsto_nhds_unique ht1 ht2
    change (∑' k : ℕ, S.r ^ k * ((unsplit p k : ℚ) : ℝ)) = SB.randomSum (blockProj p.1) + gapSum p.2
    simp_rw [hterm_add]
    rw [hsumm_K.tsum_add hsumm_G, hkept_eq]
  -- Conclude `S.law = (SB.law.prod (μG.map gapSum)).map (· + ·)` and apply convolution AC!
  have hlaw_eq : S.law = (SB.law.prod (μG.map gapSum)).map (fun p : ℝ × ℝ => p.1 + p.2) := by
    have hprod_map :
        SB.law.prod (μG.map gapSum) =
          (μK.prod μG).map (fun p => (SB.randomSum (blockProj p.1), gapSum p.2)) := by
      have hSB_law : SB.law = μK.map (SB.randomSum ∘ blockProj) := by
        unfold law
        rw [← hmap_block, Measure.map_map SB.measurable_randomSum hblockProj_meas]
      rw [hSB_law, Measure.map_prod_map μK μG (SB.measurable_randomSum.comp hblockProj_meas) hgapSum_meas]
      rfl
    have hpair_meas : Measurable (fun p : (Kept → S.scores) × (Gap → S.scores) =>
        (SB.randomSum (blockProj p.1), gapSum p.2)) :=
      ((SB.measurable_randomSum.comp hblockProj_meas).comp measurable_fst).prodMk
        (hgapSum_meas.comp measurable_snd)
    change S.scoreMeasure.map S.randomSum = _
    rw [← hscore_eq, Measure.map_map S.measurable_randomSum hunsplit_meas,
      hprod_map, Measure.map_map (by fun_prop) hpair_meas]
    congr 1
    exact funext hsum_split
  rw [hlaw_eq]
  have : IsProbabilityMeasure (μG.map gapSum) := Measure.isProbabilityMeasure_map hgapSum_meas.aemeasurable
  exact absolutelyContinuous_add_of_ac_left hac

/-! ### Part 3: Section 15.4 — Conditional Measures `μ_ω`, Fourier Product, and Mixture AC -/

/-- Conditional block `PMF` on `S.blockIntAlphabet N` given environment bit `b'`. -/
def condBlockPMF (N : ℕ) (hN : 3 ≤ N) (c₀ : ℝ)
    (hp0 : 0 < S.exceptionProb c₀ (N - 2)) (hp1 : S.exceptionProb c₀ (N - 2) < 1)
    (b' : Bool) : PMF (S.blockIntAlphabet N) :=
  PMF.ofFintype
    (fun v : S.blockIntAlphabet N => ENNReal.ofReal (S.condBlockMass N hN c₀ b' v.1))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => S.condBlockMass_nonneg N hN c₀ hp0 hp1 b' v.1),
        Finset.sum_coe_sort (S.blockIntAlphabet N) (S.condBlockMass N hN c₀ b'),
        S.sum_condBlockMass N hN c₀ hp0 hp1 b', ENNReal.ofReal_one])

/-- Unconditional block `PMF` on `S.blockIntAlphabet N`. -/
def uncondBlockPMF (N : ℕ) : PMF (S.blockIntAlphabet N) :=
  PMF.ofFintype
    (fun v : S.blockIntAlphabet N => ENNReal.ofReal (S.blockIntMass N v.1))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => S.blockIntMass_nonneg N v.1),
        Finset.sum_coe_sort (S.blockIntAlphabet N) (S.blockIntMass N),
        S.sum_blockIntMass N, ENNReal.ofReal_one])

/-- Conditional block-series law `μ_ω` for a fixed environment sequence `ω : ℕ → Bool`
(on the integer-scaled block values `V = b^(N-1) ∑ r^i D_i`). -/
def condBlockSeriesLaw (N g : ℕ) (hN : 3 ≤ N) (c₀ : ℝ)
    (hp0 : 0 < S.exceptionProb c₀ (N - 2)) (hp1 : S.exceptionProb c₀ (N - 2) < 1)
    (ω : ℕ → Bool) : Measure ℝ :=
  (Measure.infinitePi fun q : ℕ => (S.condBlockPMF N hN c₀ hp0 hp1 (ω q)).toMeasure).map
    (fun v : ℕ → S.blockIntAlphabet N => ∑' q : ℕ, (S.r ^ (N + g)) ^ q * (v q : ℝ))

private theorem measurable_intBlockSeries (N g : ℕ) :
    Measurable (fun v : ℕ → S.blockIntAlphabet N => ∑' q : ℕ, (S.r ^ (N + g)) ^ q * (v q : ℝ)) := by
  refine Measurable.tsum fun q => measurable_const.mul ?_
  exact (Measurable.of_discrete (f := fun z : S.blockIntAlphabet N => (z.1 : ℝ))).comp
    (measurable_pi_apply q)

private theorem summable_intBlockSeries {N g : ℕ} (hN : 1 ≤ N) (v : ℕ → S.blockIntAlphabet N) :
    Summable (fun q : ℕ => (S.r ^ (N + g)) ^ q * (v q : ℝ)) := by
  have hR_nn : 0 ≤ S.r ^ (N + g) := pow_nonneg S.r_pos.le _
  have hR_lt : S.r ^ (N + g) < 1 := pow_lt_one₀ S.r_pos.le S.r_lt_one (by omega)
  let B : ℝ := ∑ z ∈ S.blockIntAlphabet N, |(z : ℝ)|
  have hg := (summable_geometric_of_lt_one hR_nn hR_lt).mul_right B
  refine Summable.of_norm_bounded hg fun q => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hR_nn _)]
  exact mul_le_mul_of_nonneg_left
    (single_le_sum (f := fun z : ℤ => |(z : ℝ)|) (fun _ _ => abs_nonneg _) (v q).2)
    (pow_nonneg hR_nn _)

theorem condBlockSeriesLaw_isProbability (N g : ℕ) (hN : 3 ≤ N) (c₀ : ℝ)
    (hp0 : 0 < S.exceptionProb c₀ (N - 2)) (hp1 : S.exceptionProb c₀ (N - 2) < 1)
    (ω : ℕ → Bool) :
    IsProbabilityMeasure (S.condBlockSeriesLaw N g hN c₀ hp0 hp1 ω) := by
  unfold condBlockSeriesLaw
  have : IsProbabilityMeasure
      (Measure.infinitePi fun q : ℕ => (S.condBlockPMF N hN c₀ hp0 hp1 (ω q)).toMeasure) := by
    infer_instance
  exact Measure.isProbabilityMeasure_map (S.measurable_intBlockSeries N g).aemeasurable

/-- Measurability of `ω ↦ condBlockSeriesLaw ω` (for `Measure.bind`). -/
theorem measurable_condBlockSeriesLaw (N g : ℕ) (hN : 3 ≤ N) (c₀ : ℝ)
    (hp0 : 0 < S.exceptionProb c₀ (N - 2)) (hp1 : S.exceptionProb c₀ (N - 2) < 1) :
    Measurable (S.condBlockSeriesLaw N g hN c₀ hp0 hp1) := by
  let κ₀ (ω : ℕ → Bool) : Measure (ℕ → S.blockIntAlphabet N) :=
    Measure.infinitePi fun q : ℕ => (S.condBlockPMF N hN c₀ hp0 hp1 (ω q)).toMeasure
  have hκ₀_prob (ω : ℕ → Bool) : IsProbabilityMeasure (κ₀ ω) := by dsimp only [κ₀]; infer_instance
  have hκ₀_meas : ∀ E : Set (ℕ → S.blockIntAlphabet N), MeasurableSet E →
      Measurable (fun ω => κ₀ ω E) := by
    refine MeasurableSpace.induction_on_inter
      (s := MeasureTheory.squareCylinders fun _ : ℕ => {t : Set (S.blockIntAlphabet N) | MeasurableSet t})
      MeasureTheory.generateFrom_squareCylinders.symm
      (MeasureTheory.isPiSystem_squareCylinders
        (fun _ _ hs _ ht _ => Set.mem_ofPred.mpr ((Set.mem_ofPred.mp hs).inter (Set.mem_ofPred.mp ht)))
        (fun _ => Set.mem_ofPred.mpr MeasurableSet.univ))
      ?_ ?_ ?_ ?_
    · simp only [measure_empty]; exact measurable_const
    · rintro E ⟨s, t, _, rfl⟩
      have heq : (fun ω => κ₀ ω (Set.pi (s : Set ℕ) t)) =
          fun ω => ∏ q ∈ s, (S.condBlockPMF N hN c₀ hp0 hp1 (ω q)).toMeasure (t q) := by
        funext ω
        exact Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)
      rw [heq]
      refine Finset.measurable_prod s fun q _ => ?_
      exact (Measurable.of_discrete (f := fun b : Bool =>
        (S.condBlockPMF N hN c₀ hp0 hp1 b).toMeasure (t q))).comp (measurable_pi_apply q)
    · intro E hE ih
      have heq : (fun ω => κ₀ ω Eᶜ) = fun ω => 1 - κ₀ ω E := by
        funext ω
        rw [measure_compl hE (measure_ne_top (κ₀ ω) E), measure_univ]
      rw [heq]
      exact measurable_const.sub ih
    · intro f hdisj hfm ih
      have heq : (fun ω => κ₀ ω (⋃ i, f i)) = fun ω => ∑' i, κ₀ ω (f i) := by
        funext ω; exact measure_iUnion hdisj hfm
      rw [heq]
      exact Measurable.tsum ih
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have heq : (fun ω => S.condBlockSeriesLaw N g hN c₀ hp0 hp1 ω A) =
      fun ω => κ₀ ω ((fun v : ℕ → S.blockIntAlphabet N => ∑' q : ℕ, (S.r ^ (N + g)) ^ q * (v q : ℝ)) ⁻¹' A) := by
    funext ω
    unfold condBlockSeriesLaw
    exact Measure.map_apply (S.measurable_intBlockSeries N g) hA
  rw [heq]
  exact hκ₀_meas _ (S.measurable_intBlockSeries N g hA)

/-- Mixture identity: averaging `condBlockSeriesLaw ω` over the IID Bernoulli(`p`) environment
measure `π_∞` recovers the rescaled block-system law `(S.blockSystem N g _).law.map (b^(N-1) * ·)`. -/
theorem bind_condBlockSeriesLaw_eq (N g : ℕ) (hN : 3 ≤ N) (c₀ : ℝ)
    (hp0 : 0 < S.exceptionProb c₀ (N - 2)) (hp1 : S.exceptionProb c₀ (N - 2) < 1) :
    let p := S.exceptionProb c₀ (N - 2)
    let π_inf : Measure (ℕ → Bool) := Measure.infinitePi fun _ => (bernoulliPMF p hp0.le hp1.le).toMeasure
    π_inf.bind (S.condBlockSeriesLaw N g hN c₀ hp0 hp1) =
      (S.blockSystem N g (by omega)).law.map (fun x : ℝ => (S.b : ℝ) ^ (N - 1) * x) := by
  dsimp only
  let p := S.exceptionProb c₀ (N - 2)
  let π_inf : Measure (ℕ → Bool) := Measure.infinitePi fun _ => (bernoulliPMF p hp0.le hp1.le).toMeasure
  have : IsProbabilityMeasure π_inf := by dsimp only [π_inf]; infer_instance
  let κ₀ (ω : ℕ → Bool) : Measure (ℕ → S.blockIntAlphabet N) :=
    Measure.infinitePi fun q : ℕ => (S.condBlockPMF N hN c₀ hp0 hp1 (ω q)).toMeasure
  let μ_uncond : Measure (ℕ → S.blockIntAlphabet N) :=
    Measure.infinitePi fun _ : ℕ => (S.uncondBlockPMF N).toMeasure
  have hκ₀_meas : Measurable κ₀ := by
    refine Measure.measurable_of_measurable_coe _ ?_
    refine MeasurableSpace.induction_on_inter
      (s := MeasureTheory.squareCylinders fun _ : ℕ => {t : Set (S.blockIntAlphabet N) | MeasurableSet t})
      MeasureTheory.generateFrom_squareCylinders.symm
      (MeasureTheory.isPiSystem_squareCylinders
        (fun _ _ hs _ ht _ => Set.mem_ofPred.mpr ((Set.mem_ofPred.mp hs).inter (Set.mem_ofPred.mp ht)))
        (fun _ => Set.mem_ofPred.mpr MeasurableSet.univ))
      (by simp only [measure_empty]; exact measurable_const)
      (by
        rintro E ⟨s, t, _, rfl⟩
        have heq : (fun ω => κ₀ ω (Set.pi (s : Set ℕ) t)) =
            fun ω => ∏ q ∈ s, (S.condBlockPMF N hN c₀ hp0 hp1 (ω q)).toMeasure (t q) :=
          funext fun ω => Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)
        rw [heq]
        exact Finset.measurable_prod s fun q _ =>
          (Measurable.of_discrete (f := fun b : Bool =>
            (S.condBlockPMF N hN c₀ hp0 hp1 b).toMeasure (t q))).comp (measurable_pi_apply q))
      (by
        intro E hE ih
        have heq : (fun ω => κ₀ ω Eᶜ) = fun ω => 1 - κ₀ ω E :=
          funext fun ω => by rw [measure_compl hE (measure_ne_top (κ₀ ω) E), measure_univ]
        rw [heq]; exact measurable_const.sub ih)
      (by
        intro f hdisj hfm ih
        have heq : (fun ω => κ₀ ω (⋃ i, f i)) = fun ω => ∑' i, κ₀ ω (f i) :=
          funext fun ω => measure_iUnion hdisj hfm
        rw [heq]; exact Measurable.tsum ih)
  -- Step 1: `π_inf.bind κ₀ = μ_uncond` via `Measure.eq_infinitePi`.
  have hbind_seq : π_inf.bind κ₀ = μ_uncond := by
    apply Measure.eq_infinitePi
    intro s t _
    rw [Measure.bind_apply (MeasurableSet.pi s.countable_toSet fun _ _ => MeasurableSet.of_discrete)
      hκ₀_meas.aemeasurable]
    have hint_eq (ω : ℕ → Bool) :
        κ₀ ω (Set.pi (s : Set ℕ) t) =
          ∏ q ∈ s, (S.condBlockPMF N hN c₀ hp0 hp1 (ω q)).toMeasure (t q) :=
      Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)
    simp_rw [hint_eq]
    -- Partition `ℕ → Bool` by the finite restriction `ω|_s : s → Bool`.
    let proj (ω : ℕ → Bool) : s → Bool := fun q => ω q.1
    have hproj_meas : Measurable proj := measurable_pi_iff.mpr fun q => measurable_pi_apply q.1
    let g_val (b : s → Bool) : ℝ≥0∞ := ∏ q : s, (S.condBlockPMF N hN c₀ hp0 hp1 (b q)).toMeasure (t q.1)
    have hf_eq : (fun ω : ℕ → Bool => ∏ q ∈ s, (S.condBlockPMF N hN c₀ hp0 hp1 (ω q)).toMeasure (t q)) =
        fun ω => ∑ b : s → Bool, (proj ⁻¹' {b}).indicator (fun _ => g_val b) ω := by
      funext ω
      rw [← prod_coe_sort s (fun q => (S.condBlockPMF N hN c₀ hp0 hp1 (ω q)).toMeasure (t q))]
      have hite : ∀ b : s → Bool,
          (proj ⁻¹' {b}).indicator (fun _ => g_val b) ω = if proj ω = b then g_val b else 0 := fun b => by
        by_cases h : proj ω = b
        · rw [if_pos h, Set.indicator_of_mem (Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr h))]
        · rw [if_neg h, Set.indicator_of_notMem (by simp [h])]
      simp_rw [hite]
      rw [sum_ite_eq, if_pos (mem_univ _)]
    rw [hf_eq, lintegral_finsetSum _ (fun b _ =>
      measurable_const.indicator (hproj_meas (measurableSet_singleton b)))]
    have hcyl_meas (b : s → Bool) :
        ∫⁻ ω, (proj ⁻¹' {b}).indicator (fun _ => g_val b) ω ∂π_inf =
          ∏ q : s, (bernoulliPMF p hp0.le hp1.le (b q)) *
            (S.condBlockPMF N hN c₀ hp0 hp1 (b q)).toMeasure (t q.1) := by
      rw [lintegral_indicator (hproj_meas (measurableSet_singleton b)), setLIntegral_const]
      let u (k : ℕ) : Set Bool := if hk : k ∈ s then {b ⟨k, hk⟩} else Set.univ
      have hcyl : proj ⁻¹' ({b} : Set (s → Bool)) = Set.pi (s : Set ℕ) u := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, mem_coe, proj]
        constructor
        · intro hω k hk; have := congrFun hω ⟨k, hk⟩; simpa [u, hk] using this
        · intro hω; funext q; simpa [u, q.2] using hω q.1 q.2
      rw [hcyl]
      dsimp only [π_inf, g_val]
      rw [Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete),
        ← prod_coe_sort s (fun q => (bernoulliPMF p hp0.le hp1.le).toMeasure (u q)),
        mul_comm, ← prod_mul_distrib]
      refine prod_congr rfl fun q _ => ?_
      simp only [u, q.2, ↓reduceDIte, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp_rw [hcyl_meas]
    rw [← Fintype.prod_sum (fun (q : s) (b : Bool) =>
      bernoulliPMF p hp0.le hp1.le b * (S.condBlockPMF N hN c₀ hp0 hp1 b).toMeasure (t q.1)),
      ← prod_coe_sort s (fun q => (S.uncondBlockPMF N).toMeasure (t q))]
    refine prod_congr rfl fun q _ => ?_
    rw [Fintype.sum_bool, PMF.toMeasure_apply_fintype, PMF.toMeasure_apply_fintype,
      PMF.toMeasure_apply_fintype, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ t q.1
    · simp only [Set.indicator_of_mem hv]
      change ENNReal.ofReal p * ENNReal.ofReal (S.condBlockMass N hN c₀ true v.1) +
        ENNReal.ofReal (1 - p) * ENNReal.ofReal (S.condBlockMass N hN c₀ false v.1) =
        ENNReal.ofReal (S.blockIntMass N v.1)
      rw [← ENNReal.ofReal_mul hp0.le, ← ENNReal.ofReal_mul (sub_nonneg.mpr hp1.le),
        ← ENNReal.ofReal_add (mul_nonneg hp0.le (S.condBlockMass_nonneg N hN c₀ hp0 hp1 true v.1))
          (mul_nonneg (sub_nonneg.mpr hp1.le) (S.condBlockMass_nonneg N hN c₀ hp0 hp1 false v.1)),
        add_comm, S.condBlockMass_mixture N hN c₀ hp0 hp1 v.1]
    · simp [Set.indicator_of_notMem hv]
  -- Step 2: Push forward by `intSeries` and identify with `(S.blockSystem N g _).law.map (b^(N-1) * ·)`.
  let intSeries : (ℕ → S.blockIntAlphabet N) → ℝ :=
    fun v => ∑' q : ℕ, (S.r ^ (N + g)) ^ q * (v q : ℝ)
  have hbind_map : π_inf.bind (S.condBlockSeriesLaw N g hN c₀ hp0 hp1) = μ_uncond.map intSeries := by
    refine Measure.ext fun A hA => ?_
    rw [Measure.bind_apply hA (S.measurable_condBlockSeriesLaw N g hN c₀ hp0 hp1).aemeasurable,
      Measure.map_apply (S.measurable_intBlockSeries N g) hA, ← hbind_seq,
      Measure.bind_apply (S.measurable_intBlockSeries N g hA) hκ₀_meas.aemeasurable]
    refine lintegral_congr fun ω => ?_
    unfold condBlockSeriesLaw
    exact Measure.map_apply (S.measurable_intBlockSeries N g) hA
  rw [hbind_map]
  -- Identify `μ_uncond.map intSeries` with `(S.blockSystem N g _).law.map (b^(N-1) * ·)`.
  let SB := S.blockSystem N g (by omega)
  let toSB : S.blockIntAlphabet N → SB.scores := fun z =>
    ⟨(z.1 : ℚ) / (S.b : ℚ) ^ (N - 1),
      mem_image_of_mem (fun u : ℤ => (u : ℚ) / (S.b : ℚ) ^ (N - 1)) z.2⟩
  have htoSB_inj : Function.Injective toSB := by
    intro z₁ z₂ h
    have hb : (S.b : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr ((zero_lt_one.trans S.one_lt_a).trans S.a_lt_b).ne'
    have hq := congrArg Subtype.val h
    exact Subtype.ext (by exact_mod_cast (div_left_inj' (pow_ne_zero _ hb)).mp hq)
  let liftSeq : (ℕ → S.blockIntAlphabet N) → (ℕ → SB.scores) := fun v q => toSB (v q)
  have hlift_meas : Measurable liftSeq :=
    measurable_pi_iff.mpr fun q => (Measurable.of_discrete (f := toSB)).comp (measurable_pi_apply q)
  have hmap_SB : μ_uncond.map liftSeq = SB.scoreMeasure := by
    apply Measure.eq_infinitePi
    intro s t _
    rw [Measure.map_apply hlift_meas
      (MeasurableSet.pi s.countable_toSet fun _ _ => MeasurableSet.of_discrete)]
    have hpre : liftSeq ⁻¹' Set.pi (s : Set ℕ) t = Set.pi (s : Set ℕ) (fun q => toSB ⁻¹' t q) := by
      ext v; simp [liftSeq, Set.mem_pi]
    rw [hpre]; dsimp only [μ_uncond]
    rw [Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
    refine prod_congr rfl fun q _ => ?_
    have hsingle (v : SB.scores) :
        (S.uncondBlockPMF N).toMeasure.map toSB {v} = SB.weights.toMeasure {v} := by
      rw [Measure.map_apply (Measurable.of_discrete (f := toSB)) (measurableSet_singleton v),
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton v)]
      obtain ⟨z, hz, hzv⟩ := mem_image.mp v.2
      have hveq : v = toSB ⟨z, hz⟩ := Subtype.ext hzv.symm
      have hpre_s : toSB ⁻¹' {v} = {⟨z, hz⟩} := by
        ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, hveq, htoSB_inj.eq_iff]
      rw [hpre_s, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hveq,
        ← ENNReal.ofReal_toReal (SB.weights.apply_ne_top _),
        S.blockSystem_weight_toReal N g (by omega) z hz]
      rfl
    have hmarg : (S.uncondBlockPMF N).toMeasure.map toSB = SB.weights.toMeasure :=
      Measure.ext_of_singleton hsingle
    rw [← Measure.map_apply (Measurable.of_discrete (f := toSB)) MeasurableSet.of_discrete, hmarg]
  have hscale_eq (v : ℕ → S.blockIntAlphabet N) :
      intSeries v = (S.b : ℝ) ^ (N - 1) * SB.randomSum (liftSeq v) := by
    have hb_ne : (S.b : ℝ) ^ (N - 1) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr ((zero_lt_one.trans S.one_lt_a).trans S.a_lt_b).ne')
    unfold randomSum
    rw [← tsum_mul_left]
    refine tsum_congr fun q => ?_
    change (S.r ^ (N + g)) ^ q * (v q : ℝ) =
      (S.b : ℝ) ^ (N - 1) * (SB.r ^ q * (((v q).1 : ℚ) / (S.b : ℚ) ^ (N - 1) : ℚ))
    rw [S.blockSystem_r N g (by omega)]
    push_cast
    field_simp [hb_ne]
  unfold law
  rw [← hmap_SB, Measure.map_map (by fun_prop) SB.measurable_randomSum,
    Measure.map_map ((by fun_prop : Measurable fun x : ℝ => (S.b : ℝ) ^ (N - 1) * x).comp
      SB.measurable_randomSum) hlift_meas]
  congr 1
  exact funext hscale_eq

/-- One-step factorization of the conditional characteristic function `charFun (μ_ω)`. -/
theorem charFun_condBlockSeriesLaw_step (N g : ℕ) (hN : 3 ≤ N) (c₀ : ℝ)
    (hp0 : 0 < S.exceptionProb c₀ (N - 2)) (hp1 : S.exceptionProb c₀ (N - 2) < 1)
    (ω : ℕ → Bool) (t : ℝ) :
    charFun (S.condBlockSeriesLaw N g hN c₀ hp0 hp1 ω) t =
      intDistChar (S.blockIntAlphabet N) (S.condBlockMass N hN c₀ (ω 0)) t *
        charFun (S.condBlockSeriesLaw N g hN c₀ hp0 hp1 (fun q => ω (q + 1))) (S.r ^ (N + g) * t) := by
  let V := S.blockIntAlphabet N
  let R : ℝ := S.r ^ (N + g)
  let ν₀ : Measure V := (S.condBlockPMF N hN c₀ hp0 hp1 (ω 0)).toMeasure
  let ν' : Measure (ℕ → V) :=
    Measure.infinitePi fun q : ℕ => (S.condBlockPMF N hN c₀ hp0 hp1 (ω (q + 1))).toMeasure
  have : IsProbabilityMeasure ν₀ := by dsimp only [ν₀]; infer_instance
  have : IsProbabilityMeasure ν' := by dsimp only [ν']; infer_instance
  let cons : V × (ℕ → V) → (ℕ → V) := fun p q => Nat.casesOn q p.1 p.2
  have hcons_meas : Measurable cons := by
    refine measurable_pi_iff.mpr fun q => ?_
    cases q with
    | zero => exact measurable_fst
    | succ q => exact (measurable_pi_apply q).comp measurable_snd
  have hprod_eq : (ν₀.prod ν').map cons =
      Measure.infinitePi fun q : ℕ => (S.condBlockPMF N hN c₀ hp0 hp1 (ω q)).toMeasure := by
    apply Measure.eq_infinitePi
    intro s u _
    rw [Measure.map_apply hcons_meas
      (MeasurableSet.pi s.countable_toSet fun _ _ => MeasurableSet.of_discrete)]
    let u₀ : Set V := if 0 ∈ s then u 0 else Set.univ
    let s' : Finset ℕ := (s.erase 0).image Nat.pred
    have hpre : cons ⁻¹' Set.pi (s : Set ℕ) u = u₀ ×ˢ Set.pi (s' : Set ℕ) (fun q => u (q + 1)) := by
      ext ⟨v₀, v'⟩
      simp only [Set.mem_preimage, Set.mem_pi, mem_coe, Set.mem_prod, cons, u₀, s', mem_image, mem_erase]
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · split_ifs with h0
          · exact h 0 h0
          · trivial
        · rintro q ⟨k, ⟨hk0, hks⟩, rfl⟩
          cases k with
          | zero => exact absurd rfl hk0
          | succ m => exact h (m + 1) hks
      · rintro ⟨h0, h'⟩ k hk
        cases k with
        | zero => simpa [hk] using h0
        | succ q => exact h' q ⟨q + 1, ⟨Nat.succ_ne_zero q, hk⟩, rfl⟩
    rw [hpre, Measure.prod_prod]
    dsimp only [ν']
    rw [Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
    have hprod' : (∏ q ∈ s', (S.condBlockPMF N hN c₀ hp0 hp1 (ω (q + 1))).toMeasure (u (q + 1))) =
        ∏ k ∈ s.erase 0, (S.condBlockPMF N hN c₀ hp0 hp1 (ω k)).toMeasure (u k) := by
      dsimp only [s']
      rw [Finset.prod_image]
      · refine prod_congr rfl fun k hk => ?_
        have hk0 : k ≠ 0 := (mem_erase.mp hk).1
        have hpred : k.pred + 1 = k := Nat.succ_pred_eq_of_ne_zero hk0
        rw [hpred]
      · intro a ha b hb hab
        have ha0 : a ≠ 0 := (mem_erase.mp ha).1
        have hb0 : b ≠ 0 := (mem_erase.mp hb).1
        cases a with
        | zero => exact absurd rfl ha0
        | succ a' =>
          cases b with
          | zero => exact absurd rfl hb0
          | succ b' => exact congrArg Nat.succ hab
    rw [hprod']
    by_cases h0 : 0 ∈ s
    · simp only [u₀, if_pos h0]
      exact Finset.mul_prod_erase s (fun k => (S.condBlockPMF N hN c₀ hp0 hp1 (ω k)).toMeasure (u k)) h0
    · simp only [u₀, if_neg h0, measure_univ, one_mul, erase_eq_of_notMem h0]
  -- Push forward by `intSeries`, splitting off the `q = 0` term.
  let intSeries : (ℕ → V) → ℝ := fun v => ∑' q : ℕ, R ^ q * (v q : ℝ)
  have hsplit (p : V × (ℕ → V)) : intSeries (cons p) = (p.1 : ℝ) + R * intSeries p.2 := by
    dsimp only [intSeries]
    rw [(S.summable_intBlockSeries (by omega) (cons p)).tsum_eq_zero_add]
    simp only [cons, pow_zero, one_mul, pow_succ', mul_assoc, tsum_mul_left]
    rfl
  let μ' := S.condBlockSeriesLaw N g hN c₀ hp0 hp1 (fun q => ω (q + 1))
  have : IsProbabilityMeasure μ' := S.condBlockSeriesLaw_isProbability N g hN c₀ hp0 hp1 _
  have hlaw_split : S.condBlockSeriesLaw N g hN c₀ hp0 hp1 ω =
      (ν₀.prod μ').map (fun p : V × ℝ => (p.1 : ℝ) + R * p.2) := by
    have h1 : S.condBlockSeriesLaw N g hN c₀ hp0 hp1 ω =
        (ν₀.prod ν').map (fun p : V × (ℕ → V) => (p.1 : ℝ) + R * intSeries p.2) := by
      unfold condBlockSeriesLaw
      rw [← hprod_eq, Measure.map_map (S.measurable_intBlockSeries N g) hcons_meas]
      congr 1; exact funext hsplit
    rw [h1]
    have hprod_map : ν₀.prod μ' = (ν₀.prod ν').map (Prod.map id intSeries) := by
      dsimp only [μ', condBlockSeriesLaw]
      rw [← Measure.map_prod_map ν₀ ν' measurable_id (S.measurable_intBlockSeries N g), Measure.map_id]
    rw [hprod_map, Measure.map_map (by fun_prop) (measurable_id.prodMap (S.measurable_intBlockSeries N g))]
    rfl
  -- Compute `charFun` of the product pushforward via Fubini (`integral_prod`).
  rw [hlaw_split, charFun_apply_real,
    integral_map (by fun_prop) (by fun_prop)]
  have hexp_mul (p : V × ℝ) :
      Complex.exp ((t : ℂ) * (((p.1 : ℝ) + R * p.2 : ℝ) : ℂ) * Complex.I) =
        Complex.exp (↑((p.1 : ℝ) * t) * Complex.I) * Complex.exp ((↑(R * t) : ℂ) * (p.2 : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hrew : (∫ p : V × ℝ, Complex.exp ((t : ℂ) * (((p.1 : ℝ) + R * p.2 : ℝ) : ℂ) * Complex.I) ∂(ν₀.prod μ')) =
      ∫ p : V × ℝ, Complex.exp (↑((p.1 : ℝ) * t) * Complex.I) *
        Complex.exp ((↑(R * t) : ℂ) * (p.2 : ℂ) * Complex.I) ∂(ν₀.prod μ') :=
    integral_congr_ae (ae_of_all _ hexp_mul)
  rw [hrew]
  have hint_prod : Integrable (fun p : V × ℝ =>
      Complex.exp (↑((p.1 : ℝ) * t) * Complex.I) *
        Complex.exp ((↑(R * t) : ℂ) * (p.2 : ℂ) * Complex.I)) (ν₀.prod μ') := by
    refine Integrable.of_bound (C := 1) (by fun_prop) (ae_of_all _ fun p => ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [integral_prod _ hint_prod]
  have hinner (v₀ : V) :
      (∫ y : ℝ, Complex.exp (↑((v₀ : ℝ) * t) * Complex.I) *
          Complex.exp ((↑(R * t) : ℂ) * (y : ℂ) * Complex.I) ∂μ') =
      Complex.exp (↑((v₀ : ℝ) * t) * Complex.I) *
        ∫ y : ℝ, Complex.exp ((↑(R * t) : ℂ) * (y : ℂ) * Complex.I) ∂μ' :=
    integral_const_mul _ _
  rw [integral_congr_ae (ae_of_all _ hinner), integral_mul_const]
  congr 1
  · -- First factor: integral against `ν₀ = (condBlockPMF (ω 0)).toMeasure` equals `intDistChar`.
    rw [integral_fintype Integrable.of_finite]
    unfold intDistChar
    rw [← Finset.sum_coe_sort (S.blockIntAlphabet N)
      (fun v : ℤ => (S.condBlockMass N hN c₀ (ω 0) v : ℂ) * Complex.exp (↑((v : ℝ) * t) * Complex.I))]
    refine sum_congr rfl fun v _ => ?_
    rw [Measure.real_def]
    change ((S.condBlockPMF N hN c₀ hp0 hp1 (ω 0)).toMeasure {v}).toReal • _ = _
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton v)]
    change (ENNReal.ofReal (S.condBlockMass N hN c₀ (ω 0) v.1)).toReal • _ = _
    rw [ENNReal.toReal_ofReal (S.condBlockMass_nonneg N hN c₀ hp0 hp1 (ω 0) v.1),
      Complex.real_smul]
  · -- Second factor: `charFun μ' (R * t)`.
    rw [charFun_apply_real]

/-- Pointwise Fourier product bound for `μ_ω` on the `n`-th dyadic-type frequency band. -/
theorem norm_charFun_condBlockSeriesLaw_sq_le (N g : ℕ) (hN : 3 ≤ N) (c₀ : ℝ)
    (hp0 : 0 < S.exceptionProb c₀ (N - 2)) (hp1 : S.exceptionProb c₀ (N - 2) < 1)
    {ε₀ : ℝ} (hε : ε₀ ∈ Set.Ioo (0 : ℝ) 1) (ω : ℕ → Bool) (n : ℕ) (x : ℝ) :
    let β := ((S.b ^ (N + g) : ℕ) : ℝ) / ((S.a ^ (N + g) : ℕ) : ℝ)
    let G := fun b' => intDistPotential (S.blockIntAlphabet N) (S.condBlockMass N hN c₀ b') ε₀
    let γ := 1 / (1 - ε₀) - 1
    ‖charFun (S.condBlockSeriesLaw N g hN c₀ hp0 hp1 ω) (2 * Real.pi * (β ^ n * x))‖ ^ 2 ≤
      Real.exp (-(1 + γ) * orbitCost β G (fun k : Fin (n + 1) => ω (n - k.val)) x) := by
  dsimp only
  let β : ℝ := ((S.b ^ (N + g) : ℕ) : ℝ) / ((S.a ^ (N + g) : ℕ) : ℝ)
  let G : Bool → ℝ → ℝ := fun b' =>
    intDistPotential (S.blockIntAlphabet N) (S.condBlockMass N hN c₀ b') ε₀
  let γ : ℝ := 1 / (1 - ε₀) - 1
  have hγeq : 1 + γ = 1 / (1 - ε₀) := by dsimp [γ]; ring
  have ha_pos : (0 : ℝ) < S.a := Nat.cast_pos.mpr (zero_lt_one.trans S.one_lt_a)
  have hb_pos : (0 : ℝ) < S.b := Nat.cast_pos.mpr ((zero_lt_one.trans S.one_lt_a).trans S.a_lt_b)
  have hRβ : S.r ^ (N + g) * β = 1 := by
    dsimp only [β, System.r]; push_cast
    rw [div_pow, div_mul_div_comm, mul_comm ((S.a : ℝ) ^ (N + g)),
      div_self (mul_pos (pow_pos hb_pos _) (pow_pos ha_pos _)).ne']
  -- Induct on `n` to bound `‖charFun μ_ω (2π β^n x)‖²` by the finite product of `‖intDistChar‖²`.
  have hprod : ∀ (m : ℕ) (ω' : ℕ → Bool),
      ‖charFun (S.condBlockSeriesLaw N g hN c₀ hp0 hp1 ω') (2 * Real.pi * (β ^ m * x))‖ ^ 2 ≤
        ∏ k : Fin (m + 1),
          ‖intDistChar (S.blockIntAlphabet N) (S.condBlockMass N hN c₀ (ω' (m - k.val)))
            (2 * Real.pi * (β ^ k.val * x))‖ ^ 2 := by
    intro m
    induction m with
    | zero =>
      intro ω'
      rw [Fin.prod_univ_one]
      have hprob := S.condBlockSeriesLaw_isProbability N g hN c₀ hp0 hp1 (fun q => ω' (q + 1))
      rw [S.charFun_condBlockSeriesLaw_step, norm_mul, mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one _))
    | succ m ih =>
      intro ω'
      rw [Fin.prod_univ_castSucc, S.charFun_condBlockSeriesLaw_step, norm_mul, mul_pow]
      have hfreq : S.r ^ (N + g) * (2 * Real.pi * (β ^ (m + 1) * x)) =
          2 * Real.pi * (β ^ m * x) := by
        rw [pow_succ', show S.r ^ (N + g) * (2 * Real.pi * (β * β ^ m * x)) =
          2 * Real.pi * ((S.r ^ (N + g) * β) * β ^ m * x) by ring, hRβ, one_mul]
      rw [hfreq, mul_comm]
      have hsub := ih (fun q => ω' (q + 1))
      have hshift : (∏ k : Fin (m + 1),
            ‖intDistChar (S.blockIntAlphabet N) (S.condBlockMass N hN c₀ (ω' (m - k.val + 1)))
              (2 * Real.pi * (β ^ k.val * x))‖ ^ 2) =
          ∏ k : Fin (m + 1),
            ‖intDistChar (S.blockIntAlphabet N) (S.condBlockMass N hN c₀ (ω' (m + 1 - k.val)))
              (2 * Real.pi * (β ^ k.val * x))‖ ^ 2 := by
        refine prod_congr rfl fun k _ => ?_
        have hk : k.val ≤ m := by omega
        have heq : m - k.val + 1 = m + 1 - k.val := by omega
        rw [heq]
      rw [hshift] at hsub
      simpa only [Fin.val_castSucc, Fin.val_last, Nat.sub_self] using
        mul_le_mul_of_nonneg_right hsub (sq_nonneg _)
  -- Apply weighted AM-GM (`le_positiveMask_rpow`) to each factor.
  refine (hprod n ω).trans ?_
  rw [hγeq]
  unfold orbitCost
  rw [Finset.mul_sum, Real.exp_sum]
  refine prod_le_prod (fun _ _ => sq_nonneg _) fun k _ => ?_
  dsimp only [G, intDistPotential, intDistMask]
  rw [show -(1 / (1 - ε₀)) * -Real.log (positiveMask ε₀
      (‖intDistChar (S.blockIntAlphabet N) (S.condBlockMass N hN c₀ (ω (n - k.val)))
        (2 * Real.pi * (β ^ k.val * x))‖ ^ 2)) =
    Real.log (positiveMask ε₀
      (‖intDistChar (S.blockIntAlphabet N) (S.condBlockMass N hN c₀ (ω (n - k.val)))
        (2 * Real.pi * (β ^ k.val * x))‖ ^ 2)) * (1 / (1 - ε₀)) by ring,
    ← Real.rpow_def_of_pos (positiveMask_pos hε (sq_nonneg _))]
  exact le_positiveMask_rpow hε (sq_nonneg _)

/-- **Section 15.4**: For any normalized system `S` with `S.chi < S.h` in the `p > 0` branch,
almost every conditional block-series measure `μ_ω` has an `L²` density, and their mixture
is Lebesgue absolutely continuous, yielding `S.law ≪ volume`. -/
theorem absolutelyContinuous_of_twoPotential_branch (hnorm : S.IsNormalized)
    (subspace : External.SchlickeweiSubspaceTheorem)
    (stoppedPath : External.ShmerkinUsukiStoppedPathBound)
    (fourier : External.FiniteMeasureFourierCriterion)
    {κ θ d₀ ε₀ : ℝ} {g N : ℕ}
    (hκ : 0 < κ) (hd₀ : 0 < d₀) (hd₀θ : d₀ < θ) (hθ : θ < 1)
    (hθ_margin : S.chi < (1 - θ) * (S.chi + κ))
    (hgap : S.normDiffBlockDiameter < (S.b : ℚ) ^ (g + 1)) (hN : 3 ≤ N)
    (hp0 : 0 < S.exceptionProb (S.chi + 3 * κ) (N - 2))
    (hp_lt : S.exceptionProb (S.chi + 3 * κ) (N - 2) < d₀ / 8)
    (hε : ε₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hpot : ∀ b' : Bool,
      Potential (intDistPotential (S.blockIntAlphabet N)
        (S.condBlockMass N hN (S.chi + 3 * κ) b') ε₀))
    (h60 : ∀ d : ℤ,
      intDistMaskedDiffMass (S.blockIntAlphabet N)
        (S.condBlockMass N hN (S.chi + 3 * κ) false) ε₀ d ≤
        Real.exp (-(S.chi + κ) * ((N + g : ℕ) : ℝ))) :
    S.law ≪ volume := by
  let c₀ : ℝ := S.chi + 3 * κ
  let p : ℝ := S.exceptionProb c₀ (N - 2)
  have hp1 : p < 1 := by dsimp only [p, c₀]; linarith
  let aB : ℕ := S.a ^ (N + g)
  let bB : ℕ := S.b ^ (N + g)
  have hNg_pos : 0 < N + g := by omega
  have haB : 1 < aB := one_lt_pow₀ S.one_lt_a hNg_pos.ne'
  have habB : aB < bB := Nat.pow_lt_pow_left S.a_lt_b hNg_pos.ne'
  have hcopB : aB.Coprime bB := S.coprime.pow (N + g) (N + g)
  let β : ℝ := (bB : ℝ) / (aB : ℝ)
  have hβ_gt1 : 1 < β := (one_lt_div (Nat.cast_pos.mpr (zero_lt_one.trans haB))).mpr (by exact_mod_cast habB)
  have hβ_pos : 0 < β := zero_lt_one.trans hβ_gt1
  let G : Bool → ℝ → ℝ := fun b' =>
    intDistPotential (S.blockIntAlphabet N) (S.condBlockMass N hN c₀ b') ε₀
  let γ : ℝ := 1 / (1 - ε₀) - 1
  have hγ_pos : 0 < γ := sub_pos.mpr ((one_lt_div (sub_pos.mpr hε.2)).mpr (by linarith [hε.1]))
  -- Step 1: Prove `(P′)` from §15.3 and apply Equation (58) from §15.1!
  have hgrowth : TwoPotentialGrowth β θ G :=
    S.twoPotentialGrowth_of_stoppedPath hnorm stoppedPath hκ (hd₀.trans hd₀θ) hθ_margin hN hgap
      hp0 hp1 hε h60
  obtain ⟨s, hs, hmom⟩ := twoPotential_moment_summable subspace haB habB hcopB
    hd₀ hd₀θ hθ hp0 hp_lt hpot hgrowth hγ_pos
  -- Step 2: Set up the Bernoulli(`p`) environment measure `π_∞` and upper bound `B n ω`.
  let π_inf : Measure (ℕ → Bool) := Measure.infinitePi fun _ => (bernoulliPMF p hp0.le hp1.le).toMeasure
  have : IsProbabilityMeasure π_inf := by dsimp only [π_inf]; infer_instance
  let revPrefix (n : ℕ) (ω : ℕ → Bool) : Fin (n + 1) → Bool := fun k => ω (n - k.val)
  let B (n : ℕ) (ω : ℕ → Bool) : ℝ := β⁻¹ * twoPotentialBandIntegral β G γ (revPrefix n ω)
  have hB_nn (n : ℕ) (ω : ℕ → Bool) : 0 ≤ B n ω :=
    mul_nonneg (inv_nonneg.mpr hβ_pos.le) (twoPotentialBandIntegral_nonneg hβ_gt1 G γ _)
  have hB_meas (n : ℕ) : Measurable (B n) := by
    have hcomp : B n = (fun w : Fin (n + 1) → Bool => β⁻¹ * twoPotentialBandIntegral β G γ w) ∘
        revPrefix n := rfl
    rw [hcomp]
    exact (Measurable.of_discrete).comp (measurable_pi_iff.mpr fun k => measurable_pi_apply (n - k.val))
  -- Step 3: Evaluate `∫⁻ ω, ofReal ((B n ω)^s) ∂π_inf` via reversal invariance of `π_inf`.
  have hB_lintegral (n : ℕ) :
      ∫⁻ ω, ENNReal.ofReal ((B n ω) ^ s) ∂π_inf =
        ENNReal.ofReal ((β⁻¹) ^ s * ∑ w : Fin (n + 1) → Bool,
          RoundedOrbit.bernoulliProductMass p (n + 1) w *
            (twoPotentialBandIntegral β G γ w) ^ s) := by
    have hrev_meas : Measurable (revPrefix n) :=
      measurable_pi_iff.mpr fun k => measurable_pi_apply (n - k.val)
    let g_val (w : Fin (n + 1) → Bool) : ℝ≥0∞ :=
      ENNReal.ofReal ((β⁻¹ * twoPotentialBandIntegral β G γ w) ^ s)
    have hf_eq : (fun ω : ℕ → Bool => ENNReal.ofReal ((B n ω) ^ s)) =
        fun ω => ∑ w : Fin (n + 1) → Bool, (revPrefix n ⁻¹' {w}).indicator (fun _ => g_val w) ω := by
      funext ω
      have hite : ∀ w : Fin (n + 1) → Bool,
          (revPrefix n ⁻¹' {w}).indicator (fun _ => g_val w) ω =
            if revPrefix n ω = w then g_val w else 0 := fun w => by
        by_cases h : revPrefix n ω = w
        · rw [if_pos h, Set.indicator_of_mem (Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr h))]
        · rw [if_neg h, Set.indicator_of_notMem (by simp [h])]
      simp_rw [hite]
      rw [sum_ite_eq, if_pos (mem_univ _)]
    rw [hf_eq, lintegral_finsetSum _ (fun w _ =>
      measurable_const.indicator (hrev_meas (measurableSet_singleton w)))]
    have hcyl (w : Fin (n + 1) → Bool) :
        ∫⁻ ω, (revPrefix n ⁻¹' {w}).indicator (fun _ => g_val w) ω ∂π_inf =
          ENNReal.ofReal ((β⁻¹) ^ s * (RoundedOrbit.bernoulliProductMass p (n + 1) w *
            (twoPotentialBandIntegral β G γ w) ^ s)) := by
      rw [lintegral_indicator (hrev_meas (measurableSet_singleton w)), setLIntegral_const]
      let u (i : ℕ) : Set Bool := if hi : i < n + 1 then {w ⟨n - i, by omega⟩} else Set.univ
      have hpre : revPrefix n ⁻¹' ({w} : Set (Fin (n + 1) → Bool)) = Set.pi (range (n + 1) : Set ℕ) u := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, mem_coe, mem_range, revPrefix]
        constructor
        · intro hω i hi
          have h1 := congrFun hω ⟨n - i, by omega⟩
          have hsub : n - (n - i) = i := by omega
          rw [hsub] at h1
          simp only [u, hi, ↓reduceDIte, Set.mem_singleton_iff]
          exact h1
        · intro hω
          funext k
          have hlt : n - k.val < n + 1 := by omega
          have hsub : n - (n - k.val) = k.val := by have := k.isLt; omega
          have h1 := hω (n - k.val) hlt
          simp only [u, hlt, ↓reduceDIte, Set.mem_singleton_iff] at h1
          have hidx : (⟨n - (n - k.val), by omega⟩ : Fin (n + 1)) = k := Fin.ext hsub
          rwa [hidx] at h1
      rw [hpre]
      dsimp only [π_inf]
      rw [Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete),
        ← Fin.prod_univ_eq_prod_range, ← Equiv.prod_comp (Fin.revPerm (n := n + 1))]
      have hpi_eq :
          (∏ k : Fin (n + 1), (bernoulliPMF p hp0.le hp1.le).toMeasure (u (Fin.revPerm k).val)) =
          ENNReal.ofReal (RoundedOrbit.bernoulliProductMass p (n + 1) w) := by
        unfold RoundedOrbit.bernoulliProductMass
        rw [ENNReal.ofReal_prod_of_nonneg (fun k _ => by
          cases w k
          · simp only [Bool.false_eq_true, ↓reduceIte]; linarith
          · simp only [↓reduceIte]; linarith)]
        refine prod_congr rfl fun k _ => ?_
        have hlt : (Fin.revPerm k).val < n + 1 := (Fin.revPerm k).isLt
        have hidx : (⟨n - (Fin.revPerm k).val, by omega⟩ : Fin (n + 1)) = k := by
          apply Fin.ext; simp only [Fin.revPerm_apply, Fin.val_rev]; have := k.isLt; omega
        simp only [u, hlt, ↓reduceDIte, hidx, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          bernoulliPMF_apply]
      rw [hpi_eq]
      dsimp only [g_val]
      rw [Real.mul_rpow (inv_nonneg.mpr hβ_pos.le) (twoPotentialBandIntegral_nonneg hβ_gt1 G γ w),
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (inv_nonneg.mpr hβ_pos.le) s)
          (Real.rpow_nonneg (twoPotentialBandIntegral_nonneg hβ_gt1 G γ w) s))]
      congr 1; ring
    simp_rw [hcyl]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ =>
      mul_nonneg (Real.rpow_nonneg (inv_nonneg.mpr hβ_pos.le) s)
        (mul_nonneg (RoundedOrbit.bernoulliProductMass_pos hp0 hp1 (n + 1) w).le
          (Real.rpow_nonneg (twoPotentialBandIntegral_nonneg hβ_gt1 G γ w) s))),
      ← mul_sum]
  -- Step 4: Deduce `∀ᵐ ω ∂π_inf, Summable (fun n => B n ω)` from Equation (58) + `Mixture.lean`!
  have htsum_ne_top : (∑' n : ℕ, ∫⁻ ω, ENNReal.ofReal ((B n ω) ^ s) ∂π_inf) ≠ ⊤ := by
    simp_rw [hB_lintegral]
    have hsumm : Summable fun n : ℕ =>
        (β⁻¹) ^ s * ∑ w : Fin (n + 1) → Bool,
          RoundedOrbit.bernoulliProductMass p (n + 1) w *
            (twoPotentialBandIntegral β G γ w) ^ s :=
      ((summable_nat_add_iff 1).mpr hmom).mul_left _
    have hnn (n : ℕ) : 0 ≤ (β⁻¹) ^ s * ∑ w : Fin (n + 1) → Bool,
        RoundedOrbit.bernoulliProductMass p (n + 1) w *
          (twoPotentialBandIntegral β G γ w) ^ s :=
      mul_nonneg (Real.rpow_nonneg (inv_nonneg.mpr hβ_pos.le) s)
        (sum_nonneg fun w _ => mul_nonneg (RoundedOrbit.bernoulliProductMass_pos hp0 hp1 _ w).le
          (Real.rpow_nonneg (twoPotentialBandIntegral_nonneg hβ_gt1 G γ w) s))
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsumm]
    exact ENNReal.ofReal_ne_top
  have hae_B : ∀ᵐ ω ∂π_inf, Summable fun n : ℕ => B n ω :=
    ae_summable_of_expected_rpow π_inf B hs.1 hs.2.le hB_meas hB_nn htsum_ne_top
  -- Step 5: For `π_inf`-a.e. `ω`, `μ_ω` has an `L²` density, hence `μ_ω ≪ volume`.
  have hae_ac : ∀ᵐ ω ∂π_inf, S.condBlockSeriesLaw N g hN c₀ hp0 hp1 ω ≪ volume := by
    filter_upwards [hae_B] with ω hω
    let μω := S.condBlockSeriesLaw N g hN c₀ hp0 hp1 ω
    have : IsProbabilityMeasure μω := S.condBlockSeriesLaw_isProbability N g hN c₀ hp0 hp1 ω
    let f (t : ℝ) : ℝ := ‖charFun μω (2 * Real.pi * t)‖ ^ 2
    have hf_cont : Continuous f := (continuous_charFun.comp (continuous_const.mul continuous_id)).norm.pow 2
    have hf_nn (t : ℝ) : 0 ≤ f t := sq_nonneg _
    have hf_even : Function.Even f := by intro t; simp only [f, mul_neg, charFun_neg, Complex.norm_conj]
    have hsh : Summable fun n : ℕ => ∫ t in β ^ n..β ^ (n + 1), f t := by
      refine Summable.of_nonneg_of_le
        (fun n => intervalIntegral.integral_nonneg_of_forall
          (pow_le_pow_right₀ hβ_gt1.le (Nat.le_succ _)) hf_nn) ?_ hω
      intro n
      have hscale_int : β ^ n * (∫ x in (1 : ℝ)..β, f (β ^ n * x)) =
          ∫ t in β ^ n..β ^ (n + 1), f t := by
        simpa only [smul_eq_mul, mul_one, ← pow_succ] using
          (intervalIntegral.smul_integral_comp_mul_left (f := f) (a := 1) (b := β) (β ^ n))
      rw [← hscale_int]
      have hF_cont : Continuous (fun x => Real.exp (-(1 + γ) * orbitCost β G (revPrefix n ω) x)) := by
        apply Real.continuous_exp.comp (continuous_const.mul ?_)
        unfold orbitCost
        exact continuous_finsetSum _ fun j _ =>
          ((hpot _).smooth.continuous).comp (continuous_const.mul continuous_id)
      have hint_mono := intervalIntegral.integral_mono_on (μ := volume) hβ_gt1.le
        ((hf_cont.comp (continuous_const.mul continuous_id)).intervalIntegrable 1 β)
        (hF_cont.intervalIntegrable 1 β)
        (fun x _ => S.norm_charFun_condBlockSeriesLaw_sq_le N g hN c₀ hp0 hp1 hε ω n x)
      have hmul := mul_le_mul_of_nonneg_left hint_mono (pow_nonneg hβ_pos.le n)
      refine hmul.trans_eq ?_
      dsimp only [B, twoPotentialBandIntegral]
      rw [pow_succ', ← mul_assoc, ← mul_assoc β⁻¹, inv_mul_cancel₀ hβ_pos.ne', one_mul]
    have hint : Integrable f := integrable_of_summable_shells' hβ_gt1 hf_cont hf_nn hf_even hsh
    have hmem : MemLp (charFun μω) 2 volume := by
      apply (memLp_two_iff_integrable_sq_norm continuous_charFun.aestronglyMeasurable).mpr
      exact (integrable_comp_mul_left_iff (fun t => ‖charFun μω t‖ ^ 2)
        (by positivity : 2 * Real.pi ≠ 0)).mp hint
    exact (fourier μω inferInstance hmem).absolutelyContinuous
  -- Step 6: Mix via `absolutelyContinuous_bind`, undo scaling by `b^(N-1)`, and convolve gap digits!
  have hmix_ac : π_inf.bind (S.condBlockSeriesLaw N g hN c₀ hp0 hp1) ≪ volume :=
    absolutelyContinuous_bind π_inf (S.measurable_condBlockSeriesLaw N g hN c₀ hp0 hp1).aemeasurable
      volume hae_ac
  rw [S.bind_condBlockSeriesLaw_eq N g hN c₀ hp0 hp1] at hmix_ac
  have hSB_ac : (S.blockSystem N g (by omega)).law ≪ volume := by
    have hb_ne : (S.b : ℝ) ^ (N - 1) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr ((zero_lt_one.trans S.one_lt_a).trans S.a_lt_b).ne')
    have hmix_aff : (S.blockSystem N g (by omega)).law.map (fun x : ℝ => (S.b : ℝ) ^ (N - 1) * x + 0) ≪
        volume := by simpa only [add_zero] using hmix_ac
    exact absolutelyContinuous_of_map_affine hb_ne hmix_aff
  exact S.absolutelyContinuous_of_blockSystem_ac hnorm (by omega) hSB_ac

end System

/-! ### Part 4: Main Theorems — Equations (38a) and (62) -/

/-- **Equation (38a) (`ShannonEntropySufficiency`)**:
For every rational self-similar system `S`, strictly supercritical Shannon entropy `S.chi < S.h`
implies that `S.law` has a Lebesgue probability density (`S.HasDensity`). -/
theorem shannonEntropySufficiency_of_external
    (subspace : External.SchlickeweiSubspaceTheorem)
    (smallBall : External.ShmerkinSmallBallBound)
    (stoppedPath : External.ShmerkinUsukiStoppedPathBound)
    (fourier : External.FiniteMeasureFourierCriterion) :
    ShannonEntropySufficiency := by
  intro S hh
  rw [S.hasDensity_iff_absolutelyContinuous]
  -- Step 1: Normalize arbitrary rational scores to nonnegative integers with gcd `1` and positive weights.
  obtain ⟨S', _, _, hchi', hh', hnorm, hback⟩ := S.exists_normalized_system hh
  apply hback
  have hhS' : S'.chi < S'.h := by rw [hchi', hh']; exact hh
  -- Step 2: Select non-circular block parameters `(κ, θ, d₀, g, N)`.
  obtain ⟨κ, θ, d₀, g, N, hκ, _, hd₀, hd₀θ, hθ, hθ_margin, hgap, hN, hp_lt, h59⟩ :=
    S'.exists_section15_parameters hhS'
  -- Step 3: Split on `p = 0` using the collision-entropy criterion vs `p > 0` (§15.1–15.4).
  rcases (S'.exceptionProb_nonneg (S'.chi + 3 * κ) (N - 2)).eq_or_lt with hp0_eq | hp0_pos
  · have hp0 : S'.exceptionProb (S'.chi + 3 * κ) (N - 2) = 0 := hp0_eq.symm
    have h59' : Real.exp (-(S'.chi + 3 * κ) * ((N - 2 : ℕ) : ℝ)) ≤
        Real.exp (-(S'.chi + 2 * κ) * ((N + g : ℕ) : ℝ)) := by
      simpa only [hp0, sub_zero, inv_one, one_mul] using h59
    have hh₂ := S'.blockSystem_chi_lt_h₂_of_exceptionProb_zero hnorm hκ hN hgap hp0 h59'
    have hSB_L2 := collisionEntropySufficiency_of_external subspace smallBall fourier _ hh₂
    exact S'.absolutelyContinuous_of_blockSystem_ac hnorm (by omega) hSB_L2.absolutelyContinuous
  · have hp1 : S'.exceptionProb (S'.chi + 3 * κ) (N - 2) < 1 := by linarith
    obtain ⟨ε₀, hε, hpot, h60⟩ :=
      S'.exists_mask_param_eq60 hnorm hκ hN hp0_pos hp1 h59
    exact S'.absolutelyContinuous_of_twoPotential_branch hnorm subspace stoppedPath fourier
      hκ hd₀ hd₀θ hθ hθ_margin hgap hN hp0_pos hp_lt hε hpot h60

/-- **Equation (62) (`EntropyDensityEquivalence`)**:
For every rational self-similar system `S`, `S.chi < S.h ↔ S.HasDensity`.
Combines the necessity direction (Section 3, Equation (6)) and the sufficiency direction
(Section 15, Equation (38a)). -/
theorem entropyDensityEquivalence_of_external
    (subspace : External.SchlickeweiSubspaceTheorem)
    (smallBall : External.ShmerkinSmallBallBound)
    (stoppedPath : External.ShmerkinUsukiStoppedPathBound)
    (fourier : External.FiniteMeasureFourierCriterion) :
    EntropyDensityEquivalence :=
  entropyDensityEquivalence_of_directions
    (fun S hD => S.chi_lt_h_of_absolutelyContinuous (S.hasDensity_iff_absolutelyContinuous.mp hD))
    (shannonEntropySufficiency_of_external subspace smallBall stoppedPath fourier)

/-- Direct absolute-continuity formulation of Equation (62): `S.law ≪ volume ↔ S.chi < S.h`. -/
theorem absolutelyContinuous_iff_chi_lt_h_of_external
    (subspace : External.SchlickeweiSubspaceTheorem)
    (smallBall : External.ShmerkinSmallBallBound)
    (stoppedPath : External.ShmerkinUsukiStoppedPathBound)
    (fourier : External.FiniteMeasureFourierCriterion)
    (S : System) :
    S.law ≪ volume ↔ S.chi < S.h :=
  (S.hasDensity_iff_absolutelyContinuous.symm.trans
    (entropyDensityEquivalence_of_external subspace smallBall stoppedPath fourier S).symm)

/-- Complementary singularity characterization (combining Equation (62) with pure type, Section 1):
`S.law ⟂ₘ volume ↔ S.h ≤ S.chi` (in particular covering the critical case `S.h = S.chi`). -/
theorem singular_iff_h_le_chi_of_external
    (subspace : External.SchlickeweiSubspaceTheorem)
    (smallBall : External.ShmerkinSmallBallBound)
    (stoppedPath : External.ShmerkinUsukiStoppedPathBound)
    (fourier : External.FiniteMeasureFourierCriterion)
    (S : System) :
    S.law ⟂ₘ volume ↔ S.h ≤ S.chi := by
  have heq := absolutelyContinuous_iff_chi_lt_h_of_external subspace smallBall stoppedPath fourier S
  constructor
  · intro hsing
    by_contra! hlt
    have hac : S.law ≪ volume := heq.mpr hlt
    have hzero : S.law = 0 := Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hac hsing
    have h1 : S.law Set.univ = 1 := measure_univ
    rw [hzero, Measure.coe_zero, Pi.zero_apply] at h1
    exact zero_ne_one h1
  · intro hle
    rcases S.law_pure_type with hac | hsing
    · exact absurd (heq.mp hac) (not_lt.mpr hle)
    · exact hsing

end
end RationalSelfSimilarMeasures
