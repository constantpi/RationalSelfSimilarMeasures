import RationalSelfSimilarMeasures.DifferenceMask
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Section 15.2 (Part A): Score Normalization and Rényi Entropy Continuity (Equation (31))

This module provides two foundational ingredients for Section 15.2:

1. **Score normalization (`System.exists_normalized_system`)**:
   Starting from an arbitrary `S : System` with `S.chi < S.h`, we remove zero-weight scores
   and apply a nondegenerate rational affine transformation `q ↦ c * q + t` (`c > 0`) to obtain
   a normalized system `S'` with:
   - identical `(a, b, chi, h)`,
   - `S'.law ≪ volume → S.law ≪ volume`,
   - strictly positive weight on every score,
   - nonnegative integer scores containing `0` whose greatest common divisor is `1`.

2. **Rényi entropy rate and Equation (31)** (see [Block parameters and the two conditional masks](../PROOF.md#block-parameters-and-the-two-conditional-masks)):
   For `1 < q`, defines `Q_n(q) = ∑_s q_n(s)^q` and `h_q`, proves Equation (31) from the
   existing uniform concatenation fiber bound, proves `lim_{q → 1⁺} (-log Q_n(q))/(q-1) = H_n`,
   and deduces that for any `c₀ < S.h`, the exception probability
   `Pr(q_k(S_k) > exp(-c₀ k))` tends to `0` as `k → ∞` (avoiding Kingman's ergodic theorem).
-/

open scoped BigOperators ENNReal NNReal
open Finset Filter MeasureTheory Topology

namespace RationalSelfSimilarMeasures.System

noncomputable section

/-! ### Part 1: Normalization of arbitrary rational `System`s -/

/-- A normalized system has strictly positive weights, nonnegative integer scores containing `0`,
and overall gcd `1`. -/
structure IsNormalized (S : System) : Prop where
  pos_weight : ∀ q : S.scores, 0 < (S.weights q).toReal
  is_nat : ∀ q ∈ S.scores, ∃ k : ℕ, q = (k : ℚ)
  zero_mem : (0 : ℚ) ∈ S.scores
  gcd_eq_one : S.scores.gcd (fun q : ℚ => q.num.natAbs) = 1

/-- Strictly supercritical Shannon entropy forces at least two positive-weight scores. -/
theorem two_le_card_positiveScores_of_chi_lt_h (S : System) (hh : S.chi < S.h) :
    2 ≤ S.positiveScores.card := by
  by_contra! hlt
  have hne : S.positiveScores.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    have hsum := S.sum_positiveScores_weights
    rw [hempty, sum_empty] at hsum
    norm_num at hsum
  have hcard1 : S.positiveScores.card = 1 := by
    have hpos := card_pos.mpr hne
    omega
  obtain ⟨q₀, hq₀⟩ := card_eq_one.mp hcard1
  have hw1 : (S.weights q₀).toReal = 1 := by
    have hsum := S.sum_positiveScores_weights
    rw [hq₀, sum_singleton] at hsum
    exact hsum
  have hmass_eq (x : ℝ) : S.prefixMass 1 x = if x = ((q₀ : ℚ) : ℝ) then 1 else 0 := by
    by_cases hx : x = ((q₀ : ℚ) : ℝ)
    · rw [if_pos hx, hx, S.prefixMass_one_eq_weight, hw1]
    · rw [if_neg hx]
      unfold prefixMass
      refine sum_eq_zero fun w hw => ?_
      have hsum1 : ((w 0 : ℚ) : ℝ) = x := by
        simpa only [S.prefixSum_one] using (mem_filter.mp hw).2
      have hne0 : w 0 ≠ q₀ := fun he => hx (hsum1.symm.trans (by rw [he]))
      have hnotmem : w 0 ∉ S.positiveScores := by rw [hq₀, mem_singleton]; exact hne0
      have hwt0 : (S.weights (w 0)).toReal = 0 := by
        simp only [positiveScores, mem_filter, mem_univ, true_and] at hnotmem
        exact le_antisymm (le_of_not_gt hnotmem) ENNReal.toReal_nonneg
      unfold wordWeight
      rw [Fin.prod_univ_one]
      exact hwt0
  have hH1 : S.prefixEntropy 1 = 0 := by
    unfold prefixEntropy
    refine sum_eq_zero fun x _ => ?_
    rw [hmass_eq x]
    split_ifs <;> simp
  obtain ⟨C, _, hbounds⟩ := S.exists_entropy_rate_bounds
  have hh_le := (hbounds 1 Nat.zero_lt_one).2.1
  rw [hH1, zero_div] at hh_le
  linarith [S.chi_pos]

/-- Restrict a `System` to its strictly positive-weight scores. -/
def supportSystem (S : System) : System where
  a := S.a
  b := S.b
  one_lt_a := S.one_lt_a
  a_lt_b := S.a_lt_b
  coprime := S.coprime
  scores := S.positiveScores.image Subtype.val
  weights :=
    PMF.ofFintype
      (fun q : S.positiveScores.image Subtype.val =>
        S.weights ⟨q.1, by
          obtain ⟨q₀, _, hq₀⟩ := mem_image.mp q.2
          exact hq₀ ▸ q₀.2⟩)
      (by
        have hsum : (∑ q : S.positiveScores.image Subtype.val,
            S.weights ⟨q.1, by obtain ⟨q₀, _, hq₀⟩ := mem_image.mp q.2; exact hq₀ ▸ q₀.2⟩) =
            ∑ q ∈ S.positiveScores, S.weights q := by
          let e : S.positiveScores ≃ S.positiveScores.image Subtype.val :=
            { toFun := fun q => ⟨q.1.1, mem_image_of_mem Subtype.val q.2⟩
              invFun := fun q =>
                ⟨(mem_image.mp q.2).choose, (mem_image.mp q.2).choose_spec.1⟩
              left_inv := fun q => Subtype.ext (Subtype.ext (mem_image.mp (mem_image_of_mem Subtype.val q.2)).choose_spec.2)
              right_inv := fun q => Subtype.ext (mem_image.mp q.2).choose_spec.2 }
          rw [← Equiv.sum_comp e]
          exact Finset.sum_coe_sort S.positiveScores (fun q => S.weights q)
        exact hsum.trans (by
          rw [← ENNReal.ofReal_one, ← S.sum_positiveScores_weights,
            ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
          exact sum_congr rfl fun q _ => (ENNReal.ofReal_toReal (S.weights.apply_ne_top q)).symm))

/-- Helper lemma: the weights of `supportSystem` match `S.weights` on positive scores. -/
theorem supportSystem_weights_apply (S : System) (q : S.supportSystem.scores) :
    S.supportSystem.weights q =
      S.weights ⟨q.1, by
        obtain ⟨q₀, _, hq₀⟩ := mem_image.mp q.2
        exact hq₀ ▸ q₀.2⟩ := rfl

theorem supportSystem_pos_weight (S : System) (q : S.supportSystem.scores) :
    0 < (S.supportSystem.weights q).toReal := by
  rw [S.supportSystem_weights_apply]
  obtain ⟨q₀, hq₀, hval⟩ := mem_image.mp q.2
  have hsub : (⟨q.1, by obtain ⟨q₁, _, hq₁⟩ := mem_image.mp q.2; exact hq₁ ▸ q₁.2⟩ : S.scores) = q₀ :=
    Subtype.ext hval.symm
  rw [hsub]
  exact (mem_filter.mp hq₀).2

private def supportIncl (S : System) (q : S.supportSystem.scores) : S.scores :=
  ⟨q.1, by obtain ⟨q₀, _, hq₀⟩ := mem_image.mp q.2; exact hq₀ ▸ q₀.2⟩

private theorem supportIncl_injective (S : System) : Function.Injective S.supportIncl := by
  intro q₁ q₂ h
  exact Subtype.ext (congrArg (fun x : S.scores => (x : ℚ)) h)

theorem supportSystem_prefixEntropy (S : System) (n : ℕ) :
    S.supportSystem.prefixEntropy n = S.prefixEntropy n := by
  classical
  have hmass (x : ℝ) : S.supportSystem.prefixMass n x = S.prefixMass n x := by
    unfold prefixMass
    let embed : (Fin n → S.supportSystem.scores) → (Fin n → S.scores) :=
      fun w j => S.supportIncl (w j)
    have hembed_inj : Function.Injective embed := fun w₁ w₂ h =>
      funext fun j => S.supportIncl_injective (congrFun h j)
    have hsum_eq (w : Fin n → S.supportSystem.scores) :
        S.prefixSum n (embed w) = S.supportSystem.prefixSum n w := rfl
    have hwt_eq (w : Fin n → S.supportSystem.scores) :
        S.wordWeight n (embed w) = S.supportSystem.wordWeight n w := by
      unfold wordWeight
      refine prod_congr rfl fun j _ => ?_
      rw [S.supportSystem_weights_apply]
      rfl
    have hsub : (univ.filter fun w : Fin n → S.supportSystem.scores =>
        S.supportSystem.prefixSum n w = x).image embed ⊆
        univ.filter (fun w : Fin n → S.scores => S.prefixSum n w = x) := by
      intro w' hw'
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hw'
      exact mem_filter.mpr ⟨mem_univ _, (hsum_eq w).trans (mem_filter.mp hw).2⟩
    rw [← sum_subset hsub]
    · rw [sum_image (fun a _ b _ h => hembed_inj h)]
      exact sum_congr rfl fun w _ => (hwt_eq w).symm
    · intro w' hw' hnot
      have hbad : ∃ j : Fin n, w' j ∉ S.positiveScores := by
        by_contra hall
        push Not at hall
        apply hnot
        refine mem_image.mpr ⟨fun j => ⟨(w' j).1, mem_image_of_mem Subtype.val (hall j)⟩, ?_, ?_⟩
        · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          exact (mem_filter.mp hw').2
        · funext j; exact Subtype.ext rfl
      obtain ⟨j, hj⟩ := hbad
      unfold wordWeight
      apply prod_eq_zero (mem_univ j)
      simp only [positiveScores, mem_filter, mem_univ, true_and] at hj
      exact le_antisymm (le_of_not_gt hj) ENNReal.toReal_nonneg
  have hsub_vals : S.supportSystem.prefixValues n ⊆ S.prefixValues n := by
    intro x hx
    obtain ⟨w, _, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨fun j => S.supportIncl (w j), mem_univ _, rfl⟩
  unfold prefixEntropy
  rw [← sum_subset hsub_vals]
  · exact sum_congr rfl fun x _ => by rw [hmass x]
  · intro x _ hnot
    have hm0 : S.prefixMass n x = 0 := by
      rw [← hmass x]
      unfold prefixMass
      refine sum_eq_zero fun w hw => ?_
      exfalso
      apply hnot
      exact mem_image.mpr ⟨w, mem_univ _, (mem_filter.mp hw).2⟩
    rw [hm0, Real.negMulLog_zero]

theorem supportSystem_h (S : System) : S.supportSystem.h = S.h := by
  unfold h
  congr 1
  ext y
  simp only [Set.mem_image, S.supportSystem_prefixEntropy]

theorem supportSystem_law (S : System) : S.supportSystem.law = S.law := by
  classical
  let f : (ℕ → S.supportSystem.scores) → (ℕ → S.scores) := fun d j => S.supportIncl (d j)
  have hf_meas : Measurable f :=
    measurable_pi_iff.mpr fun j =>
      (Measurable.of_discrete (f := S.supportIncl)).comp (measurable_pi_apply j)
  have hsingle (q : S.scores) :
      S.supportSystem.weights.toMeasure.map S.supportIncl {q} = S.weights.toMeasure {q} := by
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton q),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton q)]
    by_cases hq : q ∈ S.positiveScores
    · let q' : S.supportSystem.scores := ⟨q.1, mem_image_of_mem Subtype.val hq⟩
      have hpre : S.supportIncl ⁻¹' {q} = {q'} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun h => S.supportIncl_injective (h.trans rfl), fun h => by rw [h]; rfl⟩
      rw [hpre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton q'),
        S.supportSystem_weights_apply]
    · have hpre : S.supportIncl ⁻¹' {q} = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro hx
        apply hq
        obtain ⟨q₀, hq₀, hval⟩ := mem_image.mp x.2
        have hqeq : q = q₀ := Subtype.ext ((congrArg Subtype.val hx).symm.trans hval.symm)
        rwa [hqeq]
      rw [hpre, measure_empty]
      simp only [positiveScores, mem_filter, mem_univ, true_and] at hq
      have h0 : (S.weights q).toReal = 0 := le_antisymm (le_of_not_gt hq) ENNReal.toReal_nonneg
      exact ((ENNReal.toReal_eq_zero_iff (S.weights q)).mp h0).resolve_right
        (S.weights.apply_ne_top q) |>.symm
  have hmarg : S.supportSystem.weights.toMeasure.map S.supportIncl = S.weights.toMeasure := by
    refine Measure.ext_of_singleton fun q => hsingle q
  have hscore : S.supportSystem.scoreMeasure.map f = S.scoreMeasure := by
    apply Measure.eq_infinitePi
    intro s t _
    rw [Measure.map_apply hf_meas (MeasurableSet.pi s.countable_toSet fun _ _ => MeasurableSet.of_discrete)]
    have hpre : f ⁻¹' Set.pi (s : Set ℕ) t = Set.pi (s : Set ℕ) (fun j => S.supportIncl ⁻¹' t j) := by
      ext d; simp [f, Set.mem_pi]
    rw [hpre, scoreMeasure, Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
    refine prod_congr rfl fun j _ => ?_
    rw [← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, hmarg]
  unfold law
  rw [← hscore, Measure.map_map S.measurable_randomSum hf_meas]
  rfl

/-- Translation and nonzero scaling of scores preserve `prefixEntropy`. -/
theorem affineScores_prefixEntropy (S : System) {c : ℚ} (hc : c ≠ 0) (t : ℚ) (n : ℕ) :
    (S.affineScores c t).prefixEntropy n = S.prefixEntropy n := by
  classical
  let f : ℚ → ℚ := fun q => c * q + t
  have hf_inj : Function.Injective f := fun x y h =>
    mul_left_cancel₀ hc (add_right_cancel h)
  let e : S.scores ≃ (S.affineScores c t).scores :=
    { toFun := fun q => ⟨f q.1, mem_image_of_mem f q.2⟩
      invFun := fun q =>
        ⟨(mem_image.mp q.2).choose, (mem_image.mp q.2).choose_spec.1⟩
      left_inv := fun q => Subtype.ext (hf_inj (mem_image.mp (mem_image_of_mem f q.2)).choose_spec.2)
      right_inv := fun q => Subtype.ext (mem_image.mp q.2).choose_spec.2 }
  have hweights (q : S.scores) : (S.affineScores c t).weights (e q) = S.weights q := by
    change (S.weights.map e) (e q) = S.weights q
    rw [PMF.map_apply]
    convert tsum_ite_eq q (fun a => S.weights a) using 1
    congr 1
    ext a
    simp [e.injective.eq_iff, eq_comm]
  let g : ℝ → ℝ := fun x => (c : ℝ) * x + (t : ℝ) * ∑ j : Fin n, S.r ^ j.val
  have hg_inj : Function.Injective g := by
    intro x y h
    have hcR : (c : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc
    exact mul_left_cancel₀ hcR (add_right_cancel h)
  let ew : (Fin n → S.scores) ≃ (Fin n → (S.affineScores c t).scores) :=
    Equiv.piCongrRight fun _ => e
  have hsum_eq (w : Fin n → S.scores) :
      (S.affineScores c t).prefixSum n (ew w) = g (S.prefixSum n w) := by
    change ∑ j : Fin n, S.r ^ j.val * (((c * (w j : ℚ) + t : ℚ) : ℝ)) =
      (c : ℝ) * (∑ j : Fin n, S.r ^ j.val * ((w j : ℚ) : ℝ)) +
        (t : ℝ) * (∑ j : Fin n, S.r ^ j.val)
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    push_cast; ring
  have hwt_eq (w : Fin n → S.scores) :
      (S.affineScores c t).wordWeight n (ew w) = S.wordWeight n w := by
    unfold wordWeight
    refine prod_congr rfl fun j _ => ?_
    change ((S.affineScores c t).weights (e (w j))).toReal = (S.weights (w j)).toReal
    rw [hweights]
  have hvals : (S.affineScores c t).prefixValues n = (S.prefixValues n).image g := by
    ext y
    simp only [prefixValues, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨w', rfl⟩
      exact ⟨S.prefixSum n (ew.symm w'), ⟨ew.symm w', rfl⟩, by
        rw [← hsum_eq (ew.symm w'), ew.apply_symm_apply]⟩
    · rintro ⟨x, ⟨w, rfl⟩, rfl⟩
      exact ⟨ew w, hsum_eq w⟩
  have hmass (x : ℝ) : (S.affineScores c t).prefixMass n (g x) = S.prefixMass n x := by
    unfold prefixMass
    rw [sum_filter, sum_filter, ← Equiv.sum_comp ew]
    refine sum_congr rfl fun w _ => ?_
    simp only [hsum_eq w, hg_inj.eq_iff, hwt_eq w]
  unfold prefixEntropy
  rw [hvals, sum_image (fun _ _ _ _ h => hg_inj h)]
  exact sum_congr rfl fun x _ => by rw [hmass x]

theorem affineScores_h (S : System) {c : ℚ} (hc : c ≠ 0) (t : ℚ) :
    (S.affineScores c t).h = S.h := by
  unfold h
  congr 1
  ext y
  simp only [Set.mem_image, S.affineScores_prefixEntropy hc t]

/-- The law of `affineScores c t` is the affine pushforward of `S.law`. -/
theorem affineScores_law (S : System) (c t : ℚ) :
    (S.affineScores c t).law =
      S.law.map (fun x => (c : ℝ) * x + (t : ℝ) / (1 - S.r)) := by
  classical
  let e : S.scores → (S.affineScores c t).scores :=
    fun q => ⟨c * q.1 + t, mem_image_of_mem _ q.2⟩
  let ef : (ℕ → S.scores) → (ℕ → (S.affineScores c t).scores) := fun d j => e (d j)
  have hef_meas : Measurable ef :=
    measurable_pi_iff.mpr fun j =>
      (Measurable.of_discrete (f := e)).comp (measurable_pi_apply j)
  have hscore : S.scoreMeasure.map ef = (S.affineScores c t).scoreMeasure := by
    apply Measure.eq_infinitePi
    intro s u _
    rw [Measure.map_apply hef_meas (MeasurableSet.pi s.countable_toSet fun _ _ => MeasurableSet.of_discrete)]
    have hpre : ef ⁻¹' Set.pi (s : Set ℕ) u = Set.pi (s : Set ℕ) (fun j => e ⁻¹' u j) := by
      ext d; simp [ef, Set.mem_pi]
    rw [hpre, scoreMeasure, Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
    refine prod_congr rfl fun j _ => ?_
    change S.weights.toMeasure (e ⁻¹' u j) = (S.weights.map e).toMeasure (u j)
    rw [PMF.toMeasure_map_apply e S.weights (u j) (Measurable.of_discrete (f := e))
      MeasurableSet.of_discrete]
  have hsum_aff (d : ℕ → S.scores) :
      (S.affineScores c t).randomSum (ef d) =
        (c : ℝ) * S.randomSum d + (t : ℝ) / (1 - S.r) := by
    unfold randomSum
    have hterm (j : ℕ) :
        S.r ^ j * (((ef d j : ℚ) : ℝ)) =
          (c : ℝ) * (S.r ^ j * ((d j : ℚ) : ℝ)) + (t : ℝ) * S.r ^ j := by
      change S.r ^ j * (((c * (d j : ℚ) + t : ℚ) : ℝ)) = _
      push_cast; ring
    have hs1 : Summable (fun j => (c : ℝ) * (S.r ^ j * ((d j : ℚ) : ℝ))) :=
      (S.summable_randomSum d).mul_left (c : ℝ)
    have hs2 : Summable (fun j => (t : ℝ) * S.r ^ j) :=
      (summable_geometric_of_lt_one S.r_pos.le S.r_lt_one).mul_left (t : ℝ)
    change (∑' j, S.r ^ j * (((ef d j : ℚ) : ℝ))) = _
    simp_rw [hterm]
    rw [hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left,
      tsum_geometric_of_lt_one S.r_pos.le S.r_lt_one, div_eq_mul_inv]
  have haff_meas : Measurable (fun x : ℝ => (c : ℝ) * x + (t : ℝ) / (1 - S.r)) := by fun_prop
  unfold law
  rw [← hscore, Measure.map_map (S.affineScores c t).measurable_randomSum hef_meas,
    Measure.map_map haff_meas S.measurable_randomSum]
  congr 1
  exact funext hsum_aff

/-- Nondegenerate affine maps preserve absolute continuity with respect to Lebesgue measure. -/
theorem absolutelyContinuous_of_map_affine {μ : Measure ℝ} {c s : ℝ} (hc : c ≠ 0)
    (h : μ.map (fun x => c * x + s) ≪ volume) : μ ≪ volume := by
  let inv : ℝ → ℝ := fun y => c⁻¹ * (y - s)
  have hinv_meas : Measurable inv := by fun_prop
  have hcomp : μ = (μ.map (fun x => c * x + s)).map inv := by
    rw [Measure.map_map hinv_meas (by fun_prop)]
    have hid : inv ∘ (fun x => c * x + s) = id := by
      ext x; simp [inv, hc]
    rw [hid, Measure.map_id]
  rw [hcomp]
  refine Measure.AbsolutelyContinuous.mk fun A hA hvol => ?_
  rw [Measure.map_apply hinv_meas hA]
  apply h
  have hvol0 : volume (inv ⁻¹' A) = 0 := by
    have hmap_vol : (volume : Measure ℝ).map inv = ENNReal.ofReal |c| • volume := by
      have hdecomp : inv = (fun x => c⁻¹ * x) ∘ (fun y => y - s) := rfl
      rw [hdecomp, ← Measure.map_map (by fun_prop) (by fun_prop),
        map_sub_right_eq_self, Real.map_volume_mul_left (inv_ne_zero hc), inv_inv]
    have hmeas_eq := Measure.map_apply hinv_meas hA (μ := (volume : Measure ℝ))
    rw [hmap_vol, Measure.smul_apply, hvol, smul_zero] at hmeas_eq
    exact hmeas_eq.symm
  exact hvol0

theorem absolutelyContinuous_of_affineScores (S : System) {c : ℚ} (hc : c ≠ 0) (t : ℚ)
    (h : (S.affineScores c t).law ≪ volume) : S.law ≪ volume := by
  rw [S.affineScores_law] at h
  exact absolutelyContinuous_of_map_affine (Rat.cast_ne_zero.mpr hc) h

/-- Every `System` with `S.chi < S.h` can be reduced to a normalized `System` with the same
`(a, b, chi, h)` whose absolute continuity implies `S.law ≪ volume`. -/
theorem exists_normalized_system (S : System) (hh : S.chi < S.h) :
    ∃ S' : System, S'.a = S.a ∧ S'.b = S.b ∧ S'.chi = S.chi ∧ S'.h = S.h ∧
      S'.IsNormalized ∧ (S'.law ≪ volume → S.law ≪ volume) := by
  classical
  let S₁ := S.supportSystem
  have hS₁_h : S₁.h = S.h := S.supportSystem_h
  have hS₁_chi : S₁.chi = S.chi := rfl
  have hS₁_pos : ∀ q : S₁.scores, 0 < (S₁.weights q).toReal := S.supportSystem_pos_weight
  have hcard2 : 2 ≤ S₁.scores.card := by
    change 2 ≤ (S.positiveScores.image Subtype.val).card
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    exact S.two_le_card_positiveScores_of_chi_lt_h hh
  have hne : S₁.scores.Nonempty := card_pos.mp (by omega)
  let m₀ : ℚ := S₁.scores.min' hne
  have hm₀_mem : m₀ ∈ S₁.scores := Finset.min'_mem S₁.scores hne
  have hm₀_le : ∀ q ∈ S₁.scores, m₀ ≤ q := fun q hq => Finset.min'_le S₁.scores q hq
  -- Clear denominators so `S₁.scale * (q - m₀)` is a nonnegative integer `k q : ℕ`.
  have hnat (q : S₁.scores) : ∃ k : ℕ, (S₁.scale : ℚ) * ((q : ℚ) - m₀) = (k : ℚ) := by
    obtain ⟨z₁, hz₁⟩ := S₁.scaled_digit q
    obtain ⟨z₀, hz₀⟩ := S₁.scaled_digit ⟨m₀, hm₀_mem⟩
    have hdiff : (S₁.scale : ℚ) * ((q : ℚ) - m₀) = ((z₁ - z₀ : ℤ) : ℚ) := by
      rw [mul_sub, hz₁, hz₀]; push_cast; rfl
    have hnn : (0 : ℚ) ≤ ((z₁ - z₀ : ℤ) : ℚ) := by
      rw [← hdiff]
      exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hm₀_le q.1 q.2))
    have hz_nn : (0 : ℤ) ≤ z₁ - z₀ := by exact_mod_cast hnn
    refine ⟨(z₁ - z₀).toNat, ?_⟩
    rw [hdiff]
    exact_mod_cast (Int.toNat_of_nonneg hz_nn).symm
  let k (q : ℚ) : ℕ := if hq : q ∈ S₁.scores then (hnat ⟨q, hq⟩).choose else 0
  have hk_spec (q : ℚ) (hq : q ∈ S₁.scores) :
      (S₁.scale : ℚ) * (q - m₀) = (k q : ℚ) := by
    simp only [k, dif_pos hq]
    exact (hnat ⟨q, hq⟩).choose_spec
  let g : ℕ := S₁.scores.gcd k
  have hg_pos : 0 < g := by
    have hne_exists : ∃ q ∈ S₁.scores, q ≠ m₀ := by
      obtain ⟨q₁, hq₁, q₂, hq₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < S₁.scores.card)
      by_cases h1 : q₁ = m₀
      · exact ⟨q₂, hq₂, fun h2 => hne12 (h1.trans h2.symm)⟩
      · exact ⟨q₁, hq₁, h1⟩
    obtain ⟨q, hq, hqne⟩ := hne_exists
    have hq_gt : m₀ < q := lt_of_le_of_ne (hm₀_le q hq) hqne.symm
    have hk_pos : 0 < k q := by
      have hposQ : (0 : ℚ) < (k q : ℚ) := by
        rw [← hk_spec q hq]
        exact mul_pos (Nat.cast_pos.mpr S₁.scale_pos) (sub_pos.mpr hq_gt)
      exact_mod_cast hposQ
    exact Nat.pos_of_dvd_of_pos (Finset.gcd_dvd hq) hk_pos
  let c : ℚ := (S₁.scale : ℚ) / (g : ℚ)
  let t : ℚ := -c * m₀
  have hc_pos : 0 < c := div_pos (Nat.cast_pos.mpr S₁.scale_pos) (Nat.cast_pos.mpr hg_pos)
  have hc_ne : c ≠ 0 := hc_pos.ne'
  let S' := S₁.affineScores c t
  refine ⟨S', rfl, rfl, rfl, (S₁.affineScores_h hc_ne t).trans hS₁_h, ?_, ?_⟩
  · -- Verify `S'.IsNormalized`.
    have hval (q : ℚ) (hq : q ∈ S₁.scores) : c * q + t = ((k q / g : ℕ) : ℚ) := by
      have hdvd : g ∣ k q := Finset.gcd_dvd hq
      have hmul : (g : ℚ) * ((k q / g : ℕ) : ℚ) = (k q : ℚ) := by
        exact_mod_cast Nat.mul_div_cancel' hdvd
      have hgQ : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
      dsimp only [c, t]
      rw [show (S₁.scale : ℚ) / g * q + -((S₁.scale : ℚ) / g) * m₀ =
          ((S₁.scale : ℚ) * (q - m₀)) / g by ring,
        hk_spec q hq, div_eq_iff hgQ, mul_comm]
      exact hmul.symm
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- Strictly positive weights
      intro x
      obtain ⟨q, hq, hxq⟩ := mem_image.mp x.2
      have hpos : 0 < S'.weights x := by
        change 0 < (S₁.weights.map (fun y : S₁.scores => (⟨c * y.1 + t, mem_image_of_mem _ y.2⟩ : S'.scores))) x
        rw [PMF.map_apply]
        have hmem : (⟨c * q + t, mem_image_of_mem _ hq⟩ : S'.scores) = x := Subtype.ext hxq
        have hle : S₁.weights ⟨q, hq⟩ ≤
            ∑' a : S₁.scores,
              @ite ℝ≥0∞ (x = ⟨c * a.1 + t, mem_image_of_mem _ a.2⟩) (Classical.propDecidable _)
                (S₁.weights a) 0 := by
          have hterm : S₁.weights ⟨q, hq⟩ =
              (@ite ℝ≥0∞ (x = ⟨c * q + t, mem_image_of_mem _ hq⟩) (Classical.propDecidable _)
                (S₁.weights ⟨q, hq⟩) 0) := by
            rw [if_pos hmem.symm]
          rw [hterm]
          exact ENNReal.le_tsum (⟨q, hq⟩ : S₁.scores)
        have hqpos : 0 < S₁.weights ⟨q, hq⟩ :=
          ENNReal.toReal_pos_iff.mp (hS₁_pos ⟨q, hq⟩) |>.1
        exact hqpos.trans_le hle
      exact ENNReal.toReal_pos hpos.ne' (S'.weights.apply_ne_top x)
    · -- Nonnegative integer scores
      intro x hx
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
      exact ⟨k q / g, hval q hq⟩
    · -- `0 ∈ S'.scores`
      refine mem_image.mpr ⟨m₀, hm₀_mem, ?_⟩
      dsimp only [t]; ring
    · -- `gcd = 1`
      let g' : ℕ := S'.scores.gcd (fun x : ℚ => x.num.natAbs)
      have hdvd_all : ∀ q ∈ S₁.scores, g * g' ∣ k q := by
        intro q hq
        have hmem : ((k q / g : ℕ) : ℚ) ∈ S'.scores := by
          rw [← hval q hq]
          exact mem_image_of_mem _ hq
        have hdvd' : g' ∣ (((k q / g : ℕ) : ℚ).num).natAbs := Finset.gcd_dvd hmem
        rw [Rat.num_natCast, Int.natAbs_natCast] at hdvd'
        have hdvd_g : g ∣ k q := Finset.gcd_dvd hq
        rw [← Nat.mul_div_cancel' hdvd_g]
        exact Nat.mul_dvd_mul_left g hdvd'
      have hdvd : g * g' ∣ g := Finset.dvd_gcd hdvd_all
      rcases hdvd with ⟨m, hm⟩
      have h1 : g' * m = 1 := mul_left_cancel₀ hg_pos.ne' (by rw [mul_one, ← mul_assoc, ← hm])
      exact Nat.eq_one_of_mul_eq_one_right h1
  · -- Absolute continuity back to `S.law`
    intro hS'
    have hS₁ : S₁.law ≪ volume := S₁.absolutelyContinuous_of_affineScores hc_ne t hS'
    rwa [S.supportSystem_law] at hS₁

/-! ### Part 2: Rényi entropy rate, Equation (31), and typicality bound (33) -/

/-- Order-`q` power sum `Q_n(q) = ∑_s q_n(s)^q` used in the proof of (33). -/
def renyiPower (S : System) (q : ℝ) (n : ℕ) : ℝ :=
  ∑ x ∈ S.prefixValues n, (S.prefixMass n x) ^ q

theorem renyiPower_eq_sum_support (S : System) {q : ℝ} (hq : 0 < q) (n : ℕ) :
    S.renyiPower q n = ∑ x ∈ S.prefixSupport n, (S.prefixMass n x) ^ q := by
  classical
  unfold renyiPower prefixSupport
  rw [sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases hh : 0 < S.prefixMass n x
  · rw [if_pos hh]
  · rw [if_neg hh]
    have hz : S.prefixMass n x = 0 := le_antisymm (le_of_not_gt hh) (S.prefixMass_nonneg n x)
    rw [hz, Real.zero_rpow hq.ne']

theorem renyiPower_pos (S : System) {q : ℝ} (n : ℕ) :
    0 < S.renyiPower q n := by
  have he : ∃ x ∈ S.prefixValues n, 0 < S.prefixMass n x := by
    by_contra! hz
    have h0 : ∑ x ∈ S.prefixValues n, S.prefixMass n x = 0 :=
      sum_eq_zero fun x hx => le_antisymm (hz x hx) (S.prefixMass_nonneg n x)
    rw [S.sum_prefixMass] at h0
    exact one_ne_zero h0
  obtain ⟨x, hx, hpos⟩ := he
  exact (Real.rpow_pos_of_pos hpos q).trans_le
    (single_le_sum (fun y _ => Real.rpow_nonneg (S.prefixMass_nonneg n y) q) hx)

theorem renyiPower_le_one (S : System) {q : ℝ} (hq : 1 ≤ q) (n : ℕ) :
    S.renyiPower q n ≤ 1 := by
  rw [← S.sum_prefixMass n]
  refine sum_le_sum fun x hx => ?_
  exact Real.rpow_le_self_of_le_one (S.prefixMass_nonneg n x) (S.prefixMass_le_one hx) hq

private theorem sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) {q : ℝ} (hq : 1 ≤ q) :
    ∑ i ∈ s, (w i) ^ q ≤ (∑ i ∈ s, w i) ^ q := by
  let W : ℝ := ∑ i ∈ s, w i
  have hW : 0 ≤ W := sum_nonneg hw
  rcases hW.eq_or_lt with h0 | hpos
  · have hz : ∀ i ∈ s, w i = 0 := fun i hi =>
      le_antisymm ((single_le_sum hw hi).trans h0.symm.le) (hw i hi)
    have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
    change ∑ i ∈ s, (w i) ^ q ≤ W ^ q
    rw [← h0, Real.zero_rpow hq0]
    exact (sum_eq_zero fun i hi => by rw [hz i hi, Real.zero_rpow hq0]).le
  · have hstep : ∑ i ∈ s, (w i / W) ^ q ≤ 1 := by
      calc
        ∑ i ∈ s, (w i / W) ^ q ≤ ∑ i ∈ s, w i / W := by
          refine sum_le_sum fun i hi => ?_
          exact Real.rpow_le_self_of_le_one (div_nonneg (hw i hi) hpos.le)
            ((div_le_one hpos).mpr (single_le_sum hw hi)) hq
        _ = 1 := by rw [← sum_div, div_self hpos.ne']
    have hmul := mul_le_mul_of_nonneg_right hstep (Real.rpow_pos_of_pos hpos q).le
    rw [one_mul, sum_mul] at hmul
    refine (le_of_eq ?_).trans hmul
    refine sum_congr rfl fun i hi => ?_
    rw [Real.div_rpow (hw i hi) hpos.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hpos q).ne']

private theorem rpow_sum_le_card_mul_sum_rpow {ι : Type*} (I : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) {q : ℝ} (hq : 1 ≤ q) {C : ℕ} (hIC : I.card ≤ C) :
    (∑ i ∈ I, w i) ^ q ≤ (C : ℝ) ^ (q - 1) * ∑ i ∈ I, (w i) ^ q := by
  by_cases hI : I.Nonempty
  · let k : ℝ := I.card
    have hk : 0 < k := Nat.cast_pos.mpr (card_pos.mpr hI)
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ q) := convexOn_rpow hq
    have hsum1 : ∑ _i ∈ I, k⁻¹ = 1 := by
      rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hk.ne']
    have hj := hconv.map_sum_le (t := I) (w := fun _ => k⁻¹) (p := w)
      (fun _ _ => inv_nonneg.mpr hk.le) hsum1 (fun i hi => hw i hi)
    simp only [smul_eq_mul, ← mul_sum] at hj
    rw [Real.mul_rpow (inv_nonneg.mpr hk.le) (sum_nonneg hw)] at hj
    have hkq : 0 < k ^ q := Real.rpow_pos_of_pos hk q
    have hmul := mul_le_mul_of_nonneg_left hj hkq.le
    have hcancel : k ^ q * ((k⁻¹) ^ q * (∑ i ∈ I, w i) ^ q) = (∑ i ∈ I, w i) ^ q := by
      rw [← mul_assoc, ← Real.mul_rpow hk.le (inv_nonneg.mpr hk.le),
        mul_inv_cancel₀ hk.ne', Real.one_rpow, one_mul]
    rw [hcancel] at hmul
    have hpow : k ^ q * k⁻¹ = k ^ (q - 1) := by
      rw [← Real.rpow_neg_one k, ← Real.rpow_add hk, sub_eq_add_neg]
    rw [← mul_assoc, hpow] at hmul
    refine hmul.trans (mul_le_mul_of_nonneg_right ?_
      (sum_nonneg fun i hi => Real.rpow_nonneg (hw i hi) q))
    exact Real.rpow_le_rpow hk.le (Nat.cast_le.mpr hIC) (sub_nonneg.mpr hq)
  · rw [not_nonempty_iff_eq_empty.mp hI, sum_empty, sum_empty,
      Real.zero_rpow (zero_lt_one.trans_le hq).ne', mul_zero]

theorem renyiPower_mul_le (S : System) {q : ℝ} (hq : 1 ≤ q) (n m : ℕ) :
    S.renyiPower q n * S.renyiPower q m ≤ S.renyiPower q (n + m) := by
  classical
  unfold renyiPower
  rw [S.prefixValues_add n m]
  simp_rw [S.prefixMass_add n m]
  let I := S.prefixValues n ×ˢ S.prefixValues m
  let w : ℝ × ℝ → ℝ := fun xy => S.prefixMass n xy.1 * S.prefixMass m xy.2
  have hw : ∀ xy ∈ I, 0 ≤ w xy := fun xy _ =>
    mul_nonneg (S.prefixMass_nonneg n xy.1) (S.prefixMass_nonneg m xy.2)
  calc
    (∑ x ∈ S.prefixValues n, S.prefixMass n x ^ q) *
        (∑ y ∈ S.prefixValues m, S.prefixMass m y ^ q)
        = ∑ xy ∈ I, (w xy) ^ q := by
          simp only [I, w, sum_product]
          rw [sum_mul]
          refine sum_congr rfl fun x _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun y _ => ?_
          rw [Real.mul_rpow (S.prefixMass_nonneg n x) (S.prefixMass_nonneg m y)]
    _ = ∑ z ∈ I.image (S.combine n), ∑ xy ∈ I.filter (fun xy => S.combine n xy = z), (w xy) ^ q :=
          (sum_fiberwise_of_maps_to (fun xy hxy => mem_image_of_mem _ hxy) _).symm
    _ ≤ ∑ z ∈ I.image (S.combine n),
          (∑ xy ∈ I.filter (fun xy => S.combine n xy = z), w xy) ^ q :=
          sum_le_sum fun z _ => sum_rpow_le_rpow_sum _ _ (fun xy hxy => hw xy (mem_filter.mp hxy).1) hq

theorem renyiPower_add_upper (S : System) {C : ℕ} (hf : S.BoundedConcatenationFibers C)
    {q : ℝ} (hq : 1 ≤ q) (n m : ℕ) :
    S.renyiPower q (n + m) ≤ (C : ℝ) ^ (q - 1) * (S.renyiPower q n * S.renyiPower q m) := by
  classical
  let I := S.prefixValues n ×ˢ S.prefixValues m
  let w : ℝ × ℝ → ℝ := fun xy => S.prefixMass n xy.1 * S.prefixMass m xy.2
  have hw : ∀ xy ∈ I, 0 ≤ w xy := fun xy _ =>
    mul_nonneg (S.prefixMass_nonneg n xy.1) (S.prefixMass_nonneg m xy.2)
  have himage : ∀ xy ∈ I, S.combine n xy ∈ S.prefixValues (n + m) := fun xy hxy => by
    rw [S.prefixValues_add]; exact mem_image_of_mem _ hxy
  unfold renyiPower
  have hsum := sum_le_sum (s := S.prefixValues (n + m)) fun z _ =>
    rpow_sum_le_card_mul_sum_rpow (I.filter fun xy => S.combine n xy = z) w
      (fun xy hxy => hw xy (mem_filter.mp hxy).1) hq (hf n m z)
  simp only [show ∀ z, (∑ xy ∈ I.filter (fun xy => S.combine n xy = z), w xy) =
    S.prefixMass (n + m) z from fun z => (S.prefixMass_add n m z).symm, ← mul_sum] at hsum
  rw [sum_fiberwise_of_maps_to himage] at hsum
  refine hsum.trans_eq ?_
  congr 1
  simp only [I, w, sum_product]
  rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [Real.mul_rpow (S.prefixMass_nonneg n x) (S.prefixMass_nonneg m y)]

/-- Finite-prefix order-`q` Rényi entropy `-log Q_n(q) / (q - 1)`. -/
def renyiEntropy (S : System) (q : ℝ) (n : ℕ) : ℝ :=
  -Real.log (S.renyiPower q n) / (q - 1)

/-- Order-`q` Rényi entropy rate `h_q`. -/
def renyiRate (S : System) (q : ℝ) : ℝ :=
  sInf ((fun n : ℕ => S.renyiEntropy q n / n) '' Set.Ici 1)

theorem renyiEntropy_nonneg (S : System) {q : ℝ} (hq : 1 < q) (n : ℕ) :
    0 ≤ S.renyiEntropy q n := by
  unfold renyiEntropy
  exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos
    (S.renyiPower_pos (q := q) n).le (S.renyiPower_le_one hq.le n)))
    (sub_pos.mpr hq).le

theorem renyiEntropy_subadditive (S : System) {q : ℝ} (hq : 1 < q) :
    Subadditive (S.renyiEntropy q) := by
  intro n m
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hlog := Real.log_le_log
    (mul_pos (S.renyiPower_pos (q := q) n) (S.renyiPower_pos (q := q) m))
    (S.renyiPower_mul_le hq.le n m)
  rw [Real.log_mul (S.renyiPower_pos (q := q) n).ne' (S.renyiPower_pos (q := q) m).ne'] at hlog
  unfold renyiEntropy
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hq1.le

theorem tendsto_renyiEntropy_div (S : System) {q : ℝ} (hq : 1 < q) :
    Tendsto (fun n : ℕ => S.renyiEntropy q n / n) atTop (𝓝 (S.renyiRate q)) := by
  have hbdd : BddBelow (Set.range fun n : ℕ => S.renyiEntropy q n / n) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (S.renyiEntropy_nonneg hq n) (Nat.cast_nonneg n)⟩
  simpa [renyiRate, Subadditive.lim] using (S.renyiEntropy_subadditive hq).tendsto_lim hbdd

/-- **Equation (31)**: uniform rate bounds for the order-`q` Rényi entropy `h_q`. -/
theorem renyiRate_bounds (S : System) {C : ℕ} (hC : 0 < C)
    (hf : S.BoundedConcatenationFibers C) {q : ℝ} (hq : 1 < q) {n : ℕ} (hn : 0 < n) :
    (S.renyiEntropy q n - Real.log C) / n ≤ S.renyiRate q ∧
      S.renyiRate q ≤ S.renyiEntropy q n / n := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hCR : (0 : ℝ) < C := Nat.cast_pos.mpr hC
  have hsuper (i j : ℕ) :
      S.renyiEntropy q i + S.renyiEntropy q j - Real.log C ≤ S.renyiEntropy q (i + j) := by
    have hlog := Real.log_le_log (S.renyiPower_pos (q := q) (i + j)) (S.renyiPower_add_upper hf hq.le i j)
    rw [Real.log_mul (Real.rpow_pos_of_pos hCR _).ne'
        (mul_ne_zero (S.renyiPower_pos (q := q) i).ne' (S.renyiPower_pos (q := q) j).ne'),
      Real.log_rpow hCR,
      Real.log_mul (S.renyiPower_pos (q := q) i).ne' (S.renyiPower_pos (q := q) j).ne'] at hlog
    unfold renyiEntropy
    apply le_of_mul_le_mul_right _ hq1
    have hmul : (-(Real.log (S.renyiPower q i)) / (q - 1) +
        -(Real.log (S.renyiPower q j)) / (q - 1) - Real.log C) * (q - 1) =
        -(Real.log (S.renyiPower q i) + Real.log (S.renyiPower q j)) - (q - 1) * Real.log C := by
      field_simp [hq1.ne']; ring
    have hmul' : (-(Real.log (S.renyiPower q (i + j))) / (q - 1)) * (q - 1) =
        -Real.log (S.renyiPower q (i + j)) := by
      field_simp [hq1.ne']
    linarith [hlog, hmul, hmul']
  constructor
  · have hd : Subadditive (fun j => Real.log C - S.renyiEntropy q j) :=
      fun i j => by dsimp; linarith [hsuper i j]
    have htd : Tendsto (fun j : ℕ => (Real.log C - S.renyiEntropy q j) / j)
        atTop (𝓝 (-S.renyiRate q)) := by
      simpa only [sub_div, zero_sub] using
        (tendsto_const_div_atTop_nhds_zero_nat (Real.log C)).sub (S.tendsto_renyiEntropy_div hq)
    have heq := tendsto_nhds_unique (hd.tendsto_lim htd.bddBelow_range) htd
    have hlo := hd.lim_le_div htd.bddBelow_range hn.ne'
    rw [heq] at hlo
    have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [div_le_iff₀ hnR]
    have hp := (le_div_iff₀ hnR).mp hlo
    linarith
  · unfold renyiRate
    exact csInf_le
      ((S.tendsto_renyiEntropy_div hq).bddBelow_range.mono (Set.image_subset_range _ _))
      ⟨n, hn, rfl⟩

/-- Continuity of finite-prefix Rényi entropy as `q → 1⁺`. -/
theorem tendsto_renyiEntropy_one (S : System) (n : ℕ) :
    Tendsto (fun q : ℝ => S.renyiEntropy q n) (𝓝[>] 1) (𝓝 (S.prefixEntropy n)) := by
  let F : ℝ → ℝ := fun q => ∑ x ∈ S.prefixSupport n, (S.prefixMass n x) ^ q
  have hF1 : F 1 = 1 := by
    dsimp only [F]
    simpa only [Real.rpow_one] using S.sum_mass_support n
  have hF_deriv : HasDerivAt F
      (∑ x ∈ S.prefixSupport n, S.prefixMass n x * Real.log (S.prefixMass n x)) 1 := by
    have hpt (x : ℝ) (hx : x ∈ S.prefixSupport n) :
        HasDerivAt (fun q : ℝ => (S.prefixMass n x) ^ q)
          (S.prefixMass n x * Real.log (S.prefixMass n x)) 1 := by
      have hpos : 0 < S.prefixMass n x := (mem_filter.mp hx).2
      simpa only [id_eq, Real.rpow_one, one_mul, mul_comm] using (hasDerivAt_id (1 : ℝ)).const_rpow hpos
    exact HasDerivAt.fun_sum hpt
  have hg_deriv : HasDerivAt (fun q : ℝ => -Real.log (F q)) (S.prefixEntropy n) 1 := by
    have hlog := hF_deriv.log (by rw [hF1]; norm_num)
    have hneg : HasDerivAt (fun q : ℝ => -Real.log (F q))
        (-(∑ x ∈ S.prefixSupport n, S.prefixMass n x * Real.log (S.prefixMass n x)) / F 1) 1 := by
      simpa only [neg_div] using hlog.fun_neg
    rw [hF1, div_one] at hneg
    have hval : -(∑ x ∈ S.prefixSupport n, S.prefixMass n x * Real.log (S.prefixMass n x)) =
        S.prefixEntropy n := by
      rw [S.prefixEntropy_eq_sum_support, ← sum_neg_distrib]
      exact sum_congr rfl fun x _ => by unfold Real.negMulLog; ring
    rwa [hval] at hneg
  have hslope := hasDerivAt_iff_tendsto_slope.mp hg_deriv
  have hmono : Tendsto (slope (fun q : ℝ => -Real.log (F q)) 1) (𝓝[>] 1) (𝓝 (S.prefixEntropy n)) :=
    hslope.mono_left (nhdsWithin_mono 1 fun q hq => ne_of_gt hq)
  refine hmono.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hq1 : (1 : ℝ) < q := hq
  have hq0 : 0 < q := zero_lt_one.trans hq1
  rw [slope_def_field, hF1, Real.log_one, neg_zero, sub_zero]
  unfold renyiEntropy
  rw [S.renyiPower_eq_sum_support hq0 n]

/-- For any `c₀ < S.h`, there exists `q > 1` with `c₀ < S.renyiRate q`. -/
theorem exists_renyiRate_gt (S : System) {c₀ : ℝ} (hc₀ : c₀ < S.h) :
    ∃ q : ℝ, 1 < q ∧ c₀ < S.renyiRate q := by
  obtain ⟨C, hC, hf⟩ := S.exists_boundedConcatenationFibers
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hlogC_nn : 0 ≤ Real.log C := Real.log_nonneg hC1
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2 * Real.log C / (S.h - c₀))
  let n : ℕ := max n₀ 1
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hlog_small : Real.log C / n < (S.h - c₀) / 2 := by
    have h1 : 2 * Real.log C / (S.h - c₀) < (n : ℝ) :=
      hn₀.trans_le (Nat.cast_le.mpr (le_max_left _ _))
    rw [div_lt_iff₀ (sub_pos.mpr hc₀)] at h1
    rw [div_lt_iff₀ hnR]
    linarith
  have hH_ge : S.h ≤ S.prefixEntropy n / n := (S.entropy_rate_bounds hC hf hn_pos).2.1
  have htarget : c₀ < (S.prefixEntropy n - Real.log C) / n := by
    rw [sub_div]
    linarith
  have htend : Tendsto (fun q : ℝ => (S.renyiEntropy q n - Real.log C) / n)
      (𝓝[>] 1) (𝓝 ((S.prefixEntropy n - Real.log C) / n)) :=
    ((S.tendsto_renyiEntropy_one n).sub tendsto_const_nhds).div_const (n : ℝ)
  have hev := (htend.eventually (lt_mem_nhds htarget)).and self_mem_nhdsWithin
  obtain ⟨q, hq_gt, hq1⟩ := hev.exists
  exact ⟨q, hq1, hq_gt.trans_le (S.renyiRate_bounds hC hf hq1 hn_pos).1⟩

/-- Probability that the length-`k` prefix sum exceeds mass threshold `exp(-c₀ k)`. -/
def exceptionProb (S : System) (c₀ : ℝ) (k : ℕ) : ℝ :=
  ∑ x ∈ (S.prefixValues k).filter (fun x => Real.exp (-c₀ * (k : ℝ)) < S.prefixMass k x),
    S.prefixMass k x

theorem exceptionProb_nonneg (S : System) (c₀ : ℝ) (k : ℕ) :
    0 ≤ S.exceptionProb c₀ k :=
  sum_nonneg fun x _ => S.prefixMass_nonneg k x

theorem exceptionProb_le_one (S : System) (c₀ : ℝ) (k : ℕ) :
    S.exceptionProb c₀ k ≤ 1 := by
  rw [← S.sum_prefixMass k]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x _ _ => S.prefixMass_nonneg k x)

/-- For any `c₀ < S.h`, the exception probability `Pr(q_k(S_k) > exp(-c₀ k))`
tends to `0` exponentially fast, proved directly from Equation (31) without Kingman's theorem. -/
theorem exceptionProb_tendsto_zero (S : System) {c₀ : ℝ} (hc₀ : c₀ < S.h) :
    Tendsto (S.exceptionProb c₀) atTop (𝓝 0) := by
  obtain ⟨q, hq, hrate⟩ := S.exists_renyiRate_gt hc₀
  obtain ⟨C, hC, hf⟩ := S.exists_boundedConcatenationFibers
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  let α : ℝ := (q - 1) * (S.renyiRate q - c₀)
  have hα : 0 < α := mul_pos hq1 (sub_pos.mpr hrate)
  have hbound : ∀ k : ℕ, 1 ≤ k → S.exceptionProb c₀ k ≤ Real.exp (-α * (k : ℝ)) := by
    intro k hk
    have hk_pos : 0 < k := Nat.pos_of_ne_zero (by omega)
    have hQ_le : S.renyiPower q k ≤ Real.exp (-(q - 1) * S.renyiRate q * (k : ℝ)) := by
      have hr := (S.renyiRate_bounds hC hf hq hk_pos).2
      unfold renyiEntropy at hr
      have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
      have h1 : S.renyiRate q * k ≤ -Real.log (S.renyiPower q k) / (q - 1) :=
        (le_div_iff₀ hkR).mp hr
      have h2 : S.renyiRate q * k * (q - 1) ≤ -Real.log (S.renyiPower q k) :=
        (le_div_iff₀ hq1).mp h1
      rw [← Real.exp_log (S.renyiPower_pos (q := q) k)]
      exact Real.exp_le_exp.mpr (by linarith)
    have hmarkov : S.exceptionProb c₀ k ≤
        Real.exp ((q - 1) * c₀ * (k : ℝ)) * S.renyiPower q k := by
      unfold exceptionProb renyiPower
      rw [mul_sum]
      refine (sum_le_sum fun x hx => ?_).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun x _ _ => mul_nonneg (Real.exp_pos _).le
            (Real.rpow_nonneg (S.prefixMass_nonneg k x) q)))
      have hgt : Real.exp (-c₀ * (k : ℝ)) < S.prefixMass k x := (mem_filter.mp hx).2
      have hpos : 0 < S.prefixMass k x := (Real.exp_pos _).trans hgt
      have hrpow := Real.rpow_le_rpow (Real.exp_pos _).le hgt.le hq1.le
      rw [← Real.exp_mul] at hrpow
      have hmul := mul_le_mul_of_nonneg_left hrpow hpos.le
      have hpow_add : S.prefixMass k x * S.prefixMass k x ^ (q - 1) = S.prefixMass k x ^ q := by
        calc
          S.prefixMass k x * S.prefixMass k x ^ (q - 1)
              = S.prefixMass k x ^ (1 : ℝ) * S.prefixMass k x ^ (q - 1) := by rw [Real.rpow_one]
          _ = S.prefixMass k x ^ (1 + (q - 1)) := (Real.rpow_add hpos 1 (q - 1)).symm
          _ = S.prefixMass k x ^ q := by rw [add_sub_cancel]
      rw [hpow_add] at hmul
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Real.exp_pos ((q - 1) * c₀ * (k : ℝ))).le
      have hcancel : Real.exp ((q - 1) * c₀ * (k : ℝ)) *
          (S.prefixMass k x * Real.exp (-c₀ * (k : ℝ) * (q - 1))) = S.prefixMass k x := by
        rw [mul_left_comm, ← Real.exp_add, show (q - 1) * c₀ * (k : ℝ) + -c₀ * (k : ℝ) * (q - 1) = 0 by ring,
          Real.exp_zero, mul_one]
      linarith [hmul2, hcancel]
    calc
      S.exceptionProb c₀ k ≤ Real.exp ((q - 1) * c₀ * (k : ℝ)) * S.renyiPower q k := hmarkov
      _ ≤ Real.exp ((q - 1) * c₀ * (k : ℝ)) * Real.exp (-(q - 1) * S.renyiRate q * (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hQ_le (Real.exp_pos _).le
      _ = Real.exp (-α * (k : ℝ)) := by
        rw [← Real.exp_add]; congr 1; dsimp only [α]; ring
  have hexp_zero : Tendsto (fun k : ℕ => Real.exp (-α * (k : ℝ))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ => (Real.exp (-α)) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα))
    refine hpow.congr fun k => ?_
    rw [← Real.exp_nat_mul]; congr 1; ring
  refine squeeze_zero' (Eventually.of_forall (S.exceptionProb_nonneg c₀))
    (eventually_ge_atTop 1 |>.mono hbound) hexp_zero

end
end RationalSelfSimilarMeasures.System
