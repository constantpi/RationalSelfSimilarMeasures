import RationalSelfSimilarMeasures.Section15Blocks
import RationalSelfSimilarMeasures.GaussianGrowth
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Section 15.3: Equation (61), Shmerkin–Usuki Small-Ball Bound, and `TwoPotentialGrowth` `(P′)`

This module establishes the nonstationary growth condition `(P′)` (`TwoPotentialGrowth`):
1. **From `External.ShmerkinUsukiStoppedPathBound` to uniform small-ball bounds**:
   For any finite menu `menu : Finset (PMF D)` with fixed contraction `r ∈ (0, 1)`, uniform
   exponential separation on `fullShift menu`, and uniform atom upper bound `c < r`, proves:
   - `worstSpectrum_ge_of_stoppedPath`: `q - 1 ≤ worstSpectrum D r q menu` for all `q > 1`,
   - `uniform_smallBall_of_stoppedPath`: for every `α ∈ (0, 1)`, a constant `C > 0` such that
     `(seriesLaw D r p (Icc (-h) h)).toReal ≤ C * h ^ α` uniformly in `p ∈ fullShift menu` and `h > 0`.
2. **Length-`T` admissible block difference laws and Equation (61)**:
   Constructs `Δ_v^(T)` for admissible length-`T` environment words `v`, proves injectivity
   of `T`-block sums via `blockSum_injective_of_gap`, proves **Equation (61)**
   (`max_v ‖Δ_v^(T)‖_∞ ≤ exp(-(1 - θ)(χ + κ)(N + g)T) < R^T`), and proves
   `UniformExponentialSeparation` on the full shift over all admissible words.
3. **Proof of `TwoPotentialGrowth` `(P′)`**:
   Reverses admissible words (preserving blockwise exception counts), extends them by all-`false`
   blocks, couples finite and infinite sums, and applies Gaussian integration (`GaussianGrowth.lean`).
-/

open scoped BigOperators ENNReal Classical
open Finset Filter MeasureTheory Topology

namespace RationalSelfSimilarMeasures

noncomputable section

/-! ### Part 1: Shmerkin–Usuki `StoppedPathBound` → Uniform Small-Ball Estimate -/

private theorem pmf_sum_toReal {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a),
    ← tsum_fintype (L := SummationFilter.unconditional _) (fun a : α => p a),
    p.tsum_coe, ENNReal.toReal_one]

private theorem rpow_sum_le_card_rpow_sum {ι : Type*} (I : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) {q : ℝ} (hq : 1 ≤ q) :
    (∑ i ∈ I, w i) ^ q ≤ (I.card : ℝ) ^ (q - 1) * ∑ i ∈ I, (w i) ^ q := by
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
    rwa [← mul_assoc, hpow] at hmul
  · rw [not_nonempty_iff_eq_empty.mp hI, sum_empty, sum_empty,
      Real.zero_rpow (zero_lt_one.trans_le hq).ne', mul_zero]

private theorem nonempty_of_pmf {α : Type*} [Fintype α] (p : PMF α) : Nonempty α := by
  by_contra h
  have : IsEmpty α := not_nonempty_iff.mp h
  have h1 := pmf_sum_toReal p
  simp at h1

/-- From `External.ShmerkinUsukiStoppedPathBound` and uniform atom upper bound `c < r`,
the worst-case `L^q` spectrum is saturated (`≥ q - 1`) for every `q > 1`. -/
theorem worstSpectrum_ge_of_stoppedPath
    (stoppedPath : External.ShmerkinUsukiStoppedPathBound)
    (D : Finset ℚ) {r c : ℝ} (menu : Finset (PMF D))
    (hr0 : 0 < r) (hr1 : r < 1) (hmenu : menu.Nonempty)
    (hsep : External.UniformExponentialSeparation D r (External.fullShift menu))
    (hc0 : 0 < c) (hcr : c < r)
    (hmax : ∀ p ∈ menu, ∀ d : D, (p d).toReal ≤ c)
    {q : ℝ} (hq : 1 < q) :
    q - 1 ≤ External.worstSpectrum D r q menu := by
  by_contra hlt
  push Not at hlt
  have hsu := stoppedPath D r menu hr0 hr1 hmenu hsep q hq hlt
  obtain ⟨p₀, hp₀⟩ := hmenu
  have : Nonempty D := nonempty_of_pmf p₀
  have hDcard_pos : 0 < D.card := by
    rw [← Fintype.card_coe]; exact Fintype.card_pos
  have hDpos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hDcard_pos
  have hDge1 : (1 : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast (show 1 ≤ D.card by omega)
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogr : 0 < Real.log (1 / r) := Real.log_pos ((one_lt_div hr0).mpr hr1)
  have hlogc : 0 < Real.log (1 / c) := Real.log_pos ((one_lt_div hc0).mpr (hcr.trans hr1))
  have hlog_lt : Real.log (1 / r) < Real.log (1 / c) :=
    Real.log_lt_log (div_pos one_pos hr0) (div_lt_div_of_pos_left one_pos hc0 hcr)
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  -- Lower bound and upper bound on the stopped-path energy at each scale `m ≥ 1`.
  let L (m : ℕ) : ℕ := ⌊(m : ℝ) * Real.log 2 / Real.log (1 / r)⌋₊ + 1
  let E (m : ℕ) (p : ℕ → PMF D) : ℝ :=
    ∑ w : Fin (L m) → D, (∏ j : Fin (L m), (p j (w j)).toReal) ^ q
  have hfull_ne : (External.fullShift menu).Nonempty := ⟨fun _ => p₀, fun _ => hp₀⟩
  have hE_bounds (m : ℕ) (p : ℕ → PMF D) (hp : p ∈ External.fullShift menu) :
      ((D.card : ℝ) ^ (L m)) ^ (-(q - 1)) ≤ E m p ∧ E m p ≤ (c ^ (L m)) ^ (q - 1) := by
    have hsum1 : ∑ w : Fin (L m) → D, ∏ j : Fin (L m), (p j (w j)).toReal = 1 := by
      rw [← Fintype.prod_sum (fun (j : Fin (L m)) (d : D) => (p j d).toReal)]
      refine prod_eq_one fun j _ => pmf_sum_toReal (p j)
    have hnn (w : Fin (L m) → D) : 0 ≤ ∏ j : Fin (L m), (p j (w j)).toReal :=
      prod_nonneg fun _ _ => ENNReal.toReal_nonneg
    constructor
    · have hj := rpow_sum_le_card_rpow_sum (univ : Finset (Fin (L m) → D))
        (fun w => ∏ j : Fin (L m), (p j (w j)).toReal) (fun w _ => hnn w) hq.le
      rw [hsum1, Real.one_rpow, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hj
      have hcard_cast : ((D.card ^ (L m) : ℕ) : ℝ) = (D.card : ℝ) ^ (L m) := Nat.cast_pow _ _
      rw [hcard_cast] at hj
      have hpow_pos : 0 < ((D.card : ℝ) ^ (L m)) ^ (q - 1) :=
        Real.rpow_pos_of_pos (pow_pos hDpos _) _
      rw [Real.rpow_neg (pow_nonneg hDpos.le _), inv_le_iff_one_le_mul₀' hpow_pos]
      exact hj
    · have hpt (w : Fin (L m) → D) :
          (∏ j : Fin (L m), (p j (w j)).toReal) ^ q ≤
            (c ^ (L m)) ^ (q - 1) * (∏ j : Fin (L m), (p j (w j)).toReal) := by
        have hle_c : (∏ j : Fin (L m), (p j (w j)).toReal) ≤ c ^ (L m) := by
          calc
            ∏ j : Fin (L m), (p j (w j)).toReal ≤ ∏ _j : Fin (L m), c :=
              prod_le_prod (fun _ _ => ENNReal.toReal_nonneg) fun j _ => hmax (p j) (hp j) (w j)
            _ = c ^ (L m) := by rw [prod_const, card_univ, Fintype.card_fin]
        rcases (hnn w).eq_or_lt with h0 | hpos
        · rw [← h0, Real.zero_rpow (zero_lt_one.trans hq).ne', mul_zero]
        · have hpow_split : (∏ j : Fin (L m), (p j (w j)).toReal) ^ q =
              (∏ j : Fin (L m), (p j (w j)).toReal) ^ (q - 1) * (∏ j : Fin (L m), (p j (w j)).toReal) := by
            calc
              (∏ j : Fin (L m), (p j (w j)).toReal) ^ q
                  = (∏ j : Fin (L m), (p j (w j)).toReal) ^ ((q - 1) + 1) := by rw [sub_add_cancel]
              _ = (∏ j : Fin (L m), (p j (w j)).toReal) ^ (q - 1) *
                    (∏ j : Fin (L m), (p j (w j)).toReal) ^ (1 : ℝ) := Real.rpow_add hpos (q - 1) 1
              _ = _ := by rw [Real.rpow_one]
          rw [hpow_split]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hpos.le hle_c hq1.le) hpos.le
      calc
        E m p ≤ ∑ w : Fin (L m) → D, (c ^ (L m)) ^ (q - 1) * (∏ j : Fin (L m), (p j (w j)).toReal) :=
          sum_le_sum fun w _ => hpt w
        _ = (c ^ (L m)) ^ (q - 1) := by rw [← mul_sum, hsum1, mul_one]
  let seq (m : ℕ) : ℝ :=
    -Real.log (sSup ((E m) '' External.fullShift menu)) / ((m : ℝ) * Real.log 2)
  let target : ℝ := (q - 1) * Real.log (1 / c) / Real.log (1 / r)
  let upper : ℝ := (q - 1) * Real.log (D.card : ℝ) * (1 / Real.log (1 / r) + 1 / Real.log 2)
  have hseq_bounds (m : ℕ) (hm : 1 ≤ m) : target ≤ seq m ∧ seq m ≤ upper := by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hden_pos : 0 < (m : ℝ) * Real.log 2 := mul_pos hm_pos hlog2
    have hS_ne : ((E m) '' External.fullShift menu).Nonempty := hfull_ne.image _
    have hS_bdd : BddAbove ((E m) '' External.fullShift menu) :=
      ⟨(c ^ (L m)) ^ (q - 1), by rintro _ ⟨p, hp, rfl⟩; exact (hE_bounds m p hp).2⟩
    have hS_ge : ((D.card : ℝ) ^ (L m)) ^ (-(q - 1)) ≤ sSup ((E m) '' External.fullShift menu) :=
      (hE_bounds m (fun _ => p₀) (fun _ => hp₀)).1.trans
        (le_csSup hS_bdd ⟨fun _ => p₀, fun _ => hp₀, rfl⟩)
    have hS_pos : 0 < sSup ((E m) '' External.fullShift menu) :=
      (Real.rpow_pos_of_pos (pow_pos hDpos _) _).trans_le hS_ge
    have hS_le : sSup ((E m) '' External.fullShift menu) ≤ (c ^ (L m)) ^ (q - 1) :=
      csSup_le hS_ne (by rintro _ ⟨p, hp, rfl⟩; exact (hE_bounds m p hp).2)
    constructor
    · -- Lower bound: `target ≤ seq m`
      have hlog_le := Real.log_le_log hS_pos hS_le
      rw [Real.log_rpow (pow_pos hc0 _), Real.log_pow] at hlog_le
      have hneg_log : (q - 1) * ((L m : ℝ) * Real.log (1 / c)) ≤
          -Real.log (sSup ((E m) '' External.fullShift menu)) := by
        have hlc : Real.log (1 / c) = -Real.log c := by rw [one_div, Real.log_inv]
        rw [hlc]; linarith
      have hL_gt : (m : ℝ) * Real.log 2 / Real.log (1 / r) < (L m : ℝ) := by
        dsimp only [L]
        push_cast
        exact Nat.lt_floor_add_one _
      have hnum : target * ((m : ℝ) * Real.log 2) ≤
          -Real.log (sSup ((E m) '' External.fullShift menu)) := by
        have h1 : (q - 1) * (((m : ℝ) * Real.log 2 / Real.log (1 / r)) * Real.log (1 / c)) ≤
            (q - 1) * ((L m : ℝ) * Real.log (1 / c)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL_gt.le hlogc.le) hq1.le
        have h2 : target * ((m : ℝ) * Real.log 2) =
            (q - 1) * (((m : ℝ) * Real.log 2 / Real.log (1 / r)) * Real.log (1 / c)) := by
          dsimp only [target]; ring
        linarith
      exact (le_div_iff₀ hden_pos).mpr hnum
    · -- Upper bound: `seq m ≤ upper`
      have hlog_ge := Real.log_le_log (Real.rpow_pos_of_pos (pow_pos hDpos _) _) hS_ge
      rw [Real.log_rpow (pow_pos hDpos _), Real.log_pow] at hlog_ge
      have hneg_le : -Real.log (sSup ((E m) '' External.fullShift menu)) ≤
          (q - 1) * ((L m : ℝ) * Real.log (D.card : ℝ)) := by linarith
      have hL_le : (L m : ℝ) ≤ (m : ℝ) * Real.log 2 / Real.log (1 / r) + 1 := by
        dsimp only [L]
        push_cast
        linarith [Nat.floor_le (div_nonneg (mul_nonneg hm_pos.le hlog2.le) hlogr.le)]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
      have hL_le2 : (L m : ℝ) ≤ ((m : ℝ) * Real.log 2) * (1 / Real.log (1 / r) + 1 / Real.log 2) := by
        have hrw : ((m : ℝ) * Real.log 2) * (1 / Real.log (1 / r) + 1 / Real.log 2) =
            (m : ℝ) * Real.log 2 / Real.log (1 / r) + (m : ℝ) := by
          field_simp [hlog2.ne', hlogr.ne']
        linarith
      have hlogD_nn : 0 ≤ Real.log (D.card : ℝ) := Real.log_nonneg hDge1
      have hnum : -Real.log (sSup ((E m) '' External.fullShift menu)) ≤
          upper * ((m : ℝ) * Real.log 2) := by
        calc
          _ ≤ (q - 1) * ((L m : ℝ) * Real.log (D.card : ℝ)) := hneg_le
          _ ≤ (q - 1) * ((((m : ℝ) * Real.log 2) * (1 / Real.log (1 / r) + 1 / Real.log 2)) *
                Real.log (D.card : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL_le2 hlogD_nn) hq1.le
          _ = upper * ((m : ℝ) * Real.log 2) := by dsimp only [upper]; ring
      exact (div_le_iff₀ hden_pos).mpr hnum
  have hbdd_top : Filter.IsBoundedUnder (· ≤ ·) atTop seq :=
    ⟨upper, eventually_map.mpr (eventually_ge_atTop 1 |>.mono fun m hm => (hseq_bounds m hm).2)⟩
  have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) atTop seq := hbdd_top.isCoboundedUnder_ge
  have hlim_ge : target ≤ liminf seq atTop :=
    le_liminf_of_le hcobdd (eventually_ge_atTop 1 |>.mono fun m hm => (hseq_bounds m hm).1)
  have htarget_gt : q - 1 < target := by
    dsimp only [target]
    rw [lt_div_iff₀ hlogr]
    exact mul_lt_mul_of_pos_left hlog_lt hq1
  change liminf seq atTop ≤ External.worstSpectrum D r q menu at hsu
  linarith

private theorem dyadicEnergy_bounds (D : Finset ℚ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (p : ℕ → PMF D) {q : ℝ} (hq : 1 < q) (m : ℕ) :
    0 < External.dyadicEnergy (External.seriesLaw D r p) q m ∧
      External.dyadicEnergy (External.seriesLaw D r p) q m ≤ 1 := by
  let μ : Measure ℝ := External.seriesLaw D r p
  let prodMeas : Measure (ℕ → D) := Measure.infinitePi fun i => (p i).toMeasure
  have : IsProbabilityMeasure prodMeas := by dsimp only [prodMeas]; infer_instance
  let seriesFn : (ℕ → D) → ℝ := fun d => ∑' i : ℕ, r ^ i * ((d i : ℚ) : ℝ)
  have hmeas_s : Measurable seriesFn := by
    refine Measurable.tsum fun i => measurable_const.mul ?_
    exact (Measurable.of_discrete (f := fun d : D => ((d : ℚ) : ℝ))).comp (measurable_pi_apply i)
  have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hmeas_s.aemeasurable
  let I (k : ℤ) : Set ℝ := Set.Ico ((k : ℝ) / (2 : ℝ) ^ m) (((k : ℝ) + 1) / (2 : ℝ) ^ m)
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos (by norm_num) m
  have hdisj : Pairwise (fun k₁ k₂ : ℤ => Disjoint (I k₁) (I k₂)) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have h1 : (k₁ : ℝ) ≤ x * (2 : ℝ) ^ m ∧ x * (2 : ℝ) ^ m < (k₁ : ℝ) + 1 := by
      rw [← div_le_iff₀ h2m, ← lt_div_iff₀ h2m]; exact hx₁
    have h2 : (k₂ : ℝ) ≤ x * (2 : ℝ) ^ m ∧ x * (2 : ℝ) ^ m < (k₂ : ℝ) + 1 := by
      rw [← div_le_iff₀ h2m, ← lt_div_iff₀ h2m]; exact hx₂
    have hf1 : ⌊x * (2 : ℝ) ^ m⌋ = k₁ := Int.floor_eq_iff.mpr h1
    have hf2 : ⌊x * (2 : ℝ) ^ m⌋ = k₂ := Int.floor_eq_iff.mpr h2
    exact hne (hf1.symm.trans hf2)
  have hcov : (⋃ k : ℤ, I k) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨⌊x * (2 : ℝ) ^ m⌋, ?_, ?_⟩
    · rw [div_le_iff₀ h2m]; exact Int.floor_le _
    · rw [lt_div_iff₀ h2m]; exact Int.lt_floor_add_one _
  have hsum_enn : ∑' k : ℤ, μ (I k) = 1 := by
    rw [← measure_iUnion hdisj (fun _ => measurableSet_Ico), hcov, measure_univ]
  have hsum_real : Summable (fun k : ℤ => (μ (I k)).toReal) ∧ ∑' k : ℤ, (μ (I k)).toReal = 1 := by
    have htsum_ne : (∑' k : ℤ, μ (I k)) ≠ ⊤ := by rw [hsum_enn]; exact ENNReal.one_ne_top
    have hsumm : Summable (fun k : ℤ => (μ (I k)).toReal) :=
      ENNReal.summable_toReal htsum_ne
    refine ⟨hsumm, ?_⟩
    rw [← ENNReal.tsum_toReal_eq (fun k => measure_ne_top μ (I k)), hsum_enn, ENNReal.toReal_one]
  have hle_pt (k : ℤ) : (μ (I k)).toReal ^ q ≤ (μ (I k)).toReal :=
    Real.rpow_le_self_of_le_one ENNReal.toReal_nonneg
      ((ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one) hq.le
  have hsumm_q : Summable (fun k : ℤ => (μ (I k)).toReal ^ q) :=
    Summable.of_nonneg_of_le (fun k => Real.rpow_nonneg ENNReal.toReal_nonneg q) hle_pt hsum_real.1
  constructor
  · have hex : ∃ k : ℤ, 0 < (μ (I k)).toReal := by
      by_contra! h0
      have htsum0 : ∑' k : ℤ, (μ (I k)).toReal = 0 := by
        rw [show (fun k : ℤ => (μ (I k)).toReal) = fun _ => 0 from
          funext fun k => le_antisymm (h0 k) ENNReal.toReal_nonneg, tsum_zero]
      linarith [hsum_real.2]
    obtain ⟨k, hk⟩ := hex
    exact (Real.rpow_pos_of_pos hk q).trans_le
      (hsumm_q.le_tsum k fun j _ => Real.rpow_nonneg ENNReal.toReal_nonneg q)
  · calc
      External.dyadicEnergy μ q m ≤ ∑' k : ℤ, (μ (I k)).toReal :=
        hsumm_q.tsum_le_tsum hle_pt hsum_real.1
      _ = 1 := hsum_real.2

/-- Uniform Frostman / small-ball bound across the entire `fullShift menu` from
`External.ShmerkinUsukiStoppedPathBound` when all menu atoms are at most `c < r`. -/
theorem uniform_smallBall_of_stoppedPath
    (stoppedPath : External.ShmerkinUsukiStoppedPathBound)
    (D : Finset ℚ) {r c : ℝ} (menu : Finset (PMF D))
    (hr0 : 0 < r) (hr1 : r < 1) (hmenu : menu.Nonempty)
    (hsep : External.UniformExponentialSeparation D r (External.fullShift menu))
    (hc0 : 0 < c) (hcr : c < r)
    (hmax : ∀ p ∈ menu, ∀ d : D, (p d).toReal ≤ c)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ External.fullShift menu, ∀ h : ℝ, 0 < h →
      ((External.seriesLaw D r p) (Set.Icc (-h) h)).toReal ≤ C * h ^ α := by
  let q : ℝ := 2 / (1 - α)
  have hq : 1 < q := by
    dsimp only [q]
    rw [one_lt_div (sub_pos.mpr hα.2)]
    linarith [hα.1]
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hqα_lt : q * α < q - 1 := by
    have h1 : q * (1 - α) = 2 := by dsimp only [q]; field_simp [(sub_pos.mpr hα.2).ne']
    linarith
  have hspec : q - 1 ≤ External.worstSpectrum D r q menu :=
    worstSpectrum_ge_of_stoppedPath stoppedPath D menu hr0 hr1 hmenu hsep hc0 hcr hmax hq
  have hlt_spec : q * α < External.worstSpectrum D r q menu := hqα_lt.trans_le hspec
  obtain ⟨p₀, hp₀⟩ := hmenu
  have hfull_ne : (External.fullShift menu).Nonempty := ⟨fun _ => p₀, fun _ => hp₀⟩
  let S_sup (m : ℕ) : ℝ :=
    sSup ((fun p => External.dyadicEnergy (External.seriesLaw D r p) q m) '' External.fullShift menu)
  have hS_bounds (m : ℕ) : 0 < S_sup m ∧ S_sup m ≤ 1 := by
    have hbdd : BddAbove ((fun p => External.dyadicEnergy (External.seriesLaw D r p) q m) ''
        External.fullShift menu) :=
      ⟨1, by rintro _ ⟨p, _, rfl⟩; exact (dyadicEnergy_bounds D hr0 hr1 p hq m).2⟩
    have hpos : 0 < S_sup m :=
      (dyadicEnergy_bounds D hr0 hr1 (fun _ => p₀) hq m).1.trans_le
        (le_csSup hbdd ⟨fun _ => p₀, fun _ => hp₀, rfl⟩)
    have hle1 : S_sup m ≤ 1 :=
      csSup_le (hfull_ne.image _) (by rintro _ ⟨p, _, rfl⟩; exact (dyadicEnergy_bounds D hr0 hr1 p hq m).2)
    exact ⟨hpos, hle1⟩
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hbdd_below : Filter.IsBoundedUnder (· ≥ ·) atTop
      (fun m : ℕ => -Real.log (S_sup m) / ((m : ℝ) * Real.log 2)) := by
    refine ⟨0, eventually_map.mpr (Eventually.of_forall fun m => ?_)⟩
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (hS_bounds m).1.le (hS_bounds m).2))
      (mul_nonneg (Nat.cast_nonneg m) hlog2.le)
  have hev := Filter.eventually_lt_of_lt_liminf hlt_spec hbdd_below
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop 1))
  -- For every `m ≥ M₀`, `S_sup m ≤ ((2 ^ m)⁻¹) ^ (q * α)`.
  have hS_decay (m : ℕ) (hm : M₀ ≤ m) :
      S_sup m ≤ (((2 : ℝ) ^ m)⁻¹) ^ (q * α) := by
    obtain ⟨hspec_m, hm1⟩ := hM₀ m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hden_pos : 0 < (m : ℝ) * Real.log 2 := mul_pos hm_pos hlog2
    have h1 : q * α * ((m : ℝ) * Real.log 2) < -Real.log (S_sup m) :=
      (lt_div_iff₀ hden_pos).mp hspec_m
    rw [← Real.exp_log (hS_bounds m).1,
      Real.rpow_def_of_pos (inv_pos.mpr (pow_pos (by norm_num : (0 : ℝ) < 2) m)),
      Real.log_inv, Real.log_pow]
    exact Real.exp_le_exp.mpr (by linarith)
  -- Local small-ball bound for `0 < h < h₀ := (1 / 2) ^ (M₀ + 1)`.
  let h₀ : ℝ := (1 / 2 : ℝ) ^ (M₀ + 1)
  have hh₀_pos : 0 < h₀ := by dsimp [h₀]; positivity
  let C_loc : ℝ := 2 * (4 : ℝ) ^ α
  have hC_loc_pos : 0 < C_loc := by dsimp [C_loc]; positivity
  have hlocal (p : ℕ → PMF D) (hp : p ∈ External.fullShift menu)
      (h : ℝ) (hh : 0 < h) (hh_lt : h < h₀) :
      ((External.seriesLaw D r p) (Set.Icc (-h) h)).toReal ≤ C_loc * h ^ α := by
    let μ := External.seriesLaw D r p
    let prodMeas : Measure (ℕ → D) := Measure.infinitePi fun i => (p i).toMeasure
    have : IsProbabilityMeasure prodMeas := by dsimp only [prodMeas]; infer_instance
    let seriesFn : (ℕ → D) → ℝ := fun d => ∑' i : ℕ, r ^ i * ((d i : ℚ) : ℝ)
    have hmeas_s : Measurable seriesFn := by
      refine Measurable.tsum fun i => measurable_const.mul ?_
      exact (Measurable.of_discrete (f := fun d : D => ((d : ℚ) : ℝ))).comp (measurable_pi_apply i)
    have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hmeas_s.aemeasurable
    let m : ℕ := ⌊Real.log (1 / (2 * h)) / Real.log 2⌋₊
    have h12h : (2 : ℝ) ^ M₀ < 1 / (2 * h) := by
      have hh' : 2 * h < (1 / 2 : ℝ) ^ M₀ := by
        dsimp only [h₀] at hh_lt
        rw [pow_succ'] at hh_lt
        linarith
      rw [lt_div_iff₀ (by positivity : 0 < 2 * h)]
      have hmul := mul_lt_mul_of_pos_left hh' (pow_pos (by norm_num : (0 : ℝ) < 2) M₀)
      rw [← mul_pow, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_pow] at hmul
      linarith
    have hm_ge : M₀ ≤ m := by
      apply Nat.le_floor
      rw [le_div_iff₀ hlog2]
      have hlog := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) M₀) h12h.le
      rwa [Real.log_pow] at hlog
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos (by norm_num) m
    have hlog_nn : 0 ≤ Real.log (1 / (2 * h)) / Real.log 2 := by
      apply div_nonneg _ hlog2.le
      exact Real.log_nonneg ((one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans h12h.le)
    have h2m_le : 2 * h * (2 : ℝ) ^ m ≤ 1 := by
      have hm_le : (m : ℝ) ≤ Real.log (1 / (2 * h)) / Real.log 2 := Nat.floor_le hlog_nn
      have h1 : (m : ℝ) * Real.log 2 ≤ Real.log (1 / (2 * h)) := (le_div_iff₀ hlog2).mp hm_le
      have hexp := Real.exp_le_exp.mpr h1
      rw [← Real.log_pow, Real.exp_log h2m_pos, Real.exp_log (div_pos one_pos (by positivity))] at hexp
      rwa [le_div_iff₀ (by positivity : 0 < 2 * h), mul_comm] at hexp
    have hinv_lt : ((2 : ℝ) ^ m)⁻¹ < 4 * h := by
      have hm_lt : Real.log (1 / (2 * h)) / Real.log 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have h1 : Real.log (1 / (2 * h)) < ((m + 1 : ℕ) : ℝ) * Real.log 2 := by
        rw [Nat.cast_add, Nat.cast_one]; exact (div_lt_iff₀ hlog2).mp hm_lt
      have hexp := Real.exp_lt_exp.mpr h1
      rw [← Real.log_pow, Real.exp_log (div_pos one_pos (by positivity)),
        Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 2) (m + 1)), pow_succ] at hexp
      rw [div_lt_iff₀ (by positivity : 0 < 2 * h)] at hexp
      rw [inv_lt_iff_one_lt_mul₀ h2m_pos]
      linarith
    -- Cover `Icc (-h) h` by two consecutive dyadic intervals `I k₀` and `I (k₀ + 1)`.
    let I (k : ℤ) : Set ℝ := Set.Ico ((k : ℝ) / (2 : ℝ) ^ m) (((k : ℝ) + 1) / (2 : ℝ) ^ m)
    let k₀ : ℤ := ⌊(-h) * (2 : ℝ) ^ m⌋
    have hsub : Set.Icc (-h) h ⊆ I k₀ ∪ I (k₀ + 1) := by
      intro x hx
      have hlo : (k₀ : ℝ) / (2 : ℝ) ^ m ≤ x := by
        rw [div_le_iff₀ h2m_pos]
        exact (Int.floor_le _).trans (mul_le_mul_of_nonneg_right hx.1 h2m_pos.le)
      have hhi : x < (((k₀ + 1 : ℤ) : ℝ) + 1) / (2 : ℝ) ^ m := by
        rw [lt_div_iff₀ h2m_pos, Int.cast_add, Int.cast_one]
        have hfl := Int.lt_floor_add_one ((-h) * (2 : ℝ) ^ m)
        have hx2 := mul_le_mul_of_nonneg_right hx.2 h2m_pos.le
        change (-h) * (2 : ℝ) ^ m < (k₀ : ℝ) + 1 at hfl
        linarith
      by_cases hmid : x < ((k₀ : ℝ) + 1) / (2 : ℝ) ^ m
      · exact Or.inl ⟨hlo, hmid⟩
      · exact Or.inr ⟨by push Not at hmid; simpa only [Int.cast_add, Int.cast_one] using hmid, hhi⟩
    have hcell_le (k : ℤ) : (μ (I k)).toReal ≤ (((2 : ℝ) ^ m)⁻¹) ^ α := by
      have hbdd : BddAbove ((fun p' => External.dyadicEnergy (External.seriesLaw D r p') q m) ''
          External.fullShift menu) :=
        ⟨1, by rintro _ ⟨p', _, rfl⟩; exact (dyadicEnergy_bounds D hr0 hr1 p' hq m).2⟩
      have hle_sup : External.dyadicEnergy μ q m ≤ S_sup m :=
        le_csSup hbdd ⟨p, hp, rfl⟩
      have hsumm_q : Summable (fun j : ℤ => (μ (I j)).toReal ^ q) := by
        have hdisj : Pairwise (fun k₁ k₂ : ℤ => Disjoint (I k₁) (I k₂)) := by
          intro k₁ k₂ hne; rw [Set.disjoint_left]; intro x hx₁ hx₂
          have h1 : ⌊x * (2 : ℝ) ^ m⌋ = k₁ := Int.floor_eq_iff.mpr
            ⟨(div_le_iff₀ h2m_pos).mp hx₁.1, (lt_div_iff₀ h2m_pos).mp hx₁.2⟩
          have h2 : ⌊x * (2 : ℝ) ^ m⌋ = k₂ := Int.floor_eq_iff.mpr
            ⟨(div_le_iff₀ h2m_pos).mp hx₂.1, (lt_div_iff₀ h2m_pos).mp hx₂.2⟩
          exact hne (h1.symm.trans h2)
        have hcov : (⋃ j : ℤ, I j) = Set.univ := by
          ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
          exact ⟨⌊x * (2 : ℝ) ^ m⌋, (div_le_iff₀ h2m_pos).mpr (Int.floor_le _),
            (lt_div_iff₀ h2m_pos).mpr (Int.lt_floor_add_one _)⟩
        have htsum_ne : (∑' j : ℤ, μ (I j)) ≠ ⊤ := by
          rw [← measure_iUnion hdisj (fun _ => measurableSet_Ico), hcov, measure_univ]
          exact ENNReal.one_ne_top
        exact Summable.of_nonneg_of_le (fun j => Real.rpow_nonneg ENNReal.toReal_nonneg q)
          (fun j => Real.rpow_le_self_of_le_one ENNReal.toReal_nonneg
            ((ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one) hq.le)
          (ENNReal.summable_toReal htsum_ne)
      have hterm_le : (μ (I k)).toReal ^ q ≤ (((2 : ℝ) ^ m)⁻¹) ^ (q * α) :=
        (hsumm_q.le_tsum k fun j _ => Real.rpow_nonneg ENNReal.toReal_nonneg q).trans
          (hle_sup.trans (hS_decay m hm_ge))
      have hrp := Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg q) hterm_le
        (inv_nonneg.mpr hq_pos.le)
      rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_inv_cancel₀ hq_pos.ne', Real.rpow_one,
        ← Real.rpow_mul (inv_nonneg.mpr h2m_pos.le),
        show q * α * q⁻¹ = α by field_simp [hq_pos.ne']] at hrp
      exact hrp
    have hmeas_union : μ (Set.Icc (-h) h) ≤ μ (I k₀) + μ (I (k₀ + 1)) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    have hreal_union : (μ (Set.Icc (-h) h)).toReal ≤ (μ (I k₀)).toReal + (μ (I (k₀ + 1))).toReal := by
      have hfin : μ (I k₀) + μ (I (k₀ + 1)) ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩
      exact (ENNReal.toReal_mono hfin hmeas_union).trans_eq
        (ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _))
    calc
      (μ (Set.Icc (-h) h)).toReal ≤ 2 * (((2 : ℝ) ^ m)⁻¹) ^ α := by
        linarith [hreal_union, hcell_le k₀, hcell_le (k₀ + 1)]
      _ ≤ 2 * (4 * h) ^ α :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (inv_nonneg.mpr h2m_pos.le) hinv_lt.le hα.1.le)
          (by norm_num)
      _ = C_loc * h ^ α := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hh.le]; dsimp only [C_loc]; ring
  -- Extend from `h < h₀` to all `h > 0` uniformly in `p ∈ fullShift menu`.
  let C : ℝ := max C_loc (h₀ ^ (-α))
  have hC_pos : 0 < C := lt_of_lt_of_le hC_loc_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun p hp h hh => ?_⟩
  by_cases hs : h < h₀
  · exact (hlocal p hp h hh hs).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hh.le _))
  · let μ := External.seriesLaw D r p
    let prodMeas : Measure (ℕ → D) := Measure.infinitePi fun i => (p i).toMeasure
    have : IsProbabilityMeasure prodMeas := by dsimp only [prodMeas]; infer_instance
    let seriesFn : (ℕ → D) → ℝ := fun d => ∑' i : ℕ, r ^ i * ((d i : ℚ) : ℝ)
    have hmeas_s : Measurable seriesFn := by
      refine Measurable.tsum fun i => measurable_const.mul ?_
      exact (Measurable.of_discrete (f := fun d : D => ((d : ℚ) : ℝ))).comp (measurable_pi_apply i)
    have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hmeas_s.aemeasurable
    have hm := Real.rpow_le_rpow hh₀_pos.le (le_of_not_gt hs) hα.1.le
    have hprod : 1 ≤ C * h ^ α := by
      have hmul := mul_le_mul (show h₀ ^ (-α) ≤ C from le_max_right _ _) hm
        (Real.rpow_pos_of_pos hh₀_pos α).le hC_pos.le
      rw [← Real.rpow_add hh₀_pos, neg_add_cancel, Real.rpow_zero] at hmul
      exact hmul
    exact ((ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one).trans hprod

/-! ### Part 2: Length-`T` Admissible Block Difference Laws, Equation (61), and `(P′)` -/

namespace System

variable (S : System)

/-- Rational alphabet of single-block masked difference values `d / b^(N-1)`. -/
def blockDiffRatAlphabet (N : ℕ) : Finset ℚ :=
  (intDistDiffAlphabet (S.blockIntAlphabet N)).image (fun d : ℤ => (d : ℚ) / (S.b : ℚ) ^ (N - 1))

private theorem div_b_pow_injective (N : ℕ) :
    Function.Injective (fun d : ℤ => (d : ℚ) / (S.b : ℚ) ^ (N - 1)) := by
  have hb : (S.b : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr ((zero_lt_one.trans S.one_lt_a).trans S.a_lt_b).ne'
  intro d₁ d₂ h
  exact_mod_cast (div_left_inj' (pow_ne_zero _ hb)).mp h

/-- Equivalence between `intDistDiffAlphabet (S.blockIntAlphabet N)` and `S.blockDiffRatAlphabet N`. -/
def blockDiffEquiv (N : ℕ) :
    intDistDiffAlphabet (S.blockIntAlphabet N) ≃ S.blockDiffRatAlphabet N where
  toFun := fun d => ⟨(d.1 : ℚ) / (S.b : ℚ) ^ (N - 1), mem_image_of_mem _ d.2⟩
  invFun := fun q => ⟨(mem_image.mp q.2).choose, (mem_image.mp q.2).choose_spec.1⟩
  left_inv := fun d => Subtype.ext (S.div_b_pow_injective N
    (mem_image.mp (mem_image_of_mem (fun z : ℤ => (z : ℚ) / (S.b : ℚ) ^ (N - 1)) d.2)).choose_spec.2)
  right_inv := fun q => Subtype.ext (mem_image.mp q.2).choose_spec.2

/-- Length-`T` rational block difference sum `∑_{j<T} (r^(N+g))^j z_j`. -/
def tBlockDiffSum (N g T : ℕ) (u : Fin T → S.blockDiffRatAlphabet N) : ℚ :=
  ∑ j : Fin T, (S.rQ ^ (N + g)) ^ j.val * (u j).1

/-- Rational alphabet of length-`T` block difference values. -/
def tBlockDiffAlphabet (N g T : ℕ) : Finset ℚ :=
  univ.image (S.tBlockDiffSum N g T)

private theorem blockSum_ofFn_eq (r : ℚ) {k : ℕ} (f : Fin k → ℚ) :
    blockSum r (List.ofFn f) = ∑ j : Fin k, r ^ j.val * f j := by
  induction k with
  | zero => simp [blockSum]
  | succ k ih =>
    rw [List.ofFn_succ, blockSum, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ', mul_sum, mul_assoc]

/-- Different length-`T` sequences of single-block differences never yield the same `T`-block sum. -/
theorem tBlockDiffSum_injective (hnorm : S.IsNormalized) {N g : ℕ} (hN : 1 ≤ N)
    (hgap : S.normDiffBlockDiameter < (S.b : ℚ) ^ (g + 1)) (T : ℕ) :
    Function.Injective (S.tBlockDiffSum N g T) := by
  intro u v heq
  have ha : S.a ≠ 0 := (zero_lt_one.trans S.one_lt_a).ne'
  let D : Set ℚ := (S.blockDiffRatAlphabet N : Set ℚ)
  have hden : ∀ x ∈ D, ∃ z : ℤ, x = (z : ℚ) / (S.b : ℚ) ^ (N - 1) := by
    intro x hx; obtain ⟨z, _, rfl⟩ := mem_image.mp hx; exact ⟨z, rfl⟩
  have hdiam : ∀ x ∈ D, ∀ y ∈ D,
      |x - y| ≤ (1 - ((S.a : ℚ) / S.b) ^ (N + g)) * S.normDiffBlockDiameter := by
    intro x hx y hy
    obtain ⟨d₁, hd₁, rfl⟩ := mem_image.mp hx
    obtain ⟨d₂, hd₂, rfl⟩ := mem_image.mp hy
    exact S.blockDiff_div_diameter hnorm N g hd₁ hd₂
  let uL : List ℚ := List.ofFn fun j : Fin T => (u j).1
  let vL : List ℚ := List.ofFn fun j : Fin T => (v j).1
  have huL : ∀ x ∈ uL, x ∈ D := by
    intro x hx; rw [List.mem_ofFn] at hx; obtain ⟨j, rfl⟩ := hx; exact (u j).2
  have hvL : ∀ x ∈ vL, x ∈ D := by
    intro x hx; rw [List.mem_ofFn] at hx; obtain ⟨j, rfl⟩ := hx; exact (v j).2
  have hQeq : blockSum (((S.a : ℚ) / S.b) ^ (N + g)) uL =
      blockSum (((S.a : ℚ) / S.b) ^ (N + g)) vL := by
    rw [blockSum_ofFn_eq, blockSum_ofFn_eq]
    exact heq
  have hL := blockSum_injective_of_gap ha S.a_lt_b S.coprime hN D
    S.normDiffBlockDiameter_nonneg hgap hden hdiam (by simp [uL, vL]) huL hvL hQeq
  funext j
  have hj := congrArg (fun L : List ℚ => L[j.val]?) hL
  simp only [uL, vL, List.getElem?_ofFn, j.isLt, ↓reduceDIte, Option.some.injEq] at hj
  exact Subtype.ext hj

/-- Equivalence `(Fin T → S.blockDiffRatAlphabet N) ≃ S.tBlockDiffAlphabet N g T`. -/
def tBlockDiffEquiv (hnorm : S.IsNormalized) {N g : ℕ} (hN : 1 ≤ N)
    (hgap : S.normDiffBlockDiameter < (S.b : ℚ) ^ (g + 1)) (T : ℕ) :
    (Fin T → S.blockDiffRatAlphabet N) ≃ S.tBlockDiffAlphabet N g T where
  toFun := fun u => ⟨S.tBlockDiffSum N g T u, mem_image_of_mem _ (mem_univ u)⟩
  invFun := fun x => (mem_image.mp x.2).choose
  left_inv := fun u =>
    S.tBlockDiffSum_injective hnorm hN hgap T
      (mem_image.mp (mem_image_of_mem (S.tBlockDiffSum N g T) (mem_univ u))).choose_spec.2
  right_inv := fun x => Subtype.ext (mem_image.mp x.2).choose_spec.2

/-- Single-block masked difference mass on `S.blockDiffRatAlphabet N` for environment `b'`. -/
def blockDiffMass (N : ℕ) (hN : 3 ≤ N) (c₀ ε₀ : ℝ) (b' : Bool)
    (q : S.blockDiffRatAlphabet N) : ℝ :=
  intDistMaskedDiffMass (S.blockIntAlphabet N) (S.condBlockMass N hN c₀ b') ε₀
    ((S.blockDiffEquiv N).symm q).1

theorem blockDiffMass_nonneg (N : ℕ) (hN : 3 ≤ N) (c₀ : ℝ)
    (hp0 : 0 < S.exceptionProb c₀ (N - 2)) (hp1 : S.exceptionProb c₀ (N - 2) < 1)
    {ε₀ : ℝ} (hε : ε₀ ∈ Set.Icc (0 : ℝ) 1) (b' : Bool) (q : S.blockDiffRatAlphabet N) :
    0 ≤ S.blockDiffMass N hN c₀ ε₀ b' q :=
  intDistMaskedDiffMass_nonneg
    (fun v _ => S.condBlockMass_nonneg N hN c₀ hp0 hp1 b' v) hε _

theorem sum_blockDiffMass (N : ℕ) (hN : 3 ≤ N) (c₀ : ℝ)
    (hp0 : 0 < S.exceptionProb c₀ (N - 2)) (hp1 : S.exceptionProb c₀ (N - 2) < 1)
    (ε₀ : ℝ) (b' : Bool) :
    ∑ q : S.blockDiffRatAlphabet N, S.blockDiffMass N hN c₀ ε₀ b' q = 1 := by
  unfold blockDiffMass
  rw [Equiv.sum_comp (S.blockDiffEquiv N).symm
    (fun d : intDistDiffAlphabet (S.blockIntAlphabet N) =>
      intDistMaskedDiffMass (S.blockIntAlphabet N) (S.condBlockMass N hN c₀ b') ε₀ d.1),
    Finset.sum_coe_sort (intDistDiffAlphabet (S.blockIntAlphabet N))
      (intDistMaskedDiffMass (S.blockIntAlphabet N) (S.condBlockMass N hN c₀ b') ε₀)]
  exact sum_intDistMaskedDiffMass (S.sum_condBlockMass N hN c₀ hp0 hp1 b') ε₀

/-- Length-`T` block difference distribution `Δ_v^(T)` as a `PMF` on `S.tBlockDiffAlphabet N g T`. -/
def tBlockDiffPMF (hnorm : S.IsNormalized) {N g : ℕ} (hN : 3 ≤ N)
    (hgap : S.normDiffBlockDiameter < (S.b : ℚ) ^ (g + 1))
    {c₀ ε₀ : ℝ} (hp0 : 0 < S.exceptionProb c₀ (N - 2)) (hp1 : S.exceptionProb c₀ (N - 2) < 1)
    (hε : ε₀ ∈ Set.Icc (0 : ℝ) 1) {T : ℕ} (v : Fin T → Bool) :
    PMF (S.tBlockDiffAlphabet N g T) :=
  PMF.ofFintype
    (fun x : S.tBlockDiffAlphabet N g T =>
      ENNReal.ofReal (∏ j : Fin T,
        S.blockDiffMass N hN c₀ ε₀ (v j) ((S.tBlockDiffEquiv hnorm (by omega) hgap T).symm x j)))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ =>
        prod_nonneg fun j _ => S.blockDiffMass_nonneg N hN c₀ hp0 hp1 hε (v j) _)]
      have hsum : (∑ x : S.tBlockDiffAlphabet N g T,
          ∏ j : Fin T,
            S.blockDiffMass N hN c₀ ε₀ (v j)
              ((S.tBlockDiffEquiv hnorm (by omega) hgap T).symm x j)) = 1 := by
        rw [Equiv.sum_comp (S.tBlockDiffEquiv hnorm (by omega) hgap T).symm
          (fun u : Fin T → S.blockDiffRatAlphabet N =>
            ∏ j : Fin T, S.blockDiffMass N hN c₀ ε₀ (v j) (u j)),
          ← Fintype.prod_sum (fun (j : Fin T) (q : S.blockDiffRatAlphabet N) =>
            S.blockDiffMass N hN c₀ ε₀ (v j) q)]
        exact prod_eq_one fun j _ => S.sum_blockDiffMass N hN c₀ hp0 hp1 ε₀ (v j)
      rw [hsum, ENNReal.ofReal_one])

theorem tBlockDiffPMF_toReal (hnorm : S.IsNormalized) {N g : ℕ} (hN : 3 ≤ N)
    (hgap : S.normDiffBlockDiameter < (S.b : ℚ) ^ (g + 1))
    {c₀ ε₀ : ℝ} (hp0 : 0 < S.exceptionProb c₀ (N - 2)) (hp1 : S.exceptionProb c₀ (N - 2) < 1)
    (hε : ε₀ ∈ Set.Icc (0 : ℝ) 1) {T : ℕ} (v : Fin T → Bool)
    (x : S.tBlockDiffAlphabet N g T) :
    (S.tBlockDiffPMF hnorm hN hgap hp0 hp1 hε v x).toReal =
      ∏ j : Fin T,
        S.blockDiffMass N hN c₀ ε₀ (v j)
          ((S.tBlockDiffEquiv hnorm (by omega) hgap T).symm x j) := by
  unfold tBlockDiffPMF
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal
    (prod_nonneg fun j _ => S.blockDiffMass_nonneg N hN c₀ hp0 hp1 hε (v j) _)]

/-- Admissible length-`T` environment words (at most `θ T` exceptional positions). -/
def admissibleWords (T : ℕ) (θ : ℝ) : Finset (Fin T → Bool) :=
  univ.filter fun v : Fin T → Bool => ((univ.filter fun j : Fin T => v j = true).card : ℝ) ≤ θ * (T : ℝ)

theorem allFalse_mem_admissibleWords (T : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    (fun _ : Fin T => false) ∈ admissibleWords T θ := by
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  simp only [Bool.false_eq_true, filter_false, card_empty, Nat.cast_zero]
  exact mul_nonneg hθ (Nat.cast_nonneg T)

/-- **Equation (61)**: Uniform maximum atom bound for admissible length-`T` block difference laws. -/
theorem tBlockDiffPMF_le_eq61 (hnorm : S.IsNormalized) {N g : ℕ} (hN : 3 ≤ N)
    (hgap : S.normDiffBlockDiameter < (S.b : ℚ) ^ (g + 1))
    {κ θ ε₀ : ℝ} (hκ : 0 < κ)
    (hp0 : 0 < S.exceptionProb (S.chi + 3 * κ) (N - 2))
    (hp1 : S.exceptionProb (S.chi + 3 * κ) (N - 2) < 1)
    (hε : ε₀ ∈ Set.Icc (0 : ℝ) 1)
    (h60 : ∀ d : ℤ,
      intDistMaskedDiffMass (S.blockIntAlphabet N)
        (S.condBlockMass N hN (S.chi + 3 * κ) false) ε₀ d ≤
        Real.exp (-(S.chi + κ) * ((N + g : ℕ) : ℝ)))
    {T : ℕ} {v : Fin T → Bool} (hv : v ∈ admissibleWords T θ)
    (x : S.tBlockDiffAlphabet N g T) :
    (S.tBlockDiffPMF hnorm hN hgap hp0 hp1 hε v x).toReal ≤
      Real.exp (-(1 - θ) * (S.chi + κ) * ((N + g : ℕ) : ℝ) * (T : ℝ)) := by
  rw [S.tBlockDiffPMF_toReal]
  let c₁ : ℝ := Real.exp (-(S.chi + κ) * ((N + g : ℕ) : ℝ))
  have hc₁_pos : 0 < c₁ := Real.exp_pos _
  have hc₁_le1 : c₁ ≤ 1 := by
    dsimp only [c₁]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (add_nonneg S.chi_pos.le hκ.le)) (Nat.cast_nonneg _))
  have hle_one (b' : Bool) (q : S.blockDiffRatAlphabet N) :
      S.blockDiffMass N hN (S.chi + 3 * κ) ε₀ b' q ≤ 1 := by
    rw [← S.sum_blockDiffMass N hN (S.chi + 3 * κ) hp0 hp1 ε₀ b']
    exact single_le_sum (fun q' _ => S.blockDiffMass_nonneg N hN _ hp0 hp1 hε b' q') (mem_univ q)
  have hprod_le :
      (∏ j : Fin T,
        S.blockDiffMass N hN (S.chi + 3 * κ) ε₀ (v j)
          ((S.tBlockDiffEquiv hnorm (by omega) hgap T).symm x j)) ≤
      c₁ ^ (univ.filter fun j : Fin T => v j = false).card := by
    calc
      _ ≤ ∏ j : Fin T, (if v j = false then c₁ else 1) := by
            refine prod_le_prod (fun j _ => S.blockDiffMass_nonneg N hN _ hp0 hp1 hε (v j) _) fun j _ => ?_
            cases h : v j
            · rw [if_pos rfl]; exact h60 _
            · rw [if_neg Bool.false_ne_true.symm]; exact hle_one true _
      _ = c₁ ^ (univ.filter fun j : Fin T => v j = false).card := by
            rw [prod_ite, prod_const, prod_const_one, mul_one]
  have hcard_add : (univ.filter fun j : Fin T => v j = false).card +
      (univ.filter fun j : Fin T => v j = true).card = T := by
    have hdisj : Disjoint (univ.filter fun j : Fin T => v j = false)
        (univ.filter fun j : Fin T => v j = true) :=
      disjoint_filter.mpr fun j _ hf ht => Bool.false_ne_true (hf.symm.trans ht)
    have hunion : (univ.filter fun j : Fin T => v j = false) ∪
        (univ.filter fun j : Fin T => v j = true) = univ := by
      ext j; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
      cases v j <;> simp
    rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
  have hfalse_ge : (1 - θ) * (T : ℝ) ≤ ((univ.filter fun j : Fin T => v j = false).card : ℝ) := by
    have htrue_le : ((univ.filter fun j : Fin T => v j = true).card : ℝ) ≤ θ * (T : ℝ) :=
      (mem_filter.mp hv).2
    have haddR : ((univ.filter fun j : Fin T => v j = false).card : ℝ) +
        ((univ.filter fun j : Fin T => v j = true).card : ℝ) = (T : ℝ) := by
      exact_mod_cast hcard_add
    linarith
  refine hprod_le.trans ?_
  dsimp only [c₁]
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hrate_nn : 0 ≤ (S.chi + κ) * ((N + g : ℕ) : ℝ) :=
    mul_nonneg (add_nonneg S.chi_pos.le hκ.le) (Nat.cast_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hfalse_ge hrate_nn
  linarith

/-- Uniform exponential separation on `fullShift menu` for the length-`T` block difference menu. -/
theorem tBlockDiff_uniformExponentialSeparation (hnorm : S.IsNormalized)
    {N g T : ℕ} (hN : 1 ≤ N) (hT : 0 < T)
    (hgap : S.normDiffBlockDiameter < (S.b : ℚ) ^ (g + 1))
    (menu : Finset (PMF (S.tBlockDiffAlphabet N g T))) :
    External.UniformExponentialSeparation (S.tBlockDiffAlphabet N g T)
      ((S.r ^ (N + g)) ^ T) (External.fullShift menu) := by
  have ha : S.a ≠ 0 := (zero_lt_one.trans S.one_lt_a).ne'
  have hb_pos : 0 < S.b := (zero_lt_one.trans S.one_lt_a).trans S.a_lt_b
  let c : ℝ := 1 / (S.b : ℝ) ^ ((N + g) * T)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_lt : c < 1 := by
    dsimp [c]
    rw [div_lt_one (pow_pos (Nat.cast_pos.mpr hb_pos) _)]
    have h1 : (1 : ℝ) < (S.b : ℝ) := by exact_mod_cast (show 1 < S.b by have := S.one_lt_a; have := S.a_lt_b; omega)
    exact one_lt_pow₀ h1 (by positivity)
  let eqT := S.tBlockDiffEquiv hnorm hN hgap T
  let D : Set ℚ := (S.blockDiffRatAlphabet N : Set ℚ)
  have hden : ∀ x ∈ D, ∃ z : ℤ, x = (z : ℚ) / (S.b : ℚ) ^ (N - 1) := by
    intro x hx; obtain ⟨z, _, rfl⟩ := mem_image.mp hx; exact ⟨z, rfl⟩
  have hdiam : ∀ x ∈ D, ∀ y ∈ D,
      |x - y| ≤ (1 - ((S.a : ℚ) / S.b) ^ (N + g)) * S.normDiffBlockDiameter := by
    intro x hx y hy
    obtain ⟨d₁, hd₁, rfl⟩ := mem_image.mp hx
    obtain ⟨d₂, hd₂, rfl⟩ := mem_image.mp hy
    exact S.blockDiff_div_diameter hnorm N g hd₁ hd₂
  refine ⟨c, hc_pos, hc_lt, Frequently.of_forall fun l _ _ u v _ _ hne => ?_⟩
  let flatten (w : Fin l → S.tBlockDiffAlphabet N g T) : Fin (l * T) → ℚ :=
    fun idx => (eqT.symm (w ⟨idx.val / T, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (mul_comm l T))⟩)
      ⟨idx.val % T, Nat.mod_lt _ hT⟩).1
  let uL : List ℚ := List.ofFn (flatten u)
  let vL : List ℚ := List.ofFn (flatten v)
  have huL : ∀ x ∈ uL, x ∈ D := by
    intro x hx; rw [List.mem_ofFn] at hx; obtain ⟨idx, rfl⟩ := hx; exact (eqT.symm _ _).2
  have hvL : ∀ x ∈ vL, x ∈ D := by
    intro x hx; rw [List.mem_ofFn] at hx; obtain ⟨idx, rfl⟩ := hx; exact (eqT.symm _ _).2
  have hneL : uL ≠ vL := by
    intro heq
    apply hne
    funext m
    apply eqT.symm.injective
    funext j
    have hlt : m.val * T + j.val < l * T :=
      (Nat.add_lt_add_left j.isLt _).trans_le (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ m.isLt)
    have hget := congrArg (fun L : List ℚ => L[m.val * T + j.val]?) heq
    simp only [uL, vL, List.getElem?_ofFn, hlt, ↓reduceDIte, Option.some.injEq, flatten] at hget
    have hdiv : (m.val * T + j.val) / T = m.val := by
      rw [mul_comm m.val T, Nat.mul_add_div hT, Nat.div_eq_of_lt j.isLt, add_zero]
    have hmod : (m.val * T + j.val) % T = j.val := by
      rw [mul_comm m.val T, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    have hm_eq : (⟨(m.val * T + j.val) / T, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hlt (mul_comm l T))⟩ : Fin l) = m :=
      Fin.ext hdiv
    have hj_eq : (⟨(m.val * T + j.val) % T, Nat.mod_lt _ hT⟩ : Fin T) = j := Fin.ext hmod
    rw [hm_eq, hj_eq] at hget
    exact Subtype.ext hget
  have hsepQ := blockSum_exponential_separation ha S.a_lt_b S.coprime hN D
    S.normDiffBlockDiameter_nonneg hgap hden hdiam (by simp [uL, vL]) huL hvL hneL
  have hsum_flat (w : Fin l → S.tBlockDiffAlphabet N g T) :
      blockSum (((S.a : ℚ) / S.b) ^ (N + g)) (List.ofFn (flatten w)) =
        ∑ m : Fin l, ((((S.a : ℚ) / S.b) ^ (N + g)) ^ T) ^ m.val * (w m).1 := by
    rw [blockSum_ofFn_eq]
    let eIdx : (Fin l × Fin T) ≃ Fin (l * T) :=
      { toFun := fun p => ⟨p.1.val * T + p.2.val,
          (Nat.add_lt_add_left p.2.isLt _).trans_le (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ p.1.isLt)⟩
        invFun := fun idx => (⟨idx.val / T, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (mul_comm l T))⟩,
          ⟨idx.val % T, Nat.mod_lt _ hT⟩)
        left_inv := fun ⟨m, j⟩ => Prod.ext
          (Fin.ext (by dsimp only; rw [mul_comm m.val T, Nat.mul_add_div hT, Nat.div_eq_of_lt j.isLt, add_zero]))
          (Fin.ext (by dsimp only; rw [mul_comm m.val T, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]))
        right_inv := fun idx => Fin.ext (by
          dsimp only; rw [mul_comm, Nat.div_add_mod]) }
    rw [← Equiv.sum_comp eIdx, Fintype.sum_prod_type]
    refine sum_congr rfl fun m _ => ?_
    have hwm : (w m).1 = S.tBlockDiffSum N g T (eqT.symm (w m)) :=
      congrArg Subtype.val (eqT.apply_symm_apply (w m)).symm
    rw [hwm, tBlockDiffSum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have hlt : m.val * T + j.val < l * T :=
      (Nat.add_lt_add_left j.isLt _).trans_le (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ m.isLt)
    have hdiv : (m.val * T + j.val) / T = m.val := by
      rw [mul_comm m.val T, Nat.mul_add_div hT, Nat.div_eq_of_lt j.isLt, add_zero]
    have hmod : (m.val * T + j.val) % T = j.val := by
      rw [mul_comm m.val T, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    have hm_eq : (⟨(m.val * T + j.val) / T, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hlt (mul_comm l T))⟩ : Fin l) = m :=
      Fin.ext hdiv
    have hj_eq : (⟨(m.val * T + j.val) % T, Nat.mod_lt _ hT⟩ : Fin T) = j := Fin.ext hmod
    dsimp only [eIdx, flatten, Equiv.coe_fn_mk]
    rw [hm_eq, hj_eq, pow_add, mul_comm m.val T, pow_mul, mul_assoc]
    rfl
  have hcast := Rat.cast_le (K := ℝ).mpr hsepQ
  have hlhs : ((1 / (S.b : ℚ) ^ ((N + g) * uL.length) : ℚ) : ℝ) = c ^ l := by
    have hul : uL.length = l * T := by simp [uL]
    rw [hul]; dsimp [c]; push_cast
    rw [one_div_pow, ← pow_mul, mul_assoc, mul_comm T l]
  have hrhs_w (w : Fin l → S.tBlockDiffAlphabet N g T) :
      ((blockSum (((S.a : ℚ) / S.b) ^ (N + g)) (List.ofFn (flatten w)) : ℚ) : ℝ) =
        ∑ m : Fin l, ((S.r ^ (N + g)) ^ T) ^ m.val * ((w m : ℚ) : ℝ) := by
    rw [hsum_flat w, Rat.cast_sum]
    refine sum_congr rfl fun m _ => ?_
    push_cast; rfl
  rw [hlhs, Rat.cast_abs, Rat.cast_sub, hrhs_w u, hrhs_w v] at hcast
  exact hcast

/-- **Proof of `TwoPotentialGrowth` `(P′)` (Section 15.3)**:
From `External.ShmerkinUsukiStoppedPathBound` and Equation (60), proves `(P′)` for the
block expansion ratio `β = (b / a)^(N + g)` and the two conditional block potentials `G`. -/
theorem twoPotentialGrowth_of_stoppedPath (hnorm : S.IsNormalized)
    (stoppedPath : External.ShmerkinUsukiStoppedPathBound)
    {κ θ ε₀ : ℝ} {N g : ℕ} (hκ : 0 < κ) (hθ : 0 < θ)
    (hθ_margin : S.chi < (1 - θ) * (S.chi + κ))
    (hN : 3 ≤ N) (hgap : S.normDiffBlockDiameter < (S.b : ℚ) ^ (g + 1))
    (hp0 : 0 < S.exceptionProb (S.chi + 3 * κ) (N - 2))
    (hp1 : S.exceptionProb (S.chi + 3 * κ) (N - 2) < 1)
    (hε : ε₀ ∈ Set.Ioo (0 : ℝ) 1)
    (h60 : ∀ d : ℤ,
      intDistMaskedDiffMass (S.blockIntAlphabet N)
        (S.condBlockMass N hN (S.chi + 3 * κ) false) ε₀ d ≤
        Real.exp (-(S.chi + κ) * ((N + g : ℕ) : ℝ))) :
    TwoPotentialGrowth (((S.b ^ (N + g) : ℕ) : ℝ) / ((S.a ^ (N + g) : ℕ) : ℝ)) θ
      (fun b' => intDistPotential (S.blockIntAlphabet N)
        (S.condBlockMass N hN (S.chi + 3 * κ) b') ε₀) := by
  let c₀ : ℝ := S.chi + 3 * κ
  let G : Bool → ℝ → ℝ := fun b' =>
    intDistPotential (S.blockIntAlphabet N) (S.condBlockMass N hN c₀ b') ε₀
  let R : ℝ := S.r ^ (N + g)
  let β : ℝ := ((S.b ^ (N + g) : ℕ) : ℝ) / ((S.a ^ (N + g) : ℕ) : ℝ)
  have ha_pos : (0 : ℝ) < S.a := Nat.cast_pos.mpr (zero_lt_one.trans S.one_lt_a)
  have hb_pos : (0 : ℝ) < S.b := Nat.cast_pos.mpr ((zero_lt_one.trans S.one_lt_a).trans S.a_lt_b)
  have hNg_pos : 0 < N + g := by omega
  have hR_pos : 0 < R := pow_pos S.r_pos _
  have hR_lt1 : R < 1 := pow_lt_one₀ S.r_pos.le S.r_lt_one hNg_pos.ne'
  have hβ_gt1 : 1 < β := by
    dsimp only [β]
    rw [one_lt_div (Nat.cast_pos.mpr (pow_pos (zero_lt_one.trans S.one_lt_a) _))]
    exact_mod_cast Nat.pow_lt_pow_left S.a_lt_b hNg_pos.ne'
  have hβ_pos : 0 < β := zero_lt_one.trans hβ_gt1
  have hRβ : R * β = 1 := by
    dsimp only [R, β, System.r]
    push_cast
    rw [div_pow, div_mul_div_comm, mul_comm ((S.a : ℝ) ^ (N + g)),
      div_self (mul_pos (pow_pos hb_pos _) (pow_pos ha_pos _)).ne']
  have hG_cont (b' : Bool) : Continuous (G b') := by
    have hpot := intDistPotential_potential
      (fun v _ => S.condBlockMass_nonneg N hN c₀ hp0 hp1 b' v)
      (S.sum_condBlockMass N hN c₀ hp0 hp1 b')
      (S.condBlockMass_diff_gcd_eq_one hnorm N hN c₀ hp0 hp1 b')
      hε
    exact hpot.smooth.continuous
  have hε' : ε₀ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hε
  -- Begin proving `TwoPotentialGrowth β θ G`.
  intro T hT ε hε_pos
  let lam : ℝ := R ^ T
  have hlam_pos : 0 < lam := pow_pos hR_pos T
  have hlam_lt1 : lam < 1 := pow_lt_one₀ hR_pos.le hR_lt1 hT.ne'
  let D_T := S.tBlockDiffAlphabet N g T
  let Δ_T (v : Fin T → Bool) : PMF D_T := S.tBlockDiffPMF hnorm hN hgap hp0 hp1 hε' v
  let menu : Finset (PMF D_T) := (admissibleWords T θ).image Δ_T
  have hmenu_ne : menu.Nonempty :=
    ⟨Δ_T (fun _ => false), mem_image_of_mem Δ_T (allFalse_mem_admissibleWords T hθ.le)⟩
  have hsep : External.UniformExponentialSeparation D_T lam (External.fullShift menu) :=
    S.tBlockDiff_uniformExponentialSeparation hnorm (by omega) hT hgap menu
  let c_T : ℝ := Real.exp (-(1 - θ) * (S.chi + κ) * ((N + g : ℕ) : ℝ) * (T : ℝ))
  have hcT_pos : 0 < c_T := Real.exp_pos _
  have hcT_lt : c_T < lam := by
    have hlam_eq : lam = Real.exp (-S.chi * ((N + g : ℕ) : ℝ) * (T : ℝ)) := by
      dsimp only [lam, R]
      rw [← pow_mul, ← Real.exp_log (pow_pos S.r_pos _), Real.log_pow]
      congr 1
      have hlogr : Real.log S.r = -S.chi := by rw [S.chi_eq_neg_log_r, neg_neg]
      rw [hlogr, Nat.cast_mul]; ring
    rw [hlam_eq]
    apply Real.exp_lt_exp.mpr
    have hNgT : (0 : ℝ) < ((N + g : ℕ) : ℝ) * (T : ℝ) := by positivity
    nlinarith
  have hmax_menu : ∀ p ∈ menu, ∀ x : D_T, (p x).toReal ≤ c_T := by
    intro p hp x
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hp
    exact S.tBlockDiffPMF_le_eq61 hnorm hN hgap hκ hp0 hp1 hε' h60 hv x
  -- Choose Gaussian exponent `α ∈ (0, 1)` from `ε`.
  have hlogβ : 0 < Real.log β := Real.log_pos hβ_gt1
  let θ_g : ℝ := ε / (2 * Real.log β)
  have hθ_g : 0 < θ_g := by dsimp [θ_g]; positivity
  let α : ℝ := 1 - min θ_g (1 / 2)
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor
    · dsimp [α]; linarith [min_le_right θ_g (1 / 2 : ℝ)]
    · dsimp [α]; linarith [lt_min hθ_g (by norm_num : (0 : ℝ) < 1 / 2)]
  -- Uniform small-ball bound across `fullShift menu` from Shmerkin–Usuki!
  obtain ⟨C_sb, hC_sb, hsb⟩ :=
    uniform_smallBall_of_stoppedPath stoppedPath D_T menu hlam_pos hlam_lt1 hmenu_ne hsep
      hcT_pos hcT_lt hmax_menu hα
  obtain ⟨K_g, hK_g, hgauss⟩ := gaussian_moment_le_of_smallBall hα.2.le
  -- Uniform coupling and Gaussian constants independent of `k` and `w`.
  let M_D : ℝ := ∑ x ∈ D_T, |(x : ℝ)|
  have hM_D_nn : 0 ≤ M_D := sum_nonneg fun _ _ => abs_nonneg _
  let M_tail : ℝ := M_D / (1 - lam)
  have hM_tail_nn : 0 ≤ M_tail := div_nonneg hM_D_nn (sub_nonneg.mpr hlam_lt1.le)
  let scale0 : ℝ := 2 * Real.pi * (S.b : ℝ) ^ (N - 1)
  have hscale0_pos : 0 < scale0 := by dsimp [scale0]; positivity
  let L_const : ℝ := (scale0 / β) * M_tail
  have hL_const_nn : 0 ≤ L_const := mul_nonneg (div_nonneg hscale0_pos.le hβ_pos.le) hM_tail_nn
  let B_sb : ℝ := (C_sb * (1 + L_const) ^ α) * (β / scale0) ^ α
  have hB_sb_pos : 0 < B_sb := by
    dsimp [B_sb]
    exact mul_pos (mul_pos hC_sb (Real.rpow_pos_of_pos (by linarith) α))
      (Real.rpow_pos_of_pos (div_pos hβ_pos hscale0_pos) α)
  let D_g : ℝ := Real.exp 4 * ‖(Real.pi : ℂ) ^ (1 / 2 : ℂ)‖
  have hD_g_nn : 0 ≤ D_g := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  let K_tot : ℝ := 1 + D_g * (B_sb * K_g)
  have hK_tot_pos : 0 < K_tot := by
    have : 0 ≤ D_g * (B_sb * K_g) := mul_nonneg hD_g_nn (mul_nonneg hB_sb_pos.le hK_g)
    dsimp [K_tot]; linarith
  let k₀ : ℕ := max 1 ⌈Real.log K_tot / (ε / 2)⌉₊
  refine ⟨k₀, fun k hk w hw v => ?_⟩
  have hk1 : 1 ≤ k := (le_max_left _ _).trans hk
  have hkT_pos : 0 < k * T := Nat.mul_pos (by omega) hT
  -- Reverse `w` and verify every length-`T` block of `w_rev` is admissible.
  let w_rev : Fin (k * T) → Bool := fun idx => w (Fin.rev idx)
  let blk (j : Fin k) : Fin T → Bool := fun i =>
    w_rev ⟨j.val * T + i.val,
      (Nat.add_lt_add_left i.isLt _).trans_le (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ j.isLt)⟩
  have hblk_adm (j : Fin k) : blk j ∈ admissibleWords T θ := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hcard_eq : (univ.filter fun i : Fin T => blk j i = true).card =
        ∑ i : Fin T, if w ⟨(Fin.rev j).val * T + i.val,
          (Nat.add_lt_add_left i.isLt _).trans_le
            (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (Fin.rev j).isLt)⟩ then 1 else 0 := by
      rw [card_filter, ← Equiv.sum_comp (Fin.revPerm (n := T))]
      refine sum_congr rfl fun i _ => ?_
      have hidx : (Fin.rev ⟨j.val * T + (Fin.rev i).val,
          (Nat.add_lt_add_left (Fin.rev i).isLt _).trans_le
            (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ j.isLt)⟩ : Fin (k * T)) =
          ⟨(Fin.rev j).val * T + i.val,
            (Nat.add_lt_add_left i.isLt _).trans_le
              (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (Fin.rev j).isLt)⟩ := by
        apply Fin.ext
        simp only [Fin.val_rev]
        have hj : j.val + 1 ≤ k := j.isLt
        have hi : i.val + 1 ≤ T := i.isLt
        have hmul : (k - (j.val + 1)) * T = k * T - (j.val + 1) * T := Nat.sub_mul k (j.val + 1) T
        have hsucc : (j.val + 1) * T = j.val * T + T := Nat.succ_mul j.val T
        have hle_kT : (j.val + 1) * T ≤ k * T := Nat.mul_le_mul_right T hj
        omega
      change (if w (Fin.rev ⟨j.val * T + (Fin.rev i).val, _⟩) = true then 1 else 0) = _
      rw [hidx]
    rw [hcard_eq]
    exact hw (Fin.rev j)
  -- Infinite sequence `p_seq ∈ fullShift menu` extending `(blk 0, ..., blk (k-1))`.
  let p_seq : ℕ → PMF D_T := fun m =>
    if hm : m < k then Δ_T (blk ⟨m, hm⟩) else Δ_T (fun _ => false)
  have hp_seq_mem : p_seq ∈ External.fullShift menu := by
    intro m
    dsimp only [p_seq]
    split_ifs with hm
    · exact mem_image_of_mem Δ_T (hblk_adm ⟨m, hm⟩)
    · exact mem_image_of_mem Δ_T (allFalse_mem_admissibleWords T hθ.le)
  -- Couple infinite series `X` and `k`-step partial sum `W_k` under `μ_seq`.
  let μ_seq : Measure (ℕ → D_T) := Measure.infinitePi fun m => (p_seq m).toMeasure
  have : IsProbabilityMeasure μ_seq := by dsimp only [μ_seq]; infer_instance
  let X (d : ℕ → D_T) : ℝ := ∑' m : ℕ, lam ^ m * ((d m : ℚ) : ℝ)
  let W_k (d : ℕ → D_T) : ℝ := ∑ m : Fin k, lam ^ m.val * ((d m.val : ℚ) : ℝ)
  have hX_summ (d : ℕ → D_T) : Summable (fun m : ℕ => lam ^ m * ((d m : ℚ) : ℝ)) := by
    have hg := (summable_geometric_of_lt_one hlam_pos.le hlam_lt1).mul_right M_D
    refine Summable.of_norm_bounded hg fun m => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hlam_pos.le _)]
    exact mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun x : ℚ => |(x : ℝ)|) (fun _ _ => abs_nonneg _) (d m).2)
      (pow_nonneg hlam_pos.le _)
  have hX_meas : Measurable X := by
    refine Measurable.tsum fun m => measurable_const.mul ?_
    exact (Measurable.of_discrete (f := fun x : D_T => ((x : ℚ) : ℝ))).comp (measurable_pi_apply m)
  have htail (d : ℕ → D_T) : |X d - W_k d| ≤ M_tail * lam ^ k := by
    have hsplit := (hX_summ d).sum_add_tsum_nat_add k
    have hWk : ∑ m ∈ range k, lam ^ m * ((d m : ℚ) : ℝ) = W_k d :=
      (Fin.sum_univ_eq_sum_range (fun m : ℕ => lam ^ m * ((d m : ℚ) : ℝ)) k).symm
    have hdiff : X d - W_k d = ∑' m : ℕ, lam ^ (m + k) * ((d (m + k) : ℚ) : ℝ) := by
      dsimp only [X]; linarith
    rw [hdiff]
    have hsn : Summable (fun m : ℕ => ‖lam ^ (m + k) * ((d (m + k) : ℚ) : ℝ)‖) :=
      ((hX_summ d).comp_injective (fun _ _ h => Nat.add_right_cancel h)).norm
    have hgm : Summable (fun m : ℕ => (lam ^ k * M_D) * lam ^ m) :=
      (summable_geometric_of_lt_one hlam_pos.le hlam_lt1).mul_left _
    calc
      |∑' m : ℕ, lam ^ (m + k) * ((d (m + k) : ℚ) : ℝ)|
          = ‖∑' m : ℕ, lam ^ (m + k) * ((d (m + k) : ℚ) : ℝ)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' m : ℕ, ‖lam ^ (m + k) * ((d (m + k) : ℚ) : ℝ)‖ := norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' m : ℕ, (lam ^ k * M_D) * lam ^ m := by
            refine Summable.tsum_le_tsum (fun m => ?_) hsn hgm
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hlam_pos.le _), pow_add]
            have hle := single_le_sum (f := fun x : ℚ => |(x : ℝ)|) (fun _ _ => abs_nonneg _) (d (m + k)).2
            have hmul := mul_le_mul_of_nonneg_left hle (pow_nonneg hlam_pos.le (m + k))
            rw [pow_add] at hmul
            nlinarith [hmul, show lam ^ m * lam ^ k * M_D = (lam ^ k * M_D) * lam ^ m by ring]
      _ = (lam ^ k * M_D) * (1 - lam)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one hlam_pos.le hlam_lt1]
      _ = M_tail * lam ^ k := by dsimp only [M_tail]; rw [div_eq_mul_inv]; ring
  -- Frequency scaling `R_freq = 2π b^(N-1) β^(kT - 1)`.
  let R_freq : ℝ := scale0 * β ^ (k * T - 1)
  have hR_freq_pos : 0 < R_freq := by dsimp [R_freq]; positivity
  have hR_freq_eq : R_freq = (scale0 / β) * β ^ (k * T) := by
    dsimp only [R_freq]
    have hsplit : k * T = (k * T - 1) + 1 := by omega
    conv_rhs => rw [hsplit, pow_succ]
    field_simp [hβ_pos.ne']
  have hcouple : ∀ᵐ d ∂μ_seq, |X d - W_k d| ≤ L_const / R_freq := by
    refine ae_of_all _ fun d => (htail d).trans_eq ?_
    rw [hR_freq_eq]
    dsimp only [L_const, lam]
    rw [← pow_mul, mul_comm T k]
    have hinv : R ^ (k * T) = (β ^ (k * T))⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← mul_pow, hRβ, one_pow])
    rw [hinv]
    field_simp [hβ_pos.ne', hscale0_pos.ne']
  have hsb_X (h : ℝ) (hh : 0 < h) : (μ_seq {d | |X d| ≤ h}).toReal ≤ C_sb * h ^ α := by
    have hset : {d : ℕ → D_T | |X d| ≤ h} = X ⁻¹' Set.Icc (-h) h := by ext d; simp [abs_le]
    rw [hset, ← Measure.map_apply hX_meas measurableSet_Icc]
    exact hsb p_seq hp_seq_mem h hh
  -- Finite frequency distribution `(I_f, prob)` of `R_freq * W_k`.
  let freq (u : Fin k → D_T) : ℝ := R_freq * ∑ m : Fin k, lam ^ m.val * ((u m : ℚ) : ℝ)
  let wordProb (u : Fin k → D_T) : ℝ := ∏ m : Fin k, (p_seq m.val (u m)).toReal
  have hwp_nn (u : Fin k → D_T) : 0 ≤ wordProb u := prod_nonneg fun _ _ => ENNReal.toReal_nonneg
  let I_f : Finset ℝ := univ.image freq
  let prob (x : ℝ) : ℝ := ∑ u ∈ univ.filter (fun u : Fin k → D_T => freq u = x), wordProb u
  have hprob_nn (x : ℝ) (_ : x ∈ I_f) : 0 ≤ prob x := sum_nonneg fun u _ => hwp_nn u
  -- Small-ball bound on `(I_f, prob)`.
  have hsmall_If (j : ℕ) :
      (∑ x ∈ I_f.filter (fun x => |x| ≤ (j : ℝ) + 1), prob x) ≤
        B_sb * (((j : ℝ) + 1) / β ^ (k * T)) ^ α := by
    have hsc := scaled_smallBall_of_coupling μ_seq X W_k hR_freq_pos hL_const_nn hα.1.le
      hcouple hsb_X hC_sb.le j
    have hprob_eq :
        (∑ x ∈ I_f.filter (fun x => |x| ≤ (j : ℝ) + 1), prob x) =
          (μ_seq {d | |R_freq * W_k d| ≤ (j : ℝ) + 1}).toReal := by
      let Wset : Finset (Fin k → D_T) := univ.filter fun u => |freq u| ≤ (j : ℝ) + 1
      have hfib : (∑ x ∈ I_f.filter (fun x => |x| ≤ (j : ℝ) + 1), prob x) = ∑ u ∈ Wset, wordProb u := by
        unfold prob
        have hfeq : ∀ x ∈ I_f.filter (fun x => |x| ≤ (j : ℝ) + 1),
            univ.filter (fun u : Fin k → D_T => freq u = x) = Wset.filter (fun u => freq u = x) := by
          intro x hx; ext u; simp only [mem_filter, mem_univ, true_and, Wset]
          exact ⟨fun h => ⟨h.symm ▸ (mem_filter.mp hx).2, h⟩, fun h => h.2⟩
        rw [sum_congr rfl fun x hx => sum_congr (hfeq x hx) (fun _ _ => rfl)]
        exact sum_fiberwise_of_maps_to (s := Wset) (t := I_f.filter (fun x => |x| ≤ (j : ℝ) + 1))
          (g := freq) (fun u hu => mem_filter.mpr ⟨mem_image_of_mem freq (mem_univ u), (mem_filter.mp hu).2⟩)
          wordProb
      rw [hfib]
      let proj (d : ℕ → D_T) : Fin k → D_T := fun m => d m.val
      have hproj_meas : Measurable proj := measurable_pi_iff.mpr fun m => measurable_pi_apply m.val
      have hset : {d : ℕ → D_T | |R_freq * W_k d| ≤ (j : ℝ) + 1} = proj ⁻¹' (Wset : Set _) := by
        ext d; simp [Wset, freq, W_k, proj]
      rw [hset, ← sum_measure_preimage_singleton Wset (fun _ _ => hproj_meas (measurableSet_singleton _)),
        ENNReal.toReal_sum (fun u _ => measure_ne_top μ_seq _)]
      refine sum_congr rfl fun u _ => ?_
      let t (i : ℕ) : Set D_T := if hi : i < k then {u ⟨i, hi⟩} else Set.univ
      have hcyl : proj ⁻¹' ({u} : Set (Fin k → D_T)) = Set.pi (range k : Set ℕ) t := by
        ext d
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, mem_coe, mem_range, proj]
        constructor
        · intro hd i hi; have := congrFun hd ⟨i, hi⟩; simpa [t, hi] using this
        · intro hd; funext m; simpa [t, m.isLt] using hd m.val m.isLt
      rw [hcyl]
      dsimp only [μ_seq]
      rw [Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete),
        ← Fin.prod_univ_eq_prod_range,
        ENNReal.toReal_prod]
      refine prod_congr rfl fun m _ => ?_
      simp only [t, m.isLt, ↓reduceDIte, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    rw [hprob_eq]
    refine hsc.trans_eq ?_
    have hdiv : ((j : ℝ) + 1) / R_freq = (β / scale0) * (((j : ℝ) + 1) / β ^ (k * T)) := by
      rw [hR_freq_eq]; field_simp [hβ_pos.ne', hscale0_pos.ne']
    rw [hdiv, Real.mul_rpow (div_nonneg hβ_pos.le hscale0_pos.le)
      (div_nonneg (by positivity) (pow_nonneg hβ_pos.le _))]
    dsimp only [B_sb]; ring
  -- Exact Fourier identity connecting `(I_f, prob)` to `exp(-orbitCost β G w t)`.
  let eqT := S.tBlockDiffEquiv hnorm (N := N) (by omega) hgap T
  have hchar (t : ℝ) :
      Real.exp (-orbitCost β G w t) ≤
        (∑ x ∈ I_f, (prob x : ℂ) * Complex.exp (Complex.I * (x : ℂ) * t)).re := by
    have hfib : (∑ x ∈ I_f, (prob x : ℂ) * Complex.exp (Complex.I * (x : ℂ) * t)) =
        ∑ u : Fin k → D_T, (wordProb u : ℂ) * Complex.exp (Complex.I * (freq u : ℂ) * t) := by
      unfold prob
      simp_rw [Complex.ofReal_sum, sum_mul]
      refine (sum_congr rfl fun x _ => sum_congr rfl fun u hu => ?_).trans
        (sum_fiberwise_of_maps_to (t := I_f) (g := freq) (fun u hu => mem_image_of_mem freq hu) _)
      rw [(mem_filter.mp hu).2]
    rw [hfib]
    have hprod_factor :
        (∑ u : Fin k → D_T, (wordProb u : ℂ) * Complex.exp (Complex.I * (freq u : ℂ) * t)) =
        ∏ m : Fin k, ∑ x : D_T,
          ((p_seq m.val x).toReal : ℂ) *
            Complex.exp (Complex.I * (((R_freq * (lam ^ m.val * (x.1 : ℝ)) * t : ℝ) : ℂ))) := by
      have hterm (u : Fin k → D_T) :
          (wordProb u : ℂ) * Complex.exp (Complex.I * (freq u : ℂ) * t) =
            ∏ m : Fin k, ((p_seq m.val (u m)).toReal : ℂ) *
              Complex.exp (Complex.I * (((R_freq * (lam ^ m.val * ((u m).1 : ℝ)) * t : ℝ) : ℂ))) := by
        unfold wordProb freq
        rw [Complex.ofReal_prod, prod_mul_distrib]
        congr 1
        rw [← Complex.exp_sum]
        congr 1
        push_cast
        rw [mul_sum, mul_sum, sum_mul]
        refine sum_congr rfl fun m _ => by ring
      simp_rw [hterm]
      rw [Fintype.prod_sum]
    rw [hprod_factor]
    have hblock_char (m : Fin k) :
        (∑ x : D_T, ((p_seq m.val x).toReal : ℂ) *
            Complex.exp (Complex.I * (((R_freq * (lam ^ m.val * (x.1 : ℝ)) * t : ℝ) : ℂ)))) =
        ∏ i : Fin T,
          ((Real.exp (-G (blk m i) (β ^ (k * T - 1 - (m.val * T + i.val)) * t)) : ℝ) : ℂ) := by
      have hp_eq : p_seq m.val = Δ_T (blk m) := by simp [p_seq, m.isLt]
      rw [hp_eq]
      rw [← Equiv.sum_comp eqT]
      have hrew (u : Fin T → S.blockDiffRatAlphabet N) :
          ((Δ_T (blk m) (eqT u)).toReal : ℂ) *
            Complex.exp (Complex.I * (((R_freq * (lam ^ m.val * ((eqT u).1 : ℝ)) * t : ℝ) : ℂ))) =
          ∏ i : Fin T,
            ((S.blockDiffMass N hN c₀ ε₀ (blk m i) (u i) : ℝ) : ℂ) *
              Complex.exp (Complex.I *
                (((R_freq * (lam ^ m.val * (R ^ i.val * ((u i).1 : ℝ))) * t : ℝ) : ℂ))) := by
        have hpmf : (Δ_T (blk m) (eqT u)).toReal =
            ∏ i : Fin T, S.blockDiffMass N hN c₀ ε₀ (blk m i) (u i) := by
          dsimp only [Δ_T]
          rw [S.tBlockDiffPMF_toReal]
          refine prod_congr rfl fun i _ => ?_
          congr 1
          exact congrFun (eqT.symm_apply_apply u) i
        rw [hpmf, Complex.ofReal_prod, prod_mul_distrib]
        congr 1
        rw [← Complex.exp_sum]
        congr 1
        have hval : ((eqT u).1 : ℝ) = ∑ i : Fin T, R ^ i.val * ((u i).1 : ℝ) := by
          change ((S.tBlockDiffSum N g T u : ℚ) : ℝ) = _
          unfold tBlockDiffSum
          rw [Rat.cast_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_pow, S.rQ_cast]
        rw [hval, mul_sum, mul_sum, sum_mul]
        push_cast
        rw [mul_sum]
      simp_rw [hrew]
      rw [← Fintype.prod_sum (fun (i : Fin T) (q : S.blockDiffRatAlphabet N) =>
        ((S.blockDiffMass N hN c₀ ε₀ (blk m i) q : ℝ) : ℂ) *
          Complex.exp (Complex.I *
            (((R_freq * (lam ^ m.val * (R ^ i.val * (q.1 : ℝ))) * t : ℝ) : ℂ))))]
      refine prod_congr rfl fun i _ => ?_
      rw [← Equiv.sum_comp (S.blockDiffEquiv N)]
      have hterm_d (d : intDistDiffAlphabet (S.blockIntAlphabet N)) :
          ((S.blockDiffMass N hN c₀ ε₀ (blk m i) (S.blockDiffEquiv N d) : ℝ) : ℂ) *
            Complex.exp (Complex.I *
              (((R_freq * (lam ^ m.val * (R ^ i.val * ((S.blockDiffEquiv N d).1 : ℝ))) * t : ℝ) : ℂ))) =
          ((intDistMaskedDiffMass (S.blockIntAlphabet N) (S.condBlockMass N hN c₀ (blk m i)) ε₀ d.1 : ℝ) : ℂ) *
            Complex.exp (Complex.I *
              (((d.1 : ℝ) * (2 * Real.pi * (β ^ (k * T - 1 - (m.val * T + i.val)) * t)) : ℝ) : ℂ)) := by
        unfold blockDiffMass
        rw [(S.blockDiffEquiv N).symm_apply_apply d]
        congr 4
        have hlt : m.val * T + i.val ≤ k * T - 1 := by
          have h1 : m.val * T + i.val < k * T :=
            (Nat.add_lt_add_left i.isLt _).trans_le (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ m.isLt)
          omega
        have hpow_rb : R ^ (m.val * T + i.val) * β ^ (k * T - 1) = β ^ (k * T - 1 - (m.val * T + i.val)) := by
          have hsp : k * T - 1 = (m.val * T + i.val) + (k * T - 1 - (m.val * T + i.val)) := by omega
          rw [show β ^ (k * T - 1) = β ^ (m.val * T + i.val) * β ^ (k * T - 1 - (m.val * T + i.val)) by
              rw [← pow_add, ← hsp], ← mul_assoc, ← mul_pow, hRβ, one_pow, one_mul]
        have hbne : (S.b : ℝ) ^ (N - 1) ≠ 0 := pow_ne_zero _ hb_pos.ne'
        change R_freq * (lam ^ m.val * (R ^ i.val * (((d.1 : ℚ) / (S.b : ℚ) ^ (N - 1) : ℚ) : ℝ))) * t = _
        dsimp only [R_freq, scale0, lam]
        push_cast
        calc
          2 * Real.pi * (S.b : ℝ) ^ (N - 1) * β ^ (k * T - 1) *
              ((R ^ T) ^ m.val * (R ^ i.val * ((d.1 : ℝ) / (S.b : ℝ) ^ (N - 1)))) * t
              = (d.1 : ℝ) * (2 * Real.pi * ((R ^ (m.val * T + i.val) * β ^ (k * T - 1)) * t)) *
                ((S.b : ℝ) ^ (N - 1) / (S.b : ℝ) ^ (N - 1)) := by
                  rw [← pow_mul, mul_comm T m.val, pow_add]; ring
          _ = (d.1 : ℝ) * (2 * Real.pi * (β ^ (k * T - 1 - (m.val * T + i.val)) * t)) := by
                  rw [hpow_rb, div_self hbne, mul_one]
      simp_rw [hterm_d]
      rw [Finset.sum_coe_sort (intDistDiffAlphabet (S.blockIntAlphabet N))
        (fun d : ℤ =>
          ((intDistMaskedDiffMass (S.blockIntAlphabet N) (S.condBlockMass N hN c₀ (blk m i)) ε₀ d : ℝ) : ℂ) *
            Complex.exp (Complex.I *
              (((d : ℝ) * (2 * Real.pi * (β ^ (k * T - 1 - (m.val * T + i.val)) * t)) : ℝ) : ℂ)))]
      exact charFun_intDistMaskedDiffMass (I := S.blockIntAlphabet N)
        (μ := S.condBlockMass N hN c₀ (blk m i)) hε (β ^ (k * T - 1 - (m.val * T + i.val)) * t)
    simp_rw [hblock_char]
    have hprod_real :
        (∏ m : Fin k, ∏ i : Fin T,
          ((Real.exp (-G (blk m i) (β ^ (k * T - 1 - (m.val * T + i.val)) * t)) : ℝ) : ℂ)).re =
        ∏ m : Fin k, ∏ i : Fin T,
          Real.exp (-G (blk m i) (β ^ (k * T - 1 - (m.val * T + i.val)) * t)) := by
      have hcast :
          (∏ m : Fin k, ∏ i : Fin T,
            ((Real.exp (-G (blk m i) (β ^ (k * T - 1 - (m.val * T + i.val)) * t)) : ℝ) : ℂ)) =
          ((∏ m : Fin k, ∏ i : Fin T,
            Real.exp (-G (blk m i) (β ^ (k * T - 1 - (m.val * T + i.val)) * t)) : ℝ) : ℂ) := by
        simp only [Complex.ofReal_prod]
      rw [hcast, Complex.ofReal_re]
    rw [hprod_real]
    apply le_of_eq
    unfold orbitCost
    rw [← sum_neg_distrib, Real.exp_sum, ← Equiv.prod_comp (Fin.revPerm (n := k * T))]
    let eIdx : (Fin k × Fin T) ≃ Fin (k * T) :=
      { toFun := fun p => ⟨p.1.val * T + p.2.val,
          (Nat.add_lt_add_left p.2.isLt _).trans_le (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ p.1.isLt)⟩
        invFun := fun idx => (⟨idx.val / T, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (mul_comm k T))⟩,
          ⟨idx.val % T, Nat.mod_lt _ hT⟩)
        left_inv := fun ⟨m, j⟩ => Prod.ext
          (Fin.ext (by dsimp only; rw [mul_comm m.val T, Nat.mul_add_div hT, Nat.div_eq_of_lt j.isLt, add_zero]))
          (Fin.ext (by dsimp only; rw [mul_comm m.val T, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]))
        right_inv := fun idx => Fin.ext (by dsimp only; rw [mul_comm, Nat.div_add_mod]) }
    rw [← Equiv.prod_comp eIdx, Fintype.prod_prod_type]
    refine prod_congr rfl fun m _ => prod_congr rfl fun i _ => ?_
    have hval : (Fin.rev (eIdx (m, i))).val = k * T - 1 - (m.val * T + i.val) := by
      simp only [Fin.val_rev, eIdx, Equiv.coe_fn_mk]; omega
    change Real.exp (-G (w (Fin.rev (eIdx (m, i)))) (β ^ (Fin.rev (eIdx (m, i))).val * t)) = _
    rw [hval]
    rfl
  -- Finish via `gaussian_moment_le_of_smallBall` and `integral_le_gaussian_frequency_moment`.
  have hF_cont : Continuous (fun t => Real.exp (-orbitCost β G w t)) := by
    apply Real.continuous_exp.comp
    unfold orbitCost
    exact (continuous_finsetSum _ fun j _ => (hG_cont (w j)).comp (continuous_const.mul continuous_id)).neg
  have hint := integral_le_gaussian_frequency_moment I_f prob id hprob_nn v hF_cont
    (fun t => (Real.exp_pos _).le.trans (hchar t)) hchar
  have hpow_pos : 0 < β ^ (k * T) := pow_pos hβ_pos _
  have hgm := hgauss I_f prob hB_sb_pos.le hpow_pos hprob_nn hsmall_If
  have hexp_le : -α ≤ θ_g - 1 := by dsimp [α]; linarith [min_le_left θ_g (1 / 2 : ℝ)]
  have hmono := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hβ_gt1.le (n := k * T)) hexp_le
  have hgm2 : (∑ x ∈ I_f, prob x * Real.exp (-x ^ 2 / 4)) ≤
      (B_sb * K_g) * (β ^ (k * T)) ^ (θ_g - 1) := by
    calc
      _ ≤ B_sb * (β ^ (k * T)) ^ (-α) * K_g := hgm
      _ = (B_sb * K_g) * (β ^ (k * T)) ^ (-α) := by ring
      _ ≤ (B_sb * K_g) * (β ^ (k * T)) ^ (θ_g - 1) :=
        mul_le_mul_of_nonneg_left hmono (mul_nonneg hB_sb_pos.le hK_g)
  have hsmall_log : Real.log K_tot ≤ ε / 2 * ((k * T : ℕ) : ℝ) := by
    have hk_ge : (⌈Real.log K_tot / (ε / 2)⌉₊ : ℝ) ≤ (k : ℝ) :=
      Nat.cast_le.mpr ((le_max_right _ _).trans hk)
    have h1 : Real.log K_tot / (ε / 2) ≤ (k : ℝ) := (Nat.le_ceil _).trans hk_ge
    have h2 : Real.log K_tot ≤ ε / 2 * (k : ℝ) := by
      have := (div_le_iff₀ (by positivity : 0 < ε / 2)).mp h1; linarith
    have hk_le_kT : (k : ℝ) ≤ ((k * T : ℕ) : ℝ) := by
      exact_mod_cast (Nat.le_mul_of_pos_right k hT)
    exact h2.trans (mul_le_mul_of_nonneg_left hk_le_kT (by positivity))
  have hθlog : Real.log (β ^ (k * T)) * θ_g = ε / 2 * ((k * T : ℕ) : ℝ) := by
    rw [Real.log_pow]; dsimp only [θ_g]; field_simp [hlogβ.ne']
  calc
    β ^ (k * T) * (∫ t in v - 2..v + 2, Real.exp (-orbitCost β G w t))
        ≤ β ^ (k * T) * (D_g * (∑ x ∈ I_f, prob x * Real.exp (-x ^ 2 / 4))) :=
          mul_le_mul_of_nonneg_left hint hpow_pos.le
    _ ≤ β ^ (k * T) * (D_g * ((B_sb * K_g) * (β ^ (k * T)) ^ (θ_g - 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgm2 hD_g_nn) hpow_pos.le
    _ = (D_g * (B_sb * K_g)) * Real.exp (ε / 2 * ((k * T : ℕ) : ℝ)) := by
          calc
            _ = (D_g * (B_sb * K_g)) * ((β ^ (k * T)) ^ (θ_g - 1) * β ^ (k * T)) := by ring
            _ = _ := by
              have h := Real.rpow_add hpow_pos (θ_g - 1) 1
              rw [Real.rpow_one, sub_add_cancel] at h
              rw [← h, Real.rpow_def_of_pos hpow_pos, hθlog]
    _ ≤ K_tot * Real.exp (ε / 2 * ((k * T : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.exp_pos _).le
    _ ≤ Real.exp (ε * ((k * T : ℕ) : ℝ)) := by
          rw [← Real.exp_log hK_tot_pos, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith only [hsmall_log])

end System
end
end RationalSelfSimilarMeasures
