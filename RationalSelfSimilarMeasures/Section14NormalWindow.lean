import RationalSelfSimilarMeasures.Targets
import RationalSelfSimilarMeasures.WindowVariance
import RationalSelfSimilarMeasures.OrbitCellEntropy
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Section 14 (Phase 1): Normal-Window Integral Cost and Finite-Sum Averaging

This module formalizes Audit §4.1–4.2 (Lemmas (A), (B), (C)) together with the
width-1 cell entropy bound for a fixed environment word `w : Fin L → Bool`.

The finite-sum averaging avoids weak convergence, stationary limits, and the
pointwise ergodic theorem from §§14.1 and 14.7 of `rational-self-similar-ac.md`,
and relies solely on `TwoPotentialGrowth` (P′) without assuming
`SinglePotentialGrowth` (P) for `G true` alone.
-/

open Finset MeasureTheory
open scoped NNReal Classical

namespace RationalSelfSimilarMeasures.RoundedOrbit

noncomputable section

/-! ### Part 1: Uniform bounds on periodic C² potentials -/

theorem potential_bddAbove {G : ℝ → ℝ} (hG : Potential G) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, G x ≤ M := by
  obtain ⟨C, hC⟩ :=
    (hG.periodic.isBounded_of_continuous one_ne_zero hG.smooth.continuous).exists_norm_le
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  have hx : ‖G x‖ ≤ C := hC (G x) ⟨x, rfl⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (hG.nonneg x)] at hx
  exact hx.trans (le_max_left _ _)

theorem exists_potential_diff_bound {G : Bool → ℝ → ℝ} (hG : ∀ b, Potential (G b)) :
    ∃ C_G : ℝ, 0 ≤ C_G ∧ ∀ x : ℝ, |G true x - G false x| ≤ C_G := by
  obtain ⟨M₀, hM₀, h₀⟩ := potential_bddAbove (hG false)
  obtain ⟨M₁, hM₁, h₁⟩ := potential_bddAbove (hG true)
  refine ⟨max M₀ M₁, le_trans hM₀ (le_max_left _ _), fun x => ?_⟩
  rw [abs_le]
  have hn₀ := (hG false).nonneg x
  have hn₁ := (hG true).nonneg x
  constructor
  · linarith [h₀ x, le_max_left M₀ M₁]
  · linarith [h₁ x, le_max_right M₀ M₁]

theorem continuous_orbitCost {β : ℝ} {G : Bool → ℝ → ℝ} (hG : ∀ b, Continuous (G b))
    {m : ℕ} (w : Fin m → Bool) :
    Continuous (orbitCost β G w) := by
  unfold orbitCost
  exact continuous_finsetSum _ fun j _ => (hG (w j)).comp (continuous_const.mul continuous_id)

theorem orbitCost_nonneg {β : ℝ} {G : Bool → ℝ → ℝ} (hG : ∀ b, Potential (G b))
    {m : ℕ} (w : Fin m → Bool) (x : ℝ) :
    0 ≤ orbitCost β G w x :=
  sum_nonneg fun j _ => (hG (w j)).nonneg _

theorem orbitCost_oscillation {β : ℝ} (hβ : 1 < β) {G : Bool → ℝ → ℝ}
    {L : ℝ≥0} (hL : ∀ b, LipschitzWith L (G b)) {m : ℕ} (w : Fin m → Bool)
    {x y : ℝ} (hxy : |x - y| ≤ (β ^ m)⁻¹) :
    |orbitCost β G w x - orbitCost β G w y| ≤ (L : ℝ) / (β - 1) := by
  have hb : 0 < β := zero_lt_one.trans hβ
  have hgeom (n : ℕ) : (∑ j ∈ range n, β ^ j) * (β - 1) = β ^ n - 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, add_mul, ih, pow_succ]
      ring
  have hpoint (j : Fin m) :
      |G (w j) (β ^ j.val * x) - G (w j) (β ^ j.val * y)| ≤
        (L : ℝ) * ((β ^ m)⁻¹ * β ^ j.val) := by
    have hl := (hL (w j)).dist_le_mul (β ^ j.val * x) (β ^ j.val * y)
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hb.le _)] at hl
    exact hl.trans (by
      rw [mul_comm ((β ^ m)⁻¹)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hxy (pow_nonneg hb.le _)) L.coe_nonneg)
  unfold orbitCost
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => hpoint j).trans ?_)
  rw [Fin.sum_univ_eq_sum_range (fun j => (L : ℝ) * ((β ^ m)⁻¹ * β ^ j)) m]
  simp only [← mul_sum]
  have hm := pow_pos hb m
  rw [le_div_iff₀ (sub_pos.mpr hβ), mul_assoc, mul_assoc, hgeom m, inv_mul_eq_div]
  apply mul_le_of_le_one_right L.coe_nonneg
  exact (div_le_one hm).mpr (by linarith)

/-! ### Part 2: Normal-window integral cost `P_m(w)` -/

/-- The integral quantity `β^m ∫_{v-2}^{v+2} exp(-F_w(x)) dx`. -/
def normalWindowIntegral (β : ℝ) (G : Bool → ℝ → ℝ) {m : ℕ} (w : Fin m → Bool) (v : ℝ) : ℝ :=
  β ^ m * ∫ x in v - 2..v + 2, Real.exp (-orbitCost β G w x)

/-- The normal-window integral cost
`P_m(w) = log⁺ sup_v [β^m ∫_{v-2}^{v+2} exp(-F_w(x)) dx]`. -/
def normalWindowCost (β : ℝ) (G : Bool → ℝ → ℝ) {m : ℕ} (w : Fin m → Bool) : ℝ :=
  max 0 (Real.log (⨆ v : ℝ, normalWindowIntegral β G w v))

/-- Hamming distance (number of differing coordinates) between two finite binary words. -/
def hammingCount {m : ℕ} (w w' : Fin m → Bool) : ℕ :=
  (univ.filter fun j : Fin m => w j ≠ w' j).card

theorem normalWindowCost_nonneg (β : ℝ) (G : Bool → ℝ → ℝ) {m : ℕ} (w : Fin m → Bool) :
    0 ≤ normalWindowCost β G w :=
  le_max_left _ _

theorem normalWindowIntegral_pos {β : ℝ} (hβ : 0 < β) {G : Bool → ℝ → ℝ}
    (hG : ∀ b, Potential (G b)) {m : ℕ} (w : Fin m → Bool) (v : ℝ) :
    0 < normalWindowIntegral β G w v := by
  unfold normalWindowIntegral
  refine mul_pos (pow_pos hβ m) ?_
  have hcont : Continuous (fun x => Real.exp (-orbitCost β G w x)) :=
    Real.continuous_exp.comp (continuous_orbitCost (fun b => (hG b).smooth.continuous) w).neg
  exact intervalIntegral.intervalIntegral_pos_of_pos
    (hcont.intervalIntegrable _ _) (fun _ => Real.exp_pos _) (by linarith)

theorem normalWindowIntegral_le {β : ℝ} (hβ : 0 < β) {G : Bool → ℝ → ℝ}
    (hG : ∀ b, Potential (G b)) {m : ℕ} (w : Fin m → Bool) (v : ℝ) :
    normalWindowIntegral β G w v ≤ 4 * β ^ m := by
  unfold normalWindowIntegral
  have hcont : Continuous (fun x => Real.exp (-orbitCost β G w x)) :=
    Real.continuous_exp.comp (continuous_orbitCost (fun b => (hG b).smooth.continuous) w).neg
  have hint : (∫ x in v - 2..v + 2, Real.exp (-orbitCost β G w x)) ≤ 4 := by
    have hle := intervalIntegral.integral_mono_on (μ := volume) (by linarith : v - 2 ≤ v + 2)
      (hcont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
      (fun x _ => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (orbitCost_nonneg hG w x)))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    linarith
  have hmul := mul_le_mul_of_nonneg_left hint (pow_nonneg hβ.le m)
  linarith

theorem normalWindowIntegral_bddAbove {β : ℝ} (hβ : 0 < β) {G : Bool → ℝ → ℝ}
    (hG : ∀ b, Potential (G b)) {m : ℕ} (w : Fin m → Bool) :
    BddAbove (Set.range (normalWindowIntegral β G w)) :=
  ⟨4 * β ^ m, by rintro _ ⟨v, rfl⟩; exact normalWindowIntegral_le hβ hG w v⟩

theorem iSup_normalWindowIntegral_pos {β : ℝ} (hβ : 0 < β) {G : Bool → ℝ → ℝ}
    (hG : ∀ b, Potential (G b)) {m : ℕ} (w : Fin m → Bool) :
    0 < ⨆ v : ℝ, normalWindowIntegral β G w v :=
  (normalWindowIntegral_pos hβ hG w 0).trans_le
    (le_ciSup (normalWindowIntegral_bddAbove hβ hG w) 0)

theorem normalWindowIntegral_le_exp_cost {β : ℝ} (hβ : 0 < β) {G : Bool → ℝ → ℝ}
    (hG : ∀ b, Potential (G b)) {m : ℕ} (w : Fin m → Bool) (v : ℝ) :
    normalWindowIntegral β G w v ≤ Real.exp (normalWindowCost β G w) := by
  have hsup : normalWindowIntegral β G w v ≤ ⨆ u : ℝ, normalWindowIntegral β G w u :=
    le_ciSup (normalWindowIntegral_bddAbove hβ hG w) v
  have hpos := iSup_normalWindowIntegral_pos hβ hG w
  have hlog : Real.log (⨆ u : ℝ, normalWindowIntegral β G w u) ≤ normalWindowCost β G w :=
    le_max_right _ _
  calc
    normalWindowIntegral β G w v ≤ ⨆ u : ℝ, normalWindowIntegral β G w u := hsup
    _ = Real.exp (Real.log (⨆ u : ℝ, normalWindowIntegral β G w u)) := (Real.exp_log hpos).symm
    _ ≤ Real.exp (normalWindowCost β G w) := Real.exp_le_exp.mpr hlog

/-- Uniform linear upper bound `P_m(w) ≤ m * log β + log 4` for `β ≥ 1`. -/
theorem normalWindowCost_le_linear {β : ℝ} (hβ : 1 ≤ β) {G : Bool → ℝ → ℝ}
    (hG : ∀ b, Potential (G b)) {m : ℕ} (w : Fin m → Bool) :
    normalWindowCost β G w ≤ (m : ℝ) * Real.log β + Real.log 4 := by
  have hβ₀ : 0 < β := zero_lt_one.trans_le hβ
  have hsup_le : (⨆ v : ℝ, normalWindowIntegral β G w v) ≤ 4 * β ^ m :=
    ciSup_le fun v => normalWindowIntegral_le hβ₀ hG w v
  have hpos := iSup_normalWindowIntegral_pos hβ₀ hG w
  have hlog_le : Real.log (⨆ v : ℝ, normalWindowIntegral β G w v) ≤
      (m : ℝ) * Real.log β + Real.log 4 := by
    calc
      Real.log (⨆ v : ℝ, normalWindowIntegral β G w v)
          ≤ Real.log (4 * β ^ m) := Real.log_le_log hpos hsup_le
      _ = Real.log 4 + Real.log (β ^ m) := Real.log_mul (by norm_num) (pow_pos hβ₀ m).ne'
      _ = (m : ℝ) * Real.log β + Real.log 4 := by rw [Real.log_pow]; ring
  have hrhs_nonneg : 0 ≤ (m : ℝ) * Real.log β + Real.log 4 := by
    have h1 : 0 ≤ Real.log β := Real.log_nonneg hβ
    have h2 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  exact max_le hrhs_nonneg hlog_le

theorem orbitCost_sub_le_hamming {β : ℝ} {G : Bool → ℝ → ℝ} {C_G : ℝ}
    (hdiff : ∀ x : ℝ, |G true x - G false x| ≤ C_G)
    {m : ℕ} (w w' : Fin m → Bool) (x : ℝ) :
    orbitCost β G w' x - orbitCost β G w x ≤ C_G * (hammingCount w w' : ℝ) := by
  unfold orbitCost hammingCount
  rw [← sum_sub_distrib]
  calc
    ∑ j : Fin m, (G (w' j) (β ^ j.val * x) - G (w j) (β ^ j.val * x))
        ≤ ∑ j : Fin m, if w j ≠ w' j then C_G else 0 := by
      refine sum_le_sum fun j _ => ?_
      by_cases h : w j = w' j
      · simp [h]
      · rw [if_pos h]
        cases hw : w j <;> cases hw' : w' j
        · exact (h (hw.trans hw'.symm)).elim
        · exact (le_abs_self _).trans (hdiff _)
        · have := hdiff (β ^ j.val * x)
          rw [abs_le] at this
          linarith
        · exact (h (hw.trans hw'.symm)).elim
    _ = C_G * ((univ.filter fun j : Fin m => w j ≠ w' j).card : ℝ) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- Changing `w` at `d` coordinates increases `P_m` by at most `C_G * d`. -/
theorem normalWindowCost_le_of_hamming {β : ℝ} (hβ : 0 < β) {G : Bool → ℝ → ℝ}
    (hG : ∀ b, Potential (G b)) {C_G : ℝ} (hCG : 0 ≤ C_G)
    (hdiff : ∀ x : ℝ, |G true x - G false x| ≤ C_G)
    {m : ℕ} (w w' : Fin m → Bool) :
    normalWindowCost β G w ≤ normalWindowCost β G w' + C_G * (hammingCount w w' : ℝ) := by
  have hpoint (v : ℝ) :
      normalWindowIntegral β G w v ≤
        Real.exp (C_G * (hammingCount w w' : ℝ)) * normalWindowIntegral β G w' v := by
    unfold normalWindowIntegral
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hβ.le m)
    rw [← intervalIntegral.integral_const_mul]
    have hcont1 : Continuous (fun x => Real.exp (-orbitCost β G w x)) :=
      Real.continuous_exp.comp (continuous_orbitCost (fun b => (hG b).smooth.continuous) w).neg
    have hcont2 : Continuous (fun x => Real.exp (C_G * (hammingCount w w' : ℝ)) *
        Real.exp (-orbitCost β G w' x)) :=
      continuous_const.mul
        (Real.continuous_exp.comp (continuous_orbitCost (fun b => (hG b).smooth.continuous) w').neg)
    refine intervalIntegral.integral_mono_on (by linarith : v - 2 ≤ v + 2)
      (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _) fun x _ => ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [orbitCost_sub_le_hamming (β := β) hdiff w w' x])
  have hsup : (⨆ v : ℝ, normalWindowIntegral β G w v) ≤
      Real.exp (C_G * (hammingCount w w' : ℝ)) * (⨆ v : ℝ, normalWindowIntegral β G w' v) := by
    refine ciSup_le fun v => (hpoint v).trans ?_
    exact mul_le_mul_of_nonneg_left
      (le_ciSup (normalWindowIntegral_bddAbove hβ hG w') v) (Real.exp_pos _).le
  have hpos := iSup_normalWindowIntegral_pos hβ hG w
  have hpos' := iSup_normalWindowIntegral_pos hβ hG w'
  have hlog : Real.log (⨆ v : ℝ, normalWindowIntegral β G w v) ≤
      Real.log (⨆ v : ℝ, normalWindowIntegral β G w' v) + C_G * (hammingCount w w' : ℝ) := by
    calc
      Real.log (⨆ v : ℝ, normalWindowIntegral β G w v)
          ≤ Real.log (Real.exp (C_G * (hammingCount w w' : ℝ)) *
              (⨆ v : ℝ, normalWindowIntegral β G w' v)) :=
        Real.log_le_log hpos hsup
      _ = C_G * (hammingCount w w' : ℝ) +
            Real.log (⨆ v : ℝ, normalWindowIntegral β G w' v) := by
        rw [Real.log_mul (Real.exp_pos _).ne' hpos'.ne', Real.log_exp]
      _ = _ := add_comm _ _
  have hterm : 0 ≤ C_G * (hammingCount w w' : ℝ) := by positivity
  unfold normalWindowCost
  refine max_le (add_nonneg (le_max_left _ _) hterm) ?_
  linarith [le_max_right (0 : ℝ) (Real.log (⨆ v : ℝ, normalWindowIntegral β G w' v))]

/-- Single-coordinate replacement changes `P_m(w)` by at most `C_G`. -/
theorem normalWindowCost_change_one {β : ℝ} (hβ : 0 < β) {G : Bool → ℝ → ℝ}
    (hG : ∀ b, Potential (G b)) {C_G : ℝ} (hCG : 0 ≤ C_G)
    (hdiff : ∀ x : ℝ, |G true x - G false x| ≤ C_G)
    {m : ℕ} (w w' : Fin m → Bool) (j₀ : Fin m) (h : ∀ j, j ≠ j₀ → w j = w' j) :
    |normalWindowCost β G w - normalWindowCost β G w'| ≤ C_G := by
  have hcard1 : hammingCount w w' ≤ 1 := by
    unfold hammingCount
    refine (Finset.card_le_card (t := {j₀}) fun j hj => ?_).trans (by simp)
    rw [mem_singleton]
    by_contra hne
    exact (mem_filter.mp hj).2 (h j hne)
  have hcard2 : hammingCount w' w ≤ 1 := by
    unfold hammingCount
    refine (Finset.card_le_card (t := {j₀}) fun j hj => ?_).trans (by simp)
    rw [mem_singleton]
    by_contra hne
    exact (mem_filter.mp hj).2 (h j hne).symm
  have h1 := normalWindowCost_le_of_hamming hβ hG hCG hdiff w w'
  have h2 := normalWindowCost_le_of_hamming hβ hG hCG hdiff w' w
  have hc1 : (hammingCount w w' : ℝ) ≤ 1 := by exact_mod_cast hcard1
  have hc2 : (hammingCount w' w : ℝ) ≤ 1 := by exact_mod_cast hcard2
  rw [abs_le]
  constructor <;> nlinarith

/-- Consequence of `TwoPotentialGrowth` (P′) in terms of `normalWindowCost`. -/
theorem normalWindowCost_le_of_growth {β θ : ℝ} (hβ : 0 < β) {G : Bool → ℝ → ℝ}
    (hG : ∀ b, Potential (G b)) (growth : TwoPotentialGrowth β θ G)
    {T : ℕ} (hT : 0 < T) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀, ∀ w : Fin (k * T) → Bool,
      (∀ j : Fin k,
        ((∑ i : Fin T, if w ⟨j.val * T + i.val,
            (Nat.add_lt_add_left i.isLt _).trans_le
              (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ j.isLt)⟩
            then (1 : ℕ) else 0 : ℕ) : ℝ) ≤ θ * (T : ℝ)) →
      normalWindowCost β G w ≤ ρ * ((k * T : ℕ) : ℝ) := by
  obtain ⟨k₀, hk₀⟩ := growth T hT ρ hρ
  refine ⟨max 1 k₀, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), fun k hk w hw => ?_⟩
  have hsup : (⨆ v : ℝ, normalWindowIntegral β G w v) ≤ Real.exp (ρ * ((k * T : ℕ) : ℝ)) :=
    ciSup_le fun v => hk₀ k ((le_max_right 1 k₀).trans hk) w hw v
  have hpos := iSup_normalWindowIntegral_pos hβ hG w
  have hlog : Real.log (⨆ v : ℝ, normalWindowIntegral β G w v) ≤ ρ * ((k * T : ℕ) : ℝ) := by
    calc
      Real.log (⨆ v : ℝ, normalWindowIntegral β G w v)
          ≤ Real.log (Real.exp (ρ * ((k * T : ℕ) : ℝ))) := Real.log_le_log hpos hsup
      _ = ρ * ((k * T : ℕ) : ℝ) := Real.log_exp _
  exact max_le (by positivity) hlog

/-! ### Part 3: Window exception fractions, square sums, and Lemma (A) -/

/-- Number of `true` entries in `U[i, i+h)`. -/
def windowTrueCount (U : ℕ → Bool) (h i : ℕ) : ℕ :=
  ((range h).filter fun k => U (i + k) = true).card

/-- Exception fraction `f_h(i)` in `U[i, i+h)`. -/
def windowFrac (U : ℕ → Bool) (h i : ℕ) : ℝ :=
  (windowTrueCount U h i : ℝ) / (h : ℝ)

/-- Sum of squared exception fractions `B_h(U) = ∑_{0 ≤ i ≤ m-h} f_h(i)^2`. -/
def windowSqSum (U : ℕ → Bool) (m h : ℕ) : ℝ :=
  if h ≤ m then ∑ i ∈ range (m - h + 1), (windowFrac U h i) ^ 2 else 0

/-- Slice `U[i, i+L)` as a finite binary word `Fin L → Bool`. -/
def windowWord (U : ℕ → Bool) (i L : ℕ) : Fin L → Bool :=
  fun j => U (i + j.val)

/-- Fraction of `true` entries in a finite binary word `w : Fin L → Bool`. -/
def wordTrueFrac {L : ℕ} (w : Fin L → Bool) : ℝ :=
  ((univ.filter fun j : Fin L => w j = true).card : ℝ) / (L : ℝ)

theorem windowFrac_nonneg (U : ℕ → Bool) (h i : ℕ) : 0 ≤ windowFrac U h i := by
  unfold windowFrac; positivity

theorem windowFrac_le_one (U : ℕ → Bool) (h i : ℕ) : windowFrac U h i ≤ 1 := by
  unfold windowFrac windowTrueCount
  by_cases hh : h = 0
  · simp [hh]
  · have hhpos : (0 : ℝ) < h := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hh)
    rw [div_le_one hhpos]
    exact_mod_cast (card_filter_le (range h) _).trans_eq (card_range h)

theorem windowSqSum_nonneg (U : ℕ → Bool) (m h : ℕ) : 0 ≤ windowSqSum U m h := by
  unfold windowSqSum
  split_ifs
  · exact sum_nonneg fun _ _ => sq_nonneg _
  · exact le_rfl

theorem windowSqSum_le (U : ℕ → Bool) (m h : ℕ) : windowSqSum U m h ≤ (m : ℝ) := by
  unfold windowSqSum
  split_ifs with hm
  · by_cases hh : h = 0
    · subst hh
      have hz : ∀ i, windowFrac U 0 i = 0 := fun i => by simp [windowFrac]
      simp [hz]
    · have hcard : m - h + 1 ≤ m := by omega
      calc
        ∑ i ∈ range (m - h + 1), (windowFrac U h i) ^ 2
            ≤ ∑ _i ∈ range (m - h + 1), (1 : ℝ) := by
          refine sum_le_sum fun i _ => ?_
          have h0 := windowFrac_nonneg U h i
          have h1 := windowFrac_le_one U h i
          nlinarith
        _ = ((m - h + 1 : ℕ) : ℝ) := by simp
        _ ≤ (m : ℝ) := by exact_mod_cast hcard
  · exact Nat.cast_nonneg m

theorem windowTrueCount_mul (U : ℕ → Bool) (k T i : ℕ) :
    windowTrueCount U (k * T) i = ∑ j : Fin k, windowTrueCount U T (i + j.val * T) := by
  unfold windowTrueCount
  simp only [card_filter]
  rw [Fin.sum_univ_eq_sum_range (fun j => ∑ r ∈ range T, if U (i + j * T + r) = true then 1 else 0)]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    rw [Nat.add_assoc]

theorem windowFrac_mul_eq_avg (U : ℕ → Bool) (k T i : ℕ) :
    windowFrac U (k * T) i = (∑ j : Fin k, windowFrac U T (i + j.val * T)) / (k : ℝ) := by
  unfold windowFrac
  rw [windowTrueCount_mul, Nat.cast_sum, Nat.cast_mul, ← sum_div, div_div, mul_comm (T : ℝ) (k : ℝ)]

/-- **Audit Lemma (A)**: For fixed `T ≥ 1` and `ρ > 0`, there is a multiple `L = k * T`
such that for every finite word `U` of any length `m`, the average of `P_L(U[i, i+L))`
over normal windows `f_L(i) ≤ d₁` is bounded by `ρ m + C_* (B_T(U) - B_L(U))`. -/
theorem normalWindowCost_windowSum_le {β d₀ θ C_G : ℝ} (hβ : 0 < β)
    (hd₀θ : d₀ < θ) {G : Bool → ℝ → ℝ} (hG : ∀ b, Potential (G b))
    (hCG : 0 ≤ C_G) (hdiff : ∀ x : ℝ, |G true x - G false x| ≤ C_G)
    (growth : TwoPotentialGrowth β θ G) {T : ℕ} (hT : 0 < T) {ρ : ℝ} (hρ : 0 < ρ) :
    let d₁ := (d₀ + θ) / 2
    let C_star := C_G / (θ - d₁) ^ 2
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀,
      let L := k * T
      ∀ (m : ℕ) (U : ℕ → Bool),
        (if L ≤ m then
          (∑ i ∈ range (m - L + 1),
            if windowFrac U L i ≤ d₁ then normalWindowCost β G (windowWord U i L) else 0) /
              (L : ℝ)
        else 0) ≤
          ρ * (m : ℝ) + C_star * (windowSqSum U m T - windowSqSum U m L) := by
  dsimp only
  let d₁ := (d₀ + θ) / 2
  let C_star := C_G / (θ - d₁) ^ 2
  have hgap : d₁ < θ := by dsimp [d₁]; linarith
  have hCstar : 0 ≤ C_star := by dsimp [C_star]; positivity
  obtain ⟨k₀, hk₀, hgrow⟩ := normalWindowCost_le_of_growth hβ hG growth hT hρ
  refine ⟨k₀, hk₀, fun k hk m U => ?_⟩
  let L := k * T
  have hkpos : 0 < k := hk₀.trans_le hk
  have hLpos : 0 < L := Nat.mul_pos hkpos hT
  have hLposR : (0 : ℝ) < L := Nat.cast_pos.mpr hLpos
  have hkposR : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos
  have hTposR : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  split_ifs with hLm
  · -- Pointwise bound for each window `i ∈ range (m - L + 1)`.
    have hpt (i : ℕ) :
        (if windowFrac U L i ≤ d₁ then normalWindowCost β G (windowWord U i L) else 0) / (L : ℝ) ≤
          ρ + C_star *
            ((∑ j : Fin k, (windowFrac U T (i + j.val * T)) ^ 2) / (k : ℝ) -
              (windowFrac U L i) ^ 2) := by
      let y : Fin k → ℝ := fun j => windowFrac U T (i + j.val * T)
      have havg : (∑ j : Fin k, y j) / (k : ℝ) = windowFrac U L i :=
        (windowFrac_mul_eq_avg U k T i).symm
      have hvar_nonneg : 0 ≤ (∑ j : Fin k, (y j) ^ 2) / (k : ℝ) - (windowFrac U L i) ^ 2 := by
        rw [← havg]
        have hsq : 0 ≤ ∑ j : Fin k, (y j - (∑ r : Fin k, y r) / (k : ℝ)) ^ 2 :=
          sum_nonneg fun _ _ => sq_nonneg _
        have hvar_eq : ∑ j : Fin k, (y j - (∑ r : Fin k, y r) / (k : ℝ)) ^ 2 =
            (∑ j : Fin k, (y j) ^ 2) - (k : ℝ) * ((∑ r : Fin k, y r) / (k : ℝ)) ^ 2 := by
          simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum,
            ← sum_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hk_ne : (k : ℝ) ≠ 0 := hkposR.ne'
          field_simp [hk_ne]
          ring
        rw [hvar_eq] at hsq
        rw [sub_nonneg, le_div_iff₀ hkposR]
        linarith
      split_ifs with hnorm
      · -- Zero out every `T`-block with exception fraction `> θ`.
        let bad : Finset (Fin k) := univ.filter fun j : Fin k => θ < y j
        let w : Fin L → Bool := windowWord U i L
        let w' : Fin L → Bool := fun t =>
          if θ < y ⟨t.val / T, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact t.isLt)⟩ then
            false
          else
            w t
        have hbad_bound : (bad.card : ℝ) / (k : ℝ) ≤
            ((∑ j : Fin k, (y j) ^ 2) / (k : ℝ) - (windowFrac U L i) ^ 2) / (θ - d₁) ^ 2 := by
          have hb := bad_window_fraction_le_variance hkpos y hgap (by rwa [havg])
          simpa only [bad, havg] using hb
        have hham : hammingCount w w' ≤ bad.card * T := by
          unfold hammingCount
          have hsub : (univ.filter fun t : Fin L => w t ≠ w' t) ⊆
              bad.biUnion (fun j => univ.filter fun t : Fin L => t.val / T = j.val) := by
            intro t ht
            have hne := (mem_filter.mp ht).2
            let j : Fin k := ⟨t.val / T, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact t.isLt)⟩
            have hjbad : j ∈ bad := by
              rw [mem_filter]
              refine ⟨mem_univ _, ?_⟩
              by_contra hnot
              exact hne (by simp [w', j, hnot])
            exact mem_biUnion.mpr ⟨j, hjbad, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
          refine (card_le_card hsub).trans ((card_biUnion_le).trans ?_)
          calc
            ∑ j ∈ bad, (univ.filter fun t : Fin L => t.val / T = j.val).card
                ≤ ∑ _j ∈ bad, T := by
              refine sum_le_sum fun j _ => ?_
              have hinj : Set.InjOn (fun t : Fin L => t.val % T)
                  (↑(univ.filter fun t : Fin L => t.val / T = j.val) : Set (Fin L)) := by
                intro t₁ ht₁ t₂ ht₂ hmod
                have h1 := (mem_filter.mp ht₁).2
                have h2 := (mem_filter.mp ht₂).2
                dsimp only at hmod
                apply Fin.ext
                have hd1 := Nat.div_add_mod t₁.val T
                have hd2 := Nat.div_add_mod t₂.val T
                rw [h1] at hd1
                rw [h2] at hd2
                linarith
              calc
                (univ.filter fun t : Fin L => t.val / T = j.val).card
                    = ((univ.filter fun t : Fin L => t.val / T = j.val).image
                        (fun t : Fin L => t.val % T)).card :=
                  (card_image_of_injOn hinj).symm
                _ ≤ (range T).card := card_le_card fun r hr => by
                  obtain ⟨t, _, rfl⟩ := mem_image.mp hr
                  exact mem_range.mpr (Nat.mod_lt _ hT)
                _ = T := card_range T
            _ = bad.card * T := by simp
        have hw'_ok : ∀ j : Fin k,
            ((∑ r : Fin T, if w' ⟨j.val * T + r.val,
                (Nat.add_lt_add_left r.isLt _).trans_le
                  (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ j.isLt)⟩
                then (1 : ℕ) else 0 : ℕ) : ℝ) ≤ θ * (T : ℝ) := by
          intro j
          have hdiv (r : Fin T) : (j.val * T + r.val) / T = j.val := by
            rw [mul_comm j.val T, Nat.mul_add_div hT, Nat.div_eq_of_lt r.isLt, add_zero]
          have hfin (r : Fin T) (h : (j.val * T + r.val) / T < k) :
              (⟨(j.val * T + r.val) / T, h⟩ : Fin k) = j := Fin.ext (hdiv r)
          by_cases hj : θ < y j
          · have hzero : ∀ r : Fin T, w' ⟨j.val * T + r.val,
                (Nat.add_lt_add_left r.isLt _).trans_le
                  (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ j.isLt)⟩ = false := by
              intro r
              dsimp only [w']
              rw [hfin r, if_pos hj]
            simp only [hzero, Bool.false_eq_true, if_false, sum_const_zero, Nat.cast_zero]
            have hθ : 0 ≤ θ := (windowFrac_nonneg U L i).trans (hnorm.trans hgap.le)
            positivity
          · have hnot : y j ≤ θ := le_of_not_gt hj
            have heq : ∀ r : Fin T, w' ⟨j.val * T + r.val,
                (Nat.add_lt_add_left r.isLt _).trans_le
                  (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ j.isLt)⟩ =
                U (i + j.val * T + r.val) := by
              intro r
              dsimp only [w', w, windowWord]
              rw [hfin r, if_neg hj, Nat.add_assoc]
            simp only [heq]
            have hsum : (∑ r : Fin T, if U (i + j.val * T + r.val) = true then (1 : ℕ) else 0) =
                windowTrueCount U T (i + j.val * T) := by
              unfold windowTrueCount
              rw [card_filter]
              exact Fin.sum_univ_eq_sum_range (fun t => if U (i + j.val * T + t) = true then 1 else 0) T
            rw [hsum]
            have := (div_le_iff₀ hTposR).mp hnot
            simpa only [y, windowFrac] using this
        have hP' : normalWindowCost β G w' ≤ ρ * (L : ℝ) := hgrow k hk w' hw'_ok
        have hP : normalWindowCost β G w ≤ ρ * (L : ℝ) + C_G * ((bad.card * T : ℕ) : ℝ) := by
          refine (normalWindowCost_le_of_hamming hβ hG hCG hdiff w w').trans ?_
          have hhamR : (hammingCount w w' : ℝ) ≤ ((bad.card * T : ℕ) : ℝ) := by
            exact_mod_cast hham
          nlinarith
        have hdiv_le : normalWindowCost β G w / (L : ℝ) ≤
            ρ + C_G * ((bad.card : ℝ) / (k : ℝ)) := by
          rw [div_le_iff₀ hLposR]
          have hcalc : (ρ + C_G * ((bad.card : ℝ) / (k : ℝ))) * (L : ℝ) =
              ρ * (L : ℝ) + C_G * ((bad.card * T : ℕ) : ℝ) := by
            dsimp only [L]
            push_cast
            field_simp [hkposR.ne']
          linarith
        refine hdiv_le.trans ?_
        have hmul := mul_le_mul_of_nonneg_left hbad_bound hCG
        have heq : C_G * (((∑ j : Fin k, (y j) ^ 2) / (k : ℝ) - (windowFrac U L i) ^ 2) /
            (θ - d₁) ^ 2) =
            C_star * ((∑ j : Fin k, (y j) ^ 2) / (k : ℝ) - (windowFrac U L i) ^ 2) := by
          dsimp only [C_star]; ring
        linarith
      · rw [zero_div]
        exact add_nonneg hρ.le (mul_nonneg hCstar hvar_nonneg)
    -- Sum pointwise bounds over `i ∈ range (m - L + 1)`.
    rw [sum_div]
    refine (sum_le_sum fun i _ => hpt i).trans ?_
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, sum_sub_distrib]
    have hcard_le : ((m - L + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (show m - L + 1 ≤ m by omega)
    have hρ_term : ((m - L + 1 : ℕ) : ℝ) * ρ ≤ ρ * (m : ℝ) := by nlinarith
    have hBL : ∑ i ∈ range (m - L + 1), (windowFrac U L i) ^ 2 = windowSqSum U m L := by
      unfold windowSqSum; rw [if_pos hLm]
    have hTm : T ≤ m := (Nat.le_mul_of_pos_left T hkpos).trans hLm
    have hBT_sum : (∑ i ∈ range (m - L + 1),
        (∑ j : Fin k, (windowFrac U T (i + j.val * T)) ^ 2) / (k : ℝ)) ≤
        windowSqSum U m T := by
      rw [← sum_div, sum_comm]
      have hsingle (j : Fin k) :
          ∑ i ∈ range (m - L + 1), (windowFrac U T (i + j.val * T)) ^ 2 ≤ windowSqSum U m T := by
        unfold windowSqSum
        rw [if_pos hTm]
        let f : ℕ ↪ ℕ := ⟨fun i => i + j.val * T, fun _ _ h => Nat.add_right_cancel h⟩
        have hsub : (range (m - L + 1)).map f ⊆ range (m - T + 1) := by
          intro t ht
          obtain ⟨i, hi, rfl⟩ := mem_map.mp ht
          have hi' := mem_range.mp hi
          have hjT : j.val * T + T ≤ L := by
            dsimp only [L]
            rw [← Nat.succ_mul]
            exact Nat.mul_le_mul_right T j.isLt
          have hLm' : L ≤ m := hLm
          have hTm' : T ≤ m := hTm
          rw [mem_range]
          change i + j.val * T < m - T + 1
          omega
        calc
          ∑ i ∈ range (m - L + 1), (windowFrac U T (i + j.val * T)) ^ 2
              = ∑ t ∈ (range (m - L + 1)).map f, (windowFrac U T t) ^ 2 := by
            rw [sum_map]; rfl
          _ ≤ ∑ t ∈ range (m - T + 1), (windowFrac U T t) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
      rw [div_le_iff₀ hkposR]
      calc
        ∑ j : Fin k, ∑ i ∈ range (m - L + 1), (windowFrac U T (i + j.val * T)) ^ 2
            ≤ ∑ _j : Fin k, windowSqSum U m T := sum_le_sum fun j _ => hsingle j
        _ = windowSqSum U m T * (k : ℝ) := by simp [mul_comm]
    rw [hBL]
    nlinarith
  · -- Case `m < L`: LHS is 0, `windowSqSum U m L = 0`, RHS ≥ 0.
    have hBL : windowSqSum U m L = 0 := by unfold windowSqSum; rw [if_neg hLm]
    rw [hBL, sub_zero]
    exact add_nonneg (by positivity) (mul_nonneg hCstar (windowSqSum_nonneg U m T))

/-! ### Part 4: Offset averaging (Lemma (B)) and length averaging (Lemma (C)) -/

/-- Starting indices of all complete length-`L` subwindows of `[0, m)` at grid offset `r`. -/
def offsetWindowStarts (m L r : ℕ) : Finset ℕ :=
  (range ((m - r) / L)).image (fun q => r + q * L)

theorem offsetWindowStarts_subset {m L r : ℕ} :
    ∀ i ∈ offsetWindowStarts m L r, i + L ≤ m := by
  intro i hi
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hi
  have hq' : q + 1 ≤ (m - r) / L := mem_range.mp hq
  have hmul : (q + 1) * L ≤ m - r :=
    (Nat.mul_le_mul_right L hq').trans (Nat.div_mul_le_self (m - r) L)
  have hrm : r ≤ m := by
    by_contra h
    have : m - r = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_ge h)
    rw [this, Nat.zero_div] at hq'
    omega
  rw [Nat.succ_mul] at hmul
  omega

/-- Summing over all offsets `r ∈ range L` and all complete length-`L` windows at offset `r`
visits every valid starting index `i ∈ [0, m - L]` exactly once. -/
theorem sum_offsetWindowStarts (m : ℕ) {L : ℕ} (hL : 0 < L) (f : ℕ → ℝ) :
    (∑ r ∈ range L, ∑ i ∈ offsetWindowStarts m L r, f i) =
      if L ≤ m then ∑ i ∈ range (m - L + 1), f i else 0 := by
  split_ifs with hLm
  · have hdisj : (range L : Set ℕ).PairwiseDisjoint (offsetWindowStarts m L) := by
      intro r₁ hr₁ r₂ hr₂ hne
      change Disjoint (offsetWindowStarts m L r₁) (offsetWindowStarts m L r₂)
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      obtain ⟨q₁, _, rfl⟩ := mem_image.mp hi₁
      obtain ⟨q₂, _, heq⟩ := mem_image.mp hi₂
      have hmod1 : (r₁ + q₁ * L) % L = r₁ := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (mem_range.mp hr₁)]
      have hmod2 : (r₂ + q₂ * L) % L = r₂ := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (mem_range.mp hr₂)]
      rw [← heq] at hmod1
      exact hne (hmod1.symm.trans hmod2)
    rw [← sum_biUnion hdisj]
    refine sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [mem_biUnion, mem_range, offsetWindowStarts, mem_image]
    constructor
    · rintro ⟨r, _, q, hq, rfl⟩
      have hlt := offsetWindowStarts_subset (r + q * L) (mem_image.mpr ⟨q, mem_range.mpr hq, rfl⟩)
      omega
    · intro hi
      refine ⟨i % L, Nat.mod_lt i hL, i / L, ?_, ?_⟩
      · have hmod := Nat.mod_add_div i L
        change i / L + 1 ≤ (m - i % L) / L
        rw [Nat.le_div_iff_mul_le hL]
        have : i % L + (i / L + 1) * L = i + L := by
          rw [Nat.succ_mul, ← Nat.add_assoc, mul_comm (i / L) L, hmod]
        omega
      · rw [mul_comm, Nat.mod_add_div]
  · refine sum_eq_zero fun r hr => ?_
    have h0 : (m - r) / L = 0 := Nat.div_eq_of_lt (by omega)
    simp [offsetWindowStarts, h0]

/-- **Audit Lemma (B)**: Offset-averaged normal-window cost when each subwindow's actual
environment `W i` differs from the fixed auxiliary word `U[i, i+L)` in at most `R₀` sites. -/
theorem normalWindowCost_offsetAvg_le {β d₀ θ C_G : ℝ} (hβ : 0 < β)
    (hd₀θ : d₀ < θ) {G : Bool → ℝ → ℝ} (hG : ∀ b, Potential (G b))
    (hCG : 0 ≤ C_G) (hdiff : ∀ x : ℝ, |G true x - G false x| ≤ C_G)
    (growth : TwoPotentialGrowth β θ G) {T : ℕ} (hT : 0 < T) {ρ : ℝ} (hρ : 0 < ρ) :
    let d₁ := (d₀ + θ) / 2
    let C_star := C_G / (θ - d₁) ^ 2
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀,
      let L := k * T
      ∀ (R₀ m : ℕ), (R₀ : ℝ) ≤ (d₁ - d₀) * (L : ℝ) →
        ∀ (U : ℕ → Bool) (W : ℕ → Fin L → Bool),
          (∀ i, i + L ≤ m → hammingCount (W i) (windowWord U i L) ≤ R₀) →
          (∑ r ∈ range L, ∑ i ∈ offsetWindowStarts m L r,
              if wordTrueFrac (W i) ≤ d₀ then normalWindowCost β G (W i) else 0) / (L : ℝ) ≤
            ρ * (m : ℝ) + C_star * (windowSqSum U m T - windowSqSum U m L) +
              C_G * (R₀ : ℝ) * (m : ℝ) / (L : ℝ) := by
  dsimp only
  let d₁ := (d₀ + θ) / 2
  let C_star := C_G / (θ - d₁) ^ 2
  obtain ⟨k₀, hk₀, hA⟩ := normalWindowCost_windowSum_le hβ hd₀θ hG hCG hdiff growth hT hρ
  refine ⟨k₀, hk₀, fun k hk R₀ m hR₀L U W hW => ?_⟩
  let L := k * T
  have hLpos : 0 < L := Nat.mul_pos (hk₀.trans_le hk) hT
  have hLposR : (0 : ℝ) < L := Nat.cast_pos.mpr hLpos
  rw [sum_offsetWindowStarts m hLpos]
  have hA' := hA k hk m U
  split_ifs with hLm
  · have hstep (i : ℕ) (hi : i ∈ range (m - L + 1)) :
        (if wordTrueFrac (W i) ≤ d₀ then normalWindowCost β G (W i) else 0) ≤
          (if windowFrac U L i ≤ d₁ then normalWindowCost β G (windowWord U i L) else 0) +
            C_G * (R₀ : ℝ) := by
      have hiL : i + L ≤ m := by have := mem_range.mp hi; omega
      have hham := hW i hiL
      split_ifs with hnorm hUnorm
      · refine (normalWindowCost_le_of_hamming hβ hG hCG hdiff (W i) (windowWord U i L)).trans ?_
        have hhamR : (hammingCount (W i) (windowWord U i L) : ℝ) ≤ (R₀ : ℝ) := by
          exact_mod_cast hham
        have := mul_le_mul_of_nonneg_left hhamR hCG
        linarith
      · exfalso
        apply hUnorm
        -- Count of `true` in `U[i, i+L)` is at most count in `W i` plus `hammingCount`.
        have hcnt : windowTrueCount U L i ≤
            (univ.filter fun j : Fin L => W i j = true).card + hammingCount (W i) (windowWord U i L) := by
          unfold windowTrueCount hammingCount
          have heq : ((range L).filter fun t => U (i + t) = true).card =
              (univ.filter fun j : Fin L => windowWord U i L j = true).card := by
            rw [card_filter, card_filter]
            exact (Fin.sum_univ_eq_sum_range (fun t => if U (i + t) = true then 1 else 0) L).symm
          rw [heq]
          calc
            (univ.filter fun j : Fin L => windowWord U i L j = true).card
                ≤ ((univ.filter fun j : Fin L => W i j = true) ∪
                    (univ.filter fun j : Fin L => W i j ≠ windowWord U i L j)).card := by
              refine card_le_card fun j hj => ?_
              rw [mem_union, mem_filter, mem_filter]
              by_cases he : W i j = windowWord U i L j
              · exact Or.inl ⟨mem_univ _, he.trans (mem_filter.mp hj).2⟩
              · exact Or.inr ⟨mem_univ _, he⟩
            _ ≤ _ := card_union_le _ _
        have hcntR : (windowTrueCount U L i : ℝ) ≤
            ((univ.filter fun j : Fin L => W i j = true).card : ℝ) + (R₀ : ℝ) := by
          exact_mod_cast hcnt.trans (Nat.add_le_add_left hham _)
        unfold windowFrac
        rw [div_le_iff₀ hLposR]
        have hWcnt : ((univ.filter fun j : Fin L => W i j = true).card : ℝ) ≤ d₀ * (L : ℝ) :=
          (div_le_iff₀ hLposR).mp hnorm
        dsimp only [d₁] at *
        linarith
      · exact add_nonneg (normalWindowCost_nonneg _ _ _) (by positivity)
      · exact add_nonneg le_rfl (by positivity)
    have hsum_le :
        (∑ i ∈ range (m - L + 1),
            if wordTrueFrac (W i) ≤ d₀ then normalWindowCost β G (W i) else 0) / (L : ℝ) ≤
          (∑ i ∈ range (m - L + 1),
            if windowFrac U L i ≤ d₁ then normalWindowCost β G (windowWord U i L) else 0) / (L : ℝ) +
          C_G * (R₀ : ℝ) * (m : ℝ) / (L : ℝ) := by
      have hs := sum_le_sum hstep
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hs
      have hcard : ((m - L + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (show m - L + 1 ≤ m by omega)
      have hdiv := div_le_div_of_nonneg_right hs hLposR.le
      rw [add_div] at hdiv
      have htail : ((m - L + 1 : ℕ) : ℝ) * (C_G * (R₀ : ℝ)) / (L : ℝ) ≤
          C_G * (R₀ : ℝ) * (m : ℝ) / (L : ℝ) := by
        apply div_le_div_of_nonneg_right _ hLposR.le
        nlinarith [mul_nonneg hCG (Nat.cast_nonneg R₀)]
      linarith
    rw [if_pos hLm] at hA'
    linarith
  · rw [zero_div]
    rw [if_neg hLm] at hA'
    exact add_nonneg hA' (by positivity)

/-- **Audit Lemma (C)**: Given `ρ > 0`, `J ≥ 1`, and a minimum length `L_min`, there is a
finite sequence of `J` window lengths `Ls : Fin J → ℕ` (all `≥ L_min`) whose telescoping
average kills the variance term to `C_* / J` uniformly over all `m` and `U`. -/
theorem exists_windowLengths_avg_le {β d₀ θ C_G : ℝ} (hβ : 0 < β)
    (hd₀θ : d₀ < θ) {G : Bool → ℝ → ℝ} (hG : ∀ b, Potential (G b))
    (hCG : 0 ≤ C_G) (hdiff : ∀ x : ℝ, |G true x - G false x| ≤ C_G)
    (growth : TwoPotentialGrowth β θ G) {ρ : ℝ} (hρ : 0 < ρ)
    {J : ℕ} (hJ : 0 < J) (R₀ L_min : ℕ) (hLmin_pos : 0 < L_min)
    (hR₀L : (R₀ : ℝ) ≤ ((d₀ + θ) / 2 - d₀) * (L_min : ℝ)) :
    let d₁ := (d₀ + θ) / 2
    let C_star := C_G / (θ - d₁) ^ 2
    ∃ Ls : Fin J → ℕ, (∀ j : Fin J, L_min ≤ Ls j) ∧
      ∀ (m : ℕ) (U : ℕ → Bool) (W : (j : Fin J) → ℕ → Fin (Ls j) → Bool),
        (∀ j i, i + Ls j ≤ m → hammingCount (W j i) (windowWord U i (Ls j)) ≤ R₀) →
        (∑ j : Fin J,
          (∑ r ∈ range (Ls j), ∑ i ∈ offsetWindowStarts m (Ls j) r,
            if wordTrueFrac (W j i) ≤ d₀ then normalWindowCost β G (W j i) else 0) /
              (Ls j : ℝ)) / (J : ℝ) ≤
          (m : ℝ) * (ρ + C_star / (J : ℝ) + C_G * (R₀ : ℝ) / (L_min : ℝ)) := by
  dsimp only
  let d₁ := (d₀ + θ) / 2
  let C_star := C_G / (θ - d₁) ^ 2
  have hgap : 0 < d₁ - d₀ := by dsimp [d₁]; linarith
  have hCstar : 0 ≤ C_star := by dsimp [C_star]; positivity
  -- Build a chain `L_seq 0 = 1`, `L_seq (j+1) = k_{j+1} * L_seq j` recursively.
  have hstep : ∀ T : ℕ, 0 < T →
      ∃ L : ℕ, L_min ≤ L ∧
        ∀ (m : ℕ) (U : ℕ → Bool) (W : ℕ → Fin L → Bool),
          (∀ i, i + L ≤ m → hammingCount (W i) (windowWord U i L) ≤ R₀) →
          (∑ r ∈ range L, ∑ i ∈ offsetWindowStarts m L r,
              if wordTrueFrac (W i) ≤ d₀ then normalWindowCost β G (W i) else 0) / (L : ℝ) ≤
            ρ * (m : ℝ) + C_star * (windowSqSum U m T - windowSqSum U m L) +
              C_G * (R₀ : ℝ) * (m : ℝ) / (L : ℝ) := by
    intro T hT
    obtain ⟨k₀, hk₀, hB⟩ := normalWindowCost_offsetAvg_le hβ hd₀θ hG hCG hdiff growth hT hρ
    let k := max k₀ L_min
    have hk : k₀ ≤ k := le_max_left _ _
    have hLmin_le : L_min ≤ k * T :=
      (le_max_right k₀ L_min).trans (Nat.le_mul_of_pos_right k hT)
    have hR₀_le : (R₀ : ℝ) ≤ (d₁ - d₀) * ((k * T : ℕ) : ℝ) :=
      hR₀L.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hLmin_le) hgap.le)
    exact ⟨k * T, hLmin_le, fun m U W hW => hB k hk R₀ m hR₀_le U W hW⟩
  -- Construct the chain of length `J + 1` via `Nat.rec`.
  let nextL : ℕ → ℕ := fun T =>
    if hT : 0 < T then Classical.choose (hstep T hT) else 1
  let Lchain : ℕ → ℕ := fun n => Nat.rec 1 (fun _ prev => nextL prev) n
  have hLchain_pos : ∀ n, 0 < Lchain n := by
    intro n
    induction n with
    | zero => exact Nat.zero_lt_one
    | succ n ih =>
      show 0 < nextL (Lchain n)
      dsimp only [nextL]
      rw [dif_pos ih]
      exact hLmin_pos.trans_le (Classical.choose_spec (hstep (Lchain n) ih)).1
  have hchain_spec (n : ℕ) :
      L_min ≤ Lchain (n + 1) ∧
        ∀ (m : ℕ) (U : ℕ → Bool) (W : ℕ → Fin (Lchain (n + 1)) → Bool),
          (∀ i, i + Lchain (n + 1) ≤ m → hammingCount (W i) (windowWord U i (Lchain (n + 1))) ≤ R₀) →
          (∑ r ∈ range (Lchain (n + 1)), ∑ i ∈ offsetWindowStarts m (Lchain (n + 1)) r,
              if wordTrueFrac (W i) ≤ d₀ then normalWindowCost β G (W i) else 0) /
                (Lchain (n + 1) : ℝ) ≤
            ρ * (m : ℝ) + C_star * (windowSqSum U m (Lchain n) - windowSqSum U m (Lchain (n + 1))) +
              C_G * (R₀ : ℝ) * (m : ℝ) / (Lchain (n + 1) : ℝ) := by
    have hEq : Lchain (n + 1) = Classical.choose (hstep (Lchain n) (hLchain_pos n)) := by
      show nextL (Lchain n) = _
      dsimp only [nextL]
      rw [dif_pos (hLchain_pos n)]
    rw [hEq]
    exact Classical.choose_spec (hstep (Lchain n) (hLchain_pos n))
  let Ls : Fin J → ℕ := fun j => Lchain (j.val + 1)
  refine ⟨Ls, fun j => (hchain_spec j.val).1, fun m U W hW => ?_⟩
  have hbound (j : Fin J) :
      (∑ r ∈ range (Ls j), ∑ i ∈ offsetWindowStarts m (Ls j) r,
          if wordTrueFrac (W j i) ≤ d₀ then normalWindowCost β G (W j i) else 0) /
            (Ls j : ℝ) ≤
        ρ * (m : ℝ) +
          C_star * (windowSqSum U m (Lchain j.val) - windowSqSum U m (Lchain (j.val + 1))) +
          C_G * (R₀ : ℝ) * (m : ℝ) / (L_min : ℝ) := by
    have hspec := hchain_spec j.val
    have hB := hspec.2 m U (W j) (hW j)
    refine hB.trans ?_
    have hLmin_le : (L_min : ℝ) ≤ (Ls j : ℝ) := by exact_mod_cast hspec.1
    have htail : C_G * (R₀ : ℝ) * (m : ℝ) / (Ls j : ℝ) ≤
        C_G * (R₀ : ℝ) * (m : ℝ) / (L_min : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hLmin_pos) hLmin_le
    linarith
  have hsum := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin J))) => hbound j
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, nsmul_eq_mul, ← mul_sum] at hsum
  have htel : (∑ j : Fin J,
      (windowSqSum U m (Lchain j.val) - windowSqSum U m (Lchain (j.val + 1)))) =
      windowSqSum U m (Lchain 0) - windowSqSum U m (Lchain J) := by
    rw [Fin.sum_univ_eq_sum_range (fun n => windowSqSum U m (Lchain n) - windowSqSum U m (Lchain (n + 1)))]
    exact window_variance_telescope (fun n => windowSqSum U m (Lchain n)) J
  rw [htel] at hsum
  have hdiff_le : windowSqSum U m (Lchain 0) - windowSqSum U m (Lchain J) ≤ (m : ℝ) := by
    linarith [windowSqSum_le U m (Lchain 0), windowSqSum_nonneg U m (Lchain J)]
  have hJposR : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  rw [div_le_iff₀ hJposR]
  have hmul := mul_le_mul_of_nonneg_left hdiff_le hCstar
  have hcalc : (m : ℝ) * (ρ + C_star / (J : ℝ) + C_G * (R₀ : ℝ) / (L_min : ℝ)) * (J : ℝ) =
      (J : ℝ) * (ρ * (m : ℝ)) + C_star * (m : ℝ) +
        (J : ℝ) * (C_G * (R₀ : ℝ) * (m : ℝ) / (L_min : ℝ)) := by
    field_simp [hJposR.ne']
  linarith

/-! ### Part 5: Width-1 cell entropy bound for a fixed environment word `w` -/

/-- Cell entropy estimate for a fixed environment word `w : Fin L → Bool` when the real
starting point is confined to an interval `[v, v + 1]` of width 1. Notice there is no
`log(M + 2)` term and no `L ≥ L₀` threshold; the integral term is exact `normalWindowCost β G w`. -/
theorem rounded_orbit_entropy_le_of_normalWindowCost {β : ℝ} (hβ : 1 < β)
    {G : Bool → ℝ → ℝ} (hG : ∀ b, Potential (G b))
    {L_lip : ℝ≥0} (hL : ∀ b, LipschitzWith L_lip (G b))
    {L : ℕ} (w : Fin L → Bool) (v α : ℝ)
    {Ω : Type*} (I : Finset Ω) (p x : Ω → ℝ)
    (hp : ∀ ω ∈ I, 0 ≤ p ω) (hp₁ : ∑ ω ∈ I, p ω = 1)
    (hx : ∀ ω ∈ I, v ≤ x ω ∧ x ω ≤ v + 1) :
    FiniteInformation.entropy I p (fun ω (j : Fin (L + 1)) => rounded β α (x ω) j) ≤
      (∑ ω ∈ I, p ω * orbitCost β G w (x ω)) +
        (L_lip : ℝ) / (β - 1) + normalWindowCost β G w +
        Real.log 3 + Real.log ((L : ℝ) + 2) := by
  let R := β ^ L
  have hβ₀ : 0 < β := zero_lt_one.trans hβ
  have hR : 0 < R := pow_pos hβ₀ _
  have hR₁ : 1 ≤ R := one_le_pow₀ hβ.le
  let F := orbitCost β G w
  let f (t : ℝ) := Real.exp (-F t)
  have hcont : Continuous f :=
    Real.continuous_exp.comp (continuous_orbitCost (fun b => (hG b).smooth.continuous) w).neg
  have hpos (t : ℝ) : 0 < f t := Real.exp_pos _
  let k₀ := ⌊R * v⌋
  let k₁ := ⌊R * (v + 1)⌋
  have hk : k₀ ≤ k₁ := Int.floor_mono (mul_le_mul_of_nonneg_left (by linarith) hR.le)
  let N := (k₁ - k₀).toNat + 1
  let lo (i : ℕ) : ℝ := ((k₀ : ℝ) + i) / R
  let J := range N
  let cell (ω : Ω) := (⌊R * x ω⌋ - k₀).toNat
  let wt (i : ℕ) := R * (∫ t in lo i..lo (i + 1), f t)
  let Z := ∑ i ∈ J, wt i
  let y (ω : Ω) (j : Fin (L + 1)) := rounded β α (x ω) j
  let V : ℝ := (L_lip : ℝ) / (β - 1)
  have hcellK (ω : Ω) (hω : ω ∈ I) : (cell ω : ℤ) = ⌊R * x ω⌋ - k₀ := by
    apply Int.toNat_of_nonneg
    exact sub_nonneg.mpr (Int.floor_mono (mul_le_mul_of_nonneg_left (hx ω hω).1 hR.le))
  have hcell (ω : Ω) (hω : ω ∈ I) : cell ω ∈ J := by
    apply mem_range.mpr (Nat.lt_succ_of_le ?_)
    exact Int.toNat_le_toNat (sub_le_sub_right (Int.floor_mono
      (mul_le_mul_of_nonneg_left (hx ω hω).2 hR.le)) _)
  have hspan (ω : Ω) (hω : ω ∈ I) :
      lo (cell ω) ≤ x ω ∧ x ω < lo (cell ω) + R⁻¹ := by
    have he : ((cell ω : ℕ) : ℝ) = (⌊R * x ω⌋ : ℝ) - k₀ := by
      exact_mod_cast hcellK ω hω
    dsimp [lo]
    rw [he, add_sub_cancel, div_le_iff₀ hR, mul_comm (x ω)]
    exact ⟨Int.floor_le _, by
      rw [← one_div, ← add_div, lt_div_iff₀ hR, mul_comm (x ω)]
      exact Int.lt_floor_add_one _⟩
  have hwidth (i : ℕ) : lo (i + 1) = lo i + R⁻¹ := by
    simp only [lo, Nat.cast_add, Nat.cast_one, ← one_div, ← add_div]
    ring
  have hloadj (i : ℕ) : lo i < lo (i + 1) := by
    rw [hwidth]; exact lt_add_of_pos_right _ (inv_pos.mpr hR)
  have hwt (i : ℕ) : 0 < wt i :=
    mul_pos hR (intervalIntegral.intervalIntegral_pos_of_pos (hcont.intervalIntegrable _ _) hpos (hloadj i))
  have hJ : J.Nonempty := ⟨0, mem_range.mpr (Nat.succ_pos _)⟩
  have hZ : 0 < Z := sum_pos (fun i _ => hwt i) hJ
  have hpoint (ω : Ω) (hω : ω ∈ I) : Real.exp (-F (x ω) - V) ≤ wt (cell ω) := by
    obtain ⟨hl, hr⟩ := hspan ω hω
    have hlower (t : ℝ) (ht : t ∈ Set.Icc (lo (cell ω)) (lo (cell ω + 1))) :
        Real.exp (-F (x ω) - V) ≤ f t := by
      apply Real.exp_le_exp.mpr
      have ht' := ht.2
      rw [hwidth] at ht'
      have hd : |t - x ω| ≤ R⁻¹ := abs_le.mpr ⟨by linarith [ht.1], by linarith⟩
      have hh := orbitCost_oscillation hβ hL w hd
      linarith only [(abs_le.mp hh).2]
    have hi := intervalIntegral.integral_mono_on (μ := volume) (hloadj (cell ω)).le
      (continuous_const.intervalIntegrable _ _) (hcont.intervalIntegrable _ _) hlower
    rw [intervalIntegral.integral_const, hwidth, add_sub_cancel_left, smul_eq_mul] at hi
    have h := mul_le_mul_of_nonneg_left hi hR.le
    rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul] at h
    simpa only [wt, hwidth] using h
  have hsum : Z ≤ 3 * Real.exp (normalWindowCost β G w) := by
    have hZeq : Z = R * (∫ t in lo 0..lo N, f t) := by
      unfold Z J wt
      rw [← mul_sum, intervalIntegral.sum_integral_adjacent_intervals
        (fun _ _ => hcont.intervalIntegrable _ _)]
    have hN : (N : ℝ) = (k₁ : ℝ) - k₀ + 1 := by
      have h := Int.toNat_of_nonneg (sub_nonneg.mpr hk)
      simp only [N, Nat.cast_add, Nat.cast_one]
      exact congrArg (· + 1) (by exact_mod_cast h)
    have hend : lo N ≤ lo 0 + 3 := by
      simp only [lo, Nat.cast_zero, add_zero, hN]
      have hkl := Int.lt_floor_add_one (R * v)
      have hkh := Int.floor_le (R * (v + 1))
      rw [div_le_iff₀ hR, add_mul, div_mul_cancel₀ _ hR.ne']
      nlinarith only [hkl, hkh, hR₁]
    have hlow : lo 0 ≤ lo N := by dsimp [lo]; gcongr; positivity
    have hi := intervalIntegral.integral_mono_interval (μ := volume) le_rfl hlow hend
      (ae_of_all _ fun t => (hpos t).le) (hcont.intervalIntegrable _ _)
    let u (j : ℕ) := lo 0 + j
    have htel : (∑ j ∈ range 3, ∫ t in u j..u (j + 1), f t) =
        ∫ t in lo 0..lo 0 + 3, f t := by
      simpa only [u, Nat.cast_zero, add_zero, Nat.cast_ofNat] using
        (intervalIntegral.sum_integral_adjacent_intervals (a := u) (n := 3)
          (f := f) (fun _ _ => hcont.intervalIntegrable _ _))
    rw [hZeq]
    refine (mul_le_mul_of_nonneg_left hi hR.le).trans ?_
    rw [← htel, mul_sum]
    calc
      _ ≤ ∑ _j ∈ range 3, Real.exp (normalWindowCost β G w) := by
        refine sum_le_sum fun j _ => ?_
        have hh : ∫ t in u j..u (j + 1), f t ≤ ∫ t in u j - 2..u j + 2, f t :=
          intervalIntegral.integral_mono_interval (by linarith)
            (by dsimp [u]; push_cast; linarith) (by dsimp [u]; push_cast; linarith)
            (ae_of_all _ fun t => (hpos t).le) (hcont.intervalIntegrable _ _)
        exact (mul_le_mul_of_nonneg_left hh hR.le).trans
          (normalWindowIntegral_le_exp_cost hβ₀ hG w (u j))
      _ = 3 * Real.exp (normalWindowCost β G w) := by simp
  have hlogZ : Real.log Z ≤ Real.log 3 + normalWindowCost β G w := by
    have hh := Real.log_le_log hZ hsum
    rwa [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (Real.exp_pos _).ne', Real.log_exp] at hh
  have hEnt := FiniteInformation.entropy_le_gibbs_weight I p cell J wt hcell hp
    (fun i _ => hwt i) hJ
  rw [hp₁, one_mul] at hEnt
  have hEnt' : FiniteInformation.entropy I p cell ≤
      (∑ ω ∈ I, p ω * F (x ω)) + V + normalWindowCost β G w + Real.log 3 := by
    have hC : (∑ ω ∈ I, p ω * (-Real.log (wt (cell ω)))) ≤
        (∑ ω ∈ I, p ω * F (x ω)) + V := by
      rw [← show (∑ ω ∈ I, p ω * V) = V by rw [← sum_mul, hp₁, one_mul], ← sum_add_distrib]
      refine sum_le_sum fun ω hω => ?_
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (hp ω hω)
      have h := Real.log_le_log (Real.exp_pos _) (hpoint ω hω)
      rw [Real.log_exp] at h
      linarith only [h]
    linarith only [hEnt, hC, hlogZ]
  -- Within each `β^(-L)` cell, the rounded orbit word `y` takes at most `L + 2` values.
  have hcond : FiniteInformation.condEntropy I p y cell ≤ Real.log ((L : ℝ) + 2) := by
    let _ : DecidableEq ℕ := FiniteInformation.classicalEq ℕ
    unfold FiniteInformation.condEntropy
    have hcell_word (i : ℕ) (hi : i ∈ I.image cell) :
        FiniteInformation.entropy (I.filter (fun ω => cell ω = i)) p y ≤
          (∑ ω ∈ I.filter (fun ω => cell ω = i), p ω) * Real.log ((L : ℝ) + 2) := by
      let E := I.filter (fun ω => cell ω = i)
      let code (ω : Ω) := ∑ j : Fin (L + 1), (y ω j - rounded β α (lo i) j)
      have hdiff_c (ω : Ω) (hω : ω ∈ E) (j : Fin (L + 1)) :
          0 ≤ y ω j - rounded β α (lo i) j ∧ y ω j - rounded β α (lo i) j ≤ 1 := by
        have hsp := hspan ω (mem_filter.mp hω).1
        rw [(mem_filter.mp hω).2] at hsp
        let t := β ^ j.val
        have ht : 0 < t := pow_pos hβ₀ _
        have ht' : t ≤ β ^ L := pow_le_pow_right₀ hβ.le (Nat.le_of_lt_succ j.isLt)
        have h₁ : t * lo i + α ≤ t * x ω + α := by
          linarith [mul_le_mul_of_nonneg_left hsp.1 ht.le]
        have h₂ : t * x ω + α < t * lo i + α + 1 := by
          have hi' := mul_lt_mul_of_pos_left hsp.2 ht
          have hunit : t * R⁻¹ ≤ 1 := by
            rw [← div_eq_mul_inv, div_le_one hR]; exact ht'
          linarith only [hi', mul_add t (lo i) R⁻¹, hunit]
        change 0 ≤ ⌊t * x ω + α⌋ - ⌊t * lo i + α⌋ ∧ ⌊t * x ω + α⌋ - ⌊t * lo i + α⌋ ≤ 1
        have hh := Int.floor_mono h₂.le
        rw [Int.floor_add_one] at hh
        exact ⟨sub_nonneg.mpr (Int.floor_mono h₁), by omega⟩
      have hcode (ω : Ω) (hω : ω ∈ E) : code ω ∈ Finset.Icc (0 : ℤ) (L + 1 : ℕ) := by
        apply Finset.mem_Icc.mpr
        refine ⟨sum_nonneg (fun j _ => (hdiff_c ω hω j).1), ?_⟩
        calc
          code ω ≤ ∑ _j : Fin (L + 1), (1 : ℤ) := sum_le_sum (fun j _ => (hdiff_c ω hω j).2)
          _ = (L + 1 : ℕ) := by simp
      have hinj (ω : Ω) (_ : ω ∈ E) (ω' : Ω) (_ : ω' ∈ E) (heq : code ω = code ω') :
          y ω = y ω' := by
        have hmono_eq (u u' : Ω) (hxx : x u ≤ x u') (hce : code u = code u') : y u = y u' := by
          have hmono (j : Fin (L + 1)) : y u j ≤ y u' j :=
            Int.floor_mono (add_le_add_left
              (mul_le_mul_of_nonneg_left hxx (pow_nonneg hβ₀.le _)) α)
          have hs : (∑ j, (y u' j - y u j)) = 0 := by
            unfold code at hce
            simp only [sum_sub_distrib] at *
            omega
          funext j
          have hh := (sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (hmono j))).mp hs j (mem_univ j)
          omega
        rcases le_total (x ω) (x ω') with hle | hle
        · exact hmono_eq ω ω' hle heq
        · exact (hmono_eq ω' ω hle heq.symm).symm
      have hc : (Finset.Icc (0 : ℤ) (L + 1 : ℕ)).card = L + 2 := by
        rw [Int.card_Icc]
        simp only [sub_zero, ← Int.natCast_one, ← Int.natCast_add, Int.toNat_natCast]
      have hpE (ω : Ω) (hω : ω ∈ E) : 0 ≤ p ω := hp ω (mem_filter.mp hω).1
      exact (FiniteInformation.entropy_le_of_determines E p y code hpE hinj).trans (by
        have h := FiniteInformation.entropy_le_log_card E p code (Finset.Icc (0 : ℤ) (L + 1 : ℕ)) hcode hpE
        rw [hc] at h
        exact_mod_cast h)
    refine (sum_le_sum hcell_word).trans_eq ?_
    rw [← sum_mul, sum_fiberwise_of_maps_to (fun ω hω => mem_image_of_mem cell hω), hp₁, one_mul]
  have hy := FiniteInformation.entropy_le_of_determines I p y (fun ω => (cell ω, y ω))
    hp (fun _ _ _ _ h => congrArg Prod.snd h)
  rw [FiniteInformation.entropy_joint I p y cell hp] at hy
  linarith only [hy, hcond, hEnt']

end
end RationalSelfSimilarMeasures.RoundedOrbit
