import RationalSelfSimilarMeasures.Section14Main
import RationalSelfSimilarMeasures.OrbitUniformGrowth
import Mathlib.Analysis.PSeries

/-!
# Section 15.1: Equation (58) — Summability of Fractional Moments of Conditional Fourier Integrals

Given a pair of potentials `G : Bool → ℝ → ℝ` satisfying `Potential` and `TwoPotentialGrowth`,
and any `γ > 0`, there exists a single exponent `s ∈ (0, 1)` (uniform in `n`) such that
$$
  \sum_{n=0}^{\infty} \mathbb{E}_{\pi^n}\!\left[
    \left(\beta^n \int_1^\beta \exp\bigl(-(1+\gamma) F_\omega(x)\bigr)\,dx\right)^s
  \right] < \infty.
$$
This uses Equation (47) (`RoundedOrbit.twoPotential_floor_condEntropy_le` from Section 14),
Gibbs tilting over both cells and environments (see [Small moments of conditional Fourier integrals](../PROOF.md#small-moments-of-conditional-fourier-integrals)), and the uniform logarithmic
lower bound from Equation (10) (`RoundedOrbit.rounded_eventCount_eventually_ge_mul_log`).
-/

open scoped BigOperators ENNReal Classical
open Filter MeasureTheory Set Finset

namespace RationalSelfSimilarMeasures

noncomputable section

/-- The `n`-th band integral `Z_n(ω) = β^n ∫_1^β exp(-(1+γ) F_ω(x)) dx` of §15.1. -/
def twoPotentialBandIntegral (β : ℝ) (G : Bool → ℝ → ℝ) (γ : ℝ) {n : ℕ}
    (ω : Fin n → Bool) : ℝ :=
  β ^ n * ∫ x in (1 : ℝ)..β, Real.exp (-(1 + γ) * orbitCost β G ω x)

theorem twoPotentialBandIntegral_nonneg {β : ℝ} (hβ : 1 < β) (G : Bool → ℝ → ℝ)
    (γ : ℝ) {n : ℕ} (ω : Fin n → Bool) :
    0 ≤ twoPotentialBandIntegral β G γ ω := by
  unfold twoPotentialBandIntegral
  exact mul_nonneg (pow_nonneg (zero_lt_one.trans hβ).le n)
    (intervalIntegral.integral_nonneg hβ.le fun _ _ => (Real.exp_pos _).le)

private theorem continuous_twoPotential_orbitCost {β : ℝ} {G : Bool → ℝ → ℝ}
    (hG : ∀ b, Continuous (G b)) {n : ℕ} (ω : Fin n → Bool) :
    Continuous (orbitCost β G ω) := by
  unfold orbitCost
  exact continuous_finsetSum _ fun j _ => (hG (ω j)).comp (continuous_const.mul continuous_id)

/-- Uniform logarithmic lower bound on `orbitCost β G ω x` across all environments `ω`
and all `x ∈ [1, β]`, using Equation (10) and the common quadratic lower bound of `G`. -/
theorem twoPotential_orbitCost_eventually_ge_mul_log
    (subspace : External.SchlickeweiSubspaceTheorem)
    {a b : ℕ} (ha : 1 < a) (hab : a < b) (hc : a.Coprime b)
    {G : Bool → ℝ → ℝ} (hG : ∀ b', Potential (G b')) (T : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (ω : Fin n → Bool) (x : ℝ),
      x ∈ Set.Icc (1 : ℝ) ((b : ℝ) / a) →
      T * Real.log ((n : ℝ) + 2) ≤ orbitCost ((b : ℝ) / a) G ω x := by
  have ha₀ : 0 < a := zero_lt_one.trans ha
  let β : ℝ := (b : ℝ) / a
  obtain ⟨c₀, hc₀, hq₀⟩ := (hG false).quadratic
  obtain ⟨c₁, hc₁, hq₁⟩ := (hG true).quadratic
  let c_quad : ℝ := min c₀ c₁
  have hc_quad : 0 < c_quad := lt_min hc₀ hc₁
  have hquad_all : ∀ (b' : Bool) (t : ℝ), c_quad * distanceToInteger t ^ 2 ≤ G b' t := by
    intro b' t
    cases b'
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (hq₀ t)
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (hq₁ t)
  let C_ev : ℝ := 8 * ((a : ℝ) + b) ^ 2 / c_quad
  have hC_ev : 0 < C_ev := by dsimp [C_ev]; positivity
  let T' : ℝ := C_ev * max T 0 + (Real.log 2)⁻¹
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  filter_upwards [RoundedOrbit.rounded_eventCount_eventually_ge_mul_log subspace ha hab hc T']
    with n hn ω x hx
  have h1 := hn (1 / 2) x (by norm_num) hx.1 hx.2
  have h2 := RoundedOrbit.eventCount_le_distSqSum_add_one (b := b) ha₀
    (show (1 / 2 : ℝ) ∈ RoundedOrbit.alphaInterval by constructor <;> norm_num) n (x := x)
  have h3 : c_quad * RoundedOrbit.distSqSum β n x ≤ orbitCost β G ω x := by
    unfold RoundedOrbit.distSqSum orbitCost
    rw [mul_sum, ← Fin.sum_univ_eq_sum_range]
    exact sum_le_sum fun j _ => hquad_all (ω j) (β ^ j.val * x)
  have h4 : (RoundedOrbit.eventCount a b (RoundedOrbit.rounded β (1 / 2) x) 0 n : ℝ) ≤
      C_ev * orbitCost β G ω x + 1 := by
    have hmul := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 8 * ((a : ℝ) + b) ^ 2 / c_quad by positivity)
    have hsimp : 8 * ((a : ℝ) + b) ^ 2 / c_quad * (c_quad * RoundedOrbit.distSqSum β n x) =
        8 * ((a : ℝ) + b) ^ 2 * RoundedOrbit.distSqSum β n x := by
      field_simp [hc_quad.ne']
    rw [hsimp] at hmul
    change _ ≤ 8 * ((a : ℝ) + b) ^ 2 * RoundedOrbit.distSqSum β n x + 1 at h2
    dsimp only [C_ev]
    linarith only [h2, hmul]
  have hlog_ge : Real.log (2 : ℝ) ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hlog_inv : 1 ≤ (Real.log 2)⁻¹ * Real.log ((n : ℝ) + 2) := by
    have := mul_le_mul_of_nonneg_left hlog_ge (inv_nonneg.mpr hlog2.le)
    rwa [inv_mul_cancel₀ hlog2.ne'] at this
  have hmax : T * Real.log ((n : ℝ) + 2) ≤ max T 0 * Real.log ((n : ℝ) + 2) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (hlog2.le.trans hlog_ge)
  have hC_step : C_ev * (max T 0 * Real.log ((n : ℝ) + 2)) ≤ C_ev * orbitCost β G ω x := by
    dsimp only [T'] at h1
    linarith only [h1, h4, hlog_inv]
  exact hmax.trans (le_of_mul_le_mul_left hC_step hC_ev)

/-- Single-`n` Gibbs tilting bound for `E_{π^n}[Z_n(ω)^s]` given Equation (47) and a
uniform lower bound `M` on `orbitCost`. -/
theorem twoPotential_expected_bandIntegral_rpow_le
    {β p₀ : ℝ} (hβ : 1 < β) (hp₀ : 0 < p₀) (hp₀1 : p₀ < 1)
    {G : Bool → ℝ → ℝ} (hG : ∀ b', Potential (G b'))
    {γ C s M : ℝ} (hγ : 0 < γ)
    (hs : 0 < s) (hsC : s * C ≤ 1) (n : ℕ)
    (hM : ∀ (ω : Fin n → Bool) (x : ℝ), x ∈ Set.Icc 1 β → M ≤ orbitCost β G ω x)
    (h47 : ∀ {Ω : Type} (F : Finset Ω) (q x : Ω → ℝ) (env : Ω → Fin n → Bool),
      (∀ w ∈ F, x w ∈ Set.Icc 1 β) →
      (∀ w ∈ F, 0 ≤ q w) → (∑ w ∈ F, q w = 1) →
      FiniteInformation.entropy F q (fun w => (⌊β ^ n * x w⌋, env w)) -
        FiniteInformation.entropy F q env ≤
        (1 + γ / 2) * (∑ w ∈ F, q w * orbitCost β G (env w) (x w)) +
          C * (RoundedOrbit.envLawKL F q env p₀ + Real.log ((n : ℝ) + 2))) :
    ∑ ω : Fin n → Bool,
      RoundedOrbit.bernoulliProductMass p₀ n ω * (twoPotentialBandIntegral β G γ ω) ^ s ≤
      Real.exp (s * (1 + γ)) *
        Real.exp (-(s * (γ / 2)) * M + s * C * Real.log ((n : ℝ) + 2)) := by
  let R : ℝ := β ^ n
  have hR : 0 < R := pow_pos (zero_lt_one.trans hβ) n
  let cell (k : ℤ) : Set ℝ := Set.Ioc 1 β ∩ Set.Ico ((k : ℝ) / R) (((k : ℝ) + 1) / R)
  let I : Finset ℤ := (Finset.Icc ⌊R⌋ ⌊R * β⌋).filter fun k => (cell k).Nonempty
  have hkey (k : ℤ) (x : ℝ) : x ∈ cell k ↔ x ∈ Set.Ioc 1 β ∧ ⌊R * x⌋ = k := by
    simp only [cell, mem_inter_iff, Set.mem_Ico, div_le_iff₀ hR, lt_div_iff₀ hR,
      Int.floor_eq_iff, mul_comm x R]
  have hki (x : ℝ) (hx : x ∈ Set.Ioc 1 β) : ⌊R * x⌋ ∈ I := by
    refine mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Int.floor_mono ?_, Int.floor_mono ?_⟩,
      ⟨x, (hkey _ _).mpr ⟨hx, rfl⟩⟩⟩
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left hx.1.le hR.le
    · exact mul_le_mul_of_nonneg_left hx.2 hR.le
  have hI : I.Nonempty := ⟨⌊R * β⌋, hki β ⟨hβ, le_rfl⟩⟩
  have hcover : (⋃ k ∈ I, cell k) = Set.Ioc 1 β := by
    ext x
    simp only [mem_iUnion, hkey]
    exact ⟨fun ⟨k, _, h, _⟩ => h, fun h => ⟨_, hki x h, h, rfl⟩⟩
  have hdisj : Set.Pairwise (I : Set ℤ) (fun i j => Disjoint (cell i) (cell j)) := by
    intro i hi j hj hij
    exact Set.disjoint_left.mpr fun x hx hx' => hij
      (((hkey i x).mp hx).2.symm.trans ((hkey j x).mp hx').2)
  have hmeas (k : ℤ) : MeasurableSet (cell k) := measurableSet_Ioc.inter measurableSet_Ico
  have hF_nn (ω : Fin n → Bool) (t : ℝ) : 0 ≤ orbitCost β G ω t := by
    unfold orbitCost
    exact sum_nonneg fun j _ => (hG (ω j)).nonneg _
  -- Choose a near-minimizer `xRep k ω ∈ cell k` for each cell `k ∈ I` and environment `ω`.
  have hrep (k : ℤ) (hk : k ∈ I) (ω : Fin n → Bool) :
      ∃ x ∈ cell k, ∀ t ∈ cell k, orbitCost β G ω x ≤ orbitCost β G ω t + 1 := by
    have hne := ((mem_filter.mp hk).2).image (orbitCost β G ω)
    have hbdd : BddBelow (orbitCost β G ω '' cell k) :=
      ⟨0, fun _ ⟨t, _, he⟩ => he ▸ hF_nn ω t⟩
    have hlt : sInf (orbitCost β G ω '' cell k) < sInf (orbitCost β G ω '' cell k) + 1 := by
      linarith
    obtain ⟨_, ⟨x, hx, rfl⟩, hmin⟩ := exists_lt_of_csInf_lt hne hlt
    exact ⟨x, hx, fun t ht => hmin.le.trans (add_le_add_left (csInf_le hbdd ⟨t, ht, rfl⟩) _)⟩
  let xRep (k : ℤ) (ω : Fin n → Bool) : ℝ :=
    if hk : k ∈ I then Classical.choose (hrep k hk ω) else 1
  have hxRep (k : ℤ) (hk : k ∈ I) (ω : Fin n → Bool) :
      xRep k ω ∈ cell k ∧ ∀ t ∈ cell k, orbitCost β G ω (xRep k ω) ≤ orbitCost β G ω t + 1 := by
    rw [show xRep k ω = Classical.choose (hrep k hk ω) by simp [xRep, hk]]
    exact Classical.choose_spec (hrep k hk ω)
  -- Discrete partition function `Z' ω` and upper bound `Z_n ω ≤ exp(1 + γ) * Z' ω`.
  let f (ω : Fin n → Bool) (t : ℝ) : ℝ := Real.exp (-(1 + γ) * orbitCost β G ω t)
  let Z' (ω : Fin n → Bool) : ℝ := ∑ k ∈ I, f ω (xRep k ω)
  have hZ'_pos (ω : Fin n → Bool) : 0 < Z' ω := sum_pos (fun _ _ => Real.exp_pos _) hI
  have hZ_le (ω : Fin n → Bool) :
      twoPotentialBandIntegral β G γ ω ≤ Real.exp (1 + γ) * Z' ω := by
    have hf_cont : Continuous (f ω) :=
      Real.continuous_exp.comp
        (continuous_const.mul (continuous_twoPotential_orbitCost (fun b' => (hG b').smooth.continuous) ω))
    have hfint (k : ℤ) : IntegrableOn (f ω) (cell k) volume :=
      (hf_cont.intervalIntegrable (μ := volume) 1 β).1.mono_set inter_subset_left
    have hcell (k : ℤ) (hk : k ∈ I) :
        (∫ t in cell k, f ω t) ≤ R⁻¹ * (Real.exp (1 + γ) * f ω (xRep k ω)) := by
      let c : ℝ := Real.exp (1 + γ) * f ω (xRep k ω)
      have hc : 0 ≤ c := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      have hb : ∀ t ∈ cell k, f ω t ≤ c := by
        intro t ht
        dsimp only [f, c]
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_le_mul_of_nonneg_left ((hxRep k hk ω).2 t ht)
          (show 0 ≤ 1 + γ by linarith)]
      have hm : volume (Set.Ico ((k : ℝ) / R) (((k : ℝ) + 1) / R)) = ENNReal.ofReal (R⁻¹) := by
        rw [Real.volume_Ico]
        congr 1
        field_simp
        ring
      have hmeasure : volume (cell k) ≤ ENNReal.ofReal (R⁻¹) :=
        hm ▸ measure_mono inter_subset_right
      have hci : IntegrableOn (fun _ : ℝ => c) (cell k) volume :=
        (continuous_const.intervalIntegrable (μ := volume) 1 β).1.mono_set inter_subset_left
      calc
        _ ≤ ∫ _ in cell k, c := setIntegral_mono_on (hfint k) hci (hmeas k) hb
        _ = (volume (cell k)).toReal * c := by rw [setIntegral_const]; rfl
        _ ≤ _ := by
          have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeasure
          rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hR.le)] at hh
          exact mul_le_mul_of_nonneg_right hh hc
    unfold twoPotentialBandIntegral
    change R * (∫ x in 1..β, f ω x) ≤ _
    rw [intervalIntegral.integral_of_le hβ.le, ← hcover,
      integral_biUnion_finset I (fun k _ => hmeas k) hdisj (fun k _ => hfint k)]
    calc
      R * (∑ k ∈ I, ∫ t in cell k, f ω t) ≤
          R * (∑ k ∈ I, R⁻¹ * (Real.exp (1 + γ) * f ω (xRep k ω))) :=
        mul_le_mul_of_nonneg_left (sum_le_sum hcell) hR.le
      _ = Real.exp (1 + γ) * Z' ω := by
        simp only [← mul_sum]
        change R * (R⁻¹ * (Real.exp (1 + γ) * Z' ω)) = _
        rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
  -- Tilted environment distribution `ν` proportional to `π^n(ω) * (Z' ω)^s`.
  let π := RoundedOrbit.bernoulliProductMass p₀ n
  have hπ_pos (ω : Fin n → Bool) : 0 < π ω :=
    RoundedOrbit.bernoulliProductMass_pos hp₀ hp₀1 n ω
  have hπ_sum : ∑ ω : Fin n → Bool, π ω = 1 :=
    RoundedOrbit.sum_bernoulliProductMass p₀ n
  let S_tilt : ℝ := ∑ ω : Fin n → Bool, π ω * (Z' ω) ^ s
  have hS_tilt_pos : 0 < S_tilt :=
    sum_pos (fun ω _ => mul_pos (hπ_pos ω) (Real.rpow_pos_of_pos (hZ'_pos ω) s)) Finset.univ_nonempty
  let ν (ω : Fin n → Bool) : ℝ := π ω * (Z' ω) ^ s / S_tilt
  have hν_pos (ω : Fin n → Bool) : 0 < ν ω :=
    div_pos (mul_pos (hπ_pos ω) (Real.rpow_pos_of_pos (hZ'_pos ω) s)) hS_tilt_pos
  have hν_sum : ∑ ω : Fin n → Bool, ν ω = 1 := by
    dsimp only [ν]
    rw [← sum_div, div_self hS_tilt_pos.ne']
  -- Conditional Gibbs weights `w ω k` on cells `I`.
  let w (ω : Fin n → Bool) (k : ℤ) : ℝ := f ω (xRep k ω) / Z' ω
  have hw_gibbs (ω : Fin n → Bool) :
      (∀ k ∈ I, 0 < w ω k) ∧ (∑ k ∈ I, w ω k = 1) ∧
      Real.log (Z' ω) = -(∑ k ∈ I, w ω k * Real.log (w ω k)) -
        (1 + γ) * (∑ k ∈ I, w ω k * orbitCost β G ω (xRep k ω)) := by
    obtain ⟨hp, hpsum, hlog⟩ :=
      log_sum_exp_eq_entropy_sub_cost hI (fun k => (1 + γ) * orbitCost β G ω (xRep k ω))
    simp only [← neg_mul] at hp hpsum hlog
    have hcost : (∑ k ∈ I, w ω k * ((1 + γ) * orbitCost β G ω (xRep k ω))) =
        (1 + γ) * (∑ k ∈ I, w ω k * orbitCost β G ω (xRep k ω)) := by
      rw [mul_sum]
      exact sum_congr rfl fun k _ => mul_left_comm _ _ _
    refine ⟨fun k _ => hp k, hpsum, ?_⟩
    rw [← hcost]
    exact hlog
  -- Joint distribution `q` on `F = I ×ˢ univ`.
  let F : Finset (ℤ × (Fin n → Bool)) := I ×ˢ (univ : Finset (Fin n → Bool))
  let q (z : ℤ × (Fin n → Bool)) : ℝ := ν z.2 * w z.2 z.1
  have hq_nn (z : ℤ × (Fin n → Bool)) (hz : z ∈ F) : 0 ≤ q z := by
    have hzI : z.1 ∈ I := (mem_product.mp hz).1
    exact mul_nonneg (hν_pos z.2).le ((hw_gibbs z.2).1 z.1 hzI).le
  have hq_sum : ∑ z ∈ F, q z = 1 := by
    dsimp only [F, q]
    rw [sum_product_right]
    simp_rw [← mul_sum, (hw_gibbs _).2.1, mul_one]
    exact hν_sum
  have hx_mem (z : ℤ × (Fin n → Bool)) (hz : z ∈ F) : xRep z.1 z.2 ∈ Set.Icc 1 β :=
    Ioc_subset_Icc_self ((hkey z.1 (xRep z.1 z.2)).mp (hxRep z.1 (mem_product.mp hz).1 z.2).1).1
  have hfloor (z : ℤ × (Fin n → Bool)) (hz : z ∈ F) : ⌊β ^ n * xRep z.1 z.2⌋ = z.1 :=
    ((hkey z.1 (xRep z.1 z.2)).mp (hxRep z.1 (mem_product.mp hz).1 z.2).1).2
  -- Evaluate the two entropies and the KL divergence in Equation (47).
  have hmass_snd (ω : Fin n → Bool) :
      FiniteInformation.outputMass F q Prod.snd ω = ν ω := by
    unfold FiniteInformation.outputMass
    have hfilt : @Finset.filter (ℤ × (Fin n → Bool)) (fun z => z.2 = ω)
        (fun z => FiniteInformation.classicalEq _ z.2 ω) F = I ×ˢ {ω} := by
      ext ⟨k, ω'⟩
      simp [F, eq_comm]
    rw [hfilt, sum_product_right, sum_singleton]
    dsimp only [q]
    rw [← mul_sum, (hw_gibbs ω).2.1, mul_one]
  have hent_snd :
      FiniteInformation.entropy F q Prod.snd = ∑ ω : Fin n → Bool, Real.negMulLog (ν ω) := by
    rw [FiniteInformation.entropy_eq_alphabet F q Prod.snd univ (fun _ _ => mem_univ _)]
    unfold massEntropy
    have htot : (∑ ω : Fin n → Bool, FiniteInformation.outputMass F q Prod.snd ω) = 1 := by
      simp_rw [hmass_snd]; exact hν_sum
    rw [htot]
    refine sum_congr rfl fun ω _ => ?_
    rw [hmass_snd ω, one_div, Real.log_inv, Real.negMulLog]
    ring
  have hent_joint :
      FiniteInformation.entropy F q (fun z => (⌊β ^ n * xRep z.1 z.2⌋, z.2)) =
        (∑ ω : Fin n → Bool, Real.negMulLog (ν ω)) +
        ∑ ω : Fin n → Bool, ν ω * (-(∑ k ∈ I, w ω k * Real.log (w ω k))) := by
    let g : ℤ × (Fin n → Bool) → ℤ × (Fin n → Bool) := fun z => (⌊β ^ n * xRep z.1 z.2⌋, z.2)
    have hg_eq : ∀ z ∈ F, g z = z := fun z hz => Prod.ext (hfloor z hz) rfl
    have hg_maps : ∀ z ∈ F, g z ∈ F := fun z hz => by rwa [hg_eq z hz]
    have hg_inj : Set.InjOn g (F : Set _) := fun z₁ hz₁ z₂ hz₂ heq => by
      rwa [hg_eq z₁ hz₁, hg_eq z₂ hz₂] at heq
    rw [FiniteInformation.entropy_eq_alphabet F q g F hg_maps]
    have hmass_eq := @massEntropy_injective_image
      (ℤ × (Fin n → Bool)) (ℤ × (Fin n → Bool)) (FiniteInformation.classicalEq _)
      F F g q hg_maps hg_inj hq_nn
    change massEntropy F (FiniteInformation.outputMass F q g) = massEntropy F q at hmass_eq
    rw [hmass_eq, massEntropy_eq_sub F q hq_nn, hq_sum, Real.negMulLog_one, sub_zero]
    dsimp only [F, q]
    rw [sum_product_right]
    have hterm (ω : Fin n → Bool) :
        (∑ k ∈ I, Real.negMulLog (ν ω * w ω k)) =
          Real.negMulLog (ν ω) + ν ω * (-(∑ k ∈ I, w ω k * Real.log (w ω k))) := by
      have hpt (k : ℤ) (hk : k ∈ I) :
          Real.negMulLog (ν ω * w ω k) =
            w ω k * Real.negMulLog (ν ω) + ν ω * (-(w ω k * Real.log (w ω k))) := by
        rw [Real.negMulLog_mul, Real.negMulLog, Real.negMulLog]
        ring
      rw [sum_congr rfl hpt, sum_add_distrib, ← sum_mul, (hw_gibbs ω).2.1, one_mul,
        ← mul_sum, sum_neg_distrib]
    simp_rw [hterm, sum_add_distrib]
  have hkl_eq : RoundedOrbit.envLawKL F q Prod.snd p₀ = finiteKL univ ν π := by
    unfold RoundedOrbit.envLawKL
    congr 1
    funext ω
    exact hmass_snd ω
  -- Apply Equation (47) to `(F, q, xRep, Prod.snd)`.
  have hbound47 := h47 F q (fun z => xRep z.1 z.2) Prod.snd hx_mem hq_nn hq_sum
  rw [hent_joint, hent_snd, add_sub_cancel_left, hkl_eq] at hbound47
  -- Evaluate the expected cost and connect to `∑ ω, ν ω * log (Z' ω)`.
  let E_cost : ℝ := ∑ z ∈ F, q z * orbitCost β G z.2 (xRep z.1 z.2)
  have hE_cost_eq : E_cost =
      ∑ ω : Fin n → Bool, ν ω * (∑ k ∈ I, w ω k * orbitCost β G ω (xRep k ω)) := by
    dsimp only [E_cost, F, q]
    rw [sum_product_right]
    refine sum_congr rfl fun ω _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun k _ => mul_assoc _ _ _
  have hE_cost_ge : M ≤ E_cost := by
    calc
      M = ∑ z ∈ F, q z * M := by rw [← sum_mul, hq_sum, one_mul]
      _ ≤ E_cost := sum_le_sum fun z hz =>
        mul_le_mul_of_nonneg_left (hM z.2 (xRep z.1 z.2) (hx_mem z hz)) (hq_nn z hz)
  have hlogZ'_avg :
      (∑ ω : Fin n → Bool, ν ω * Real.log (Z' ω)) ≤
        -(γ / 2) * M + C * (finiteKL univ ν π + Real.log ((n : ℝ) + 2)) := by
    have hsplit : (∑ ω : Fin n → Bool, ν ω * Real.log (Z' ω)) =
        (∑ ω : Fin n → Bool, ν ω * (-(∑ k ∈ I, w ω k * Real.log (w ω k)))) -
          (1 + γ) * E_cost := by
      rw [hE_cost_eq, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun ω _ => ?_
      rw [(hw_gibbs ω).2.2]
      ring
    rw [hsplit]
    change (∑ ω : Fin n → Bool, ν ω * (-(∑ k ∈ I, w ω k * Real.log (w ω k)))) ≤
      (1 + γ / 2) * E_cost + C * (finiteKL univ ν π + Real.log ((n : ℝ) + 2)) at hbound47
    have hM_mul := mul_le_mul_of_nonneg_left hE_cost_ge (show 0 ≤ γ / 2 by positivity)
    linarith only [hbound47, hM_mul]
  -- Exact tilting identity: `log S_tilt = s * ∑ ω, ν ω * log (Z' ω) - KL(ν ‖ π)`.
  have hkl_nn : 0 ≤ finiteKL univ ν π :=
    RoundedOrbit.finiteKL_nonneg_of_nonneg univ (fun ω _ => (hν_pos ω).le)
      (fun ω _ => hπ_pos ω) hν_sum hπ_sum
  have htilt_id :
      Real.log S_tilt =
        s * (∑ ω : Fin n → Bool, ν ω * Real.log (Z' ω)) - finiteKL univ ν π := by
    unfold finiteKL
    rw [mul_sum, ← sum_sub_distrib]
    have hpt (ω : Fin n → Bool) :
        s * (ν ω * Real.log (Z' ω)) - ν ω * (Real.log (ν ω) - Real.log (π ω)) =
          ν ω * Real.log S_tilt := by
      have hlogν : Real.log (ν ω) = Real.log (π ω) + s * Real.log (Z' ω) - Real.log S_tilt := by
        dsimp only [ν]
        rw [Real.log_div (mul_pos (hπ_pos ω) (Real.rpow_pos_of_pos (hZ'_pos ω) s)).ne' hS_tilt_pos.ne',
          Real.log_mul (hπ_pos ω).ne' (Real.rpow_pos_of_pos (hZ'_pos ω) s).ne',
          Real.log_rpow (hZ'_pos ω)]
      rw [hlogν]
      ring
    symm
    calc
      ∑ ω : Fin n → Bool,
          (s * (ν ω * Real.log (Z' ω)) - ν ω * (Real.log (ν ω) - Real.log (π ω)))
          = ∑ ω : Fin n → Bool, ν ω * Real.log S_tilt := sum_congr rfl fun ω _ => hpt ω
      _ = Real.log S_tilt := by rw [← sum_mul, hν_sum, one_mul]
  have hlog_Stilt_le :
      Real.log S_tilt ≤ -(s * (γ / 2)) * M + s * C * Real.log ((n : ℝ) + 2) := by
    have h1 := mul_le_mul_of_nonneg_left hlogZ'_avg hs.le
    have h2 : 0 ≤ (1 - s * C) * finiteKL univ ν π :=
      mul_nonneg (sub_nonneg.mpr hsC) hkl_nn
    linarith only [htilt_id, h1, h2]
  have hStilt_le :
      S_tilt ≤ Real.exp (-(s * (γ / 2)) * M + s * C * Real.log ((n : ℝ) + 2)) := by
    rw [← Real.exp_log hS_tilt_pos]
    exact Real.exp_le_exp.mpr hlog_Stilt_le
  -- Transfer from `Z'` back to `Z_n` via `Z_n ω ≤ exp(1 + γ) * Z' ω`.
  calc
    ∑ ω : Fin n → Bool, π ω * (twoPotentialBandIntegral β G γ ω) ^ s
        ≤ ∑ ω : Fin n → Bool, π ω * (Real.exp (1 + γ) * Z' ω) ^ s := by
          refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hπ_pos ω).le
          exact Real.rpow_le_rpow (twoPotentialBandIntegral_nonneg hβ G γ ω) (hZ_le ω) hs.le
    _ = Real.exp (s * (1 + γ)) * S_tilt := by
          dsimp only [S_tilt]
          rw [mul_sum]
          refine sum_congr rfl fun ω _ => ?_
          rw [Real.mul_rpow (Real.exp_pos _).le (hZ'_pos ω).le, ← Real.exp_mul, mul_comm (1 + γ) s]
          ring
    _ ≤ Real.exp (s * (1 + γ)) *
          Real.exp (-(s * (γ / 2)) * M + s * C * Real.log ((n : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left hStilt_le (Real.exp_pos _).le

/-- **Equation (58) of Section 15.1**:
For any `γ > 0`, there exists a single exponent `s ∈ (0, 1)` (independent of `n`) such that
the `π^n`-expectations of `(Z_n(ω))^s` are summable over `n : ℕ`. -/
theorem twoPotential_moment_summable
    (subspace : External.SchlickeweiSubspaceTheorem)
    {a b : ℕ} (ha : 1 < a) (hab : a < b) (hc : a.Coprime b)
    {d₀ θ p₀ : ℝ} (hd₀ : 0 < d₀) (hd₀θ : d₀ < θ) (hθ : θ < 1)
    (hp₀ : 0 < p₀) (hp₀d : p₀ < d₀ / 8)
    {G : Bool → ℝ → ℝ} (hG : ∀ b', Potential (G b'))
    (growth : TwoPotentialGrowth ((b : ℝ) / a) θ G)
    {γ : ℝ} (hγ : 0 < γ) :
    let β := (b : ℝ) / a
    ∃ s ∈ Set.Ioo (0 : ℝ) 1,
      Summable fun n : ℕ =>
        ∑ ω : Fin n → Bool,
          RoundedOrbit.bernoulliProductMass p₀ n ω *
            (twoPotentialBandIntegral β G γ ω) ^ s := by
  dsimp only
  let β : ℝ := (b : ℝ) / a
  have ha₀ : 0 < a := zero_lt_one.trans ha
  have hβ : 1 < β := (one_lt_div (Nat.cast_pos.mpr ha₀)).mpr (by exact_mod_cast hab)
  have hp₀1 : p₀ < 1 := by linarith
  -- Step 1: Apply Section 14's Equation (47) with `σ = γ / 2`.
  obtain ⟨C, hC_nn, h47⟩ := RoundedOrbit.twoPotential_floor_condEntropy_le subspace
    ha hab hc hd₀ hd₀θ hθ hp₀ hp₀d hG growth (show 0 < γ / 2 by positivity)
  -- Step 2: Choose one `s ∈ (0, 1)` independent of `n` with `s * C ≤ 1`.
  let s : ℝ := min (1 / 2) (1 / (C + 1))
  have hs_pos : 0 < s := lt_min (by norm_num) (by positivity)
  have hs_lt1 : s < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hsC : s * C ≤ 1 := by
    have h1 : s ≤ 1 / (C + 1) := min_le_right _ _
    have h2 : s * C ≤ (1 / (C + 1)) * C := mul_le_mul_of_nonneg_right h1 hC_nn
    have h3 : (1 / (C + 1)) * C ≤ 1 := by
      rw [one_div_mul_eq_div, div_le_one (by linarith)]
      linarith
    exact h2.trans h3
  refine ⟨s, ⟨hs_pos, hs_lt1⟩, ?_⟩
  -- Step 3: Use Eq (10) to get `-(s * (γ / 2)) * M_n + s * C * log(n + 2) ≤ -2 * log(n + 2)`.
  let T : ℝ := (s * C + 2) / (s * (γ / 2))
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (twoPotential_orbitCost_eventually_ge_mul_log subspace ha hab hc hG T)
  let B_const : ℝ := Real.exp (s * (1 + γ))
  have hB_pos : 0 < B_const := Real.exp_pos _
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le
    (f := fun i : ℕ => B_const * ((i : ℝ) + 2) ^ (-2 : ℝ)) ?_ ?_ ?_
  · intro i
    exact sum_nonneg fun ω _ =>
      mul_nonneg (RoundedOrbit.bernoulliProductMass_pos hp₀ hp₀1 _ ω).le
        (Real.rpow_nonneg (twoPotentialBandIntegral_nonneg hβ G γ ω) s)
  · intro i
    set n := i + N
    have hn : N ≤ n := Nat.le_add_left N i
    have hstep := twoPotential_expected_bandIntegral_rpow_le
      hβ hp₀ hp₀1 hG hγ hs_pos hsC n (M := T * Real.log ((n : ℝ) + 2))
      (fun ω x hx => hN n hn ω x hx)
      (fun {Ω} F q x env hx hq hq1 => h47 n F q x env hx hq hq1)
    have hexp_simp :
        -(s * (γ / 2)) * (T * Real.log ((n : ℝ) + 2)) + s * C * Real.log ((n : ℝ) + 2) =
          (-2 : ℝ) * Real.log ((n : ℝ) + 2) := by
      have hsg : s * (γ / 2) ≠ 0 := by positivity
      dsimp only [T]
      field_simp [hsg]
      ring
    rw [hexp_simp] at hstep
    have hq_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hrpow : Real.exp ((-2 : ℝ) * Real.log ((n : ℝ) + 2)) = ((n : ℝ) + 2) ^ (-2 : ℝ) := by
      rw [Real.rpow_def_of_pos hq_pos, mul_comm]
    rw [hrpow] at hstep
    refine hstep.trans ?_
    refine mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)) hB_pos.le
    dsimp only [n]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) N]
  · have hp := (Real.summable_nat_rpow (p := -2)).mpr (by norm_num)
    have hs2 := (summable_nat_add_iff 2).mpr hp
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hs2.mul_left B_const

end
end RationalSelfSimilarMeasures
