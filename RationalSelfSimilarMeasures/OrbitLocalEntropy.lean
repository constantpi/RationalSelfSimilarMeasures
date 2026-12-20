import RationalSelfSimilarMeasures.OrbitShiftEntropyLower
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Choice of the parameters for the local entropy bound of §7.1. -/

open Filter Finset
open scoped Topology

namespace RationalSelfSimilarMeasures.RoundedOrbit

private theorem localEntropy_large_exponent {β τ ε : ℝ} (hβ : 1 < β) (hε : 0 < ε)
    (D K C : ℝ) :
    ∃ ν₀ : ℝ, 1 ≤ ν₀ ∧ ∀ ν ≥ ν₀,
      0 < (ν ^ 2)⁻¹ ∧ (ν ^ 2)⁻¹ ≤ 1 / 3 ∧ (ν ^ 2)⁻¹ < (1 - β⁻¹) / 3 ∧
      (D + (K + 8 * ν ^ 3) * C ^ 2 / 2) * Real.exp (-ν / 2) / τ ≤ ε / 4 ∧
      8 * Real.exp (-ν / 2) ≤ ε / 4 := by
  have tscale : Tendsto (fun t : ℝ => t / 2) atTop atTop := by
    refine tendsto_atTop.2 fun r => (eventually_ge_atTop (2 * r)).mono ?_
    intro t ht
    linarith
  have tζ : Tendsto (fun ν : ℝ => Real.exp (-ν / 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_zero, one_mul, neg_div] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp tscale
  have tν : Tendsto (fun ν : ℝ => (ν / 2) ^ 3 * Real.exp (-ν / 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_div] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp tscale
  have tbudget : Tendsto (fun ν : ℝ =>
      (D + (K + 8 * ν ^ 3) * C ^ 2 / 2) * Real.exp (-ν / 2) / τ) atTop (𝓝 0) := by
    have h := (tζ.const_mul ((D + K * C ^ 2 / 2) / τ)).add
      (tν.const_mul (32 * C ^ 2 / τ))
    rw [mul_zero, mul_zero, zero_add] at h
    exact h.congr (fun ν => by ring)
  have tη : Tendsto (fun ν : ℝ => (ν ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
  have hgap : 0 < (1 - β⁻¹) / 3 := by linarith [inv_lt_one_of_one_lt₀ hβ]
  have hε' : 0 < ε / 4 := by positivity
  have teight : Tendsto (fun ν : ℝ => 8 * Real.exp (-ν / 2)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tζ.const_mul 8
  have h : ∀ᶠ ν : ℝ in atTop, 1 ≤ ν ∧
      (ν ^ 2)⁻¹ < (1 : ℝ) / 3 ∧ (ν ^ 2)⁻¹ < (1 - β⁻¹) / 3 ∧
      (D + (K + 8 * ν ^ 3) * C ^ 2 / 2) * Real.exp (-ν / 2) / τ < ε / 4 ∧
      8 * Real.exp (-ν / 2) < ε / 4 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), tη.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)),
      tη.eventually (gt_mem_nhds hgap), tbudget.eventually (gt_mem_nhds hε'),
      teight.eventually (gt_mem_nhds hε')] with ν h₁ h₂ h₃ h₄ h₅
    exact ⟨h₁, h₂, h₃, h₄, h₅⟩
  obtain ⟨t, ht⟩ := eventually_atTop.1 h
  refine ⟨max 1 t, le_max_left _ _, fun ν hν => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := ht ν ((le_max_right _ _).trans hν)
  have hν' : 0 < ν := zero_lt_one.trans_le h₁
  exact ⟨by positivity, h₂.le, h₃, h₄.le, h₅.le⟩

private theorem localEntropy_log_budget {ε ζ : ℝ} (hε : 0 < ε) (hζ : 0 < ζ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, Real.log ((m : ℝ) + 3) + Real.log ((m : ℝ) + 2) ≤ ε * ζ * m / 8 := by
  have h : ∀ᶠ t : ℝ in atTop, ‖Real.log t‖ ≤ (ε * ζ / 32) * ‖t‖ :=
    Real.isLittleO_log_id_atTop.bound (c := ε * ζ / 32) (by positivity)
  obtain ⟨t, ht⟩ := eventually_atTop.1 h
  obtain ⟨N, hN⟩ := exists_nat_ge (max t 3)
  refine ⟨N, fun m hm => ?_⟩
  have hmR : (N : ℝ) ≤ m := by exact_mod_cast hm
  have hm₃ : (3 : ℝ) ≤ m := (le_max_right t 3).trans (hN.trans hmR)
  have h₁ := ht ((m : ℝ) + 3) ((le_max_left t 3).trans (by linarith))
  have h₂ := ht ((m : ℝ) + 2) ((le_max_left t 3).trans (by linarith))
  simp only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (m : ℝ) + 3 by positivity),
    abs_of_nonneg (show (0 : ℝ) ≤ (m : ℝ) + 2 by positivity)] at h₁ h₂
  have hc : 0 ≤ ε * ζ := mul_nonneg hε.le hζ.le
  have h₃ := mul_nonneg hc (show 0 ≤ 2 * (m : ℝ) - 5 by linarith)
  linarith only [(le_abs_self _).trans h₁, (le_abs_self _).trans h₂, h₃]

open FiniteInformation

/-- Equation (14). The coefficient of the boundary term is exactly the
chosen exponent, and the threshold for that exponent is independent of
the length, the finite law, and the rounding parameter. -/
theorem local_error_entropy_le (subspace : External.SchlickeweiSubspaceTheorem)
    {a b : ℕ} (ha : 1 < a) (hab : a < b) (hc : a.Coprime b)
    {G : ℝ → ℝ} (hG : Potential G) (growth : SinglePotentialGrowth ((b : ℝ) / a) G)
    {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) :
    let β := (b : ℝ) / a
    ∃ ν₀ : ℝ, 1 ≤ ν₀ ∧ ∀ ν ≥ ν₀, ∃ A : ℝ, 0 ≤ A ∧
      ∀ (m : ℕ) {Ω : Type} (F : Finset Ω) (p x : Ω → ℝ)
        {y₀ : ℤ} {α : ℝ}, (1 / 3 ≤ α ∧ α ≤ 2 / 3) →
        (∀ w ∈ F, 0 ≤ p w) → (∑ w ∈ F, p w = 1) →
        (∀ w ∈ F, rounded β α (x w) 0 = y₀) →
        let e (w : Ω) := error a b (rounded β α (x w))
        let k := ∑ w ∈ F, p w * (eventCount a b (rounded β α (x w)) 0 m : ℝ)
        entropy F p (fun w (j : Fin m) => e w j) ≤
          (∑ w ∈ F, p w * potentialSum β G m (x w)) + ε * (k + 1) +
          ν * (∑ w ∈ F, p w * (boundaryCount β α (ν ^ 2)⁻¹ (x w) m : ℝ)) + A +
          ∑ j ∈ Finset.Ico (m - ⌊τ * (m : ℝ)⌋₊) m, entropyIncrement F p e j := by
  dsimp only
  let ha₀ : 0 < a := zero_lt_one.trans ha
  let β := (b : ℝ) / a
  have hβ : 1 < β := (one_lt_div (by exact_mod_cast ha₀)).mpr (by exact_mod_cast hab)
  let C := ((2 / 3 : ℝ) * (a + b) / ((b : ℝ) - a)) + (2 / 3 : ℝ) / (1 - β⁻¹)
  obtain ⟨L, K, hL, hK⟩ := potential_lipschitz hG
  obtain ⟨D, hD, hlower⟩ := shifted_sum_entropy_lower subspace ha hab hc
    (ε := ε / 4) (by positivity)
  obtain ⟨ν₀, hν₀, hlarge⟩ := localEntropy_large_exponent (τ := τ) hβ hε D K C
  refine ⟨ν₀, hν₀, fun ν hν => ?_⟩
  have hν₁ := hν₀.trans hν
  let η := (ν ^ 2)⁻¹
  let ζ := Real.exp (-ν / 2)
  have hζ : 0 < ζ := Real.exp_pos _
  have hζ₁ : ζ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  obtain ⟨hη, hη₁, hgap, hpairBudget, hexpBudget⟩ := hlarge ν hν
  obtain ⟨m₀, hupper⟩ := shifted_sum_entropy_le_of_growth ha₀ hab hc hG growth
    hL hK (δ := ε * ζ / 8) (by positivity)
  obtain ⟨m₁, hlog⟩ := localEntropy_log_budget hε hζ
  let n := max 1 (max m₀ m₁)
  let J := errorAlphabet (a + b)
  have hJ : (0 : ℤ) ∈ J := mem_Icc.mpr ⟨by simp, by positivity⟩
  have hJlog : 0 ≤ Real.log (J.card : ℝ) := Real.log_nonneg (by exact_mod_cast card_pos.mpr ⟨0, hJ⟩)
  let A := (L : ℝ) * ((2 / 3 : ℝ) / (1 - β⁻¹)) + (L : ℝ) / (β - 1) + n * Real.log J.card
  have hA₀ : 0 ≤ (L : ℝ) * ((2 / 3 : ℝ) / (1 - β⁻¹)) + (L : ℝ) / (β - 1) := by
    have hq := inv_lt_one_of_one_lt₀ hβ
    positivity
  refine ⟨A, add_nonneg hA₀ (mul_nonneg (Nat.cast_nonneg n) hJlog),
    fun m {Ω} F p x {y₀} {α} hα hp hp₁ hx => ?_⟩
  let e (w : Ω) := error a b (rounded β α (x w))
  let k := ∑ w ∈ F, p w * (eventCount a b (rounded β α (x w)) 0 m : ℝ)
  let H := entropy F p (fun w (j : Fin m) => e w j)
  let E := ∑ w ∈ F, p w * potentialSum β G m (x w)
  let T := ∑ w ∈ F, p w * (boundaryCount β α η (x w) m : ℝ)
  let ell := ⌊τ * (m : ℝ)⌋₊
  let tail := ∑ j ∈ Finset.Ico (m - ell) m, entropyIncrement F p e j
  have hk : 0 ≤ k := sum_nonneg fun w hw => mul_nonneg (hp w hw) (Nat.cast_nonneg _)
  have hn₀ : 0 < k + 1 := by positivity
  change H ≤ E + ε * (k + 1) + ν * T + A + tail
  by_cases hm : n ≤ m
  · let M := ⌊ζ * (m : ℝ) / (k + 1)⌋₊ + 1
    have hM : (0 : ℝ) < M := by dsimp [M]; positivity
    have hM₁ : (1 : ℝ) ≤ M := by
      dsimp only [M]; push_cast
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast (le_max_left 1 (max m₀ m₁)).trans hm
    have hm₀ : (0 : ℝ) < m := zero_lt_one.trans_le hm₁
    have hℓm : ell ≤ m := by
      apply Nat.floor_le_of_le
      exact mul_le_of_le_one_left (Nat.cast_nonneg m) hτ₁
    have hℓ : τ * (m : ℝ) ≤ (ell : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    have hfloor : (M : ℝ) - 1 ≤ ζ * m / (k + 1) := by
      dsimp only [M]; push_cast
      simpa only [add_sub_cancel_right] using Nat.floor_le (show 0 ≤ ζ * m / (k + 1) by positivity)
    have hceil : ζ * (m : ℝ) / (k + 1) ≤ M := by
      dsimp only [M]; push_cast
      exact (Nat.lt_floor_add_one _).le
    have hMm : (M : ℝ) ≤ m + 1 := by
      have ht : ζ * (m : ℝ) / (k + 1) ≤ m := by
        rw [div_le_iff₀ hn₀]
        nlinarith only [mul_le_mul_of_nonneg_right hζ₁ hm₀.le, mul_nonneg hm₀.le hk]
      linarith only [hfloor, ht]
    have hUL := hupper m ((le_max_left m₀ m₁).trans ((le_max_right 1 (max m₀ m₁)).trans hm))
      ell M F p x hα hη hη₁ hgap hν₁ hp hp₁ hx
    have hLL := hlower (M := M) hℓm F p x hα hp hp₁ hx
    dsimp only at hUL hLL
    let R := (M : ℝ) * ((M : ℝ) - 1) * (k + 1) ^ 2 / ((ell : ℝ) + 1)
    let Z := D + ((K : ℝ) + 8 * ν ^ 3) * C ^ 2 / 2
    have hηeq : 8 * ν / η = 8 * ν ^ 3 := by simp only [η, div_inv_eq_mul]; ring
    have hR₀ : 0 ≤ R := by dsimp only [R]; positivity
    have hZ₀ : 0 ≤ Z := by dsimp only [Z]; positivity
    have hQ : Z * R ≤ (M : ℝ) * (ε / 4 * (k + 1)) := by
      have hn := (le_div_iff₀ hn₀).mp hfloor
      have hR : R ≤ (M : ℝ) * ((ζ / τ) * (k + 1)) := by
        have hh : ((M : ℝ) - 1) * (k + 1) ≤ (ζ / τ) * ((ell : ℝ) + 1) := by
          apply hn.trans
          have he := mul_le_mul_of_nonneg_left hℓ (div_nonneg hζ.le hτ.le)
          rwa [show ζ / τ * (τ * (m : ℝ)) = ζ * m by field_simp] at he
        dsimp only [R]
        rw [div_le_iff₀ (by positivity : 0 < (ell : ℝ) + 1)]
        calc
          _ = ((M : ℝ) * (k + 1)) * (((M : ℝ) - 1) * (k + 1)) := by ring
          _ ≤ ((M : ℝ) * (k + 1)) * (ζ / τ * ((ell : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hh (mul_nonneg hM.le hn₀.le)
          _ = _ := by ring
      have hh := mul_le_mul_of_nonneg_left hR hZ₀
      have hh' := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hpairBudget hn₀.le) hM.le
      exact hh.trans (by (convert hh' using 1; dsimp only [Z, ζ]; ring))
    have hTime : 4 * ((m : ℝ) + 1) * Real.exp (-ν) +
        ε * ζ / 8 * m + Real.log ((M : ℝ) + 2) + Real.log ((m : ℝ) + 2) ≤
        (M : ℝ) * (ε / 2 * (k + 1)) := by
      have hlog' : Real.log ((M : ℝ) + 2) ≤ Real.log ((m : ℝ) + 3) :=
        Real.log_le_log (by positivity) (by linarith)
      have hLog := hlog m ((le_max_right m₀ m₁).trans ((le_max_right 1 (max m₀ m₁)).trans hm))
      have hMscale := (div_le_iff₀ hn₀).mp hceil
      have h8 := mul_le_mul_of_nonneg_right hexpBudget (mul_nonneg hζ.le hm₀.le)
      have hζeq : ζ * ζ = Real.exp (-ν) := by dsimp only [ζ]; rw [← Real.exp_add]; congr 1; ring
      have h8' : 8 * (m : ℝ) * Real.exp (-ν) ≤ ε / 4 * (ζ * m) := by
        rw [← hζeq]
        linarith only [h8]
      have h4 := mul_le_mul_of_nonneg_right (show 4 * ((m : ℝ) + 1) ≤ 8 * m by linarith)
        (Real.exp_pos (-ν)).le
      have hBig := mul_le_mul_of_nonneg_left hMscale (show 0 ≤ ε / 2 by positivity)
      linarith only [hlog', hLog, h8', h4, hBig]
    have hA : (M : ℝ) * ((L : ℝ) * ((2 / 3 : ℝ) / (1 - β⁻¹))) + (L : ℝ) / (β - 1) ≤ M * A := by
      have hconst : 0 ≤ (L : ℝ) / (β - 1) := by positivity
      have ht := mul_nonneg (sub_nonneg.mpr hM₁) hconst
      have hb := mul_nonneg hM.le (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hJlog)
      unfold A
      linarith only [ht, hb]
    apply le_of_mul_le_mul_left _ hM
    rw [hηeq] at hUL
    have hCombined := hLL.trans (add_le_add hUL (le_refl _))
    have hMerged : (M : ℝ) * (H - tail - ε / 4 * (k + 1)) ≤
        M * E + ν * (M * T) + Z * R +
        (M * ((L : ℝ) * ((2 / 3 : ℝ) / (1 - β⁻¹))) + (L : ℝ) / (β - 1)) +
        (4 * ((m : ℝ) + 1) * Real.exp (-ν) + ε * ζ / 8 * m +
          Real.log ((M : ℝ) + 2) + Real.log ((m : ℝ) + 2)) := by
      change (M : ℝ) * (H - tail - ε / 4 * (k + 1)) ≤ _ at hCombined
      convert hCombined using 1
      dsimp only [Z, R, C, E, T, k, ζ, η, β]
      ring
    linarith only [hMerged, hQ, hTime, hA]
  · have he (w : Ω) (j : Fin m) : e w j ∈ J := by
      have h := abs_error_le (b := b) ha₀.ne' (x := x w) hα j
      have hh : |(e w j : ℝ)| ≤ (a : ℝ) + b :=
        h.trans (mul_le_of_le_one_left (by positivity) (by norm_num))
      exact mem_Icc.mpr (abs_le.mp (by exact_mod_cast hh))
    have hEnt := entropy_le_log_card F p (fun w (j : Fin m) => e w j)
      (Fintype.piFinset (fun _ : Fin m => J)) (fun w _ => Fintype.mem_piFinset.mpr (he w)) hp
    simp only [hp₁, one_mul, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
      Nat.cast_pow, Real.log_pow] at hEnt
    have hmn : (m : ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hm))
    have hc := mul_le_mul_of_nonneg_right hmn hJlog
    have hE : 0 ≤ E := sum_nonneg fun w hw => mul_nonneg (hp w hw)
      (sum_nonneg fun j _ => hG.nonneg _)
    have hT : 0 ≤ T := sum_nonneg fun w hw => mul_nonneg (hp w hw) (Nat.cast_nonneg _)
    have ht : 0 ≤ tail := sum_nonneg fun _ _ => condEntropy_nonneg _ _ _ _ hp
    change H ≤ _ at hEnt
    unfold A
    linarith only [hEnt, hc, hA₀, hE, mul_nonneg hε.le hn₀.le,
      mul_nonneg (zero_le_one.trans hν₁) hT, ht]

end RationalSelfSimilarMeasures.RoundedOrbit
