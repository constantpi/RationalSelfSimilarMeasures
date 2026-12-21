import RationalSelfSimilarMeasures.Section13GoodMarks
import RationalSelfSimilarMeasures.Gibbs

/-!
# Section 13.3 (Stage 4): Large Deviations, Relative Entropy, and Equation (42)

This module proves **Equation (42)** in [Information in exceptional windows](../PROOF.md#information-in-exceptional-windows):

1. **Reference Bernoulli product distribution and `D_n`**:
   - `bernoulliProductMass p₀ n ω = ∏ j : Fin n, if ω j then p₀ else 1 - p₀`
   - `envLawKL I p env p₀ = finiteKL univ (outputMass I p env) (bernoulliProductMass p₀ n)`
2. **Binary KL and disjoint-block Chernoff bound**:
   - `binaryKL p₀ d = d * log (d / p₀) + (1 - d) * log ((1 - d) / (1 - p₀)) > 0`
     for `0 < p₀ < d < 1`.
   - `bernoulli_disjoint_exception_le`: for any disjoint family `V` of length-`L`
     intervals in `[0, n)`,
     `∑_{ω ∈ Exc(V)} π(ω) ≤ exp(-binaryKL p₀ d * L * |V|)`.
3. **Finite KL support lower bound and conditioning inequality**:
   - `neg_log_ref_sum_le_finiteKL`: `-log (∑_{e ∈ S} π e) ≤ D(q ‖ π)` when `q` is
     supported on `S`.
   - `sum_fiber_kl_le_kl_add_entropy`:
     `∑_v m_v * D(q_v ‖ π) ≤ D(q_env ‖ π) + H(V)`.
   - Combined consequence:
     `binaryKL p₀ d * L * E[|V_good|] ≤ D_n + H(V_good)`.
4. **Equation (42)** (`expected_exceptionFamily_le`):
   ```
   ∃ C_d > 0, ∀ K B δ η, ∃ C_log > 0, ∃ L₀ > 0, ∀ L ≥ L₀, ∀ n I p x env,
     L * E[M] ≤ η * K_n + C_d * (D_n + 1) + C_log * log (n + 2)
   ```
   where `C_d = (binaryKL p₀ d)⁻¹` is statically independent of `L, η, δ, K, B, n`
   and the finite joint distribution.
-/

namespace RationalSelfSimilarMeasures.RoundedOrbit

open Finset MeasureTheory
open scoped BigOperators

noncomputable section

/-! ### Part 1: Reference Bernoulli product law and `D_n` -/

/-- IID Bernoulli(`p₀`) product probability mass on `{false, true}^n`. -/
def bernoulliProductMass (p₀ : ℝ) (n : ℕ) (ω : Fin n → Bool) : ℝ :=
  ∏ j : Fin n, if ω j then p₀ else 1 - p₀

theorem bernoulliProductMass_pos {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    (n : ℕ) (ω : Fin n → Bool) : 0 < bernoulliProductMass p₀ n ω := by
  unfold bernoulliProductMass
  refine prod_pos fun j _ => ?_
  split_ifs <;> linarith

theorem sum_bernoulliProductMass (p₀ : ℝ) (n : ℕ) :
    ∑ ω : Fin n → Bool, bernoulliProductMass p₀ n ω = 1 := by
  unfold bernoulliProductMass
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => if b then p₀ else 1 - p₀)]
  refine prod_eq_one fun _ _ => ?_
  simp

/-- Relative entropy `D_n = D(L(ω) ‖ π^n)` of the environment marginal `env` with
respect to the IID Bernoulli(`p₀`) product law on `Fin n → Bool`. -/
def envLawKL {Ω : Type*} (I : Finset Ω) (p : Ω → ℝ) {n : ℕ}
    (env : Ω → Fin n → Bool) (p₀ : ℝ) : ℝ :=
  finiteKL (univ : Finset (Fin n → Bool))
    (FiniteInformation.outputMass I p env)
    (bernoulliProductMass p₀ n)

/-! ### Part 2: Binary KL and disjoint-block Chernoff bound -/

/-- Binary Kullback–Leibler divergence `D(Bernoulli(d) ‖ Bernoulli(p₀))`. -/
def binaryKL (p₀ d : ℝ) : ℝ :=
  d * Real.log (d / p₀) + (1 - d) * Real.log ((1 - d) / (1 - p₀))

theorem binaryKL_pos {p₀ d : ℝ} (hp₀ : 0 < p₀) (hp₀d : p₀ < d) (hd1 : d < 1) :
    0 < binaryKL p₀ d := by
  have hd0 : 0 < d := hp₀.trans hp₀d
  have h1p : 0 < 1 - p₀ := by linarith
  have h1d : 0 < 1 - d := by linarith
  have h1 : d - p₀ < d * Real.log (d / p₀) := by
    have hne : p₀ / d ≠ 1 := by
      intro h; exact hp₀d.ne ((div_eq_one_iff_eq hd0.ne').mp h)
    have hlt := Real.log_lt_sub_one_of_pos (div_pos hp₀ hd0) hne
    rw [Real.log_div hp₀.ne' hd0.ne'] at hlt
    have hmul := mul_lt_mul_of_pos_left hlt hd0
    have hcancel : d * (p₀ / d - 1) = p₀ - d := by field_simp [hd0.ne']
    rw [hcancel] at hmul
    rw [Real.log_div hd0.ne' hp₀.ne']
    linarith
  have h2 : (1 - d) - (1 - p₀) < (1 - d) * Real.log ((1 - d) / (1 - p₀)) := by
    have hne : (1 - p₀) / (1 - d) ≠ 1 := by
      intro h
      have := (div_eq_one_iff_eq h1d.ne').mp h
      linarith
    have hlt := Real.log_lt_sub_one_of_pos (div_pos h1p h1d) hne
    rw [Real.log_div h1p.ne' h1d.ne'] at hlt
    have hmul := mul_lt_mul_of_pos_left hlt h1d
    have hcancel : (1 - d) * ((1 - p₀) / (1 - d) - 1) = (1 - p₀) - (1 - d) := by
      field_simp [h1d.ne']
    rw [hcancel] at hmul
    rw [Real.log_div h1d.ne' h1p.ne']
    linarith
  unfold binaryKL
  linarith

/-- Event of all environments `ω : Fin n → Bool` for which every interval in `V`
satisfies the environment exception condition `isEnvException ω d t L`. -/
def envExceptionEvent (n : ℕ) (d : ℝ) (L : ℕ) (V : Finset ℕ) : Finset (Fin n → Bool) :=
  letI := Classical.decPred fun (ω : Fin n → Bool) => ∀ t ∈ V, isEnvException ω d t L
  univ.filter fun ω => ∀ t ∈ V, isEnvException ω d t L

theorem mem_envExceptionEvent {n L : ℕ} {d : ℝ} {V : Finset ℕ} {ω : Fin n → Bool} :
    ω ∈ envExceptionEvent n d L V ↔ ∀ t ∈ V, isEnvException ω d t L := by
  classical
  unfold envExceptionEvent
  simp only [mem_filter, mem_univ, true_and]

/-- **Disjoint-block Chernoff bound**: under the IID Bernoulli(`p₀`) product law,
for any disjoint family `V` of length-`L` intervals in `[0, n)`,
`Pr_{π^n}(∀ t ∈ V, ∑_{j ∈ [t, t+L)} ω_j ≥ d L) ≤ exp(-binaryKL p₀ d * L * |V|)`. -/
theorem bernoulli_disjoint_exception_le {p₀ d : ℝ} (hp₀ : 0 < p₀) (hp₀d : p₀ < d) (hd1 : d < 1)
    {n L : ℕ} {V : Finset ℕ} (hV : IsDisjointIntervalFamily n L V) :
    (∑ ω ∈ envExceptionEvent n d L V, bernoulliProductMass p₀ n ω) ≤
      Real.exp (-binaryKL p₀ d * (L : ℝ) * (V.card : ℝ)) := by
  classical
  have hd0 : 0 < d := hp₀.trans hp₀d
  have h1p : 0 < 1 - p₀ := by linarith
  have h1d : 0 < 1 - d := by linarith
  -- Optimal Chernoff tilt `lam = log ((d * (1 - p₀)) / ((1 - d) * p₀)) > 0`.
  let r : ℝ := (d * (1 - p₀)) / ((1 - d) * p₀)
  have hr_gt1 : 1 < r := by
    dsimp [r]
    rw [one_lt_div (mul_pos h1d hp₀)]
    nlinarith
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
  let lam : ℝ := Real.log r
  have hlam_pos : 0 < lam := Real.log_pos hr_gt1
  have hexp_lam : Real.exp lam = r := Real.exp_log hr_pos
  have hmgf : p₀ * Real.exp lam + (1 - p₀) = (1 - p₀) / (1 - d) := by
    rw [hexp_lam]
    dsimp [r]
    field_simp [hp₀.ne', h1d.ne']
    ring
  -- Key exponent identity: `exp(-lam * d) * ((1 - p₀) / (1 - d)) = exp(-binaryKL p₀ d)`.
  have hexp_step :
      Real.exp (-lam * d) * ((1 - p₀) / (1 - d)) = Real.exp (-binaryKL p₀ d) := by
    have h1 : (1 - p₀) / (1 - d) = Real.exp (Real.log ((1 - p₀) / (1 - d))) :=
      (Real.exp_log (div_pos h1p h1d)).symm
    rw [h1, ← Real.exp_add]
    congr 1
    dsimp [lam, r, binaryKL]
    rw [Real.log_div (mul_pos hd0 h1p).ne' (mul_pos h1d hp₀).ne',
      Real.log_mul hd0.ne' h1p.ne', Real.log_mul h1d.ne' hp₀.ne',
      Real.log_div hd0.ne' hp₀.ne', Real.log_div h1d.ne' h1p.ne',
      Real.log_div h1p.ne' h1d.ne']
    ring
  -- Active coordinate set `S_V ⊆ Fin n`: disjoint union of the `|V|` length-`L` blocks.
  let blk (t : ℕ) : Finset (Fin n) := univ.filter fun j : Fin n => t ≤ j.val ∧ j.val < t + L
  have hblk_disj : (V : Set ℕ).PairwiseDisjoint blk := by
    intro t₁ ht₁ t₂ ht₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    have h1 := (mem_filter.mp hj₁).2
    have h2 := (mem_filter.mp hj₂).2
    rcases hV.2 t₁ ht₁ t₂ ht₂ hne with h12 | h21 <;> omega
  have hblk_card (t : ℕ) (ht : t ∈ V) : (blk t).card = L := by
    have htL : t + L ≤ n := hV.1 t ht
    let f : Fin L → Fin n := fun k => ⟨t + k.val, by omega⟩
    have himg : univ.image f = blk t := by
      ext j
      simp only [blk, mem_image, mem_univ, true_and, mem_filter]
      constructor
      · rintro ⟨k, rfl⟩; dsimp [f]; exact ⟨Nat.le_add_right t k.val, by have := k.isLt; omega⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨j.val - t, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩
    rw [← himg, card_image_of_injective _ (fun k₁ k₂ h => Fin.ext (by
      have := congrArg Fin.val h; dsimp [f] at this; omega)), card_univ, Fintype.card_fin]
  let S_V : Finset (Fin n) := V.biUnion blk
  have hSV_card : S_V.card = V.card * L := by
    rw [card_biUnion hblk_disj, sum_congr rfl hblk_card, sum_const, smul_eq_mul]
  -- Count of `true` entries in `blk t` equals `envExceptionCount ω t L`.
  have hblk_exc (ω : Fin n → Bool) (t : ℕ) (ht : t ∈ V) :
      ((blk t).filter fun j => ω j = true).card = envExceptionCount ω t L := by
    by_cases hL0 : L = 0
    · subst hL0
      have hb0 : blk t = ∅ := by
        ext j; simp only [blk, mem_filter, mem_univ, true_and, notMem_empty, iff_false]; omega
      simp [hb0, envExceptionCount]
    have htL : t + L ≤ n := hV.1 t ht
    have hn0 : 0 < n := by omega
    unfold envExceptionCount
    let f : ℕ → Fin n := fun k => if h : t + k < n then ⟨t + k, h⟩ else ⟨0, hn0⟩
    symm
    refine card_bij (fun k _ => f k) ?_ ?_ ?_
    · intro k hk
      have hkL : k < L := mem_range.mp (mem_filter.mp hk).1
      have htk : t + k < n := by omega
      have hω : ω ⟨t + k, htk⟩ = true := by
        have h := (mem_filter.mp hk).2
        rw [dif_pos htk] at h
        exact h
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · dsimp [f]; rw [dif_pos htk]; dsimp; omega
      · dsimp [f]; rw [dif_pos htk]; exact hω
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 : t + k₁ < n := by have := mem_range.mp (mem_filter.mp hk₁).1; omega
      have h2 : t + k₂ < n := by have := mem_range.mp (mem_filter.mp hk₂).1; omega
      dsimp [f] at heq
      rw [dif_pos h1, dif_pos h2] at heq
      have := congrArg Fin.val heq
      dsimp at this; omega
    · intro j hj
      have hj_blk := (mem_filter.mp (mem_filter.mp hj).1).2
      have hj_true := (mem_filter.mp hj).2
      refine ⟨j.val - t, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, ?_⟩
      · have htk : t + (j.val - t) < n := by omega
        rw [dif_pos htk]
        convert hj_true using 2
        exact Fin.ext (by dsimp; omega)
      · have htk : t + (j.val - t) < n := by omega
        dsimp [f]; rw [dif_pos htk]
        exact Fin.ext (by dsimp; omega)
  -- Tilted weight `w_tilt ω` on `Fin n → Bool`.
  let w_tilt (ω : Fin n → Bool) : ℝ :=
    ∏ j : Fin n,
      if j ∈ S_V then (if ω j then p₀ * Real.exp lam else 1 - p₀)
      else (if ω j then p₀ else 1 - p₀)
  have hw_tilt_nonneg (ω : Fin n → Bool) : 0 ≤ w_tilt ω := by
    refine prod_nonneg fun j _ => ?_
    split_ifs <;> positivity
  have hsum_tilt : ∑ ω : Fin n → Bool, w_tilt ω = ((1 - p₀) / (1 - d)) ^ (V.card * L) := by
    dsimp only [w_tilt]
    rw [← Fintype.prod_sum (fun (j : Fin n) (b : Bool) =>
      if j ∈ S_V then (if b then p₀ * Real.exp lam else 1 - p₀)
      else (if b then p₀ else 1 - p₀))]
    have hcoord (j : Fin n) :
        (∑ b : Bool,
          if j ∈ S_V then (if b then p₀ * Real.exp lam else 1 - p₀)
          else (if b then p₀ else 1 - p₀)) =
        if j ∈ S_V then (1 - p₀) / (1 - d) else 1 := by
      split_ifs with hj
      · simp [hmgf]
      · simp
    rw [prod_congr rfl fun j _ => hcoord j, prod_ite, prod_const_one, mul_one, prod_const,
      show (univ.filter fun j : Fin n => j ∈ S_V) = S_V by ext j; simp, hSV_card]
  -- Pointwise lower bound on `w_tilt ω` for every `ω ∈ envExceptionEvent n d L V`.
  have hpt (ω : Fin n → Bool) (hω : ω ∈ envExceptionEvent n d L V) :
      Real.exp (lam * d * (L : ℝ) * (V.card : ℝ)) * bernoulliProductMass p₀ n ω ≤ w_tilt ω := by
    have hω_all := mem_envExceptionEvent.mp hω
    let k_SV : ℕ := (S_V.filter fun j => ω j = true).card
    have hk_eq : k_SV = ∑ t ∈ V, envExceptionCount ω t L := by
      dsimp only [k_SV, S_V]
      rw [Finset.filter_biUnion, card_biUnion]
      · exact sum_congr rfl fun t ht => hblk_exc ω t ht
      · intro t₁ ht₁ t₂ ht₂ hne
        exact (hblk_disj ht₁ ht₂ hne).mono (filter_subset _ _) (filter_subset _ _)
    have hk_ge : d * (L : ℝ) * (V.card : ℝ) ≤ (k_SV : ℝ) := by
      rw [hk_eq, Nat.cast_sum]
      calc
        d * (L : ℝ) * (V.card : ℝ) = ∑ _t ∈ V, d * (L : ℝ) := by
          rw [sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ t ∈ V, (envExceptionCount ω t L : ℝ) :=
          sum_le_sum fun t ht => (hω_all t ht).2
    have hratio : w_tilt ω = Real.exp (lam * (k_SV : ℝ)) * bernoulliProductMass p₀ n ω := by
      unfold bernoulliProductMass
      dsimp only [w_tilt]
      have hfactor : ∀ j : Fin n,
          (if j ∈ S_V then (if ω j then p₀ * Real.exp lam else 1 - p₀)
           else (if ω j then p₀ else 1 - p₀)) =
          (if j ∈ S_V ∧ ω j = true then Real.exp lam else 1) * (if ω j then p₀ else 1 - p₀) := by
        intro j
        by_cases hj : j ∈ S_V <;> cases h : ω j <;> simp [hj, mul_comm]
      rw [prod_congr rfl fun j _ => hfactor j, prod_mul_distrib]
      congr 1
      rw [prod_ite, prod_const_one, mul_one, prod_const, ← Real.exp_nat_mul]
      have hcard_eq : (univ.filter fun j : Fin n => j ∈ S_V ∧ ω j = true).card = k_SV := by
        congr 1; ext j; simp [S_V]
      rw [hcard_eq, mul_comm]
    rw [hratio]
    refine mul_le_mul_of_nonneg_right ?_ (bernoulliProductMass_pos hp₀ (hp₀d.trans hd1) n ω).le
    exact Real.exp_le_exp.mpr (by nlinarith)
  -- Sum over `envExceptionEvent n d L V ⊆ univ` and multiply by `exp(-lam * d * L * |V|)`.
  have hsum_le :
      Real.exp (lam * d * (L : ℝ) * (V.card : ℝ)) *
        (∑ ω ∈ envExceptionEvent n d L V, bernoulliProductMass p₀ n ω) ≤
      ((1 - p₀) / (1 - d)) ^ (V.card * L) := by
    rw [mul_sum]
    calc
      ∑ ω ∈ envExceptionEvent n d L V,
          Real.exp (lam * d * (L : ℝ) * (V.card : ℝ)) * bernoulliProductMass p₀ n ω
        ≤ ∑ ω ∈ envExceptionEvent n d L V, w_tilt ω := sum_le_sum hpt
      _ ≤ ∑ ω : Fin n → Bool, w_tilt ω :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ω _ _ => hw_tilt_nonneg ω
      _ = ((1 - p₀) / (1 - d)) ^ (V.card * L) := hsum_tilt
  have hmul := mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos (-lam * d * (L : ℝ) * (V.card : ℝ))).le
  have hlhs : Real.exp (-lam * d * (L : ℝ) * (V.card : ℝ)) *
      (Real.exp (lam * d * (L : ℝ) * (V.card : ℝ)) *
        ∑ ω ∈ envExceptionEvent n d L V, bernoulliProductMass p₀ n ω) =
      ∑ ω ∈ envExceptionEvent n d L V, bernoulliProductMass p₀ n ω := by
    rw [← mul_assoc, ← Real.exp_add, show -lam * d * (L : ℝ) * (V.card : ℝ) +
      lam * d * (L : ℝ) * (V.card : ℝ) = 0 by ring, Real.exp_zero, one_mul]
  have hrhs : Real.exp (-lam * d * (L : ℝ) * (V.card : ℝ)) *
      ((1 - p₀) / (1 - d)) ^ (V.card * L) =
      Real.exp (-binaryKL p₀ d * (L : ℝ) * (V.card : ℝ)) := by
    have hpow : Real.exp (-lam * d * (L : ℝ) * (V.card : ℝ)) =
        (Real.exp (-lam * d)) ^ (V.card * L) := by
      rw [← Real.exp_nat_mul]
      congr 1; push_cast; ring
    rw [hpow, ← mul_pow, hexp_step, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  linarith

/-! ### Part 3: Finite KL support lower bound and conditioning inequality -/

/-- Support lower bound for finite KL divergence: if a probability mass function `q`
is supported on `S ⊆ univ` and `π` is everywhere positive, then
`-log (∑_{e ∈ S} π e) ≤ finiteKL univ q π`. -/
theorem neg_log_ref_sum_le_finiteKL {α : Type*} [Fintype α]
    {q π : α → ℝ} {S : Finset α}
    (hq_nn : ∀ e, 0 ≤ q e) (hq_sum : ∑ e : α, q e = 1)
    (hsupp : ∀ e, e ∉ S → q e = 0)
    (hπ_pos : ∀ e, 0 < π e) :
    -Real.log (∑ e ∈ S, π e) ≤ finiteKL univ q π := by
  have hqS_sum : ∑ e ∈ S, q e = 1 := by
    rw [← hq_sum]
    exact sum_subset (subset_univ S) fun e _ he => hsupp e he
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty.mp hemp, sum_empty] at hqS_sum
    exact zero_ne_one hqS_sum
  let Z : ℝ := ∑ e ∈ S, π e
  have hZ_pos : 0 < Z := sum_pos (fun e _ => hπ_pos e) hSne
  let r (e : α) : ℝ := π e / Z
  have hr_sum : ∑ e ∈ S, r e = 1 := by
    dsimp [r]; rw [← sum_div]; exact div_self hZ_pos.ne'
  have hpt (e : α) (he : e ∈ S) :
      q e - r e ≤ q e * (Real.log (q e) - Real.log (π e)) + q e * Real.log Z := by
    by_cases hq0 : q e = 0
    · rw [hq0]; simp [div_nonneg (hπ_pos e).le hZ_pos.le, r]
    · have hq_pos : 0 < q e := lt_of_le_of_ne (hq_nn e) (Ne.symm hq0)
      have hr_pos : 0 < r e := div_pos (hπ_pos e) hZ_pos
      have hlog := Real.log_le_sub_one_of_pos (div_pos hr_pos hq_pos)
      rw [Real.log_div hr_pos.ne' hq_pos.ne'] at hlog
      have hlog_r : Real.log (r e) = Real.log (π e) - Real.log Z :=
        Real.log_div (hπ_pos e).ne' hZ_pos.ne'
      rw [hlog_r] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hq_pos.le
      have hcancel : q e * (r e / q e - 1) = r e - q e := by field_simp [hq_pos.ne']
      rw [hcancel] at hmul
      linarith
  have hsum := sum_le_sum hpt
  rw [sum_sub_distrib, hqS_sum, hr_sum, sub_self, sum_add_distrib, ← sum_mul, hqS_sum, one_mul] at hsum
  have hkl_eq : finiteKL univ q π = ∑ e ∈ S, q e * (Real.log (q e) - Real.log (π e)) := by
    unfold finiteKL
    symm
    exact sum_subset (subset_univ S) fun e _ he => by rw [hsupp e he, zero_mul]
  rw [hkl_eq]
  linarith

/-- Finite KL conditioning inequality combined with the support lower bound:
if `env w ∈ S (V w)` for all `w ∈ I`, then
`∑ w ∈ I, p w * (-log (∑_{e ∈ S (V w)} π e)) ≤ D(L(env) ‖ π) + H(V)`. -/
theorem expected_neg_log_ref_event_le_kl_add_entropy {Ω α β : Type*}
    [Fintype α] [DecidableEq β]
    (I : Finset Ω) (p : Ω → ℝ) (env : Ω → α) (V : Ω → β)
    (π : α → ℝ) (S : β → Finset α)
    (hp : ∀ w ∈ I, 0 ≤ p w) (hp₁ : ∑ w ∈ I, p w = 1)
    (hπ_pos : ∀ e, 0 < π e)
    (hmem : ∀ w ∈ I, env w ∈ S (V w)) :
    (∑ w ∈ I, p w * (-Real.log (∑ e ∈ S (V w), π e))) ≤
      finiteKL univ (FiniteInformation.outputMass I p env) π +
        FiniteInformation.entropy I p V := by
  classical
  let J : Finset β := I.image V
  let m (v : β) : ℝ := FiniteInformation.outputMass I p V v
  let q_env (e : α) : ℝ := FiniteInformation.outputMass I p env e
  let c (v : β) (e : α) : ℝ := FiniteInformation.outputMass I p (fun w => (V w, env w)) (v, e)
  have hm_nn (v : β) : 0 ≤ m v := FiniteInformation.outputMass_nonneg I p V hp v
  have hc_nn (v : β) (e : α) : 0 ≤ c v e :=
    FiniteInformation.outputMass_nonneg I p (fun w => (V w, env w)) hp (v, e)
  have hq_nn (e : α) : 0 ≤ q_env e := FiniteInformation.outputMass_nonneg I p env hp e
  -- Marginal identities for `c v e`.
  have hc_sum_e (v : β) : ∑ e : α, c v e = m v := by
    dsimp only [c, m, FiniteInformation.outputMass]
    rw [← sum_fiberwise_of_maps_to (t := univ) (g := env) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun e _ => ?_
    refine sum_congr ?_ (fun _ _ => rfl)
    ext w
    simp only [mem_filter, Prod.mk.injEq, and_assoc]
  have hc_sum_v (e : α) : ∑ v ∈ J, c v e = q_env e := by
    dsimp only [c, q_env, FiniteInformation.outputMass]
    rw [← sum_fiberwise_of_maps_to (t := J) (g := V)
      (fun w hw => mem_image_of_mem V (mem_filter.mp hw).1)]
    refine sum_congr rfl fun v _ => ?_
    refine sum_congr ?_ (fun _ _ => rfl)
    ext w
    simp only [mem_filter, Prod.mk.injEq]
    tauto
  have hm_sum : ∑ v ∈ J, m v = 1 :=
    (FiniteInformation.sum_outputMass I p V J (fun w hw => mem_image_of_mem V hw)).trans hp₁
  have hc_le_q (v : β) (hv : v ∈ J) (e : α) : c v e ≤ q_env e := by
    rw [← hc_sum_v e]
    exact single_le_sum (fun u _ => hc_nn u e) hv
  -- Step 1: For each `v ∈ J` with `m v > 0`, apply `neg_log_ref_sum_le_finiteKL` to `q_v e = c v e / m v`.
  have hfib (v : β) (hv : v ∈ J) :
      m v * (-Real.log (∑ e ∈ S v, π e)) ≤
        (∑ e : α, c v e * (Real.log (c v e) - Real.log (π e))) - m v * Real.log (m v) := by
    by_cases hm0 : m v = 0
    · have hc0 (e : α) : c v e = 0 :=
        le_antisymm ((single_le_sum (fun u _ => hc_nn v u) (mem_univ e)).trans_eq ((hc_sum_e v).trans hm0))
          (hc_nn v e)
      rw [hm0, zero_mul, zero_mul, sub_zero]
      exact le_of_eq (sum_eq_zero fun e _ => by rw [hc0 e, zero_mul]).symm
    · have hm_pos : 0 < m v := lt_of_le_of_ne (hm_nn v) (Ne.symm hm0)
      let q_v (e : α) : ℝ := c v e / m v
      have hqv_nn (e : α) : 0 ≤ q_v e := div_nonneg (hc_nn v e) hm_pos.le
      have hqv_sum : ∑ e : α, q_v e = 1 := by
        dsimp [q_v]; rw [← sum_div, hc_sum_e v]; exact div_self hm_pos.ne'
      have hqv_supp (e : α) (he : e ∉ S v) : q_v e = 0 := by
        have hc0 : c v e = 0 := by
          dsimp only [c, FiniteInformation.outputMass]
          refine sum_eq_zero fun w hw => ?_
          have hw' : w ∈ I ∧ (V w, env w) = (v, e) := by simpa only [mem_filter] using hw
          have hve := Prod.mk.inj hw'.2
          have hmem_w := hmem w hw'.1
          rw [hve.1, hve.2] at hmem_w
          exact absurd hmem_w he
        dsimp [q_v]; rw [hc0, zero_div]
      have hkl := neg_log_ref_sum_le_finiteKL hqv_nn hqv_sum hqv_supp hπ_pos
      have hmul := mul_le_mul_of_nonneg_left hkl hm_pos.le
      refine hmul.trans_eq ?_
      unfold finiteKL
      rw [mul_sum]
      have hterm (e : α) :
          m v * (q_v e * (Real.log (q_v e) - Real.log (π e))) =
            c v e * (Real.log (c v e) - Real.log (π e)) - c v e * Real.log (m v) := by
        by_cases hc0 : c v e = 0
        · dsimp [q_v]; rw [hc0, zero_div]; ring
        · have hc_pos : 0 < c v e := lt_of_le_of_ne (hc_nn v e) (Ne.symm hc0)
          dsimp [q_v]
          rw [Real.log_div hc_pos.ne' hm_pos.ne']
          field_simp [hm_pos.ne']
          ring
      rw [sum_congr rfl fun e _ => hterm e, sum_sub_distrib, ← sum_mul, hc_sum_e v]
  -- Step 2: Sum over `v ∈ J` and compare `∑_v c v e * log (c v e) ≤ q_env e * log (q_env e)`.
  have hsum_fib := sum_le_sum hfib
  have hlhs_eq : ∑ v ∈ J, m v * (-Real.log (∑ e ∈ S v, π e)) =
      ∑ w ∈ I, p w * (-Real.log (∑ e ∈ S (V w), π e)) := by
    rw [← sum_fiberwise_of_maps_to (t := J) (g := V) (fun w hw => mem_image_of_mem V hw)]
    refine sum_congr rfl fun v _ => ?_
    dsimp only [m, FiniteInformation.outputMass]
    trans (∑ w ∈ I.filter (fun w => V w = v), p w) * (-Real.log (∑ e ∈ S v, π e))
    · refine congrArg (· * _) (sum_congr (by ext w; simp only [mem_filter]) (fun _ _ => rfl))
    · rw [sum_mul]
      refine sum_congr rfl fun w hw => ?_
      rw [(mem_filter.mp hw).2]
  have hkl_part :
      (∑ v ∈ J, ∑ e : α, c v e * (Real.log (c v e) - Real.log (π e))) ≤
        finiteKL univ q_env π := by
    rw [sum_comm]
    unfold finiteKL
    refine sum_le_sum fun e _ => ?_
    calc
      (∑ v ∈ J, c v e * (Real.log (c v e) - Real.log (π e)))
        ≤ ∑ v ∈ J, c v e * (Real.log (q_env e) - Real.log (π e)) := by
          refine sum_le_sum fun v hv => ?_
          by_cases hc0 : c v e = 0
          · rw [hc0, zero_mul, zero_mul]
          · have hc_pos : 0 < c v e := lt_of_le_of_ne (hc_nn v e) (Ne.symm hc0)
            refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) hc_pos.le
            exact Real.log_le_log hc_pos (hc_le_q v hv e)
      _ = q_env e * (Real.log (q_env e) - Real.log (π e)) := by
          rw [← sum_mul, hc_sum_v e]
  have hent_part : -(∑ v ∈ J, m v * Real.log (m v)) = FiniteInformation.entropy I p V := by
    rw [FiniteInformation.entropy_eq_alphabet I p V J (fun w hw => mem_image_of_mem V hw)]
    unfold massEntropy
    dsimp only
    rw [hm_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun v _ => ?_
    change -(m v * Real.log (m v)) = m v * Real.log (1 / m v)
    rw [one_div, Real.log_inv]; ring
  rw [hlhs_eq] at hsum_fib
  rw [sum_sub_distrib] at hsum_fib
  linarith

/-! ### Part 4: Pointwise `M` bound, `A` selection, and Equation (42) -/

/-- Existence of an integer expansion factor `A ≥ 2` satisfying `(A - 1) log a > log (b / a)`. -/
theorem exists_expansion_factor {a b : ℕ} (ha : 1 < a) (_hab : a < b) :
    ∃ A : ℕ, 2 ≤ A ∧ Real.log ((b : ℝ) / a) < ((A - 1 : ℕ) : ℝ) * Real.log (a : ℝ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans ha)
  have hloga : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast ha)
  let A : ℕ := max 2 (Nat.ceil (Real.log ((b : ℝ) / a) / Real.log (a : ℝ)) + 2)
  refine ⟨A, le_max_left 2 _, ?_⟩
  have hA1 : Nat.ceil (Real.log ((b : ℝ) / a) / Real.log (a : ℝ)) + 1 ≤ A - 1 := by
    have : Nat.ceil (Real.log ((b : ℝ) / a) / Real.log (a : ℝ)) + 2 ≤ A := le_max_right 2 _
    omega
  have h1 : Real.log ((b : ℝ) / a) / Real.log (a : ℝ) < ((A - 1 : ℕ) : ℝ) := by
    have h2 : (Nat.ceil (Real.log ((b : ℝ) / a) / Real.log (a : ℝ)) : ℝ) + 1 ≤ ((A - 1 : ℕ) : ℝ) := by
      exact_mod_cast hA1
    linarith [Nat.le_ceil (Real.log ((b : ℝ) / a) / Real.log (a : ℝ))]
  exact (div_lt_iff₀ hloga).mp h1

/-- Deterministic upper bound `|V| ≤ (C_M / L) * (distSqSum + 1)` from the `δ L`
information requirement and candidate count bound. -/
theorem maxExceptionFamily_card_le {a b n K L : ℕ} (ha : 1 < a) (hc : a.Coprime b) (hL : 0 < L)
    {B δ d : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) {α : ℝ} (hα : α ∈ alphaInterval)
    {Ω : Type*} (I : Finset Ω) (p x : Ω → ℝ) (env : Fin n → Bool)
    (hp : ∀ u ∈ I, 0 ≤ p u) (w : Ω) :
    let β := (b : ℝ) / a
    let y (u : Ω) := rounded β α (x u)
    ((maxExceptionFamily a b n K B I p y env d δ L w).card : ℝ) ≤
      (2 * ((K : ℝ) + 1) * B * (8 * ((a : ℝ) + b) ^ 2 + 2) / (δ * (L : ℝ))) *
        (distSqSum β n (x w) + 1) := by
  dsimp only
  let β := (b : ℝ) / a
  let y (u : Ω) := rounded β α (x u)
  let V := maxExceptionFamily a b n K B I p y env d δ L w
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hV := maxExceptionFamily_isExceptionFamily a b n K B I p y env d δ L w
  -- Total `truncSelfInfo` over `V` is `≥ |V| * (δ * L)` and `≤ ∑_{j < n} truncSelfInfo j`.
  have hdisj : (V : Set ℕ).PairwiseDisjoint (fun t => Ico t (t + L)) := by
    intro t₁ ht₁ t₂ ht₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    have h1 := mem_Ico.mp hj₁
    have h2 := mem_Ico.mp hj₂
    rcases hV.1.2 t₁ ht₁ t₂ ht₂ hne with h12 | h21 <;> omega
  have hsub : V.biUnion (fun t => Ico t (t + L)) ⊆ range n := by
    intro j hj
    obtain ⟨t, ht, hj'⟩ := mem_biUnion.mp hj
    have htL := hV.1.1 t ht
    have := (mem_Ico.mp hj').2
    exact mem_range.mpr (by omega)
  have hinfo_lb : (V.card : ℝ) * (δ * (L : ℝ)) ≤
      ∑ j ∈ range n, truncSelfInfo a b n K B I p y j w := by
    calc
      (V.card : ℝ) * (δ * (L : ℝ)) = ∑ _t ∈ V, δ * (L : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ V, ∑ j ∈ Ico t (t + L), truncSelfInfo a b n K B I p y j w := by
          refine sum_le_sum fun t ht => ?_
          have hheavy : δ * (L : ℝ) ≤ ∑ j ∈ range L, truncSelfInfo a b n K B I p y (t + j) w :=
            (hV.2 t ht).2
          have hico : ∑ j ∈ Ico t (t + L), truncSelfInfo a b n K B I p y j w =
              ∑ j ∈ range L, truncSelfInfo a b n K B I p y (t + j) w := by
            rw [show Ico t (t + L) = Ico (0 + t) (L + t) by simp [add_comm],
              ← Finset.sum_Ico_add' (fun j => truncSelfInfo a b n K B I p y j w) 0 L t]
            simp [Nat.Ico_zero_eq_range, add_comm]
          linarith
      _ = ∑ j ∈ V.biUnion (fun t => Ico t (t + L)), truncSelfInfo a b n K B I p y j w :=
          (sum_biUnion hdisj).symm
      _ ≤ ∑ j ∈ range n, truncSelfInfo a b n K B I p y j w :=
          sum_le_sum_of_subset_of_nonneg hsub fun j _ _ =>
            truncSelfInfo_nonneg a b n K hB I p y hp j w
  -- Upper bound `∑_{j < n} truncSelfInfo j ≤ B * |candidates|`.
  have hinfo_ub : (∑ j ∈ range n, truncSelfInfo a b n K B I p y j w) ≤
      B * (2 * ((K : ℝ) + 1) * ((eventCount a b (y w) 0 n : ℝ) + 1)) := by
    have h1 : (∑ j ∈ range n, truncSelfInfo a b n K B I p y j w) ≤
        B * (((range n).filter fun j => candidateWidth a b (y w) n j ≤ K).card : ℝ) := by
      calc
        ∑ j ∈ range n, truncSelfInfo a b n K B I p y j w
          ≤ ∑ j ∈ range n, if candidateWidth a b (y w) n j ≤ K then B else 0 := by
            refine sum_le_sum fun j _ => ?_
            unfold truncSelfInfo
            split_ifs
            · exact min_le_right _ _
            · exact le_rfl
        _ = B * (((range n).filter fun j => candidateWidth a b (y w) n j ≤ K).card : ℝ) := by
            rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hB)
    exact_mod_cast candidate_card_le hc (y w) n K
  have hev := eventCount_le_distSqSum_add_one (b := b) ha0 hα n (x := x w)
  have hev1 : (eventCount a b (y w) 0 n : ℝ) + 1 ≤
      (8 * ((a : ℝ) + b) ^ 2 + 2) * (distSqSum β n (x w) + 1) := by
    nlinarith [distSqSum_nonneg β n (x w)]
  have htot : (V.card : ℝ) * (δ * (L : ℝ)) ≤
      2 * ((K : ℝ) + 1) * B * (8 * ((a : ℝ) + b) ^ 2 + 2) * (distSqSum β n (x w) + 1) := by
    have h2 : B * (2 * ((K : ℝ) + 1) * ((eventCount a b (y w) 0 n : ℝ) + 1)) ≤
        2 * ((K : ℝ) + 1) * B * (8 * ((a : ℝ) + b) ^ 2 + 2) * (distSqSum β n (x w) + 1) := by
      have hmul := mul_le_mul_of_nonneg_left hev1 (show 0 ≤ B * (2 * ((K : ℝ) + 1)) by positivity)
      linarith
    exact hinfo_lb.trans (hinfo_ub.trans h2)
  have hδL : 0 < δ * (L : ℝ) := mul_pos hδ (Nat.cast_pos.mpr hL)
  rw [div_mul_eq_mul_div, le_div_iff₀ hδL]
  exact htot

/-- Elementary square-root decay bound: `log (L + 2) / L ≤ 4 / √L` for `L ≥ 1`. -/
private theorem log_add_two_div_le_four_div_sqrt {L : ℕ} (hL : 1 ≤ L) :
    Real.log ((L : ℝ) + 2) / (L : ℝ) ≤ 4 / Real.sqrt (L : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hsqrt_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hL_pos
  have hlog_le : Real.log ((L : ℝ) + 2) ≤ 4 * Real.sqrt (L : ℝ) := by
    have h1 : Real.log ((L : ℝ) + 2) = 2 * Real.log (Real.sqrt ((L : ℝ) + 2)) := by
      rw [Real.log_sqrt (by positivity)]; ring
    have h2 : Real.log (Real.sqrt ((L : ℝ) + 2)) ≤ Real.sqrt ((L : ℝ) + 2) := by
      have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (L : ℝ) + 2))
      linarith
    have h3 : Real.sqrt ((L : ℝ) + 2) ≤ 2 * Real.sqrt (L : ℝ) := by
      rw [show (2 : ℝ) * Real.sqrt (L : ℝ) = Real.sqrt (4 * (L : ℝ)) by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  rw [div_le_div_iff₀ hL_pos hsqrt_pos]
  calc
    Real.log ((L : ℝ) + 2) * Real.sqrt (L : ℝ)
      ≤ (4 * Real.sqrt (L : ℝ)) * Real.sqrt (L : ℝ) :=
        mul_le_mul_of_nonneg_right hlog_le hsqrt_pos.le
    _ = 4 * (Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ)) := by ring
    _ = 4 * (L : ℝ) := by rw [Real.mul_self_sqrt hL_pos.le]

private theorem expected_exceptionFamily_le_of_params {a b A : ℕ}
    (ha : 1 < a) (hc : a.Coprime b)
    {p₀ d : ℝ} (hp₀ : 0 < p₀) (hp₀d : p₀ < d) (hd1 : d < 1)
    {K L n : ℕ} (hL_pos : 0 < L)
    {B δ η C_star J C_45 : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) (hη : 0 < η)
    (hC45_pos : 0 < C_45)
    {Ω : Type*} (I : Finset Ω) (p x : Ω → ℝ) (env : Ω → Fin n → Bool)
    (hp : ∀ w ∈ I, 0 ≤ p w) (hp₁ : ∑ w ∈ I, p w = 1)
    (h45_all : ∀ (y : Ω → ℕ → ℤ),
      let V (w : Ω) := maxExceptionFamily a b n K B I p y (env w) d δ L w
      let V_good (w : Ω) := goodFamily a b n K A L (y w) δ C_star J (V w)
      FiniteInformation.entropy I p V_good ≤
        C_45 * ((∑ w ∈ I, p w * ((V w).card : ℝ)) * Real.log ((L : ℝ) + 2) +
          Real.log ((n : ℝ) + 2)))
    (hL_dec : Nat.ceil ((8 * (binaryKL p₀ d)⁻¹ * C_45 *
        (2 * ((K : ℝ) + 1) * B * (8 * ((a : ℝ) + b) ^ 2 + 2) / δ) / η) ^ 2) + 1 ≤ L)
    (hint_bad : IntegrableOn (fun α =>
      let β := (b : ℝ) / a
      let y (u : Ω) := rounded β α (x u)
      ∑ w ∈ I, p w *
        ((badMarks (markSet a b n K (y w) L
            (maxExceptionFamily a b n K B I p y (env w) d δ L w))
          n A L δ C_star J).card : ℝ)) alphaInterval volume)
    (hbad_eta : (L : ℝ) * alphaAvg (fun α =>
      let β := (b : ℝ) / a
      let y (u : Ω) := rounded β α (x u)
      ∑ w ∈ I, p w *
        ((badMarks (markSet a b n K (y w) L
            (maxExceptionFamily a b n K B I p y (env w) d δ L w))
          n A L δ C_star J).card : ℝ)) ≤
      (η / 2) * meanDistSqCost ((b : ℝ) / a) n I p x) :
    let β := (b : ℝ) / a
    let C_d := (binaryKL p₀ d)⁻¹
    let C_log := C_d * C_45
    IntegrableOn (fun α =>
      let y (u : Ω) := rounded β α (x u)
      ∑ w ∈ I, p w *
        ((maxExceptionFamily a b n K B I p y (env w) d δ L w).card : ℝ))
      alphaInterval volume ∧
    (L : ℝ) * alphaAvg (fun α =>
      let y (u : Ω) := rounded β α (x u)
      ∑ w ∈ I, p w *
        ((maxExceptionFamily a b n K B I p y (env w) d δ L w).card : ℝ)) ≤
      η * meanDistSqCost β n I p x +
        C_d * (envLawKL I p env p₀ + 1) +
        C_log * Real.log ((n : ℝ) + 2) := by
  classical
  dsimp only
  let β := (b : ℝ) / a
  have hkl_pos : 0 < binaryKL p₀ d := binaryKL_pos hp₀ hp₀d hd1
  let C_d := (binaryKL p₀ d)⁻¹
  have hCd_pos : 0 < C_d := inv_pos.mpr hkl_pos
  let C_log := C_d * C_45
  let C_M : ℝ := 2 * ((K : ℝ) + 1) * B * (8 * ((a : ℝ) + b) ^ 2 + 2) / δ
  have hCM_nn : 0 ≤ C_M := by dsimp [C_M]; positivity
  let V_of (α : ℝ) (w : Ω) : Finset ℕ :=
    maxExceptionFamily a b n K B I p (fun u => rounded β α (x u)) (env w) d δ L w
  let P_of (α : ℝ) (w : Ω) : Finset ℕ := markSet a b n K (rounded β α (x w)) L (V_of α w)
  let good_of (α : ℝ) (w : Ω) : Finset ℕ :=
    goodFamily a b n K A L (rounded β α (x w)) δ C_star J (V_of α w)
  let bad_of (α : ℝ) (w : Ω) : Finset ℕ := badMarks (P_of α w) n A L δ C_star J
  let totFn (α : ℝ) : ℝ := ∑ w ∈ I, p w * ((V_of α w).card : ℝ)
  let goodFn (α : ℝ) : ℝ := ∑ w ∈ I, p w * ((good_of α w).card : ℝ)
  let badFn (α : ℝ) : ℝ := ∑ w ∈ I, p w * ((bad_of α w).card : ℝ)
  have hsplit_fn : totFn = fun α => goodFn α + badFn α := by
    ext α
    dsimp only [totFn, goodFn, badFn]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    have hVw := maxExceptionFamily_isExceptionFamily a b n K B I p
      (fun u => rounded β α (x u)) (env w) d δ L w
    have hcard_nat : (good_of α w).card + (bad_of α w).card = (V_of α w).card := by
      have h1 := goodFamily_card_eq_goodMarks_card (A := A) (C_star := C_star) (J := J) hδ hL_pos hVw
      have h2 := markSet_card_eq hδ hL_pos hVw
      have h3 := goodMarks_card_add_badMarks_card
        (markSet a b n K (rounded β α (x w)) L
          (maxExceptionFamily a b n K B I p (fun u => rounded β α (x u)) (env w) d δ L w))
        n A L δ C_star J
      dsimp only [good_of, bad_of, P_of, V_of]
      omega
    have hcard_R : ((V_of α w).card : ℝ) = ((good_of α w).card : ℝ) + ((bad_of α w).card : ℝ) := by
      rw [← hcard_nat, Nat.cast_add]
    rw [hcard_R, mul_add]
  have hint_good : IntegrableOn goodFn alphaInterval volume := by
    let lift (prof : I → Fin (n + 1) → ℤ) (w : Ω) (j : ℕ) : ℤ :=
      if hw : w ∈ I then
        if hj : j ≤ n then prof ⟨w, hw⟩ ⟨j, Nat.lt_succ_of_le hj⟩ else 0
      else 0
    let F (prof : I → Fin (n + 1) → ℤ) : ℝ :=
      ∑ w ∈ I, p w *
        ((goodFamily a b n K A L (lift prof w) δ C_star J
          (maxExceptionFamily a b n K B I p (lift prof) (env w) d δ L w)).card : ℝ)
    have hrew : goodFn = fun α => F (orbitProfile β n I x α) := by
      ext α
      dsimp only [goodFn, good_of, V_of, F]
      refine sum_congr rfl fun w hw => ?_
      have horb : ∀ u ∈ I, ∀ j ≤ n, rounded β α (x u) j = lift (orbitProfile β n I x α) u j := by
        intro u hu j hj; simp [lift, hu, hj, orbitProfile]
      have hV_eq := maxExceptionFamily_eq_of_orbit_eq a b n K B I p horb (env w) d δ L hw
      have hV_fam := maxExceptionFamily_isExceptionFamily a b n K B I p
        (lift (orbitProfile β n I x α)) (env w) d δ L w
      have hP_eq :
          markSet a b n K (rounded β α (x w)) L
            (maxExceptionFamily a b n K B I p (fun u => rounded β α (x u)) (env w) d δ L w) =
          markSet a b n K (lift (orbitProfile β n I x α) w) L
            (maxExceptionFamily a b n K B I p (lift (orbitProfile β n I x α)) (env w) d δ L w) := by
        rw [hV_eq]; exact markSet_eq_of_orbit_eq a b n K (horb w hw) hV_fam.1.1
      have hGF_eq :
          goodFamily a b n K A L (rounded β α (x w)) δ C_star J
            (maxExceptionFamily a b n K B I p (fun u => rounded β α (x u)) (env w) d δ L w) =
          goodFamily a b n K A L (lift (orbitProfile β n I x α) w) δ C_star J
            (maxExceptionFamily a b n K B I p (lift (orbitProfile β n I x α)) (env w) d δ L w) := by
        unfold goodFamily
        rw [hP_eq, hV_eq]
        refine filter_congr fun t ht => ?_
        rw [markOfStart_eq_of_orbit_eq a b n K (horb w hw) (hV_fam.1.1 t ht)]
      rw [hGF_eq]
    rw [hrew]
    exact integrableOn_of_orbitProfile β n I x F
  have hint_tot : IntegrableOn totFn alphaInterval volume := by
    rw [hsplit_fn]
    exact hint_good.add hint_bad
  refine ⟨hint_tot, ?_⟩
  have hgood_pt (α : ℝ) (hα : α ∈ alphaInterval) :
      (L : ℝ) * goodFn α ≤
        (η / 2) * meanDistSqCost β n I p x +
          C_d * envLawKL I p env p₀ +
          C_log * Real.log ((n : ℝ) + 2) := by
    let y (u : Ω) := rounded β α (x u)
    have hchernoff (w : Ω) :
        binaryKL p₀ d * (L : ℝ) * ((good_of α w).card : ℝ) ≤
          -Real.log (∑ e ∈ envExceptionEvent n d L (good_of α w), bernoulliProductMass p₀ n e) := by
      have hVw := maxExceptionFamily_isExceptionFamily a b n K B I p y (env w) d δ L w
      have hsub := goodFamily_subset a b n K A L (y w) δ C_star J (V_of α w)
      have hdisj : IsDisjointIntervalFamily n L (good_of α w) :=
        ⟨fun t ht => hVw.1.1 t (hsub ht), fun t₁ ht₁ t₂ ht₂ hne => hVw.1.2 t₁ (hsub ht₁) t₂ (hsub ht₂) hne⟩
      have hch := bernoulli_disjoint_exception_le hp₀ hp₀d hd1 hdisj
      have hmem_w : env w ∈ envExceptionEvent n d L (good_of α w) :=
        mem_envExceptionEvent.mpr fun t ht => (hVw.2 t (hsub ht)).1
      have hsum_pos : 0 < ∑ e ∈ envExceptionEvent n d L (good_of α w), bernoulliProductMass p₀ n e :=
        sum_pos (fun e _ => bernoulliProductMass_pos hp₀ (hp₀d.trans hd1) n e) ⟨env w, hmem_w⟩
      have hlog := Real.log_le_log hsum_pos hch
      rw [Real.log_exp] at hlog
      linarith
    have hkl_ent :
        (∑ w ∈ I, p w * (-Real.log (∑ e ∈ envExceptionEvent n d L (good_of α w),
            bernoulliProductMass p₀ n e))) ≤
          envLawKL I p env p₀ + FiniteInformation.entropy I p (good_of α) := by
      refine expected_neg_log_ref_event_le_kl_add_entropy I p env (good_of α)
        (bernoulliProductMass p₀ n) (envExceptionEvent n d L) hp hp₁
        (fun e => bernoulliProductMass_pos hp₀ (hp₀d.trans hd1) n e) fun w _ => ?_
      have hVw := maxExceptionFamily_isExceptionFamily a b n K B I p y (env w) d δ L w
      have hsub := goodFamily_subset a b n K A L (y w) δ C_star J (V_of α w)
      exact mem_envExceptionEvent.mpr fun t ht => (hVw.2 t (hsub ht)).1
    have h45 := h45_all y
    have htot_le : totFn α ≤ (C_M / (L : ℝ)) * meanDistSqCost β n I p x := by
      dsimp only [totFn, meanDistSqCost, C_M]
      rw [mul_sum]
      refine sum_le_sum fun w hw => ?_
      have hcard := maxExceptionFamily_card_le (K := K) (d := d) ha hc hL_pos hB hδ hα I p x (env w) hp w
      have h1 := mul_le_mul_of_nonneg_left hcard (hp w hw)
      refine h1.trans_eq ?_
      ring
    have hdecay : C_d * C_45 * (C_M / (L : ℝ)) * Real.log ((L : ℝ) + 2) ≤ η / 2 := by
      have hlog_sqrt := log_add_two_div_le_four_div_sqrt (show 1 ≤ L by omega)
      have hL_ge : (8 * C_d * C_45 * C_M / η) ^ 2 < (L : ℝ) := by
        have h2 : (Nat.ceil ((8 * C_d * C_45 * C_M / η) ^ 2) : ℝ) + 1 ≤ (L : ℝ) := by
          rw [← Nat.cast_one, ← Nat.cast_add]
          exact Nat.cast_le.mpr hL_dec
        linarith [Nat.le_ceil ((8 * C_d * C_45 * C_M / η) ^ 2)]
      have hsqrt_ge : 8 * C_d * C_45 * C_M / η ≤ Real.sqrt (L : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 8 * C_d * C_45 * C_M / η)]
        exact Real.sqrt_le_sqrt hL_ge.le
      have hsqrt_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hL_pos)
      calc
        C_d * C_45 * (C_M / (L : ℝ)) * Real.log ((L : ℝ) + 2)
          = (C_d * C_45 * C_M) * (Real.log ((L : ℝ) + 2) / (L : ℝ)) := by ring
        _ ≤ (C_d * C_45 * C_M) * (4 / Real.sqrt (L : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_sqrt (by positivity)
        _ ≤ η / 2 := by
            rw [mul_div_assoc', div_le_iff₀ hsqrt_pos]
            have h3 := (div_le_iff₀ hη).mp hsqrt_ge
            nlinarith
    have hcomb : binaryKL p₀ d * ((L : ℝ) * goodFn α) ≤
        envLawKL I p env p₀ + C_45 * (totFn α * Real.log ((L : ℝ) + 2) + Real.log ((n : ℝ) + 2)) := by
      have hsum_ch : binaryKL p₀ d * ((L : ℝ) * goodFn α) ≤
          ∑ w ∈ I, p w * (-Real.log (∑ e ∈ envExceptionEvent n d L (good_of α w),
            bernoulliProductMass p₀ n e)) := by
        dsimp only [goodFn]
        rw [mul_sum, mul_sum]
        refine sum_le_sum fun w hw => ?_
        have h := mul_le_mul_of_nonneg_left (hchernoff w) (hp w hw)
        linarith
      exact hsum_ch.trans (hkl_ent.trans (by linarith))
    have hmul_Cd := mul_le_mul_of_nonneg_left hcomb hCd_pos.le
    have hcancel : C_d * (binaryKL p₀ d * ((L : ℝ) * goodFn α)) = (L : ℝ) * goodFn α := by
      dsimp [C_d]; field_simp [hkl_pos.ne']
    rw [hcancel] at hmul_Cd
    have hlogL_nn : 0 ≤ Real.log ((L : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) L])
    have hKn_nn : 0 ≤ meanDistSqCost β n I p x :=
      sum_nonneg fun w hw => mul_nonneg (hp w hw) (by linarith [distSqSum_nonneg β n (x w)])
    have hterm_M : C_d * C_45 * (totFn α * Real.log ((L : ℝ) + 2)) ≤ (η / 2) * meanDistSqCost β n I p x := by
      calc
        C_d * C_45 * (totFn α * Real.log ((L : ℝ) + 2))
          ≤ C_d * C_45 * ((C_M / (L : ℝ)) * meanDistSqCost β n I p x * Real.log ((L : ℝ) + 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htot_le hlogL_nn) (by positivity)
        _ = (C_d * C_45 * (C_M / (L : ℝ)) * Real.log ((L : ℝ) + 2)) * meanDistSqCost β n I p x := by ring
        _ ≤ (η / 2) * meanDistSqCost β n I p x := mul_le_mul_of_nonneg_right hdecay hKn_nn
    dsimp only [C_log]
    linarith
  have havg_good :
      (L : ℝ) * alphaAvg goodFn ≤
        (η / 2) * meanDistSqCost β n I p x +
          C_d * envLawKL I p env p₀ +
          C_log * Real.log ((n : ℝ) + 2) := by
    let R_const : ℝ := (η / 2) * meanDistSqCost β n I p x +
        C_d * envLawKL I p env p₀ + C_log * Real.log ((n : ℝ) + 2)
    have hint_c : IntegrableOn (fun _ : ℝ => R_const) alphaInterval volume :=
      integrableOn_const (by rw [volume_alphaInterval]; exact ENNReal.ofReal_ne_top)
    change (L : ℝ) * alphaAvg goodFn ≤ R_const
    rw [← alphaAvg_const_mul (L : ℝ) goodFn, ← alphaAvg_const R_const]
    exact alphaAvg_mono (hint_good.const_mul (L : ℝ)) hint_c hgood_pt
  change (L : ℝ) * alphaAvg totFn ≤
    η * meanDistSqCost β n I p x + C_d * (envLawKL I p env p₀ + 1) + C_log * Real.log ((n : ℝ) + 2)
  change (L : ℝ) * alphaAvg badFn ≤ (η / 2) * meanDistSqCost β n I p x at hbad_eta
  rw [hsplit_fn, alphaAvg_add hint_good hint_bad, mul_add]
  have h1 : C_d * envLawKL I p env p₀ ≤ C_d * (envLawKL I p env p₀ + 1) := by
    rw [mul_add, mul_one]; exact le_add_of_nonneg_right hCd_pos.le
  linarith only [havg_good, hbad_eta, h1]

/-- **Equation (42) (main theorem of Section 13.3)**:
For any coprime integers `1 < a < b` and `0 < p₀ < d < 1`, there exists `C_d > 0`
(specifically `(binaryKL p₀ d)⁻¹`, independent of `L, η, δ, K, B, n` and the
distribution) such that for all `K : ℕ`, `B ≥ 0`, `δ > 0`, `η > 0`, there exist
`C_log > 0` and `L₀ > 0` such that for every `L ≥ L₀`, every `n : ℕ`, and every
finite joint distribution `(I, p, x, env)`,
```
L * E[M] ≤ η * K_n + C_d * (D_n + 1) + C_log * log (n + 2),
```
where `M` is the maximum cardinality of a disjoint family of length-`L` exception
intervals satisfying (41). -/
theorem expected_exceptionFamily_le {a b : ℕ} (ha : 1 < a) (hab : a < b) (hc : a.Coprime b)
    {p₀ d : ℝ} (hp₀ : 0 < p₀) (hp₀d : p₀ < d) (hd1 : d < 1) :
    ∃ C_d : ℝ, 0 < C_d ∧
    ∀ (K : ℕ) {B δ η : ℝ}, 0 ≤ B → 0 < δ → 0 < η →
      ∃ (C_log : ℝ) (L₀ : ℕ), 0 < C_log ∧ 0 < L₀ ∧
      ∀ {L : ℕ}, L₀ ≤ L →
        ∀ (n : ℕ) {Ω : Type*} (I : Finset Ω) (p x : Ω → ℝ) (env : Ω → Fin n → Bool),
          (∀ w ∈ I, 0 ≤ p w) → (∑ w ∈ I, p w = 1) →
          let β := (b : ℝ) / a
          IntegrableOn (fun α =>
            let y (u : Ω) := rounded β α (x u)
            ∑ w ∈ I, p w *
              ((maxExceptionFamily a b n K B I p y (env w) d δ L w).card : ℝ))
            alphaInterval volume ∧
          (L : ℝ) * alphaAvg (fun α =>
            let y (u : Ω) := rounded β α (x u)
            ∑ w ∈ I, p w *
              ((maxExceptionFamily a b n K B I p y (env w) d δ L w).card : ℝ)) ≤
            η * meanDistSqCost β n I p x +
              C_d * (envLawKL I p env p₀ + 1) +
              C_log * Real.log ((n : ℝ) + 2) := by
  have hkl_pos : 0 < binaryKL p₀ d := binaryKL_pos hp₀ hp₀d hd1
  let C_d : ℝ := (binaryKL p₀ d)⁻¹
  have hCd_pos : 0 < C_d := inv_pos.mpr hkl_pos
  obtain ⟨A, hA2, hA⟩ := exists_expansion_factor ha hab
  refine ⟨C_d, hCd_pos, fun K {B δ η} hB hδ hη => ?_⟩
  let β := (b : ℝ) / a
  let J_err := (((errorAlphabet (a + b)).erase 0).card : ℝ)
  let C := max (Real.log A + Real.log 2 + Real.log J_err) (7 + 2 / Real.log 2)
  let C_star := 2 * C
  let C_K := 2 * ((K : ℝ) + 1) * (8 * ((a : ℝ) + b) ^ 2 + 2) +
      (1 + 12 / (β - 1)) * (24 * ((K : ℝ) + 1) * ((a : ℝ) + b) ^ 2)
  let C_43 := (2 / δ) * (C * ((Nat.log 2 (16 * A) + 1 : ℕ) : ℝ) * (8 * ((a : ℝ) + b) ^ 2) + C_K)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hCstar_pos : 0 < C_star := by dsimp [C_star]; positivity
  let J : ℝ := max 1 (2 * C_43 / η)
  have hJ_pos : 0 < J := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hC43_J : C_43 / J ≤ η / 2 := by
    have h1 : 2 * C_43 / η ≤ J := le_max_right 1 _
    rw [div_le_iff₀ hJ_pos]
    have h2 := (div_le_iff₀ hη).mp h1
    linarith
  obtain ⟨C_45, hC45_pos, h45_all⟩ := goodFamily_entropy_le hA2 hJ_pos.le
  let C_log : ℝ := C_d * C_45
  have hClog_pos : 0 < C_log := mul_pos hCd_pos hC45_pos
  let C_M : ℝ := 2 * ((K : ℝ) + 1) * B * (8 * ((a : ℝ) + b) ^ 2 + 2) / δ
  let L_decay : ℕ := Nat.ceil ((8 * C_d * C_45 * C_M / η) ^ 2) + 1
  let L₀ : ℕ := max (goodMarkLengthThreshold A δ C_star J) L_decay
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ _)
  refine ⟨C_log, L₀, hClog_pos, hL₀_pos, fun {L} hL n {Ω} I p x env hp hp₁ => ?_⟩
  have hL_pos : 0 < L := lt_of_lt_of_le hL₀_pos hL
  have hL_44 : goodMarkLengthThreshold A δ C_star J ≤ L := (le_max_left _ _).trans hL
  have hL_dec : L_decay ≤ L := (le_max_right _ _).trans hL
  obtain ⟨hint_bad, havg_bad⟩ :=
    expected_badMarks_le ha hab hc hA hA2 K hδ hJ_pos n L hL_pos hB I p x env hp hp₁
  have hbad_eta : (L : ℝ) * alphaAvg (fun α =>
      let y (u : Ω) := rounded β α (x u)
      ∑ w ∈ I, p w *
        ((badMarks (markSet a b n K (y w) L
            (maxExceptionFamily a b n K B I p y (env w) d δ L w))
          n A L δ C_star J).card : ℝ)) ≤
      (η / 2) * meanDistSqCost β n I p x := by
    have hKn_nn : 0 ≤ meanDistSqCost β n I p x :=
      sum_nonneg fun w hw => mul_nonneg (hp w hw) (by linarith [distSqSum_nonneg β n (x w)])
    exact havg_bad.trans (mul_le_mul_of_nonneg_right hC43_J hKn_nn)
  exact expected_exceptionFamily_le_of_params ha hc hp₀ hp₀d hd1 hL_pos hB hδ hη
    hC45_pos I p x env hp hp₁
    (fun y' => h45_all hδ hCstar_pos hL_44 I p y' env hp hp₁)
    hL_dec hint_bad hbad_eta

end
end RationalSelfSimilarMeasures.RoundedOrbit
