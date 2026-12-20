import RationalSelfSimilarMeasures.Section14Macro
import RationalSelfSimilarMeasures.DyadicPhase
import RationalSelfSimilarMeasures.OrbitBoundaryAverage
import RationalSelfSimilarMeasures.OrbitCostBound
import RationalSelfSimilarMeasures.Targets

/-!
# Section 14 (Phase 5b): Global Dyadic Assembly, Parameter Order, Equation (47), and `TwoPotentialClaim`

This module completes the Lean 4 formalization of Section 14 of
`rational-self-similar-ac.md` using the finite-sum alternative proof of Audit §4:

1. **Global entropy increment bound (`sum_orbitEntropyIncrement_le_distSqCost`)**:
   Using Equation (39) (`truncSelfInfo_loss_le_of_alpha`), `candidate_card_le`, and
   `eventCount_le_distSqSum_add_one`, the total error entropy `∑_{i<n} H(e_i | y_0, e_0..e_{i-1})`
   is bounded by `C_H * K_n` uniformly in `α ∈ [1/3, 2/3]`, `n`, and the finite law.
2. **Averaged boundary-count cover (`exists_boundaryCount_cover_alphaAvg_le`)**:
   Using `exists_rounding_boundary_cover`, constructs an explicit integrable upper bound
   for `E[boundaryCount]` whose `α`-average is at most `96 * η * K_n`.
3. **Dyadic macro-window splitting (`klPenalizedEntropy_split_dyadic`)**:
   Inductively splits `[0, n)` along any pairwise-disjoint family of windows partitioning
   `range n`, avoiding any sorting or monotonicity boilerplate.
4. **Global fixed-parameter bound (`global_twoPotential_fixed_params_le`)**:
   Combines Equation (50), dyadic splitting, `macro_klPenalizedEntropy_le_of_windowLengths`,
   Audit §3.2 global subadditivity (`sum_macroMaxExceptionCard_le`), and a single global
   `α`-average applying Section 13's Equations (39) and (42) once.
5. **Audit §4.3 parameter selection, Equation (47), and `twoPotentialClaim_of_subspace`**:
   Selects `τ, ε → K, B, D_cand → R₀ → δ, η' → ν, ζ → ρ, J_len → L_min → Ls` in strict
   non-circular order to make `E_err ≤ σ * c_quad`, proving `TwoPotentialEntropyEstimate`
   and `TwoPotentialClaim` from `External.SchlickeweiSubspaceTheorem` alone.
-/

namespace RationalSelfSimilarMeasures.RoundedOrbit

open Finset FiniteInformation MeasureTheory Filter
open scoped BigOperators Classical NNReal Topology

noncomputable section

/-! ### Part 1: Global error-entropy bound `∑ orbitEntropyIncrement ≤ C_H * K_n` -/

/-- One-step conditional error entropy given `(y 0, e_0, ..., e_{i-1})`. -/
private def orbitStepCondEntropy {Ω : Type*} (a b : ℕ) (F : Finset Ω) (p : Ω → ℝ)
    (y : Ω → ℕ → ℤ) (i : ℕ) : ℝ :=
  condEntropy F p (fun w => error a b (y w) i) (fun w => (y w 0, errorHistory a b (y w) i))

/-- Total error entropy is controlled uniformly by the mean quadratic cost `K_n`. -/
theorem sum_orbitStepCondEntropy_le_distSqCost
    (subspace : External.SchlickeweiSubspaceTheorem)
    {a b : ℕ} (ha : 1 < a) (hab : a < b) (hc : a.Coprime b) :
    ∃ C_H : ℝ, 0 < C_H ∧
      ∀ (n : ℕ) {α : ℝ}, α ∈ alphaInterval →
        ∀ {Ω : Type*} (F : Finset Ω) (p x : Ω → ℝ),
          (∀ w ∈ F, 0 ≤ p w) → (∑ w ∈ F, p w = 1) →
          let β := (b : ℝ) / a
          let y (w : Ω) := rounded β α (x w)
          (∑ i ∈ range n, orbitStepCondEntropy a b F p y i) ≤
            C_H * meanDistSqCost β n F p x := by
  have ha₀ : 0 < a := zero_lt_one.trans ha
  obtain ⟨K₁, B₁, hB₁, hloss⟩ := truncSelfInfo_loss_le_of_alpha subspace ha hab hc (ε := 1) one_pos
  let C_k0 : ℝ := 8 * ((a : ℝ) + b) ^ 2 + 2
  have hCk0 : 0 < C_k0 := by positivity
  let C_H : ℝ := 1 + 2 * ((K₁ : ℝ) + 1) * B₁ * C_k0
  refine ⟨C_H, by positivity, fun n {α} hα {Ω} F p x hp hp₁ => ?_⟩
  intro β y
  have hinc_eq (i : ℕ) :
      orbitStepCondEntropy a b F p y i = ∑ w ∈ F, p w * selfInfo a b F p y i w := by
    rw [sum_selfInfo_eq_condEntropy a b F p y hp i]
    rfl
  simp_rw [hinc_eq]
  have hsplit (i : ℕ) (w : Ω) :
      p w * selfInfo a b F p y i w =
        p w * (selfInfo a b F p y i w - truncSelfInfo a b n K₁ B₁ F p y i w) +
        p w * truncSelfInfo a b n K₁ B₁ F p y i w := by ring
  simp_rw [hsplit, sum_add_distrib]
  have h1 := hloss n α hα F p x hp hp₁
  dsimp only at h1
  rw [one_mul] at h1
  have h2 : (∑ i ∈ range n, ∑ w ∈ F, p w * truncSelfInfo a b n K₁ B₁ F p y i w) ≤
      (2 * ((K₁ : ℝ) + 1) * B₁ * C_k0) * meanDistSqCost β n F p x := by
    rw [sum_comm]
    have hpt (w : Ω) (hw : w ∈ F) :
        (∑ i ∈ range n, p w * truncSelfInfo a b n K₁ B₁ F p y i w) ≤
          (2 * ((K₁ : ℝ) + 1) * B₁ * C_k0) * (p w * (distSqSum β n (x w) + 1)) := by
      rw [← mul_sum]
      have hsum_tr : (∑ i ∈ range n, truncSelfInfo a b n K₁ B₁ F p y i w) ≤
          B₁ * (((range n).filter (fun i => candidateWidth a b (y w) n i ≤ K₁)).card : ℝ) := by
        calc
          ∑ i ∈ range n, truncSelfInfo a b n K₁ B₁ F p y i w
              ≤ ∑ i ∈ range n, if candidateWidth a b (y w) n i ≤ K₁ then B₁ else 0 := by
            refine sum_le_sum fun i _ => ?_
            by_cases hcw : candidateWidth a b (y w) n i ≤ K₁
            · rw [if_pos hcw]; exact truncSelfInfo_le_bound a b n K₁ hB₁.le F p y i w
            · rw [if_neg hcw, truncSelfInfo_eq_zero_of_not_candidate a b n K₁ B₁ F p y (lt_of_not_ge hcw)]
          _ = B₁ * (((range n).filter (fun i => candidateWidth a b (y w) n i ≤ K₁)).card : ℝ) := by
            rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      have hcand : (((range n).filter (fun i => candidateWidth a b (y w) n i ≤ K₁)).card : ℝ) ≤
          2 * ((K₁ : ℝ) + 1) * ((eventCount a b (y w) 0 n : ℝ) + 1) := by
        exact_mod_cast candidate_card_le hc (y w) n K₁
      have hev := eventCount_le_distSqSum_add_one (b := b) ha₀ hα n (x := x w)
      have hev1 : (eventCount a b (y w) 0 n : ℝ) + 1 ≤ C_k0 * (distSqSum β n (x w) + 1) := by
        dsimp only [C_k0]
        nlinarith [distSqSum_nonneg β n (x w)]
      have htot : (∑ i ∈ range n, truncSelfInfo a b n K₁ B₁ F p y i w) ≤
          (2 * ((K₁ : ℝ) + 1) * B₁ * C_k0) * (distSqSum β n (x w) + 1) := by
        calc
          _ ≤ B₁ * (2 * ((K₁ : ℝ) + 1) * ((eventCount a b (y w) 0 n : ℝ) + 1)) :=
            hsum_tr.trans (mul_le_mul_of_nonneg_left hcand hB₁.le)
          _ ≤ B₁ * (2 * ((K₁ : ℝ) + 1) * (C_k0 * (distSqSum β n (x w) + 1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hev1 (by positivity)) hB₁.le
          _ = (2 * ((K₁ : ℝ) + 1) * B₁ * C_k0) * (distSqSum β n (x w) + 1) := by ring
      exact (mul_le_mul_of_nonneg_left htot (hp w hw)).trans_eq (by ring)
    refine (sum_le_sum hpt).trans_eq ?_
    rw [← mul_sum]; rfl
  dsimp only [C_H]
  linarith

/-! ### Part 2: Integrable `α`-averaged boundary-count upper bound -/

/-- For any `0 < η ≤ 1 / 12`, there exists an integrable cover `g : ℝ → ℝ` on `alphaInterval`
dominating `E[boundaryCount β α η x n]` pointwise for all `α ∈ alphaInterval`, with
`alphaAvg g ≤ 96 * η * meanDistSqCost β n F p x`. -/
theorem exists_boundaryCount_cover_alphaAvg_le {Ω : Type*} (β : ℝ) (n : ℕ)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 12)
    (F : Finset Ω) (p x : Ω → ℝ) (hp : ∀ w ∈ F, 0 ≤ p w) :
    ∃ g : ℝ → ℝ, IntegrableOn g alphaInterval volume ∧
      (∀ α ∈ alphaInterval,
        (∑ w ∈ F, p w * (boundaryCount β α η (x w) n : ℝ)) ≤ g α) ∧
      alphaAvg g ≤ 96 * η * meanDistSqCost β n F p x := by
  have hcov (w : Ω) (j : ℕ) :=
    exists_rounding_boundary_cover (β ^ j * x w) η hη.le hη'
  let B (w : Ω) (j : ℕ) : Set ℝ := (hcov w j).choose
  have hB_meas (w : Ω) (j : ℕ) : MeasurableSet (B w j) := (hcov w j).choose_spec.1
  have hB_vol (w : Ω) (j : ℕ) : volume (B w j) ≤ ENNReal.ofReal (2 * η) := (hcov w j).choose_spec.2.1
  have hB_dist (w : Ω) (j : ℕ) : (B w j).Nonempty → 1 / 4 ≤ distanceToInteger (β ^ j * x w) :=
    (hcov w j).choose_spec.2.2.1
  have hB_mem (w : Ω) (j : ℕ) {α : ℝ} (hα : α ∈ alphaInterval)
      (hnb : nearBoundary α η (residual β α (x w) j)) : α ∈ B w j :=
    (hcov w j).choose_spec.2.2.2 α hα.1 hα.2 hnb
  let f (w : Ω) (j : ℕ) : ℝ → ℝ := (B w j).indicator (fun _ => (1 : ℝ))
  let g (α : ℝ) : ℝ := ∑ w ∈ F, p w * ∑ j ∈ range (n + 1), f w j α
  have hf_int (w : Ω) (j : ℕ) : IntegrableOn (f w j) alphaInterval volume := by
    have hvol : volume (B w j ∩ alphaInterval) < ⊤ :=
      (measure_mono Set.inter_subset_left).trans_lt ((hB_vol w j).trans_lt ENNReal.ofReal_lt_top)
    have h1 : Integrable (f w j) volume :=
      (integrable_indicator_iff (hB_meas w j)).mpr
        (integrableOn_const ((hB_vol w j).trans_lt ENNReal.ofReal_lt_top).ne)
    exact h1.integrableOn
  have hg_int : IntegrableOn g alphaInterval volume :=
    integrable_finsetSum F fun w _ =>
      (integrable_finsetSum (range (n + 1)) fun j _ => hf_int w j).const_mul (p w)
  have hdom (α : ℝ) (hα : α ∈ alphaInterval) :
      (∑ w ∈ F, p w * (boundaryCount β α η (x w) n : ℝ)) ≤ g α := by
    refine sum_le_sum fun w hw => mul_le_mul_of_nonneg_left ?_ (hp w hw)
    unfold boundaryCount
    rw [card_filter, Nat.cast_sum]
    refine sum_le_sum fun j _ => ?_
    by_cases hnb : nearBoundary α η (residual β α (x w) j)
    · rw [if_pos hnb, Nat.cast_one]
      dsimp only [f]
      rw [Set.indicator_of_mem (hB_mem w j hα hnb)]
    · rw [if_neg hnb, Nat.cast_zero]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) α
  have havg_f (w : Ω) (j : ℕ) : alphaAvg (f w j) ≤ 6 * η := by
    unfold alphaAvg f
    have hint_le : (∫ α in alphaInterval, (B w j).indicator (fun _ => (1 : ℝ)) α) ≤ 2 * η := by
      have h1 : (∫ α in alphaInterval, (B w j).indicator (fun _ => (1 : ℝ)) α) ≤
          ∫ α, (B w j).indicator (fun _ => (1 : ℝ)) α :=
        setIntegral_le_integral
          ((integrable_indicator_iff (hB_meas w j)).mpr
            (integrableOn_const ((hB_vol w j).trans_lt ENNReal.ofReal_lt_top).ne))
          (Filter.Eventually.of_forall fun α => Set.indicator_nonneg (fun _ _ => zero_le_one) α)
      have hint_eq : (∫ α, (B w j).indicator (fun _ => (1 : ℝ)) α) = (volume (B w j)).toReal := by
        rw [integral_indicator (hB_meas w j), setIntegral_const, smul_eq_mul, mul_one,
          Measure.real_def]
      rw [hint_eq] at h1
      have h2 : (volume (B w j)).toReal ≤ 2 * η := by
        rw [← ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * η)]
        exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hB_vol w j)
      exact h1.trans h2
    linarith
  have havg_j (w : Ω) (j : ℕ) (hj : j < n) :
      alphaAvg (f w j) ≤ 96 * η * distanceToInteger (β ^ j * x w) ^ 2 := by
    by_cases hne : (B w j).Nonempty
    · have hd := hB_dist w j hne
      have hsq : (1 : ℝ) ≤ 16 * distanceToInteger (β ^ j * x w) ^ 2 := by nlinarith
      calc
        alphaAvg (f w j) ≤ 6 * η * 1 := by linarith [havg_f w j]
        _ ≤ 6 * η * (16 * distanceToInteger (β ^ j * x w) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 96 * η * distanceToInteger (β ^ j * x w) ^ 2 := by ring
    · have hempty : B w j = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      have hf0 : f w j = fun _ => 0 := by ext α; simp [f, hempty]
      rw [hf0, alphaAvg_const]
      positivity
  have havg_g : alphaAvg g ≤ 96 * η * meanDistSqCost β n F p x := by
    have heq : alphaAvg g = ∑ w ∈ F, p w * ∑ j ∈ range (n + 1), alphaAvg (f w j) := by
      dsimp only [g]
      rw [alphaAvg_sum F _ fun w _ =>
        (integrable_finsetSum (range (n + 1)) fun j _ => hf_int w j).const_mul (p w)]
      refine sum_congr rfl fun w _ => ?_
      rw [alphaAvg_const_mul, alphaAvg_sum (range (n + 1)) _ fun j _ => hf_int w j]
    rw [heq]
    unfold meanDistSqCost
    rw [mul_sum]
    refine sum_le_sum fun w hw => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hp w hw)
    rw [sum_range_succ, mul_add, mul_one]
    have hbody : (∑ j ∈ range n, alphaAvg (f w j)) ≤ 96 * η * distSqSum β n (x w) := by
      unfold distSqSum
      rw [mul_sum]
      exact sum_le_sum fun j hj => havg_j w j (mem_range.mp hj)
    have hlast : alphaAvg (f w n) ≤ 96 * η := (havg_f w n).trans (by linarith)
    linarith
  exact ⟨g, hg_int, hdom, havg_g⟩

/-! ### Part 3: Dyadic macro-window splitting of `klPenalizedEntropy` -/

/-- Inductively split single-copy `klPenalizedEntropy` on `[0, N)` across any finite family `S`
of pairwise-disjoint half-open windows `[l k, l k + m k)` whose union equals `range N`. -/
private theorem klPenalizedEntropy_split_windowFamily {ι Ω : Type*}
    {a b n : ℕ} {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₀1 : p₀ < 1)
    (F : Finset Ω) (p : Ω → ℝ) (y : Ω → ℕ → ℤ) (env : Ω → Fin n → Bool)
    (hp : ∀ w ∈ F, 0 ≤ p w)
    (l m : ι → ℕ) (S : Finset ι) (N : ℕ) (hNn : N ≤ n)
    (hdisj : (S : Set ι).PairwiseDisjoint (fun k => Ico (l k) (l k + m k)))
    (hcov : S.biUnion (fun k => Ico (l k) (l k + m k)) = range N) :
    klPenalizedEntropy F p
        (fun w (j : Fin N) => error a b (y w) j.val)
        (fun w (j : Fin N) => if h : j.val < n then env w ⟨j.val, h⟩ else false)
        (bernoulliProductMass p₀ N) ≤
      ∑ k ∈ S, ∑ h ∈ F.image (fun w => errorHistory a b (y w) (l k)),
        klPenalizedEntropy (F.filter (fun w => errorHistory a b (y w) (l k) = h)) p
          (fun w (j : Fin (m k)) => error a b (y w) (l k + j.val))
          (fun w (j : Fin (m k)) => if hlt : l k + j.val < n then env w ⟨l k + j.val, hlt⟩ else false)
          (bernoulliProductMass p₀ (m k)) := by
  -- Helper: `klPenalizedEntropy` over length `0` is `0`.
  have hkl_zero (E : Finset Ω) (hE : ∀ w ∈ E, 0 ≤ p w) (t : ℕ) :
      klPenalizedEntropy E p
        (fun w (j : Fin 0) => error a b (y w) (t + j.val))
        (fun w (j : Fin 0) => if hlt : t + j.val < n then env w ⟨t + j.val, hlt⟩ else false)
        (bernoulliProductMass p₀ 0) = 0 := by
    unfold klPenalizedEntropy
    have hπ0 : ∀ w : Fin 0 → Bool, bernoulliProductMass p₀ 0 w = 1 := fun _ => by
      unfold bernoulliProductMass; simp
    have hent0 : entropy E p (fun w =>
        ((fun j : Fin 0 => error a b (y w) (t + j.val)),
         (fun j : Fin 0 => if hlt : t + j.val < n then env w ⟨t + j.val, hlt⟩ else false))) = 0 := by
      refine le_antisymm ?_ (entropy_nonneg _ _ _ hE)
      refine (entropy_le_of_determines E p _ (fun _ => ()) hE fun _ _ _ _ _ =>
        Prod.ext (funext fun j => j.elim0) (funext fun j => j.elim0)).trans ?_
      simpa using entropy_le_log_card E p (fun _ => ()) ({()} : Finset Unit)
        (fun _ _ => mem_singleton_self _) hE
    rw [hent0, zero_add]
    simp_rw [hπ0, Real.log_one, mul_zero, sum_const_zero]
  -- Induction on `c = S.card`.
  induction hc : S.card generalizing S N with
  | zero =>
    have hS : S = ∅ := card_eq_zero.mp hc
    subst hS
    simp only [biUnion_empty] at hcov
    have hN0 : N = 0 := by
      by_contra hne
      have h0 : 0 ∈ range N := mem_range.mpr (Nat.pos_of_ne_zero hne)
      rw [← hcov] at h0; exact notMem_empty 0 h0
    subst hN0
    simp only [sum_empty]
    simpa only [zero_add] using (hkl_zero F hp 0).le
  | succ c ih =>
    by_cases hN0 : N = 0
    · subst hN0
      have hzero_k (k : ι) (hk : k ∈ S) : m k = 0 := by
        by_contra hmk
        have hmem : l k ∈ range 0 := by
          rw [← hcov]
          exact mem_biUnion.mpr ⟨k, hk, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
        simp at hmem
      have hLHS0 : klPenalizedEntropy F p
          (fun w (j : Fin 0) => error a b (y w) j.val)
          (fun w (j : Fin 0) => if h : j.val < n then env w ⟨j.val, h⟩ else false)
          (bernoulliProductMass p₀ 0) = 0 := by
        simpa only [zero_add] using hkl_zero F hp 0
      have hRHS0 : (∑ k ∈ S, ∑ h ∈ F.image (fun w => errorHistory a b (y w) (l k)),
          klPenalizedEntropy (F.filter (fun w => errorHistory a b (y w) (l k) = h)) p
            (fun w (j : Fin (m k)) => error a b (y w) (l k + j.val))
            (fun w (j : Fin (m k)) => if hlt : l k + j.val < n then env w ⟨l k + j.val, hlt⟩ else false)
            (bernoulliProductMass p₀ (m k))) = 0 := by
        refine sum_eq_zero fun k hk => sum_eq_zero fun h _ => ?_
        have h0_gen : ∀ {M : ℕ}, M = 0 →
            klPenalizedEntropy (F.filter (fun w => errorHistory a b (y w) (l k) = h)) p
              (fun w (j : Fin M) => error a b (y w) (l k + j.val))
              (fun w (j : Fin M) => if hlt : l k + j.val < n then env w ⟨l k + j.val, hlt⟩ else false)
              (bernoulliProductMass p₀ M) = 0 := by
          rintro _ rfl
          exact hkl_zero _ (fun w hw => hp w (mem_filter.mp hw).1) (l k)
        exact h0_gen (hzero_k k hk)
      rw [hLHS0, hRHS0]
    · have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
      have hlast_mem : N - 1 ∈ S.biUnion (fun k => Ico (l k) (l k + m k)) := by
        rw [hcov]; exact mem_range.mpr (by omega)
      obtain ⟨k₀, hk₀S, hk₀mem⟩ := mem_biUnion.mp hlast_mem
      have hk₀_leN : l k₀ + m k₀ ≤ N := by
        by_contra hgt
        have hN_in : N ∈ range N := by
          rw [← hcov]
          exact mem_biUnion.mpr ⟨k₀, hk₀S, mem_Ico.mpr ⟨by have := (mem_Ico.mp hk₀mem).1; omega, by omega⟩⟩
        exact lt_irrefl N (mem_range.mp hN_in)
      have hk₀_eqN : l k₀ + m k₀ = N := by
        have := (mem_Ico.mp hk₀mem).2; omega
      have hlk₀_leN : l k₀ ≤ N := by omega
      have hcov_pre : (S.erase k₀).biUnion (fun k => Ico (l k) (l k + m k)) = range (l k₀) := by
        ext j
        simp only [mem_biUnion, mem_erase, mem_Ico, mem_range]
        constructor
        · rintro ⟨k, ⟨hne, hkS⟩, hj1, hj2⟩
          have hjN : j < N := by
            have : j ∈ range N := by rw [← hcov]; exact mem_biUnion.mpr ⟨k, hkS, mem_Ico.mpr ⟨hj1, hj2⟩⟩
            exact mem_range.mp this
          by_contra hge
          have hdis := Finset.disjoint_left.mp (hdisj hkS hk₀S hne)
          exact hdis (mem_Ico.mpr ⟨hj1, hj2⟩) (mem_Ico.mpr ⟨by omega, by omega⟩)
        · intro hj
          have hjN : j ∈ S.biUnion (fun k => Ico (l k) (l k + m k)) := by
            rw [hcov]; exact mem_range.mpr (by omega)
          obtain ⟨k, hkS, hjk⟩ := mem_biUnion.mp hjN
          have hne : k ≠ k₀ := by
            rintro rfl; have := (mem_Ico.mp hjk).1; omega
          exact ⟨k, ⟨hne, hkS⟩, mem_Ico.mp hjk⟩
      -- Split `[0, N)` at `l k₀` using `klPenalizedEntropy_split_two`!
      let t := l k₀
      let len := m k₀
      have hsplit_eq :
          klPenalizedEntropy F p
            (fun w (j : Fin N) => error a b (y w) j.val)
            (fun w (j : Fin N) => if h : j.val < n then env w ⟨j.val, h⟩ else false)
            (bernoulliProductMass p₀ N) =
          klPenalizedEntropy F p
            (fun w => ((fun j : Fin t => error a b (y w) j.val), (fun j : Fin len => error a b (y w) (t + j.val))))
            (fun w => ((fun j : Fin t => if h : j.val < n then env w ⟨j.val, h⟩ else false),
                       (fun j : Fin len => if h : t + j.val < n then env w ⟨t + j.val, h⟩ else false)))
            (fun e => bernoulliProductMass p₀ t e.1 * bernoulliProductMass p₀ len e.2) := by
        unfold klPenalizedEntropy
        congr 1
        · refine entropy_eq_of_same_information F p _ _ hp fun w₁ _ w₂ _ => ?_
          simp only [Prod.mk.injEq, funext_iff]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨⟨fun j => h1 ⟨j.val, by omega⟩, fun j => h1 ⟨t + j.val, by omega⟩⟩,
              fun j => h2 ⟨j.val, by omega⟩, fun j => h2 ⟨t + j.val, by omega⟩⟩
          · rintro ⟨⟨h1a, h1b⟩, h2a, h2b⟩
            refine ⟨fun j => ?_, fun j => ?_⟩
            · by_cases hj : j.val < t
              · exact h1a ⟨j.val, hj⟩
              · have := h1b ⟨j.val - t, by omega⟩
                have hidx : t + (j.val - t) = j.val := by omega
                rwa [hidx] at this
            · by_cases hj : j.val < t
              · exact h2a ⟨j.val, hj⟩
              · have := h2b ⟨j.val - t, by omega⟩
                have hidx : t + (j.val - t) = j.val := by omega
                rwa [hidx] at this
        · refine sum_congr rfl fun w _ => ?_
          congr 1
          dsimp only
          unfold bernoulliProductMass
          rw [Fin.prod_univ_eq_prod_range (fun j => if (if h : j < n then env w ⟨j, h⟩ else false) then p₀ else 1 - p₀) N,
            ← prod_range_mul_prod_Ico _ hlk₀_leN]
          congr 1
          refine congrArg₂ (HMul.hMul (α := ℝ)) ?_ ?_
          · exact (Fin.prod_univ_eq_prod_range _ t).symm
          · rw [show Ico t N = (range len).map (addLeftEmbedding t) by
                ext j; simp only [mem_Ico, Finset.mem_map, mem_range, addLeftEmbedding_apply]
                exact ⟨fun h => ⟨j - t, by omega, by omega⟩, fun ⟨u, hu, h⟩ => by omega⟩,
              prod_map, ← Fin.prod_univ_eq_prod_range]
            rfl
      have hsp := klPenalizedEntropy_split_two F p
        (fun w (j : Fin t) => error a b (y w) j.val)
        (fun w (j : Fin len) => error a b (y w) (t + j.val))
        (fun w (j : Fin t) => if h : j.val < n then env w ⟨j.val, h⟩ else false)
        (fun w (j : Fin len) => if h : t + j.val < n then env w ⟨t + j.val, h⟩ else false)
        (bernoulliProductMass p₀ t) (bernoulliProductMass p₀ len)
        hp (bernoulliProductMass_pos hp₀ hp₀1 t) (bernoulliProductMass_pos hp₀ hp₀1 len)
      have hih := ih (S := S.erase k₀) (N := t) (hlk₀_leN.trans hNn)
        (hdisj.subset (erase_subset k₀ S)) hcov_pre (by rw [card_erase_of_mem hk₀S, hc]; simp)
      rw [← add_sum_erase S _ hk₀S, hsplit_eq]
      refine hsp.trans ?_
      rw [add_comm]
      refine add_le_add (le_of_eq ?_) hih
      refine sum_congr (by ext h; simp only [mem_image]; rfl) fun h _ => ?_
      congr 1; ext w; simp only [mem_filter]; rfl

/-! ### Part 4: Global fixed-parameter bound via dyadic phase and single `α`-average -/

/-- Helper: combine `y 0` fiber and `errorHistory (l k)` fiber into a single `hist0` fiber. -/
private theorem sum_y0_hist_eq_hist0 {Ω : Type*} (a b l : ℕ) (F : Finset Ω) (y : Ω → ℕ → ℤ)
    (g : Finset Ω → ℝ) :
    (∑ y₀ ∈ F.image (fun w => y w 0),
      ∑ h ∈ (F.filter (fun w => y w 0 = y₀)).image (fun w => errorHistory a b (y w) l),
        g ((F.filter (fun w => y w 0 = y₀)).filter (fun w => errorHistory a b (y w) l = h))) =
    ∑ h₀ ∈ F.image (fun w => (y w 0, errorHistory a b (y w) l)),
      g (F.filter (fun w => (y w 0, errorHistory a b (y w) l) = h₀)) := by
  let S_pair := (F.image (fun w => y w 0)).sigma fun y₀ =>
    (F.filter (fun w => y w 0 = y₀)).image (fun w => errorHistory a b (y w) l)
  rw [← sum_sigma (f := fun p : (_ : ℤ) × (Fin l → ℤ) =>
    g ((F.filter (fun w => y w 0 = p.1)).filter (fun w => errorHistory a b (y w) l = p.2)))]
  refine sum_nbij (fun p => (p.1, p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨_, h2⟩ := mem_sigma.mp hp
    obtain ⟨w, hw, hw2⟩ := mem_image.mp h2
    exact mem_image.mpr ⟨w, (mem_filter.mp hw).1, Prod.ext (mem_filter.mp hw).2 hw2⟩
  · intro p₁ _ p₂ _ heq
    exact Sigma.ext (Prod.mk.inj heq).1 (heq_of_eq (Prod.mk.inj heq).2)
  · intro h₀ hh₀
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hh₀
    refine ⟨⟨y w 0, errorHistory a b (y w) l⟩,
      mem_sigma.mpr ⟨mem_image_of_mem _ hw,
        mem_image_of_mem _ (mem_filter.mpr ⟨hw, rfl⟩)⟩, rfl⟩
  · intro p _
    congr 1
    ext w
    simp only [mem_filter, Prod.mk.injEq, and_assoc]

/-- **Global fixed-parameter bound**:
Given a fixed valid choice of all Section 14 parameters (Audit §4.3) satisfying:
- Equation (39) (`hEq39`),
- Equation (54) (`hTerm1`),
- Equation (42) (`hEq42`),
- Audit Lemma (C) (`hLemmaC`),
- Global error entropy bound (`hCH`),
every `n` and every finite joint law `(F, p, x, env)` on `[1, β]` satisfies:
`H(⌊β^n x⌋ | env) ≤ E[orbitCost] + E_err * K_n + C_fix * (D_n + log (n + 2))`. -/
theorem global_twoPotential_fixed_params_le {Ω : Type*}
    {a b R₀ K J_len L_min L_max : ℕ}
    (ha : 1 < a) (hab : a < b) (hc : a.Coprime b)
    (hJ_pos : 0 < J_len) (hLmin : 0 < L_min)
    {G : Bool → ℝ → ℝ} (hG : ∀ b', Potential (G b'))
    {L_lip K_lip : ℝ≥0} (hL_lip : ∀ b', LipschitzWith L_lip (G b'))
    (hK_lip : ∀ b', LipschitzWith K_lip (deriv (G b')))
    {G_max C_G : ℝ} (hGmax : 0 ≤ G_max) (hG_le : ∀ b' u, G b' u ≤ G_max) (hCG : 0 ≤ C_G)
    {d₀ p₀ ε δ η' ν ζ τ B ρ C_star D_cand C_d C_log C_H : ℝ}
    (hd₀_pos : 0 < d₀) (hd₀ : d₀ < 1) (hp₀ : 0 < p₀) (hp₀d : p₀ < d₀ / 4)
    (hε : 0 < ε) (hδ : 0 < δ) (_hη' : 0 < η') (hν : 1 ≤ ν) (hζ : 0 < ζ) (hζ₁ : ζ ≤ 1)
    (hτ : 0 < τ) (hτ' : τ < 1 / 4) (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (hCstar : 0 ≤ C_star)
    (hDcand : 0 ≤ D_cand) (hCd : 0 < C_d) (_hClog : 0 < C_log) (_hCH_pos : 0 < C_H)
    (hη_12 : (ν ^ 2)⁻¹ ≤ 1 / 12) (hgap : (ν ^ 2)⁻¹ < (1 - ((b : ℝ) / a)⁻¹) / 3)
    (Ls : Fin J_len → ℕ) (hLs_lo : ∀ j, L_min ≤ Ls j) (hLs_hi : ∀ j, Ls j ≤ L_max)
    (hLemmaC : ∀ (m : ℕ) (U : ℕ → Bool) (W : (j : Fin J_len) → ℕ → Fin (Ls j) → Bool),
      (∀ j i, i + Ls j ≤ m → hammingCount (W j i) (windowWord U i (Ls j)) ≤ R₀) →
      (∑ j : Fin J_len,
        (∑ r ∈ range (Ls j), ∑ i ∈ offsetWindowStarts m (Ls j) r,
          if wordTrueFrac (W j i) ≤ d₀ then normalWindowCost ((b : ℝ) / a) G (W j i) else 0) /
            (Ls j : ℝ)) / (J_len : ℝ) ≤
        (m : ℝ) * (ρ + C_star / (J_len : ℝ) + C_G * (R₀ : ℝ) / (L_min : ℝ)))
    (hTerm1 : ∀ {m ell M L r : ℕ}, ell ≤ m →
      ∀ (F_m : Finset Ω) (q_m x' : Ω → ℝ) {y_a0 : ℤ} {α' : ℝ} (hα' : α' ∈ alphaInterval),
        (∀ w ∈ F_m, 0 ≤ q_m w) → (∑ w ∈ F_m, q_m w = 1) →
        (∀ w ∈ F_m, rounded ((b : ℝ) / a) α' (x' w) 0 = y_a0) →
        let β := (b : ℝ) / a
        let e' (w : Ω) := error a b (rounded β α' (x' w))
        let P := Fintype.piFinset (fun _ : Fin M => F_m)
        let Q := productMass (fun _ : Fin M => q_m)
        let X := shiftedCopies (zero_lt_one.trans ha) hab hc hα' y_a0 m x' (M := M)
        let k_bar := ∑ w ∈ F_m, q_m w * (eventCount a b (rounded β α' (x' w)) 0 m : ℝ)
        meanShifts ell M (fun s =>
          ∑ t ∈ offsetWindowStarts m L r,
            let subHist (z : Fin M → Ω) (u : Fin M) (j : Fin t) := shiftedDigit (s u) (e' (z u)) j.val
            let subErr (z : Fin M → Ω) (u : Fin M) (j : Fin L) := shiftedDigit (s u) (e' (z u)) (t + j.val)
            let subY (z : Fin M → Ω) (j : Fin (L + 1)) := ∑ u : Fin M, rounded β α' (X s z u) (t + j.val)
            ∑ hv ∈ P.image subHist, condEntropy (P.filter (fun z => subHist z = hv)) Q subErr subY) ≤
          (M : ℝ) * ε * (k_bar + 1) +
            D_cand * ((M : ℝ) * ((M : ℝ) - 1) * (k_bar + 1) ^ 2 / ((ell : ℝ) + 1)))
    (hEq39 : ∀ (n : ℕ) (α : ℝ), α ∈ alphaInterval →
      ∀ (F : Finset Ω) (p x : Ω → ℝ), (∀ w ∈ F, 0 ≤ p w) → (∑ w ∈ F, p w = 1) →
        let β := (b : ℝ) / a
        let y (w : Ω) := rounded β α (x w)
        (∑ i ∈ range n, ∑ w ∈ F, p w * (selfInfo a b F p y i w - truncSelfInfo a b n K B F p y i w)) ≤
          ε * meanDistSqCost β n F p x)
    (hEq42 : ∀ (j : Fin J_len) (n : ℕ) (F : Finset Ω) (p x : Ω → ℝ) (env : Ω → Fin n → Bool),
      (∀ w ∈ F, 0 ≤ p w) → (∑ w ∈ F, p w = 1) →
        let β := (b : ℝ) / a
        IntegrableOn (fun α =>
          let y (u : Ω) := rounded β α (x u)
          ∑ w ∈ F, p w * ((maxExceptionFamily a b n K B F p y (env w) (d₀ / 4) δ (Ls j) w).card : ℝ))
          alphaInterval volume ∧
        (Ls j : ℝ) * alphaAvg (fun α =>
          let y (u : Ω) := rounded β α (x u)
          ∑ w ∈ F, p w * ((maxExceptionFamily a b n K B F p y (env w) (d₀ / 4) δ (Ls j) w).card : ℝ)) ≤
          η' * meanDistSqCost β n F p x +
            C_d * (envLawKL F p env p₀ + 1) + C_log * Real.log ((n : ℝ) + 2))
    (hCH : ∀ (n : ℕ) {α : ℝ}, α ∈ alphaInterval →
      ∀ (F : Finset Ω) (p x : Ω → ℝ), (∀ w ∈ F, 0 ≤ p w) → (∑ w ∈ F, p w = 1) →
        let β := (b : ℝ) / a
        (∑ i ∈ range n, condEntropy F p (fun w => error a b (rounded β α (x w)) i)
          (fun w => (rounded β α (x w) 0, errorHistory a b (rounded β α (x w)) i))) ≤
          C_H * meanDistSqCost β n F p x)
    (n : ℕ) (F : Finset Ω) (p x : Ω → ℝ) (env : Ω → Fin n → Bool)
    (hp : ∀ w ∈ F, 0 ≤ p w) (hp₁ : ∑ w ∈ F, p w = 1)
    (hx : ∀ w ∈ F, x w ∈ Set.Icc 1 ((b : ℝ) / a)) :
    let β := (b : ℝ) / a
    let C_ext := ((2 / 3 : ℝ) * (a + b) / ((b : ℝ) - a)) + (2 / 3 : ℝ) / (1 - β⁻¹)
    let C_res := (2 / 3 : ℝ) * (a + b) / ((b : ℝ) - a)
    let C_k0 : ℝ := 8 * ((a : ℝ) + b) ^ 2 + 2
    let C_Hstar : ℝ := 2 * ((K : ℝ) + 1) * B * C_k0
    let c_H : ℝ :=
      Real.exp (-binaryKL p₀ (d₀ / 4) * (L_min : ℝ)) + (12 * (R₀ : ℝ) / d₀) * (ζ / τ)
    let c_k : ℝ :=
      ε +
      (D_cand + ((K_lip : ℝ) + 16 * ν ^ 3) * C_ext ^ 2 / 2 + G_max * (R₀ : ℝ) ^ 2) * (ζ / τ) +
      (K_lip : ℝ) * (β⁻¹ ^ R₀ + (R₀ : ℝ) / (L_min : ℝ)) * C_res +
      (2 * δ * (R₀ : ℝ) / d₀) +
      (8 * Real.exp (-ν) +
        ((L_lip : ℝ) / (β - 1) + Real.log 3 + Real.log ((L_min : ℝ) + 2)) / (L_min : ℝ) +
        (ρ + C_star / (J_len : ℝ) + C_G * (R₀ : ℝ) / (L_min : ℝ))) / ζ
    let C_win : ℝ :=
      (L_lip : ℝ) * ((2 / 3 : ℝ) / (1 - β⁻¹)) +
      (2 * Real.log ((errorAlphabet (a + b)).card : ℝ) + B) * (L_max : ℝ)
    let E_err : ℝ :=
      ε + c_H * C_Hstar + c_k * C_k0 + 384 / ν + B * η' +
        (Real.logb 2 (1 + 2 * τ) + τ) * C_H
    let C_y0 : ℝ := max (Real.log ((Finset.Icc (0 : ℤ) ⌊β + 1⌋).card : ℝ) + Real.log 2) 0
    let C_fix : ℝ :=
      max (1 + B * C_d)
        ((C_y0 + B * C_d) / Real.log 2 + (3 / Real.log 2) * (c_k + C_win) + B * C_log)
    entropy F p (fun w => (⌊β ^ n * x w⌋, env w)) - entropy F p env ≤
      (∑ w ∈ F, p w * orbitCost β G (env w) (x w)) +
      E_err * meanDistSqCost β n F p x +
      C_fix * (envLawKL F p env p₀ + Real.log ((n : ℝ) + 2)) := by
  dsimp only
  have ha₀ : 0 < a := zero_lt_one.trans ha
  let β := (b : ℝ) / a
  have haR : (0 : ℝ) < a := by exact_mod_cast ha₀
  have hβ : 1 < β := (one_lt_div haR).mpr (by exact_mod_cast hab)
  have hβ_inv_lt1 : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  have hp₀1 : p₀ < 1 := by linarith only [hp₀d, hd₀]
  have hη : 0 < (ν ^ 2)⁻¹ := by positivity
  have hη₁ : (ν ^ 2)⁻¹ ≤ 1 / 3 := hη_12.trans (by norm_num)
  have hτ₁ : τ ≤ 1 := hτ'.le.trans (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hJposR : (0 : ℝ) < (J_len : ℝ) := Nat.cast_pos.mpr hJ_pos
  let C_ext := ((2 / 3 : ℝ) * (a + b) / ((b : ℝ) - a)) + (2 / 3 : ℝ) / (1 - β⁻¹)
  let C_res := (2 / 3 : ℝ) * (a + b) / ((b : ℝ) - a)
  let C_k0 : ℝ := 8 * ((a : ℝ) + b) ^ 2 + 2
  let C_Hstar : ℝ := 2 * ((K : ℝ) + 1) * B * C_k0
  let c_H : ℝ :=
    Real.exp (-binaryKL p₀ (d₀ / 4) * (L_min : ℝ)) + (12 * (R₀ : ℝ) / d₀) * (ζ / τ)
  let c_k : ℝ :=
    ε +
    (D_cand + ((K_lip : ℝ) + 16 * ν ^ 3) * C_ext ^ 2 / 2 + G_max * (R₀ : ℝ) ^ 2) * (ζ / τ) +
    (K_lip : ℝ) * (β⁻¹ ^ R₀ + (R₀ : ℝ) / (L_min : ℝ)) * C_res +
    (2 * δ * (R₀ : ℝ) / d₀) +
    (8 * Real.exp (-ν) +
      ((L_lip : ℝ) / (β - 1) + Real.log 3 + Real.log ((L_min : ℝ) + 2)) / (L_min : ℝ) +
      (ρ + C_star / (J_len : ℝ) + C_G * (R₀ : ℝ) / (L_min : ℝ))) / ζ
  let C_win : ℝ :=
    (L_lip : ℝ) * ((2 / 3 : ℝ) / (1 - β⁻¹)) +
    (2 * Real.log ((errorAlphabet (a + b)).card : ℝ) + B) * (L_max : ℝ)
  let C_y0 : ℝ := max (Real.log ((Finset.Icc (0 : ℤ) ⌊β + 1⌋).card : ℝ) + Real.log 2) 0
  have h0J : (0 : ℤ) ∈ errorAlphabet (a + b) := mem_Icc.mpr ⟨by simp, by positivity⟩
  have hlogJ_nn : 0 ≤ Real.log ((errorAlphabet (a + b)).card : ℝ) :=
    Real.log_nonneg (by exact_mod_cast card_pos.mpr ⟨0, h0J⟩)
  have hcH_nn : 0 ≤ c_H := by positivity
  have hck_nn : 0 ≤ c_k := by
    have ha1 : 0 ≤ (L_lip : ℝ) / (β - 1) := div_nonneg L_lip.coe_nonneg (sub_pos.mpr hβ).le
    have ha2 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have ha3 : 0 ≤ Real.log ((L_min : ℝ) + 2) := Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) L_min])
    have ha4 : 0 ≤ C_res := div_nonneg (by positivity) (sub_pos.mpr (by exact_mod_cast hab : (a : ℝ) < b)).le
    positivity
  have hCwin_nn : 0 ≤ C_win := by
    have : 0 < 1 - β⁻¹ := sub_pos.mpr hβ_inv_lt1
    positivity
  -- Obtain the integrable boundary-count cover `g_bdry` once for all `α`.
  obtain ⟨g_bdry, hg_int, hg_dom, hg_avg⟩ :=
    exists_boundaryCount_cover_alphaAvg_le β n hη hη_12 F p x hp
  let excFn (j : Fin J_len) (α : ℝ) : ℝ :=
    let y (u : Ω) := rounded β α (x u)
    ∑ w ∈ F, p w * ((maxExceptionFamily a b n K B F p y (env w) (d₀ / 4) δ (Ls j) w).card : ℝ)
  -- Pointwise-in-`α` upper bound (independent of the choice of dyadic phase `u(α)`!).
  let LHS_val : ℝ := entropy F p (fun w => (⌊β ^ n * x w⌋, env w)) - entropy F p env
  let Cost_tot : ℝ := ∑ w ∈ F, p w * orbitCost β G (env w) (x w)
  let K_n : ℝ := meanDistSqCost β n F p x
  let D_n : ℝ := envLawKL F p env p₀
  let logN : ℝ := Real.log ((n : ℝ) + 2)
  have hlogN_ge : Real.log 2 ≤ logN :=
    Real.log_le_log (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) n])
  have hOne_le : 1 ≤ logN / Real.log 2 := (one_le_div hlog2).mpr hlogN_ge
  let RHS_fn (α : ℝ) : ℝ :=
    Cost_tot +
    (ε + c_H * C_Hstar + c_k * C_k0 + (Real.logb 2 (1 + 2 * τ) + τ) * C_H) * K_n +
    4 * ν * g_bdry α +
    B * ((∑ j : Fin J_len, (Ls j : ℝ) * excFn j α) / (J_len : ℝ)) +
    D_n +
    (C_y0 / Real.log 2 + (3 / Real.log 2) * (c_k + C_win)) * logN
  have hpt_alpha (α : ℝ) (hα : α ∈ alphaInterval) : LHS_val ≤ RHS_fn α := by
    let y (w : Ω) := rounded β α (x w)
    let f := orbitStepCondEntropy a b F p y
    have hf_nn : ∀ j ∈ range n, 0 ≤ f j := fun j _ => condEntropy_nonneg _ _ _ _ hp
    obtain ⟨u, hu, htail_u⟩ := exists_dyadicPhase_tail_sum_le n f hf_nn hτ hτ' (δ := τ) hτ
    let lab (j : ℕ) := dyadicPhaseLabel u (n - j)
    let J := (range n).image lab
    let l := dyadicWindowStart n u
    let m := dyadicWindowLength n u
    have hJ_disj : (J : Set ℤ).PairwiseDisjoint (fun k => Ico (l k) (l k + m k)) := by
      intro k₁ hk₁ k₂ hk₂ hne
      change Disjoint (Ico (l k₁) (l k₁ + m k₁)) (Ico (l k₂) (l k₂ + m k₂))
      rw [dyadicWindow_eq_filter n u k₁ hk₁, dyadicWindow_eq_filter n u k₂ hk₂, Finset.disjoint_left]
      intro j hj₁ hj₂
      exact hne ((mem_filter.mp hj₁).2.symm.trans (mem_filter.mp hj₂).2)
    have hJ_cov : J.biUnion (fun k => Ico (l k) (l k + m k)) = range n := by
      ext j
      simp only [mem_biUnion]
      constructor
      · rintro ⟨k, hk, hjk⟩
        rw [dyadicWindow_eq_filter n u k hk] at hjk
        exact (mem_filter.mp hjk).1
      · intro hj
        refine ⟨lab j, mem_image_of_mem lab hj, ?_⟩
        rw [dyadicWindow_eq_filter n u (lab j) (mem_image_of_mem lab hj)]
        exact mem_filter.mpr ⟨hj, rfl⟩
    have hJ_le (k : ℤ) (hk : k ∈ J) : l k + m k ≤ n := by
      by_cases hm0 : m k = 0
      · have hne_k : (Ico (l k) (l k + m k)).Nonempty := by
          rw [dyadicWindow_eq_filter n u k hk]
          obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
          exact ⟨j, mem_filter.mpr ⟨hj, rfl⟩⟩
        rw [hm0, add_zero, Ico_self] at hne_k; exact absurd hne_k (by simp)
      · have hmem : l k + m k - 1 ∈ range n := by
          rw [← hJ_cov]
          exact mem_biUnion.mpr ⟨k, hk, mem_Ico.mpr ⟨by omega, by omega⟩⟩
        have := mem_range.mp hmem; omega
    have hJ_disj_int : ∀ k₁ ∈ J, ∀ k₂ ∈ J, k₁ ≠ k₂ → l k₁ + m k₁ ≤ l k₂ ∨ l k₂ + m k₂ ≤ l k₁ := by
      intro k₁ hk₁ k₂ hk₂ hne
      have hdis := Finset.disjoint_left.mp (hJ_disj hk₁ hk₂ hne)
      by_contra h
      push Not at h
      have hne1 : 0 < m k₁ := by
        by_contra h0
        have hm0 : m k₁ = 0 := Nat.eq_zero_of_not_pos h0
        have hne_k : (Ico (l k₁) (l k₁ + m k₁)).Nonempty := by
          rw [dyadicWindow_eq_filter n u k₁ hk₁]
          obtain ⟨j, hj, rfl⟩ := mem_image.mp hk₁
          exact ⟨j, mem_filter.mpr ⟨hj, rfl⟩⟩
        rw [hm0, add_zero, Ico_self] at hne_k; exact absurd hne_k (by simp)
      have hne2 : 0 < m k₂ := by
        by_contra h0
        have hm0 : m k₂ = 0 := Nat.eq_zero_of_not_pos h0
        have hne_k : (Ico (l k₂) (l k₂ + m k₂)).Nonempty := by
          rw [dyadicWindow_eq_filter n u k₂ hk₂]
          obtain ⟨j, hj, rfl⟩ := mem_image.mp hk₂
          exact ⟨j, mem_filter.mpr ⟨hj, rfl⟩⟩
        rw [hm0, add_zero, Ico_self] at hne_k; exact absurd hne_k (by simp)
      let j := max (l k₁) (l k₂)
      exact hdis (mem_Ico.mpr ⟨le_max_left _ _, max_lt (by omega) h.1⟩)
        (mem_Ico.mpr ⟨le_max_right _ _, max_lt h.2 (by omega)⟩)
    -- Step 1: Equation (50) + dyadic splitting.
    have h50 := floor_condEntropy_le_eq50 ha₀ hα hp₀ hp₀1 n F p x env hp hp₁ hx
    have hsplit_all :
        (∑ y₀ ∈ F.image (fun w => y w 0),
          klPenalizedEntropy (F.filter (fun w => y w 0 = y₀)) p
            (fun w (j : Fin n) => error a b (y w) j.val) env (bernoulliProductMass p₀ n)) ≤
        ∑ k ∈ J, ∑ h₀ ∈ F.image (fun w => (y w 0, errorHistory a b (y w) (l k))),
          klPenalizedEntropy (F.filter (fun w => (y w 0, errorHistory a b (y w) (l k)) = h₀)) p
            (fun w (j : Fin (m k)) => error a b (y w) (l k + j.val))
            (fun w (j : Fin (m k)) => if hlt : l k + j.val < n then env w ⟨l k + j.val, hlt⟩ else false)
            (bernoulliProductMass p₀ (m k)) := by
      have h1 :
          (∑ y₀ ∈ F.image (fun w => y w 0),
            klPenalizedEntropy (F.filter (fun w => y w 0 = y₀)) p
              (fun w (j : Fin n) => error a b (y w) j.val) env (bernoulliProductMass p₀ n)) ≤
          ∑ y₀ ∈ F.image (fun w => y w 0),
            ∑ k ∈ J, ∑ h ∈ (F.filter (fun w => y w 0 = y₀)).image (fun w => errorHistory a b (y w) (l k)),
              klPenalizedEntropy ((F.filter (fun w => y w 0 = y₀)).filter (fun w => errorHistory a b (y w) (l k) = h)) p
                (fun w (j : Fin (m k)) => error a b (y w) (l k + j.val))
                (fun w (j : Fin (m k)) => if hlt : l k + j.val < n then env w ⟨l k + j.val, hlt⟩ else false)
                (bernoulliProductMass p₀ (m k)) := by
        refine sum_le_sum fun y₀ _ => ?_
        have hsp := klPenalizedEntropy_split_windowFamily (a := a) (b := b) hp₀ hp₀1
          (F.filter (fun w => y w 0 = y₀)) p y env (fun w hw => hp w (mem_filter.mp hw).1)
          l m J n le_rfl hJ_disj hJ_cov
        have henv_eq : (fun w (j : Fin n) => if h : j.val < n then env w ⟨j.val, h⟩ else false) = env := by
          funext w j; rw [dif_pos j.isLt]
        rwa [henv_eq] at hsp
      rw [sum_comm] at h1
      refine h1.trans_eq (sum_congr rfl fun k _ => ?_)
      exact sum_y0_hist_eq_hist0 a b (l k) F y (fun E =>
        klPenalizedEntropy E p
          (fun w (j : Fin (m k)) => error a b (y w) (l k + j.val))
          (fun w (j : Fin (m k)) => if hlt : l k + j.val < n then env w ⟨l k + j.val, hlt⟩ else false)
          (bernoulliProductMass p₀ (m k)))
    -- Step 2: Bound each macro-window `k ∈ J` by summing `m₀ * macro_klPenalizedEntropy_le_of_windowLengths` over `h₀`!
    have hmacro_k (k : ℤ) (hk : k ∈ J) :
        (∑ h₀ ∈ F.image (fun w => (y w 0, errorHistory a b (y w) (l k))),
          klPenalizedEntropy (F.filter (fun w => (y w 0, errorHistory a b (y w) (l k)) = h₀)) p
            (fun w (j : Fin (m k)) => error a b (y w) (l k + j.val))
            (fun w (j : Fin (m k)) => if hlt : l k + j.val < n then env w ⟨l k + j.val, hlt⟩ else false)
            (bernoulliProductMass p₀ (m k))) ≤
        (∑ w ∈ F, p w * orbitCost β G
          (fun j : Fin (m k) => if hlt : l k + j.val < n then env w ⟨l k + j.val, hlt⟩ else false)
          (β ^ (l k) * x w)) +
        (∑ w ∈ F, p w * ∑ i ∈ Ico (l k) (l k + m k),
          (selfInfo a b F p y i w - truncSelfInfo a b n K B F p y i w)) +
        c_H * (∑ w ∈ F, p w * ∑ i ∈ Ico (l k) (l k + m k), truncSelfInfo a b n K B F p y i w) +
        c_k * ((∑ w ∈ F, p w * (eventCount a b (y w) (l k) (m k) : ℝ)) + 1) +
        2 * ν * (∑ w ∈ F, p w * (boundaryCount β α (ν ^ 2)⁻¹ (β ^ (l k) * x w) (m k) : ℝ)) +
        B * ((∑ j : Fin J_len, (Ls j : ℝ) * ∑ w ∈ F, p w *
          (macroMaxExceptionCard a b n K B F p y (env w) (d₀ / 4) δ (Ls j) (l k) (m k) w : ℝ)) / (J_len : ℝ)) +
        C_win +
        ∑ i ∈ Ico (l k + (m k - ⌊τ * (m k : ℝ)⌋₊)) (l k + m k), f i := by
      have hkm : l k + m k ≤ n := hJ_le k hk
      let hist_k (w : Ω) := (y w 0, errorHistory a b (y w) (l k))
      have hreb_e (w : Ω) (j : ℕ) : error a b (rounded β α (β ^ (l k) * x w)) j = error a b (y w) (l k + j) := by
        have hr (t : ℕ) : rounded β α (β ^ (l k) * x w) t = y w (l k + t) := by
          unfold rounded y; congr 1; rw [pow_add]; ring
        unfold error; rw [hr (j + 1), hr j, Nat.add_assoc]
      have hfib_h0 (h₀ : ℤ × (Fin (l k) → ℤ)) :
          let F_m := F.filter (fun w => hist_k w = h₀)
          let m₀ := ∑ w ∈ F_m, p w
          klPenalizedEntropy F_m p
              (fun w (j : Fin (m k)) => error a b (y w) (l k + j.val))
              (fun w (j : Fin (m k)) => if hlt : l k + j.val < n then env w ⟨l k + j.val, hlt⟩ else false)
              (bernoulliProductMass p₀ (m k)) ≤
            (∑ w ∈ F_m, p w * orbitCost β G
              (fun j : Fin (m k) => if hlt : l k + j.val < n then env w ⟨l k + j.val, hlt⟩ else false) (β ^ (l k) * x w)) +
            (∑ w ∈ F_m, p w * ∑ i ∈ Ico (l k) (l k + m k),
              (selfInfo a b F p y i w - truncSelfInfo a b n K B F p y i w)) +
            c_H * (∑ w ∈ F_m, p w * ∑ i ∈ Ico (l k) (l k + m k), truncSelfInfo a b n K B F p y i w) +
            c_k * ((∑ w ∈ F_m, p w * (eventCount a b (y w) (l k) (m k) : ℝ)) + m₀) +
            2 * ν * (∑ w ∈ F_m, p w * (boundaryCount β α (ν ^ 2)⁻¹ (β ^ (l k) * x w) (m k) : ℝ)) +
            B * ((∑ j : Fin J_len, (Ls j : ℝ) * ∑ w ∈ F_m, p w *
              (macroMaxExceptionCard a b n K B F p y (env w) (d₀ / 4) δ (Ls j) (l k) (m k) w : ℝ)) / (J_len : ℝ)) +
            m₀ * C_win +
            ∑ i ∈ Ico (m k - ⌊τ * (m k : ℝ)⌋₊) (m k),
              condEntropy F_m p (fun w => error a b (y w) (l k + i))
                (fun w (t : Fin i) => error a b (y w) (l k + t.val)) := by
        intro F_m m₀
        have hp_m : ∀ w ∈ F_m, 0 ≤ p w := fun w hw => hp w (mem_filter.mp hw).1
        have hm₀_nn : 0 ≤ m₀ := sum_nonneg hp_m
        by_cases hm0 : m₀ = 0
        · have hzero (w : Ω) (hw : w ∈ F_m) : p w = 0 := (sum_eq_zero_iff_of_nonneg hp_m).mp hm0 w hw
          have hLHS0 : klPenalizedEntropy F_m p
              (fun w (j : Fin (m k)) => error a b (y w) (l k + j.val))
              (fun w (j : Fin (m k)) => if hlt : l k + j.val < n then env w ⟨l k + j.val, hlt⟩ else false)
              (bernoulliProductMass p₀ (m k)) = 0 := by
            have h1 : klPenalizedEntropy F_m p
                (fun w (j : Fin (m k)) => error a b (y w) (l k + j.val))
                (fun w (j : Fin (m k)) => if hlt : l k + j.val < n then env w ⟨l k + j.val, hlt⟩ else false)
                (bernoulliProductMass p₀ (m k)) =
                klPenalizedEntropy F_m (fun w => 0 * p w)
                  (fun w (j : Fin (m k)) => error a b (y w) (l k + j.val))
                  (fun w (j : Fin (m k)) => if hlt : l k + j.val < n then env w ⟨l k + j.val, hlt⟩ else false)
                  (bernoulliProductMass p₀ (m k)) := by
              unfold klPenalizedEntropy entropy massEntropy outputMass
              congr 1
              · refine sum_congr rfl fun x _ => ?_
                have hzero_filter (q : Ω → Prop) [DecidablePred q] :
                    ∑ w ∈ F_m.filter q, p w = 0 :=
                  sum_eq_zero fun w hw => hzero w (mem_filter.mp hw).1
                have hzero_filter0 (q : Ω → Prop) [DecidablePred q] :
                    ∑ w ∈ F_m.filter q, (0 : ℝ) * p w = 0 :=
                  sum_eq_zero fun _ _ => zero_mul _
                rw [hzero_filter, hzero_filter0]
                simp only [zero_mul]
              · exact sum_congr rfl fun w hw => by simp [hzero w hw]
            rw [h1, klPenalizedEntropy_scale, zero_mul]
          rw [hLHS0]
          have hRHS_nn : 0 ≤ (∑ w ∈ F_m, p w * orbitCost β G
                (fun j : Fin (m k) => if hlt : l k + j.val < n then env w ⟨l k + j.val, hlt⟩ else false) (β ^ (l k) * x w)) +
              (∑ w ∈ F_m, p w * ∑ i ∈ Ico (l k) (l k + m k),
                (selfInfo a b F p y i w - truncSelfInfo a b n K B F p y i w)) +
              c_H * (∑ w ∈ F_m, p w * ∑ i ∈ Ico (l k) (l k + m k), truncSelfInfo a b n K B F p y i w) +
              c_k * ((∑ w ∈ F_m, p w * (eventCount a b (y w) (l k) (m k) : ℝ)) + m₀) +
              2 * ν * (∑ w ∈ F_m, p w * (boundaryCount β α (ν ^ 2)⁻¹ (β ^ (l k) * x w) (m k) : ℝ)) +
              B * ((∑ j : Fin J_len, (Ls j : ℝ) * ∑ w ∈ F_m, p w *
                (macroMaxExceptionCard a b n K B F p y (env w) (d₀ / 4) δ (Ls j) (l k) (m k) w : ℝ)) / (J_len : ℝ)) +
              m₀ * C_win +
              ∑ i ∈ Ico (m k - ⌊τ * (m k : ℝ)⌋₊) (m k),
                condEntropy F_m p (fun w => error a b (y w) (l k + i))
                  (fun w (t : Fin i) => error a b (y w) (l k + t.val)) := by
            have h1 : 0 ≤ ∑ w ∈ F_m, p w * orbitCost β G
                (fun j : Fin (m k) => if hlt : l k + j.val < n then env w ⟨l k + j.val, hlt⟩ else false) (β ^ (l k) * x w) :=
              sum_nonneg fun w hw => mul_nonneg (hp_m w hw) (orbitCost_nonneg hG _ _)
            have h2 : 0 ≤ ∑ w ∈ F_m, p w * ∑ i ∈ Ico (l k) (l k + m k),
                (selfInfo a b F p y i w - truncSelfInfo a b n K B F p y i w) :=
              sum_nonneg fun w hw => mul_nonneg (hp_m w hw) (sum_nonneg fun i _ =>
                sub_nonneg.mpr (truncSelfInfo_le_selfInfo a b n K B F p y hp i w))
            have h3 : 0 ≤ ∑ w ∈ F_m, p w * ∑ i ∈ Ico (l k) (l k + m k), truncSelfInfo a b n K B F p y i w :=
              sum_nonneg fun w hw => mul_nonneg (hp_m w hw) (sum_nonneg fun i _ =>
                truncSelfInfo_nonneg a b n K hB F p y hp i w)
            have h4 : 0 ≤ ∑ w ∈ F_m, p w * (eventCount a b (y w) (l k) (m k) : ℝ) :=
              sum_nonneg fun w hw => mul_nonneg (hp_m w hw) (Nat.cast_nonneg _)
            have h5 : 0 ≤ ∑ w ∈ F_m, p w * (boundaryCount β α (ν ^ 2)⁻¹ (β ^ (l k) * x w) (m k) : ℝ) :=
              sum_nonneg fun w hw => mul_nonneg (hp_m w hw) (Nat.cast_nonneg _)
            have h6 : 0 ≤ ∑ j : Fin J_len, (Ls j : ℝ) * ∑ w ∈ F_m, p w *
                (macroMaxExceptionCard a b n K B F p y (env w) (d₀ / 4) δ (Ls j) (l k) (m k) w : ℝ) :=
              sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _)
                (sum_nonneg fun w hw => mul_nonneg (hp_m w hw) (Nat.cast_nonneg _))
            have h7 : 0 ≤ ∑ i ∈ Ico (m k - ⌊τ * (m k : ℝ)⌋₊) (m k),
                condEntropy F_m p (fun w => error a b (y w) (l k + i))
                  (fun w (t : Fin i) => error a b (y w) (l k + t.val)) :=
              sum_nonneg fun i _ => condEntropy_nonneg _ _ _ _ hp_m
            have : 0 ≤ B * ((∑ j : Fin J_len, (Ls j : ℝ) * ∑ w ∈ F_m, p w *
                (macroMaxExceptionCard a b n K B F p y (env w) (d₀ / 4) δ (Ls j) (l k) (m k) w : ℝ)) / (J_len : ℝ)) :=
              mul_nonneg hB (div_nonneg h6 hJposR.le)
            have h3' : 0 ≤ c_H * ∑ w ∈ F_m, p w * ∑ i ∈ Ico (l k) (l k + m k),
                truncSelfInfo a b n K B F p y i w := mul_nonneg hcH_nn h3
            have h4' : 0 ≤ c_k * ((∑ w ∈ F_m, p w * (eventCount a b (y w) (l k) (m k) : ℝ)) + m₀) :=
              mul_nonneg hck_nn (add_nonneg h4 hm₀_nn)
            have h5' : 0 ≤ 2 * ν * ∑ w ∈ F_m, p w * (boundaryCount β α (ν ^ 2)⁻¹ (β ^ (l k) * x w) (m k) : ℝ) :=
              mul_nonneg (by linarith only [hν]) h5
            have hCwin' : 0 ≤ m₀ * C_win := mul_nonneg hm₀_nn hCwin_nn
            linarith only [h1, h2, h3', h4', h5', this, hCwin', h7]
          exact hRHS_nn
        · have hm0_pos : 0 < m₀ := lt_of_le_of_ne hm₀_nn (Ne.symm hm0)
          have hmacro := macro_klPenalizedEntropy_le_of_windowLengths (a₀ := l k) (m := m k)
            (R₀ := R₀) (K := K) (J_len := J_len) (L_min := L_min) (L_max := L_max)
            ha hab hc hkm hJ_pos hLmin hG hL_lip hK_lip hGmax hG_le hCG
            hd₀_pos hd₀ hp₀ hp₀d hε hδ hν hζ hζ₁ hτ hτ₁ hB hρ hCstar hDcand hη₁ hgap
            Ls hLs_lo hLs_hi (hLemmaC (m k)) (fun hm => hTerm1 hm) hα F p x env hp h₀ hm0_pos
          have hmul := mul_le_mul_of_nonneg_left hmacro hm0_pos.le
          have hsc (f_w : Ω → ℝ) : m₀ * (∑ w ∈ F_m, (p w / m₀) * f_w w) = ∑ w ∈ F_m, p w * f_w w := by
            rw [mul_sum]
            refine sum_congr rfl fun w _ => by rw [← mul_assoc, mul_div_cancel₀ _ hm0]
          have hscale_q : (fun w => m₀ * (p w / m₀)) = p := funext fun w => mul_div_cancel₀ _ hm0
          have hLHS_sc : m₀ * klPenalizedEntropy F_m (fun w => p w / m₀)
              (fun w (j : Fin (m k)) => error a b (rounded β α (β ^ (l k) * x w)) j.val)
              (fun w (j : Fin (m k)) => env w ⟨l k + j.val, by omega⟩)
              (bernoulliProductMass p₀ (m k)) =
            klPenalizedEntropy F_m p
              (fun w (j : Fin (m k)) => error a b (y w) (l k + j.val))
              (fun w (j : Fin (m k)) => if hlt : l k + j.val < n then env w ⟨l k + j.val, hlt⟩ else false)
              (bernoulliProductMass p₀ (m k)) := by
            rw [← klPenalizedEntropy_scale, hscale_q]
            congr 1
            · funext w j; exact hreb_e w j.val
            · funext w j; rw [dif_pos (by omega)]
          have hTail_sc : m₀ * (∑ i ∈ Ico (m k - ⌊τ * (m k : ℝ)⌋₊) (m k),
              condEntropy F_m (fun w => p w / m₀)
                (fun w => error a b (rounded β α (β ^ (l k) * x w)) i)
                (fun w (t : Fin i) => error a b (rounded β α (β ^ (l k) * x w)) t.val)) =
            ∑ i ∈ Ico (m k - ⌊τ * (m k : ℝ)⌋₊) (m k),
              condEntropy F_m p (fun w => error a b (y w) (l k + i))
                (fun w (t : Fin i) => error a b (y w) (l k + t.val)) := by
            rw [mul_sum]
            refine sum_congr rfl fun i _ => ?_
            unfold condEntropy
            rw [mul_sum]
            have he1 : (fun w => error a b (rounded β α (β ^ (l k) * x w)) i) =
                (fun w => error a b (y w) (l k + i)) := funext fun w => hreb_e w i
            have he2 : (fun w (t : Fin i) => error a b (rounded β α (β ^ (l k) * x w)) t.val) =
                (fun w (t : Fin i) => error a b (y w) (l k + t.val)) := funext fun w => funext fun t => hreb_e w t.val
            rw [he1, he2]
            refine sum_congr rfl fun v _ => by rw [← entropy_scale, hscale_q]
          have hCost_eq : (∑ w ∈ F_m, p w * orbitCost β G (fun j : Fin (m k) => env w ⟨l k + j.val, by omega⟩) (β ^ (l k) * x w)) =
              ∑ w ∈ F_m, p w * orbitCost β G
                (fun j : Fin (m k) => if hlt : l k + j.val < n then env w ⟨l k + j.val, hlt⟩ else false) (β ^ (l k) * x w) :=
            sum_congr rfl fun w _ => by
              congr 1; unfold orbitCost
              exact sum_congr rfl fun j _ => by dsimp only; rw [dif_pos (by omega)]
          rw [hLHS_sc, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add] at hmul
          rw [hsc, hCost_eq, hsc, mul_left_comm m₀ c_H, hsc, mul_left_comm m₀ c_k, mul_add, hsc, mul_one,
            mul_left_comm m₀ (2 * ν), hsc, hTail_sc] at hmul
          have hExc_sc : m₀ * (B * ((∑ j : Fin J_len, (Ls j : ℝ) * ∑ w ∈ F_m, (p w / m₀) *
              (macroMaxExceptionCard a b n K B F p y (env w) (d₀ / 4) δ (Ls j) (l k) (m k) w : ℝ)) / (J_len : ℝ))) =
            B * ((∑ j : Fin J_len, (Ls j : ℝ) * ∑ w ∈ F_m, p w *
              (macroMaxExceptionCard a b n K B F p y (env w) (d₀ / 4) δ (Ls j) (l k) (m k) w : ℝ)) / (J_len : ℝ)) := by
            rw [mul_left_comm m₀ B, ← mul_div_assoc, mul_sum]
            congr 2
            refine sum_congr rfl fun j _ => by rw [mul_left_comm m₀ (Ls j : ℝ), hsc]
          rw [hExc_sc] at hmul
          exact hmul
      -- Sum `hfib_h0` over `h₀ ∈ F.image hist_k`!
      have hsum_h0 := sum_le_sum fun h₀ (_ : h₀ ∈ F.image hist_k) => hfib_h0 h₀
      rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
        sum_add_distrib, sum_add_distrib, sum_add_distrib,
        ← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul] at hsum_h0
      have hfib_sum (g_w : Ω → ℝ) :
          (∑ h₀ ∈ F.image hist_k, ∑ w ∈ F.filter (fun w => hist_k w = h₀), p w * g_w w) =
            ∑ w ∈ F, p w * g_w w :=
        sum_fiberwise_of_maps_to (fun w hw => mem_image_of_mem hist_k hw) _
      have hm0_sum : (∑ h₀ ∈ F.image hist_k, ∑ w ∈ F.filter (fun w => hist_k w = h₀), p w) = 1 := by
        rw [sum_fiberwise_of_maps_to (fun w hw => mem_image_of_mem hist_k hw), hp₁]
      have hExc_sum :
          (∑ h₀ ∈ F.image hist_k, (∑ j : Fin J_len, (Ls j : ℝ) * ∑ w ∈ F.filter (fun w => hist_k w = h₀), p w *
            (macroMaxExceptionCard a b n K B F p y (env w) (d₀ / 4) δ (Ls j) (l k) (m k) w : ℝ)) / (J_len : ℝ)) =
          (∑ j : Fin J_len, (Ls j : ℝ) * ∑ w ∈ F, p w *
            (macroMaxExceptionCard a b n K B F p y (env w) (d₀ / 4) δ (Ls j) (l k) (m k) w : ℝ)) / (J_len : ℝ) := by
        rw [← sum_div, sum_comm]
        congr 1
        refine sum_congr rfl fun j _ => by rw [← mul_sum, hfib_sum]
      have hTail_sum :
          (∑ h₀ ∈ F.image hist_k, ∑ i ∈ Ico (m k - ⌊τ * (m k : ℝ)⌋₊) (m k),
            condEntropy (F.filter (fun w => hist_k w = h₀)) p (fun w => error a b (y w) (l k + i))
              (fun w (t : Fin i) => error a b (y w) (l k + t.val))) =
          ∑ i ∈ Ico (l k + (m k - ⌊τ * (m k : ℝ)⌋₊)) (l k + m k), f i := by
        rw [sum_comm, ← sum_window_translate f (l k)]
        refine sum_congr rfl fun i _ => ?_
        have hfib_i :
            (∑ x ∈ F.image hist_k,
              condEntropy (F.filter (fun w => hist_k w = x)) p (fun w => error a b (y w) (l k + i))
                (fun w (t : Fin i) => error a b (y w) (l k + t.val))) =
            condEntropy F p (fun w => error a b (y w) (l k + i))
              (fun w => (hist_k w, fun t : Fin i => error a b (y w) (l k + t.val))) := by
          rw [← condEntropy_fibers F p (fun w => error a b (y w) (l k + i)) hist_k
            (fun w (t : Fin i) => error a b (y w) (l k + t.val))]
          refine sum_congr (by ext x; simp only [mem_image]) fun x _ => ?_
          exact congrArg (fun S => condEntropy S p _ _) (by ext w; simp only [mem_filter])
        rw [hfib_i]
        -- `(hist_k w, e[l k .. l k + i))` carries the exact same info as `(y w 0, errorHistory (l k + i))`!
        have hsame_past :
            condEntropy F p (fun w => error a b (y w) (l k + i))
              (fun w => (hist_k w, fun t : Fin i => error a b (y w) (l k + t.val))) =
            orbitStepCondEntropy a b F p y (l k + i) := by
          unfold orbitStepCondEntropy
          have hj1 := entropy_joint F p (fun w => error a b (y w) (l k + i))
            (fun w => (hist_k w, fun t : Fin i => error a b (y w) (l k + t.val))) hp
          have hj2 := entropy_joint F p (fun w => error a b (y w) (l k + i))
            (fun w => (y w 0, errorHistory a b (y w) (l k + i))) hp
          have hiff (w₁ w₂ : Ω) :
              (hist_k w₁, fun t : Fin i => error a b (y w₁) (l k + t.val)) =
              (hist_k w₂, fun t : Fin i => error a b (y w₂) (l k + t.val)) ↔
              (y w₁ 0, errorHistory a b (y w₁) (l k + i)) =
              (y w₂ 0, errorHistory a b (y w₂) (l k + i)) := by
            simp only [hist_k, errorHistory, Prod.mk.injEq, funext_iff]
            constructor
            · rintro ⟨⟨hy0, hpre⟩, hsuf⟩
              refine ⟨hy0, fun t => ?_⟩
              by_cases ht : t.val < l k
              · exact hpre ⟨t.val, ht⟩
              · have := hsuf ⟨t.val - l k, by have := t.isLt; omega⟩
                have hidx : l k + (t.val - l k) = t.val := by omega
                rwa [hidx] at this
            · rintro ⟨hy0, hall⟩
              exact ⟨⟨hy0, fun t => hall ⟨t.val, by have := t.isLt; omega⟩⟩,
                fun t => hall ⟨l k + t.val, by have := t.isLt; omega⟩⟩
          have hs1 := entropy_eq_of_same_information F p _ _ hp fun w₁ _ w₂ _ => hiff w₁ w₂
          have hs2 := entropy_eq_of_same_information F p
            (fun w => ((hist_k w, fun t : Fin i => error a b (y w) (l k + t.val)), error a b (y w) (l k + i)))
            (fun w => ((y w 0, errorHistory a b (y w) (l k + i)), error a b (y w) (l k + i)))
            hp fun w₁ _ w₂ _ => by simp only [Prod.mk.injEq, hiff w₁ w₂]
          linarith only [hj1, hj2, hs1, hs2]
        exact hsame_past
      rw [hfib_sum, hfib_sum, hfib_sum, hfib_sum, hm0_sum, hfib_sum, hExc_sum, hTail_sum] at hsum_h0
      simpa only [one_mul] using hsum_h0
    -- Step 3: Sum `hmacro_k` over all dyadic macro-windows `k ∈ J`!
    have hsum_J := sum_le_sum fun k hk => hmacro_k k hk
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
      sum_add_distrib, sum_add_distrib, sum_add_distrib,
      ← mul_sum, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one,
      ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul] at hsum_J
    -- Evaluate / bound each of the 8 summed terms across `k ∈ J`!
    have hCost_J :
        (∑ k ∈ J, ∑ w ∈ F, p w * orbitCost β G
          (fun j : Fin (m k) => if hlt : l k + j.val < n then env w ⟨l k + j.val, hlt⟩ else false)
          (β ^ (l k) * x w)) = Cost_tot := by
      rw [sum_comm]
      refine sum_congr rfl fun w _ => ?_
      rw [← mul_sum]
      congr 1
      unfold orbitCost
      have hterm_k (k : ℤ) (hk : k ∈ J) :
          (∑ j : Fin (m k), G (if hlt : l k + j.val < n then env w ⟨l k + j.val, hlt⟩ else false) (β ^ j.val * (β ^ (l k) * x w))) =
          ∑ j ∈ range (m k), if h : l k + j < n then G (env w ⟨l k + j, h⟩) (β ^ (l k + j) * x w) else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine sum_congr rfl fun j _ => ?_
        have hlt : l k + j.val < n := by have := hJ_le k hk; omega
        rw [dif_pos hlt, dif_pos hlt]
        congr 1; rw [pow_add]; ring
      rw [sum_congr rfl hterm_k, sum_dyadic_windows n u
        (fun i => if h : i < n then G (env w ⟨i, h⟩) (β ^ i * x w) else 0),
        ← Fin.sum_univ_eq_sum_range]
      exact sum_congr rfl fun j _ => by rw [dif_pos j.isLt]
    have hLoss_J :
        (∑ k ∈ J, ∑ w ∈ F, p w * ∑ i ∈ Ico (l k) (l k + m k),
          (selfInfo a b F p y i w - truncSelfInfo a b n K B F p y i w)) ≤ ε * K_n := by
      rw [sum_comm]
      have hrew_w (w : Ω) :
          (∑ k ∈ J, p w * ∑ i ∈ Ico (l k) (l k + m k),
            (selfInfo a b F p y i w - truncSelfInfo a b n K B F p y i w)) =
          ∑ i ∈ range n, p w * (selfInfo a b F p y i w - truncSelfInfo a b n K B F p y i w) := by
        rw [← mul_sum, ← mul_sum]
        congr 1
        have ht (k : ℤ) : (∑ i ∈ Ico (l k) (l k + m k),
            (selfInfo a b F p y i w - truncSelfInfo a b n K B F p y i w)) =
            ∑ j ∈ range (m k), (selfInfo a b F p y (l k + j) w - truncSelfInfo a b n K B F p y (l k + j) w) := by
          rw [sum_Ico_eq_sum_range, add_tsub_cancel_left]
        simp_rw [ht]
        exact sum_dyadic_windows n u (fun i => selfInfo a b F p y i w - truncSelfInfo a b n K B F p y i w)
      simp_rw [hrew_w]
      rw [sum_comm]
      exact hEq39 n α hα F p x hp hp₁
    have hHstar_J :
        (∑ k ∈ J, ∑ w ∈ F, p w * ∑ i ∈ Ico (l k) (l k + m k), truncSelfInfo a b n K B F p y i w) ≤
          C_Hstar * K_n := by
      rw [sum_comm]
      have hrew_w (w : Ω) :
          (∑ k ∈ J, p w * ∑ i ∈ Ico (l k) (l k + m k), truncSelfInfo a b n K B F p y i w) =
          p w * ∑ i ∈ range n, truncSelfInfo a b n K B F p y i w := by
        rw [← mul_sum]
        congr 1
        have ht (k : ℤ) : (∑ i ∈ Ico (l k) (l k + m k), truncSelfInfo a b n K B F p y i w) =
            ∑ j ∈ range (m k), truncSelfInfo a b n K B F p y (l k + j) w := by
          rw [sum_Ico_eq_sum_range, add_tsub_cancel_left]
        simp_rw [ht]
        exact sum_dyadic_windows n u (fun i => truncSelfInfo a b n K B F p y i w)
      simp_rw [hrew_w]
      unfold K_n meanDistSqCost
      rw [mul_sum]
      refine sum_le_sum fun w hw => ?_
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (hp w hw)
      have hsum_tr : (∑ i ∈ range n, truncSelfInfo a b n K B F p y i w) ≤
          B * (((range n).filter (fun i => candidateWidth a b (y w) n i ≤ K)).card : ℝ) := by
        calc
          _ ≤ ∑ i ∈ range n, if candidateWidth a b (y w) n i ≤ K then B else 0 := by
            refine sum_le_sum fun i _ => ?_
            by_cases hcw : candidateWidth a b (y w) n i ≤ K
            · rw [if_pos hcw]; exact truncSelfInfo_le_bound a b n K hB F p y i w
            · rw [if_neg hcw, truncSelfInfo_eq_zero_of_not_candidate a b n K B F p y (lt_of_not_ge hcw)]
          _ = B * (((range n).filter (fun i => candidateWidth a b (y w) n i ≤ K)).card : ℝ) := by
            rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      have hcand : (((range n).filter (fun i => candidateWidth a b (y w) n i ≤ K)).card : ℝ) ≤
          2 * ((K : ℝ) + 1) * ((eventCount a b (y w) 0 n : ℝ) + 1) := by
        exact_mod_cast candidate_card_le hc (y w) n K
      have hev := eventCount_le_distSqSum_add_one (b := b) ha₀ hα n (x := x w)
      have hev1 : (eventCount a b (y w) 0 n : ℝ) + 1 ≤ C_k0 * (distSqSum β n (x w) + 1) := by
        dsimp only [C_k0]; nlinarith only [hev, distSqSum_nonneg β n (x w)]
      calc
        _ ≤ B * (2 * ((K : ℝ) + 1) * ((eventCount a b (y w) 0 n : ℝ) + 1)) :=
          hsum_tr.trans (mul_le_mul_of_nonneg_left hcand hB)
        _ ≤ B * (2 * ((K : ℝ) + 1) * (C_k0 * (distSqSum β n (x w) + 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hev1 (by positivity)) hB
        _ = C_Hstar * (distSqSum β n (x w) + 1) := by dsimp only [C_Hstar]; ring
    have hEv_J : (∑ k ∈ J, ∑ w ∈ F, p w * (eventCount a b (y w) (l k) (m k) : ℝ)) ≤ C_k0 * K_n := by
      rw [sum_comm]
      have hrew_w (w : Ω) :
          (∑ k ∈ J, p w * (eventCount a b (y w) (l k) (m k) : ℝ)) =
          p w * (eventCount a b (y w) 0 n : ℝ) := by
        rw [← mul_sum]
        congr 1
        simp only [eventCount, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Nat.zero_add]
        exact sum_dyadic_windows n u (fun j => if error a b (y w) j ≠ 0 then (1 : ℝ) else 0)
      simp_rw [hrew_w]
      unfold K_n meanDistSqCost
      rw [mul_sum]
      refine sum_le_sum fun w hw => ?_
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (hp w hw)
      have hev := eventCount_le_distSqSum_add_one (b := b) ha₀ hα n (x := x w)
      dsimp only [C_k0]; nlinarith only [hev, distSqSum_nonneg β n (x w)]
    have hBdry_J :
        (∑ k ∈ J, ∑ w ∈ F, p w * (boundaryCount β α (ν ^ 2)⁻¹ (β ^ (l k) * x w) (m k) : ℝ)) ≤
          2 * g_bdry α := by
      have h2T : (∑ k ∈ J, ∑ w ∈ F, p w * (boundaryCount β α (ν ^ 2)⁻¹ (β ^ (l k) * x w) (m k) : ℝ)) ≤
          2 * ∑ w ∈ F, p w * (boundaryCount β α (ν ^ 2)⁻¹ (x w) n : ℝ) := by
        rw [sum_comm, mul_sum]
        refine sum_le_sum fun w hw => ?_
        rw [← mul_sum, mul_left_comm]
        refine mul_le_mul_of_nonneg_left ?_ (hp w hw)
        have hres_reb (j : ℕ) (k : ℤ) :
            residual β α (β ^ (l k) * x w) j = residual β α (x w) (l k + j) := by
          unfold residual rounded; rw [show β ^ j * (β ^ (l k) * x w) = β ^ (l k + j) * x w by rw [pow_add]; ring]
        simp only [boundaryCount, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, hres_reb]
        exact sum_dyadic_closed_windows_le n u
          (fun j => if nearBoundary α (ν ^ 2)⁻¹ (residual β α (x w) j) then (1 : ℝ) else 0)
          fun _ _ => by split_ifs <;> norm_num
      exact h2T.trans (mul_le_mul_of_nonneg_left (hg_dom α hα) (by norm_num))
    have hExc_J :
        (∑ k ∈ J, (∑ j : Fin J_len, (Ls j : ℝ) * ∑ w ∈ F, p w *
          (macroMaxExceptionCard a b n K B F p y (env w) (d₀ / 4) δ (Ls j) (l k) (m k) w : ℝ)) / (J_len : ℝ)) ≤
        (∑ j : Fin J_len, (Ls j : ℝ) * excFn j α) / (J_len : ℝ) := by
      rw [← sum_div]
      refine div_le_div_of_nonneg_right ?_ hJposR.le
      rw [sum_comm]
      refine sum_le_sum fun j _ => ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [sum_comm]
      refine sum_le_sum fun w hw => ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (hp w hw)
      rw [← Nat.cast_sum]
      exact_mod_cast sum_macroMaxExceptionCard_le a b n K B F p y (env w) (d₀ / 4) δ
        (hLmin.trans_le (hLs_lo j)) w J l m hJ_disj_int
    have hTail_J :
        (∑ k ∈ J, ∑ i ∈ Ico (l k + (m k - ⌊τ * (m k : ℝ)⌋₊)) (l k + m k), f i) ≤
          (Real.logb 2 (1 + 2 * τ) + τ) * C_H * K_n := by
      have hlogb_nn : 0 ≤ Real.logb 2 (1 + 2 * τ) + τ :=
        add_nonneg (Real.logb_nonneg (by norm_num) (by linarith only [hτ])) hτ.le
      have hch := hCH n hα F p x hp hp₁
      exact htail_u.trans ((mul_le_mul_of_nonneg_left hch hlogb_nn).trans_eq (by ring))
    have hCard_J : (J.card : ℝ) ≤ (3 / Real.log 2) * logN := by
      have hcJ := card_dyadicPhaseLabels_le n hu
      have h1 : Real.log ((n : ℝ) + 1) ≤ logN :=
        Real.log_le_log (by positivity) (by linarith only [Nat.cast_nonneg (α := ℝ) n])
      have h2 := div_le_div_of_nonneg_right h1 hlog2.le
      change (J.card : ℝ) ≤ Real.log ((n : ℝ) + 1) / Real.log 2 + 2 at hcJ
      rw [show (3 / Real.log 2) * logN = 3 * (logN / Real.log 2) by ring]
      linarith only [hcJ, h2, hOne_le]
    -- Assemble all 8 terms for fixed `α`!
    have hc1 := mul_le_mul_of_nonneg_left hHstar_J hcH_nn
    have hc2 : c_k * ((∑ k ∈ J, ∑ w ∈ F, p w * (eventCount a b (y w) (l k) (m k) : ℝ)) + (J.card : ℝ)) ≤
        c_k * (C_k0 * K_n) + c_k * ((3 / Real.log 2) * logN) := by
      have h1 := mul_le_mul_of_nonneg_left (add_le_add hEv_J hCard_J) hck_nn
      linarith only [h1]
    have hc3 := mul_le_mul_of_nonneg_left hBdry_J (by positivity : 0 ≤ 2 * ν)
    have hc4 := mul_le_mul_of_nonneg_left hExc_J hB
    have hc5 := mul_le_mul_of_nonneg_right hCard_J hCwin_nn
    have hc6 : Real.log ((Finset.Icc (0 : ℤ) ⌊β + 1⌋).card : ℝ) + Real.log 2 ≤ (C_y0 / Real.log 2) * logN := by
      have h1 : Real.log ((Finset.Icc (0 : ℤ) ⌊β + 1⌋).card : ℝ) + Real.log 2 ≤ C_y0 := le_max_left _ _
      have h2 : C_y0 ≤ C_y0 * (logN / Real.log 2) := by
        have h3 := mul_le_mul_of_nonneg_left hOne_le (le_max_right _ 0 : 0 ≤ C_y0)
        rwa [mul_one] at h3
      have h3 : C_y0 * (logN / Real.log 2) = (C_y0 / Real.log 2) * logN := by ring
      linarith only [h1, h2, h3]
    dsimp only [LHS_val, RHS_fn]
    rw [hCost_J] at hsum_J
    linarith only [h50, hsplit_all, hsum_J, hLoss_J, hc1, hc2, hc3, hc4, hc5, hTail_J, hc6]
  -- Step 4: Take `alphaAvg` of `hpt_alpha` (LHS is constant in `α`!) and apply Eq (42) ONCE per `j`!
  have hint_const (c : ℝ) : IntegrableOn (fun _ : ℝ => c) alphaInterval volume :=
    integrableOn_const (by rw [volume_alphaInterval]; exact ENNReal.ofReal_ne_top)
  have hint_exc (j : Fin J_len) : IntegrableOn (excFn j) alphaInterval volume :=
    (hEq42 j n F p x env hp hp₁).1
  have hint_exc_avg : IntegrableOn (fun α => B * ((∑ j : Fin J_len, (Ls j : ℝ) * excFn j α) / (J_len : ℝ)))
      alphaInterval volume := by
    have hsum : IntegrableOn (fun α => ∑ j : Fin J_len, (Ls j : ℝ) * excFn j α) alphaInterval volume :=
      integrable_finsetSum univ fun j _ => (hint_exc j).const_mul (Ls j : ℝ)
    exact (hsum.div_const (J_len : ℝ)).const_mul B
  have hint_RHS : IntegrableOn RHS_fn alphaInterval volume :=
    ((((((hint_const _).add (hint_const _)).add (hg_int.const_mul (4 * ν))).add hint_exc_avg).add
      (hint_const _)).add (hint_const _))
  have havg_main : LHS_val ≤ alphaAvg RHS_fn := by
    rw [← alphaAvg_const LHS_val]
    exact alphaAvg_mono (hint_const LHS_val) hint_RHS hpt_alpha
  have havg_RHS : alphaAvg RHS_fn =
      Cost_tot +
      (ε + c_H * C_Hstar + c_k * C_k0 + (Real.logb 2 (1 + 2 * τ) + τ) * C_H) * K_n +
      4 * ν * alphaAvg g_bdry +
      B * ((∑ j : Fin J_len, (Ls j : ℝ) * alphaAvg (excFn j)) / (J_len : ℝ)) +
      D_n +
      (C_y0 / Real.log 2 + (3 / Real.log 2) * (c_k + C_win)) * logN := by
    let c₁ : ℝ := Cost_tot +
      (ε + c_H * C_Hstar + c_k * C_k0 + (Real.logb 2 (1 + 2 * τ) + τ) * C_H) * K_n
    let c₂ : ℝ := (C_y0 / Real.log 2 + (3 / Real.log 2) * (c_k + C_win)) * logN
    let f₁ (α : ℝ) : ℝ := 4 * ν * g_bdry α
    let f₂ (α : ℝ) : ℝ := B * ((∑ j : Fin J_len, (Ls j : ℝ) * excFn j α) / (J_len : ℝ))
    have hf₁ : IntegrableOn f₁ alphaInterval volume := hg_int.const_mul (4 * ν)
    have hf₂ : IntegrableOn f₂ alphaInterval volume := hint_exc_avg
    have hrew : RHS_fn = fun α => ((((c₁ + f₁ α) + f₂ α) + D_n) + c₂) := rfl
    rw [hrew,
      alphaAvg_add (f := fun α => (((c₁ + f₁ α) + f₂ α) + D_n)) (g := fun _ => c₂)
        ((((hint_const c₁).add hf₁).add hf₂).add (hint_const D_n)) (hint_const c₂),
      alphaAvg_add (f := fun α => ((c₁ + f₁ α) + f₂ α)) (g := fun _ => D_n)
        (((hint_const c₁).add hf₁).add hf₂) (hint_const D_n),
      alphaAvg_add (f := fun α => (c₁ + f₁ α)) (g := f₂) ((hint_const c₁).add hf₁) hf₂,
      alphaAvg_add (f := fun _ => c₁) (g := f₁) (hint_const c₁) hf₁,
      alphaAvg_const, alphaAvg_const, alphaAvg_const]
    have hf₁_avg : alphaAvg f₁ = 4 * ν * alphaAvg g_bdry := alphaAvg_const_mul (4 * ν) g_bdry
    have hf₂_avg : alphaAvg f₂ = B * ((∑ j : Fin J_len, (Ls j : ℝ) * alphaAvg (excFn j)) / (J_len : ℝ)) := by
      dsimp only [f₂]
      rw [alphaAvg_const_mul B]
      congr 1
      simp_rw [div_eq_inv_mul]
      rw [alphaAvg_const_mul, alphaAvg_sum univ _ fun j _ => (hint_exc j).const_mul (Ls j : ℝ)]
      congr 1
      exact sum_congr rfl fun j _ => alphaAvg_const_mul (Ls j : ℝ) (excFn j)
    rw [hf₁_avg, hf₂_avg]
  have havg_bdry : 4 * ν * alphaAvg g_bdry ≤ (384 / ν) * K_n := by
    have h1 := mul_le_mul_of_nonneg_left hg_avg (by positivity : 0 ≤ 4 * ν)
    have h2 : 4 * ν * (96 * (ν ^ 2)⁻¹ * K_n) = (384 / ν) * K_n := by
      field_simp [(show (0 : ℝ) < ν by linarith only [hν]).ne']; ring
    linarith only [h1, h2]
  have havg_exc :
      B * ((∑ j : Fin J_len, (Ls j : ℝ) * alphaAvg (excFn j)) / (J_len : ℝ)) ≤
        B * (η' * K_n + C_d * (D_n + 1) + C_log * logN) := by
    refine mul_le_mul_of_nonneg_left ?_ hB
    have hsum := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin J_len))) =>
      (hEq42 j n F p x env hp hp₁).2
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    exact (div_le_div_of_nonneg_right hsum hJposR.le).trans_eq (mul_div_cancel_left₀ _ hJposR.ne')
  have hDn_nn : 0 ≤ D_n :=
    finiteKL_nonneg_of_nonneg univ
      (fun w _ => outputMass_nonneg F p env hp w)
      (fun w _ => bernoulliProductMass_pos hp₀ hp₀1 n w)
      ((sum_outputMass F p env univ (fun _ _ => mem_univ _)).trans hp₁)
      (sum_bernoulliProductMass p₀ n)
  have hlogN_nn : 0 ≤ logN := hlog2.le.trans hlogN_ge
  have hBcd_1 : B * C_d ≤ (B * C_d / Real.log 2) * logN := by
    have := mul_le_mul_of_nonneg_left hOne_le (mul_nonneg hB hCd.le)
    rw [mul_one] at this
    exact this.trans_eq (by ring)
  let C_fix : ℝ :=
    max (1 + B * C_d)
      ((C_y0 + B * C_d) / Real.log 2 + (3 / Real.log 2) * (c_k + C_win) + B * C_log)
  have hCfix1 : (1 + B * C_d) * D_n ≤ C_fix * D_n :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hDn_nn
  have hCfix2 : ((C_y0 + B * C_d) / Real.log 2 + (3 / Real.log 2) * (c_k + C_win) + B * C_log) * logN ≤
      C_fix * logN :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hlogN_nn
  rw [havg_RHS] at havg_main
  change LHS_val ≤ Cost_tot +
    (ε + c_H * C_Hstar + c_k * C_k0 + 384 / ν + B * η' + (Real.logb 2 (1 + 2 * τ) + τ) * C_H) * K_n +
    C_fix * (D_n + logN)
  have hring : (C_y0 / Real.log 2 + (3 / Real.log 2) * (c_k + C_win)) * logN +
      (B * C_d / Real.log 2) * logN + B * C_log * logN =
      ((C_y0 + B * C_d) / Real.log 2 + (3 / Real.log 2) * (c_k + C_win) + B * C_log) * logN := by ring
  linarith only [havg_main, havg_bdry, havg_exc, hBcd_1, hCfix1, hCfix2, hring]

/-! ### Part 5: Audit §4.3 parameter selection, Equation (47), and `TwoPotentialClaim` -/

/-- Helper: existence of large `ν ≥ 4` controlling all `ν`/`ζ` error terms simultaneously. -/
private theorem exists_large_nu_section14 {β τ target A₁ A₂ A₃ A₄ : ℝ}
    (hβ : 1 < β) (_hτ : 0 < τ) (htarget : 0 < target) :
    ∃ ν : ℝ, 4 ≤ ν ∧
      (ν ^ 2)⁻¹ ≤ 1 / 12 ∧ (ν ^ 2)⁻¹ < (1 - β⁻¹) / 3 ∧
      384 / ν ≤ target ∧
      A₁ * (Real.exp (-ν / 2) / τ) ≤ target ∧
      (A₂ + A₃ * ν ^ 3) * (Real.exp (-ν / 2) / τ) ≤ target ∧
      A₄ * (Real.exp (-ν) / Real.exp (-ν / 2)) ≤ target := by
  have tscale : Tendsto (fun t : ℝ => t / 2) atTop atTop :=
    tendsto_atTop.2 fun r => (eventually_ge_atTop (2 * r)).mono fun t ht => by linarith
  have tζ : Tendsto (fun ν : ℝ => Real.exp (-ν / 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_zero, one_mul, neg_div] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp tscale
  have tν3 : Tendsto (fun ν : ℝ => (ν / 2) ^ 3 * Real.exp (-ν / 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_div] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp tscale
  have tinv : Tendsto (fun ν : ℝ => 384 / ν) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 384
  have tη : Tendsto (fun ν : ℝ => (ν ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
  have t1 : Tendsto (fun ν : ℝ => A₁ * (Real.exp (-ν / 2) / τ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tζ.const_mul (A₁ / τ)).congr fun ν => by ring
  have t2 : Tendsto (fun ν : ℝ => (A₂ + A₃ * ν ^ 3) * (Real.exp (-ν / 2) / τ)) atTop (𝓝 0) := by
    have h := (tζ.const_mul (A₂ / τ)).add (tν3.const_mul (8 * A₃ / τ))
    rw [mul_zero, mul_zero, zero_add] at h
    exact h.congr fun ν => by ring
  have t3 : Tendsto (fun ν : ℝ => A₄ * (Real.exp (-ν) / Real.exp (-ν / 2))) atTop (𝓝 0) := by
    have h := tζ.const_mul A₄
    rw [mul_zero] at h
    refine h.congr fun ν => ?_
    rw [← Real.exp_sub]; congr 2; ring
  have hgap : 0 < (1 - β⁻¹) / 3 := by linarith [inv_lt_one_of_one_lt₀ hβ]
  have hev : ∀ᶠ ν : ℝ in atTop,
      4 ≤ ν ∧ (ν ^ 2)⁻¹ < (1 : ℝ) / 12 ∧ (ν ^ 2)⁻¹ < (1 - β⁻¹) / 3 ∧
      384 / ν < target ∧
      A₁ * (Real.exp (-ν / 2) / τ) < target ∧
      (A₂ + A₃ * ν ^ 3) * (Real.exp (-ν / 2) / τ) < target ∧
      A₄ * (Real.exp (-ν) / Real.exp (-ν / 2)) < target := by
    filter_upwards [eventually_ge_atTop (4 : ℝ),
      tη.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 12)),
      tη.eventually (gt_mem_nhds hgap),
      tinv.eventually (gt_mem_nhds htarget),
      t1.eventually (gt_mem_nhds htarget),
      t2.eventually (gt_mem_nhds htarget),
      t3.eventually (gt_mem_nhds htarget)] with ν h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨ν, hν⟩ := hev.exists
  exact ⟨ν, hν.1, hν.2.1.le, hν.2.2.1, hν.2.2.2.1.le, hν.2.2.2.2.1.le, hν.2.2.2.2.2.1.le, hν.2.2.2.2.2.2.le⟩

/-- Helper: existence of large `L_min ≥ max 1 L₀` controlling all `1 / L_min`, `log(L_min + 2) / L_min`,
and `exp(-c_sup * L_min)` terms simultaneously. -/
private theorem exists_large_Lmin_section14 {c_sup target gap R₀_R A₁ A₂ A₃ A₄ : ℝ}
    (hcsup : 0 < c_sup) (htarget : 0 < target) (hgap : 0 < gap) (L₀ : ℕ) :
    ∃ L_min : ℕ, max 1 L₀ ≤ L_min ∧
      R₀_R ≤ gap * (L_min : ℝ) ∧
      Real.exp (-c_sup * (L_min : ℝ)) * A₁ ≤ target ∧
      A₂ / (L_min : ℝ) ≤ target ∧
      (A₃ + Real.log ((L_min : ℝ) + 2)) / (L_min : ℝ) * A₄ ≤ target := by
  have tnat : Tendsto (fun L : ℕ => (L : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have texp : Tendsto (fun L : ℕ => Real.exp (-c_sup * (L : ℝ)) * A₁) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => c_sup * t) atTop atTop :=
      Tendsto.const_mul_atTop hcsup tendsto_id
    have h2 : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) := by
      simpa only [pow_zero, one_mul] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
    have h3 := ((h2.comp h1).comp tnat).mul_const A₁
    rw [zero_mul] at h3
    exact h3.congr fun L => by dsimp only [Function.comp_def, id_eq]; ring_nf
  have tinv2 : Tendsto (fun L : ℕ => A₂ / (L : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tnat).const_mul A₂
  have tlog : Tendsto (fun L : ℕ => (A₃ + Real.log ((L : ℝ) + 2)) / (L : ℝ) * A₄) atTop (𝓝 0) := by
    have hlog_div : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
      simpa only [pow_one, one_mul, add_zero] using
        Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hshift : Tendsto (fun L : ℕ => (L : ℝ) + 2) atTop atTop :=
      tnat.atTop_add tendsto_const_nhds
    have h1 : Tendsto (fun L : ℕ => Real.log ((L : ℝ) + 2) / ((L : ℝ) + 2)) atTop (𝓝 0) :=
      hlog_div.comp hshift
    have hratio : Tendsto (fun L : ℕ => ((L : ℝ) + 2) / (L : ℝ)) atTop (𝓝 1) := by
      have h2 := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tnat).const_mul (2 : ℝ)
      rw [mul_zero] at h2
      have h3 := tendsto_const_nhds (x := (1 : ℝ)).add h2
      rw [add_zero] at h3
      refine h3.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun L hL => ?_)
      have hLpos : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [Function.comp_def]
      field_simp [hLpos]
    have hlogL : Tendsto (fun L : ℕ => Real.log ((L : ℝ) + 2) / (L : ℝ)) atTop (𝓝 0) := by
      have h := h1.mul hratio
      rw [zero_mul] at h
      refine h.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun L hL => ?_)
      have h2pos : ((L : ℝ) + 2) ≠ 0 := by positivity
      field_simp [h2pos]
    have hA3 : Tendsto (fun L : ℕ => A₃ / (L : ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tnat).const_mul A₃
    have hsum := (hA3.add hlogL).mul_const A₄
    rw [add_zero, zero_mul] at hsum
    exact hsum.congr fun L => by rw [add_div]
  have hlin : ∀ᶠ L : ℕ in atTop, R₀_R ≤ gap * (L : ℝ) := by
    have h := (Tendsto.const_mul_atTop hgap tnat).eventually (eventually_ge_atTop R₀_R)
    exact h
  have hev : ∀ᶠ L : ℕ in atTop,
      max 1 L₀ ≤ L ∧ R₀_R ≤ gap * (L : ℝ) ∧
      Real.exp (-c_sup * (L : ℝ)) * A₁ < target ∧
      A₂ / (L : ℝ) < target ∧
      (A₃ + Real.log ((L : ℝ) + 2)) / (L : ℝ) * A₄ < target := by
    filter_upwards [eventually_ge_atTop (max 1 L₀), hlin,
      texp.eventually (gt_mem_nhds htarget),
      tinv2.eventually (gt_mem_nhds htarget),
      tlog.eventually (gt_mem_nhds htarget)] with L h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨L_min, hL⟩ := hev.exists
  exact ⟨L_min, hL.1, hL.2.1, hL.2.2.1.le, hL.2.2.2.1.le, hL.2.2.2.2.le⟩

/-- **Equation (47) (two-potential entropy estimate for arbitrary finite joint laws)**:
Assuming only `External.SchlickeweiSubspaceTheorem`, any pair of potentials `G false, G true`
satisfying `TwoPotentialGrowth ((b : ℝ) / a) θ G` (without assuming `SinglePotentialGrowth`
for `G true`!) satisfies the uniform conditional cell entropy bound (47). -/
theorem twoPotential_floor_condEntropy_le
    (subspace : External.SchlickeweiSubspaceTheorem)
    {a b : ℕ} (ha : 1 < a) (hab : a < b) (hc : a.Coprime b)
    {d₀ θ p₀ : ℝ} (hd₀ : 0 < d₀) (hd₀θ : d₀ < θ) (hθ : θ < 1)
    (hp₀ : 0 < p₀) (hp₀d : p₀ < d₀ / 8)
    {G : Bool → ℝ → ℝ} (hG : ∀ b', Potential (G b'))
    (growth : TwoPotentialGrowth ((b : ℝ) / a) θ G)
    {σ : ℝ} (hσ : 0 < σ) :
    let β := (b : ℝ) / a
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) {Ω : Type*} (F : Finset Ω) (p x : Ω → ℝ) (env : Ω → Fin n → Bool),
        (∀ w ∈ F, x w ∈ Set.Icc 1 β) →
        (∀ w ∈ F, 0 ≤ p w) → (∑ w ∈ F, p w = 1) →
        entropy F p (fun w => (⌊β ^ n * x w⌋, env w)) - entropy F p env ≤
          (1 + σ) * (∑ w ∈ F, p w * orbitCost β G (env w) (x w)) +
            C * (envLawKL F p env p₀ + Real.log ((n : ℝ) + 2)) := by
  dsimp only
  have ha₀ : 0 < a := zero_lt_one.trans ha
  let β := (b : ℝ) / a
  have haR : (0 : ℝ) < a := by exact_mod_cast ha₀
  have hβ : 1 < β := (one_lt_div haR).mpr (by exact_mod_cast hab)
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  have hβ_inv_lt1 : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  have hd₀_lt1 : d₀ < 1 := hd₀θ.trans hθ
  have hp₀d4 : p₀ < d₀ / 4 := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Common regularity constants and common quadratic lower bound `c_quad > 0` for `G false, G true`.
  obtain ⟨L₀_lip, K₀_lip, hL₀, hK₀⟩ := potential_lipschitz (hG false)
  obtain ⟨L₁_lip, K₁_lip, hL₁, hK₁⟩ := potential_lipschitz (hG true)
  let L_lip : ℝ≥0 := max L₀_lip L₁_lip
  let K_lip : ℝ≥0 := max K₀_lip K₁_lip
  have hL_lip : ∀ b', LipschitzWith L_lip (G b') := by
    rintro (_ | _)
    · exact hL₀.weaken (le_max_left _ _)
    · exact hL₁.weaken (le_max_right _ _)
  have hK_lip : ∀ b', LipschitzWith K_lip (deriv (G b')) := by
    rintro (_ | _)
    · exact hK₀.weaken (le_max_left _ _)
    · exact hK₁.weaken (le_max_right _ _)
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := potential_bddAbove (hG false)
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := potential_bddAbove (hG true)
  let G_max : ℝ := max M₀ M₁
  have hGmax : 0 ≤ G_max := hM₀_nn.trans (le_max_left _ _)
  have hG_le : ∀ b' u, G b' u ≤ G_max := by
    rintro (_ | _) u
    · exact (hM₀ u).trans (le_max_left _ _)
    · exact (hM₁ u).trans (le_max_right _ _)
  obtain ⟨C_G, hCG, hdiff⟩ := exists_potential_diff_bound hG
  obtain ⟨c₀, hc₀, hq₀⟩ := (hG false).quadratic
  obtain ⟨c₁, hc₁, hq₁⟩ := (hG true).quadratic
  let c_quad : ℝ := min c₀ c₁
  have hcquad : 0 < c_quad := lt_min hc₀ hc₁
  have hquad_all (b' : Bool) (u : ℝ) : c_quad * distanceToInteger u ^ 2 ≤ G b' u := by
    cases b'
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (hq₀ u)
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (hq₁ u)
  -- Fixed system constants.
  let C_ext : ℝ := ((2 / 3 : ℝ) * (a + b) / ((b : ℝ) - a)) + (2 / 3 : ℝ) / (1 - β⁻¹)
  let C_res : ℝ := (2 / 3 : ℝ) * (a + b) / ((b : ℝ) - a)
  have hCres_nn : 0 ≤ C_res := div_nonneg (by positivity) (sub_pos.mpr (by exact_mod_cast hab : (a : ℝ) < b)).le
  let C_k0 : ℝ := 8 * ((a : ℝ) + b) ^ 2 + 2
  have hCk0 : 0 < C_k0 := by positivity
  let d₁ : ℝ := (d₀ + θ) / 2
  have hd₁_gap : 0 < d₁ - d₀ := by dsimp [d₁]; linarith
  let C_star : ℝ := C_G / (θ - d₁) ^ 2
  have hCstar : 0 ≤ C_star := by positivity
  obtain ⟨C_H, hCH_pos, hCH⟩ := sum_orbitStepCondEntropy_le_distSqCost subspace ha hab hc
  obtain ⟨C_d, hCd, hEq42_all⟩ := expected_exceptionFamily_le ha hab hc hp₀ hp₀d4 (by linarith)
  -- Target error budget `E_target := σ * c_quad`, divided into 12 slices (`bud := E_target / 12`).
  let E_target : ℝ := σ * c_quad
  have hEtarget : 0 < E_target := mul_pos hσ hcquad
  let bud : ℝ := E_target / 12
  have hbud : 0 < bud := by positivity
  -- Step 1 (Audit §4.3): Choose `τ ∈ (0, 1 / 4)`.
  let τ : ℝ := min (1 / 8) (bud / ((2 / Real.log 2 + 1) * C_H))
  have hτ : 0 < τ := lt_min (by norm_num) (by positivity)
  have hτ' : τ < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have hB_tau : (Real.logb 2 (1 + 2 * τ) + τ) * C_H ≤ bud := by
    have hlog1 : Real.logb 2 (1 + 2 * τ) ≤ 2 * τ / Real.log 2 := by
      unfold Real.logb
      exact div_le_div_of_nonneg_right ((Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)) hlog2.le
    have hτ_le : τ ≤ bud / ((2 / Real.log 2 + 1) * C_H) := min_le_right _ _
    have h1 : τ * ((2 / Real.log 2 + 1) * C_H) ≤ bud :=
      (le_div_iff₀ (by positivity)).mp hτ_le
    calc
      (Real.logb 2 (1 + 2 * τ) + τ) * C_H
          ≤ (2 * τ / Real.log 2 + τ) * C_H := mul_le_mul_of_nonneg_right (add_le_add hlog1 le_rfl) hCH_pos.le
      _ = τ * ((2 / Real.log 2 + 1) * C_H) := by ring
      _ ≤ bud := h1
  -- Step 2: Choose `ε > 0`.
  let ε : ℝ := bud / (1 + C_k0)
  have hε : 0 < ε := by positivity
  have hB_eps : ε + ε * C_k0 ≤ bud := by
    have : ε + ε * C_k0 = ε * (1 + C_k0) := by ring
    rw [this]; dsimp only [ε]; field_simp [(show (0 : ℝ) < 1 + C_k0 by positivity).ne']; exact le_rfl
  -- Step 3: Get `K, B > 0` from Eq (39) and `D_cand ≥ 0` from Eq (54).
  obtain ⟨K, B, hB_pos, hEq39⟩ := truncSelfInfo_loss_le_of_alpha subspace ha hab hc hε
  obtain ⟨D_cand, hDcand, hTerm1⟩ := offset_complete_term1_sum_le subspace ha hab hc hε
  let C_Hstar : ℝ := 2 * ((K : ℝ) + 1) * B * C_k0
  have hCHstar_nn : 0 ≤ C_Hstar := by positivity
  -- Step 4: Choose `R₀ ≥ 1` so `K_lip * β⁻¹ ^ R₀ * C_res * C_k0 ≤ bud`.
  have hR0_ex : ∃ R₀ : ℕ, 1 ≤ R₀ ∧ (K_lip : ℝ) * β⁻¹ ^ R₀ * C_res * C_k0 ≤ bud := by
    have ht : Tendsto (fun R : ℕ => (K_lip : ℝ) * β⁻¹ ^ R * C_res * C_k0) atTop (𝓝 0) := by
      have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hβ_pos.le) hβ_inv_lt1
      have hmul := ((hpow.const_mul (K_lip : ℝ)).mul_const C_res).mul_const C_k0
      simpa only [mul_zero, zero_mul] using hmul
    obtain ⟨R₀, hR₀⟩ := ((eventually_ge_atTop (1 : ℕ)).and (ht.eventually (gt_mem_nhds hbud))).exists
    exact ⟨R₀, hR₀.1, hR₀.2.le⟩
  obtain ⟨R₀, _, hB_R0⟩ := hR0_ex
  -- Step 5: Choose `δ > 0` and `η' > 0`, and get `(C_log, L₀)` from Eq (42).
  let δ : ℝ := bud / ((2 * (R₀ : ℝ) / d₀ + 1) * C_k0)
  have hδ : 0 < δ := by positivity
  have hB_delta : (2 * δ * (R₀ : ℝ) / d₀) * C_k0 ≤ bud := by
    have hle : (2 * δ * (R₀ : ℝ) / d₀) * C_k0 ≤ δ * ((2 * (R₀ : ℝ) / d₀ + 1) * C_k0) := by
      have h1 : 2 * (R₀ : ℝ) / d₀ ≤ 2 * (R₀ : ℝ) / d₀ + 1 := by linarith only []
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hCk0.le) hδ.le
      have hrew : (2 * δ * (R₀ : ℝ) / d₀) * C_k0 = δ * (2 * (R₀ : ℝ) / d₀ * C_k0) := by ring
      linarith only [h2, hrew]
    have heq : δ * ((2 * (R₀ : ℝ) / d₀ + 1) * C_k0) = bud := by
      dsimp only [δ]; field_simp [(show (0 : ℝ) < (2 * (R₀ : ℝ) / d₀ + 1) * C_k0 by positivity).ne']
    linarith only [hle, heq]
  let η' : ℝ := bud / B
  have hη' : 0 < η' := by positivity
  have hB_eta' : B * η' ≤ bud := by dsimp only [η']; field_simp [hB_pos.ne']; exact le_rfl
  obtain ⟨C_log, L₀, hClog, _, hEq42⟩ := hEq42_all K hB_pos.le hδ hη'
  -- Step 6: Choose `ν ≥ 4` large, `ζ := Real.exp (-ν / 2)`.
  obtain ⟨ν, hν4, hη_12, hgap, hB_nu_bdry, hB_nu_ov, hB_nu_pair, hB_nu_exp⟩ :=
    exists_large_nu_section14 (β := β) (τ := τ) (target := bud)
      (A₁ := (12 * (R₀ : ℝ) / d₀) * C_Hstar)
      (A₂ := (D_cand + (K_lip : ℝ) * C_ext ^ 2 / 2 + G_max * (R₀ : ℝ) ^ 2) * C_k0)
      (A₃ := 8 * C_ext ^ 2 * C_k0)
      (A₄ := 8 * C_k0) hβ hτ hbud
  have hν : 1 ≤ ν := by linarith only [hν4]
  let ζ : ℝ := Real.exp (-ν / 2)
  have hζ : 0 < ζ := Real.exp_pos _
  have hζ₁ : ζ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hν4])
  -- Step 7: Choose `ρ > 0` and `J_len ≥ 1`.
  let ρ : ℝ := (bud / 3) * ζ / C_k0
  have hρ : 0 < ρ := by positivity
  have hB_rho : (ρ / ζ) * C_k0 ≤ bud / 3 := by
    dsimp only [ρ]; field_simp [hζ.ne', hCk0.ne']; exact le_rfl
  let J_len : ℕ := max 1 (Nat.ceil (C_star * C_k0 / ((bud / 3) * ζ)) + 1)
  have hJ_pos : 0 < J_len := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hB_J : (C_star / (J_len : ℝ) / ζ) * C_k0 ≤ bud / 3 := by
    have h1 : C_star * C_k0 / ((bud / 3) * ζ) ≤ (J_len : ℝ) := by
      have h2 : (Nat.ceil (C_star * C_k0 / ((bud / 3) * ζ)) : ℝ) ≤ (J_len : ℝ) := by
        exact_mod_cast (Nat.le_succ _).trans (le_max_right 1 _)
      exact (Nat.le_ceil _).trans h2
    have hJposR : (0 : ℝ) < (J_len : ℝ) := Nat.cast_pos.mpr hJ_pos
    have h3 : C_star * C_k0 ≤ (J_len : ℝ) * ((bud / 3) * ζ) :=
      (div_le_iff₀ (by positivity)).mp h1
    rw [div_div, div_mul_eq_mul_div, div_le_iff₀ (mul_pos hJposR hζ)]
    linarith only [h3]
  -- Step 8: Choose `L_min ≥ max 1 L₀` large enough for Lemma (C) and all `L_min` terms.
  let c_sup : ℝ := binaryKL p₀ (d₀ / 4)
  have hcsup : 0 < c_sup := binaryKL_pos hp₀ hp₀d4 (by linarith only [hd₀_lt1])
  obtain ⟨L_min, hLmin_ge, hR0L, hB_L_exp, hB_L_inv, hB_L_cell⟩ :=
    exists_large_Lmin_section14 (c_sup := c_sup) (target := bud / 3) (gap := d₁ - d₀)
      (R₀_R := (R₀ : ℝ))
      (A₁ := C_Hstar)
      (A₂ := ((K_lip : ℝ) * (R₀ : ℝ) * C_res + C_G * (R₀ : ℝ) / ζ) * C_k0)
      (A₃ := (L_lip : ℝ) / (β - 1) + Real.log 3)
      (A₄ := C_k0 / ζ) hcsup (by positivity) hd₁_gap L₀
  have hLmin_pos : 0 < L_min := lt_of_lt_of_le zero_lt_one ((le_max_left 1 L₀).trans hLmin_ge)
  have hLmin_L0 : L₀ ≤ L_min := (le_max_right 1 L₀).trans hLmin_ge
  -- Step 9: Obtain `Ls : Fin J_len → ℕ` from Audit Lemma (C)!
  obtain ⟨Ls, hLs_lo, hLemmaC⟩ := exists_windowLengths_avg_le hβ_pos hd₀θ hG hCG hdiff growth
    hρ hJ_pos R₀ L_min hLmin_pos hR0L
  let L_max : ℕ := (univ : Finset (Fin J_len)).sup Ls
  have hLs_hi : ∀ j : Fin J_len, Ls j ≤ L_max := fun j => Finset.le_sup (f := Ls) (mem_univ j)
  -- Verify `E_err ≤ E_target`!
  let c_H : ℝ :=
    Real.exp (-binaryKL p₀ (d₀ / 4) * (L_min : ℝ)) + (12 * (R₀ : ℝ) / d₀) * (ζ / τ)
  let c_k : ℝ :=
    ε +
    (D_cand + ((K_lip : ℝ) + 16 * ν ^ 3) * C_ext ^ 2 / 2 + G_max * (R₀ : ℝ) ^ 2) * (ζ / τ) +
    (K_lip : ℝ) * (β⁻¹ ^ R₀ + (R₀ : ℝ) / (L_min : ℝ)) * C_res +
    (2 * δ * (R₀ : ℝ) / d₀) +
    (8 * Real.exp (-ν) +
      ((L_lip : ℝ) / (β - 1) + Real.log 3 + Real.log ((L_min : ℝ) + 2)) / (L_min : ℝ) +
      (ρ + C_star / (J_len : ℝ) + C_G * (R₀ : ℝ) / (L_min : ℝ))) / ζ
  let C_win : ℝ :=
    (L_lip : ℝ) * ((2 / 3 : ℝ) / (1 - β⁻¹)) +
    (2 * Real.log ((errorAlphabet (a + b)).card : ℝ) + B) * (L_max : ℝ)
  let E_err : ℝ :=
    ε + c_H * C_Hstar + c_k * C_k0 + 384 / ν + B * η' +
      (Real.logb 2 (1 + 2 * τ) + τ) * C_H
  have hE_err_le : E_err ≤ E_target := by
    have hLminR : (0 : ℝ) < (L_min : ℝ) := Nat.cast_pos.mpr hLmin_pos
    have hsplit_pair :
        (D_cand + ((K_lip : ℝ) + 16 * ν ^ 3) * C_ext ^ 2 / 2 + G_max * (R₀ : ℝ) ^ 2) * (ζ / τ) * C_k0 =
        ((D_cand + (K_lip : ℝ) * C_ext ^ 2 / 2 + G_max * (R₀ : ℝ) ^ 2) * C_k0 +
          (8 * C_ext ^ 2 * C_k0) * ν ^ 3) * (Real.exp (-ν / 2) / τ) := by
      dsimp only [ζ]; ring
    have hsplit_ov : (12 * (R₀ : ℝ) / d₀) * (ζ / τ) * C_Hstar =
        ((12 * (R₀ : ℝ) / d₀) * C_Hstar) * (Real.exp (-ν / 2) / τ) := by
      dsimp only [ζ]; ring
    have hsplit_exp : (8 * Real.exp (-ν) / ζ) * C_k0 =
        (8 * C_k0) * (Real.exp (-ν) / Real.exp (-ν / 2)) := by
      dsimp only [ζ]; ring
    have hsplit_inv :
        (K_lip : ℝ) * ((R₀ : ℝ) / (L_min : ℝ)) * C_res * C_k0 +
          ((C_G * (R₀ : ℝ) / (L_min : ℝ)) / ζ) * C_k0 =
        (((K_lip : ℝ) * (R₀ : ℝ) * C_res + C_G * (R₀ : ℝ) / ζ) * C_k0) / (L_min : ℝ) := by
      field_simp [hLminR.ne', hζ.ne']
    have hsplit_cell :
        (((L_lip : ℝ) / (β - 1) + Real.log 3 + Real.log ((L_min : ℝ) + 2)) / (L_min : ℝ) / ζ) * C_k0 =
        (((L_lip : ℝ) / (β - 1) + Real.log 3) + Real.log ((L_min : ℝ) + 2)) / (L_min : ℝ) * (C_k0 / ζ) := by
      ring
    have hE_expand : E_err =
        (ε + ε * C_k0) +
        (Real.exp (-c_sup * (L_min : ℝ)) * C_Hstar) +
        ((12 * (R₀ : ℝ) / d₀) * (ζ / τ) * C_Hstar) +
        ((D_cand + ((K_lip : ℝ) + 16 * ν ^ 3) * C_ext ^ 2 / 2 + G_max * (R₀ : ℝ) ^ 2) * (ζ / τ) * C_k0) +
        ((K_lip : ℝ) * β⁻¹ ^ R₀ * C_res * C_k0) +
        ((K_lip : ℝ) * ((R₀ : ℝ) / (L_min : ℝ)) * C_res * C_k0 + ((C_G * (R₀ : ℝ) / (L_min : ℝ)) / ζ) * C_k0) +
        ((2 * δ * (R₀ : ℝ) / d₀) * C_k0) +
        ((8 * Real.exp (-ν) / ζ) * C_k0) +
        ((((L_lip : ℝ) / (β - 1) + Real.log 3 + Real.log ((L_min : ℝ) + 2)) / (L_min : ℝ) / ζ) * C_k0) +
        ((ρ / ζ) * C_k0) +
        ((C_star / (J_len : ℝ) / ζ) * C_k0) +
        (384 / ν) + (B * η') + ((Real.logb 2 (1 + 2 * τ) + τ) * C_H) := by
      dsimp only [E_err, c_H, c_k, c_sup]; ring
    rw [hE_expand, hsplit_ov, hsplit_pair, hsplit_inv, hsplit_exp, hsplit_cell]
    have h12 : 11 * bud ≤ E_target := by dsimp only [bud]; linarith only [hEtarget]
    linarith only [hB_eps, hB_L_exp, hB_nu_ov, hB_nu_pair, hB_R0, hB_L_inv, hB_delta,
      hB_nu_exp, hB_L_cell, hB_rho, hB_J, hB_nu_bdry, hB_eta', hB_tau, h12, hbud]
  -- Final constant `C := C_fix + E_target / log 2` (independent of `n` and the distribution!).
  let C_y0 : ℝ := max (Real.log ((Finset.Icc (0 : ℤ) ⌊β + 1⌋).card : ℝ) + Real.log 2) 0
  let C_fix : ℝ :=
    max (1 + B * C_d)
      ((C_y0 + B * C_d) / Real.log 2 + (3 / Real.log 2) * (c_k + C_win) + B * C_log)
  let C_final : ℝ := max C_fix 0 + E_target / Real.log 2
  refine ⟨C_final, by positivity, fun n {Ω} F p x env hx hp hp₁ => ?_⟩
  have hglob := global_twoPotential_fixed_params_le (R₀ := R₀) (K := K) (J_len := J_len)
    (L_min := L_min) (L_max := L_max) ha hab hc hJ_pos hLmin_pos hG hL_lip hK_lip hGmax hG_le hCG
    hd₀ hd₀_lt1 hp₀ hp₀d4 hε hδ hη' hν hζ hζ₁ hτ hτ' hB_pos.le hρ.le hCstar hDcand hCd hClog hCH_pos
    hη_12 hgap Ls hLs_lo hLs_hi hLemmaC (fun hm => hTerm1 hm)
    (fun n' α' hα' F' p' x' hp' hp₁' => hEq39 n' α' hα' F' p' x' hp' hp₁')
    (fun j n' F' p' x' env' hp' hp₁' => hEq42 (hLmin_L0.trans (hLs_lo j)) n' F' p' x' env' hp' hp₁')
    (fun n' {α'} hα' F' p' x' hp' hp₁' => hCH n' hα' F' p' x' hp' hp₁')
    n F p x env hp hp₁ hx
  -- Bound `meanDistSqCost β n F p x ≤ E[orbitCost] / c_quad + 1` via `hquad_all`!
  have hKn_le : meanDistSqCost β n F p x ≤
      (∑ w ∈ F, p w * orbitCost β G (env w) (x w)) / c_quad + 1 := by
    unfold meanDistSqCost
    have hpt (w : Ω) (hw : w ∈ F) :
        p w * (distSqSum β n (x w) + 1) ≤ p w * (orbitCost β G (env w) (x w) / c_quad + 1) := by
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (hp w hw)
      rw [le_div_iff₀ hcquad, mul_comm]
      unfold distSqSum orbitCost
      rw [mul_sum, ← Fin.sum_univ_eq_sum_range]
      exact sum_le_sum fun j _ => hquad_all (env w j) (β ^ j.val * x w)
    calc
      ∑ w ∈ F, p w * (distSqSum β n (x w) + 1)
          ≤ ∑ w ∈ F, p w * (orbitCost β G (env w) (x w) / c_quad + 1) := sum_le_sum hpt
      _ = (∑ w ∈ F, p w * orbitCost β G (env w) (x w)) / c_quad + 1 := by
        simp only [mul_add, mul_one, sum_add_distrib, hp₁, ← mul_div_assoc, ← sum_div]
  have hKn_nn : 0 ≤ meanDistSqCost β n F p x := meanDistSqCost_nonneg β n F p x hp
  have hEK : E_err * meanDistSqCost β n F p x ≤
      σ * (∑ w ∈ F, p w * orbitCost β G (env w) (x w)) + E_target := by
    have h1 := mul_le_mul_of_nonneg_right hE_err_le hKn_nn
    have h2 := mul_le_mul_of_nonneg_left hKn_le hEtarget.le
    have h3 : E_target * ((∑ w ∈ F, p w * orbitCost β G (env w) (x w)) / c_quad + 1) =
        σ * (∑ w ∈ F, p w * orbitCost β G (env w) (x w)) + E_target := by
      dsimp only [E_target]; field_simp [hcquad.ne']
    linarith only [h1, h2, h3]
  have hlogN_ge : Real.log 2 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) n])
  have hEt_log : E_target ≤ (E_target / Real.log 2) * Real.log ((n : ℝ) + 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left hlogN_ge hEtarget.le
  have hDn_nn : 0 ≤ envLawKL F p env p₀ :=
    finiteKL_nonneg_of_nonneg univ
      (fun w _ => outputMass_nonneg F p env hp w)
      (fun w _ => bernoulliProductMass_pos hp₀ (by linarith only [hp₀d4, hd₀_lt1]) n w)
      ((sum_outputMass F p env univ (fun _ _ => mem_univ _)).trans hp₁)
      (sum_bernoulliProductMass p₀ n)
  have hCfix_le : C_fix * (envLawKL F p env p₀ + Real.log ((n : ℝ) + 2)) +
      (E_target / Real.log 2) * Real.log ((n : ℝ) + 2) ≤
      C_final * (envLawKL F p env p₀ + Real.log ((n : ℝ) + 2)) := by
    have h1 : C_fix * (envLawKL F p env p₀ + Real.log ((n : ℝ) + 2)) ≤
        max C_fix 0 * (envLawKL F p env p₀ + Real.log ((n : ℝ) + 2)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg hDn_nn (hlog2.le.trans hlogN_ge))
    have h2 : 0 ≤ (E_target / Real.log 2) * envLawKL F p env p₀ := by positivity
    dsimp only [C_final]
    linarith only [h1, h2]
  change (entropy F p fun w => (⌊β ^ n * x w⌋, env w)) - entropy F p env ≤
      ∑ w ∈ F, p w * orbitCost β G (env w) (x w) + E_err * meanDistSqCost β n F p x +
        C_fix * (envLawKL F p env p₀ + Real.log ((n : ℝ) + 2)) at hglob
  linarith only [hglob, hEK, hEt_log, hCfix_le]

end
end RationalSelfSimilarMeasures.RoundedOrbit

namespace RationalSelfSimilarMeasures

open Finset RoundedOrbit
open scoped Classical

noncomputable section

/-- Bridge between `PMF I` and `FiniteInformation.outputMass` on `univ : Finset I`. -/
private theorem pmf_sum_toReal_eq_one {α : Type*} {I : Finset α} (ν : PMF I) :
    ∑ z : I, (ν z).toReal = 1 := by
  have htsum : ∑' z : I, ν z = 1 := ν.tsum_coe
  rw [tsum_fintype] at htsum
  have hfin : ∀ z ∈ (univ : Finset I), ν z ≠ ⊤ := fun z _ => ν.apply_ne_top z
  rw [← ENNReal.toReal_sum hfin, htsum, ENNReal.toReal_one]

/-- **Main Theorem of Section 14 (`TwoPotentialClaim`, Equation (47))**:
Proves the full `TwoPotentialClaim` target from `Targets.lean`, depending ONLY on the
explicit external assumption `External.SchlickeweiSubspaceTheorem`. -/
theorem twoPotentialClaim_of_subspace
    (subspace : External.SchlickeweiSubspaceTheorem) :
    TwoPotentialClaim := by
  intro S d₀ θ p G hd₀ hd₀θ hθ hp₀ hp₀d hG growth σ hσ
  obtain ⟨C, hC_nn, hmain⟩ := twoPotential_floor_condEntropy_le subspace
    S.one_lt_a S.a_lt_b S.coprime hd₀ hd₀θ hθ hp₀ hp₀d hG growth hσ
  refine ⟨C, fun _ n I ν hx => ?_⟩
  let β := (S.b : ℝ) / S.a
  let p_wt (z : I) : ℝ := (ν z).toReal
  have hp_nn : ∀ z ∈ (univ : Finset I), 0 ≤ p_wt z := fun z _ => ENNReal.toReal_nonneg
  have hp_sum : ∑ z ∈ (univ : Finset I), p_wt z = 1 := pmf_sum_toReal_eq_one ν
  have hx' : ∀ z ∈ (univ : Finset I), z.1.1 ∈ Set.Icc 1 β := fun z _ => hx z.1 z.2
  have hres := hmain n (univ : Finset I) p_wt (fun z : I => z.1.1) (fun z : I => z.1.2) hx' hp_nn hp_sum
  -- Bridge `FiniteInformation.entropy` / `outputMass` / `bernoulliProductMass` to `Targets.lean`'s
  -- `FiniteLaw.entropy` / `FiniteLaw.mass` / `bernoulliWordMass`!
  have hent_eq {γ : Type} (f : I → γ) :
      FiniteInformation.entropy (univ : Finset I) p_wt f =
        open Classical in
        ∑ y ∈ Finset.univ.image f, Real.negMulLog (∑ i ∈ univ.filter (fun z => f z = y), p_wt i) := by
    unfold FiniteInformation.entropy massEntropy FiniteInformation.outputMass
    have hsum_img : open Classical in
        (∑ y ∈ Finset.univ.image f, ∑ i ∈ univ.filter (fun z => f z = y), p_wt i) = 1 := by
      rw [sum_fiberwise_of_maps_to (fun z _ => mem_image_of_mem f (mem_univ z)), hp_sum]
    refine sum_congr (by ext y; simp only [mem_image]) fun y _ => ?_
    have htot : (∑ x ∈ @Finset.image I γ (FiniteInformation.classicalEq γ) f univ,
        ∑ i ∈ univ.filter (fun z => f z = x), p_wt i) = 1 := by
      convert hsum_img using 1
    have heq_m : (∑ i ∈ @Finset.filter I (fun z => f z = y) (fun z => FiniteInformation.classicalEq γ (f z) y) univ, p_wt i) =
        open Classical in ∑ i ∈ univ.filter (fun z => f z = y), p_wt i :=
      sum_congr (by ext z; simp only [mem_filter]) fun _ _ => rfl
    rw [htot, heq_m]
    unfold Real.negMulLog
    by_cases hm : (open Classical in ∑ i ∈ univ.filter (fun z => f z = y), p_wt i) = 0
    · rw [hm]; simp
    · rw [one_div, Real.log_inv]; ring
  have hkl_eq :
      envLawKL (univ : Finset I) p_wt (fun z : I => z.1.2) p =
        open Classical in
        finiteKL Finset.univ
          (fun w => ∑ i ∈ univ.filter (fun z : I => z.1.2 = w), p_wt i)
          (fun w => ∏ j : Fin n, if w j then p else 1 - p) := by
    unfold envLawKL FiniteInformation.outputMass bernoulliProductMass
    congr 1
    funext w
    exact sum_congr (by ext z; simp only [mem_filter]) fun _ _ => rfl
  have h1 := hent_eq (fun z : I => (⌊((S.b : ℝ) / S.a) ^ n * z.1.1⌋, z.1.2))
  have h2 := hent_eq (fun z : I => z.1.2)
  rw [h1, h2, hkl_eq] at hres
  refine (le_of_eq ?_).trans (hres.trans_eq ?_)
  · rfl
  · congr 2
    congr 1
    congr 1
    funext w
    exact sum_congr (by ext z; simp only [mem_filter]) fun _ _ => rfl

end
end RationalSelfSimilarMeasures

