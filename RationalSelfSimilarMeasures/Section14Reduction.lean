import RationalSelfSimilarMeasures.Section13ExceptionBound
import RationalSelfSimilarMeasures.OrbitSuperposition
import RationalSelfSimilarMeasures.FiniteIndependentLaws
import RationalSelfSimilarMeasures.DyadicPhase

/-!
# Section 14 (Phase 2): Information Splitting, Data Processing, and Three-Term Decomposition

This module formalizes Equations (50)–(53) in [Reduction to three local terms](../PROOF.md#reduction-to-three-local-terms):

1. **Finite KL inequalities**:
   - `finiteKL_nonneg_of_nonneg`: nonnegativity of `finiteKL` for arbitrary nonnegative laws.
   - `finiteKL_pushforward_le`: exact fiber chain rule and deterministic data processing inequality.
   - `finiteKL_prod_right`: product invariance `D(q₁ × q₂ ‖ μ₁ × q₂) = D(q₁ ‖ μ₁)`.
   - `push_aggEnv_bernoulli`: `K_v π^N = π^L` for any injective partial selector `sel : Fin L → Option (Fin N)`.
2. **KL-penalized joint entropy `klPenalizedEntropy` and Equations (50)–(53)**:
   - `floor_condEntropy_le_eq50`: Equation (50).
   - `klPenalizedEntropy_split_two`: exact binary interval splitting (Equation (51)), dropping
     past environments from the conditioning.
   - `klPenalizedEntropy_le_entropy`: upper bound by `H(V)` via `D ≥ 0`.
   - `klPenalizedEntropy_product_eq_sum`: additivity over independent copies.
   - `klPenalizedEntropy_le_condEntropy_agg`: Equation (53), `H(V, Ω) + E[log π^N(Ω)] ≤ H(V | W)`.
3. **Three-term decomposition and self-information chain rule**:
   - `condEntropy_le_three_terms`: upper bound of `H(V | W)` by Term 1 `H(V | Y)`,
     Term 2 `∑_{¬ isBad w} P(W=w) H(Y | W=w)`, and Term 3 `E[1_{isBad} (-log P(V))]`.
   - `neg_log_subwindow_eq_sum_selfInfo`: exact chain rule equating `-log P(V | ℋ)` on a
     conditional product fiber to the sum of Section 13's `selfInfo` over active copy indices.
-/

open Finset
open scoped BigOperators Classical

namespace RationalSelfSimilarMeasures.RoundedOrbit

open FiniteInformation

noncomputable section

/-! ### Part 1: Finite KL nonnegativity, data processing, and Bernoulli aggregation -/

/-- Nonnegativity of `finiteKL` allowing zero masses in `q` (with `0 * log 0 = 0`). -/
theorem finiteKL_nonneg_of_nonneg {α : Type*} (I : Finset α) {q π : α → ℝ}
    (hq : ∀ a ∈ I, 0 ≤ q a) (hπ : ∀ a ∈ I, 0 < π a)
    (hq₁ : ∑ a ∈ I, q a = 1) (hπ₁ : ∑ a ∈ I, π a = 1) :
    0 ≤ finiteKL I q π := by
  calc
    (0 : ℝ) = ∑ a ∈ I, (q a - π a) := by rw [sum_sub_distrib, hq₁, hπ₁, sub_self]
    _ ≤ finiteKL I q π := by
      unfold finiteKL
      refine sum_le_sum fun a ha => ?_
      by_cases hqa : q a = 0
      · simp only [hqa, zero_mul, zero_sub]
        linarith [hπ a ha]
      · have hqpos : 0 < q a := lt_of_le_of_ne (hq a ha) (Ne.symm hqa)
        have h := Real.log_le_sub_one_of_pos (div_pos (hπ a ha) hqpos)
        rw [Real.log_div (hπ a ha).ne' hqpos.ne'] at h
        have hm := mul_le_mul_of_nonneg_left h hqpos.le
        have hc : q a * (π a / q a) = π a := by field_simp [hqpos.ne']
        simp only [mul_sub, hc, mul_one] at hm ⊢
        linarith

/-- Pushforward of a mass function along a deterministic map `f : A → B`. -/
def pushMass {A B : Type*} [Fintype A] (f : A → B) (q : A → ℝ) (b : B) : ℝ :=
  ∑ a ∈ univ.filter (fun a => f a = b), q a

theorem pushMass_nonneg {A B : Type*} [Fintype A] (f : A → B) {q : A → ℝ}
    (hq : ∀ a, 0 ≤ q a) (b : B) : 0 ≤ pushMass f q b :=
  sum_nonneg fun a _ => hq a

theorem sum_pushMass {A B : Type*} [Fintype A] [Fintype B] (f : A → B) (q : A → ℝ) :
    ∑ b : B, pushMass f q b = ∑ a : A, q a := by
  unfold pushMass
  exact sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) q

/-- Deterministic data processing inequality for finite KL divergence:
`D(f_* q ‖ f_* μ) ≤ D(q ‖ μ)`. -/
theorem finiteKL_pushforward_le {A B : Type*} [Fintype A] [Fintype B] (f : A → B)
    {q μ : A → ℝ} (hq : ∀ a, 0 ≤ q a) (hμ : ∀ a, 0 < μ a) :
    finiteKL (univ : Finset B) (pushMass f q) (pushMass f μ) ≤
      finiteKL (univ : Finset A) q μ := by
  unfold finiteKL
  rw [← sum_fiberwise_of_maps_to (t := (univ : Finset B)) (g := f) (fun _ _ => mem_univ _)]
  refine sum_le_sum fun b _ => ?_
  let F := univ.filter fun a : A => f a = b
  let Q := pushMass f q b
  let M := pushMass f μ b
  by_cases hQ : Q = 0
  · have hqa : ∀ a ∈ F, q a = 0 := fun a ha =>
      le_antisymm ((single_le_sum (fun x _ => hq x) ha).trans_eq hQ) (hq a)
    have hzero : ∑ a ∈ F, q a * (Real.log (q a) - Real.log (μ a)) = 0 :=
      sum_eq_zero fun a ha => by rw [hqa a ha, zero_mul]
    rw [hzero]
    change Q * (Real.log Q - Real.log M) ≤ 0
    rw [hQ, zero_mul]
  · have hQpos : 0 < Q := lt_of_le_of_ne (pushMass_nonneg f hq b) (Ne.symm hQ)
    have hFne : F.Nonempty := by
      by_contra hempty
      have hF0 : F = ∅ := not_nonempty_iff_eq_empty.mp hempty
      exact hQ (by simp [Q, pushMass, F, hF0])
    have hMpos : 0 < M := sum_pos (fun a _ => hμ a) hFne
    let q' (a : A) := q a / Q
    let μ' (a : A) := μ a / M
    have hq'1 : ∑ a ∈ F, q' a = 1 := by
      dsimp only [q']
      rw [← sum_div]
      exact div_self hQpos.ne'
    have hμ'1 : ∑ a ∈ F, μ' a = 1 := by
      dsimp only [μ']
      rw [← sum_div]
      exact div_self hMpos.ne'
    have hkl : 0 ≤ finiteKL F q' μ' :=
      finiteKL_nonneg_of_nonneg F (fun a _ => div_nonneg (hq a) hQpos.le)
        (fun a _ => div_pos (hμ a) hMpos) hq'1 hμ'1
    have hchain : ∑ a ∈ F, q a * (Real.log (q a) - Real.log (μ a)) =
        Q * (Real.log Q - Real.log M) + Q * finiteKL F q' μ' := by
      unfold finiteKL
      rw [mul_sum]
      have hterm (a : A) (_ : a ∈ F) :
          q a * (Real.log (q a) - Real.log (μ a)) =
            q a * (Real.log Q - Real.log M) + Q * (q' a * (Real.log (q' a) - Real.log (μ' a))) := by
        by_cases hqa : q a = 0
        · simp [q', hqa]
        · have hqapos : 0 < q a := lt_of_le_of_ne (hq a) (Ne.symm hqa)
          have h1 : Q * q' a = q a := mul_div_cancel₀ _ hQpos.ne'
          rw [← mul_assoc, h1]
          dsimp only [q', μ']
          rw [Real.log_div hqapos.ne' hQpos.ne', Real.log_div (hμ a).ne' hMpos.ne']
          ring
      rw [sum_congr rfl hterm, sum_add_distrib, ← sum_mul]
      rfl
    change Q * (Real.log Q - Real.log M) ≤ ∑ a ∈ F, q a * (Real.log (q a) - Real.log (μ a))
    rw [hchain]
    linarith [mul_nonneg hQpos.le hkl]

/-- Product invariance of KL when the second marginal matches the reference. -/
theorem finiteKL_prod_right {A B : Type*} [Fintype A] [Fintype B]
    {q₁ μ₁ : A → ℝ} {q₂ : B → ℝ}
    (hμ₁_pos : ∀ a, 0 < μ₁ a)
    (hq₂_pos : ∀ b, 0 < q₂ b) (hq₂_sum : ∑ b : B, q₂ b = 1) :
    finiteKL (univ : Finset (A × B)) (fun z => q₁ z.1 * q₂ z.2) (fun z => μ₁ z.1 * q₂ z.2) =
      finiteKL (univ : Finset A) q₁ μ₁ := by
  unfold finiteKL
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  by_cases hq₁ : q₁ a = 0
  · simp [hq₁]
  · have hterm (b : B) :
        q₁ a * q₂ b * (Real.log (q₁ a * q₂ b) - Real.log (μ₁ a * q₂ b)) =
          q₂ b * (q₁ a * (Real.log (q₁ a) - Real.log (μ₁ a))) := by
      rw [Real.log_mul hq₁ (hq₂_pos b).ne', Real.log_mul (hμ₁_pos a).ne' (hq₂_pos b).ne']
      ring
    rw [sum_congr rfl fun b _ => hterm b, ← sum_mul, hq₂_sum, one_mul]

/-- Single-bit Bernoulli weight. -/
def bernoulliBit (p₀ : ℝ) (b : Bool) : ℝ :=
  if b then p₀ else 1 - p₀

theorem bernoulliProductMass_eq_prod_bit (p₀ : ℝ) (n : ℕ) (ω : Fin n → Bool) :
    bernoulliProductMass p₀ n ω = ∏ j : Fin n, bernoulliBit p₀ (ω j) := rfl

/-- Deterministic environment aggregation map: at position `j : Fin L`, copy coordinate `idx`
from `ω` when `sel j = some idx`, and take independent supplement `r j` when `sel j = none`. -/
def aggEnv {N L : ℕ} (sel : Fin L → Option (Fin N))
    (ω : Fin N → Bool) (r : Fin L → Bool) : Fin L → Bool :=
  fun j =>
    match sel j with
    | some idx => ω idx
    | none => r j

/-- A partial selector `sel : Fin L → Option (Fin N)` is injective on selected sites if no
coordinate of `ω` is reused at two distinct output positions. -/
def SelectorInjective {N L : ℕ} (sel : Fin L → Option (Fin N)) : Prop :=
  ∀ j₁ j₂ idx, sel j₁ = some idx → sel j₂ = some idx → j₁ = j₂

/-- Summing a product of Bernoulli bit weights over all words matching a prescribed pattern on
a subset `S` equals the product of bit weights on `S`. -/
theorem sum_bernoulliProductMass_filter_eq {n : ℕ} (p₀ : ℝ) (S : Finset (Fin n))
    (target : Fin n → Bool) :
    (∑ ω ∈ univ.filter (fun ω : Fin n → Bool => ∀ i ∈ S, ω i = target i),
        bernoulliProductMass p₀ n ω) =
      ∏ i ∈ S, bernoulliBit p₀ (target i) := by
  let A : Fin n → Finset Bool := fun i => if i ∈ S then {target i} else univ
  have hfilt : (univ.filter fun ω : Fin n → Bool => ∀ i ∈ S, ω i = target i) =
      Fintype.piFinset A := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, A]
    constructor
    · intro h i
      split_ifs with hi
      · exact mem_singleton.mpr (h i hi)
      · exact mem_univ _
    · intro h i hi
      have := h i
      rw [if_pos hi, mem_singleton] at this
      exact this
  rw [hfilt]
  simp only [bernoulliProductMass_eq_prod_bit]
  rw [show (∑ ω ∈ Fintype.piFinset A, ∏ i : Fin n, bernoulliBit p₀ (ω i)) =
      ∏ i : Fin n, ∑ b ∈ A i, bernoulliBit p₀ b from
    (Finset.prod_univ_sum A (fun _ b => bernoulliBit p₀ b)).symm]
  have hcoord (i : Fin n) :
      (∑ b ∈ A i, bernoulliBit p₀ b) = if i ∈ S then bernoulliBit p₀ (target i) else 1 := by
    dsimp only [A]
    split_ifs
    · simp
    · simp [bernoulliBit]
  simp_rw [hcoord]
  rw [prod_ite, prod_const_one, mul_one]
  congr 1
  ext i
  simp

/-- Pushing the product reference `π^N × π^L` through `aggEnv sel` yields `π^L` whenever `sel`
is injective on selected sites (`K_v π^N = π^L`). -/
theorem push_aggEnv_bernoulli {N L : ℕ} (p₀ : ℝ) (sel : Fin L → Option (Fin N))
    (hsel : SelectorInjective sel) (w : Fin L → Bool) :
    pushMass (fun z : (Fin N → Bool) × (Fin L → Bool) => aggEnv sel z.1 z.2)
      (fun z => bernoulliProductMass p₀ N z.1 * bernoulliProductMass p₀ L z.2) w =
      bernoulliProductMass p₀ L w := by
  let S_sel : Finset (Fin L) := univ.filter fun j => (sel j).isSome
  let S_free : Finset (Fin L) := univ.filter fun j => sel j = none
  let S_used : Finset (Fin N) := univ.filter fun idx => ∃ j : Fin L, sel j = some idx
  let targetN : Fin N → Bool := fun idx =>
    if h : ∃ j : Fin L, sel j = some idx then w (Classical.choose h) else false
  have htargetN (j : Fin L) (idx : Fin N) (hj : sel j = some idx) :
      targetN idx = w j := by
    have hex : ∃ j' : Fin L, sel j' = some idx := ⟨j, hj⟩
    dsimp only [targetN]
    rw [dif_pos hex]
    have hch := Classical.choose_spec hex
    rw [hsel (Classical.choose hex) j idx hch hj]
  have hcond (ω : Fin N → Bool) (r : Fin L → Bool) :
      aggEnv sel ω r = w ↔
        (∀ idx ∈ S_used, ω idx = targetN idx) ∧ (∀ j ∈ S_free, r j = w j) := by
    constructor
    · intro h
      refine ⟨fun idx hidx => ?_, fun j hj => ?_⟩
      · obtain ⟨j, hj⟩ := (mem_filter.mp hidx).2
        have heval := congrFun h j
        dsimp only [aggEnv] at heval
        rw [hj] at heval
        rw [htargetN j idx hj]
        exact heval
      · have hjnone : sel j = none := (mem_filter.mp hj).2
        have heval := congrFun h j
        dsimp only [aggEnv] at heval
        rw [hjnone] at heval
        exact heval
    · rintro ⟨hω, hr⟩
      funext j
      dsimp only [aggEnv]
      cases hj : sel j with
      | none =>
        exact hr j (mem_filter.mpr ⟨mem_univ _, hj⟩)
      | some idx =>
        dsimp only
        have hidx : idx ∈ S_used := mem_filter.mpr ⟨mem_univ _, ⟨j, hj⟩⟩
        rw [hω idx hidx, htargetN j idx hj]
  unfold pushMass
  let Fω := univ.filter fun ω : Fin N → Bool => ∀ idx ∈ S_used, ω idx = targetN idx
  let Fr := univ.filter fun r : Fin L → Bool => ∀ j ∈ S_free, r j = w j
  have hprod : (univ.filter fun z : (Fin N → Bool) × (Fin L → Bool) => aggEnv sel z.1 z.2 = w) =
      Fω ×ˢ Fr := by
    ext ⟨ω, r⟩
    simp only [mem_filter, mem_univ, true_and, mem_product, Fω, Fr]
    exact hcond ω r
  trans (∑ z ∈ Fω ×ˢ Fr, bernoulliProductMass p₀ N z.1 * bernoulliProductMass p₀ L z.2)
  · exact sum_congr (by ext z; simp only [mem_filter, mem_univ, true_and, mem_product, Fω, Fr]; exact hcond z.1 z.2)
      fun _ _ => rfl
  rw [sum_product, ← sum_mul_sum,
    sum_bernoulliProductMass_filter_eq p₀ S_used targetN,
    sum_bernoulliProductMass_filter_eq p₀ S_free w]
  -- Reindex `∏ idx ∈ S_used, bernoulliBit p₀ (targetN idx)` to `∏ j ∈ S_sel, bernoulliBit p₀ (w j)`.
  have hbij : (∏ idx ∈ S_used, bernoulliBit p₀ (targetN idx)) =
      ∏ j ∈ S_sel, bernoulliBit p₀ (w j) := by
    symm
    refine Finset.prod_bij (fun j hj => (sel j).get (mem_filter.mp hj).2)
      (fun j hj => by
        rw [mem_filter]
        refine ⟨mem_univ _, j, ?_⟩
        exact (Option.some_get (mem_filter.mp hj).2).symm)
      (fun j₁ hj₁ j₂ hj₂ heq => by
        have h1 := (Option.some_get (mem_filter.mp hj₁).2).symm
        have h2 := (Option.some_get (mem_filter.mp hj₂).2).symm
        rw [heq] at h1
        exact hsel j₁ j₂ _ h1 h2)
      (fun idx hidx => by
        obtain ⟨j, hj⟩ := (mem_filter.mp hidx).2
        refine ⟨j, mem_filter.mpr ⟨mem_univ _, by simp [hj]⟩, ?_⟩
        simp [hj])
      (fun j hj => by
        have h1 := (Option.some_get (mem_filter.mp hj).2).symm
        rw [htargetN j _ h1])
  rw [hbij, ← prod_union]
  · rw [bernoulliProductMass_eq_prod_bit]
    congr 1
    ext j
    simp only [mem_union, mem_filter, mem_univ, true_and, S_sel, S_free]
    cases sel j <;> simp
  · rw [Finset.disjoint_left]
    intro j hj1 hj2
    have h1 := (mem_filter.mp hj1).2
    have h2 := (mem_filter.mp hj2).2
    simp [h2] at h1

/-! ### Part 2: KL-penalized entropy and Equations (50)–(53) -/

/-- KL-penalized joint entropy `H(V, E) + E[log π(E)]` for an unnormalized nonnegative weight `p`. -/
def klPenalizedEntropy {Ω α γ : Type*} (I : Finset Ω) (p : Ω → ℝ)
    (V : Ω → α) (E : Ω → γ) (π : γ → ℝ) : ℝ :=
  entropy I p (fun w => (V w, E w)) + ∑ w ∈ I, p w * Real.log (π (E w))

theorem klPenalizedEntropy_scale {Ω α γ : Type*} (I : Finset Ω) (p : Ω → ℝ)
    (V : Ω → α) (E : Ω → γ) (π : γ → ℝ) (c : ℝ) :
    klPenalizedEntropy I (fun w => c * p w) V E π =
      c * klPenalizedEntropy I p V E π := by
  unfold klPenalizedEntropy
  rw [entropy_scale, mul_add, mul_sum]
  congr 1
  exact sum_congr rfl fun w _ => by ring

theorem klPenalizedEntropy_eq_of_same_V {Ω α α' γ : Type*} (I : Finset Ω) (p : Ω → ℝ)
    (V : Ω → α) (V' : Ω → α') (E : Ω → γ) (π : γ → ℝ)
    (hp : ∀ w ∈ I, 0 ≤ p w)
    (hV : ∀ w ∈ I, ∀ z ∈ I, V w = V z ↔ V' w = V' z) :
    klPenalizedEntropy I p V E π = klPenalizedEntropy I p V' E π := by
  unfold klPenalizedEntropy
  congr 1
  exact entropy_eq_of_same_information I p (fun w => (V w, E w)) (fun w => (V' w, E w)) hp
    (fun w hw z hz => by simp [hV w hw z hz])

/-- Exact identity: for a normalized law `(I, p)`,
`H(E) + E[log π(E)] = -D(Law(E) ‖ π)`. -/
theorem entropy_add_expected_log_eq_neg_kl {Ω γ : Type*} [Fintype γ]
    (I : Finset Ω) (p : Ω → ℝ) (E : Ω → γ) (π : γ → ℝ)
    (hp : ∀ w ∈ I, 0 ≤ p w) (hp₁ : ∑ w ∈ I, p w = 1) :
    entropy I p E + (∑ w ∈ I, p w * Real.log (π (E w))) =
      -finiteKL (univ : Finset γ) (outputMass I p E) π := by
  have hsum_q : ∑ g : γ, outputMass I p E g = 1 :=
    (sum_outputMass I p E univ (fun _ _ => mem_univ _)).trans hp₁
  have hent : entropy I p E = ∑ g : γ, Real.negMulLog (outputMass I p E g) := by
    rw [entropy_eq_alphabet I p E univ (fun _ _ => mem_univ _),
      massEntropy_eq_sub univ (outputMass I p E) (fun g _ => outputMass_nonneg I p E hp g),
      hsum_q, Real.negMulLog_one, sub_zero]
  have hlog : (∑ w ∈ I, p w * Real.log (π (E w))) =
      ∑ g : γ, outputMass I p E g * Real.log (π g) := by
    rw [← sum_fiberwise_of_maps_to (t := (univ : Finset γ)) (g := E) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun g _ => ?_
    unfold outputMass
    rw [sum_mul]
    exact sum_congr rfl fun w hw => by rw [(mem_filter.mp hw).2]
  rw [hent, hlog]
  unfold finiteKL
  rw [← sum_add_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun g _ => ?_
  rw [Real.negMulLog]
  ring

/-- Exact identity connecting `klPenalizedEntropy` to the conditional KL fiber average:
`H(V, E) + E[log π(E)] = H(V) - ∑_v m_v D(Law(E | V=v) ‖ π)`. -/
theorem klPenalizedEntropy_eq_sub_fiberKL {Ω α γ : Type*} [Fintype γ]
    (I : Finset Ω) (p : Ω → ℝ) (V : Ω → α) (E : Ω → γ) (π : γ → ℝ)
    (hp : ∀ w ∈ I, 0 ≤ p w) :
    klPenalizedEntropy I p V E π =
      entropy I p V -
        ∑ v ∈ I.image V,
          let Fv := I.filter (fun w => V w = v)
          let mv := outputMass I p V v
          if mv = 0 then 0 else mv * finiteKL (univ : Finset γ) (fun g => outputMass Fv p E g / mv) π := by
  unfold klPenalizedEntropy
  rw [entropy_joint I p E V hp]
  have hlog : (∑ w ∈ I, p w * Real.log (π (E w))) =
      ∑ v ∈ I.image V, ∑ w ∈ I.filter (fun w => V w = v), p w * Real.log (π (E w)) :=
    (sum_fiberwise_of_maps_to (fun w hw => mem_image_of_mem V hw) _).symm
  rw [hlog, add_assoc]
  unfold condEntropy
  rw [← sum_add_distrib, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  let Fv := I.filter (fun w => V w = v)
  let mv := outputMass I p V v
  have hpv : ∀ w ∈ Fv, 0 ≤ p w := fun w hw => hp w (mem_filter.mp hw).1
  change entropy Fv p E + ∑ w ∈ Fv, p w * Real.log (π (E w)) =
    -(if mv = 0 then 0 else mv * finiteKL (univ : Finset γ) (fun g => outputMass Fv p E g / mv) π)
  by_cases hmv : mv = 0
  · rw [if_pos hmv, neg_zero]
    have hzero : ∀ w ∈ Fv, p w = 0 := fun w hw =>
      le_antisymm ((single_le_sum hpv hw).trans_eq hmv) (hpv w hw)
    have h1 : entropy Fv p E = 0 := by
      have hle := entropy_le_log_card Fv p E (Fv.image E) (fun w hw => mem_image_of_mem E hw) hpv
      have hsum0 : ∑ w ∈ Fv, p w = 0 := hmv
      rw [hsum0, zero_mul] at hle
      exact le_antisymm hle (entropy_nonneg Fv p E hpv)
    have h2 : ∑ w ∈ Fv, p w * Real.log (π (E w)) = 0 :=
      sum_eq_zero fun w hw => by rw [hzero w hw, zero_mul]
    linarith
  · rw [if_neg hmv]
    have hmv_pos : 0 < mv := lt_of_le_of_ne (outputMass_nonneg I p V hp v) (Ne.symm hmv)
    let qv (w : Ω) := p w / mv
    have hqv_nonneg : ∀ w ∈ Fv, 0 ≤ qv w := fun w hw => div_nonneg (hpv w hw) hmv_pos.le
    have hqv_sum : ∑ w ∈ Fv, qv w = 1 := by
      dsimp only [qv]; rw [← sum_div]; exact div_self hmv
    have hnorm := entropy_add_expected_log_eq_neg_kl Fv qv E π hqv_nonneg hqv_sum
    have hscale : (fun w => mv * qv w) = p := funext fun w => mul_div_cancel₀ _ hmv
    have hmass_eq : outputMass Fv qv E = fun g => outputMass Fv p E g / mv := by
      funext g; unfold outputMass qv; rw [← sum_div]
    rw [hmass_eq] at hnorm
    have hmul := congrArg (mv * ·) hnorm
    rw [mul_add, ← entropy_scale Fv qv E mv, mul_sum] at hmul
    have hmul_log : (∑ w ∈ Fv, mv * (qv w * Real.log (π (E w)))) =
        ∑ w ∈ Fv, p w * Real.log (π (E w)) := by
      refine sum_congr rfl fun w _ => ?_
      rw [← mul_assoc, congrFun hscale w]
    rw [hscale, hmul_log] at hmul
    linarith

/-- Equation (51) upper bound: `H(V, E) + E[log π(E)] ≤ H(V)` for any nonnegative `p`. -/
theorem klPenalizedEntropy_le_entropy {Ω α γ : Type*} [Fintype γ]
    (I : Finset Ω) (p : Ω → ℝ) (V : Ω → α) (E : Ω → γ) (π : γ → ℝ)
    (hp : ∀ w ∈ I, 0 ≤ p w) (hπ_pos : ∀ g, 0 < π g) (hπ₁ : ∑ g : γ, π g = 1) :
    klPenalizedEntropy I p V E π ≤ entropy I p V := by
  rw [klPenalizedEntropy_eq_sub_fiberKL I p V E π hp]
  suffices hnonneg : 0 ≤ ∑ v ∈ I.image V,
      let Fv := I.filter (fun w => V w = v)
      let mv := outputMass I p V v
      if mv = 0 then 0 else mv * finiteKL (univ : Finset γ) (fun g => outputMass Fv p E g / mv) π by
    linarith
  refine sum_nonneg fun v _ => ?_
  dsimp only
  split_ifs with hmv
  · exact le_rfl
  · have hmv_pos : 0 < outputMass I p V v := lt_of_le_of_ne (outputMass_nonneg I p V hp v) (Ne.symm hmv)
    refine mul_nonneg hmv_pos.le ?_
    refine finiteKL_nonneg_of_nonneg univ (fun g _ => div_nonneg
      (outputMass_nonneg _ p E (fun w hw => hp w (mem_filter.mp hw).1) g) hmv_pos.le)
      (fun g _ => hπ_pos g) ?_ hπ₁
    rw [← sum_div, sum_outputMass _ p E univ (fun _ _ => mem_univ _)]
    exact div_self hmv

/-- Binary splitting of `klPenalizedEntropy` (Equation (51)): dropping the past environment `E₁`
from the conditioning only increases the conditional entropy. -/
theorem klPenalizedEntropy_split_two {Ω α₁ α₂ γ₁ γ₂ : Type*}
    (I : Finset Ω) (p : Ω → ℝ) (V₁ : Ω → α₁) (V₂ : Ω → α₂)
    (E₁ : Ω → γ₁) (E₂ : Ω → γ₂) (π₁ : γ₁ → ℝ) (π₂ : γ₂ → ℝ)
    (hp : ∀ w ∈ I, 0 ≤ p w)
    (hπ₁ : ∀ g, 0 < π₁ g) (hπ₂ : ∀ g, 0 < π₂ g) :
    klPenalizedEntropy I p (fun w => (V₁ w, V₂ w)) (fun w => (E₁ w, E₂ w))
        (fun e => π₁ e.1 * π₂ e.2) ≤
      klPenalizedEntropy I p V₁ E₁ π₁ +
        ∑ v₁ ∈ I.image V₁, klPenalizedEntropy (I.filter (fun w => V₁ w = v₁)) p V₂ E₂ π₂ := by
  unfold klPenalizedEntropy
  have hreenc : entropy I p (fun w => ((V₁ w, V₂ w), (E₁ w, E₂ w))) =
      entropy I p (fun w => ((V₁ w, E₁ w), (V₂ w, E₂ w))) :=
    entropy_eq_of_same_information I p _ _ hp fun w _ z _ => by
      simp only [Prod.mk.injEq]; tauto
  rw [hreenc, entropy_joint I p (fun w => (V₂ w, E₂ w)) (fun w => (V₁ w, E₁ w)) hp]
  have hdrop : condEntropy I p (fun w => (V₂ w, E₂ w)) (fun w => (V₁ w, E₁ w)) ≤
      condEntropy I p (fun w => (V₂ w, E₂ w)) V₁ :=
    condEntropy_comp_le I p (fun w => (V₂ w, E₂ w)) (fun w => (V₁ w, E₁ w)) Prod.fst hp
  have hlog : (∑ w ∈ I, p w * Real.log (π₁ (E₁ w) * π₂ (E₂ w))) =
      (∑ w ∈ I, p w * Real.log (π₁ (E₁ w))) +
        ∑ v₁ ∈ I.image V₁, ∑ w ∈ I.filter (fun w => V₁ w = v₁), p w * Real.log (π₂ (E₂ w)) := by
    have hpt (w : Ω) : p w * Real.log (π₁ (E₁ w) * π₂ (E₂ w)) =
        p w * Real.log (π₁ (E₁ w)) + p w * Real.log (π₂ (E₂ w)) := by
      rw [Real.log_mul (hπ₁ (E₁ w)).ne' (hπ₂ (E₂ w)).ne', mul_add]
    rw [sum_congr rfl fun w _ => hpt w, sum_add_distrib]
    congr 1
    exact (sum_fiberwise_of_maps_to (fun w hw => mem_image_of_mem V₁ hw) _).symm
  rw [hlog, sum_add_distrib]
  change _ ≤ _ + (condEntropy I p (fun w => (V₂ w, E₂ w)) V₁ + _)
  linarith

/-- Additivity of `klPenalizedEntropy` over independent copies. -/
theorem klPenalizedEntropy_product_eq_sum {Ω α γ ι : Type*} [Fintype ι]
    (F : ι → Finset Ω) (p : ι → Ω → ℝ) (V : ι → Ω → α) (E : ι → Ω → γ) (π : ι → γ → ℝ)
    (hp : ∀ i, ∀ w ∈ F i, 0 ≤ p i w) (hp₁ : ∀ i, ∑ w ∈ F i, p i w = 1)
    (hπ : ∀ i g, 0 < π i g) :
    klPenalizedEntropy (Fintype.piFinset F) (productMass p)
        (fun z i => V i (z i)) (fun z i => E i (z i)) (fun e => ∏ i, π i (e i)) =
      ∑ i : ι, klPenalizedEntropy (F i) (p i) (V i) (E i) (π i) := by
  unfold klPenalizedEntropy
  rw [sum_add_distrib]
  congr 1
  · have hreenc : entropy (Fintype.piFinset F) (productMass p)
        (fun z => (fun i => V i (z i), fun i => E i (z i))) =
        entropy (Fintype.piFinset F) (productMass p) (fun z i => (V i (z i), E i (z i))) :=
      entropy_eq_of_same_information _ _ _ _ (fun _ hw => productMass_nonneg F p hp hw)
        fun z _ z' _ => by
          constructor
          · intro h; funext i; exact Prod.ext (congrFun (Prod.mk.inj h).1 i) (congrFun (Prod.mk.inj h).2 i)
          · intro h; exact Prod.ext (funext fun i => congrArg Prod.fst (congrFun h i))
              (funext fun i => congrArg Prod.snd (congrFun h i))
    rw [hreenc, entropy_pi F p (fun i w => (V i w, E i w)) hp]
    simp [hp₁]
  · have hlog (z : ι → Ω) :
        Real.log (∏ i : ι, π i (E i (z i))) = ∑ i : ι, Real.log (π i (E i (z i))) :=
      Real.log_prod fun i _ => (hπ i (E i (z i))).ne'
    simp_rw [hlog, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_productMass_mul_coordinate F p i (fun w => Real.log (π i (E i w)))]
    simp [hp₁]

/-- **Equation (50)**: For a fixed rounding parameter `α ∈ [1/3, 2/3]` and any finite joint law
`(F, p, x, env)` with `x w ∈ [1, β]`, the conditional cell entropy `H(⌊β^n x⌋ | ω)` is bounded
above by `log |Icc 0 ⌊β+1⌋| + log 2 + ∑_{y₀} Φ(F_{y₀}) + D_n`. -/
theorem floor_condEntropy_le_eq50 {Ω : Type*} {a b : ℕ} (ha : 0 < a)
    {α p₀ : ℝ} (hα : α ∈ alphaInterval) (hp₀ : 0 < p₀) (hp₀1 : p₀ < 1)
    (n : ℕ) (F : Finset Ω) (p x : Ω → ℝ) (env : Ω → Fin n → Bool)
    (hp : ∀ w ∈ F, 0 ≤ p w) (hp₁ : ∑ w ∈ F, p w = 1)
    (hx : ∀ w ∈ F, x w ∈ Set.Icc 1 ((b : ℝ) / a)) :
    let β := (b : ℝ) / a
    let y (w : Ω) := rounded β α (x w)
    let E (w : Ω) (j : Fin n) := error a b (y w) j
    entropy F p (fun w => (⌊β ^ n * x w⌋, env w)) - entropy F p env ≤
      Real.log ((Finset.Icc (0 : ℤ) ⌊β + 1⌋).card : ℝ) + Real.log 2 +
        (∑ y₀ ∈ F.image (fun w => y w 0),
          klPenalizedEntropy (F.filter (fun w => y w 0 = y₀)) p E env (bernoulliProductMass p₀ n)) +
        envLawKL F p env p₀ := by
  dsimp only
  let β := (b : ℝ) / a
  let y (w : Ω) := rounded β α (x w)
  let E (w : Ω) (j : Fin n) := error a b (y w) j
  let g (w : Ω) := y w 0
  let d (w : Ω) := ⌊β ^ n * x w⌋ - y w n
  have hdet (w : Ω) (_ : w ∈ F) (v : Ω) (_ : v ∈ F)
      (h : ((g w, E w, env w), d w) = ((g v, E v, env v), d v)) :
      (⌊β ^ n * x w⌋, env w) = (⌊β ^ n * x v⌋, env v) := by
    have h1 := (Prod.mk.inj h).1
    have hd := (Prod.mk.inj h).2
    have hg : y w 0 = y v 0 := congrArg Prod.fst h1
    have hE : E w = E v := congrArg (fun t => t.2.1) h1
    have henv : env w = env v := congrArg (fun t => t.2.2) h1
    have hyn : y w n = y v n := intOrbit_eq_of_errors (b := b) ha hg
      (fun j hj => congrFun hE ⟨j, hj⟩) n le_rfl
    change ⌊β ^ n * x w⌋ - y w n = ⌊β ^ n * x v⌋ - y v n at hd
    exact Prod.ext (by omega) henv
  have hg (w : Ω) (hw : w ∈ F) : g w ∈ Finset.Icc 0 ⌊β + 1⌋ := by
    change ⌊β ^ 0 * x w + α⌋ ∈ Finset.Icc 0 ⌊β + 1⌋
    rw [pow_zero, one_mul]
    exact mem_Icc.mpr ⟨Int.le_floor.mpr (by push_cast; linarith [(hx w hw).1, hα.1]),
      Int.floor_mono (by linarith [(hx w hw).2, hα.2])⟩
  have hd (w : Ω) (_ : w ∈ F) : d w ∈ ({-1, 0} : Finset ℤ) := by
    have h₁ : ⌊β ^ n * x w⌋ ≤ y w n := Int.floor_mono (by linarith [hα.1])
    have h₂ : y w n ≤ ⌊β ^ n * x w⌋ + 1 := by
      rw [← Int.floor_add_one]
      exact Int.floor_mono (by linarith [hα.2])
    simp only [mem_insert, mem_singleton, d]
    omega
  have h1 : entropy F p (fun w => (⌊β ^ n * x w⌋, env w)) ≤
      entropy F p (fun w => (g w, (E w, env w))) + Real.log 2 := by
    have hle := (entropy_le_of_determines F p _ (fun w => ((g w, E w, env w), d w)) hp hdet).trans
      (entropy_joint_le F p d (fun w => (g w, E w, env w)) hp)
    have hD := entropy_le_log_card F p d ({-1, 0} : Finset ℤ) hd hp
    have hDC : ({-1, 0} : Finset ℤ).card = 2 := by decide
    rw [hp₁, one_mul, hDC, Nat.cast_ofNat] at hD
    linarith
  have hG : entropy F p g ≤ Real.log ((Finset.Icc (0 : ℤ) ⌊β + 1⌋).card : ℝ) := by
    have h := entropy_le_log_card F p g (Finset.Icc 0 ⌊β + 1⌋) hg hp
    rwa [hp₁, one_mul] at h
  have hjoint := entropy_joint F p (fun w => (E w, env w)) g hp
  have hkl := entropy_add_expected_log_eq_neg_kl F p env (bernoulliProductMass p₀ n) hp hp₁
  have hfiber_sum :
      (∑ y₀ ∈ F.image g, klPenalizedEntropy (F.filter (fun w => g w = y₀)) p E env
          (bernoulliProductMass p₀ n)) =
        condEntropy F p (fun w => (E w, env w)) g +
          ∑ w ∈ F, p w * Real.log (bernoulliProductMass p₀ n (env w)) := by
    unfold klPenalizedEntropy condEntropy
    rw [sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine sum_congr (by ext y₀; simp only [mem_image]) fun y₀ _ => ?_
      congr 1; ext w; simp only [mem_filter]
    · exact sum_fiberwise_of_maps_to (fun w hw => mem_image_of_mem g hw)
        (fun w => p w * Real.log (bernoulliProductMass p₀ n (env w)))
  change entropy F p (fun w => (⌊β ^ n * x w⌋, env w)) - entropy F p env ≤ _
  unfold envLawKL
  linarith

/-- Generic pushforward identity for fiberwise aggregation: pushing `outputMass F Q Env × π`
through `g : A → B → C` reproduces the output mass of `g (Env z) r` under `Q × π`. -/
private theorem pushMass_pair_eq {Ω A B C : Type*} [Fintype A] [Fintype B]
    (F : Finset Ω) (Q : Ω → ℝ) (Env : Ω → A) (π : B → ℝ) (g : A → B → C) (mv : ℝ) (c : C) :
    pushMass (fun p : A × B => g p.1 p.2) (fun p => (outputMass F Q Env p.1 / mv) * π p.2) c =
      (∑ z ∈ (F ×ˢ (univ : Finset B)).filter (fun z => g (Env z.1) z.2 = c), Q z.1 * π z.2) / mv := by
  unfold pushMass
  have hlhs :
      (∑ p ∈ univ.filter (fun p : A × B => g p.1 p.2 = c),
          (outputMass F Q Env p.1 / mv) * π p.2) =
      (∑ p ∈ univ.filter (fun p : A × B => g p.1 p.2 = c),
          ∑ z ∈ F.filter (fun z => Env z = p.1), Q z * π p.2) / mv := by
    rw [sum_div]
    refine sum_congr rfl fun p _ => ?_
    rw [div_mul_eq_mul_div]
    congr 1
    unfold outputMass
    rw [sum_mul]
  have hbridge :
      (∑ a ∈ univ.filter (fun a : A × B => (fun p : A × B => g p.1 p.2) a = c),
          (outputMass F Q Env a.1 / mv) * π a.2) =
      ∑ p ∈ univ.filter (fun p : A × B => g p.1 p.2 = c),
          (outputMass F Q Env p.1 / mv) * π p.2 :=
    sum_congr (by ext p; simp only [mem_filter]) fun _ _ => rfl
  rw [hbridge, hlhs]
  congr 1
  symm
  rw [← sum_fiberwise_of_maps_to
    (t := univ.filter (fun p : A × B => g p.1 p.2 = c))
    (g := fun z : Ω × B => (Env z.1, z.2))
    (fun ⟨z, r⟩ hz => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩)]
  refine sum_congr rfl fun ⟨a, b⟩ hab => ?_
  have hgab : g a b = c := (mem_filter.mp hab).2
  have heq_set :
      ((F ×ˢ (univ : Finset B)).filter (fun z => g (Env z.1) z.2 = c)).filter
          (fun z => (Env z.1, z.2) = (a, b)) =
        (F.filter (fun z => Env z = a)).image (fun z => (z, b)) := by
    ext ⟨z, r⟩
    simp only [mem_filter, mem_product, mem_univ, and_true, Prod.mk.injEq, mem_image]
    constructor
    · rintro ⟨⟨hz, _⟩, hE, rfl⟩
      exact ⟨z, ⟨hz, hE⟩, rfl, rfl⟩
    · rintro ⟨z', ⟨hz', hE'⟩, rfl, rfl⟩
      exact ⟨⟨hz', by rw [hE']; exact hgab⟩, hE', rfl⟩
  rw [heq_set, sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]

/-- **Equation (53)**: Aggregating copy environments with an injective partial selector `sel`
(dependent only on `V`) and independent Bernoulli(`p₀`) supplement `r` satisfies
`H(V, Ω) + E[log π^N(Ω)] ≤ H(V | W) - D(Law(W) ‖ π^L) ≤ H(V | W)`. -/
theorem klPenalizedEntropy_le_condEntropy_agg_sub_kl {Ω α : Type*} {N L : ℕ}
    {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₀1 : p₀ < 1)
    (P : Finset Ω) (Q : Ω → ℝ) (V : Ω → α) (Env : Ω → (Fin N → Bool))
    (sel : α → Fin L → Option (Fin N))
    (hsel : ∀ v, SelectorInjective (sel v))
    (hQ : ∀ z ∈ P, 0 ≤ Q z) (hQ₁ : ∑ z ∈ P, Q z = 1) :
    let P_aug := P ×ˢ (univ : Finset (Fin L → Bool))
    let Q_aug (z : Ω × (Fin L → Bool)) := Q z.1 * bernoulliProductMass p₀ L z.2
    let W (z : Ω × (Fin L → Bool)) := aggEnv (sel (V z.1)) (Env z.1) z.2
    klPenalizedEntropy P Q V Env (bernoulliProductMass p₀ N) ≤
      condEntropy P_aug Q_aug (fun z => V z.1) W -
        finiteKL (univ : Finset (Fin L → Bool)) (outputMass P_aug Q_aug W)
          (bernoulliProductMass p₀ L) := by
  dsimp only
  let πN := bernoulliProductMass p₀ N
  let πL := bernoulliProductMass p₀ L
  let P_aug := P ×ˢ (univ : Finset (Fin L → Bool))
  let Q_aug (z : Ω × (Fin L → Bool)) := Q z.1 * πL z.2
  let W (z : Ω × (Fin L → Bool)) := aggEnv (sel (V z.1)) (Env z.1) z.2
  have hπN_pos : ∀ ω, 0 < πN ω := bernoulliProductMass_pos hp₀ hp₀1 N
  have hπL_pos : ∀ r, 0 < πL r := bernoulliProductMass_pos hp₀ hp₀1 L
  have hπL_sum : ∑ r : Fin L → Bool, πL r = 1 := sum_bernoulliProductMass p₀ L
  have hQ_aug_nonneg : ∀ z ∈ P_aug, 0 ≤ Q_aug z := fun z hz =>
    mul_nonneg (hQ z.1 (mem_product.mp hz).1) (hπL_pos z.2).le
  have hQ_aug_sum : ∑ z ∈ P_aug, Q_aug z = 1 := by
    dsimp only [P_aug, Q_aug]
    rw [sum_product, ← sum_mul_sum, hQ₁, hπL_sum, one_mul]
  -- Marginal of `V` under `Q_aug` equals marginal under `Q`.
  have hV_mass (v : α) : outputMass P_aug Q_aug (fun z => V z.1) v = outputMass P Q V v := by
    unfold outputMass
    have hfilt : (P_aug.filter fun z => V z.1 = v) = (P.filter fun z => V z = v) ×ˢ univ := by
      ext ⟨z, r⟩; simp [P_aug]
    rw [hfilt, sum_product, ← sum_mul_sum, hπL_sum, mul_one]
  have hV_img : P_aug.image (fun z => V z.1) = P.image V := by
    ext v
    simp only [mem_image, P_aug, mem_product, mem_univ, and_true]
    constructor
    · rintro ⟨⟨z, _⟩, hz, rfl⟩; exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨(z, fun _ => false), hz, rfl⟩
  have hHV_eq : entropy P_aug Q_aug (fun z => V z.1) = entropy P Q V := by
    unfold entropy
    rw [hV_img, show outputMass P_aug Q_aug (fun z => V z.1) = outputMass P Q V from
      funext hV_mass]
  -- Rewrite RHS as `H(V) - ∑_v m_v D(Law(W | V=v) ‖ π^L)`.
  have hRHS_eq :
      condEntropy P_aug Q_aug (fun z => V z.1) W -
          finiteKL (univ : Finset (Fin L → Bool)) (outputMass P_aug Q_aug W) πL =
        klPenalizedEntropy P_aug Q_aug (fun z => V z.1) W πL := by
    have hklW := entropy_add_expected_log_eq_neg_kl P_aug Q_aug W πL hQ_aug_nonneg hQ_aug_sum
    have hjVW := entropy_joint P_aug Q_aug (fun z => V z.1) W hQ_aug_nonneg
    have hswap : entropy P_aug Q_aug (fun z => (W z, V z.1)) =
        entropy P_aug Q_aug (fun z => (V z.1, W z)) :=
      entropy_eq_of_same_information P_aug Q_aug _ _ hQ_aug_nonneg fun _ _ _ _ => by
        simp [Prod.mk.injEq, and_comm]
    unfold klPenalizedEntropy
    linarith
  rw [hRHS_eq, klPenalizedEntropy_eq_sub_fiberKL P Q V Env πN hQ,
    klPenalizedEntropy_eq_sub_fiberKL P_aug Q_aug (fun z => V z.1) W πL hQ_aug_nonneg,
    hHV_eq, hV_img]
  -- Compare fiberwise KL: for each `v`, `D(Law(W | V=v) ‖ πL) ≤ D(Law(Env | V=v) ‖ πN)`.
  suffices hfiber : ∀ v ∈ P.image V,
      (let Fv_aug := P_aug.filter (fun z => V z.1 = v)
       let mv_aug := outputMass P_aug Q_aug (fun z => V z.1) v
       if mv_aug = 0 then 0 else mv_aug * finiteKL univ (fun w => outputMass Fv_aug Q_aug W w / mv_aug) πL) ≤
      (let Fv := P.filter (fun z => V z = v)
       let mv := outputMass P Q V v
       if mv = 0 then 0 else mv * finiteKL univ (fun ω => outputMass Fv Q Env ω / mv) πN) by
    have hsum := sum_le_sum hfiber
    linarith
  intro v _
  dsimp only
  rw [hV_mass v]
  let Fv := P.filter (fun z => V z = v)
  let Fv_aug := P_aug.filter (fun z => V z.1 = v)
  let mv := outputMass P Q V v
  split_ifs with hmv
  · exact le_rfl
  · have hmv_pos : 0 < mv := lt_of_le_of_ne (outputMass_nonneg P Q V hQ v) (Ne.symm hmv)
    refine mul_le_mul_of_nonneg_left ?_ hmv_pos.le
    let qv (ω : Fin N → Bool) := outputMass Fv Q Env ω / mv
    have hqv_nonneg : ∀ ω, 0 ≤ qv ω := fun ω =>
      div_nonneg (outputMass_nonneg Fv Q Env (fun z hz => hQ z (mem_filter.mp hz).1) ω) hmv_pos.le
    -- Pushforward of `qv × πL` under `aggEnv (sel v)` equals `outputMass Fv_aug Q_aug W / mv`.
    have hpush_q (w : Fin L → Bool) :
        pushMass (fun p : (Fin N → Bool) × (Fin L → Bool) => aggEnv (sel v) p.1 p.2)
          (fun p => qv p.1 * πL p.2) w =
          outputMass Fv_aug Q_aug W w / mv := by
      rw [pushMass_pair_eq Fv Q Env πL (aggEnv (sel v)) mv w]
      congr 1
      unfold outputMass
      refine sum_congr ?_ fun _ _ => rfl
      ext ⟨z, r⟩
      simp only [mem_filter, mem_product, mem_univ, and_true, Fv_aug, Fv, P_aug, W]
      constructor
      · rintro ⟨⟨hz, hVz⟩, hagg⟩
        exact ⟨⟨hz, hVz⟩, by rwa [hVz]⟩
      · rintro ⟨⟨hz, hVz⟩, hW⟩
        exact ⟨⟨hz, hVz⟩, by rwa [hVz] at hW⟩
    have hpush_π : pushMass (fun p : (Fin N → Bool) × (Fin L → Bool) => aggEnv (sel v) p.1 p.2)
        (fun p => πN p.1 * πL p.2) = πL :=
      funext (push_aggEnv_bernoulli p₀ (sel v) (hsel v))
    calc
      finiteKL univ (fun w => outputMass Fv_aug Q_aug W w / mv) πL
          = finiteKL univ
              (pushMass (fun p : (Fin N → Bool) × (Fin L → Bool) => aggEnv (sel v) p.1 p.2)
                (fun p => qv p.1 * πL p.2))
              (pushMass (fun p : (Fin N → Bool) × (Fin L → Bool) => aggEnv (sel v) p.1 p.2)
                (fun p => πN p.1 * πL p.2)) := by
            rw [hpush_π, show (fun w => outputMass Fv_aug Q_aug W w / mv) = _ from
              (funext hpush_q).symm]
      _ ≤ finiteKL univ (fun p : (Fin N → Bool) × (Fin L → Bool) => qv p.1 * πL p.2)
            (fun p => πN p.1 * πL p.2) :=
          finiteKL_pushforward_le _
            (fun p => mul_nonneg (hqv_nonneg p.1) (hπL_pos p.2).le)
            (fun p => mul_pos (hπN_pos p.1) (hπL_pos p.2))
      _ = finiteKL univ qv πN :=
          finiteKL_prod_right hπN_pos hπL_pos hπL_sum

/-- Equation (53) dropping the nonnegative terminal KL term. -/
theorem klPenalizedEntropy_le_condEntropy_agg {Ω α : Type*} {N L : ℕ}
    {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₀1 : p₀ < 1)
    (P : Finset Ω) (Q : Ω → ℝ) (V : Ω → α) (Env : Ω → (Fin N → Bool))
    (sel : α → Fin L → Option (Fin N))
    (hsel : ∀ v, SelectorInjective (sel v))
    (hQ : ∀ z ∈ P, 0 ≤ Q z) (hQ₁ : ∑ z ∈ P, Q z = 1) :
    let P_aug := P ×ˢ (univ : Finset (Fin L → Bool))
    let Q_aug (z : Ω × (Fin L → Bool)) := Q z.1 * bernoulliProductMass p₀ L z.2
    let W (z : Ω × (Fin L → Bool)) := aggEnv (sel (V z.1)) (Env z.1) z.2
    klPenalizedEntropy P Q V Env (bernoulliProductMass p₀ N) ≤
      condEntropy P_aug Q_aug (fun z => V z.1) W := by
  dsimp only
  let P_aug := P ×ˢ (univ : Finset (Fin L → Bool))
  let Q_aug (z : Ω × (Fin L → Bool)) := Q z.1 * bernoulliProductMass p₀ L z.2
  let W (z : Ω × (Fin L → Bool)) := aggEnv (sel (V z.1)) (Env z.1) z.2
  have hπL_pos := bernoulliProductMass_pos hp₀ hp₀1 L
  have hπL_sum := sum_bernoulliProductMass p₀ L
  have hQ_aug : ∀ z ∈ P_aug, 0 ≤ Q_aug z := fun z hz =>
    mul_nonneg (hQ z.1 (mem_product.mp hz).1) (hπL_pos z.2).le
  have hQ_aug_sum : ∑ z ∈ P_aug, Q_aug z = 1 := by
    dsimp only [P_aug, Q_aug]
    rw [sum_product, ← sum_mul_sum, hQ₁, hπL_sum, one_mul]
  have hkl : 0 ≤ finiteKL (univ : Finset (Fin L → Bool)) (outputMass P_aug Q_aug W)
      (bernoulliProductMass p₀ L) :=
    finiteKL_nonneg_of_nonneg univ (fun w _ => outputMass_nonneg P_aug Q_aug W hQ_aug w)
      (fun w _ => hπL_pos w)
      ((sum_outputMass P_aug Q_aug W univ (fun _ _ => mem_univ _)).trans hQ_aug_sum) hπL_sum
  have h := klPenalizedEntropy_le_condEntropy_agg_sub_kl hp₀ hp₀1 P Q V Env sel hsel hQ hQ₁
  linarith

/-! ### Part 3: Three-term decomposition and self-information chain rule -/

/-- Cross-entropy bound for an unnormalized fiber:
`entropy E Q V ≤ ∑ z ∈ E, Q z * (-log (outputMass P Q V (V z)))` when `E ⊆ P` and `∑_P Q = 1`. -/
theorem entropy_fiber_le_crossEntropy {Ω α : Type*} (P E : Finset Ω) (Q : Ω → ℝ) (V : Ω → α)
    (hEP : E ⊆ P) (hQ : ∀ z ∈ P, 0 ≤ Q z) (hQ₁ : ∑ z ∈ P, Q z = 1) :
    entropy E Q V ≤ ∑ z ∈ E, Q z * (-Real.log (outputMass P Q V (V z))) := by
  have hQE : ∀ z ∈ E, 0 ≤ Q z := fun z hz => hQ z (hEP hz)
  let mE := ∑ z ∈ E, Q z
  by_cases hmE : mE = 0
  · have hzero : ∀ z ∈ E, Q z = 0 := fun z hz =>
      le_antisymm ((single_le_sum hQE hz).trans_eq hmE) (hQE z hz)
    have h1 : entropy E Q V = 0 := by
      have hle := entropy_le_log_card E Q V (E.image V) (fun z hz => mem_image_of_mem V hz) hQE
      change entropy E Q V ≤ mE * _ at hle
      rw [hmE, zero_mul] at hle
      exact le_antisymm hle (entropy_nonneg E Q V hQE)
    have h2 : ∑ z ∈ E, Q z * (-Real.log (outputMass P Q V (V z))) = 0 :=
      sum_eq_zero fun z hz => by rw [hzero z hz, zero_mul]
    linarith
  · have hmE_pos : 0 < mE := lt_of_le_of_ne (sum_nonneg hQE) (Ne.symm hmE)
    -- Use Gibbs inequality on `J = (P.image V).filter (fun v => 0 < outputMass P Q V v)` or direct `log ≤ id - 1`.
    unfold entropy massEntropy
    have hsum_v : ∑ v ∈ E.image V, outputMass E Q V v = mE :=
      sum_outputMass E Q V (E.image V) (fun z hz => mem_image_of_mem V hz)
    rw [hsum_v]
    have hrhs : (∑ z ∈ E, Q z * (-Real.log (outputMass P Q V (V z)))) =
        ∑ v ∈ E.image V, outputMass E Q V v * (-Real.log (outputMass P Q V v)) := by
      rw [← sum_fiberwise_of_maps_to (fun z hz => mem_image_of_mem V hz)]
      refine sum_congr rfl fun v _ => ?_
      unfold outputMass
      rw [sum_mul]
      exact sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]
    rw [hrhs]
    -- Show `∑_{v ∈ E.image V} q_v log(mE / q_v) ≤ ∑_{v ∈ E.image V} q_v (-log p_v)`,
    -- i.e. `∑ q_v log((mE * p_v) / q_v) ≤ 0`.
    have hdiff : ∑ v ∈ E.image V,
        (outputMass E Q V v * Real.log (mE / outputMass E Q V v) -
          outputMass E Q V v * (-Real.log (outputMass P Q V v))) ≤ 0 := by
      calc
        ∑ v ∈ E.image V,
            (outputMass E Q V v * Real.log (mE / outputMass E Q V v) -
              outputMass E Q V v * (-Real.log (outputMass P Q V v)))
            ≤ ∑ v ∈ E.image V, (mE * outputMass P Q V v - outputMass E Q V v) := by
          refine sum_le_sum fun v _ => ?_
          let qv := outputMass E Q V v
          let pv := outputMass P Q V v
          change qv * Real.log (mE / qv) - qv * (-Real.log pv) ≤ mE * pv - qv
          by_cases hqv : qv = 0
          · simp only [hqv, zero_mul, sub_zero]
            exact mul_nonneg hmE_pos.le (outputMass_nonneg P Q V hQ v)
          · have hqv_pos : 0 < qv :=
              lt_of_le_of_ne (outputMass_nonneg E Q V hQE v) (Ne.symm hqv)
            have hqv_le_pv : qv ≤ pv :=
              sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hEP)
                (fun z hz _ => hQ z (mem_filter.mp hz).1)
            have hpv_pos : 0 < pv := hqv_pos.trans_le hqv_le_pv
            have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos hmE_pos hpv_pos) hqv_pos)
            rw [Real.log_div (mul_pos hmE_pos hpv_pos).ne' hqv_pos.ne',
              Real.log_mul hmE_pos.ne' hpv_pos.ne'] at hlog
            rw [Real.log_div hmE_pos.ne' hqv_pos.ne']
            have hm := mul_le_mul_of_nonneg_left hlog hqv_pos.le
            have hcancel : qv * (mE * pv / qv - 1) = mE * pv - qv := by field_simp [hqv_pos.ne']
            linarith
        _ = mE * (∑ v ∈ E.image V, outputMass P Q V v) - mE := by
          rw [sum_sub_distrib, ← mul_sum, hsum_v]
        _ ≤ mE * 1 - mE := by
          have hsub : E.image V ⊆ P.image V := image_subset_image hEP
          have hle : ∑ v ∈ E.image V, outputMass P Q V v ≤ 1 := by
            calc
              ∑ v ∈ E.image V, outputMass P Q V v
                  ≤ ∑ v ∈ P.image V, outputMass P Q V v :=
                sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => outputMass_nonneg P Q V hQ v
              _ = ∑ z ∈ P, Q z := sum_outputMass P Q V (P.image V) (fun z hz => mem_image_of_mem V hz)
              _ = 1 := hQ₁
          nlinarith
        _ = 0 := by ring
    rw [sum_sub_distrib] at hdiff
    linarith

/-- **Three-term decomposition in [Reduction to three local terms](../PROOF.md#reduction-to-three-local-terms)**:
If `Y` is determined by `V` on `P`, then for any event `isBad` on `W`,
`H(V | W) ≤ H(V | Y) + ∑_{¬ isBad w} P(W=w) H(Y | W=w) + ∑_{isBad (W z)} Q z * (-log P(V z))`. -/
theorem condEntropy_le_three_terms {Ω α β γ : Type*}
    (P : Finset Ω) (Q : Ω → ℝ) (V : Ω → α) (Y : Ω → β) (W : Ω → γ) (isBad : γ → Prop)
    (hQ : ∀ z ∈ P, 0 ≤ Q z) (hQ₁ : ∑ z ∈ P, Q z = 1)
    (hdet : ∀ z₁ ∈ P, ∀ z₂ ∈ P, V z₁ = V z₂ → Y z₁ = Y z₂) :
    condEntropy P Q V W ≤
      condEntropy P Q V Y +
        (∑ w ∈ (P.image W).filter (fun w => ¬ isBad w),
          entropy (P.filter (fun z => W z = w)) Q Y) +
        (∑ z ∈ P.filter (fun z => isBad (W z)),
          Q z * (-Real.log (outputMass P Q V (V z)))) := by
  unfold condEntropy
  rw [← sum_filter_add_sum_filter_not (P.image W) (fun w => isBad w)]
  -- Good `w`: `H(V | W=w) = H(Y | W=w) + H(V | Y, W=w)`.
  have hgood :
      (∑ w ∈ (P.image W).filter (fun w => ¬ isBad w),
          entropy (P.filter (fun z => W z = w)) Q V) ≤
        (∑ w ∈ (P.image W).filter (fun w => ¬ isBad w),
          entropy (P.filter (fun z => W z = w)) Q Y) +
        condEntropy P Q V Y := by
    have hsplit (w : γ) :
        entropy (P.filter (fun z => W z = w)) Q V =
          entropy (P.filter (fun z => W z = w)) Q Y +
            condEntropy (P.filter (fun z => W z = w)) Q V Y := by
      have hpW : ∀ z ∈ P.filter (fun z => W z = w), 0 ≤ Q z :=
        fun z hz => hQ z (mem_filter.mp hz).1
      rw [← entropy_joint (P.filter (fun z => W z = w)) Q V Y hpW]
      exact entropy_eq_of_same_information _ Q V (fun z => (Y z, V z)) hpW
        fun z₁ hz₁ z₂ hz₂ => by
          constructor
          · intro h; exact Prod.ext (hdet z₁ (mem_filter.mp hz₁).1 z₂ (mem_filter.mp hz₂).1 h) h
          · intro h; exact (Prod.mk.inj h).2
    simp_rw [hsplit]
    rw [sum_add_distrib]
    refine add_le_add le_rfl ?_
    calc
      ∑ w ∈ (P.image W).filter (fun w => ¬ isBad w),
          condEntropy (P.filter (fun z => W z = w)) Q V Y
          ≤ ∑ w ∈ P.image W, condEntropy (P.filter (fun z => W z = w)) Q V Y :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w _ _ =>
          condEntropy_nonneg _ Q V Y fun z hz => hQ z (mem_filter.mp hz).1
      _ = condEntropy P Q V (fun z => (W z, Y z)) := condEntropy_fibers P Q V W Y
      _ ≤ condEntropy P Q V Y := condEntropy_comp_le P Q V (fun z => (W z, Y z)) Prod.snd hQ
  -- Bad `w`: cross-entropy bound against marginal `P(V)`.
  have hbad :
      (∑ w ∈ (P.image W).filter (fun w => isBad w),
          entropy (P.filter (fun z => W z = w)) Q V) ≤
        ∑ z ∈ P.filter (fun z => isBad (W z)),
          Q z * (-Real.log (outputMass P Q V (V z))) := by
    calc
      ∑ w ∈ (P.image W).filter (fun w => isBad w),
          entropy (P.filter (fun z => W z = w)) Q V
          ≤ ∑ w ∈ (P.image W).filter (fun w => isBad w),
              ∑ z ∈ P.filter (fun z => W z = w),
                Q z * (-Real.log (outputMass P Q V (V z))) :=
        sum_le_sum fun w _ =>
          entropy_fiber_le_crossEntropy P (P.filter (fun z => W z = w)) Q V
            (filter_subset _ _) hQ hQ₁
      _ = ∑ z ∈ P.filter (fun z => isBad (W z)),
            Q z * (-Real.log (outputMass P Q V (V z))) := by
        rw [← sum_fiberwise_of_maps_to (t := (P.image W).filter (fun w => isBad w)) (g := W)
          (fun z hz => mem_filter.mpr ⟨mem_image_of_mem W (mem_filter.mp hz).1, (mem_filter.mp hz).2⟩)]
        refine sum_congr rfl fun w hw => ?_
        congr 1
        ext z
        simp only [mem_filter]
        exact ⟨fun ⟨hz, hW⟩ => ⟨⟨hz, hW.symm ▸ (mem_filter.mp hw).2⟩, hW⟩,
          fun ⟨⟨hz, _⟩, hW⟩ => ⟨hz, hW⟩⟩
  unfold condEntropy at hgood
  linarith

/-! ### Part 4: Exact self-information chain rule on a conditional product subwindow -/

private theorem outputMass_pos_of_mem {Ω A : Type*} (F : Finset Ω) (p : Ω → ℝ) (f : Ω → A)
    (hp : ∀ u ∈ F, 0 ≤ p u) {w : Ω} (hw : w ∈ F) (hpw : 0 < p w) :
    0 < outputMass F p f (f w) := by
  have heq : outputMass F p f (f w) = ∑ u ∈ F.filter (fun u => f u = f w), p u := by
    unfold outputMass
    exact sum_congr (by ext u; simp only [mem_filter]) fun _ _ => rfl
  rw [heq]
  exact hpw.trans_le (single_le_sum (fun u hu => hp u (mem_filter.mp hu).1) (mem_filter.mpr ⟨hw, rfl⟩))

/-- Exact single-copy chain rule: for any `t₁ ≤ t₂` and any `w ∈ F_orig` with `p_orig w > 0`,
the telescoping sum of `selfInfo` over `i ∈ Ico t₁ t₂` equals
`-log (mass(hist_{t₂}(w)) / mass(hist_{t₁}(w)))`. -/
theorem sum_selfInfo_Ico_eq_neg_log_ratio {Ω : Type*} (a b : ℕ)
    (F : Finset Ω) (p : Ω → ℝ) (y : Ω → ℕ → ℤ)
    (hp : ∀ u ∈ F, 0 ≤ p u) {w : Ω} (hw : w ∈ F) (hpw : 0 < p w)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    (∑ i ∈ Ico t₁ t₂, selfInfo a b F p y i w) =
      -Real.log (outputMass F p (fun u => (y u 0, errorHistory a b (y u) t₂))
          (y w 0, errorHistory a b (y w) t₂) /
        outputMass F p (fun u => (y u 0, errorHistory a b (y u) t₁))
          (y w 0, errorHistory a b (y w) t₁)) := by
  let hist (t : ℕ) (u : Ω) := (y u 0, errorHistory a b (y u) t)
  let m (t : ℕ) := outputMass F p (hist t) (hist t w)
  have hm_pos (t : ℕ) : 0 < m t := outputMass_pos_of_mem F p (hist t) hp hw hpw
  have hstep (i : ℕ) : selfInfo a b F p y i w = Real.log (m i) - Real.log (m (i + 1)) := by
    unfold selfInfo
    have hpast_eq : pastMass a b F p y i w = m i := by
      unfold pastMass m outputMass
      refine sum_congr ?_ fun _ _ => rfl
      ext u
      simp only [orbitPast, hist, mem_filter]
      exact mem_filter
    have hnum_eq : stepMass a b F p y i w = m (i + 1) := by
      unfold stepMass m outputMass
      refine sum_congr ?_ fun _ _ => rfl
      ext u
      simp only [mem_filter, Prod.mk.injEq, hist, orbitPast]
      constructor
      · rintro ⟨hu, ⟨h0, hpre⟩, hlast⟩
        refine ⟨hu, h0, ?_⟩
        funext k
        by_cases hk : k.val < i
        · exact congrFun hpre ⟨k.val, hk⟩
        · have hk' : k.val = i := by omega
          simpa [errorHistory, hk'] using hlast
      · rintro ⟨hu, h0, hfull⟩
        refine ⟨hu, ⟨h0, ?_⟩, ?_⟩
        · funext k
          exact congrFun hfull ⟨k.val, k.isLt.trans (Nat.lt_succ_self i)⟩
        · exact congrFun hfull ⟨i, Nat.lt_succ_self i⟩
    rw [hpast_eq, hnum_eq, if_pos ⟨hm_pos (i + 1), hm_pos i⟩,
      Real.log_div (hm_pos (i + 1)).ne' (hm_pos i).ne']
    ring
  have htel : ∀ d : ℕ, (∑ i ∈ Ico t₁ (t₁ + d), selfInfo a b F p y i w) =
      Real.log (m t₁) - Real.log (m (t₁ + d)) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, sum_Ico_succ_top (Nat.le_add_right t₁ d), ih, hstep (t₁ + d)]
      ring
  have h := htel (t₂ - t₁)
  rw [Nat.add_sub_of_le ht] at h
  rw [h, Real.log_div (hm_pos t₂).ne' (hm_pos t₁).ne']
  ring

/-- Shifted error of an orbit at local macro-window time `j` (zero before shift `s`,
original error at `a₀ + (j - s)` from shift `s` onward). -/
def shiftedMacroError (a b a₀ s : ℕ) (y : ℕ → ℤ) (j : ℕ) : ℤ :=
  if j < s then 0 else error a b y (a₀ + (j - s))

/-- **Exact chain rule on a conditional product subwindow**:
Given the macro-window past `h₀` at time `a₀`, `M` independent copies with fixed shifts `s`,
and a subwindow `[t, t + L)` conditioned on each copy's shifted errors in `[0, t)`, the
self-information `-log P(V = V(z) | ℋ)` of the subwindow error vector `V` equals the exact sum
of Section 13's `selfInfo` over all active copy-time pairs `(u, i)` with
`i ∈ Ico (a₀ + (t - s u)) (a₀ + (t + L - s u))`. -/
theorem neg_log_subwindow_eq_sum_selfInfo {Ω : Type*} (a b : ℕ)
    (F_orig : Finset Ω) (p_orig : Ω → ℝ) (y : Ω → ℕ → ℤ)
    (hp : ∀ u ∈ F_orig, 0 ≤ p_orig u)
    (a₀ : ℕ) (h₀ : ℤ × (Fin a₀ → ℤ))
    {M t L : ℕ} (s : Fin M → ℕ)
    (hv : Fin M → Fin t → ℤ) :
    let hist0 (u : Ω) := (y u 0, errorHistory a b (y u) a₀)
    let F_macro := F_orig.filter (fun u => hist0 u = h₀)
    let m₀ := ∑ u ∈ F_macro, p_orig u
    let q_macro (u : Ω) := p_orig u / m₀
    let P := Fintype.piFinset (fun _ : Fin M => F_macro)
    let Q := productMass (fun _ : Fin M => q_macro)
    let subHist (z : Fin M → Ω) (u : Fin M) (j : Fin t) :=
      shiftedMacroError a b a₀ (s u) (y (z u)) j.val
    let subErr (z : Fin M → Ω) (u : Fin M) (j : Fin L) :=
      shiftedMacroError a b a₀ (s u) (y (z u)) (t + j.val)
    let P_H := P.filter (fun z => subHist z = hv)
    let m_H := ∑ z ∈ P_H, Q z
    let Q_H (z : Fin M → Ω) := Q z / m_H
    ∀ z ∈ P_H, 0 < Q z →
      -Real.log (outputMass P_H Q_H subErr (subErr z)) =
        ∑ u : Fin M, ∑ i ∈ Ico (a₀ + (t - s u)) (a₀ + (t + L - s u)),
          selfInfo a b F_orig p_orig y i (z u) := by
  dsimp only
  let hist0 (u : Ω) := (y u 0, errorHistory a b (y u) a₀)
  let F_macro := F_orig.filter (fun u => hist0 u = h₀)
  let m₀ := ∑ u ∈ F_macro, p_orig u
  let q_macro (u : Ω) := p_orig u / m₀
  let P := Fintype.piFinset (fun _ : Fin M => F_macro)
  let Q := productMass (fun _ : Fin M => q_macro)
  let subHist (z : Fin M → Ω) (u : Fin M) (j : Fin t) :=
    shiftedMacroError a b a₀ (s u) (y (z u)) j.val
  let subErr (z : Fin M → Ω) (u : Fin M) (j : Fin L) :=
    shiftedMacroError a b a₀ (s u) (y (z u)) (t + j.val)
  let P_H := P.filter (fun z => subHist z = hv)
  let m_H := ∑ z ∈ P_H, Q z
  let Q_H (z : Fin M → Ω) := Q z / m_H
  intro z hz hQz
  have hzP : z ∈ P := (mem_filter.mp hz).1
  have hzhv : subHist z = hv := (mem_filter.mp hz).2
  -- First, note `m₀ > 0` and `p_orig (z u) > 0` for all `u` (when `M > 0`; if `M = 0`, trivial!).
  by_cases hM : M = 0
  · subst hM
    have hcard1 : P_H = {z} := by
      ext z'
      simp only [mem_singleton]
      constructor
      · intro _; funext u; exact u.elim0
      · rintro rfl; exact hz
    have hmass1 : outputMass P_H Q_H subErr (subErr z) = 1 := by
      unfold outputMass Q_H m_H
      rw [hcard1]
      simp only [sum_singleton, filter_singleton, if_true]
      exact div_self hQz.ne'
    rw [hmass1, Real.log_one, neg_zero]
    simp
  · have hMpos : 0 < M := Nat.pos_of_ne_zero hM
    have hm₀_nonneg : 0 ≤ m₀ := sum_nonneg fun u hu => hp u (mem_filter.mp hu).1
    have hq_nonneg : ∀ u ∈ F_macro, 0 ≤ q_macro u := fun u hu =>
      div_nonneg (hp u (mem_filter.mp hu).1) hm₀_nonneg
    have hq_pos (u : Fin M) : 0 < q_macro (z u) := by
      by_contra hle
      have h0 : q_macro (z u) = 0 :=
        le_antisymm (le_of_not_gt hle) (hq_nonneg (z u) (Fintype.mem_piFinset.mp hzP u))
      have hQ0 : Q z = 0 := Finset.prod_eq_zero (mem_univ u) h0
      linarith
    have hm₀_pos : 0 < m₀ := by
      have h0 := hq_pos ⟨0, hMpos⟩
      dsimp only [q_macro] at h0
      by_contra hmle
      have hm0 : m₀ = 0 := le_antisymm (le_of_not_gt hmle) hm₀_nonneg
      rw [hm0, div_zero] at h0
      exact lt_irrefl 0 h0
    have hpz_pos (u : Fin M) : 0 < p_orig (z u) := by
      have h := hq_pos u
      dsimp only [q_macro] at h
      exact (div_pos_iff_of_pos_right hm₀_pos).mp h
    have hz_orig (u : Fin M) : z u ∈ F_orig := (mem_filter.mp (Fintype.mem_piFinset.mp hzP u)).1
    -- Express `P_H` and `P_H.filter (subErr = subErr z)` as `piFinset`s of single-copy history fibers!
    let fullHist (k : ℕ) (u : Ω) := (y u 0, errorHistory a b (y u) k)
    let F_pre (u : Fin M) := F_orig.filter (fun w => fullHist (a₀ + (t - s u)) w = fullHist (a₀ + (t - s u)) (z u))
    let F_post (u : Fin M) := F_orig.filter (fun w => fullHist (a₀ + (t + L - s u)) w = fullHist (a₀ + (t + L - s u)) (z u))
    have hpre_eq (u : Fin M) (w : Ω) :
        (w ∈ F_macro ∧ (fun j : Fin t => shiftedMacroError a b a₀ (s u) (y w) j.val) = hv u) ↔
          w ∈ F_pre u := by
      have hzu_macro : z u ∈ F_macro := Fintype.mem_piFinset.mp hzP u
      have hzu_h0 : hist0 (z u) = h₀ := (mem_filter.mp hzu_macro).2
      have hzu_hv : (fun j : Fin t => shiftedMacroError a b a₀ (s u) (y (z u)) j.val) = hv u :=
        congrFun hzhv u
      rw [← hzu_hv]
      simp only [F_macro, F_pre, mem_filter, hist0, fullHist, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hw, h0⟩, hsh⟩
        have h0' : y w 0 = y (z u) 0 ∧ errorHistory a b (y w) a₀ = errorHistory a b (y (z u)) a₀ := by
          have := h0.trans hzu_h0.symm
          exact Prod.mk.inj this
        refine ⟨hw, h0'.1, ?_⟩
        funext k
        by_cases hk : k.val < a₀
        · exact congrFun h0'.2 ⟨k.val, hk⟩
        · have hjlt : s u + (k.val - a₀) < t := by omega
          have hev := congrFun hsh ⟨s u + (k.val - a₀), hjlt⟩
          dsimp only [shiftedMacroError] at hev
          rw [if_neg (by omega), if_neg (by omega)] at hev
          have hidx : a₀ + (s u + (k.val - a₀) - s u) = k.val := by omega
          rw [hidx] at hev
          exact hev
      · rintro ⟨hw, hy0, herr⟩
        refine ⟨⟨hw, ?_⟩, ?_⟩
        · rw [← hzu_h0]
          refine Prod.ext hy0 ?_
          funext k
          exact congrFun herr ⟨k.val, k.isLt.trans_le (Nat.le_add_right _ _)⟩
        · funext j
          dsimp only [shiftedMacroError]
          split_ifs with hjs
          · rfl
          · have hlt : a₀ + (j.val - s u) < a₀ + (t - s u) := by omega
            exact congrFun herr ⟨a₀ + (j.val - s u), hlt⟩
    have hpost_eq (u : Fin M) (w : Ω) :
        (w ∈ F_pre u ∧
            (fun j : Fin L => shiftedMacroError a b a₀ (s u) (y w) (t + j.val)) =
              (fun j : Fin L => shiftedMacroError a b a₀ (s u) (y (z u)) (t + j.val))) ↔
          w ∈ F_post u := by
      simp only [F_pre, F_post, mem_filter, fullHist, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hw, hy0, hpre⟩, hsub⟩
        refine ⟨hw, hy0, ?_⟩
        funext k
        by_cases hk : k.val < a₀ + (t - s u)
        · exact congrFun hpre ⟨k.val, hk⟩
        · have hjlt : s u + (k.val - a₀) - t < L := by omega
          have hev := congrFun hsub ⟨s u + (k.val - a₀) - t, hjlt⟩
          dsimp only [shiftedMacroError] at hev
          have hge : ¬ (t + (s u + (k.val - a₀) - t) < s u) := by omega
          rw [if_neg hge, if_neg hge] at hev
          have hidx : a₀ + (t + (s u + (k.val - a₀) - t) - s u) = k.val := by omega
          simpa [errorHistory, hidx] using hev
      · rintro ⟨hw, hy0, hfull⟩
        refine ⟨⟨hw, hy0, ?_⟩, ?_⟩
        · funext k
          exact congrFun hfull ⟨k.val, k.isLt.trans_le (Nat.add_le_add_left (Nat.sub_le_sub_right (Nat.le_add_right t L) (s u)) a₀)⟩
        · funext j
          dsimp only [shiftedMacroError]
          split_ifs with hjs
          · rfl
          · have hlt : a₀ + (t + j.val - s u) < a₀ + (t + L - s u) := by omega
            exact congrFun hfull ⟨a₀ + (t + j.val - s u), hlt⟩
    have hPH_eq : P_H = Fintype.piFinset F_pre := by
      ext z'
      simp only [P_H, P, mem_filter, Fintype.mem_piFinset, funext_iff, subHist]
      constructor
      · rintro ⟨h1, h2⟩ u
        exact (hpre_eq u (z' u)).mp ⟨h1 u, funext (h2 u)⟩
      · intro h
        refine ⟨fun u => ((hpre_eq u (z' u)).mpr (h u)).1, fun u j => ?_⟩
        exact congrFun ((hpre_eq u (z' u)).mpr (h u)).2 j
    have hPsub_eq : P_H.filter (fun z' => subErr z' = subErr z) = Fintype.piFinset F_post := by
      ext z'
      rw [mem_filter, hPH_eq]
      simp only [Fintype.mem_piFinset, funext_iff, subErr]
      constructor
      · rintro ⟨h1, h2⟩ u
        exact (hpost_eq u (z' u)).mp ⟨h1 u, funext (h2 u)⟩
      · intro h
        refine ⟨fun u => ((hpost_eq u (z' u)).mpr (h u)).1, fun u j => ?_⟩
        exact congrFun ((hpost_eq u (z' u)).mpr (h u)).2 j
    -- Compute `m_H` and `outputMass P_H Q_H subErr (subErr z)` as products of coordinate ratios!
    have hmH_eq : m_H = ∏ u : Fin M, (outputMass F_orig p_orig (fullHist (a₀ + (t - s u)))
        (fullHist (a₀ + (t - s u)) (z u)) / m₀) := by
      dsimp only [m_H, Q, productMass]
      rw [hPH_eq, ← Finset.prod_univ_sum F_pre (fun _ w => q_macro w)]
      refine prod_congr rfl fun u _ => ?_
      dsimp only [q_macro, outputMass, F_pre]
      rw [← sum_div]
      congr 1
      refine sum_congr ?_ fun _ _ => rfl
      ext w; simp only [mem_filter]
    have hnum_eq : (∑ z' ∈ P_H.filter (fun z' => subErr z' = subErr z), Q z') =
        ∏ u : Fin M, (outputMass F_orig p_orig (fullHist (a₀ + (t + L - s u)))
          (fullHist (a₀ + (t + L - s u)) (z u)) / m₀) := by
      dsimp only [Q, productMass]
      rw [hPsub_eq, ← Finset.prod_univ_sum F_post (fun _ w => q_macro w)]
      refine prod_congr rfl fun u _ => ?_
      dsimp only [q_macro, outputMass, F_post]
      rw [← sum_div]
      congr 1
      refine sum_congr ?_ fun _ _ => rfl
      ext w; simp only [mem_filter]
    have hpre_pos (u : Fin M) :
        0 < outputMass F_orig p_orig (fullHist (a₀ + (t - s u))) (fullHist (a₀ + (t - s u)) (z u)) :=
      outputMass_pos_of_mem F_orig p_orig (fullHist (a₀ + (t - s u))) hp (hz_orig u) (hpz_pos u)
    have hpost_pos (u : Fin M) :
        0 < outputMass F_orig p_orig (fullHist (a₀ + (t + L - s u))) (fullHist (a₀ + (t + L - s u)) (z u)) :=
      outputMass_pos_of_mem F_orig p_orig (fullHist (a₀ + (t + L - s u))) hp (hz_orig u) (hpz_pos u)
    have hmass_prod :
        outputMass P_H Q_H subErr (subErr z) =
          ∏ u : Fin M,
            (outputMass F_orig p_orig (fullHist (a₀ + (t + L - s u))) (fullHist (a₀ + (t + L - s u)) (z u)) /
              outputMass F_orig p_orig (fullHist (a₀ + (t - s u))) (fullHist (a₀ + (t - s u)) (z u))) := by
      have hout : outputMass P_H Q_H subErr (subErr z) =
          (∑ z' ∈ P_H.filter (fun z' => subErr z' = subErr z), Q z') / m_H := by
        unfold outputMass Q_H
        rw [← sum_div]
        congr 1
        refine sum_congr ?_ fun _ _ => rfl
        ext z'; simp only [mem_filter]
      rw [hout, hnum_eq, hmH_eq, ← prod_div_distrib]
      refine prod_congr rfl fun u _ => ?_
      exact div_div_div_cancel_right₀ hm₀_pos.ne' _ _
    rw [hmass_prod, Real.log_prod (fun u _ => (div_pos (hpost_pos u) (hpre_pos u)).ne'),
      ← sum_neg_distrib]
    refine sum_congr rfl fun u _ => ?_
    exact (sum_selfInfo_Ico_eq_neg_log_ratio a b F_orig p_orig y hp (hz_orig u) (hpz_pos u)
      (Nat.add_le_add_left (Nat.sub_le_sub_right (Nat.le_add_right t L) (s u)) a₀)).symm

end
end RationalSelfSimilarMeasures.RoundedOrbit
