import RationalSelfSimilarMeasures.Section14TermThree

/-!
# Section 14 (Phase 5a): Single Macro-Window Assembly

This module combines Phases 1–4 on a single macro-window `[a₀, a₀ + m)` conditioned on
the past `h₀` at time `a₀`:

1. **Subset aggregation DPI (`klPenalizedEntropy_le_condEntropy_agg_subset`)**:
   Restricts Equation (53) (`klPenalizedEntropy_le_condEntropy_agg`) to any subset
   `S ⊆ Fin N` containing all coordinates ever selected by `sel`, avoiding any dummy
   padding for inactive copies (`t + j < s u`).
2. **Block splitting of `klPenalizedEntropy` (`klPenalizedEntropy_split_blocks`)**:
   Iterates binary splitting (`klPenalizedEntropy_split_two`) along any increasing
   sequence of breakpoints `b 0 = 0 ≤ b 1 ≤ … ≤ b K = m`.
3. **Shifted macro-window offset decomposition (`klPenalizedEntropy_shifted_split_offset`)**:
   Splits `M` independent copies of `[a₀, a₀ + m)` at offset `r ∈ range L` into the
   tail `[m - ell, m)`, left/right boundary blocks (`≤ 2 * M * L * log |J|`), and
   complete subwindows `offsetWindowStarts m L r`, applying Equation (53) and the
   three-term decomposition (`condEntropy_le_three_terms`) to each complete subwindow.
4. **Full macro-window bound (`macro_klPenalizedEntropy_le_of_windowLengths`)**:
   Averages over `r ∈ range (Ls j)`, shifts `s ∈ shiftConfigurations ell M`, and
   `j : Fin J_len`, plugs in Terms 1–3 and the finite-window estimate (C), chooses
   `M = 1 + ⌊ζ * m / (k_bar + 1)⌋₊` and `ell = ⌊τ * m⌋₊`, and divides by `M`.
-/

namespace RationalSelfSimilarMeasures.RoundedOrbit

open Finset FiniteInformation
open scoped BigOperators Classical NNReal

noncomputable section

/-! ### Part 1: Subset aggregation DPI (Equation (53) on active coordinates) -/

/-- When every coordinate selected by `sel v j` lies in a fixed subset `S : Finset (Fin N)`,
Equation (53) applies directly to the restricted environment on `S` (indexed by `Fin S.card`),
with the exact same aggregated output word `aggEnv (sel (V z)) (Env z) r`. -/
theorem klPenalizedEntropy_le_condEntropy_agg_subset {Ω α : Type*} {N L : ℕ}
    {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₀1 : p₀ < 1)
    (P : Finset Ω) (Q : Ω → ℝ) (V : Ω → α) (Env : Ω → (Fin N → Bool))
    (S : Finset (Fin N))
    (sel : α → Fin L → Option (Fin N))
    (hsel : ∀ v, SelectorInjective (sel v))
    (hmem : ∀ v j idx, sel v j = some idx → idx ∈ S)
    (hQ : ∀ z ∈ P, 0 ≤ Q z) (hQ₁ : ∑ z ∈ P, Q z = 1) :
    let eS : Fin S.card ≃ {x : Fin N // x ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let Env_S (z : Ω) (k : Fin S.card) : Bool := Env z (eS k).1
    let P_aug := P ×ˢ (univ : Finset (Fin L → Bool))
    let Q_aug (z : Ω × (Fin L → Bool)) := Q z.1 * bernoulliProductMass p₀ L z.2
    let W (z : Ω × (Fin L → Bool)) := aggEnv (sel (V z.1)) (Env z.1) z.2
    klPenalizedEntropy P Q V Env_S (bernoulliProductMass p₀ S.card) ≤
      condEntropy P_aug Q_aug (fun z => V z.1) W := by
  dsimp only
  let eS : Fin S.card ≃ {x : Fin N // x ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let Env_S (z : Ω) (k : Fin S.card) : Bool := Env z (eS k).1
  let sel_S (v : α) (j : Fin L) : Option (Fin S.card) :=
    match h : sel v j with
    | none => none
    | some idx => some (eS.symm ⟨idx, hmem v j idx h⟩)
  have hsel_S (v : α) : SelectorInjective (sel_S v) := by
    intro j₁ j₂ k h₁ h₂
    dsimp only [sel_S] at h₁ h₂
    split at h₁
    · cases h₁
    · rename_i idx₁ hidx₁
      split at h₂
      · cases h₂
      · rename_i idx₂ hidx₂
        have hk : eS.symm ⟨idx₁, hmem v j₁ idx₁ hidx₁⟩ = eS.symm ⟨idx₂, hmem v j₂ idx₂ hidx₂⟩ :=
          Option.some.inj (h₁.trans h₂.symm)
        have hidx : idx₁ = idx₂ := congrArg Subtype.val (eS.symm.injective hk)
        rw [hidx] at hidx₁
        exact hsel v j₁ j₂ idx₂ hidx₁ hidx₂
  have hagg_eq (z : Ω) (r : Fin L → Bool) :
      aggEnv (sel_S (V z)) (Env_S z) r = aggEnv (sel (V z)) (Env z) r := by
    funext j
    have hnone (h : sel (V z) j = none) : sel_S (V z) j = none := by
      dsimp only [sel_S]; split <;> simp_all
    have hsome (idx : Fin N) (h : sel (V z) j = some idx) :
        sel_S (V z) j = some (eS.symm ⟨idx, hmem (V z) j idx h⟩) := by
      dsimp only [sel_S]
      split
      · simp_all
      · rename_i idx' heq
        cases Option.some.inj (heq.symm.trans h)
        rfl
    unfold aggEnv
    cases h : sel (V z) j with
    | none => rw [hnone h]
    | some idx => rw [hsome idx h]; simp [Env_S]
  have hbase := klPenalizedEntropy_le_condEntropy_agg hp₀ hp₀1 P Q V Env_S sel_S hsel_S hQ hQ₁
  refine hbase.trans_eq ?_
  congr 1
  funext ⟨z, r⟩
  exact hagg_eq z r

/-- Scaled (unnormalized) version of `klPenalizedEntropy_le_condEntropy_agg_subset` for a
nonnegative weight `Q` on `P_H` with arbitrary total mass `m_H = ∑ z ∈ P_H, Q z ≥ 0`. -/
theorem klPenalizedEntropy_le_condEntropy_agg_subset_unnorm {Ω α : Type*} {N L : ℕ}
    {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₀1 : p₀ < 1)
    (P : Finset Ω) (Q : Ω → ℝ) (V : Ω → α) (Env : Ω → (Fin N → Bool))
    (S : Finset (Fin N))
    (sel : α → Fin L → Option (Fin N))
    (hsel : ∀ v, SelectorInjective (sel v))
    (hmem : ∀ v j idx, sel v j = some idx → idx ∈ S)
    (hQ : ∀ z ∈ P, 0 ≤ Q z) :
    let eS : Fin S.card ≃ {x : Fin N // x ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let Env_S (z : Ω) (k : Fin S.card) : Bool := Env z (eS k).1
    let P_aug := P ×ˢ (univ : Finset (Fin L → Bool))
    let Q_aug (z : Ω × (Fin L → Bool)) := Q z.1 * bernoulliProductMass p₀ L z.2
    let W (z : Ω × (Fin L → Bool)) := aggEnv (sel (V z.1)) (Env z.1) z.2
    klPenalizedEntropy P Q V Env_S (bernoulliProductMass p₀ S.card) ≤
      condEntropy P_aug Q_aug (fun z => V z.1) W := by
  dsimp only
  let mH := ∑ z ∈ P, Q z
  have hmH_nn : 0 ≤ mH := sum_nonneg hQ
  by_cases hmH : mH = 0
  · have hzero (z : Ω) (hz : z ∈ P) : Q z = 0 :=
      (sum_eq_zero_iff_of_nonneg hQ).mp hmH z hz
    have hLHS : klPenalizedEntropy P Q V
        (fun z k => Env z ((Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm k).1)
        (bernoulliProductMass p₀ S.card) = 0 := by
      have h1 : klPenalizedEntropy P Q V
          (fun z k => Env z ((Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm k).1)
          (bernoulliProductMass p₀ S.card) =
          klPenalizedEntropy P (fun z => 0 * Q z) V
            (fun z k => Env z ((Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm k).1)
            (bernoulliProductMass p₀ S.card) := by
        unfold klPenalizedEntropy entropy massEntropy outputMass
        congr 1
        · refine sum_congr rfl fun x _ => ?_
          have h0 : ∑ z ∈ P.filter (fun z => (V z, fun k => Env z ((Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm k).1) = x), Q z = 0 :=
            sum_eq_zero fun z hz => hzero z (mem_filter.mp hz).1
          simp [h0]
        · exact sum_congr rfl fun z hz => by simp [hzero z hz]
      rw [h1, klPenalizedEntropy_scale, zero_mul]
    rw [hLHS]
    exact condEntropy_nonneg _ _ _ _ fun p hp =>
      mul_nonneg (hQ p.1 (mem_product.mp hp).1) (bernoulliProductMass_pos hp₀ hp₀1 L p.2).le
  · have hmH_pos : 0 < mH := lt_of_le_of_ne hmH_nn (Ne.symm hmH)
    let Q_H (z : Ω) := Q z / mH
    have hQH : ∀ z ∈ P, 0 ≤ Q_H z := fun z hz => div_nonneg (hQ z hz) hmH_pos.le
    have hQH₁ : ∑ z ∈ P, Q_H z = 1 := by
      dsimp only [Q_H]; rw [← sum_div, div_self hmH]
    have hbase := klPenalizedEntropy_le_condEntropy_agg_subset hp₀ hp₀1 P Q_H V Env S sel hsel hmem hQH hQH₁
    have hmul := mul_le_mul_of_nonneg_left hbase hmH_pos.le
    have hscaleQ : (fun z => mH * Q_H z) = Q := funext fun z => mul_div_cancel₀ _ hmH
    have hscaleAug : (fun p : Ω × (Fin L → Bool) => mH * (Q_H p.1 * bernoulliProductMass p₀ L p.2)) =
        fun p => Q p.1 * bernoulliProductMass p₀ L p.2 := funext fun p => by
      dsimp only [Q_H]; rw [← mul_assoc, mul_div_cancel₀ _ hmH]
    rw [← klPenalizedEntropy_scale, hscaleQ] at hmul
    have hcond_scale :
        mH * condEntropy (P ×ˢ (univ : Finset (Fin L → Bool)))
            (fun p => Q_H p.1 * bernoulliProductMass p₀ L p.2) (fun p => V p.1)
            (fun p => aggEnv (sel (V p.1)) (Env p.1) p.2) =
          condEntropy (P ×ˢ (univ : Finset (Fin L → Bool)))
            (fun p => Q p.1 * bernoulliProductMass p₀ L p.2) (fun p => V p.1)
            (fun p => aggEnv (sel (V p.1)) (Env p.1) p.2) := by
      unfold condEntropy
      rw [mul_sum]
      refine sum_congr rfl fun w _ => ?_
      rw [← entropy_scale, hscaleAug]
    rwa [hcond_scale] at hmul

/-! ### Part 2: General block splitting of `klPenalizedEntropy` along a monotone partition -/

/-- Active `(copy, time)` indices on a shifted block `[t, t + len)`. -/
def activeIdxSet {M : ℕ} (s : Fin M → ℕ) (t len : ℕ) : Finset (Fin (M * len)) :=
  univ.filter fun idx => s (finProdFinEquiv.symm idx).1 ≤ t + (finProdFinEquiv.symm idx).2.val

/-- Packed environment vector on the active indices of `[t, t + len)`. -/
def activeEnvOf {Ω : Type*} {M : ℕ} (envOf : Ω → Fin M → ℕ → Bool) (s : Fin M → ℕ)
    (t len : ℕ) (z : Ω) (k : Fin (activeIdxSet s t len).card) : Bool :=
  let idx := ((Fintype.equivFinOfCardEq (Fintype.card_coe (activeIdxSet s t len))).symm k).1
  let uj := finProdFinEquiv.symm idx
  envOf z uj.1 (t + uj.2.val)

/-- General block splitting of `klPenalizedEntropy` over a finite time axis `Fin m`:
Given a monotone sequence of breakpoints `b : ℕ → ℕ` with `b 0 = 0` and `b K = m`,
an error stream `V : Ω → ℕ → α`, and a finite set of active `(coord, time)` environment
positions `envOf : Ω → Fin M → ℕ → Bool` with per-copy start `s : Fin M → ℕ`,
`klPenalizedEntropy` over `[0, m)` is bounded by the sum over blocks `i < K` of the
past-conditioned `klPenalizedEntropy` over `[b i, b (i + 1))`. -/
theorem klPenalizedEntropy_split_blocks {Ω α : Type*} {M m : ℕ}
    {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₀1 : p₀ < 1)
    (P : Finset Ω) (Q : Ω → ℝ) (hQ : ∀ z ∈ P, 0 ≤ Q z)
    (V : Ω → ℕ → α) (envOf : Ω → Fin M → ℕ → Bool) (s : Fin M → ℕ)
    (K : ℕ) (b : ℕ → ℕ) (hb0 : b 0 = 0) (hb_mono : ∀ i < K, b i ≤ b (i + 1)) (hbK : b K = m) :
    klPenalizedEntropy P Q (fun z (j : Fin m) => V z j.val)
        (activeEnvOf envOf s 0 m) (bernoulliProductMass p₀ (activeIdxSet s 0 m).card) ≤
      ∑ i ∈ range K,
        let t := b i
        let len := b (i + 1) - b i
        ∑ hv ∈ P.image (fun z (j : Fin t) => V z j.val),
          klPenalizedEntropy (P.filter (fun z => (fun j : Fin t => V z j.val) = hv)) Q
            (fun z (j : Fin len) => V z (t + j.val))
            (activeEnvOf envOf s t len) (bernoulliProductMass p₀ (activeIdxSet s t len).card) := by
  -- Prove by induction on `K` for arbitrary `m` (with `hbK : b K = m`).
  induction K generalizing m with
  | zero =>
    subst hbK
    rw [hb0]
    simp only [range_zero, sum_empty]
    have hcard0 : (activeIdxSet s 0 0).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro idx _
      have := idx.isLt; simp at this
    have hV_const : ∀ z₁ ∈ P, ∀ z₂ ∈ P,
        ((fun j : Fin 0 => V z₁ j.val), activeEnvOf envOf s 0 0 z₁) =
        ((fun j : Fin 0 => V z₂ j.val), activeEnvOf envOf s 0 0 z₂) := by
      intro _ _ _ _
      refine Prod.ext (funext fun j => j.elim0) (funext fun k => ?_)
      have hk := k.isLt; omega
    have hπ1 (w : Fin (activeIdxSet s 0 0).card → Bool) :
        bernoulliProductMass p₀ (activeIdxSet s 0 0).card w = 1 := by
      unfold bernoulliProductMass
      refine prod_eq_one fun k _ => ?_
      have hk := k.isLt; omega
    unfold klPenalizedEntropy
    have hent0 : entropy P Q (fun z => ((fun j : Fin 0 => V z j.val), activeEnvOf envOf s 0 0 z)) = 0 := by
      refine le_antisymm ?_ (entropy_nonneg _ _ _ hQ)
      refine (entropy_le_of_determines P Q _ (fun _ => ()) hQ fun z₁ hz₁ z₂ hz₂ _ => hV_const z₁ hz₁ z₂ hz₂).trans ?_
      have h := entropy_le_log_card P Q (fun _ => ()) ({()} : Finset Unit) (fun _ _ => mem_singleton_self _) hQ
      simpa using h
    rw [hent0, zero_add]
    simp_rw [hπ1, Real.log_one, mul_zero, sum_const_zero]
    exact le_rfl
  | succ K ih =>
    subst hbK
    let t := b K
    let len := b (K + 1) - t
    have htm : t ≤ b (K + 1) := hb_mono K (Nat.lt_succ_self K)
    let S_all := activeIdxSet s 0 (b (K + 1))
    let S_pre := activeIdxSet s 0 t
    let S_suf := activeIdxSet s t len
    let e_all := (Fintype.equivFinOfCardEq (Fintype.card_coe S_all)).symm
    let e_pre := (Fintype.equivFinOfCardEq (Fintype.card_coe S_pre)).symm
    let e_suf := (Fintype.equivFinOfCardEq (Fintype.card_coe S_suf)).symm
    let E_all := activeEnvOf envOf s 0 (b (K + 1))
    let E_pre := activeEnvOf envOf s 0 t
    let E_suf := activeEnvOf envOf s t len
    let toSum (x : {idx : Fin (M * b (K + 1)) // idx ∈ S_all}) :
        {idx : Fin (M * t) // idx ∈ S_pre} ⊕ {idx : Fin (M * len) // idx ∈ S_suf} :=
      if hlt : (finProdFinEquiv.symm x.1).2.val < t then
        Sum.inl ⟨finProdFinEquiv ((finProdFinEquiv.symm x.1).1, ⟨(finProdFinEquiv.symm x.1).2.val, hlt⟩), by
          rw [show S_pre = activeIdxSet s 0 t from rfl, activeIdxSet, mem_filter]
          refine ⟨mem_univ _, ?_⟩
          rw [Equiv.symm_apply_apply]
          exact (mem_filter.mp x.2).2⟩
      else
        Sum.inr ⟨finProdFinEquiv ((finProdFinEquiv.symm x.1).1,
            ⟨(finProdFinEquiv.symm x.1).2.val - t, by have := (finProdFinEquiv.symm x.1).2.isLt; omega⟩), by
          rw [show S_suf = activeIdxSet s t len from rfl, activeIdxSet, mem_filter]
          refine ⟨mem_univ _, ?_⟩
          rw [Equiv.symm_apply_apply]
          have hx := (mem_filter.mp x.2).2
          dsimp only at hx ⊢; omega⟩
    let ofSum (y : {idx : Fin (M * t) // idx ∈ S_pre} ⊕ {idx : Fin (M * len) // idx ∈ S_suf}) :
        {idx : Fin (M * b (K + 1)) // idx ∈ S_all} :=
      match y with
      | Sum.inl x =>
        ⟨finProdFinEquiv ((finProdFinEquiv.symm x.1).1,
            ⟨(finProdFinEquiv.symm x.1).2.val, lt_of_lt_of_le (finProdFinEquiv.symm x.1).2.isLt htm⟩), by
          rw [show S_all = activeIdxSet s 0 (b (K + 1)) from rfl, activeIdxSet, mem_filter]
          refine ⟨mem_univ _, ?_⟩
          rw [Equiv.symm_apply_apply]
          exact (mem_filter.mp x.2).2⟩
      | Sum.inr x =>
        ⟨finProdFinEquiv ((finProdFinEquiv.symm x.1).1,
            ⟨t + (finProdFinEquiv.symm x.1).2.val, by have := (finProdFinEquiv.symm x.1).2.isLt; omega⟩), by
          rw [show S_all = activeIdxSet s 0 (b (K + 1)) from rfl, activeIdxSet, mem_filter]
          refine ⟨mem_univ _, ?_⟩
          rw [Equiv.symm_apply_apply]
          have hx := (mem_filter.mp x.2).2
          dsimp only at hx ⊢; omega⟩
    have hbij : Function.LeftInverse ofSum toSum ∧ Function.RightInverse ofSum toSum := by
      constructor
      · intro x
        dsimp only [toSum]
        split_ifs with hlt
        · apply Subtype.ext
          dsimp only [ofSum]
          rw [Equiv.symm_apply_apply]
          have hpair : ((finProdFinEquiv.symm x.1).1,
              (⟨(finProdFinEquiv.symm x.1).2.val, lt_of_lt_of_le hlt htm⟩ : Fin (b (K + 1)))) =
              finProdFinEquiv.symm x.1 := Prod.ext rfl (Fin.ext rfl)
          rw [hpair, Equiv.apply_symm_apply]
        · apply Subtype.ext
          dsimp only [ofSum]
          simp only [Equiv.symm_apply_apply]
          have hpair : ((finProdFinEquiv.symm x.1).1,
              (⟨t + ((finProdFinEquiv.symm x.1).2.val - t), by have := (finProdFinEquiv.symm x.1).2.isLt; omega⟩ :
                Fin (b (K + 1)))) = finProdFinEquiv.symm x.1 :=
            Prod.ext rfl (Fin.ext (by dsimp; omega))
          rw [hpair, Equiv.apply_symm_apply]
      · intro y
        cases y with
        | inl x =>
          dsimp only [ofSum, toSum]
          simp only [Equiv.symm_apply_apply]
          have hlt : (finProdFinEquiv.symm x.1).2.val < t := (finProdFinEquiv.symm x.1).2.isLt
          rw [dif_pos hlt]
          congr 1; apply Subtype.ext; dsimp only
          have hpair : ((finProdFinEquiv.symm x.1).1,
              (⟨(finProdFinEquiv.symm x.1).2.val, hlt⟩ : Fin t)) =
              finProdFinEquiv.symm x.1 := Prod.ext rfl (Fin.ext rfl)
          rw [hpair, Equiv.apply_symm_apply]
        | inr x =>
          dsimp only [ofSum, toSum]
          simp only [Equiv.symm_apply_apply]
          have hge : ¬ (t + (finProdFinEquiv.symm x.1).2.val < t) := by omega
          rw [dif_neg hge]
          congr 1; apply Subtype.ext; dsimp only
          have hpair : ((finProdFinEquiv.symm x.1).1,
              (⟨t + (finProdFinEquiv.symm x.1).2.val - t, by have := (finProdFinEquiv.symm x.1).2.isLt; omega⟩ :
                Fin len)) = finProdFinEquiv.symm x.1 :=
            Prod.ext rfl (Fin.ext (by dsimp; omega))
          rw [hpair, Equiv.apply_symm_apply]
    let eMid : {idx : Fin (M * b (K + 1)) // idx ∈ S_all} ≃
        {idx : Fin (M * t) // idx ∈ S_pre} ⊕ {idx : Fin (M * len) // idx ∈ S_suf} :=
      ⟨toSum, ofSum, hbij.1, hbij.2⟩
    let eqv : Fin S_all.card ≃ Fin S_pre.card ⊕ Fin S_suf.card :=
      e_all.trans (eMid.trans (Equiv.sumCongr e_pre.symm e_suf.symm))
    have hE_eq (z : Ω) (k : Fin S_all.card) :
        E_all z k = match eqv k with | Sum.inl i => E_pre z i | Sum.inr j => E_suf z j := by
      dsimp only [eqv, eMid, Equiv.trans_apply, Equiv.coe_fn_mk, toSum]
      split_ifs with hlt
      · rw [Equiv.sumCongr_apply]
        dsimp only [Sum.map, E_all, E_pre, activeEnvOf]
        change envOf z _ _ = envOf z (finProdFinEquiv.symm (e_pre (e_pre.symm _)).1).1 _
        rw [Equiv.apply_symm_apply]
        dsimp only
        rw [Equiv.symm_apply_apply]
      · rw [Equiv.sumCongr_apply]
        dsimp only [Sum.map, E_all, E_suf, activeEnvOf]
        change envOf z (finProdFinEquiv.symm (e_all k).1).1 (0 + (finProdFinEquiv.symm (e_all k).1).2.val) =
          envOf z (finProdFinEquiv.symm (e_suf (e_suf.symm _)).1).1 _
        rw [Equiv.apply_symm_apply]
        dsimp only
        rw [Equiv.symm_apply_apply]
        dsimp only
        congr 1; omega
    have hπ_eq (z : Ω) :
        bernoulliProductMass p₀ S_all.card (E_all z) =
          bernoulliProductMass p₀ S_pre.card (E_pre z) * bernoulliProductMass p₀ S_suf.card (E_suf z) := by
      unfold bernoulliProductMass
      let g : Fin S_pre.card ⊕ Fin S_suf.card → ℝ := fun y =>
        match y with | Sum.inl i => if E_pre z i then p₀ else 1 - p₀
                     | Sum.inr j => if E_suf z j then p₀ else 1 - p₀
      have hsum_t : (∏ y : Fin S_pre.card ⊕ Fin S_suf.card, g y) =
          (∏ i : Fin S_pre.card, if E_pre z i then p₀ else 1 - p₀) *
          (∏ j : Fin S_suf.card, if E_suf z j then p₀ else 1 - p₀) :=
        Fintype.prod_sum_type g
      rw [← hsum_t]
      refine Fintype.prod_equiv eqv _ _ fun k => ?_
      rw [hE_eq z k]
      cases eqv k <;> rfl
    have hkl_eq :
        klPenalizedEntropy P Q (fun z (j : Fin (b (K + 1))) => V z j.val) E_all (bernoulliProductMass p₀ S_all.card) =
        klPenalizedEntropy P Q
          (fun z => ((fun j : Fin t => V z j.val), (fun j : Fin len => V z (t + j.val))))
          (fun z => (E_pre z, E_suf z))
          (fun e => bernoulliProductMass p₀ S_pre.card e.1 * bernoulliProductMass p₀ S_suf.card e.2) := by
      unfold klPenalizedEntropy
      congr 1
      · refine entropy_eq_of_same_information P Q _ _ hQ fun z₁ _ z₂ _ => ?_
        simp only [Prod.mk.injEq, funext_iff]
        constructor
        · rintro ⟨hV, hE⟩
          refine ⟨⟨fun j => hV ⟨j.val, lt_of_lt_of_le j.isLt htm⟩,
            fun j => hV ⟨t + j.val, by have := j.isLt; omega⟩⟩, fun i => ?_, fun j => ?_⟩
          · have hk := hE (eqv.symm (Sum.inl i))
            rw [hE_eq z₁, hE_eq z₂, Equiv.apply_symm_apply] at hk
            exact hk
          · have hk := hE (eqv.symm (Sum.inr j))
            rw [hE_eq z₁, hE_eq z₂, Equiv.apply_symm_apply] at hk
            exact hk
        · rintro ⟨⟨hV1, hV2⟩, hE1, hE2⟩
          refine ⟨fun j => ?_, fun k => ?_⟩
          · by_cases hlt : j.val < t
            · exact hV1 ⟨j.val, hlt⟩
            · have := hV2 ⟨j.val - t, by have := j.isLt; omega⟩
              have hidx : t + (j.val - t) = j.val := by omega
              rwa [hidx] at this
          · rw [hE_eq z₁ k, hE_eq z₂ k]
            cases eqv k with
            | inl i => exact hE1 i
            | inr j => exact hE2 j
      · exact sum_congr rfl fun z _ => by rw [hπ_eq z]
    have hsplit := klPenalizedEntropy_split_two P Q
      (fun z (j : Fin t) => V z j.val) (fun z (j : Fin len) => V z (t + j.val))
      E_pre E_suf (bernoulliProductMass p₀ S_pre.card) (bernoulliProductMass p₀ S_suf.card)
      hQ (bernoulliProductMass_pos hp₀ hp₀1 S_pre.card) (bernoulliProductMass_pos hp₀ hp₀1 S_suf.card)
    have hih := ih (m := t) (fun i hi => hb_mono i (hi.trans (Nat.lt_succ_self K))) rfl
    rw [sum_range_succ]
    change klPenalizedEntropy P Q (fun z (j : Fin (b (K + 1))) => V z j.val) E_all
      (bernoulliProductMass p₀ S_all.card) ≤ _
    rw [hkl_eq]
    refine hsplit.trans (add_le_add hih (le_of_eq ?_))
    refine sum_congr (by ext hv; simp only [mem_image]; rfl) fun hv _ => ?_
    congr 1; ext z; simp only [mem_filter]; rfl

/-! ### Part 3: Shifted macro-window offset decomposition -/

/-- Helper: `condEntropy` over `P ×ˢ univ` with product weight `Q p.1 * πL p.2` equals
`condEntropy` over `P` with weight `Q` when neither function depends on the second factor. -/
private theorem condEntropy_prod_ignore_right {Ω B α γ : Type*} [Fintype B]
    (P : Finset Ω) (Q : Ω → ℝ) (π : B → ℝ) (V : Ω → α) (Y : Ω → γ)
    (hπ : ∀ r, 0 ≤ π r) (hπ₁ : ∑ r : B, π r = 1) :
    condEntropy (P ×ˢ (univ : Finset B)) (fun p => Q p.1 * π p.2) (fun p => V p.1) (fun p => Y p.1) =
      condEntropy P Q V Y := by
  unfold condEntropy
  have himg : (P ×ˢ (univ : Finset B)).image (fun p => Y p.1) = P.image Y := by
    have hBne : (univ : Finset B).Nonempty := by
      by_contra h
      have h0 : (univ : Finset B) = ∅ := not_nonempty_iff_eq_empty.mp h
      rw [h0, sum_empty] at hπ₁; norm_num at hπ₁
    obtain ⟨b₀, _⟩ := hBne
    ext y
    simp only [mem_image, mem_product, mem_univ, and_true]
    exact ⟨fun ⟨p, hp, hy⟩ => ⟨p.1, hp, hy⟩, fun ⟨z, hz, hy⟩ => ⟨(z, b₀), hz, hy⟩⟩
  have hfib (y : γ) :
      entropy ((P ×ˢ (univ : Finset B)).filter (fun p => Y p.1 = y))
          (fun p => Q p.1 * π p.2) (fun p => V p.1) =
        entropy (P.filter (fun z => Y z = y)) Q V := by
    have hBne : (univ : Finset B).Nonempty := by
      by_contra h
      have h0 : (univ : Finset B) = ∅ := not_nonempty_iff_eq_empty.mp h
      rw [h0, sum_empty] at hπ₁; norm_num at hπ₁
    obtain ⟨b₀, _⟩ := hBne
    have hfilt : (P ×ˢ (univ : Finset B)).filter (fun p => Y p.1 = y) =
        (P.filter (fun z => Y z = y)) ×ˢ (univ : Finset B) := by
      ext ⟨z, r⟩; simp
    rw [hfilt]
    unfold entropy
    have himgV : ((P.filter (fun z => Y z = y)) ×ˢ (univ : Finset B)).image (fun p => V p.1) =
        (P.filter (fun z => Y z = y)).image V := by
      ext v
      simp only [mem_image, mem_product, mem_univ, and_true]
      exact ⟨fun ⟨p, hp, hv⟩ => ⟨p.1, hp, hv⟩, fun ⟨z, hz, hv⟩ => ⟨(z, b₀), hz, hv⟩⟩
    have hmassV (v : α) :
        outputMass ((P.filter (fun z => Y z = y)) ×ˢ (univ : Finset B))
            (fun p => Q p.1 * π p.2) (fun p => V p.1) v =
          outputMass (P.filter (fun z => Y z = y)) Q V v := by
      unfold outputMass
      have hf : (((P.filter (fun z => Y z = y)) ×ˢ (univ : Finset B)).filter (fun p => V p.1 = v)) =
          ((P.filter (fun z => Y z = y)).filter (fun z => V z = v)) ×ˢ (univ : Finset B) := by
        ext ⟨z, r⟩; simp
      rw [hf, sum_product, ← sum_mul_sum, hπ₁, mul_one]
    have hmass_eq :
        outputMass ((P.filter (fun z => Y z = y)) ×ˢ (univ : Finset B))
            (fun p => Q p.1 * π p.2) (fun p => V p.1) =
          outputMass (P.filter (fun z => Y z = y)) Q V :=
      funext hmassV
    rw [himgV, hmass_eq]
  have _ := hπ
  refine sum_congr (by convert himg) fun y _ => ?_
  convert hfib y using 1

/-- Helper: `entropy` of a `(Fin M → Fin len → ℤ)` word whose coordinates all lie in
`errorAlphabet (a + b)` is bounded by `(∑ Q) * M * len * log |errorAlphabet (a + b)|`. -/
private theorem entropy_shiftedErr_block_le {Ω : Type*} {a b M len : ℕ}
    (P : Finset Ω) (Q : Ω → ℝ) (hQ : ∀ z ∈ P, 0 ≤ Q z)
    (V : Ω → Fin M → Fin len → ℤ)
    (hmem : ∀ z ∈ P, ∀ u j, V z u j ∈ errorAlphabet (a + b)) :
    entropy P Q V ≤
      (∑ z ∈ P, Q z) * ((M : ℝ) * (len : ℝ) * Real.log ((errorAlphabet (a + b)).card : ℝ)) := by
  let J := errorAlphabet (a + b)
  let box : Finset (Fin M → Fin len → ℤ) :=
    Fintype.piFinset fun _ : Fin M => Fintype.piFinset fun _ : Fin len => J
  have hV_box : ∀ z ∈ P, V z ∈ box := fun z hz =>
    Fintype.mem_piFinset.mpr fun u => Fintype.mem_piFinset.mpr fun j => hmem z hz u j
  have hcard : box.card = J.card ^ (M * len) := by
    dsimp only [box]
    simp only [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, ← pow_mul, Nat.mul_comm]
  have h := entropy_le_log_card P Q V box hV_box hQ
  rw [hcard, Nat.cast_pow, Real.log_pow, Nat.cast_mul] at h
  exact h.trans_eq (by ring)

/-- Helper: product additivity of `klPenalizedEntropy` connecting `M` independent truncated
copies `[0, m - s u)` to the shifted joint representation on `[0, m)`. -/
private theorem klPenalizedEntropy_copies_eq_shifted {Ω : Type*} {a₀ n m M : ℕ}
    (ham : a₀ + m ≤ n) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₀1 : p₀ < 1)
    (F_macro : Finset Ω) (q_macro : Ω → ℝ)
    (hq : ∀ w ∈ F_macro, 0 ≤ q_macro w) (hq₁ : ∑ w ∈ F_macro, q_macro w = 1)
    (e' : Ω → ℕ → ℤ) (env : Ω → Fin n → Bool) (s : Fin M → ℕ) (hs : ∀ u : Fin M, s u ≤ m) :
    let P := Fintype.piFinset (fun _ : Fin M => F_macro)
    let Q := productMass (fun _ : Fin M => q_macro)
    let envOf (z : Fin M → Ω) (u : Fin M) (j : ℕ) : Bool :=
      if h : s u ≤ j ∧ a₀ + (j - s u) < n then env (z u) ⟨a₀ + (j - s u), h.2⟩ else false
    (∑ u : Fin M, klPenalizedEntropy F_macro q_macro
        (fun w (j : Fin (m - s u)) => e' w j.val)
        (fun w (j : Fin (m - s u)) => env w ⟨a₀ + j.val, by omega⟩)
        (bernoulliProductMass p₀ (m - s u))) =
      klPenalizedEntropy P Q (fun z (j : Fin m) (u : Fin M) => shiftedDigit (s u) (e' (z u)) j.val)
        (activeEnvOf envOf s 0 m) (bernoulliProductMass p₀ (activeIdxSet s 0 m).card) := by
  intro P Q envOf
  let actSet := activeIdxSet s 0 m
  let actEnv := activeEnvOf envOf s 0 m
  have hQ (z : Fin M → Ω) (hz : z ∈ P) : 0 ≤ Q z := prodMass_nonneg F_macro q_macro hq hz
  let Sig := Σ u : Fin M, Fin (m - s u)
  let eMid : {idx : Fin (M * m) // idx ∈ actSet} ≃ Sig :=
    { toFun := fun x =>
        ⟨(finProdFinEquiv.symm x.1).1,
          ⟨(finProdFinEquiv.symm x.1).2.val - s (finProdFinEquiv.symm x.1).1, by
            have h1 := (mem_filter.mp x.2).2
            have h2 := (finProdFinEquiv.symm x.1).2.isLt
            omega⟩⟩
      invFun := fun p =>
        ⟨finProdFinEquiv (p.1, ⟨s p.1 + p.2.val, by have := hs p.1; have := p.2.isLt; omega⟩), by
          rw [show actSet = activeIdxSet s 0 m from rfl, activeIdxSet, mem_filter]
          refine ⟨mem_univ _, ?_⟩
          rw [Equiv.symm_apply_apply]; dsimp; omega⟩
      left_inv := fun x => by
        apply Subtype.ext
        have hx := (mem_filter.mp x.2).2
        have hlt := (finProdFinEquiv.symm x.1).2.isLt
        dsimp only at hx ⊢
        have hpair : ((finProdFinEquiv.symm x.1).1,
            (⟨s (finProdFinEquiv.symm x.1).1 + ((finProdFinEquiv.symm x.1).2.val - s (finProdFinEquiv.symm x.1).1),
              by omega⟩ : Fin m)) = finProdFinEquiv.symm x.1 :=
          Prod.ext rfl (Fin.ext (by dsimp; omega))
        rw [hpair, Equiv.apply_symm_apply]
      right_inv := fun ⟨u, j⟩ => by
        dsimp only
        apply Sigma.ext
        · exact congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv _)
        · refine (Fin.heq_ext_iff ?_).mpr ?_
          · dsimp only; rw [Equiv.symm_apply_apply]
          · dsimp only; simp only [Equiv.symm_apply_apply, Nat.add_sub_cancel_left] }
  let eSig : Fin actSet.card ≃ Sig :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe actSet)).symm.trans eMid
  unfold klPenalizedEntropy
  rw [sum_add_distrib]
  congr 1
  · let pad (u : Fin M) (w : Ω) (j : Fin m) : Option (ℤ × Bool) :=
      if h : j.val < m - s u then some (e' w j.val, env w ⟨a₀ + j.val, by omega⟩) else none
    have hreenc :
        entropy P Q (fun z => ((fun (j : Fin m) (u : Fin M) => shiftedDigit (s u) (e' (z u)) j.val),
          actEnv z)) =
        entropy P Q (fun z u => pad u (z u)) := by
      refine entropy_eq_of_same_information P Q _ _ hQ fun z₁ _ z₂ _ => ?_
      constructor
      · intro h
        have hV := (Prod.mk.inj h).1
        have hE := (Prod.mk.inj h).2
        funext u j
        dsimp only [pad]
        split_ifs with hj
        · have hsu := hs u
          have hjV := congrFun (congrFun hV ⟨s u + j.val, by omega⟩) u
          dsimp only [shiftedDigit] at hjV
          rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left] at hjV
          have hkE := congrFun hE (eSig.symm ⟨u, ⟨j.val, hj⟩⟩)
          dsimp only [actEnv, activeEnvOf, eSig] at hkE
          rw [Equiv.symm_trans_apply, Equiv.apply_symm_apply] at hkE
          dsimp only [eMid, Equiv.coe_fn_symm_mk] at hkE
          rw [Equiv.symm_apply_apply] at hkE
          dsimp only [envOf] at hkE
          have hcond : s u ≤ 0 + (s u + j.val) ∧ a₀ + (0 + (s u + j.val) - s u) < n := by omega
          rw [dif_pos hcond, dif_pos hcond] at hkE
          have hE_eq : env (z₁ u) ⟨a₀ + j.val, by omega⟩ = env (z₂ u) ⟨a₀ + j.val, by omega⟩ := by
            convert hkE using 2 <;> exact Fin.ext (by dsimp; omega)
          rw [hjV, hE_eq]
        · rfl
      · intro h
        refine Prod.ext (funext fun j => funext fun u => ?_) (funext fun k => ?_)
        · dsimp only [shiftedDigit]
          split_ifs with hlt
          · rfl
          · have hj := congrFun (congrFun h u) ⟨j.val - s u, by have := j.isLt; omega⟩
            dsimp only [pad] at hj
            have hlt' : j.val - s u < m - s u := by have := j.isLt; omega
            rw [dif_pos hlt', dif_pos hlt'] at hj
            exact congrArg Prod.fst (Option.some.inj hj)
        · let p := eSig k
          have hj := congrFun (congrFun h p.1) ⟨p.2.val, by have := p.2.isLt; omega⟩
          dsimp only [pad] at hj
          rw [dif_pos p.2.isLt, dif_pos p.2.isLt] at hj
          have hE_eq := congrArg Prod.snd (Option.some.inj hj)
          dsimp only [actEnv, activeEnvOf, envOf]
          let uj := finProdFinEquiv.symm ((Fintype.equivFinOfCardEq (Fintype.card_coe actSet)).symm k).1
          have hmem : s uj.1 ≤ 0 + uj.2.val :=
            (mem_filter.mp ((Fintype.equivFinOfCardEq (Fintype.card_coe actSet)).symm k).2).2
          have hlt_m : uj.2.val < m := uj.2.isLt
          have hcond : s uj.1 ≤ 0 + uj.2.val ∧ a₀ + (0 + uj.2.val - s uj.1) < n := by omega
          rw [dif_pos hcond, dif_pos hcond]
          have hfin : (⟨a₀ + (0 + uj.2.val - s uj.1), hcond.2⟩ : Fin n) =
              ⟨a₀ + p.2.val, by have := p.2.isLt; omega⟩ :=
            Fin.ext (by dsimp [p, eSig, eMid, uj]; omega)
          rw [hfin]
          exact hE_eq
    rw [hreenc]
    have hpi := entropy_pi (fun _ : Fin M => F_macro) (fun _ : Fin M => q_macro) pad (fun _ => hq)
    have hpi_eq : entropy P Q (fun z u => pad u (z u)) = ∑ u : Fin M, entropy F_macro q_macro (pad u) := by
      calc
        entropy P Q (fun z u => pad u (z u))
            = _ := congrArg (fun S => entropy S Q (fun z u => pad u (z u))) (piFinset_congr_decEq _ _ _)
        _ = _ := hpi
        _ = ∑ u : Fin M, entropy F_macro q_macro (pad u) :=
          sum_congr rfl fun u _ => by rw [prod_eq_one fun _ _ => hq₁, mul_one]
    rw [hpi_eq]
    refine sum_congr rfl fun u _ => ?_
    exact entropy_eq_of_same_information F_macro q_macro _ _ hq fun w₁ _ w₂ _ => by
      constructor
      · intro h; dsimp only at h; funext j; dsimp only [pad]; split_ifs with hj
        · rw [congrFun (Prod.mk.inj h).1 ⟨j.val, hj⟩, congrFun (Prod.mk.inj h).2 ⟨j.val, hj⟩]
        · rfl
      · intro h
        refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
        · have hk := congrFun h ⟨k.val, by have := k.isLt; omega⟩
          dsimp only [pad] at hk; rw [dif_pos k.isLt, dif_pos k.isLt] at hk
          exact congrArg Prod.fst (Option.some.inj hk)
        · have hk := congrFun h ⟨k.val, by have := k.isLt; omega⟩
          dsimp only [pad] at hk; rw [dif_pos k.isLt, dif_pos k.isLt] at hk
          exact congrArg Prod.snd (Option.some.inj hk)
  · have hlog_z (z : Fin M → Ω) :
        Real.log (bernoulliProductMass p₀ actSet.card (actEnv z)) =
          ∑ u : Fin M, Real.log (bernoulliProductMass p₀ (m - s u)
            (fun k : Fin (m - s u) => env (z u) ⟨a₀ + k.val, by omega⟩)) := by
      have hprod_eq :
          bernoulliProductMass p₀ actSet.card (actEnv z) =
            ∏ u : Fin M, bernoulliProductMass p₀ (m - s u)
              (fun k : Fin (m - s u) => env (z u) ⟨a₀ + k.val, by omega⟩) := by
        unfold bernoulliProductMass
        rw [← Fintype.prod_sigma (fun p : Sig =>
          if env (z p.1) ⟨a₀ + p.2.val, by have := p.2.isLt; omega⟩ then p₀ else 1 - p₀)]
        refine Fintype.prod_equiv eSig _ _ fun k => ?_
        suffices hbit : actEnv z k = env (z (eSig k).1) ⟨a₀ + (eSig k).2.val, by have := (eSig k).2.isLt; omega⟩ by
          rw [hbit]
        dsimp only [actEnv, activeEnvOf, envOf]
        let uj := finProdFinEquiv.symm ((Fintype.equivFinOfCardEq (Fintype.card_coe actSet)).symm k).1
        have hmem : s uj.1 ≤ 0 + uj.2.val :=
          (mem_filter.mp ((Fintype.equivFinOfCardEq (Fintype.card_coe actSet)).symm k).2).2
        have hlt_m : uj.2.val < m := uj.2.isLt
        have hcond : s uj.1 ≤ 0 + uj.2.val ∧ a₀ + (0 + uj.2.val - s uj.1) < n := by omega
        change (if h : s uj.1 ≤ 0 + uj.2.val ∧ a₀ + (0 + uj.2.val - s uj.1) < n then
          env (z uj.1) ⟨a₀ + (0 + uj.2.val - s uj.1), h.2⟩ else false) = _
        rw [dif_pos hcond]
        congr 1
        exact Fin.ext (by dsimp [eSig, eMid, uj]; omega)
      rw [hprod_eq, Real.log_prod fun u _ => (bernoulliProductMass_pos hp₀ hp₀1 (m - s u) _).ne']
    change _ = ∑ z ∈ P, Q z * Real.log (bernoulliProductMass p₀ actSet.card (actEnv z))
    simp_rw [hlog_z, mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    have hm := sum_productMass_mul_coordinate (fun _ : Fin M => F_macro) (fun _ : Fin M => q_macro) u
      (fun w => Real.log (bernoulliProductMass p₀ (m - s u)
        (fun k : Fin (m - s u) => env w ⟨a₀ + k.val, by omega⟩)))
    rw [prod_eq_one fun _ _ => hq₁, mul_one] at hm
    exact hm.symm.trans (sum_congr (piFinset_congr_decEq _ _ _) fun _ _ => rfl)

/-- **Shifted macro-window decomposition at a fixed shift `s` and offset `r ∈ range L`**:
`M` times the single-copy macro-window `klPenalizedEntropy` is bounded by:
- `M` times the tail error-entropy increments on `Ico (m - ell) m`,
- `2 * M * L * log |errorAlphabet (a + b)|` for the two incomplete boundary blocks,
- the sum over `t ∈ offsetWindowStarts m L r` of Term 1 + Term 2 + Term 3! -/
theorem klPenalizedEntropy_shifted_split_offset {Ω : Type*}
    {a b a₀ n m ell M R₀ L : ℕ}
    (ha : 0 < a) (hab : a < b) (hc : a.Coprime b)
    (ham : a₀ + m ≤ n) (hL : 0 < L) (hell : ell ≤ m)
    {d₀ p₀ α : ℝ} (hp₀ : 0 < p₀) (hp₀1 : p₀ < 1) (hα : α ∈ alphaInterval)
    {y_a0 : ℤ} (F_macro : Finset Ω) (q_macro x : Ω → ℝ) (env : Ω → Fin n → Bool)
    (hq : ∀ w ∈ F_macro, 0 ≤ q_macro w) (hq₁ : ∑ w ∈ F_macro, q_macro w = 1)
    (hx : ∀ w ∈ F_macro, rounded ((b : ℝ) / a) α (((b : ℝ) / a) ^ a₀ * x w) 0 = y_a0)
    (s : Fin M → ℕ) (hs : ∀ u : Fin M, s u ≤ ell) {r : ℕ} (hr : r < L) :
    let β := (b : ℝ) / a
    let y (w : Ω) := rounded β α (x w)
    let x' (w : Ω) := β ^ a₀ * x w
    let e' (w : Ω) := error a b (rounded β α (x' w))
    let P := Fintype.piFinset (fun _ : Fin M => F_macro)
    let Q := productMass (fun _ : Fin M => q_macro)
    let X := shiftedCopies ha hab hc hα y_a0 m x' (M := M)
    (M : ℝ) * klPenalizedEntropy F_macro q_macro
        (fun w (j : Fin m) => e' w j.val)
        (fun w (j : Fin m) => env w ⟨a₀ + j.val, by omega⟩)
        (bernoulliProductMass p₀ m) ≤
      (M : ℝ) * (∑ j ∈ Ico (m - ell) m,
        condEntropy F_macro q_macro (fun w => e' w j) (fun w (k : Fin j) => e' w k.val)) +
      2 * (M : ℝ) * (L : ℝ) * Real.log ((errorAlphabet (a + b)).card : ℝ) +
      (∑ t ∈ offsetWindowStarts m L r,
        let subHist (z : Fin M → Ω) (u : Fin M) (j : Fin t) := shiftedDigit (s u) (e' (z u)) j.val
        let subErr (z : Fin M → Ω) (u : Fin M) (j : Fin L) := shiftedDigit (s u) (e' (z u)) (t + j.val)
        let subY (z : Fin M → Ω) (j : Fin (L + 1)) := ∑ u : Fin M, rounded β α (X s z u) (t + j.val)
        ∑ hv ∈ P.image subHist, condEntropy (P.filter (fun z => subHist z = hv)) Q subErr subY) +
      (∑ t ∈ offsetWindowStarts m L r,
        let subHist (z : Fin M → Ω) (u : Fin M) (j : Fin t) := shiftedDigit (s u) (e' (z u)) j.val
        let W_sub (p : (Fin M → Ω) × (Fin L → Bool)) := subwindowAggWord a b a₀ R₀ t s y env p.1 p.2
        let Y_sub (p : (Fin M → Ω) × (Fin L → Bool)) (j : Fin (L + 1)) :=
          ∑ u : Fin M, rounded β α (X s p.1 u) (t + j.val)
        ∑ hv ∈ P.image subHist,
          let P_H := P.filter (fun z => subHist z = hv)
          let P_H_aug := P_H ×ˢ (univ : Finset (Fin L → Bool))
          let Q_aug (p : (Fin M → Ω) × (Fin L → Bool)) := Q p.1 * bernoulliProductMass p₀ L p.2
          ∑ w ∈ (P_H_aug.image W_sub).filter (fun w => wordTrueFrac w ≤ d₀),
            entropy (P_H_aug.filter (fun p => W_sub p = w)) Q_aug Y_sub) +
      (∑ t ∈ offsetWindowStarts m L r,
        let subHist (z : Fin M → Ω) (u : Fin M) (j : Fin t) := shiftedDigit (s u) (e' (z u)) j.val
        let subErr (z : Fin M → Ω) (u : Fin M) (j : Fin L) := shiftedDigit (s u) (e' (z u)) (t + j.val)
        let W_sub (p : (Fin M → Ω) × (Fin L → Bool)) := subwindowAggWord a b a₀ R₀ t s y env p.1 p.2
        ∑ hv ∈ P.image subHist,
          let P_H := P.filter (fun z => subHist z = hv)
          let m_H := ∑ z ∈ P_H, Q z
          let Q_H (z : Fin M → Ω) := Q z / m_H
          let P_H_aug := P_H ×ˢ (univ : Finset (Fin L → Bool))
          let Q_aug (p : (Fin M → Ω) × (Fin L → Bool)) := Q p.1 * bernoulliProductMass p₀ L p.2
          ∑ p ∈ P_H_aug.filter (fun p => ¬ (wordTrueFrac (W_sub p) ≤ d₀)),
            Q_aug p * (-Real.log (outputMass P_H Q_H subErr (subErr p.1)))) := by
  intro β y x' e' P Q X
  have hQ (z : Fin M → Ω) (hz : z ∈ P) : 0 ≤ Q z := prodMass_nonneg F_macro q_macro hq hz
  have hQ₁ : ∑ z ∈ P, Q z = 1 := (sum_prodMass F_macro q_macro).trans (by rw [hq₁, one_pow])
  have hπL_pos := bernoulliProductMass_pos hp₀ hp₀1 L
  have hπL_sum := sum_bernoulliProductMass p₀ L
  have heJ (w : Ω) (j : ℕ) : e' w j ∈ errorAlphabet (a + b) := by
    have h := abs_error_le (b := b) ha.ne' (x := x' w) hα j
    have hh : |(e' w j : ℝ)| ≤ (a : ℝ) + b :=
      h.trans (mul_le_of_le_one_left (by positivity) (by norm_num))
    exact mem_Icc.mpr (abs_le.mp (by exact_mod_cast hh))
  have h0J : (0 : ℤ) ∈ errorAlphabet (a + b) := mem_Icc.mpr ⟨by simp, by positivity⟩
  have hshJ (z : Fin M → Ω) (u : Fin M) (j : ℕ) : shiftedDigit (s u) (e' (z u)) j ∈ errorAlphabet (a + b) := by
    unfold shiftedDigit; split_ifs; exacts [h0J, heJ (z u) _]
  have hlogJ_nn : 0 ≤ Real.log ((errorAlphabet (a + b)).card : ℝ) :=
    Real.log_nonneg (by exact_mod_cast card_pos.mpr ⟨0, h0J⟩)
  -- Step 1: Per-copy tail split at `m - s u`.
  have hcopy_split (u : Fin M) :
      klPenalizedEntropy F_macro q_macro
          (fun w (j : Fin m) => e' w j.val)
          (fun w (j : Fin m) => env w ⟨a₀ + j.val, by omega⟩)
          (bernoulliProductMass p₀ m) ≤
        klPenalizedEntropy F_macro q_macro
          (fun w (j : Fin (m - s u)) => e' w j.val)
          (fun w (j : Fin (m - s u)) => env w ⟨a₀ + j.val, by omega⟩)
          (bernoulliProductMass p₀ (m - s u)) +
        ∑ j ∈ Ico (m - ell) m,
          condEntropy F_macro q_macro (fun w => e' w j) (fun w (k : Fin j) => e' w k.val) := by
    have hsu_m : s u ≤ m := (hs u).trans hell
    let k₀ := m - s u
    have hsplit_eq :
        klPenalizedEntropy F_macro q_macro
            (fun w (j : Fin m) => e' w j.val)
            (fun w (j : Fin m) => env w ⟨a₀ + j.val, by omega⟩)
            (bernoulliProductMass p₀ m) =
        klPenalizedEntropy F_macro q_macro
            (fun w => ((fun j : Fin k₀ => e' w j.val), (fun j : Fin (s u) => e' w (k₀ + j.val))))
            (fun w => ((fun j : Fin k₀ => env w ⟨a₀ + j.val, by omega⟩),
              (fun j : Fin (s u) => env w ⟨a₀ + (k₀ + j.val), by omega⟩)))
            (fun e => bernoulliProductMass p₀ k₀ e.1 * bernoulliProductMass p₀ (s u) e.2) := by
      unfold klPenalizedEntropy
      congr 1
      · refine entropy_eq_of_same_information F_macro q_macro _ _ hq fun w₁ _ w₂ _ => ?_
        simp only [Prod.mk.injEq, funext_iff]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨⟨fun j => h1 ⟨j.val, by omega⟩, fun j => h1 ⟨k₀ + j.val, by omega⟩⟩,
            fun j => h2 ⟨j.val, by omega⟩, fun j => h2 ⟨k₀ + j.val, by omega⟩⟩
        · rintro ⟨⟨h1a, h1b⟩, h2a, h2b⟩
          refine ⟨fun j => ?_, fun j => ?_⟩
          · by_cases hj : j.val < k₀
            · exact h1a ⟨j.val, hj⟩
            · have := h1b ⟨j.val - k₀, by omega⟩
              have hidx : k₀ + (j.val - k₀) = j.val := by omega
              rwa [hidx] at this
          · by_cases hj : j.val < k₀
            · exact h2a ⟨j.val, hj⟩
            · have := h2b ⟨j.val - k₀, by omega⟩
              have hidx : a₀ + (k₀ + (j.val - k₀)) = a₀ + j.val := by omega
              convert this using 2 <;> exact Fin.ext (by dsimp; omega)
      · refine sum_congr rfl fun w _ => ?_
        congr 1
        dsimp only
        unfold bernoulliProductMass
        have hrew1 : (∏ j : Fin m, if env w ⟨a₀ + j.val, by omega⟩ then p₀ else 1 - p₀) =
            ∏ j ∈ range m, if h : j < m then (if env w ⟨a₀ + j, by omega⟩ then p₀ else 1 - p₀) else 1 := by
          rw [← Fin.prod_univ_eq_prod_range]
          exact prod_congr rfl fun j _ => by rw [dif_pos j.isLt]
        rw [hrew1, ← prod_range_mul_prod_Ico _ (show k₀ ≤ m by omega)]
        congr 1
        refine congrArg₂ (HMul.hMul (α := ℝ)) ?_ ?_
        · rw [← Fin.prod_univ_eq_prod_range]
          exact prod_congr rfl fun j _ => by rw [dif_pos (by omega)]
        · rw [show Ico k₀ m = (range (s u)).map (addLeftEmbedding k₀) by
              ext j; simp only [mem_Ico, mem_map, mem_range, addLeftEmbedding_apply]
              exact ⟨fun h => ⟨j - k₀, by omega, by omega⟩, fun ⟨t, ht, h⟩ => by omega⟩,
            prod_map, ← Fin.prod_univ_eq_prod_range]
          exact prod_congr rfl fun j _ => by simp only [addLeftEmbedding_apply]; rw [dif_pos (by omega)]
    have hsp := klPenalizedEntropy_split_two F_macro q_macro
      (fun w (j : Fin k₀) => e' w j.val) (fun w (j : Fin (s u)) => e' w (k₀ + j.val))
      (fun w (j : Fin k₀) => env w ⟨a₀ + j.val, by omega⟩)
      (fun w (j : Fin (s u)) => env w ⟨a₀ + (k₀ + j.val), by omega⟩)
      (bernoulliProductMass p₀ k₀) (bernoulliProductMass p₀ (s u))
      hq (bernoulliProductMass_pos hp₀ hp₀1 k₀) (bernoulliProductMass_pos hp₀ hp₀1 (s u))
    have htail_le :
        (∑ v ∈ F_macro.image (fun w (j : Fin k₀) => e' w j.val),
          klPenalizedEntropy (F_macro.filter (fun w => (fun j : Fin k₀ => e' w j.val) = v)) q_macro
            (fun w (j : Fin (s u)) => e' w (k₀ + j.val))
            (fun w (j : Fin (s u)) => env w ⟨a₀ + (k₀ + j.val), by omega⟩)
            (bernoulliProductMass p₀ (s u))) ≤
        ∑ j ∈ Ico (m - ell) m,
          condEntropy F_macro q_macro (fun w => e' w j) (fun w (k : Fin j) => e' w k.val) := by
      have h1 : (∑ v ∈ F_macro.image (fun w (j : Fin k₀) => e' w j.val),
            klPenalizedEntropy (F_macro.filter (fun w => (fun j : Fin k₀ => e' w j.val) = v)) q_macro
              (fun w (j : Fin (s u)) => e' w (k₀ + j.val))
              (fun w (j : Fin (s u)) => env w ⟨a₀ + (k₀ + j.val), by omega⟩)
              (bernoulliProductMass p₀ (s u))) ≤
          condEntropy F_macro q_macro
            (fun w (j : Fin (s u)) => e' w (k₀ + j.val))
            (fun w (j : Fin k₀) => e' w j.val) := by
        unfold condEntropy
        refine (sum_le_sum fun v _ => klPenalizedEntropy_le_entropy _ q_macro _ _ _
          (fun w hw => hq w (mem_filter.mp hw).1) (bernoulliProductMass_pos hp₀ hp₀1 (s u))
          (sum_bernoulliProductMass p₀ (s u))).trans_eq ?_
        refine sum_congr (by ext v; simp only [mem_image]) fun v _ => ?_
        congr 1; ext w; simp only [mem_filter]
      -- Telescope `H(e'[k₀..m) | e'[0..k₀)) = ∑ j ∈ Ico k₀ m, H(e' j | e'[0..j))`.
      have htel : condEntropy F_macro q_macro
            (fun w (j : Fin (s u)) => e' w (k₀ + j.val))
            (fun w (j : Fin k₀) => e' w j.val) =
          ∑ j ∈ Ico k₀ m, condEntropy F_macro q_macro (fun w => e' w j) (fun w (k : Fin j) => e' w k.val) := by
        have htot := entropy_joint F_macro q_macro
          (fun w (j : Fin (s u)) => e' w (k₀ + j.val))
          (fun w (j : Fin k₀) => e' w j.val) hq
        have hsame : entropy F_macro q_macro
            (fun w => ((fun j : Fin k₀ => e' w j.val), (fun j : Fin (s u) => e' w (k₀ + j.val)))) =
            entropy F_macro q_macro (fun w (j : Fin m) => e' w j.val) :=
          entropy_eq_of_same_information F_macro q_macro _ _ hq fun w₁ _ w₂ _ => by
            simp only [Prod.mk.injEq, funext_iff]
            constructor
            · rintro ⟨h1a, h1b⟩ j
              by_cases hj : j.val < k₀
              · exact h1a ⟨j.val, hj⟩
              · have := h1b ⟨j.val - k₀, by omega⟩
                have hidx : k₀ + (j.val - k₀) = j.val := by omega
                rwa [hidx] at this
            · intro h; exact ⟨fun j => h ⟨j.val, by omega⟩, fun j => h ⟨k₀ + j.val, by omega⟩⟩
        have hchain_n (N : ℕ) : entropy F_macro q_macro (fun w (j : Fin N) => e' w j.val) =
            ∑ j ∈ range N, condEntropy F_macro q_macro (fun w => e' w j) (fun w (k : Fin j) => e' w k.val) := by
          have h := condEntropy_prefix F_macro q_macro e' (fun _ => (0 : ℤ)) hq N
          have h0 : entropy F_macro q_macro (fun _ => (0 : ℤ)) = 0 := by
            refine le_antisymm ?_ (entropy_nonneg _ _ _ hq)
            have hc := entropy_le_log_card F_macro q_macro (fun _ => (0 : ℤ)) {0}
              (fun _ _ => mem_singleton_self _) hq
            simpa using hc
          have heq1 : condEntropy F_macro q_macro (fun w (j : Fin N) => e' w j.val) (fun _ => (0 : ℤ)) =
              entropy F_macro q_macro (fun w (j : Fin N) => e' w j.val) := by
            have hj := entropy_joint F_macro q_macro (fun w (j : Fin N) => e' w j.val) (fun _ => (0 : ℤ)) hq
            have hs : entropy F_macro q_macro (fun w => ((0 : ℤ), fun j : Fin N => e' w j.val)) =
                entropy F_macro q_macro (fun w (j : Fin N) => e' w j.val) :=
              entropy_eq_of_same_information F_macro q_macro _ _ hq fun _ _ _ _ => by simp
            linarith
          rw [← heq1, h]
          refine sum_congr rfl fun j _ => ?_
          have hdrop (f : Ω → ℤ) :
              condEntropy F_macro q_macro f (fun w => ((0 : ℤ), fun k : Fin j => e' w k.val)) =
              condEntropy F_macro q_macro f (fun w (k : Fin j) => e' w k.val) := by
            have hj1 := entropy_joint F_macro q_macro f (fun w => ((0 : ℤ), fun k : Fin j => e' w k.val)) hq
            have hj2 := entropy_joint F_macro q_macro f (fun w (k : Fin j) => e' w k.val) hq
            have hs1 : entropy F_macro q_macro (fun w => ((0 : ℤ), fun k : Fin j => e' w k.val)) =
                entropy F_macro q_macro (fun w (k : Fin j) => e' w k.val) :=
              entropy_eq_of_same_information F_macro q_macro _ _ hq fun _ _ _ _ => by simp
            have hs2 : entropy F_macro q_macro (fun w => (((0 : ℤ), fun k : Fin j => e' w k.val), f w)) =
                entropy F_macro q_macro (fun w => ((fun k : Fin j => e' w k.val), f w)) :=
              entropy_eq_of_same_information F_macro q_macro _ _ hq fun _ _ _ _ => by simp
            linarith
          exact hdrop (fun w => e' w j)
        rw [hsame, hchain_n m, hchain_n k₀, ← sum_range_add_sum_Ico _ (show k₀ ≤ m by omega)] at htot
        linarith
      rw [htel] at h1
      refine h1.trans (sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => condEntropy_nonneg _ _ _ _ hq)
      intro j hj
      rw [mem_Ico] at hj ⊢
      have := hs u; omega
    rw [hsplit_eq]
    refine hsp.trans (add_le_add le_rfl (le_trans (le_of_eq ?_) htail_le))
    refine sum_congr (by ext v; simp only [mem_image]) fun v _ => ?_
    congr 1; ext w; simp only [mem_filter]
  -- Step 2: Sum `hcopy_split` over `u : Fin M` and identify the product `klPenalizedEntropy`
  -- with the shifted macro-window `klPenalizedEntropy` on `[0, m)`.
  let envOf (z : Fin M → Ω) (u : Fin M) (j : ℕ) : Bool :=
    if h : s u ≤ j ∧ a₀ + (j - s u) < n then env (z u) ⟨a₀ + (j - s u), h.2⟩ else false
  let actSet (t len : ℕ) : Finset (Fin (M * len)) := activeIdxSet s t len
  let actEnv (t len : ℕ) (z : Fin M → Ω) (k : Fin (actSet t len).card) : Bool :=
    activeEnvOf envOf s t len z k
  have hsum_copies_kl :
      (∑ u : Fin M, klPenalizedEntropy F_macro q_macro
          (fun w (j : Fin (m - s u)) => e' w j.val)
          (fun w (j : Fin (m - s u)) => env w ⟨a₀ + j.val, by omega⟩)
          (bernoulliProductMass p₀ (m - s u))) =
      klPenalizedEntropy P Q (fun z (j : Fin m) (u : Fin M) => shiftedDigit (s u) (e' (z u)) j.val)
        (actEnv 0 m) (bernoulliProductMass p₀ (actSet 0 m).card) :=
    klPenalizedEntropy_copies_eq_shifted ham hp₀ hp₀1 F_macro q_macro hq hq₁ e' env s
      (fun u => (hs u).trans hell)
  -- Step 3: Partition `[0, m)` at offset `r` into `q_cnt + 2` blocks:
  -- block `0`: `[0, min r m)`
  -- blocks `1 .. q_cnt`: complete subwindows `[r + k * L, r + (k + 1) * L)` (`k < q_cnt`)
  -- block `q_cnt + 1`: `[min (r + q_cnt * L) m, m)`
  let q_cnt : ℕ := (m - r) / L
  let K_blk : ℕ := q_cnt + 2
  let bp (i : ℕ) : ℕ :=
    if i = 0 then 0
    else if i ≤ q_cnt + 1 then min (r + (i - 1) * L) m
    else m
  have hbp0 : bp 0 = 0 := by simp [bp]
  have hbpK : bp K_blk = m := by dsimp [bp, K_blk]; split_ifs <;> omega
  have hbp_mono (i : ℕ) (hi : i < K_blk) : bp i ≤ bp (i + 1) := by
    dsimp [bp, K_blk] at hi ⊢
    split_ifs <;> try omega
    exact min_le_min_right m (Nat.add_le_add_left (Nat.mul_le_mul_right L (by omega)) r)
  have hblk_split := klPenalizedEntropy_split_blocks hp₀ hp₀1 P Q hQ
    (fun z j u => shiftedDigit (s u) (e' (z u)) j) envOf s K_blk bp hbp0 hbp_mono hbpK
  dsimp only [K_blk] at hblk_split
  -- Split `∑ i ∈ range (q_cnt + 2)` into `i = 0`, `i = k + 1` (`k < q_cnt`), and `i = q_cnt + 1`.
  have hrange_split (g : ℕ → ℝ) :
      (∑ i ∈ range (q_cnt + 2), g i) =
        g 0 + (∑ k ∈ range q_cnt, g (k + 1)) + g (q_cnt + 1) := by
    rw [sum_range_succ, sum_range_succ']
    ring
  rw [hrange_split] at hblk_split
  -- Bound block `0` (length `≤ L`) and block `q_cnt + 1` (length `≤ L`) by `M * L * log |J|` each.
  have hbd_block (t len : ℕ) (hlen : len ≤ L) :
      (∑ hv ∈ P.image (fun z (j : Fin t) (u : Fin M) => shiftedDigit (s u) (e' (z u)) j.val),
        klPenalizedEntropy (P.filter (fun z => (fun (j : Fin t) (u : Fin M) => shiftedDigit (s u) (e' (z u)) j.val) = hv)) Q
          (fun z (j : Fin len) (u : Fin M) => shiftedDigit (s u) (e' (z u)) (t + j.val))
          (actEnv t len) (bernoulliProductMass p₀ (actSet t len).card)) ≤
      (M : ℝ) * (L : ℝ) * Real.log ((errorAlphabet (a + b)).card : ℝ) := by
    calc
      _ ≤ ∑ hv ∈ P.image (fun z (j : Fin t) (u : Fin M) => shiftedDigit (s u) (e' (z u)) j.val),
            entropy (P.filter (fun z => (fun (j : Fin t) (u : Fin M) => shiftedDigit (s u) (e' (z u)) j.val) = hv)) Q
              (fun z (j : Fin len) (u : Fin M) => shiftedDigit (s u) (e' (z u)) (t + j.val)) :=
        sum_le_sum fun hv _ => klPenalizedEntropy_le_entropy _ Q _ _ _
          (fun z hz => hQ z (mem_filter.mp hz).1) (bernoulliProductMass_pos hp₀ hp₀1 _)
          (sum_bernoulliProductMass p₀ _)
      _ ≤ ∑ hv ∈ P.image (fun z (j : Fin t) (u : Fin M) => shiftedDigit (s u) (e' (z u)) j.val),
            (∑ z ∈ P.filter (fun z => (fun (j : Fin t) (u : Fin M) => shiftedDigit (s u) (e' (z u)) j.val) = hv), Q z) *
              ((M : ℝ) * (len : ℝ) * Real.log ((errorAlphabet (a + b)).card : ℝ)) := by
        refine sum_le_sum fun hv _ => ?_
        have hswap : entropy (P.filter (fun z => (fun (j : Fin t) (u : Fin M) => shiftedDigit (s u) (e' (z u)) j.val) = hv)) Q
              (fun z (j : Fin len) (u : Fin M) => shiftedDigit (s u) (e' (z u)) (t + j.val)) =
            entropy (P.filter (fun z => (fun (j : Fin t) (u : Fin M) => shiftedDigit (s u) (e' (z u)) j.val) = hv)) Q
              (fun z (u : Fin M) (j : Fin len) => shiftedDigit (s u) (e' (z u)) (t + j.val)) :=
          entropy_eq_of_same_information _ Q _ _ (fun z hz => hQ z (mem_filter.mp hz).1)
            fun _ _ _ _ => by simp only [funext_iff]; exact ⟨fun h u j => h j u, fun h j u => h u j⟩
        rw [hswap]
        exact entropy_shiftedErr_block_le _ Q (fun z hz => hQ z (mem_filter.mp hz).1) _
          fun z _ u j => hshJ z u (t + j.val)
      _ = (M : ℝ) * (len : ℝ) * Real.log ((errorAlphabet (a + b)).card : ℝ) := by
        rw [← sum_mul, sum_fiberwise_of_maps_to (fun z hz => mem_image_of_mem _ hz), hQ₁, one_mul]
      _ ≤ (M : ℝ) * (L : ℝ) * Real.log ((errorAlphabet (a + b)).card : ℝ) := by
        have hlenR : (len : ℝ) ≤ (L : ℝ) := by exact_mod_cast hlen
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) M) hlogJ_nn]
  have hleft_len : bp 1 - bp 0 ≤ L := by
    dsimp only [bp]
    rw [if_neg Nat.one_ne_zero, if_pos (Nat.succ_le_succ (Nat.zero_le _)), if_pos rfl]
    simp only [Nat.sub_self, zero_mul, add_zero, Nat.sub_zero]
    exact (min_le_left r m).trans hr.le
  have hright_len : bp (q_cnt + 2) - bp (q_cnt + 1) ≤ L := by
    dsimp only [bp]
    rw [if_neg (Nat.succ_ne_zero _), if_neg (Nat.not_succ_le_self _),
      if_neg (Nat.succ_ne_zero _), if_pos (le_refl _), Nat.add_sub_cancel]
    by_cases hrm : r ≤ m
    · have hqL : r + q_cnt * L ≤ m := by
        have := Nat.div_mul_le_self (m - r) L; dsimp only [q_cnt]; omega
      have hrem : m - (r + q_cnt * L) < L := by
        have h1 := Nat.div_add_mod (m - r) L
        have h2 := Nat.mod_lt (m - r) hL
        have h3 : q_cnt * L + (m - r) % L = m - r := by dsimp only [q_cnt]; linarith
        omega
      rw [min_eq_left hqL]; omega
    · rw [min_eq_right (by omega)]; omega
  have hbd_left := hbd_block (bp 0) (bp 1 - bp 0) hleft_len
  have hbd_right := hbd_block (bp (q_cnt + 1)) (bp (q_cnt + 2) - bp (q_cnt + 1)) hright_len
  -- Step 4: Bound each complete block `k < q_cnt` (`t = r + k * L`, `len = L`) by Term 1 + Term 2 + Term 3!
  have hcomplete_sum :
      (∑ k ∈ range q_cnt,
        ∑ hv ∈ P.image (fun z (j : Fin (bp (k + 1))) (u : Fin M) => shiftedDigit (s u) (e' (z u)) j.val),
          klPenalizedEntropy (P.filter (fun z => (fun (j : Fin (bp (k + 1))) (u : Fin M) => shiftedDigit (s u) (e' (z u)) j.val) = hv)) Q
            (fun z (j : Fin (bp (k + 2) - bp (k + 1))) (u : Fin M) => shiftedDigit (s u) (e' (z u)) (bp (k + 1) + j.val))
            (actEnv (bp (k + 1)) (bp (k + 2) - bp (k + 1)))
            (bernoulliProductMass p₀ (actSet (bp (k + 1)) (bp (k + 2) - bp (k + 1))).card)) ≤
      (∑ t ∈ offsetWindowStarts m L r,
        let subHist (z : Fin M → Ω) (u : Fin M) (j : Fin t) := shiftedDigit (s u) (e' (z u)) j.val
        let subErr (z : Fin M → Ω) (u : Fin M) (j : Fin L) := shiftedDigit (s u) (e' (z u)) (t + j.val)
        let subY (z : Fin M → Ω) (j : Fin (L + 1)) := ∑ u : Fin M, rounded β α (X s z u) (t + j.val)
        ∑ hv ∈ P.image subHist, condEntropy (P.filter (fun z => subHist z = hv)) Q subErr subY) +
      (∑ t ∈ offsetWindowStarts m L r,
        let subHist (z : Fin M → Ω) (u : Fin M) (j : Fin t) := shiftedDigit (s u) (e' (z u)) j.val
        let W_sub (p : (Fin M → Ω) × (Fin L → Bool)) := subwindowAggWord a b a₀ R₀ t s y env p.1 p.2
        let Y_sub (p : (Fin M → Ω) × (Fin L → Bool)) (j : Fin (L + 1)) :=
          ∑ u : Fin M, rounded β α (X s p.1 u) (t + j.val)
        ∑ hv ∈ P.image subHist,
          let P_H := P.filter (fun z => subHist z = hv)
          let P_H_aug := P_H ×ˢ (univ : Finset (Fin L → Bool))
          let Q_aug (p : (Fin M → Ω) × (Fin L → Bool)) := Q p.1 * bernoulliProductMass p₀ L p.2
          ∑ w ∈ (P_H_aug.image W_sub).filter (fun w => wordTrueFrac w ≤ d₀),
            entropy (P_H_aug.filter (fun p => W_sub p = w)) Q_aug Y_sub) +
      (∑ t ∈ offsetWindowStarts m L r,
        let subHist (z : Fin M → Ω) (u : Fin M) (j : Fin t) := shiftedDigit (s u) (e' (z u)) j.val
        let subErr (z : Fin M → Ω) (u : Fin M) (j : Fin L) := shiftedDigit (s u) (e' (z u)) (t + j.val)
        let W_sub (p : (Fin M → Ω) × (Fin L → Bool)) := subwindowAggWord a b a₀ R₀ t s y env p.1 p.2
        ∑ hv ∈ P.image subHist,
          let P_H := P.filter (fun z => subHist z = hv)
          let m_H := ∑ z ∈ P_H, Q z
          let Q_H (z : Fin M → Ω) := Q z / m_H
          let P_H_aug := P_H ×ˢ (univ : Finset (Fin L → Bool))
          let Q_aug (p : (Fin M → Ω) × (Fin L → Bool)) := Q p.1 * bernoulliProductMass p₀ L p.2
          ∑ p ∈ P_H_aug.filter (fun p => ¬ (wordTrueFrac (W_sub p) ≤ d₀)),
            Q_aug p * (-Real.log (outputMass P_H Q_H subErr (subErr p.1)))) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    have hinj_st : Set.InjOn (fun k => r + k * L) (↑(range q_cnt) : Set ℕ) := fun k₁ _ k₂ _ heq => by
      dsimp only at heq
      exact Nat.eq_of_mul_eq_mul_right hL (Nat.add_left_cancel heq)
    change _ ≤ ∑ t ∈ (range q_cnt).image (fun k => r + k * L), _
    rw [sum_image hinj_st]
    refine sum_le_sum fun k hk => ?_
    have hk_lt : k < q_cnt := mem_range.mp hk
    have hrm : r + (k + 1) * L ≤ m := by
      have h1 : (k + 1) * L ≤ q_cnt * L := Nat.mul_le_mul_right L hk_lt
      have h2 : q_cnt * L ≤ m - r := Nat.div_mul_le_self (m - r) L
      have h3 : r ≤ m := by
        by_contra hlt
        have : q_cnt = 0 := Nat.div_eq_of_lt (by omega)
        omega
      omega
    have hbp1 : bp (k + 1) = r + k * L := by
      dsimp only [bp]
      rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel, min_eq_left (by nlinarith)]
    have hbp2 : bp (k + 2) = r + (k + 1) * L := by
      dsimp only [bp]
      rw [if_neg (by omega), if_pos (by omega), show k + 2 - 1 = k + 1 by omega, min_eq_left hrm]
    have hdiffL : bp (k + 2) - bp (k + 1) = L := by rw [hbp1, hbp2, Nat.succ_mul]; omega
    let t := r + k * L
    have htL : t + L ≤ m := by dsimp [t]; rw [Nat.succ_mul] at hrm; omega
    -- Rewrite the LHS for `k` using `hbp1` and `hdiffL`.
    have hrewrite_k :
        (∑ hv ∈ P.image (fun z (j : Fin (bp (k + 1))) (u : Fin M) => shiftedDigit (s u) (e' (z u)) j.val),
          klPenalizedEntropy (P.filter (fun z => (fun (j : Fin (bp (k + 1))) (u : Fin M) => shiftedDigit (s u) (e' (z u)) j.val) = hv)) Q
            (fun z (j : Fin (bp (k + 2) - bp (k + 1))) (u : Fin M) => shiftedDigit (s u) (e' (z u)) (bp (k + 1) + j.val))
            (actEnv (bp (k + 1)) (bp (k + 2) - bp (k + 1)))
            (bernoulliProductMass p₀ (actSet (bp (k + 1)) (bp (k + 2) - bp (k + 1))).card)) =
        ∑ hv ∈ P.image (fun z (u : Fin M) (j : Fin t) => shiftedDigit (s u) (e' (z u)) j.val),
          klPenalizedEntropy (P.filter (fun z => (fun (u : Fin M) (j : Fin t) => shiftedDigit (s u) (e' (z u)) j.val) = hv)) Q
            (fun z (u : Fin M) (j : Fin L) => shiftedDigit (s u) (e' (z u)) (t + j.val))
            (actEnv t L) (bernoulliProductMass p₀ (actSet t L).card) := by
      have hgen {t₁ t₂ len₁ len₂ : ℕ} (ht : t₁ = t₂) (hl : len₁ = len₂) :
          (∑ hv ∈ P.image (fun z (j : Fin t₁) (u : Fin M) => shiftedDigit (s u) (e' (z u)) j.val),
            klPenalizedEntropy (P.filter (fun z => (fun (j : Fin t₁) (u : Fin M) => shiftedDigit (s u) (e' (z u)) j.val) = hv)) Q
              (fun z (j : Fin len₁) (u : Fin M) => shiftedDigit (s u) (e' (z u)) (t₁ + j.val))
              (actEnv t₁ len₁) (bernoulliProductMass p₀ (actSet t₁ len₁).card)) =
          ∑ hv ∈ P.image (fun z (j : Fin t₂) (u : Fin M) => shiftedDigit (s u) (e' (z u)) j.val),
            klPenalizedEntropy (P.filter (fun z => (fun (j : Fin t₂) (u : Fin M) => shiftedDigit (s u) (e' (z u)) j.val) = hv)) Q
              (fun z (j : Fin len₂) (u : Fin M) => shiftedDigit (s u) (e' (z u)) (t₂ + j.val))
              (actEnv t₂ len₂) (bernoulliProductMass p₀ (actSet t₂ len₂).card) := by
        subst ht; subst hl; rfl
      rw [hgen hbp1 hdiffL]
      refine sum_nbij (fun hv u j => hv j u) ?_ ?_ ?_ ?_
      · intro hv hhv
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hhv
        exact mem_image_of_mem _ hz
      · intro hv₁ _ hv₂ _ heq
        funext j u; exact congrFun (congrFun heq u) j
      · intro hv hhv
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hhv
        exact ⟨fun j u => shiftedDigit (s u) (e' (z u)) j.val, mem_image_of_mem _ hz, rfl⟩
      · intro hv _
        have hfilt : P.filter (fun z => (fun j u => shiftedDigit (s u) (e' (z u)) j.val) = hv) =
            P.filter (fun z => (fun u j => shiftedDigit (s u) (e' (z u)) j.val) = fun u j => hv j u) := by
          ext z; simp only [mem_filter, funext_iff]; exact ⟨fun ⟨h, hf⟩ => ⟨h, fun u j => hf j u⟩,
            fun ⟨h, hf⟩ => ⟨h, fun j u => hf u j⟩⟩
        rw [hfilt]
        exact klPenalizedEntropy_eq_of_same_V _ Q _ _ _ _
          (fun z hz => hQ z (mem_filter.mp hz).1)
          fun _ _ _ _ => by simp only [funext_iff]; exact ⟨fun h u j => h j u, fun h j u => h u j⟩
    rw [hrewrite_k]
    rw [← sum_add_distrib, ← sum_add_distrib]
    -- Fiberwise bound on `hv`: Equation (53) (`klPenalizedEntropy_le_condEntropy_agg_subset_unnorm`)
    -- followed by the three-term decomposition (`condEntropy_le_three_terms`)!
    refine sum_le_sum fun hv _ => ?_
    let subHist (z : Fin M → Ω) (u : Fin M) (j : Fin t) := shiftedDigit (s u) (e' (z u)) j.val
    let subErr (z : Fin M → Ω) (u : Fin M) (j : Fin L) := shiftedDigit (s u) (e' (z u)) (t + j.val)
    let subY (z : Fin M → Ω) (j : Fin (L + 1)) := ∑ u : Fin M, rounded β α (X s z u) (t + j.val)
    let W_sub (p : (Fin M → Ω) × (Fin L → Bool)) := subwindowAggWord a b a₀ R₀ t s y env p.1 p.2
    let Y_sub (p : (Fin M → Ω) × (Fin L → Bool)) (j : Fin (L + 1)) :=
      ∑ u : Fin M, rounded β α (X s p.1 u) (t + j.val)
    let P_H := P.filter (fun z => subHist z = hv)
    let m_H := ∑ z ∈ P_H, Q z
    let Q_H (z : Fin M → Ω) := Q z / m_H
    let P_H_aug := P_H ×ˢ (univ : Finset (Fin L → Bool))
    let Q_aug (p : (Fin M → Ω) × (Fin L → Bool)) := Q p.1 * bernoulliProductMass p₀ L p.2
    have hYsub_eq : Y_sub = fun p => subY p.1 := rfl
    have hQH_nn (z : Fin M → Ω) (hz : z ∈ P_H) : 0 ≤ Q z := hQ z (mem_filter.mp hz).1
    have hsel_mem (v : Fin M → Fin L → ℤ) (j : Fin L) (idx : Fin (M * L))
        (h : subwindowSelector M L R₀ t s v j = some idx) : idx ∈ actSet t L := by
      dsimp only [subwindowSelector] at h
      split_ifs at h with hne
      cases h
      rw [show actSet t L = activeIdxSet s t L from rfl, activeIdxSet, mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rw [Equiv.symm_apply_apply]
      exact (mem_filter.mp (Finset.min'_mem _ hne)).2.1
    have hact_eq (z : Fin M → Ω) (k : Fin (actSet t L).card) :
        actEnv t L z k = packSubwindowEnv a₀ t s env z
          ((Fintype.equivFinOfCardEq (Fintype.card_coe (actSet t L))).symm k).1 := rfl
    have hagg_eq (p : (Fin M → Ω) × (Fin L → Bool)) :
        aggEnv (subwindowSelector M L R₀ t s (subErr p.1)) (packSubwindowEnv a₀ t s env p.1) p.2 =
          W_sub p := by
      unfold W_sub subwindowAggWord
      congr 2
      funext u j
      exact shiftedDigit_rebase_eq_shiftedMacroError (t + j.val)
    have h53 := klPenalizedEntropy_le_condEntropy_agg_subset_unnorm hp₀ hp₀1 P_H Q subErr
      (packSubwindowEnv a₀ t s env) (actSet t L) (subwindowSelector M L R₀ t s)
      (subwindowSelector_injective M L R₀ t s) hsel_mem hQH_nn
    dsimp only at h53
    rw [show (fun z k => packSubwindowEnv a₀ t s env z
        ((Fintype.equivFinOfCardEq (Fintype.card_coe (actSet t L))).symm k).1) = actEnv t L from
        funext fun z => funext fun k => (hact_eq z k).symm,
      show (fun p : (Fin M → Ω) × (Fin L → Bool) =>
        aggEnv (subwindowSelector M L R₀ t s (subErr p.1)) (packSubwindowEnv a₀ t s env p.1) p.2) =
        W_sub from funext hagg_eq] at h53
    -- First establish the exact bound in terms of `P_H`, `subErr`, `subY`, `W_sub`, `Q_aug`.
    have hfiber :
        klPenalizedEntropy P_H Q subErr (actEnv t L) (bernoulliProductMass p₀ (actSet t L).card) ≤
          condEntropy P_H Q subErr subY +
            (∑ w ∈ (P_H_aug.image W_sub).filter (fun w => wordTrueFrac w ≤ d₀),
              entropy (P_H_aug.filter (fun p => W_sub p = w)) Q_aug Y_sub) +
            (∑ p ∈ P_H_aug.filter (fun p => ¬ wordTrueFrac (W_sub p) ≤ d₀),
              Q_aug p * (-Real.log (outputMass P_H Q_H subErr (subErr p.1)))) := by
      rw [hYsub_eq]
      by_cases hmH : m_H = 0
      · have hzero (z : Fin M → Ω) (hz : z ∈ P_H) : Q z = 0 :=
          (sum_eq_zero_iff_of_nonneg hQH_nn).mp hmH z hz
        have hce0 : condEntropy P_H_aug Q_aug (fun p => subErr p.1) W_sub = 0 := by
          refine le_antisymm ?_ (condEntropy_nonneg _ _ _ _ fun p hp =>
            mul_nonneg (hQH_nn p.1 (mem_product.mp hp).1) (hπL_pos p.2).le)
          have hzero_filter (p₁ p₂ : ((Fin M → Ω) × (Fin L → Bool)) → Prop)
              [DecidablePred p₁] [DecidablePred p₂] :
              ∑ x ∈ (P_H_aug.filter p₁).filter p₂, Q_aug x = 0 :=
            sum_eq_zero fun p hp => by
              dsimp only [Q_aug]
              rw [hzero p.1 (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1, zero_mul]
          unfold condEntropy
          refine sum_nonpos fun w _ => ?_
          unfold entropy massEntropy outputMass
          refine (sum_eq_zero fun v _ => ?_).le
          rw [hzero_filter]
          simp
        have hterm1_nn : 0 ≤ condEntropy P_H Q subErr subY := condEntropy_nonneg _ _ _ _ hQH_nn
        have hterm2_nn : 0 ≤ ∑ w ∈ (P_H_aug.image W_sub).filter (fun w => wordTrueFrac w ≤ d₀),
            entropy (P_H_aug.filter (fun p => W_sub p = w)) Q_aug (fun p => subY p.1) :=
          sum_nonneg fun w _ => entropy_nonneg _ _ _ fun p hp =>
            mul_nonneg (hQH_nn p.1 (mem_product.mp (mem_filter.mp hp).1).1) (hπL_pos p.2).le
        have hterm3_0 : (∑ p ∈ P_H_aug.filter (fun p => ¬ wordTrueFrac (W_sub p) ≤ d₀),
            Q_aug p * (-Real.log (outputMass P_H Q_H subErr (subErr p.1)))) = 0 :=
          sum_eq_zero fun p hp => by
            dsimp only [Q_aug]; rw [hzero p.1 (mem_product.mp (mem_filter.mp hp).1).1, zero_mul, zero_mul]
        have hrhs : 0 ≤ condEntropy P_H Q subErr subY +
            (∑ w ∈ (P_H_aug.image W_sub).filter (fun w => wordTrueFrac w ≤ d₀),
              entropy (P_H_aug.filter (fun p => W_sub p = w)) Q_aug (fun p => subY p.1)) +
            (∑ p ∈ P_H_aug.filter (fun p => ¬ wordTrueFrac (W_sub p) ≤ d₀),
              Q_aug p * (-Real.log (outputMass P_H Q_H subErr (subErr p.1)))) := by
          rw [hterm3_0]; linarith only [hterm1_nn, hterm2_nn]
        exact (h53.trans_eq hce0).trans hrhs
      · have hmH_pos : 0 < m_H := lt_of_le_of_ne (sum_nonneg hQH_nn) (Ne.symm hmH)
        let Q_H_aug (p : (Fin M → Ω) × (Fin L → Bool)) := Q_H p.1 * bernoulliProductMass p₀ L p.2
        have hQH_aug_nn : ∀ p ∈ P_H_aug, 0 ≤ Q_H_aug p := fun p hp =>
          mul_nonneg (div_nonneg (hQH_nn p.1 (mem_product.mp hp).1) hmH_pos.le) (hπL_pos p.2).le
        have hQH_aug_sum : ∑ p ∈ P_H_aug, Q_H_aug p = 1 := by
          dsimp only [P_H_aug, Q_H_aug, Q_H]
          rw [sum_product]
          dsimp only
          rw [← sum_mul_sum, ← sum_div, div_self hmH, hπL_sum, one_mul]
        have hdet : ∀ p₁ ∈ P_H_aug, ∀ p₂ ∈ P_H_aug, subErr p₁.1 = subErr p₂.1 → subY p₁.1 = subY p₂.1 := by
          intro p₁ hp₁ p₂ hp₂ herr
          funext j
          dsimp only [subY]
          refine sum_congr rfl fun u _ => ?_
          have h1H : p₁.1 ∈ P_H := (mem_product.mp hp₁).1
          have h2H : p₂.1 ∈ P_H := (mem_product.mp hp₂).1
          have h1u : p₁.1 u ∈ F_macro := Fintype.mem_piFinset.mp (mem_filter.mp h1H).1 u
          have h2u : p₂.1 u ∈ F_macro := Fintype.mem_piFinset.mp (mem_filter.mp h2H).1 u
          have h0 : rounded β α (X s p₁.1 u) 0 = rounded β α (X s p₂.1 u) 0 :=
            rounded_shiftedStart_zero_eq ha hab hc hα (hx (p₁.1 u) h1u) (hx (p₂.1 u) h2u)
          have herr_all (i : ℕ) (hi : i < t + j.val) :
              error a b (rounded β α (X s p₁.1 u)) i = error a b (rounded β α (X s p₂.1 u)) i := by
            have he1 := error_shiftedStart (s := s u) (m := m) (j := i) ha hab hc hα (hx (p₁.1 u) h1u) (by omega)
            have he2 := error_shiftedStart (s := s u) (m := m) (j := i) ha hab hc hα (hx (p₂.1 u) h2u) (by omega)
            dsimp only [X, shiftedCopies, β] at he1 he2 ⊢
            rw [he1, he2]
            by_cases hit : i < t
            · have hhv := (mem_filter.mp h1H).2.trans (mem_filter.mp h2H).2.symm
              exact congrFun (congrFun hhv u) ⟨i, hit⟩
            · have hiL : i - t < L := by omega
              have he := congrFun (congrFun herr u) ⟨i - t, hiL⟩
              have hidx : t + (i - t) = i := by omega
              dsimp only [subErr] at he
              rwa [hidx] at he
          exact intOrbit_eq_of_errors ha h0 herr_all (t + j.val) le_rfl
        have h3 := condEntropy_le_three_terms P_H_aug Q_H_aug (fun p => subErr p.1)
          (fun p => subY p.1) W_sub (fun w => ¬ wordTrueFrac w ≤ d₀) hQH_aug_nn hQH_aug_sum hdet
        have hmul := mul_le_mul_of_nonneg_left h3 hmH_pos.le
        have hscaleAug : (fun p => m_H * Q_H_aug p) = Q_aug := funext fun p => by
          dsimp only [Q_H_aug, Q_H, Q_aug]; rw [← mul_assoc, mul_div_cancel₀ _ hmH]
        have hLHS_sc : m_H * condEntropy P_H_aug Q_H_aug (fun p => subErr p.1) W_sub =
            condEntropy P_H_aug Q_aug (fun p => subErr p.1) W_sub := by
          unfold condEntropy; rw [mul_sum]
          exact sum_congr rfl fun w _ => by rw [← entropy_scale, hscaleAug]
        have hT1_sc : m_H * condEntropy P_H_aug Q_H_aug (fun p => subErr p.1) (fun p => subY p.1) =
            condEntropy P_H Q subErr subY := by
          have hsc : m_H * condEntropy P_H_aug Q_H_aug (fun p => subErr p.1) (fun p => subY p.1) =
              condEntropy P_H_aug Q_aug (fun p => subErr p.1) (fun p => subY p.1) := by
            unfold condEntropy; rw [mul_sum]
            exact sum_congr rfl fun y' _ => by rw [← entropy_scale, hscaleAug]
          rw [hsc]
          exact condEntropy_prod_ignore_right P_H Q (bernoulliProductMass p₀ L) subErr subY
            (fun r_sub => (hπL_pos r_sub).le) hπL_sum
        have hmass (p : (Fin M → Ω) × (Fin L → Bool)) :
            outputMass P_H_aug Q_H_aug (fun q => subErr q.1) (subErr p.1) =
              outputMass P_H Q_H subErr (subErr p.1) := by
          unfold outputMass
          calc
            _ = ∑ w ∈ (P_H.filter (fun z => subErr z = subErr p.1)) ×ˢ (univ : Finset (Fin L → Bool)), Q_H_aug w :=
              sum_congr (by ext ⟨z, r_sub⟩; simp [P_H_aug]) fun _ _ => rfl
            _ = ∑ z ∈ P_H.filter (fun z => subErr z = subErr p.1), Q_H z := by
              rw [sum_product]; dsimp only [Q_H_aug]; rw [← sum_mul_sum, hπL_sum, mul_one]
            _ = _ := sum_congr (by ext z; simp) fun _ _ => rfl
        rw [hLHS_sc, mul_add, mul_add, hT1_sc] at hmul
        refine h53.trans (hmul.trans_eq ?_)
        congr 1
        · congr 1
          rw [mul_sum]
          refine sum_congr (by ext w; simp) fun w _ => ?_
          rw [← entropy_scale, hscaleAug]
          exact congrArg (fun S => entropy S Q_aug (fun p => subY p.1)) (by ext p; simp)
        · rw [mul_sum]
          refine sum_congr (by ext p; simp) fun p _ => ?_
          rw [hmass p, ← mul_assoc, congrFun hscaleAug p]
    exact hfiber
  -- Combine Steps 1–4!
  have hsum_step1 := sum_le_sum fun u (_ : u ∈ (univ : Finset (Fin M))) => hcopy_split u
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_add_distrib,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_copies_kl] at hsum_step1
  have hblk_comb :
      klPenalizedEntropy P Q (fun z (j : Fin m) (u : Fin M) => shiftedDigit (s u) (e' (z u)) j.val)
        (actEnv 0 m) (bernoulliProductMass p₀ (actSet 0 m).card) ≤
      2 * (M : ℝ) * (L : ℝ) * Real.log ((errorAlphabet (a + b)).card : ℝ) +
      (∑ t ∈ offsetWindowStarts m L r,
        let subHist (z : Fin M → Ω) (u : Fin M) (j : Fin t) := shiftedDigit (s u) (e' (z u)) j.val
        let subErr (z : Fin M → Ω) (u : Fin M) (j : Fin L) := shiftedDigit (s u) (e' (z u)) (t + j.val)
        let subY (z : Fin M → Ω) (j : Fin (L + 1)) := ∑ u : Fin M, rounded β α (X s z u) (t + j.val)
        ∑ hv ∈ P.image subHist, condEntropy (P.filter (fun z => subHist z = hv)) Q subErr subY) +
      (∑ t ∈ offsetWindowStarts m L r,
        let subHist (z : Fin M → Ω) (u : Fin M) (j : Fin t) := shiftedDigit (s u) (e' (z u)) j.val
        let W_sub (p : (Fin M → Ω) × (Fin L → Bool)) := subwindowAggWord a b a₀ R₀ t s y env p.1 p.2
        let Y_sub (p : (Fin M → Ω) × (Fin L → Bool)) (j : Fin (L + 1)) :=
          ∑ u : Fin M, rounded β α (X s p.1 u) (t + j.val)
        ∑ hv ∈ P.image subHist,
          let P_H := P.filter (fun z => subHist z = hv)
          let P_H_aug := P_H ×ˢ (univ : Finset (Fin L → Bool))
          let Q_aug (p : (Fin M → Ω) × (Fin L → Bool)) := Q p.1 * bernoulliProductMass p₀ L p.2
          ∑ w ∈ (P_H_aug.image W_sub).filter (fun w => wordTrueFrac w ≤ d₀),
            entropy (P_H_aug.filter (fun p => W_sub p = w)) Q_aug Y_sub) +
      (∑ t ∈ offsetWindowStarts m L r,
        let subHist (z : Fin M → Ω) (u : Fin M) (j : Fin t) := shiftedDigit (s u) (e' (z u)) j.val
        let subErr (z : Fin M → Ω) (u : Fin M) (j : Fin L) := shiftedDigit (s u) (e' (z u)) (t + j.val)
        let W_sub (p : (Fin M → Ω) × (Fin L → Bool)) := subwindowAggWord a b a₀ R₀ t s y env p.1 p.2
        ∑ hv ∈ P.image subHist,
          let P_H := P.filter (fun z => subHist z = hv)
          let m_H := ∑ z ∈ P_H, Q z
          let Q_H (z : Fin M → Ω) := Q z / m_H
          let P_H_aug := P_H ×ˢ (univ : Finset (Fin L → Bool))
          let Q_aug (p : (Fin M → Ω) × (Fin L → Bool)) := Q p.1 * bernoulliProductMass p₀ L p.2
          ∑ p ∈ P_H_aug.filter (fun p => ¬ (wordTrueFrac (W_sub p) ≤ d₀)),
            Q_aug p * (-Real.log (outputMass P_H Q_H subErr (subErr p.1)))) := by
    have hdec_blk (t len : ℕ) (S_img : Finset (Fin t → Fin M → ℤ))
        (himg : S_img = P.image (fun z (j : Fin t) (u : Fin M) => shiftedDigit (s u) (e' (z u)) j.val))
        (f_filt : (Fin t → Fin M → ℤ) → Finset (Fin M → Ω))
        (hfilt : ∀ hv, f_filt hv = P.filter (fun z => (fun (j : Fin t) (u : Fin M) => shiftedDigit (s u) (e' (z u)) j.val) = hv)) :
        (∑ hv ∈ S_img,
          klPenalizedEntropy (f_filt hv) Q
            (fun z (j : Fin len) (u : Fin M) => shiftedDigit (s u) (e' (z u)) (t + j.val))
            (actEnv t len) (bernoulliProductMass p₀ (actSet t len).card)) =
        ∑ hv ∈ P.image (fun z (j : Fin t) (u : Fin M) => shiftedDigit (s u) (e' (z u)) j.val),
          klPenalizedEntropy (P.filter (fun z => (fun (j : Fin t) (u : Fin M) => shiftedDigit (s u) (e' (z u)) j.val) = hv)) Q
            (fun z (j : Fin len) (u : Fin M) => shiftedDigit (s u) (e' (z u)) (t + j.val))
            (actEnv t len) (bernoulliProductMass p₀ (actSet t len).card) := by
      refine sum_congr himg fun hv _ => by rw [hfilt hv]
    have h1 := add_le_add (add_le_add hbd_left hcomplete_sum) hbd_right
    refine hblk_split.trans ((le_of_eq ?_).trans (h1.trans_eq (by ring)))
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · exact hdec_blk (bp 0) (bp 1 - bp 0) _ (by ext hv; simp only [mem_image]) _
        (fun hv => by ext z; simp only [mem_filter])
    · refine sum_congr rfl fun k _ => ?_
      exact hdec_blk (bp (k + 1)) (bp (k + 2) - bp (k + 1)) _ (by ext hv; simp only [mem_image]) _
        (fun hv => by ext z; simp only [mem_filter])
    · exact hdec_blk (bp (q_cnt + 1)) (bp (q_cnt + 2) - bp (q_cnt + 1)) _ (by ext hv; simp only [mem_image]) _
        (fun hv => by ext z; simp only [mem_filter])
  linarith only [hsum_step1, hblk_comb]

/-! ### Part 4: Full single macro-window bound (combining Phases 1–4 + the finite-window estimate (C)) -/

/-- Elementary monotonicity: `log (L + 2) / L ≤ log (L_min + 2) / L_min` for `1 ≤ L_min ≤ L`. -/
private theorem log_add_two_div_antitone {L_min L : ℕ} (hLmin : 0 < L_min) (hL_ge : L_min ≤ L) :
    Real.log ((L : ℝ) + 2) / (L : ℝ) ≤ Real.log ((L_min : ℝ) + 2) / (L_min : ℝ) := by
  have hLminR : (0 : ℝ) < (L_min : ℝ) := Nat.cast_pos.mpr hLmin
  have hLposR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (hLmin.trans_le hL_ge)
  have hL_geR : (L_min : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
  have hLmin1 : (1 : ℝ) ≤ (L_min : ℝ) := by exact_mod_cast hLmin
  have hlog_ge1 : 1 ≤ Real.log ((L_min : ℝ) + 2) := by
    have h16 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6 : ℝ) := by
      have h := Real.add_one_le_exp (-1 / 6 : ℝ); linarith
    have hpow : (5 / 6 : ℝ) ^ (6 : ℕ) ≤ Real.exp (-1 : ℝ) := by
      calc
        (5 / 6 : ℝ) ^ (6 : ℕ) ≤ (Real.exp (-1 / 6 : ℝ)) ^ (6 : ℕ) :=
          pow_le_pow_left₀ (by norm_num) h16 6
        _ = Real.exp ((6 : ℕ) * (-1 / 6 : ℝ)) := (Real.exp_nat_mul (-1 / 6 : ℝ) 6).symm
        _ = Real.exp (-1 : ℝ) := by congr 1; norm_num
    have he3 : Real.exp 1 < 3 := by
      rw [Real.exp_neg] at hpow
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < (5 / 6 : ℝ) ^ (6 : ℕ)) hpow
      rw [inv_inv] at hinv
      exact hinv.trans_lt (by norm_num)
    have h1 := Real.log_le_log (Real.exp_pos 1)
      (he3.le.trans (show (3 : ℝ) ≤ (L_min : ℝ) + 2 by linarith))
    rwa [Real.log_exp] at h1
  have hrat : ((L : ℝ) + 2) / ((L_min : ℝ) + 2) ≤ (L : ℝ) / (L_min : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hLminR]
    nlinarith
  have hlog_rat : Real.log (((L : ℝ) + 2) / ((L_min : ℝ) + 2)) ≤ (L : ℝ) / (L_min : ℝ) - 1 :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  rw [Real.log_div (by positivity) (by positivity)] at hlog_rat
  have hratio_ge1 : (1 : ℝ) ≤ (L : ℝ) / (L_min : ℝ) := (one_le_div hLminR).mpr hL_geR
  have hlog_le : Real.log ((L : ℝ) + 2) ≤ ((L : ℝ) / (L_min : ℝ)) * Real.log ((L_min : ℝ) + 2) := by
    have hmul : ((L : ℝ) / (L_min : ℝ) - 1) * 1 ≤ ((L : ℝ) / (L_min : ℝ) - 1) * Real.log ((L_min : ℝ) + 2) :=
      mul_le_mul_of_nonneg_left hlog_ge1 (sub_nonneg.mpr hratio_ge1)
    linarith
  rw [div_le_div_iff₀ hLposR hLminR]
  have hmul := mul_le_mul_of_nonneg_right hlog_le hLminR.le
  have hcancel : (L : ℝ) / (L_min : ℝ) * Real.log ((L_min : ℝ) + 2) * (L_min : ℝ) =
      Real.log ((L_min : ℝ) + 2) * (L : ℝ) := by field_simp [hLminR.ne']
  linarith

/-- Fixed-length `M`-scaled macro-window bound combining `klPenalizedEntropy_shifted_split_offset`
with Terms 1, 2, and 3 for a single window length `L ∈ [L_min, L_max]`. -/
private theorem macro_klPenalizedEntropy_fixed_L_le {Ω : Type*}
    {a b a₀ n m ell M R₀ K L L_min L_max : ℕ}
    (ha : 1 < a) (hab : a < b) (hc : a.Coprime b)
    (ham : a₀ + m ≤ n) (hell_le_m : ell ≤ m)
    (hLmin : 0 < L_min) (hL_ge : L_min ≤ L) (hL_le : L ≤ L_max)
    {G : Bool → ℝ → ℝ} (hG : ∀ b', Potential (G b'))
    {L_lip K_lip : ℝ≥0} (hL_lip : ∀ b', LipschitzWith L_lip (G b'))
    (hK_lip : ∀ b', LipschitzWith K_lip (deriv (G b')))
    {G_max : ℝ} (hGmax : 0 ≤ G_max) (hG_le : ∀ b' u, G b' u ≤ G_max)
    {d₀ p₀ ε δ ν B D_cand : ℝ}
    (_hd₀_pos : 0 < d₀) (hd₀ : d₀ < 1) (hp₀ : 0 < p₀) (hp₀d : p₀ < d₀ / 4)
    (hδ : 0 < δ) (hν : 1 ≤ ν) (hB : 0 ≤ B)
    (hη₁ : (ν ^ 2)⁻¹ ≤ 1 / 3) (hgap : (ν ^ 2)⁻¹ < (1 - ((b : ℝ) / a)⁻¹) / 3)
    {y_a0 : ℤ} {α : ℝ} (hα : α ∈ alphaInterval)
    (F_orig : Finset Ω) (p_orig x : Ω → ℝ) (env : Ω → Fin n → Bool)
    (hp : ∀ w ∈ F_orig, 0 ≤ p_orig w)
    (h₀ : ℤ × (Fin a₀ → ℤ))
    (hm₀ : 0 < ∑ u ∈ F_orig.filter (fun u =>
      (rounded ((b : ℝ) / a) α (x u) 0, errorHistory a b (rounded ((b : ℝ) / a) α (x u)) a₀) = h₀),
      p_orig u)
    (hx' : ∀ w ∈ F_orig.filter (fun u =>
      (rounded ((b : ℝ) / a) α (x u) 0, errorHistory a b (rounded ((b : ℝ) / a) α (x u)) a₀) = h₀),
      rounded ((b : ℝ) / a) α (((b : ℝ) / a) ^ a₀ * x w) 0 = y_a0)
    (hT1_r : ∀ r : ℕ,
      let β := (b : ℝ) / a
      let y (w : Ω) := rounded β α (x w)
      let x' (w : Ω) := β ^ a₀ * x w
      let e' (w : Ω) := error a b (rounded β α (x' w))
      let F_macro := F_orig.filter (fun u => (y u 0, errorHistory a b (y u) a₀) = h₀)
      let m₀ := ∑ u ∈ F_macro, p_orig u
      let q_macro (u : Ω) := p_orig u / m₀
      let P := Fintype.piFinset (fun _ : Fin M => F_macro)
      let Q := productMass (fun _ : Fin M => q_macro)
      let X := shiftedCopies (zero_lt_one.trans ha) hab hc hα y_a0 m x' (M := M)
      let k_bar := ∑ w ∈ F_macro, q_macro w * (eventCount a b (y w) a₀ m : ℝ)
      meanShifts ell M (fun s =>
        ∑ t ∈ offsetWindowStarts m L r,
          let subHist (z : Fin M → Ω) (u : Fin M) (j : Fin t) := shiftedDigit (s u) (e' (z u)) j.val
          let subErr (z : Fin M → Ω) (u : Fin M) (j : Fin L) := shiftedDigit (s u) (e' (z u)) (t + j.val)
          let subY (z : Fin M → Ω) (j : Fin (L + 1)) := ∑ u : Fin M, rounded β α (X s z u) (t + j.val)
          ∑ hv ∈ P.image subHist, condEntropy (P.filter (fun z => subHist z = hv)) Q subErr subY) ≤
        (M : ℝ) * ε * (k_bar + 1) +
          D_cand * ((M : ℝ) * ((M : ℝ) - 1) * (k_bar + 1) ^ 2 / ((ell : ℝ) + 1))) :
    let β := (b : ℝ) / a
    let C_ext := ((2 / 3 : ℝ) * (a + b) / ((b : ℝ) - a)) + (2 / 3 : ℝ) / (1 - β⁻¹)
    let C_res := (2 / 3 : ℝ) * (a + b) / ((b : ℝ) - a)
    let y (w : Ω) := rounded β α (x w)
    let x' (w : Ω) := β ^ a₀ * x w
    let e' (w : Ω) := error a b (rounded β α (x' w))
    let F_macro := F_orig.filter (fun u => (y u 0, errorHistory a b (y u) a₀) = h₀)
    let m₀ := ∑ u ∈ F_macro, p_orig u
    let q_macro (u : Ω) := p_orig u / m₀
    let P := Fintype.piFinset (fun _ : Fin M => F_macro)
    let Q := productMass (fun _ : Fin M => q_macro)
    let k_bar := ∑ w ∈ F_macro, q_macro w * (eventCount a b (y w) a₀ m : ℝ)
    let H_bar := ∑ w ∈ F_macro, q_macro w *
      ∑ i ∈ Ico a₀ (a₀ + m), truncSelfInfo a b n K B F_orig p_orig y i w
    let L_bar := ∑ w ∈ F_macro, q_macro w *
      ∑ i ∈ Ico a₀ (a₀ + m),
        (selfInfo a b F_orig p_orig y i w - truncSelfInfo a b n K B F_orig p_orig y i w)
    (M : ℝ) * klPenalizedEntropy F_macro q_macro
        (fun w (i : Fin m) => e' w i.val)
        (fun w (i : Fin m) => env w ⟨a₀ + i.val, by omega⟩)
        (bernoulliProductMass p₀ m) ≤
      (M : ℝ) * (∑ i ∈ Ico (m - ell) m,
        condEntropy F_macro q_macro (fun w => e' w i) (fun w (k : Fin i) => e' w k.val)) +
      2 * (M : ℝ) * (L_max : ℝ) * Real.log ((errorAlphabet (a + b)).card : ℝ) +
      ((M : ℝ) * ε * (k_bar + 1) +
        D_cand * ((M : ℝ) * ((M : ℝ) - 1) * (k_bar + 1) ^ 2 / ((ell : ℝ) + 1))) +
      ((M : ℝ) * (∑ w ∈ F_macro, q_macro w *
          orbitCost β G (fun i : Fin m => env w ⟨a₀ + i.val, by omega⟩) (x' w)) +
        (M : ℝ) * ((L_lip : ℝ) * ((2 / 3 : ℝ) / (1 - β⁻¹))) +
        2 * ν * ((M : ℝ) * ∑ w ∈ F_macro, q_macro w * (boundaryCount β α (ν ^ 2)⁻¹ (x' w) m : ℝ)) +
        ((K_lip : ℝ) + 16 * ν / (ν ^ 2)⁻¹) *
          ((M : ℝ) * ((M : ℝ) - 1) / 2 * (C_ext ^ 2 * (k_bar + 1) ^ 2 / ((ell : ℝ) + 1))) +
        2 * G_max * ((M : ℝ) * ((M : ℝ) - 1) / 2 * (((R₀ : ℝ) * k_bar) ^ 2 / ((ell : ℝ) + 1))) +
        (K_lip : ℝ) * (β⁻¹ ^ R₀ + (R₀ : ℝ) / (L_min : ℝ)) * C_res * ((M : ℝ) * (k_bar + 1)) +
        8 * (m : ℝ) * Real.exp (-ν) +
        (m : ℝ) * (((L_lip : ℝ) / (β - 1) + Real.log 3 + Real.log ((L_min : ℝ) + 2)) / (L_min : ℝ)) +
        meanShifts ell M (fun s => ∑ z ∈ P, Q z * ∑ r_full : Fin m → Bool, bernoulliProductMass p₀ m r_full *
          ((∑ r ∈ range L, ∑ t ∈ offsetWindowStarts m L r,
            let w_sub := subwindowAggWord a b a₀ R₀ t s y env z (sliceWordTotal t L r_full)
            if wordTrueFrac w_sub ≤ d₀ then normalWindowCost β G w_sub else 0) / (L : ℝ)))) +
      ((M : ℝ) * L_bar +
        (M : ℝ) * Real.exp (-binaryKL p₀ (d₀ / 4) * (L_min : ℝ)) * H_bar +
        (12 * (R₀ : ℝ) / d₀) * ((M : ℝ) * ((M : ℝ) - 1) / ((ell : ℝ) + 1)) * H_bar * k_bar +
        (M : ℝ) * B * (L_max : ℝ) +
        (2 * δ * (R₀ : ℝ) / d₀) * ((M : ℝ) * k_bar) +
        (M : ℝ) * B * (L : ℝ) * ∑ w ∈ F_macro, q_macro w *
          (macroMaxExceptionCard a b n K B F_orig p_orig y (env w) (d₀ / 4) δ L a₀ m w : ℝ)) := by
  intro β C_ext C_res y x' e' F_macro m₀ q_macro P Q k_bar H_bar L_bar
  let ha₀ : 0 < a := zero_lt_one.trans ha
  have haR : (0 : ℝ) < a := by exact_mod_cast ha₀
  have hβ : 1 < β := (one_lt_div haR).mpr (by exact_mod_cast hab)
  have hp₀1 : p₀ < 1 := by linarith only [hp₀d, hd₀]
  have hη : 0 < (ν ^ 2)⁻¹ := by positivity
  have hL_pos : 0 < L := hLmin.trans_le hL_ge
  have hLposR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hLminR : (0 : ℝ) < (L_min : ℝ) := Nat.cast_pos.mpr hLmin
  have hq : ∀ w ∈ F_macro, 0 ≤ q_macro w := fun w hw =>
    div_nonneg (hp w (mem_filter.mp hw).1) hm₀.le
  have hq₁ : ∑ w ∈ F_macro, q_macro w = 1 := by
    dsimp only [q_macro]; rw [← sum_div, div_self hm₀.ne']
  have hkbar_nn : 0 ≤ k_bar := sum_nonneg fun w hw => mul_nonneg (hq w hw) (Nat.cast_nonneg _)
  have hHbar_nn : 0 ≤ H_bar := sum_nonneg fun w hw => mul_nonneg (hq w hw) (sum_nonneg fun i _ =>
    truncSelfInfo_nonneg a b n K hB F_orig p_orig y hp i w)
  have h0J : (0 : ℤ) ∈ errorAlphabet (a + b) := mem_Icc.mpr ⟨by simp, by positivity⟩
  have hlogJ_nn : 0 ≤ Real.log ((errorAlphabet (a + b)).card : ℝ) :=
    Real.log_nonneg (by exact_mod_cast card_pos.mpr ⟨0, h0J⟩)
  -- Name the three subwindow sums so `meanShifts` rewrites are instantaneous.
  let T1_fn (s : Fin M → ℕ) (r : ℕ) : ℝ :=
    ∑ t ∈ offsetWindowStarts m L r,
      let subHist (z : Fin M → Ω) (u : Fin M) (i : Fin t) := shiftedDigit (s u) (e' (z u)) i.val
      let subErr (z : Fin M → Ω) (u : Fin M) (i : Fin L) := shiftedDigit (s u) (e' (z u)) (t + i.val)
      let subY (z : Fin M → Ω) (i : Fin (L + 1)) :=
        ∑ u : Fin M, rounded β α (shiftedCopies ha₀ hab hc hα y_a0 m x' s z u) (t + i.val)
      ∑ hv ∈ P.image subHist, condEntropy (P.filter (fun z => subHist z = hv)) Q subErr subY
  let T2_fn (s : Fin M → ℕ) (r : ℕ) : ℝ :=
    ∑ t ∈ offsetWindowStarts m L r,
      let subHist (z : Fin M → Ω) (u : Fin M) (i : Fin t) := shiftedDigit (s u) (e' (z u)) i.val
      let W_sub (p : (Fin M → Ω) × (Fin L → Bool)) := subwindowAggWord a b a₀ R₀ t s y env p.1 p.2
      let Y_sub (p : (Fin M → Ω) × (Fin L → Bool)) (i : Fin (L + 1)) :=
        ∑ u : Fin M, rounded β α (shiftedCopies ha₀ hab hc hα y_a0 m x' s p.1 u) (t + i.val)
      ∑ hv ∈ P.image subHist,
        let P_H := P.filter (fun z => subHist z = hv)
        let P_H_aug := P_H ×ˢ (univ : Finset (Fin L → Bool))
        let Q_aug (p : (Fin M → Ω) × (Fin L → Bool)) := Q p.1 * bernoulliProductMass p₀ L p.2
        ∑ w ∈ (P_H_aug.image W_sub).filter (fun w => wordTrueFrac w ≤ d₀),
          entropy (P_H_aug.filter (fun p => W_sub p = w)) Q_aug Y_sub
  let T3_fn (s : Fin M → ℕ) (r : ℕ) : ℝ :=
    ∑ t ∈ offsetWindowStarts m L r,
      let subHist (z : Fin M → Ω) (u : Fin M) (i : Fin t) := shiftedDigit (s u) (e' (z u)) i.val
      let subErr (z : Fin M → Ω) (u : Fin M) (i : Fin L) := shiftedDigit (s u) (e' (z u)) (t + i.val)
      let W_sub (p : (Fin M → Ω) × (Fin L → Bool)) := subwindowAggWord a b a₀ R₀ t s y env p.1 p.2
      ∑ hv ∈ P.image subHist,
        let P_H := P.filter (fun z => subHist z = hv)
        let m_H := ∑ z ∈ P_H, Q z
        let Q_H (z : Fin M → Ω) := Q z / m_H
        let P_H_aug := P_H ×ˢ (univ : Finset (Fin L → Bool))
        let Q_aug (p : (Fin M → Ω) × (Fin L → Bool)) := Q p.1 * bernoulliProductMass p₀ L p.2
        ∑ p ∈ P_H_aug.filter (fun p => ¬ (wordTrueFrac (W_sub p) ≤ d₀)),
          Q_aug p * (-Real.log (outputMass P_H Q_H subErr (subErr p.1)))
  have havg_s (s : Fin M → ℕ) (hs : s ∈ shiftConfigurations ell M) :
      (M : ℝ) * klPenalizedEntropy F_macro q_macro
          (fun w (i : Fin m) => e' w i.val)
          (fun w (i : Fin m) => env w ⟨a₀ + i.val, by omega⟩)
          (bernoulliProductMass p₀ m) ≤
        (M : ℝ) * (∑ i ∈ Ico (m - ell) m,
          condEntropy F_macro q_macro (fun w => e' w i) (fun w (k : Fin i) => e' w k.val)) +
        2 * (M : ℝ) * (L : ℝ) * Real.log ((errorAlphabet (a + b)).card : ℝ) +
        (∑ r ∈ range L, T1_fn s r) / (L : ℝ) +
        (∑ r ∈ range L, T2_fn s r) / (L : ℝ) +
        (∑ r ∈ range L, T3_fn s r) / (L : ℝ) := by
    have hpt_r (r : ℕ) (hr : r ∈ range L) :
        (M : ℝ) * klPenalizedEntropy F_macro q_macro
            (fun w (i : Fin m) => e' w i.val)
            (fun w (i : Fin m) => env w ⟨a₀ + i.val, by omega⟩)
            (bernoulliProductMass p₀ m) ≤
          (M : ℝ) * (∑ i ∈ Ico (m - ell) m,
            condEntropy F_macro q_macro (fun w => e' w i) (fun w (k : Fin i) => e' w k.val)) +
          2 * (M : ℝ) * (L : ℝ) * Real.log ((errorAlphabet (a + b)).card : ℝ) +
          T1_fn s r + T2_fn s r + T3_fn s r :=
      klPenalizedEntropy_shifted_split_offset (R₀ := R₀) (d₀ := d₀) ha₀ hab hc ham hL_pos hell_le_m
        hp₀ hp₀1 hα F_macro q_macro x env hq hq₁ hx' s (mem_shiftConfigurations hs) (mem_range.mp hr)
    have hsum_r := sum_le_sum hpt_r
    simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hsum_r
    have hdiv := div_le_div_of_nonneg_right hsum_r hLposR.le
    simp only [add_div, mul_div_cancel_left₀ _ hLposR.ne'] at hdiv
    exact hdiv
  have hmean := meanShifts_le (ell := ell) (M := M) havg_s
  simp only [meanShifts_add, meanShifts_const] at hmean
  have hT1 :
      meanShifts ell M (fun s => (∑ r ∈ range L, T1_fn s r) / (L : ℝ)) ≤
        (M : ℝ) * ε * (k_bar + 1) +
          D_cand * ((M : ℝ) * ((M : ℝ) - 1) * (k_bar + 1) ^ 2 / ((ell : ℝ) + 1)) := by
    have hrew : meanShifts ell M (fun s => (∑ r ∈ range L, T1_fn s r) / (L : ℝ)) =
        (∑ r ∈ range L, meanShifts ell M (fun s => T1_fn s r)) / (L : ℝ) := by
      simp_rw [div_eq_inv_mul, meanShifts_mul, meanShifts_sum]
    rw [hrew]
    have hsum_r := sum_le_sum fun r (_ : r ∈ range L) => hT1_r r
    rw [sum_const, card_range, nsmul_eq_mul] at hsum_r
    exact (div_le_div_of_nonneg_right hsum_r hLposR.le).trans_eq (mul_div_cancel_left₀ _ hLposR.ne')
  have hT2 :
      meanShifts ell M (fun s => (∑ r ∈ range L, T2_fn s r) / (L : ℝ)) ≤
        (M : ℝ) * (∑ w ∈ F_macro, q_macro w *
            orbitCost β G (fun i : Fin m => env w ⟨a₀ + i.val, by omega⟩) (x' w)) +
          (M : ℝ) * ((L_lip : ℝ) * ((2 / 3 : ℝ) / (1 - β⁻¹))) +
          2 * ν * ((M : ℝ) * ∑ w ∈ F_macro, q_macro w * (boundaryCount β α (ν ^ 2)⁻¹ (x' w) m : ℝ)) +
          ((K_lip : ℝ) + 16 * ν / (ν ^ 2)⁻¹) *
            ((M : ℝ) * ((M : ℝ) - 1) / 2 * (C_ext ^ 2 * (k_bar + 1) ^ 2 / ((ell : ℝ) + 1))) +
          2 * G_max * ((M : ℝ) * ((M : ℝ) - 1) / 2 * (((R₀ : ℝ) * k_bar) ^ 2 / ((ell : ℝ) + 1))) +
          (K_lip : ℝ) * (β⁻¹ ^ R₀ + (R₀ : ℝ) / (L : ℝ)) * C_res * ((M : ℝ) * (k_bar + 1)) +
          8 * (m : ℝ) * Real.exp (-ν) +
          ((m : ℝ) / (L : ℝ)) * ((L_lip : ℝ) / (β - 1) + Real.log 3 + Real.log ((L : ℝ) + 2)) +
          meanShifts ell M (fun s => ∑ z ∈ P, Q z * ∑ r_full : Fin m → Bool, bernoulliProductMass p₀ m r_full *
            ((∑ r ∈ range L, ∑ t ∈ offsetWindowStarts m L r,
              let w_sub := subwindowAggWord a b a₀ R₀ t s y env z (sliceWordTotal t L r_full)
              if wordTrueFrac w_sub ≤ d₀ then normalWindowCost β G w_sub else 0) / (L : ℝ))) :=
    macro_offsetAvg_term2_le (R₀ := R₀) (L := L) (ell := ell) (M := M) (d₀ := d₀)
      ha₀ hab hc ham hL_pos hG hL_lip hK_lip hGmax hG_le hp₀ hp₀1 hα hη hη₁ hgap hν
      F_macro q_macro x env hq hq₁ hx'
  have hT3 :
      meanShifts ell M (fun s => (∑ r ∈ range L, T3_fn s r) / (L : ℝ)) ≤
        (M : ℝ) * L_bar +
        (M : ℝ) * Real.exp (-binaryKL p₀ (d₀ / 4) * (L : ℝ)) * H_bar +
        (12 * (R₀ : ℝ) / d₀) * ((M : ℝ) * ((M : ℝ) - 1) / ((ell : ℝ) + 1)) * H_bar * k_bar +
        (M : ℝ) * B * (L : ℝ) +
        (2 * δ * (R₀ : ℝ) / d₀) * ((M : ℝ) * k_bar) +
        (M : ℝ) * B * (L : ℝ) * ∑ w ∈ F_macro, q_macro w *
          (macroMaxExceptionCard a b n K B F_orig p_orig y (env w) (d₀ / 4) δ L a₀ m w : ℝ) :=
    macro_offsetAvg_term3_le (ell := ell) (M := M) (R₀ := R₀) (L := L) (K := K)
      ham hL_pos hp₀ hp₀d hd₀ hδ hB α F_orig p_orig x env hp h₀ hm₀
  have hL_leR : (L : ℝ) ≤ (L_max : ℝ) := by exact_mod_cast hL_le
  have hL_geR : (L_min : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
  have hbd_logJ : 2 * (M : ℝ) * (L : ℝ) * Real.log ((errorAlphabet (a + b)).card : ℝ) ≤
      2 * (M : ℝ) * (L_max : ℝ) * Real.log ((errorAlphabet (a + b)).card : ℝ) := by
    have : 0 ≤ 2 * (M : ℝ) * Real.log ((errorAlphabet (a + b)).card : ℝ) := by positivity
    nlinarith only [this, hL_leR]
  have hbd_R0L : (R₀ : ℝ) / (L : ℝ) ≤ (R₀ : ℝ) / (L_min : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg R₀) hLminR hL_geR
  have hbd_dec :
      (K_lip : ℝ) * (β⁻¹ ^ R₀ + (R₀ : ℝ) / (L : ℝ)) * C_res * ((M : ℝ) * (k_bar + 1)) ≤
      (K_lip : ℝ) * (β⁻¹ ^ R₀ + (R₀ : ℝ) / (L_min : ℝ)) * C_res * ((M : ℝ) * (k_bar + 1)) := by
    have hCres_nn : 0 ≤ C_res := div_nonneg (by positivity) (sub_pos.mpr (by exact_mod_cast hab : (a : ℝ) < b)).le
    have : 0 ≤ (K_lip : ℝ) * C_res * ((M : ℝ) * (k_bar + 1)) := by positivity
    nlinarith only [this, hbd_R0L]
  have hbd_cell :
      ((m : ℝ) / (L : ℝ)) * ((L_lip : ℝ) / (β - 1) + Real.log 3 + Real.log ((L : ℝ) + 2)) ≤
      (m : ℝ) * (((L_lip : ℝ) / (β - 1) + Real.log 3 + Real.log ((L_min : ℝ) + 2)) / (L_min : ℝ)) := by
    have h1 : ((L_lip : ℝ) / (β - 1) + Real.log 3) / (L : ℝ) ≤
        ((L_lip : ℝ) / (β - 1) + Real.log 3) / (L_min : ℝ) :=
      div_le_div_of_nonneg_left (add_nonneg (div_nonneg L_lip.coe_nonneg (sub_pos.mpr hβ).le)
        (Real.log_nonneg (by norm_num))) hLminR hL_geR
    have h2 := log_add_two_div_antitone hLmin hL_ge
    have h3 : ((L_lip : ℝ) / (β - 1) + Real.log 3 + Real.log ((L : ℝ) + 2)) / (L : ℝ) ≤
        ((L_lip : ℝ) / (β - 1) + Real.log 3 + Real.log ((L_min : ℝ) + 2)) / (L_min : ℝ) := by
      rw [add_div _ (Real.log ((L : ℝ) + 2)), add_div _ (Real.log ((L_min : ℝ) + 2))]
      exact add_le_add h1 h2
    have hmul := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) m)
    simpa only [div_mul_eq_mul_div, mul_div_assoc] using hmul
  have hbd_exp :
      (M : ℝ) * Real.exp (-binaryKL p₀ (d₀ / 4) * (L : ℝ)) * H_bar ≤
      (M : ℝ) * Real.exp (-binaryKL p₀ (d₀ / 4) * (L_min : ℝ)) * H_bar := by
    have hkl_pos : 0 < binaryKL p₀ (d₀ / 4) := binaryKL_pos hp₀ hp₀d (by linarith only [hd₀])
    have hexp : Real.exp (-binaryKL p₀ (d₀ / 4) * (L : ℝ)) ≤
        Real.exp (-binaryKL p₀ (d₀ / 4) * (L_min : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith only [hkl_pos, hL_geR])
    have : 0 ≤ (M : ℝ) * H_bar := mul_nonneg (Nat.cast_nonneg M) hHbar_nn
    nlinarith only [this, hexp]
  have hbd_str : (M : ℝ) * B * (L : ℝ) ≤ (M : ℝ) * B * (L_max : ℝ) := by
    have : 0 ≤ (M : ℝ) * B := mul_nonneg (Nat.cast_nonneg M) hB
    nlinarith only [this, hL_leR]
  have hT2' :
      meanShifts ell M (fun s => (∑ r ∈ range L, T2_fn s r) / (L : ℝ)) ≤
        (M : ℝ) * (∑ w ∈ F_macro, q_macro w *
            orbitCost β G (fun i : Fin m => env w ⟨a₀ + i.val, by omega⟩) (x' w)) +
          (M : ℝ) * ((L_lip : ℝ) * ((2 / 3 : ℝ) / (1 - β⁻¹))) +
          2 * ν * ((M : ℝ) * ∑ w ∈ F_macro, q_macro w * (boundaryCount β α (ν ^ 2)⁻¹ (x' w) m : ℝ)) +
          ((K_lip : ℝ) + 16 * ν / (ν ^ 2)⁻¹) *
            ((M : ℝ) * ((M : ℝ) - 1) / 2 * (C_ext ^ 2 * (k_bar + 1) ^ 2 / ((ell : ℝ) + 1))) +
          2 * G_max * ((M : ℝ) * ((M : ℝ) - 1) / 2 * (((R₀ : ℝ) * k_bar) ^ 2 / ((ell : ℝ) + 1))) +
          (K_lip : ℝ) * (β⁻¹ ^ R₀ + (R₀ : ℝ) / (L_min : ℝ)) * C_res * ((M : ℝ) * (k_bar + 1)) +
          8 * (m : ℝ) * Real.exp (-ν) +
          (m : ℝ) * (((L_lip : ℝ) / (β - 1) + Real.log 3 + Real.log ((L_min : ℝ) + 2)) / (L_min : ℝ)) +
          meanShifts ell M (fun s => ∑ z ∈ P, Q z * ∑ r_full : Fin m → Bool, bernoulliProductMass p₀ m r_full *
            ((∑ r ∈ range L, ∑ t ∈ offsetWindowStarts m L r,
              let w_sub := subwindowAggWord a b a₀ R₀ t s y env z (sliceWordTotal t L r_full)
              if wordTrueFrac w_sub ≤ d₀ then normalWindowCost β G w_sub else 0) / (L : ℝ))) :=
    hT2.trans (add_le_add (add_le_add (add_le_add (add_le_add le_rfl hbd_dec) le_rfl) hbd_cell) le_rfl)
  have hT3' :
      meanShifts ell M (fun s => (∑ r ∈ range L, T3_fn s r) / (L : ℝ)) ≤
        (M : ℝ) * L_bar +
        (M : ℝ) * Real.exp (-binaryKL p₀ (d₀ / 4) * (L_min : ℝ)) * H_bar +
        (12 * (R₀ : ℝ) / d₀) * ((M : ℝ) * ((M : ℝ) - 1) / ((ell : ℝ) + 1)) * H_bar * k_bar +
        (M : ℝ) * B * (L_max : ℝ) +
        (2 * δ * (R₀ : ℝ) / d₀) * ((M : ℝ) * k_bar) +
        (M : ℝ) * B * (L : ℝ) * ∑ w ∈ F_macro, q_macro w *
          (macroMaxExceptionCard a b n K B F_orig p_orig y (env w) (d₀ / 4) δ L a₀ m w : ℝ) :=
    hT3.trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add le_rfl hbd_exp) le_rfl) hbd_str) le_rfl) le_rfl)
  exact hmean.trans (add_le_add (add_le_add (add_le_add (add_le_add le_rfl hbd_logJ) hT1) hT2') hT3')

/-- Pure-real algebraic reduction dividing the `J_len`-averaged macro-window bound by `M > 0`. -/
private theorem macro_div_M_combine
    {M ell m R₀ J_len L_min L_max : ℕ}
    {β L_lip K_lip G_max C_G d₀ p₀ ε δ ν ζ τ B ρ C_star D_cand C_ext C_res logJ : ℝ}
    {vΦ vTail vCost vBdry vL vH vk vExc vP : ℝ}
    (hMposR : 0 < (M : ℝ)) (hMsub_nn : 0 ≤ (M : ℝ) - 1)
    (hβ : 1 < β) (hd₀_pos : 0 < d₀) (hν : 1 ≤ ν)
    (hLlip_nn : 0 ≤ L_lip) (hKlip_nn : 0 ≤ K_lip) (hGmax : 0 ≤ G_max) (hCG : 0 ≤ C_G)
    (hδ : 0 < δ) (hρ : 0 ≤ ρ) (hCstar : 0 ≤ C_star) (hDcand : 0 ≤ D_cand)
    (hk_nn : 0 ≤ vk) (hH_nn : 0 ≤ vH)
    (hM_ratio : (m : ℝ) / (M : ℝ) ≤ (vk + 1) / ζ)
    (hM_ell : ((M : ℝ) - 1) * (vk + 1) / ((ell : ℝ) + 1) ≤ ζ / τ)
    (hP_le : vP ≤ (m : ℝ) * (ρ + C_star / (J_len : ℝ) + C_G * (R₀ : ℝ) / (L_min : ℝ)))
    (havg :
      (M : ℝ) * vΦ ≤
        (M : ℝ) * vTail +
        2 * (M : ℝ) * (L_max : ℝ) * logJ +
        ((M : ℝ) * ε * (vk + 1) +
          D_cand * ((M : ℝ) * ((M : ℝ) - 1) * (vk + 1) ^ 2 / ((ell : ℝ) + 1))) +
        ((M : ℝ) * vCost +
          (M : ℝ) * (L_lip * ((2 / 3 : ℝ) / (1 - β⁻¹))) +
          2 * ν * ((M : ℝ) * vBdry) +
          (K_lip + 16 * ν / (ν ^ 2)⁻¹) *
            ((M : ℝ) * ((M : ℝ) - 1) / 2 * (C_ext ^ 2 * (vk + 1) ^ 2 / ((ell : ℝ) + 1))) +
          2 * G_max * ((M : ℝ) * ((M : ℝ) - 1) / 2 * (((R₀ : ℝ) * vk) ^ 2 / ((ell : ℝ) + 1))) +
          K_lip * (β⁻¹ ^ R₀ + (R₀ : ℝ) / (L_min : ℝ)) * C_res * ((M : ℝ) * (vk + 1)) +
          8 * (m : ℝ) * Real.exp (-ν) +
          (m : ℝ) * ((L_lip / (β - 1) + Real.log 3 + Real.log ((L_min : ℝ) + 2)) / (L_min : ℝ)) +
          vP) +
        ((M : ℝ) * vL +
          (M : ℝ) * Real.exp (-binaryKL p₀ (d₀ / 4) * (L_min : ℝ)) * vH +
          (12 * (R₀ : ℝ) / d₀) * ((M : ℝ) * ((M : ℝ) - 1) / ((ell : ℝ) + 1)) * vH * vk +
          (M : ℝ) * B * (L_max : ℝ) +
          (2 * δ * (R₀ : ℝ) / d₀) * ((M : ℝ) * vk) +
          (M : ℝ) * (B * vExc))) :
    vΦ ≤
      vCost + vL +
      (Real.exp (-binaryKL p₀ (d₀ / 4) * (L_min : ℝ)) + (12 * (R₀ : ℝ) / d₀) * (ζ / τ)) * vH +
      (ε +
        (D_cand + (K_lip + 16 * ν ^ 3) * C_ext ^ 2 / 2 + G_max * (R₀ : ℝ) ^ 2) * (ζ / τ) +
        K_lip * (β⁻¹ ^ R₀ + (R₀ : ℝ) / (L_min : ℝ)) * C_res +
        (2 * δ * (R₀ : ℝ) / d₀) +
        (8 * Real.exp (-ν) +
          (L_lip / (β - 1) + Real.log 3 + Real.log ((L_min : ℝ) + 2)) / (L_min : ℝ) +
          (ρ + C_star / (J_len : ℝ) + C_G * (R₀ : ℝ) / (L_min : ℝ))) / ζ) * (vk + 1) +
      2 * ν * vBdry + B * vExc +
      (L_lip * ((2 / 3 : ℝ) / (1 - β⁻¹)) + (2 * logJ + B) * (L_max : ℝ)) + vTail := by
  have hdivM := div_le_div_of_nonneg_right havg hMposR.le
  have hdivP := div_le_div_of_nonneg_right hP_le hMposR.le
  have hinv_eta : 16 * ν / (ν ^ 2)⁻¹ = 16 * ν ^ 3 := by
    field_simp [(show (0 : ℝ) < ν by linarith only [hν]).ne']
  have hT_Dcand :
      D_cand * ((M : ℝ) * ((M : ℝ) - 1) * (vk + 1) ^ 2 / ((ell : ℝ) + 1)) / (M : ℝ) ≤
        D_cand * (ζ / τ) * (vk + 1) := by
    rw [show D_cand * ((M : ℝ) * ((M : ℝ) - 1) * (vk + 1) ^ 2 / ((ell : ℝ) + 1)) / (M : ℝ) =
        D_cand * (((M : ℝ) - 1) * (vk + 1) / ((ell : ℝ) + 1)) * (vk + 1) by
      field_simp [hMposR.ne', (show (0 : ℝ) < (ell : ℝ) + 1 by positivity).ne']]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_ell hDcand) (by linarith only [hk_nn])
  have hT_res :
      (K_lip + 16 * ν / (ν ^ 2)⁻¹) *
          ((M : ℝ) * ((M : ℝ) - 1) / 2 * (C_ext ^ 2 * (vk + 1) ^ 2 / ((ell : ℝ) + 1))) / (M : ℝ) ≤
        ((K_lip + 16 * ν ^ 3) * C_ext ^ 2 / 2) * (ζ / τ) * (vk + 1) := by
    rw [hinv_eta, show (K_lip + 16 * ν ^ 3) *
        ((M : ℝ) * ((M : ℝ) - 1) / 2 * (C_ext ^ 2 * (vk + 1) ^ 2 / ((ell : ℝ) + 1))) / (M : ℝ) =
        ((K_lip + 16 * ν ^ 3) * C_ext ^ 2 / 2) *
          (((M : ℝ) - 1) * (vk + 1) / ((ell : ℝ) + 1)) * (vk + 1) by
      field_simp [hMposR.ne', (show (0 : ℝ) < (ell : ℝ) + 1 by positivity).ne']]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_ell (by positivity)) (by linarith only [hk_nn])
  have hT_conf :
      2 * G_max * ((M : ℝ) * ((M : ℝ) - 1) / 2 * (((R₀ : ℝ) * vk) ^ 2 / ((ell : ℝ) + 1))) / (M : ℝ) ≤
        (G_max * (R₀ : ℝ) ^ 2) * (ζ / τ) * (vk + 1) := by
    have hksq : vk ^ 2 ≤ (vk + 1) ^ 2 := pow_le_pow_left₀ hk_nn (by linarith only []) 2
    rw [show 2 * G_max * ((M : ℝ) * ((M : ℝ) - 1) / 2 * (((R₀ : ℝ) * vk) ^ 2 / ((ell : ℝ) + 1))) / (M : ℝ) =
        (G_max * (R₀ : ℝ) ^ 2) * (((M : ℝ) - 1) * vk ^ 2 / ((ell : ℝ) + 1)) by
      field_simp [hMposR.ne', (show (0 : ℝ) < (ell : ℝ) + 1 by positivity).ne']]
    have h1 : ((M : ℝ) - 1) * vk ^ 2 / ((ell : ℝ) + 1) ≤
        (((M : ℝ) - 1) * (vk + 1) / ((ell : ℝ) + 1)) * (vk + 1) := by
      calc
        ((M : ℝ) - 1) * vk ^ 2 / ((ell : ℝ) + 1)
            ≤ ((M : ℝ) - 1) * (vk + 1) ^ 2 / ((ell : ℝ) + 1) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hksq hMsub_nn) (by positivity)
        _ = (((M : ℝ) - 1) * (vk + 1) / ((ell : ℝ) + 1)) * (vk + 1) := by ring
    exact ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM_ell (by linarith only [hk_nn]))
        (by positivity))).trans_eq (by ring)
  have hT_ov :
      (12 * (R₀ : ℝ) / d₀) * ((M : ℝ) * ((M : ℝ) - 1) / ((ell : ℝ) + 1)) * vH * vk / (M : ℝ) ≤
        (12 * (R₀ : ℝ) / d₀) * (ζ / τ) * vH := by
    rw [show (12 * (R₀ : ℝ) / d₀) * ((M : ℝ) * ((M : ℝ) - 1) / ((ell : ℝ) + 1)) * vH * vk / (M : ℝ) =
        (12 * (R₀ : ℝ) / d₀) * (((M : ℝ) - 1) * vk / ((ell : ℝ) + 1)) * vH by
      field_simp [hMposR.ne', (show (0 : ℝ) < (ell : ℝ) + 1 by positivity).ne', hd₀_pos.ne']]
    have hk_le : ((M : ℝ) - 1) * vk / ((ell : ℝ) + 1) ≤ ζ / τ :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only []) hMsub_nn) (by positivity)).trans hM_ell
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le (by positivity)) hH_nn
  have hT_light : (2 * δ * (R₀ : ℝ) / d₀) * ((M : ℝ) * vk) / (M : ℝ) ≤
      (2 * δ * (R₀ : ℝ) / d₀) * (vk + 1) := by
    rw [show (2 * δ * (R₀ : ℝ) / d₀) * ((M : ℝ) * vk) / (M : ℝ) = (2 * δ * (R₀ : ℝ) / d₀) * vk by
      field_simp [hMposR.ne', hd₀_pos.ne']]
    exact mul_le_mul_of_nonneg_left (by linarith only []) (by positivity)
  have hT_m :
      (8 * (m : ℝ) * Real.exp (-ν) +
        (m : ℝ) * ((L_lip / (β - 1) + Real.log 3 + Real.log ((L_min : ℝ) + 2)) / (L_min : ℝ)) +
        (m : ℝ) * (ρ + C_star / (J_len : ℝ) + C_G * (R₀ : ℝ) / (L_min : ℝ))) / (M : ℝ) ≤
      ((8 * Real.exp (-ν) +
        (L_lip / (β - 1) + Real.log 3 + Real.log ((L_min : ℝ) + 2)) / (L_min : ℝ) +
        (ρ + C_star / (J_len : ℝ) + C_G * (R₀ : ℝ) / (L_min : ℝ))) / ζ) * (vk + 1) := by
    have hcoeff_nn : 0 ≤ 8 * Real.exp (-ν) +
        (L_lip / (β - 1) + Real.log 3 + Real.log ((L_min : ℝ) + 2)) / (L_min : ℝ) +
        (ρ + C_star / (J_len : ℝ) + C_G * (R₀ : ℝ) / (L_min : ℝ)) := by
      have ha1 : 0 ≤ L_lip / (β - 1) := div_nonneg hLlip_nn (sub_pos.mpr hβ).le
      have ha2 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      have ha3 : 0 ≤ Real.log ((L_min : ℝ) + 2) := Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) L_min])
      positivity
    rw [show (8 * (m : ℝ) * Real.exp (-ν) +
          (m : ℝ) * ((L_lip / (β - 1) + Real.log 3 + Real.log ((L_min : ℝ) + 2)) / (L_min : ℝ)) +
          (m : ℝ) * (ρ + C_star / (J_len : ℝ) + C_G * (R₀ : ℝ) / (L_min : ℝ))) / (M : ℝ) =
        ((m : ℝ) / (M : ℝ)) * (8 * Real.exp (-ν) +
          (L_lip / (β - 1) + Real.log 3 + Real.log ((L_min : ℝ) + 2)) / (L_min : ℝ) +
          (ρ + C_star / (J_len : ℝ) + C_G * (R₀ : ℝ) / (L_min : ℝ))) by ring]
    exact (mul_le_mul_of_nonneg_right hM_ratio hcoeff_nn).trans_eq (by ring)
  simp only [add_div] at hdivM
  have hcancel_M (x : ℝ) : (M : ℝ) * x / (M : ℝ) = x := mul_div_cancel_left₀ x hMposR.ne'
  have hcancel_M1 (a' b' : ℝ) : a' * ((M : ℝ) * b') / (M : ℝ) = a' * b' := by
    rw [mul_left_comm, mul_div_cancel_left₀ _ hMposR.ne']
  have hcancel_M2 (a' b' : ℝ) : (M : ℝ) * a' * b' / (M : ℝ) = a' * b' := by
    rw [mul_assoc, mul_div_cancel_left₀ _ hMposR.ne']
  have hcancel_M4 : 2 * (M : ℝ) * (L_max : ℝ) * logJ / (M : ℝ) = 2 * (L_max : ℝ) * logJ := by
    field_simp [hMposR.ne']
  rw [hcancel_M, hcancel_M, hcancel_M4, hcancel_M2, hcancel_M, hcancel_M,
    hcancel_M1 (2 * ν), hcancel_M1 (K_lip * (β⁻¹ ^ R₀ + (R₀ : ℝ) / (L_min : ℝ)) * C_res),
    hcancel_M, hcancel_M2, hcancel_M2, hcancel_M] at hdivM
  simp only [add_div] at hT_m ⊢
  linarith only [hdivM, hdivP, hT_Dcand, hT_res, hT_conf, hT_ov, hT_light, hT_m]

private theorem avg_fin_const_two {J : ℕ} (hJ : 0 < J) {A B C D E F : ℝ} {f g : Fin J → ℝ}
    (h : ∀ j : Fin J, A ≤ B + C + D + (E + f j) + (F + g j)) :
    A ≤ B + C + D + (E + (∑ j : Fin J, f j) / (J : ℝ)) + (F + (∑ j : Fin J, g j) / (J : ℝ)) := by
  have hJR : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hsum := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin J))) => h j
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hdiv := div_le_div_of_nonneg_right hsum hJR.le
  have h1 : (J : ℝ) * A / (J : ℝ) = A := mul_div_cancel_left₀ A hJR.ne'
  have h2 :
      ((J : ℝ) * B + (J : ℝ) * C + (J : ℝ) * D + ((J : ℝ) * E + ∑ j : Fin J, f j) +
        ((J : ℝ) * F + ∑ j : Fin J, g j)) / (J : ℝ) =
      B + C + D + (E + (∑ j : Fin J, f j) / (J : ℝ)) + (F + (∑ j : Fin J, g j) / (J : ℝ)) := by
    field_simp [hJR.ne']
  rw [h1, h2] at hdiv
  exact hdiv

private theorem macro_Pnorm_avg_le {Ω : Type*}
    {a b a₀ n m ell M R₀ J_len L_min : ℕ}
    {G : Bool → ℝ → ℝ} {d₀ p₀ ρ C_star C_G : ℝ}
    (hp₀ : 0 < p₀) (hp₀1 : p₀ < 1)
    (F_macro : Finset Ω) (q_macro : Ω → ℝ)
    (hq : ∀ w ∈ F_macro, 0 ≤ q_macro w) (hq₁ : ∑ w ∈ F_macro, q_macro w = 1)
    (y : Ω → ℕ → ℤ) (env : Ω → Fin n → Bool)
    (Ls : Fin J_len → ℕ)
    (hLemmaC : ∀ (U : ℕ → Bool) (W : (j : Fin J_len) → ℕ → Fin (Ls j) → Bool),
      (∀ j i, i + Ls j ≤ m → hammingCount (W j i) (windowWord U i (Ls j)) ≤ R₀) →
      (∑ j : Fin J_len,
        (∑ r ∈ range (Ls j), ∑ i ∈ offsetWindowStarts m (Ls j) r,
          if wordTrueFrac (W j i) ≤ d₀ then normalWindowCost ((b : ℝ) / a) G (W j i) else 0) /
            (Ls j : ℝ)) / (J_len : ℝ) ≤
        (m : ℝ) * (ρ + C_star / (J_len : ℝ) + C_G * (R₀ : ℝ) / (L_min : ℝ))) :
    let P := Fintype.piFinset (fun _ : Fin M => F_macro)
    let Q := productMass (fun _ : Fin M => q_macro)
    ((∑ j : Fin J_len, meanShifts ell M (fun s =>
        ∑ z ∈ P, Q z * ∑ r_full : Fin m → Bool, bernoulliProductMass p₀ m r_full *
          ((∑ r ∈ range (Ls j), ∑ t ∈ offsetWindowStarts m (Ls j) r,
            let w_sub := subwindowAggWord a b a₀ R₀ t s y env z (sliceWordTotal t (Ls j) r_full)
            if wordTrueFrac w_sub ≤ d₀ then normalWindowCost ((b : ℝ) / a) G w_sub else 0) / (Ls j : ℝ)))) /
      (J_len : ℝ)) ≤
      (m : ℝ) * (ρ + C_star / (J_len : ℝ) + C_G * (R₀ : ℝ) / (L_min : ℝ)) := by
  intro P Q
  have hQ (z : Fin M → Ω) (hz : z ∈ P) : 0 ≤ Q z := prodMass_nonneg F_macro q_macro hq hz
  have hQ₁ : ∑ z ∈ P, Q z = 1 := (sum_prodMass F_macro q_macro).trans (by rw [hq₁, one_pow])
  have hπm_pos := bernoulliProductMass_pos hp₀ hp₀1 m
  have hπm_sum := sum_bernoulliProductMass p₀ m
  have hswap :
      ((∑ j : Fin J_len, meanShifts ell M (fun s =>
          ∑ z ∈ P, Q z * ∑ r_full : Fin m → Bool, bernoulliProductMass p₀ m r_full *
            ((∑ r ∈ range (Ls j), ∑ t ∈ offsetWindowStarts m (Ls j) r,
              let w_sub := subwindowAggWord a b a₀ R₀ t s y env z (sliceWordTotal t (Ls j) r_full)
              if wordTrueFrac w_sub ≤ d₀ then normalWindowCost ((b : ℝ) / a) G w_sub else 0) / (Ls j : ℝ)))) /
        (J_len : ℝ)) =
      meanShifts ell M (fun s => ∑ z ∈ P, Q z * ∑ r_full : Fin m → Bool, bernoulliProductMass p₀ m r_full *
        ((∑ j : Fin J_len,
          (∑ r ∈ range (Ls j), ∑ t ∈ offsetWindowStarts m (Ls j) r,
            let w_sub := subwindowAggWord a b a₀ R₀ t s y env z (sliceWordTotal t (Ls j) r_full)
            if wordTrueFrac w_sub ≤ d₀ then normalWindowCost ((b : ℝ) / a) G w_sub else 0) / (Ls j : ℝ)) / (J_len : ℝ))) := by
    rw [← meanShifts_sum, div_eq_inv_mul, ← meanShifts_mul]
    congr 1; funext s
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [← mul_sum, sum_comm, mul_left_comm, mul_sum]
    congr 1
    refine sum_congr rfl fun r_full _ => ?_
    rw [← mul_sum, mul_left_comm]
    congr 1
    exact (div_eq_inv_mul _ _).symm
  rw [hswap]
  have hpt_s (s : Fin M → ℕ) (_ : s ∈ shiftConfigurations ell M) :
      (∑ z ∈ P, Q z * ∑ r_full : Fin m → Bool, bernoulliProductMass p₀ m r_full *
        ((∑ j : Fin J_len,
          (∑ r ∈ range (Ls j), ∑ t ∈ offsetWindowStarts m (Ls j) r,
            let w_sub := subwindowAggWord a b a₀ R₀ t s y env z (sliceWordTotal t (Ls j) r_full)
            if wordTrueFrac w_sub ≤ d₀ then normalWindowCost ((b : ℝ) / a) G w_sub else 0) / (Ls j : ℝ)) / (J_len : ℝ))) ≤
      (m : ℝ) * (ρ + C_star / (J_len : ℝ) + C_G * (R₀ : ℝ) / (L_min : ℝ)) := by
    calc
      _ ≤ ∑ z ∈ P, Q z * ∑ r_full : Fin m → Bool, bernoulliProductMass p₀ m r_full *
            ((m : ℝ) * (ρ + C_star / (J_len : ℝ) + C_G * (R₀ : ℝ) / (L_min : ℝ))) :=
        sum_le_sum fun z hz => mul_le_mul_of_nonneg_left
          (sum_le_sum fun r_full _ => mul_le_mul_of_nonneg_left
            (hLemmaC (macroAuxWord a b a₀ R₀ s y env z r_full)
              (fun j t => subwindowAggWord a b a₀ R₀ t s y env z (sliceWordTotal t (Ls j) r_full))
              fun j t ht => hammingCount_subwindowAggWord_le ht a b a₀ s y env z r_full)
            (hπm_pos r_full).le)
          (hQ z hz)
      _ = (m : ℝ) * (ρ + C_star / (J_len : ℝ) + C_G * (R₀ : ℝ) / (L_min : ℝ)) := by
        simp_rw [← sum_mul, hπm_sum, one_mul, hQ₁, one_mul]
  exact (meanShifts_le hpt_s).trans_eq (meanShifts_const _ _ _)

/-- **Full single macro-window bound**:
On any macro-window `[a₀, a₀ + m)` conditioned on past `h₀` (with positive mass `m₀ > 0`),
averaging over `J_len` window lengths `Ls : Fin J_len → ℕ` (all `L_min ≤ Ls j ≤ L_max`)
satisfying the finite-window estimate (C), choosing `M = 1 + ⌊ζ * m / (k_bar + 1)⌋₊` and `ell = ⌊τ * m⌋₊`,
and dividing by `M` yields the explicit macro-window bound in terms of:
- `orbitCost` (coefficient **exactly 1**),
- `L_loss` (self-information truncation loss, coefficient **1**),
- `H_star` (truncated self-information, coefficient `exp(-c_sup * L_min) + (12 * R₀ / d₀) * (ζ / τ)`),
- `k_bar + 1` (event count, coefficient `E_k` made arbitrarily small by the parameter selection order),
- `boundaryCount` (coefficient `2 * ν`),
- `macroMaxExceptionCard` averaged over `Ls j` (ready for global aggregation in (57)),
- constant `C_win` per macro-window (summed over `O(log(n+2))` dyadic macro-windows),
- tail increments on `Ico (m - ⌊τ * m⌋₊) m`. -/
theorem macro_klPenalizedEntropy_le_of_windowLengths {Ω : Type*}
    {a b a₀ n m R₀ K J_len L_min L_max : ℕ}
    (ha : 1 < a) (hab : a < b) (hc : a.Coprime b)
    (ham : a₀ + m ≤ n) (hJ_pos : 0 < J_len) (hLmin : 0 < L_min)
    {G : Bool → ℝ → ℝ} (hG : ∀ b', Potential (G b'))
    {L_lip K_lip : ℝ≥0} (hL_lip : ∀ b', LipschitzWith L_lip (G b'))
    (hK_lip : ∀ b', LipschitzWith K_lip (deriv (G b')))
    {G_max C_G : ℝ} (hGmax : 0 ≤ G_max) (hG_le : ∀ b' u, G b' u ≤ G_max)
    (hCG : 0 ≤ C_G)
    {d₀ p₀ ε δ ν ζ τ B ρ C_star D_cand : ℝ}
    (hd₀_pos : 0 < d₀) (hd₀ : d₀ < 1) (hp₀ : 0 < p₀) (hp₀d : p₀ < d₀ / 4)
    (_hε : 0 < ε) (hδ : 0 < δ) (hν : 1 ≤ ν) (hζ : 0 < ζ) (_hζ₁ : ζ ≤ 1)
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (hCstar : 0 ≤ C_star) (hDcand : 0 ≤ D_cand)
    (hη₁ : (ν ^ 2)⁻¹ ≤ 1 / 3) (hgap : (ν ^ 2)⁻¹ < (1 - ((b : ℝ) / a)⁻¹) / 3)
    (Ls : Fin J_len → ℕ) (hLs_lo : ∀ j, L_min ≤ Ls j) (hLs_hi : ∀ j, Ls j ≤ L_max)
    (hLemmaC : ∀ (U : ℕ → Bool) (W : (j : Fin J_len) → ℕ → Fin (Ls j) → Bool),
      (∀ j i, i + Ls j ≤ m → hammingCount (W j i) (windowWord U i (Ls j)) ≤ R₀) →
      (∑ j : Fin J_len,
        (∑ r ∈ range (Ls j), ∑ i ∈ offsetWindowStarts m (Ls j) r,
          if wordTrueFrac (W j i) ≤ d₀ then normalWindowCost ((b : ℝ) / a) G (W j i) else 0) /
            (Ls j : ℝ)) / (J_len : ℝ) ≤
        (m : ℝ) * (ρ + C_star / (J_len : ℝ) + C_G * (R₀ : ℝ) / (L_min : ℝ)))
    (hTerm1 : ∀ {ell M L r : ℕ}, ell ≤ m →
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
    {α : ℝ} (hα : α ∈ alphaInterval)
    (F_orig : Finset Ω) (p_orig x : Ω → ℝ) (env : Ω → Fin n → Bool)
    (hp : ∀ w ∈ F_orig, 0 ≤ p_orig w)
    (h₀ : ℤ × (Fin a₀ → ℤ))
    (hm₀ : 0 < ∑ u ∈ F_orig.filter (fun u =>
      (rounded ((b : ℝ) / a) α (x u) 0, errorHistory a b (rounded ((b : ℝ) / a) α (x u)) a₀) = h₀),
      p_orig u) :
    let β := (b : ℝ) / a
    let C_ext := ((2 / 3 : ℝ) * (a + b) / ((b : ℝ) - a)) + (2 / 3 : ℝ) / (1 - β⁻¹)
    let C_res := (2 / 3 : ℝ) * (a + b) / ((b : ℝ) - a)
    let y (w : Ω) := rounded β α (x w)
    let x' (w : Ω) := β ^ a₀ * x w
    let e' (w : Ω) := error a b (rounded β α (x' w))
    let F_macro := F_orig.filter (fun u => (y u 0, errorHistory a b (y u) a₀) = h₀)
    let m₀ := ∑ u ∈ F_macro, p_orig u
    let q_macro (u : Ω) := p_orig u / m₀
    let k_bar := ∑ w ∈ F_macro, q_macro w * (eventCount a b (y w) a₀ m : ℝ)
    let H_bar := ∑ w ∈ F_macro, q_macro w *
      ∑ i ∈ Ico a₀ (a₀ + m), truncSelfInfo a b n K B F_orig p_orig y i w
    let L_bar := ∑ w ∈ F_macro, q_macro w *
      ∑ i ∈ Ico a₀ (a₀ + m),
        (selfInfo a b F_orig p_orig y i w - truncSelfInfo a b n K B F_orig p_orig y i w)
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
    klPenalizedEntropy F_macro q_macro
        (fun w (j : Fin m) => e' w j.val)
        (fun w (j : Fin m) => env w ⟨a₀ + j.val, by omega⟩)
        (bernoulliProductMass p₀ m) ≤
      (∑ w ∈ F_macro, q_macro w *
        orbitCost β G (fun j : Fin m => env w ⟨a₀ + j.val, by omega⟩) (x' w)) +
      L_bar +
      c_H * H_bar +
      c_k * (k_bar + 1) +
      2 * ν * (∑ w ∈ F_macro, q_macro w * (boundaryCount β α (ν ^ 2)⁻¹ (x' w) m : ℝ)) +
      B * ((∑ j : Fin J_len, (Ls j : ℝ) * ∑ w ∈ F_macro, q_macro w *
        (macroMaxExceptionCard a b n K B F_orig p_orig y (env w) (d₀ / 4) δ (Ls j) a₀ m w : ℝ)) /
          (J_len : ℝ)) +
      C_win +
      ∑ j ∈ Ico (m - ⌊τ * (m : ℝ)⌋₊) m,
        condEntropy F_macro q_macro (fun w => e' w j) (fun w (k : Fin j) => e' w k.val) := by
  intro β C_ext C_res y x' e' F_macro m₀ q_macro k_bar H_bar L_bar c_H c_k C_win
  let ha₀ : 0 < a := zero_lt_one.trans ha
  have haR : (0 : ℝ) < a := by exact_mod_cast ha₀
  have hβ : 1 < β := (one_lt_div haR).mpr (by exact_mod_cast hab)
  have hβ_inv_lt1 : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  have hp₀1 : p₀ < 1 := by linarith only [hp₀d, hd₀]
  have hη : 0 < (ν ^ 2)⁻¹ := by positivity
  have hq : ∀ w ∈ F_macro, 0 ≤ q_macro w := fun w hw =>
    div_nonneg (hp w (mem_filter.mp hw).1) hm₀.le
  have hq₁ : ∑ w ∈ F_macro, q_macro w = 1 := by
    dsimp only [q_macro]; rw [← sum_div, div_self hm₀.ne']
  -- Common `y_a0` value on `F_macro` (determined by `h₀`).
  have hFne : F_macro.Nonempty := by
    by_contra hempty
    have h0 : F_macro = ∅ := not_nonempty_iff_eq_empty.mp hempty
    change 0 < ∑ u ∈ F_macro, p_orig u at hm₀
    rw [h0, sum_empty] at hm₀; exact lt_irrefl 0 hm₀
  obtain ⟨w₀, hw₀⟩ := hFne
  let y_a0 : ℤ := rounded β α (x' w₀) 0
  have hx' : ∀ w ∈ F_macro, rounded β α (x' w) 0 = y_a0 := by
    intro w hw
    have hreb (u : Ω) : rounded β α (x' u) 0 = y u a₀ := by
      simp only [rounded, x', y, pow_zero, one_mul]
    rw [hreb w, show y_a0 = y w₀ a₀ from hreb w₀]
    have hhist := (mem_filter.mp hw).2.trans (mem_filter.mp hw₀).2.symm
    exact intOrbit_eq_of_errors ha₀ (congrArg Prod.fst hhist)
      (fun j hj => congrFun (congrArg Prod.snd hhist) ⟨j, hj⟩) a₀ le_rfl
  have hrebase_e (w : Ω) (k : ℕ) : error a b (rounded β α (x' w)) k = error a b (y w) (a₀ + k) := by
    have hr (j : ℕ) : rounded β α (x' w) j = y w (a₀ + j) := by
      unfold rounded x' y; congr 1; rw [pow_add]; ring
    unfold error; rw [hr (k + 1), hr k, Nat.add_assoc]
  have hrebase_ev (w : Ω) : eventCount a b (rounded β α (x' w)) 0 m = eventCount a b (y w) a₀ m := by
    unfold eventCount; simp only [Nat.zero_add, hrebase_e]
  -- Nonnegativity of main quantities.
  have hkbar_nn : 0 ≤ k_bar := sum_nonneg fun w hw => mul_nonneg (hq w hw) (Nat.cast_nonneg _)
  have hHbar_nn : 0 ≤ H_bar := sum_nonneg fun w hw => mul_nonneg (hq w hw) (sum_nonneg fun i _ =>
    truncSelfInfo_nonneg a b n K hB F_orig p_orig y hp i w)
  -- Choose `ell := ⌊τ * m⌋₊` and `M := 1 + ⌊ζ * m / (k_bar + 1)⌋₊`.
  let ell : ℕ := ⌊τ * (m : ℝ)⌋₊
  let M : ℕ := 1 + ⌊ζ * (m : ℝ) / (k_bar + 1)⌋₊
  have hMpos : 0 < M := Nat.zero_lt_one.trans_le (Nat.le_add_right 1 _)
  have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  have hell_le_m : ell ≤ m := by
    have h1 : (ell : ℝ) ≤ τ * (m : ℝ) := Nat.floor_le (by positivity)
    have h2 : τ * (m : ℝ) ≤ (m : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg m) hτ₁
    exact Nat.cast_le.mp (h1.trans h2)
  -- Key inequalities for `M` and `ell` (Eq (52) and `(M - 1) * (k_bar + 1) / (ell + 1) ≤ ζ / τ`).
  have hM_ratio : (m : ℝ) / (M : ℝ) ≤ (k_bar + 1) / ζ := by
    have hfl : ζ * (m : ℝ) / (k_bar + 1) < (M : ℝ) := by
      have hlt := Nat.lt_floor_add_one (ζ * (m : ℝ) / (k_bar + 1))
      dsimp only [M]; push_cast; linarith only [hlt]
    rw [div_le_div_iff₀ hMposR hζ]
    have h1 := (div_lt_iff₀ (by linarith only [hkbar_nn] : 0 < k_bar + 1)).mp hfl
    linarith only [h1]
  have hM_sub_le : ((M : ℝ) - 1) * (k_bar + 1) ≤ ζ * (m : ℝ) := by
    have hfl : ((⌊ζ * (m : ℝ) / (k_bar + 1)⌋₊ : ℕ) : ℝ) ≤ ζ * (m : ℝ) / (k_bar + 1) :=
      Nat.floor_le (by positivity)
    have hMsub : (M : ℝ) - 1 = (⌊ζ * (m : ℝ) / (k_bar + 1)⌋₊ : ℝ) := by
      dsimp only [M]; push_cast; ring
    rw [hMsub]
    exact (le_div_iff₀ (by linarith only [hkbar_nn] : 0 < k_bar + 1)).mp hfl
  have hell_ge : τ * (m : ℝ) ≤ (ell : ℝ) + 1 := (Nat.lt_floor_add_one (τ * (m : ℝ))).le
  have hM_ell : ((M : ℝ) - 1) * (k_bar + 1) / ((ell : ℝ) + 1) ≤ ζ / τ := by
    rw [div_le_div_iff₀ (by positivity : 0 < (ell : ℝ) + 1) hτ]
    have h1 := mul_le_mul_of_nonneg_left hell_ge hζ.le
    have h2 := mul_le_mul_of_nonneg_right hM_sub_le hτ.le
    linarith only [h1, h2]
  -- Apply `macro_klPenalizedEntropy_fixed_L_le` for each `j : Fin J_len`.
  let P := Fintype.piFinset (fun _ : Fin M => F_macro)
  let Q := productMass (fun _ : Fin M => q_macro)
  let P_norm (j : Fin J_len) (s : Fin M → ℕ) : ℝ :=
    ∑ z ∈ P, Q z * ∑ r_full : Fin m → Bool, bernoulliProductMass p₀ m r_full *
      ((∑ r ∈ range (Ls j), ∑ t ∈ offsetWindowStarts m (Ls j) r,
        let w_sub := subwindowAggWord a b a₀ R₀ t s y env z (sliceWordTotal t (Ls j) r_full)
        if wordTrueFrac w_sub ≤ d₀ then normalWindowCost β G w_sub else 0) / (Ls j : ℝ))
  -- Short opaque-style `let` names for the final linear arithmetic.
  let Φ_m : ℝ := klPenalizedEntropy F_macro q_macro
    (fun w (i : Fin m) => e' w i.val)
    (fun w (i : Fin m) => env w ⟨a₀ + i.val, by omega⟩)
    (bernoulliProductMass p₀ m)
  let Tail_m : ℝ := ∑ i ∈ Ico (m - ell) m,
    condEntropy F_macro q_macro (fun w => e' w i) (fun w (k : Fin i) => e' w k.val)
  let Cost_m : ℝ := ∑ w ∈ F_macro, q_macro w *
    orbitCost β G (fun i : Fin m => env w ⟨a₀ + i.val, by omega⟩) (x' w)
  let Bdry_m : ℝ := ∑ w ∈ F_macro, q_macro w * (boundaryCount β α (ν ^ 2)⁻¹ (x' w) m : ℝ)
  let Exc_j (j : Fin J_len) : ℝ := ∑ w ∈ F_macro, q_macro w *
    (macroMaxExceptionCard a b n K B F_orig p_orig y (env w) (d₀ / 4) δ (Ls j) a₀ m w : ℝ)
  have hper_j (j : Fin J_len) :
      (M : ℝ) * Φ_m ≤
        (M : ℝ) * Tail_m +
        2 * (M : ℝ) * (L_max : ℝ) * Real.log ((errorAlphabet (a + b)).card : ℝ) +
        ((M : ℝ) * ε * (k_bar + 1) +
          D_cand * ((M : ℝ) * ((M : ℝ) - 1) * (k_bar + 1) ^ 2 / ((ell : ℝ) + 1))) +
        ((M : ℝ) * Cost_m +
          (M : ℝ) * ((L_lip : ℝ) * ((2 / 3 : ℝ) / (1 - β⁻¹))) +
          2 * ν * ((M : ℝ) * Bdry_m) +
          ((K_lip : ℝ) + 16 * ν / (ν ^ 2)⁻¹) *
            ((M : ℝ) * ((M : ℝ) - 1) / 2 * (C_ext ^ 2 * (k_bar + 1) ^ 2 / ((ell : ℝ) + 1))) +
          2 * G_max * ((M : ℝ) * ((M : ℝ) - 1) / 2 * (((R₀ : ℝ) * k_bar) ^ 2 / ((ell : ℝ) + 1))) +
          (K_lip : ℝ) * (β⁻¹ ^ R₀ + (R₀ : ℝ) / (L_min : ℝ)) * C_res * ((M : ℝ) * (k_bar + 1)) +
          8 * (m : ℝ) * Real.exp (-ν) +
          (m : ℝ) * (((L_lip : ℝ) / (β - 1) + Real.log 3 + Real.log ((L_min : ℝ) + 2)) / (L_min : ℝ)) +
          meanShifts ell M (P_norm j)) +
        ((M : ℝ) * L_bar +
          (M : ℝ) * Real.exp (-binaryKL p₀ (d₀ / 4) * (L_min : ℝ)) * H_bar +
          (12 * (R₀ : ℝ) / d₀) * ((M : ℝ) * ((M : ℝ) - 1) / ((ell : ℝ) + 1)) * H_bar * k_bar +
          (M : ℝ) * B * (L_max : ℝ) +
          (2 * δ * (R₀ : ℝ) / d₀) * ((M : ℝ) * k_bar) +
          (M : ℝ) * B * (Ls j : ℝ) * Exc_j j) :=
    macro_klPenalizedEntropy_fixed_L_le (ell := ell) (M := M) (R₀ := R₀) (K := K)
      (L := Ls j) (L_min := L_min) (L_max := L_max)
      ha hab hc ham hell_le_m hLmin (hLs_lo j) (hLs_hi j) hG hL_lip hK_lip hGmax hG_le
      hd₀_pos hd₀ hp₀ hp₀d hδ hν hB hη₁ hgap hα F_orig p_orig x env hp h₀ hm₀ hx'
      (fun r => by
        have ht := hTerm1 (ell := ell) (M := M) (L := Ls j) (r := r) hell_le_m F_macro q_macro x' hα hq hq₁ hx'
        have hk_eq : (∑ w ∈ F_macro, q_macro w * (eventCount a b (rounded β α (x' w)) 0 m : ℝ)) = k_bar :=
          sum_congr rfl fun w _ => by rw [hrebase_ev w]
        exact ht.trans_eq (by dsimp only; rw [hk_eq]))
  -- Average `hper_j` over `j : Fin J_len` without expanding any local `let`s!
  have havg_J := avg_fin_const_two hJ_pos hper_j
  -- Apply the finite-window estimate (C) pointwise inside `meanShifts`, `∑ z ∈ P`, `∑ r_full`!
  have hPnorm_avg :
      ((∑ j : Fin J_len, meanShifts ell M (P_norm j)) / (J_len : ℝ)) ≤
        (m : ℝ) * (ρ + C_star / (J_len : ℝ) + C_G * (R₀ : ℝ) / (L_min : ℝ)) :=
    macro_Pnorm_avg_le (ell := ell) (M := M) (R₀ := R₀) (L_min := L_min)
      hp₀ hp₀1 F_macro q_macro hq hq₁ y env Ls hLemmaC
  -- Rewrite the `Exc_j` sum in `havg_J` and invoke `macro_div_M_combine`!
  have hMsub_nn : 0 ≤ (M : ℝ) - 1 := by
    have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMpos
    linarith only [h1]
  have hT_exc_eq :
      (∑ j : Fin J_len, (M : ℝ) * B * (Ls j : ℝ) * Exc_j j) / (J_len : ℝ) =
      (M : ℝ) * (B * ((∑ j : Fin J_len, (Ls j : ℝ) * Exc_j j) / (J_len : ℝ))) := by
    have hpull : (∑ j : Fin J_len, (M : ℝ) * B * (Ls j : ℝ) * Exc_j j) =
        (M : ℝ) * (B * ∑ j : Fin J_len, (Ls j : ℝ) * Exc_j j) := by
      rw [mul_sum, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [hpull, mul_div_assoc, mul_div_assoc]
  rw [hT_exc_eq] at havg_J
  exact macro_div_M_combine (L_lip := (L_lip : ℝ)) (K_lip := (K_lip : ℝ))
    (logJ := Real.log ((errorAlphabet (a + b)).card : ℝ))
    (vΦ := Φ_m) (vTail := Tail_m) (vCost := Cost_m) (vBdry := Bdry_m)
    (vL := L_bar) (vH := H_bar) (vk := k_bar)
    (vExc := (∑ j : Fin J_len, (Ls j : ℝ) * Exc_j j) / (J_len : ℝ))
    (vP := (∑ j : Fin J_len, meanShifts ell M (P_norm j)) / (J_len : ℝ))
    hMposR hMsub_nn hβ hd₀_pos hν L_lip.coe_nonneg K_lip.coe_nonneg hGmax hCG hδ hρ hCstar
    hDcand hkbar_nn hHbar_nn hM_ratio hM_ell hPnorm_avg havg_J

end
end RationalSelfSimilarMeasures.RoundedOrbit
