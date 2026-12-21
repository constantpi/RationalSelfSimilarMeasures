import RationalSelfSimilarMeasures.Section14TermOne

/-!
# Section 14 (Phase 3b): Term 2 Bounds (Equations (55)–(56))

This module formalizes term 2 and Equations (55)–(56) in [The loss in the three terms](../PROOF.md#the-loss-in-the-three-terms):

1. `abs_residual_decay_of_zero_errors`: geometric decay `|z_i| = β^{-R₀} |z_{i+R₀}|`
   when `R₀` consecutive errors vanish.
2. `subwindow_potential_superposition_le`: pointwise potential comparison (Equation (56))
   on a complete subwindow `[t, t + L)`, retaining the original copy potentials with
   coefficient 1.
3. `sum_offset_lastR0_le`, `sum_preShiftUseCandBit_le`, `meanShifts_macroUseCand_interaction_le`:
   offset-average and shift-average bounds for the mismatch terms.
4. `subwindow_term2_fiber_le`: width-1 cell entropy + coordinate exponential coding
   on a fixed subwindow fiber `(P_H, Q)` (Equation (55) + `normalWindowCost`).
5. `macro_offsetAvg_term2_le`: full offset- and shift-averaged Term 2 bound on a
   macro-window `[a₀, a₀ + m)`, leaving the `normalWindowCost` term in exact Lemma (C) form.
-/

open Finset
open scoped BigOperators NNReal Classical

namespace RationalSelfSimilarMeasures.RoundedOrbit

open FiniteInformation

noncomputable section

/-! ### Part 1: Residual decay and pointwise potential superposition (Equation (56)) -/

/-- If `R₀` consecutive errors vanish starting at `i`, the residual decays geometrically by `β⁻¹ ^ R₀`. -/
theorem abs_residual_decay_of_zero_errors {a b : ℕ} (ha : 0 < a) (hab : a < b)
    {α x : ℝ} (i R₀ : ℕ)
    (hzero : ∀ d < R₀, error a b (rounded ((b : ℝ) / a) α x) (i + d) = 0) :
    let β := (b : ℝ) / a
    |residual β α x i| = β⁻¹ ^ R₀ * |residual β α x (i + R₀)| := by
  dsimp only
  let β := (b : ℝ) / a
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast (ha.trans hab)
  have hβ : 0 < β := div_pos hbR haR
  induction R₀ generalizing i with
  | zero => simp
  | succ R₀ ih =>
    have h0 : error a b (rounded β α x) i = 0 := hzero 0 (Nat.zero_lt_succ R₀)
    have hstep : residual β α x i = β⁻¹ * residual β α x (i + 1) := by
      have he := error_eq_residual (a := a) (b := b) ha.ne' α x i
      rw [h0, Int.cast_zero] at he
      dsimp only [β]
      field_simp [haR.ne', hbR.ne'] at he ⊢
      linarith
    have hrec := ih (i + 1) (fun d hd => by
      have := hzero (d + 1) (Nat.succ_lt_succ hd)
      rwa [show i + (d + 1) = i + 1 + d by omega] at this)
    rw [hstep, abs_mul, abs_of_nonneg (inv_pos.mpr hβ).le, hrec,
      show i + 1 + R₀ = i + (R₀ + 1) by omega, pow_succ', mul_assoc]

/-- When `u` is the unique subwindow use-candidate at `j`, `subwindowAggWord` picks `u`'s
original environment bit. -/
private theorem subwindowAggWord_of_unique_cand {Ω : Type*} {n M L : ℕ}
    (a b a₀ R₀ t : ℕ) (s : Fin M → ℕ) (y : Ω → ℕ → ℤ) (env : Ω → Fin n → Bool)
    (z : Fin M → Ω) (r_sub : Fin L → Bool) (j : Fin L) (u : Fin M)
    (hsu : s u ≤ t + j.val) (hltn : a₀ + (t + j.val - s u) < n)
    (hmem : u ∈ (univ : Finset (Fin M)).filter
      (fun u' => isSubwindowUseCand M L R₀ t s
        (fun u' j' => shiftedMacroError a b a₀ (s u') (y (z u')) (t + j'.val)) u' j))
    (huniq : ((univ : Finset (Fin M)).filter
      (fun u' => isSubwindowUseCand M L R₀ t s
        (fun u' j' => shiftedMacroError a b a₀ (s u') (y (z u')) (t + j'.val)) u' j)).card ≤ 1) :
    subwindowAggWord a b a₀ R₀ t s y env z r_sub j = env (z u) ⟨a₀ + (t + j.val - s u), hltn⟩ := by
  unfold subwindowAggWord aggEnv subwindowSelector
  dsimp only
  have hne : ((univ : Finset (Fin M)).filter
      (fun u' => isSubwindowUseCand M L R₀ t s
        (fun u' j' => shiftedMacroError a b a₀ (s u') (y (z u')) (t + j'.val)) u' j)).Nonempty :=
    ⟨u, hmem⟩
  rw [dif_pos hne]
  dsimp only
  rw [packSubwindowEnv_finProd]
  have hmin : ((univ : Finset (Fin M)).filter
      (fun u' => isSubwindowUseCand M L R₀ t s
        (fun u' j' => shiftedMacroError a b a₀ (s u') (y (z u')) (t + j'.val)) u' j)).min' hne = u :=
    Finset.card_le_one.mp huniq _ (Finset.min'_mem _ hne) u hmem
  rw [hmin, dif_pos ⟨hsu, hltn⟩]

/-- Pointwise Term 2 potential superposition bound (Equation (56)) on a single complete subwindow
`[t, t + L)` in `[0, m)`. -/
theorem subwindow_potential_superposition_le {Ω : Type*} {a b a₀ n m M R₀ t L : ℕ}
    (ha : 0 < a) (hab : a < b) (hc : a.Coprime b)
    (htL : t + L ≤ m) (ham : a₀ + m ≤ n)
    {G : Bool → ℝ → ℝ} (hG : ∀ b', Potential (G b'))
    {L_lip K_lip : ℝ≥0} (hL : ∀ b', LipschitzWith L_lip (G b'))
    (hK : ∀ b', LipschitzWith K_lip (deriv (G b')))
    {G_max : ℝ} (hGmax : 0 ≤ G_max) (hG_le : ∀ b' u, G b' u ≤ G_max)
    {y_a0 : ℤ} {α : ℝ} (hα : α ∈ alphaInterval)
    (x : Ω → ℝ) (env : Ω → Fin n → Bool)
    (s : Fin M → ℕ) (z : Fin M → Ω)
    (hz : ∀ u : Fin M, rounded ((b : ℝ) / a) α (((b : ℝ) / a) ^ a₀ * x (z u)) 0 = y_a0)
    (r_sub : Fin L → Bool) :
    let β := (b : ℝ) / a
    let y (w : Ω) := rounded β α (x w)
    let x' (w : Ω) := β ^ a₀ * x w
    let X := shiftedCopies ha hab hc hα y_a0 m x' (M := M)
    let W_sub := subwindowAggWord a b a₀ R₀ t s y env z r_sub
    orbitCost β G W_sub (∑ u : Fin M, β ^ t * X s z u) ≤
      (∑ u : Fin M, ∑ j ∈ range L,
        if hsu : s u ≤ t + j ∧ a₀ + (t + j - s u) < n then
          G (env (z u) ⟨a₀ + (t + j - s u), hsu.2⟩) (β ^ (a₀ + (t + j - s u)) * x (z u))
        else
          (L_lip : ℝ) * |extendedResidual β α (x' (z u)) ((t + j : ℤ) - s u)|) +
      (K_lip : ℝ) * (∑ j ∈ range L, pairInteraction univ (fun u : Fin M => residual β α (X s z u) (t + j))) +
      2 * G_max * (∑ j ∈ range L,
        pairInteraction univ (fun u : Fin M =>
          if isMacroUseCand a b a₀ m R₀ s (fun u' => y (z u')) u (t + j) then (1 : ℝ) else 0)) +
      (K_lip : ℝ) * β⁻¹ ^ R₀ * (∑ u : Fin M, ∑ j ∈ range L,
        if s u ≤ t + j ∧ j + R₀ ≤ L then
          |residual β α (x' (z u)) (t + j - s u + R₀)|
        else 0) +
      (K_lip : ℝ) * (∑ u : Fin M, ∑ j ∈ range L,
        if s u ≤ t + j ∧ L < j + R₀ + 1 then
          |residual β α (x' (z u)) (t + j - s u)|
        else 0) := by
  dsimp only
  let β := (b : ℝ) / a
  let y (w : Ω) := rounded β α (x w)
  let x' (w : Ω) := β ^ a₀ * x w
  let X := shiftedCopies ha hab hc hα y_a0 m x' (M := M)
  let W_sub := subwindowAggWord a b a₀ R₀ t s y env z r_sub
  let v : Fin M → Fin L → ℤ := fun u j => shiftedMacroError a b a₀ (s u) (y (z u)) (t + j.val)
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hβ : 1 < β := (one_lt_div haR).mpr (by exact_mod_cast hab)
  have hper (b' : Bool) (r' : ℝ) (k : ℤ) : G b' (r' + (k : ℝ)) = G b' r' := by
    simpa only [mul_one] using (hG b').periodic.int_mul k r'
  have hG_lip_zero (b' : Bool) (u : ℝ) : G b' u ≤ (L_lip : ℝ) * |u| := by
    simpa only [Real.dist_eq, (hG b').at_zero, sub_zero, abs_of_nonneg ((hG b').nonneg u)] using
      (hL b').dist_le_mul u 0
  have hrebase_y (w : Ω) (k : ℕ) : rounded β α (x' w) k = y w (a₀ + k) := by
    change ⌊β ^ k * (β ^ a₀ * x w) + α⌋ = ⌊β ^ (a₀ + k) * x w + α⌋
    rw [pow_add]; congr 2; ring
  have hrebase_e (w : Ω) (k : ℕ) : error a b (rounded β α (x' w)) k = error a b (y w) (a₀ + k) := by
    unfold error; rw [hrebase_y, hrebase_y, Nat.add_assoc]
  have hrebase_res (w : Ω) (k : ℕ) : residual β α (x' w) k = residual β α (x w) (a₀ + k) := by
    unfold residual
    rw [hrebase_y, pow_add]
    ring
  have hpt (j : Fin L) :
      G (W_sub j) (β ^ j.val * ∑ u : Fin M, β ^ t * X s z u) ≤
        (∑ u : Fin M,
          if hsu : s u ≤ t + j.val ∧ a₀ + (t + j.val - s u) < n then
            G (env (z u) ⟨a₀ + (t + j.val - s u), hsu.2⟩) (β ^ (a₀ + (t + j.val - s u)) * x (z u))
          else
            (L_lip : ℝ) * |extendedResidual β α (x' (z u)) ((t + j.val : ℤ) - s u)|) +
        (K_lip : ℝ) * pairInteraction univ (fun u : Fin M => residual β α (X s z u) (t + j.val)) +
        2 * G_max * pairInteraction univ (fun u : Fin M =>
          if isMacroUseCand a b a₀ m R₀ s (fun u' => y (z u')) u (t + j.val) then (1 : ℝ) else 0) +
        (K_lip : ℝ) * β⁻¹ ^ R₀ * (∑ u : Fin M,
          if s u ≤ t + j.val ∧ j.val + R₀ ≤ L then
            |residual β α (x' (z u)) (t + j.val - s u + R₀)|
          else 0) +
        (K_lip : ℝ) * (∑ u : Fin M,
          if s u ≤ t + j.val ∧ L < j.val + R₀ + 1 then
            |residual β α (x' (z u)) (t + j.val - s u)|
          else 0) := by
    have hshift_arg :
        G (W_sub j) (β ^ j.val * ∑ u : Fin M, β ^ t * X s z u) =
          G (W_sub j) (∑ u : Fin M, residual β α (X s z u) (t + j.val)) := by
      have heq : β ^ j.val * (∑ u : Fin M, β ^ t * X s z u) =
          (∑ u : Fin M, residual β α (X s z u) (t + j.val)) +
            ((∑ u : Fin M, rounded β α (X s z u) (t + j.val) : ℤ) : ℝ) := by
        simp only [residual, mul_sum, Int.cast_sum, sum_sub_distrib, sub_add_cancel]
        refine sum_congr rfl fun u _ => ?_
        rw [pow_add]; ring
      rw [heq, hper]
    rw [hshift_arg]
    refine (potential_sum_le univ (fun u : Fin M => residual β α (X s z u) (t + j.val))
      (hG (W_sub j)) (hK (W_sub j))).trans ?_
    let cands := (univ : Finset (Fin M)).filter (fun u => isSubwindowUseCand M L R₀ t s v u j)
    let macroCands := (univ : Finset (Fin M)).filter
      (fun u => isMacroUseCand a b a₀ m R₀ s (fun u' => y (z u')) u (t + j.val))
    have hcands_sub : cands ⊆ macroCands := by
      intro u hu
      rw [mem_filter] at hu ⊢
      refine ⟨mem_univ _, hu.2.1, ?_⟩
      obtain ⟨d, hd, hlt, hne⟩ := hu.2.2
      refine ⟨d, hd, by omega, ?_⟩
      simpa only [v, Nat.add_assoc] using hne
    have hcopy (u : Fin M) :
        G (W_sub j) (residual β α (X s z u) (t + j.val)) ≤
          (if hsu : s u ≤ t + j.val ∧ a₀ + (t + j.val - s u) < n then
            G (env (z u) ⟨a₀ + (t + j.val - s u), hsu.2⟩) (β ^ (a₀ + (t + j.val - s u)) * x (z u))
          else
            (L_lip : ℝ) * |extendedResidual β α (x' (z u)) ((t + j.val : ℤ) - s u)|) +
          (if u ∈ cands ∧ 2 ≤ cands.card then G_max else 0) +
          (K_lip : ℝ) * β⁻¹ ^ R₀ *
            (if s u ≤ t + j.val ∧ j.val + R₀ ≤ L then
              |residual β α (x' (z u)) (t + j.val - s u + R₀)|
            else 0) +
          (K_lip : ℝ) *
            (if s u ≤ t + j.val ∧ L < j.val + R₀ + 1 then
              |residual β α (x' (z u)) (t + j.val - s u)|
            else 0) := by
      have hres_eq : residual β α (X s z u) (t + j.val) =
          extendedResidual β α (x' (z u)) ((t + j.val : ℤ) - s u) :=
        residual_shiftedStart ha hab hc hα (hz u) (by omega)
      have hnonneg1 : 0 ≤ (if u ∈ cands ∧ 2 ≤ cands.card then G_max else 0) := by
        split_ifs <;> linarith
      have hnonneg2 : 0 ≤ (K_lip : ℝ) * β⁻¹ ^ R₀ *
          (if s u ≤ t + j.val ∧ j.val + R₀ ≤ L then
            |residual β α (x' (z u)) (t + j.val - s u + R₀)| else 0) := by
        split_ifs <;> positivity
      have hnonneg3 : 0 ≤ (K_lip : ℝ) *
          (if s u ≤ t + j.val ∧ L < j.val + R₀ + 1 then
            |residual β α (x' (z u)) (t + j.val - s u)| else 0) := by
        split_ifs <;> positivity
      by_cases hsu : s u ≤ t + j.val
      · have hlt_n : a₀ + (t + j.val - s u) < n := by omega
        rw [dif_pos ⟨hsu, hlt_n⟩]
        have hres_nat : residual β α (X s z u) (t + j.val) =
            residual β α (x' (z u)) (t + j.val - s u) := by
          rw [hres_eq, show (t + j.val : ℤ) - s u = ((t + j.val - s u : ℕ) : ℤ) by omega,
            extendedResidual_nat]
        have hG_orig_nonneg : 0 ≤ G (env (z u) ⟨a₀ + (t + j.val - s u), hlt_n⟩)
            (β ^ (a₀ + (t + j.val - s u)) * x (z u)) := (hG _).nonneg _
        by_cases huc : u ∈ cands
        · by_cases hcard : 2 ≤ cands.card
          · have hconf_val : (if u ∈ cands ∧ 2 ≤ cands.card then G_max else 0) = G_max :=
              if_pos ⟨huc, hcard⟩
            rw [hconf_val]
            linarith [hG_le (W_sub j) (residual β α (X s z u) (t + j.val))]
          · have hW_eq : W_sub j = env (z u) ⟨a₀ + (t + j.val - s u), hlt_n⟩ :=
              subwindowAggWord_of_unique_cand a b a₀ R₀ t s y env z r_sub j u hsu hlt_n huc
                (by dsimp only [cands, v] at hcard; omega)
            have hG_eq : G (W_sub j) (residual β α (X s z u) (t + j.val)) =
                G (env (z u) ⟨a₀ + (t + j.val - s u), hlt_n⟩) (β ^ (a₀ + (t + j.val - s u)) * x (z u)) := by
              rw [hW_eq, hres_nat, hrebase_res]
              unfold residual
              have he : β ^ (a₀ + (t + j.val - s u)) * x (z u) - (rounded β α (x (z u)) (a₀ + (t + j.val - s u)) : ℝ) =
                  β ^ (a₀ + (t + j.val - s u)) * x (z u) + ((-rounded β α (x (z u)) (a₀ + (t + j.val - s u)) : ℤ) : ℝ) := by
                push_cast; ring
              rw [he, hper]
            rw [hG_eq]
            linarith
        · have hquad := potential_le_quadratic (hG (W_sub j)) (hK (W_sub j)) (residual β α (x' (z u)) (t + j.val - s u))
          rw [hres_nat]
          have habs_le1 : |residual β α (x' (z u)) (t + j.val - s u)| ≤ 1 :=
            (abs_residual_le hα _).trans (by norm_num)
          by_cases hjR : j.val + R₀ ≤ L
          · have hzero (d : ℕ) (hd : d < R₀) :
                error a b (rounded β α (x' (z u))) (t + j.val - s u + d) = 0 := by
              by_contra hne
              apply huc
              rw [mem_filter]
              refine ⟨mem_univ _, hsu, d, hd, by omega, ?_⟩
              dsimp only [v, shiftedMacroError]
              rw [if_neg (by omega), ← hrebase_e]
              have hidx : t + (j.val + d) - s u = t + j.val - s u + d := by omega
              rwa [hidx]
            have hdec := abs_residual_decay_of_zero_errors ha hab (α := α) (x := x' (z u))
              (t + j.val - s u) R₀ hzero
            have hsq_le : |residual β α (x' (z u)) (t + j.val - s u)| ^ 2 ≤
                β⁻¹ ^ R₀ * |residual β α (x' (z u)) (t + j.val - s u + R₀)| := by
              calc
                |residual β α (x' (z u)) (t + j.val - s u)| ^ 2
                    ≤ |residual β α (x' (z u)) (t + j.val - s u)| * 1 := by
                  rw [pow_two]
                  exact mul_le_mul_of_nonneg_left habs_le1 (abs_nonneg _)
                _ = β⁻¹ ^ R₀ * |residual β α (x' (z u)) (t + j.val - s u + R₀)| := by
                  rw [mul_one]; exact hdec
            have hterm2 : (if s u ≤ t + j.val ∧ j.val + R₀ ≤ L then
                |residual β α (x' (z u)) (t + j.val - s u + R₀)| else 0) =
                |residual β α (x' (z u)) (t + j.val - s u + R₀)| := if_pos ⟨hsu, hjR⟩
            rw [hterm2]
            have hmul := mul_le_mul_of_nonneg_left hsq_le K_lip.coe_nonneg
            linarith
          · have hsq_le : |residual β α (x' (z u)) (t + j.val - s u)| ^ 2 ≤
                |residual β α (x' (z u)) (t + j.val - s u)| := by
              nlinarith [abs_nonneg (residual β α (x' (z u)) (t + j.val - s u))]
            have hterm3 : (if s u ≤ t + j.val ∧ L < j.val + R₀ + 1 then
                |residual β α (x' (z u)) (t + j.val - s u)| else 0) =
                |residual β α (x' (z u)) (t + j.val - s u)| := if_pos ⟨hsu, by omega⟩
            rw [hterm3]
            have hmul := mul_le_mul_of_nonneg_left hsq_le K_lip.coe_nonneg
            linarith
      · rw [dif_neg (fun h => hsu h.1), hres_eq]
        have hlip := hG_lip_zero (W_sub j) (extendedResidual β α (x' (z u)) ((t + j.val : ℤ) - s u))
        linarith
    have hsum_u := sum_le_sum fun u (_ : u ∈ (univ : Finset (Fin M))) => hcopy u
    simp only [sum_add_distrib, ← mul_sum] at hsum_u
    have hconf :
        (∑ u : Fin M, if u ∈ cands ∧ 2 ≤ cands.card then G_max else 0) ≤
          2 * G_max * pairInteraction univ (fun u : Fin M =>
            if isMacroUseCand a b a₀ m R₀ s (fun u' => y (z u')) u (t + j.val) then (1 : ℝ) else 0) := by
      have hp_eq : pairInteraction univ (fun u : Fin M =>
          if isMacroUseCand a b a₀ m R₀ s (fun u' => y (z u')) u (t + j.val) then (1 : ℝ) else 0) =
          (macroCands.card : ℝ) * ((macroCands.card : ℝ) - 1) / 2 := by
        have hf : (fun u : Fin M => if isMacroUseCand a b a₀ m R₀ s (fun u' => y (z u')) u (t + j.val) then (1 : ℝ) else 0) =
            (fun u : Fin M => if u ∈ macroCands then (1 : ℝ) else 0) := by
          funext u; simp [macroCands]
        rw [hf]
        convert pairInteraction_indicator macroCands using 2
        funext u; by_cases h : u ∈ macroCands <;> simp [h]
      rw [hp_eq]
      by_cases h2 : 2 ≤ cands.card
      · have hle_m : cands.card ≤ macroCands.card := card_le_card hcands_sub
        have hsum_eq : (∑ u : Fin M, if u ∈ cands ∧ 2 ≤ cands.card then G_max else 0) =
            (cands.card : ℝ) * G_max := by
          simp only [h2, and_true, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
        rw [hsum_eq]
        have hcR : (cands.card : ℝ) ≤ (macroCands.card : ℝ) := by exact_mod_cast hle_m
        have hm2 : (2 : ℝ) ≤ (macroCands.card : ℝ) := by exact_mod_cast (h2.trans hle_m)
        have hquad : (cands.card : ℝ) ≤ (macroCands.card : ℝ) * ((macroCands.card : ℝ) - 1) := by
          nlinarith
        have hmul := mul_le_mul_of_nonneg_left hquad hGmax
        linarith
      · have hsum_zero : (∑ u : Fin M, if u ∈ cands ∧ 2 ≤ cands.card then G_max else 0) = 0 :=
          sum_eq_zero fun u _ => if_neg (fun h => h2 h.2)
        rw [hsum_zero]
        have hm0 : 0 ≤ (macroCands.card : ℝ) * ((macroCands.card : ℝ) - 1) / 2 := by
          cases macroCands.card with
          | zero => simp
          | succ k => simp only [Nat.cast_succ, add_sub_cancel_right]; positivity
        positivity
    linarith
  unfold orbitCost
  refine (sum_le_sum fun j _ => hpt j).trans_eq ?_
  simp only [sum_add_distrib, ← mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun j => ∑ u : Fin M,
        if hsu : s u ≤ t + j ∧ a₀ + (t + j - s u) < n then
          G (env (z u) ⟨a₀ + (t + j - s u), hsu.2⟩) (β ^ (a₀ + (t + j - s u)) * x (z u))
        else
          (L_lip : ℝ) * |extendedResidual β α (x' (z u)) ((t + j : ℤ) - s u)|) L,
    Fin.sum_univ_eq_sum_range (fun j =>
      pairInteraction univ (fun u : Fin M => residual β α (X s z u) (t + j))) L,
    Fin.sum_univ_eq_sum_range (fun j =>
      pairInteraction univ (fun u : Fin M =>
        if isMacroUseCand a b a₀ m R₀ s (fun u' => y (z u')) u (t + j) then (1 : ℝ) else 0)) L,
    Fin.sum_univ_eq_sum_range (fun j => ∑ u : Fin M,
      if s u ≤ t + j ∧ j + R₀ ≤ L then |residual β α (x' (z u)) (t + j - s u + R₀)| else 0) L,
    Fin.sum_univ_eq_sum_range (fun j => ∑ u : Fin M,
      if s u ≤ t + j ∧ L < j + R₀ + 1 then |residual β α (x' (z u)) (t + j - s u)| else 0) L]
  rw [sum_comm (s := range L) (t := (univ : Finset (Fin M))),
    sum_comm (s := range L) (t := (univ : Finset (Fin M))),
    sum_comm (s := range L) (t := (univ : Finset (Fin M)))]

/-! ### Part 2: Offset average of right-end sites & shift average of use-candidate conflicts -/

/-- Offset average of the last-`R₀` positions of complete length-`L` subwindows in `[0, m)`. -/
theorem sum_offset_lastR0_le (m R₀ : ℕ) {L : ℕ} (hL : 0 < L)
    (f : ℕ → ℝ) (hf : ∀ q < m, 0 ≤ f q) :
    (∑ r ∈ range L, ∑ t ∈ offsetWindowStarts m L r,
        ∑ j ∈ range L, if L < j + R₀ + 1 then f (t + j) else 0) / (L : ℝ) ≤
      ((R₀ : ℝ) / (L : ℝ)) * ∑ q ∈ range m, f q := by
  have hLposR : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  rw [sum_offsetWindowStarts m hL]
  split_ifs with hLm
  · rw [sum_comm]
    have hinner (j : ℕ) (hj : j ∈ range L) :
        (∑ t ∈ range (m - L + 1), if L < j + R₀ + 1 then f (t + j) else 0) ≤
          if L < j + R₀ + 1 then ∑ q ∈ range m, f q else 0 := by
      split_ifs
      · let emb : ℕ ↪ ℕ := ⟨fun t => t + j, fun _ _ h => Nat.add_right_cancel h⟩
        have hsub : (range (m - L + 1)).map emb ⊆ range m := by
          intro q hq
          obtain ⟨t, ht, rfl⟩ := mem_map.mp hq
          have ht' := mem_range.mp ht
          have hj' := mem_range.mp hj
          rw [mem_range]; change t + j < m; omega
        calc
          ∑ t ∈ range (m - L + 1), f (t + j)
              = ∑ q ∈ (range (m - L + 1)).map emb, f q := by rw [sum_map]; rfl
          _ ≤ ∑ q ∈ range m, f q := sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => hf q (mem_range.mp hq)
      · simp
    have hsum := (sum_le_sum hinner).trans_eq (by
      rw [← sum_filter, sum_const, nsmul_eq_mul])
    have hcard : ((range L).filter (fun j => L < j + R₀ + 1)).card ≤ R₀ := by
      have hinj : Set.InjOn (fun j => L - 1 - j)
          (↑((range L).filter (fun j => L < j + R₀ + 1)) : Set ℕ) := by
        intro j₁ hj₁ j₂ hj₂ heq
        dsimp only at heq
        have h1 := mem_range.mp (mem_filter.mp hj₁).1
        have h2 := mem_range.mp (mem_filter.mp hj₂).1
        omega
      calc
        ((range L).filter (fun j => L < j + R₀ + 1)).card
            = (((range L).filter (fun j => L < j + R₀ + 1)).image (fun j => L - 1 - j)).card :=
          (card_image_of_injOn hinj).symm
        _ ≤ (range R₀).card := card_le_card fun k hk => by
          obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
          have h1 := mem_range.mp (mem_filter.mp hj).1
          have h2 := (mem_filter.mp hj).2
          exact mem_range.mpr (by omega)
        _ = R₀ := card_range R₀
    have hf_nonneg : 0 ≤ ∑ q ∈ range m, f q := sum_nonneg fun q hq => hf q (mem_range.mp hq)
    have hle : (((range L).filter (fun j => L < j + R₀ + 1)).card : ℝ) * (∑ q ∈ range m, f q) ≤
        (R₀ : ℝ) * (∑ q ∈ range m, f q) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hf_nonneg
    rw [div_le_iff₀ hLposR, div_mul_eq_mul_div, div_mul_cancel₀ _ hLposR.ne']
    linarith
  · rw [zero_div]
    exact mul_nonneg (by positivity) (sum_nonneg fun q hq => hf q (mem_range.mp hq))

/-- Pre-shift use-candidate indicator on `[0, m)`: marks every `i < m` within `R₀` steps before a
nonzero error at `a₀ + k` (`k < m`). Its total sum is at most `R₀ * eventCount`. -/
def preShiftUseCandBit (a b a₀ m R₀ : ℕ) (y : ℕ → ℤ) (i : ℕ) : ℝ :=
  if ∃ d : ℕ, d < R₀ ∧ i + d < m ∧ error a b y (a₀ + (i + d)) ≠ 0 then 1 else 0

theorem sum_preShiftUseCandBit_le (a b a₀ m R₀ : ℕ) (y : ℕ → ℤ) :
    (∑ i ∈ range m, preShiftUseCandBit a b a₀ m R₀ y i) ≤
      (R₀ : ℝ) * (eventCount a b y a₀ m : ℝ) := by
  let S := (range m).filter (fun i => ∃ d : ℕ, d < R₀ ∧ i + d < m ∧ error a b y (a₀ + (i + d)) ≠ 0)
  let E := (range m).filter (fun k => error a b y (a₀ + k) ≠ 0)
  have hlhs : (∑ i ∈ range m, preShiftUseCandBit a b a₀ m R₀ y i) = (S.card : ℝ) := by
    unfold preShiftUseCandBit
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hE : E.card = eventCount a b y a₀ m := rfl
  have hsub : S ⊆ E.biUnion (fun k => Icc (k + 1 - R₀) k) := by
    intro i hi
    obtain ⟨him, d, hd, hid, hne⟩ := mem_filter.mp hi
    exact mem_biUnion.mpr ⟨i + d, mem_filter.mpr ⟨mem_range.mpr hid, hne⟩,
      mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hcard : S.card ≤ R₀ * E.card := by
    calc
      S.card ≤ (E.biUnion (fun k => Icc (k + 1 - R₀) k)).card := card_le_card hsub
      _ ≤ ∑ k ∈ E, (Icc (k + 1 - R₀) k).card := card_biUnion_le
      _ ≤ ∑ _k ∈ E, R₀ := by
        refine sum_le_sum fun k _ => ?_
        rw [Nat.card_Icc]
        omega
      _ = R₀ * E.card := by simp [mul_comm]
  rw [hlhs, ← hE]
  exact_mod_cast hcard

private def natToIntEmb2 : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩

/-- Shift-average bound for the macro-window use-candidate pair interaction (Case C of Eq (56)). -/
theorem meanShifts_macroUseCand_interaction_le {Ω : Type*} {a b a₀ m ell M R₀ : ℕ}
    (F_macro : Finset Ω) (q_macro : Ω → ℝ) (y : Ω → ℕ → ℤ)
    (hq : ∀ w ∈ F_macro, 0 ≤ q_macro w) (hq₁ : ∑ w ∈ F_macro, q_macro w = 1) :
    let P := Fintype.piFinset (fun _ : Fin M => F_macro)
    let Q := productMass (fun _ : Fin M => q_macro)
    let k_bar := ∑ w ∈ F_macro, q_macro w * (eventCount a b (y w) a₀ m : ℝ)
    meanShifts ell M (fun s => ∑ z ∈ P, Q z * ∑ q ∈ range m,
        pairInteraction univ (fun u : Fin M =>
          if isMacroUseCand a b a₀ m R₀ s (fun u' => y (z u')) u q then (1 : ℝ) else 0)) ≤
      (M : ℝ) * ((M : ℝ) - 1) / 2 * (((R₀ : ℝ) * k_bar) ^ 2 / ((ell : ℝ) + 1)) := by
  dsimp only
  let P := Fintype.piFinset (fun _ : Fin M => F_macro)
  let Q := productMass (fun _ : Fin M => q_macro)
  let k_bar := ∑ w ∈ F_macro, q_macro w * (eventCount a b (y w) a₀ m : ℝ)
  let D := (range m).map natToIntEmb2
  let A (w : Ω) (i : ℤ) : ℝ := preShiftUseCandBit a b a₀ m R₀ (y w) i.toNat
  have hA_nonneg (w : Ω) (i : ℤ) : 0 ≤ A w i := by unfold A preShiftUseCandBit; split_ifs <;> norm_num
  have hbase := sampled_shift_interaction_le (ι := Fin M) F_macro q_macro hq hq₁ D D A
    (fun w _ i _ => hA_nonneg w i) ell
  simp only [Fintype.card_fin] at hbase
  have hsum_A (w : Ω) : (∑ i ∈ D, A w i) ≤ (R₀ : ℝ) * (eventCount a b (y w) a₀ m : ℝ) := by
    rw [show D = (range m).map natToIntEmb2 from rfl, sum_map]
    exact sum_preShiftUseCandBit_le a b a₀ m R₀ (y w)
  have hexp_A : (∑ w ∈ F_macro, q_macro w * ∑ i ∈ D, A w i) ≤ (R₀ : ℝ) * k_bar := by
    calc
      ∑ w ∈ F_macro, q_macro w * ∑ i ∈ D, A w i
          ≤ ∑ w ∈ F_macro, q_macro w * ((R₀ : ℝ) * (eventCount a b (y w) a₀ m : ℝ)) :=
        sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (hsum_A w) (hq w hw)
      _ = (R₀ : ℝ) * k_bar := by simp only [k_bar, mul_left_comm (q_macro _) (R₀ : ℝ), ← mul_sum]
  have hsq : (∑ w ∈ F_macro, q_macro w * ∑ i ∈ D, A w i) ^ 2 ≤ ((R₀ : ℝ) * k_bar) ^ 2 :=
    pow_le_pow_left₀ (sum_nonneg fun w hw => mul_nonneg (hq w hw) (sum_nonneg fun i _ => hA_nonneg w i)) hexp_A 2
  have hMcoef : 0 ≤ (M : ℝ) * ((M : ℝ) - 1) / 2 := by
    cases M with
    | zero => simp
    | succ k => simp only [Nat.cast_succ, add_sub_cancel_right]; positivity
  have hpt (s : Fin M → ℕ) (z : Fin M → Ω) (q : ℕ) (hqm : q < m) :
      pairInteraction univ (fun u : Fin M =>
          if isMacroUseCand a b a₀ m R₀ s (fun u' => y (z u')) u q then (1 : ℝ) else 0) ≤
        pairInteraction univ (fun u : Fin M => shiftedWeight D (A (z u)) (s u) (q : ℤ)) := by
    rw [pairInteraction_eq_half_sum, pairInteraction_eq_half_sum]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
    have hcoord (u' : Fin M) :
        |(if isMacroUseCand a b a₀ m R₀ s (fun w' => y (z w')) u' q then (1 : ℝ) else 0)| ≤
          |shiftedWeight D (A (z u')) (s u') (q : ℤ)| := by
      split_ifs with hcand
      · rw [abs_one]
        obtain ⟨hsu, d, hd, hqd, hne⟩ := hcand
        have hmemD : (q : ℤ) - s u' ∈ D :=
          mem_map.mpr ⟨q - s u', mem_range.mpr (by omega), by change ((q - s u' : ℕ) : ℤ) = (q : ℤ) - s u'; omega⟩
        rw [shiftedWeight, if_pos hmemD, abs_of_nonneg (hA_nonneg _ _)]
        unfold A preShiftUseCandBit
        have htoNat : ((q : ℤ) - s u').toNat = q - s u' := by omega
        rw [htoNat, if_pos]
        refine ⟨d, hd, by omega, ?_⟩
        unfold shiftedMacroError at hne
        rw [if_neg (by omega)] at hne
        have hidx : q + d - s u' = q - s u' + d := by omega
        rwa [hidx] at hne
      · rw [abs_zero]; exact abs_nonneg _
    exact mul_le_mul (hcoord u) (hcoord v) (abs_nonneg _) (abs_nonneg _)
  let f (z : Fin M → Ω) (s : Fin M → ℕ) :=
    ∑ q ∈ range m, pairInteraction univ (fun u : Fin M =>
      shiftedWeight D (A (z u)) (s u) (q : ℤ))
  have hQ (z : Fin M → Ω) (hz : z ∈ P) : 0 ≤ Q z := prodMass_nonneg F_macro q_macro hq hz
  have hle_mean :
      meanShifts ell M (fun s => ∑ z ∈ P, Q z * ∑ q ∈ range m,
        pairInteraction univ (fun u : Fin M =>
          if isMacroUseCand a b a₀ m R₀ s (fun u' => y (z u')) u q then (1 : ℝ) else 0)) ≤
      meanShifts ell M (fun s => ∑ z ∈ P, Q z * f z s) :=
    meanShifts_le fun s _ => sum_le_sum fun z hz =>
      mul_le_mul_of_nonneg_left (sum_le_sum fun q hq' => hpt s z q (mem_range.mp hq')) (hQ z hz)
  have hmean_eq :
      meanShifts ell M (fun s => ∑ z ∈ P, Q z * f z s) =
      (∑ w ∈ Fintype.piFinset (fun _ : Fin M => F_macro ×ˢ range (ell + 1)),
        productMass (fun _ => shiftSampleMass q_macro ell) w *
          f (fun i => (w i).1) (fun i => (w i).2)) := by
    symm
    refine (sum_congr (piFinset_congr_decEq _ _ _) fun _ _ => rfl).trans
      ((sum_shiftProduct_eq F_macro q_macro ell M f).trans ?_)
    unfold meanShifts shiftConfigurations
    congr 1
    exact sum_congr (piFinset_congr_decEq _ _ _) fun s _ =>
      sum_congr (piFinset_congr_decEq _ _ _) fun _ _ => rfl
  have heqD (w : Fin M → Ω × ℕ) :
      (∑ k ∈ D, pairInteraction univ (fun i => shiftedWeight D (A (w i).1) (w i).2 k)) =
        f (fun i => (w i).1) (fun i => (w i).2) := by
    rw [show D = (range m).map natToIntEmb2 from rfl, sum_map]
    rfl
  simp_rw [heqD] at hbase
  have hbase' :
      (∑ w ∈ Fintype.piFinset (fun _ : Fin M => F_macro ×ˢ range (ell + 1)),
        productMass (fun _ => shiftSampleMass q_macro ell) w *
          f (fun i => (w i).1) (fun i => (w i).2)) ≤
      (M : ℝ) * ((M : ℝ) - 1) / 2 *
        ((∑ w ∈ F_macro, q_macro w * ∑ i ∈ D, A w i) ^ 2 / ((ell : ℝ) + 1)) := by
    refine le_trans (le_of_eq ?_) hbase
    exact sum_congr (piFinset_congr_decEq _ _ _) fun _ _ => rfl
  rw [hmean_eq] at hle_mean
  exact hle_mean.trans (hbase'.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hsq (by positivity)) hMcoef))

/-! ### Part 3: Term 2 cell + rounding entropy bound (Equation (55) + `normalWindowCost`) -/

/-- **Term 2 bound on a fixed subwindow fiber `(P_H, Q)`** (unnormalized weight `Q`, scaled by
the fiber mass `m_H = ∑ z ∈ P_H, Q z`). -/
theorem subwindow_term2_fiber_le {Ω : Type*} {a b a₀ n m M R₀ t L : ℕ}
    (ha : 0 < a) (hab : a < b) (hc : a.Coprime b)
    (htL : t + L ≤ m)
    {G : Bool → ℝ → ℝ} (hG : ∀ b', Potential (G b'))
    {L_lip : ℝ≥0} (hL : ∀ b', LipschitzWith L_lip (G b'))
    {d₀ p₀ ν : ℝ} (hp₀ : 0 < p₀) (hp₀1 : p₀ < 1) (hν : 1 ≤ ν)
    {y_a0 : ℤ} {α : ℝ} (hα : α ∈ alphaInterval)
    (F_macro : Finset Ω) (q_macro x : Ω → ℝ) (env : Ω → Fin n → Bool)
    (hq : ∀ w ∈ F_macro, 0 ≤ q_macro w)
    (hx : ∀ w ∈ F_macro, rounded ((b : ℝ) / a) α (((b : ℝ) / a) ^ a₀ * x w) 0 = y_a0)
    (s : Fin M → ℕ) (hv : Fin M → Fin t → ℤ) :
    let β := (b : ℝ) / a
    let y (w : Ω) := rounded β α (x w)
    let x' (w : Ω) := β ^ a₀ * x w
    let e' (w : Ω) := error a b (rounded β α (x' w))
    let P := Fintype.piFinset (fun _ : Fin M => F_macro)
    let Q := productMass (fun _ : Fin M => q_macro)
    let X := shiftedCopies ha hab hc hα y_a0 m x' (M := M)
    let subHist (z : Fin M → Ω) (u : Fin M) (j : Fin t) := shiftedDigit (s u) (e' (z u)) j.val
    let P_H := P.filter (fun z => subHist z = hv)
    let P_H_aug := P_H ×ˢ (univ : Finset (Fin L → Bool))
    let Q_aug (p : (Fin M → Ω) × (Fin L → Bool)) := Q p.1 * bernoulliProductMass p₀ L p.2
    let W_sub (p : (Fin M → Ω) × (Fin L → Bool)) := subwindowAggWord a b a₀ R₀ t s y env p.1 p.2
    let Y_sub (p : (Fin M → Ω) × (Fin L → Bool)) (j : Fin (L + 1)) :=
      ∑ u : Fin M, rounded β α (X s p.1 u) (t + j.val)
    (∑ w ∈ (P_H_aug.image W_sub).filter (fun w => wordTrueFrac w ≤ d₀),
        entropy (P_H_aug.filter (fun p => W_sub p = w)) Q_aug Y_sub) ≤
      ν * (∑ z ∈ P_H, Q z * ∑ j ∈ range (L + 1),
        |(roundingDifference univ β α (X s z) (t + j) : ℝ)|) +
      (∑ z ∈ P_H, Q z) *
        (4 * ((L : ℝ) + 1) * Real.exp (-ν) + (L_lip : ℝ) / (β - 1) +
          Real.log 3 + Real.log ((L : ℝ) + 2)) +
      (∑ z ∈ P_H, Q z * ∑ r_sub : Fin L → Bool, bernoulliProductMass p₀ L r_sub *
        orbitCost β G (W_sub (z, r_sub)) (∑ u : Fin M, β ^ t * X s z u)) +
      (∑ z ∈ P_H, Q z * ∑ r_sub : Fin L → Bool, bernoulliProductMass p₀ L r_sub *
        (if wordTrueFrac (W_sub (z, r_sub)) ≤ d₀ then normalWindowCost β G (W_sub (z, r_sub)) else 0)) := by
  dsimp only
  let β := (b : ℝ) / a
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hβ : 1 < β := (one_lt_div haR).mpr (by exact_mod_cast hab)
  let y (w : Ω) := rounded β α (x w)
  let x' (w : Ω) := β ^ a₀ * x w
  let e' (w : Ω) := error a b (rounded β α (x' w))
  let P := Fintype.piFinset (fun _ : Fin M => F_macro)
  let Q := productMass (fun _ : Fin M => q_macro)
  let X := shiftedCopies ha hab hc hα y_a0 m x' (M := M)
  let subHist (z : Fin M → Ω) (u : Fin M) (j : Fin t) := shiftedDigit (s u) (e' (z u)) j.val
  let P_H := P.filter (fun z => subHist z = hv)
  let πL := bernoulliProductMass p₀ L
  let P_H_aug := P_H ×ˢ (univ : Finset (Fin L → Bool))
  let Q_aug (p : (Fin M → Ω) × (Fin L → Bool)) := Q p.1 * πL p.2
  let W_sub (p : (Fin M → Ω) × (Fin L → Bool)) := subwindowAggWord a b a₀ R₀ t s y env p.1 p.2
  let Y_sub (p : (Fin M → Ω) × (Fin L → Bool)) (j : Fin (L + 1)) :=
    ∑ u : Fin M, rounded β α (X s p.1 u) (t + j.val)
  let X_sum (z : Fin M → Ω) : ℝ := ∑ u : Fin M, β ^ t * X s z u
  let Z_sub (p : (Fin M → Ω) × (Fin L → Bool)) (j : Fin (L + 1)) := rounded β α (X_sum p.1) j.val
  let d_sub (p : (Fin M → Ω) × (Fin L → Bool)) (j : Fin (L + 1)) :=
    roundingDifference univ β α (X s p.1) (t + j.val)
  have hπL_pos : ∀ r, 0 < πL r := bernoulliProductMass_pos hp₀ hp₀1 L
  have hπL_sum : ∑ r : Fin L → Bool, πL r = 1 := sum_bernoulliProductMass p₀ L
  have hQ_PH : ∀ z ∈ P_H, 0 ≤ Q z := fun z hz => prodMass_nonneg F_macro q_macro hq (mem_filter.mp hz).1
  have hQ_aug : ∀ p ∈ P_H_aug, 0 ≤ Q_aug p := fun p hp =>
    mul_nonneg (hQ_PH p.1 (mem_product.mp hp).1) (hπL_pos p.2).le
  let mH := ∑ z ∈ P_H, Q z
  have hmH_nonneg : 0 ≤ mH := sum_nonneg hQ_PH
  by_cases hmH : mH = 0
  · have hzero : ∀ z ∈ P_H, Q z = 0 := fun z hz =>
      le_antisymm ((single_le_sum hQ_PH hz).trans_eq hmH) (hQ_PH z hz)
    have hzero_aug : ∀ p ∈ P_H_aug, Q_aug p = 0 := fun p hp => by
      dsimp only [Q_aug]; rw [hzero p.1 (mem_product.mp hp).1, zero_mul]
    have hlhs0 : (∑ w ∈ (P_H_aug.image W_sub).filter (fun w => wordTrueFrac w ≤ d₀),
        entropy (P_H_aug.filter (fun p => W_sub p = w)) Q_aug Y_sub) = 0 := by
      refine sum_eq_zero fun w _ => ?_
      have hle := entropy_le_log_card (P_H_aug.filter (fun p => W_sub p = w)) Q_aug Y_sub
        ((P_H_aug.filter (fun p => W_sub p = w)).image Y_sub) (fun p hp => mem_image_of_mem _ hp)
        (fun p hp => hQ_aug p (mem_filter.mp hp).1)
      have hsum0 : ∑ p ∈ P_H_aug.filter (fun p => W_sub p = w), Q_aug p = 0 :=
        sum_eq_zero fun p hp => hzero_aug p (mem_filter.mp hp).1
      rw [hsum0, zero_mul] at hle
      exact le_antisymm hle (entropy_nonneg _ _ _ fun p hp => hQ_aug p (mem_filter.mp hp).1)
    rw [hlhs0]
    have ht1 : ∑ z ∈ P_H, Q z * ∑ j ∈ range (L + 1), |(roundingDifference univ β α (X s z) (t + j) : ℝ)| = 0 :=
      sum_eq_zero fun z hz => by rw [hzero z hz, zero_mul]
    have ht3 : ∑ z ∈ P_H, Q z * ∑ r_sub : Fin L → Bool, πL r_sub *
        orbitCost β G (W_sub (z, r_sub)) (X_sum z) = 0 :=
      sum_eq_zero fun z hz => by rw [hzero z hz, zero_mul]
    have ht4 : ∑ z ∈ P_H, Q z * ∑ r_sub : Fin L → Bool, πL r_sub *
        (if wordTrueFrac (W_sub (z, r_sub)) ≤ d₀ then normalWindowCost β G (W_sub (z, r_sub)) else 0) = 0 :=
      sum_eq_zero fun z hz => by rw [hzero z hz, zero_mul]
    change 0 ≤ ν * (∑ z ∈ P_H, Q z * ∑ j ∈ range (L + 1), |(roundingDifference univ β α (X s z) (t + j) : ℝ)|) +
      mH * _ + _ + _
    rw [ht1, hmH, ht3, ht4]; norm_num
  · have hmH_pos : 0 < mH := lt_of_le_of_ne hmH_nonneg (Ne.symm hmH)
    have hPH_ne : P_H.Nonempty := by
      by_contra hempty
      have h0 : P_H = ∅ := not_nonempty_iff_eq_empty.mp hempty
      exact hmH (by simp [mH, h0])
    obtain ⟨z₀, hz₀⟩ := hPH_ne
    let Y_t0 : ℤ := ∑ u : Fin M, rounded β α (X s z₀ u) t
    have hYt_const (z : Fin M → Ω) (hz : z ∈ P_H) :
        (∑ u : Fin M, rounded β α (X s z u) t) = Y_t0 := by
      refine sum_congr rfl fun u _ => ?_
      have hzu : z u ∈ F_macro := Fintype.mem_piFinset.mp (mem_filter.mp hz).1 u
      have hz₀u : z₀ u ∈ F_macro := Fintype.mem_piFinset.mp (mem_filter.mp hz₀).1 u
      have h0 : rounded β α (X s z u) 0 = rounded β α (X s z₀ u) 0 :=
        rounded_shiftedStart_zero_eq ha hab hc hα (hx (z u) hzu) (hx (z₀ u) hz₀u)
      have herr (k : ℕ) (hk : k < t) :
          error a b (rounded β α (X s z u)) k = error a b (rounded β α (X s z₀ u)) k := by
        have h1 := error_shiftedStart (s := s u) (m := m) (j := k) ha hab hc hα (hx (z u) hzu) (by omega)
        have h2 := error_shiftedStart (s := s u) (m := m) (j := k) ha hab hc hα (hx (z₀ u) hz₀u) (by omega)
        have hhv := (mem_filter.mp hz).2.trans (mem_filter.mp hz₀).2.symm
        have hev := congrFun (congrFun hhv u) ⟨k, hk⟩
        dsimp only [subHist, shiftedDigit, e', β, X, shiftedCopies] at hev h1 h2 ⊢
        rw [h1, h2]
        exact hev
      exact intOrbit_eq_of_errors ha h0 herr t le_rfl
    have hZ_eq (p : (Fin M → Ω) × (Fin L → Bool)) (j : Fin (L + 1)) :
        Z_sub p j = rounded β α (∑ u : Fin M, X s p.1 u) (t + j.val) := by
      dsimp only [Z_sub, X_sum, rounded]
      congr 2
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [pow_add]; ring
    have hYZd (p : (Fin M → Ω) × (Fin L → Bool)) (j : Fin (L + 1)) :
        Y_sub p j = Z_sub p j - d_sub p j := by
      rw [hZ_eq]
      dsimp only [Y_sub, d_sub, roundingDifference]
      omega
    have hnormal_w (w : Fin L → Bool) (_ : w ∈ (P_H_aug.image W_sub).filter (fun w => wordTrueFrac w ≤ d₀)) :
        let E_w := P_H_aug.filter (fun p => W_sub p = w)
        entropy E_w Q_aug Y_sub ≤
          entropy E_w Q_aug d_sub +
          (∑ p ∈ E_w, Q_aug p * orbitCost β G w (X_sum p.1)) +
          (∑ p ∈ E_w, Q_aug p) *
            ((L_lip : ℝ) / (β - 1) + normalWindowCost β G w + Real.log 3 + Real.log ((L : ℝ) + 2)) := by
      dsimp only
      let E_w := P_H_aug.filter (fun p => W_sub p = w)
      have hQE : ∀ p ∈ E_w, 0 ≤ Q_aug p := fun p hp => hQ_aug p (mem_filter.mp hp).1
      have hdet : entropy E_w Q_aug Y_sub ≤ entropy E_w Q_aug (fun p => (d_sub p, Z_sub p)) :=
        entropy_le_of_determines E_w Q_aug Y_sub (fun p => (d_sub p, Z_sub p)) hQE
          fun p₁ _ p₂ _ he => by
            funext j
            rw [hYZd p₁ j, hYZd p₂ j, congrFun (Prod.mk.inj he).2 j, congrFun (Prod.mk.inj he).1 j]
      rw [entropy_joint E_w Q_aug Z_sub d_sub hQE] at hdet
      have hdrop : condEntropy E_w Q_aug Z_sub d_sub ≤
          condEntropy E_w Q_aug Z_sub (fun p => d_sub p ⟨0, Nat.zero_lt_succ L⟩) :=
        condEntropy_comp_le E_w Q_aug Z_sub d_sub (fun f => f ⟨0, Nat.zero_lt_succ L⟩) hQE
      have hcell :
          condEntropy E_w Q_aug Z_sub (fun p => d_sub p ⟨0, Nat.zero_lt_succ L⟩) ≤
            (∑ p ∈ E_w, Q_aug p * orbitCost β G w (X_sum p.1)) +
            (∑ p ∈ E_w, Q_aug p) *
              ((L_lip : ℝ) / (β - 1) + normalWindowCost β G w + Real.log 3 + Real.log ((L : ℝ) + 2)) := by
        have hfib := condEntropy_le_of_normalized_fibers E_w Q_aug Z_sub
          (fun p => d_sub p ⟨0, Nat.zero_lt_succ L⟩) (fun p => orbitCost β G w (X_sum p.1))
          (∅ : Finset ℕ) (fun _ _ => (0 : ℤ)) (fun _ _ => (0 : ℤ))
          ((L_lip : ℝ) / (β - 1) + normalWindowCost β G w + Real.log 3 + Real.log ((L : ℝ) + 2))
          hQE (fun d0 _ q hqE hqE₁ => by
            rw [sum_empty, add_zero]
            let v_lo : ℝ := ((Y_t0 + d0 : ℤ) : ℝ) - α
            have hspan (p : (Fin M → Ω) × (Fin L → Bool))
                (hp : p ∈ E_w.filter (fun p => d_sub p ⟨0, Nat.zero_lt_succ L⟩ = d0)) :
                v_lo ≤ X_sum p.1 ∧ X_sum p.1 ≤ v_lo + 1 := by
              have hpH : p.1 ∈ P_H := (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
              have hd0 : d_sub p ⟨0, Nat.zero_lt_succ L⟩ = d0 := (mem_filter.mp hp).2
              have hZ0 : ⌊X_sum p.1 + α⌋ = Y_t0 + d0 := by
                have h1 := hYZd p ⟨0, Nat.zero_lt_succ L⟩
                have h2 : Y_sub p ⟨0, Nat.zero_lt_succ L⟩ = Y_t0 := by
                  simpa only [Y_sub, add_zero] using hYt_const p.1 hpH
                have h3 : Z_sub p ⟨0, Nat.zero_lt_succ L⟩ = ⌊X_sum p.1 + α⌋ := by
                  simp [Z_sub, rounded]
                omega
              have hlo := Int.floor_le (X_sum p.1 + α)
              have hhi := Int.lt_floor_add_one (X_sum p.1 + α)
              rw [hZ0] at hlo hhi
              exact ⟨by dsimp only [v_lo]; linarith, by dsimp only [v_lo]; linarith⟩
            have hfilt_eq : @Finset.filter _ (fun p => d_sub p ⟨0, Nat.zero_lt_succ L⟩ = d0)
                (Classical.decPred _) E_w = E_w.filter (fun p => d_sub p ⟨0, Nat.zero_lt_succ L⟩ = d0) := by
              ext p; simp only [mem_filter]
            rw [hfilt_eq] at hqE hqE₁ ⊢
            have hc := rounded_orbit_entropy_le_of_normalWindowCost hβ hG hL w v_lo α
              (E_w.filter (fun p => d_sub p ⟨0, Nat.zero_lt_succ L⟩ = d0)) q (fun p => X_sum p.1)
              hqE hqE₁ hspan
            change entropy _ q Z_sub ≤ _ at hc
            linarith)
        rw [sum_empty, add_zero] at hfib
        exact hfib
      linarith
    have hsum_w := sum_le_sum hnormal_w
    simp only [sum_add_distrib] at hsum_w
    have hd_bound :
        (∑ w ∈ (P_H_aug.image W_sub).filter (fun w => wordTrueFrac w ≤ d₀),
            entropy (P_H_aug.filter (fun p => W_sub p = w)) Q_aug d_sub) ≤
          ν * (∑ z ∈ P_H, Q z * ∑ j ∈ range (L + 1), |(roundingDifference univ β α (X s z) (t + j) : ℝ)|) +
          mH * (4 * ((L : ℝ) + 1) * Real.exp (-ν)) := by
      have h1 : (∑ w ∈ (P_H_aug.image W_sub).filter (fun w => wordTrueFrac w ≤ d₀),
            entropy (P_H_aug.filter (fun p => W_sub p = w)) Q_aug d_sub) ≤
          entropy P_H_aug Q_aug d_sub := by
        calc
          _ ≤ ∑ w ∈ P_H_aug.image W_sub, entropy (P_H_aug.filter (fun p => W_sub p = w)) Q_aug d_sub :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w _ _ =>
              entropy_nonneg _ Q_aug d_sub fun p hp => hQ_aug p (mem_filter.mp hp).1
          _ = condEntropy P_H_aug Q_aug d_sub W_sub := by
            unfold condEntropy
            refine sum_congr (by ext w; simp only [mem_image]) fun w _ => ?_
            congr 1; ext p; simp only [mem_filter]
          _ ≤ entropy P_H_aug Q_aug d_sub := condEntropy_le_entropy P_H_aug Q_aug d_sub W_sub hQ_aug
      let q_norm (p : (Fin M → Ω) × (Fin L → Bool)) := Q_aug p / mH
      have hq_norm_nonneg : ∀ p ∈ P_H_aug, 0 ≤ q_norm p := fun p hp => div_nonneg (hQ_aug p hp) hmH_pos.le
      have hq_norm_sum : ∑ p ∈ P_H_aug, q_norm p = 1 := by
        dsimp only [q_norm]
        rw [← sum_div]
        have htot : ∑ p ∈ P_H_aug, Q_aug p = mH := by
          dsimp only [P_H_aug, Q_aug, mH]
          rw [sum_product, ← sum_mul_sum, hπL_sum, mul_one]
        rw [htot, div_self hmH]
      have hcode := entropy_integer_word_le P_H_aug q_norm d_sub hq_norm_nonneg hq_norm_sum hν
      simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hcode
      have hmul := mul_le_mul_of_nonneg_left hcode hmH_pos.le
      have hscale : (fun p => mH * q_norm p) = Q_aug := funext fun p => mul_div_cancel₀ _ hmH
      rw [← entropy_scale P_H_aug q_norm d_sub mH, hscale, mul_add] at hmul
      have hsum_d :
          mH * (ν * ∑ p ∈ P_H_aug, q_norm p * ∑ j : Fin (L + 1), |(d_sub p j : ℝ)|) =
            ν * (∑ z ∈ P_H, Q z * ∑ j ∈ range (L + 1), |(roundingDifference univ β α (X s z) (t + j) : ℝ)|) := by
        rw [mul_left_comm, mul_sum]
        congr 1
        dsimp only [P_H_aug]
        rw [sum_product]
        refine sum_congr rfl fun z _ => ?_
        have hinner : (∑ r_sub : Fin L → Bool, mH * (q_norm (z, r_sub) *
            ∑ j : Fin (L + 1), |(d_sub (z, r_sub) j : ℝ)|)) =
            Q z * ∑ j : Fin (L + 1), |(roundingDifference univ β α (X s z) (t + j.val) : ℝ)| := by
          have hterm (r_sub : Fin L → Bool) :
              mH * (q_norm (z, r_sub) * ∑ j : Fin (L + 1), |(d_sub (z, r_sub) j : ℝ)|) =
                πL r_sub * (Q z * ∑ j : Fin (L + 1), |(roundingDifference univ β α (X s z) (t + j.val) : ℝ)|) := by
            dsimp only [q_norm, Q_aug, d_sub]
            rw [← mul_assoc, mul_div_cancel₀ _ hmH]; ring
          rw [sum_congr rfl fun r_sub _ => hterm r_sub, ← sum_mul, hπL_sum, one_mul]
        rw [hinner]
        congr 1
        exact Fin.sum_univ_eq_sum_range (fun j => |(roundingDifference univ β α (X s z) (t + j) : ℝ)|) (L + 1)
      rw [hsum_d] at hmul
      linarith
    have horb_bound :
        (∑ w ∈ (P_H_aug.image W_sub).filter (fun w => wordTrueFrac w ≤ d₀),
            ∑ p ∈ P_H_aug.filter (fun p => W_sub p = w), Q_aug p * orbitCost β G w (X_sum p.1)) ≤
          ∑ z ∈ P_H, Q z * ∑ r_sub : Fin L → Bool, πL r_sub *
            orbitCost β G (W_sub (z, r_sub)) (X_sum z) := by
      calc
        ∑ w ∈ (P_H_aug.image W_sub).filter (fun w => wordTrueFrac w ≤ d₀),
            ∑ p ∈ P_H_aug.filter (fun p => W_sub p = w), Q_aug p * orbitCost β G w (X_sum p.1)
            = ∑ w ∈ (P_H_aug.image W_sub).filter (fun w => wordTrueFrac w ≤ d₀),
                ∑ p ∈ P_H_aug.filter (fun p => W_sub p = w), Q_aug p * orbitCost β G (W_sub p) (X_sum p.1) :=
          sum_congr rfl fun w _ => sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
        _ ≤ ∑ w ∈ P_H_aug.image W_sub,
              ∑ p ∈ P_H_aug.filter (fun p => W_sub p = w), Q_aug p * orbitCost β G (W_sub p) (X_sum p.1) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w _ _ =>
            sum_nonneg fun p hp => mul_nonneg (hQ_aug p (mem_filter.mp hp).1) (orbitCost_nonneg hG _ _)
        _ = ∑ p ∈ P_H_aug, Q_aug p * orbitCost β G (W_sub p) (X_sum p.1) :=
          sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem W_sub hp) _
        _ = ∑ z ∈ P_H, Q z * ∑ r_sub : Fin L → Bool, πL r_sub *
              orbitCost β G (W_sub (z, r_sub)) (X_sum z) := by
          dsimp only [P_H_aug, Q_aug]
          rw [sum_product]
          refine sum_congr rfl fun z _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun r_sub _ => by ring
    have hoverhead :
        (∑ w ∈ (P_H_aug.image W_sub).filter (fun w => wordTrueFrac w ≤ d₀),
            (∑ p ∈ P_H_aug.filter (fun p => W_sub p = w), Q_aug p) *
              ((L_lip : ℝ) / (β - 1) + normalWindowCost β G w + Real.log 3 + Real.log ((L : ℝ) + 2))) ≤
          mH * ((L_lip : ℝ) / (β - 1) + Real.log 3 + Real.log ((L : ℝ) + 2)) +
          ∑ z ∈ P_H, Q z * ∑ r_sub : Fin L → Bool, πL r_sub *
            (if wordTrueFrac (W_sub (z, r_sub)) ≤ d₀ then normalWindowCost β G (W_sub (z, r_sub)) else 0) := by
      have hsplit (w : Fin L → Bool) :
          (∑ p ∈ P_H_aug.filter (fun p => W_sub p = w), Q_aug p) *
            ((L_lip : ℝ) / (β - 1) + normalWindowCost β G w + Real.log 3 + Real.log ((L : ℝ) + 2)) =
          (∑ p ∈ P_H_aug.filter (fun p => W_sub p = w), Q_aug p) *
            ((L_lip : ℝ) / (β - 1) + Real.log 3 + Real.log ((L : ℝ) + 2)) +
          ∑ p ∈ P_H_aug.filter (fun p => W_sub p = w), Q_aug p * normalWindowCost β G w := by
        have hre : (L_lip : ℝ) / (β - 1) + normalWindowCost β G w + Real.log 3 + Real.log ((L : ℝ) + 2) =
            ((L_lip : ℝ) / (β - 1) + Real.log 3 + Real.log ((L : ℝ) + 2)) + normalWindowCost β G w := by ring
        rw [hre, mul_add]
        congr 1
        rw [sum_mul]
      simp_rw [hsplit]
      rw [sum_add_distrib, ← sum_mul]
      have hmass_le : (∑ w ∈ (P_H_aug.image W_sub).filter (fun w => wordTrueFrac w ≤ d₀),
          ∑ p ∈ P_H_aug.filter (fun p => W_sub p = w), Q_aug p) ≤ mH := by
        calc
          _ ≤ ∑ w ∈ P_H_aug.image W_sub, ∑ p ∈ P_H_aug.filter (fun p => W_sub p = w), Q_aug p :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w _ _ =>
              sum_nonneg fun p hp => hQ_aug p (mem_filter.mp hp).1
          _ = ∑ p ∈ P_H_aug, Q_aug p :=
            sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem W_sub hp) _
          _ = mH := by dsimp only [P_H_aug, Q_aug, mH]; rw [sum_product, ← sum_mul_sum, hπL_sum, mul_one]
      have hc_nonneg : 0 ≤ (L_lip : ℝ) / (β - 1) + Real.log 3 + Real.log ((L : ℝ) + 2) := by
        have h1 : 0 ≤ (L_lip : ℝ) / (β - 1) := div_nonneg L_lip.coe_nonneg (sub_pos.mpr hβ).le
        have h2 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
        have h3 : 0 ≤ Real.log ((L : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) L])
        linarith
      have hpart1 := mul_le_mul_of_nonneg_right hmass_le hc_nonneg
      have hpart2 :
          (∑ w ∈ (P_H_aug.image W_sub).filter (fun w => wordTrueFrac w ≤ d₀),
              ∑ p ∈ P_H_aug.filter (fun p => W_sub p = w), Q_aug p * normalWindowCost β G w) =
          ∑ z ∈ P_H, Q z * ∑ r_sub : Fin L → Bool, πL r_sub *
            (if wordTrueFrac (W_sub (z, r_sub)) ≤ d₀ then normalWindowCost β G (W_sub (z, r_sub)) else 0) := by
        calc
          ∑ w ∈ (P_H_aug.image W_sub).filter (fun w => wordTrueFrac w ≤ d₀),
              ∑ p ∈ P_H_aug.filter (fun p => W_sub p = w), Q_aug p * normalWindowCost β G w
              = ∑ w ∈ P_H_aug.image W_sub,
                  ∑ p ∈ P_H_aug.filter (fun p => W_sub p = w),
                    Q_aug p * (if wordTrueFrac (W_sub p) ≤ d₀ then normalWindowCost β G (W_sub p) else 0) := by
            rw [← sum_filter_add_sum_filter_not (P_H_aug.image W_sub) (fun w => wordTrueFrac w ≤ d₀)]
            have hzero_bad :
                (∑ w ∈ (P_H_aug.image W_sub).filter (fun w => ¬ wordTrueFrac w ≤ d₀),
                  ∑ p ∈ P_H_aug.filter (fun p => W_sub p = w),
                    Q_aug p * (if wordTrueFrac (W_sub p) ≤ d₀ then normalWindowCost β G (W_sub p) else 0)) = 0 :=
              sum_eq_zero fun w hw => sum_eq_zero fun p hp => by
                rw [(mem_filter.mp hp).2, if_neg (mem_filter.mp hw).2, mul_zero]
            rw [hzero_bad, add_zero]
            refine sum_congr rfl fun w hw => sum_congr rfl fun p hp => ?_
            rw [(mem_filter.mp hp).2, if_pos (mem_filter.mp hw).2]
          _ = ∑ p ∈ P_H_aug, Q_aug p * (if wordTrueFrac (W_sub p) ≤ d₀ then normalWindowCost β G (W_sub p) else 0) :=
            sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem W_sub hp) _
          _ = _ := by
            dsimp only [P_H_aug, Q_aug]
            rw [sum_product]
            refine sum_congr rfl fun z _ => ?_
            rw [mul_sum]
            exact sum_congr rfl fun r_sub _ => by ring
      linarith
    linarith

/-- **Full Term 2 bound on a macro-window `[a₀, a₀ + m)`**, summed over subwindow past `hv`,
summed over complete subwindows `t ∈ offsetWindowStarts m L r`, averaged over offset `r ∈ range L`,
and averaged over independent shifts `s ∈ shiftConfigurations ell M`. -/
theorem macro_offsetAvg_term2_le {Ω : Type*} {a b a₀ n m ell M R₀ L : ℕ}
    (ha : 0 < a) (hab : a < b) (hc : a.Coprime b)
    (ham : a₀ + m ≤ n) (hL : 0 < L)
    {G : Bool → ℝ → ℝ} (hG : ∀ b', Potential (G b'))
    {L_lip K_lip : ℝ≥0} (hL_lip : ∀ b', LipschitzWith L_lip (G b'))
    (hK_lip : ∀ b', LipschitzWith K_lip (deriv (G b')))
    {G_max : ℝ} (hGmax : 0 ≤ G_max) (hG_le : ∀ b' u, G b' u ≤ G_max)
    {d₀ p₀ α η ν : ℝ} (hp₀ : 0 < p₀) (hp₀1 : p₀ < 1)
    (hα : α ∈ alphaInterval) (hη : 0 < η) (hη₁ : η ≤ 1 / 3)
    (hgap : η < (1 - ((b : ℝ) / a)⁻¹) / 3) (hν : 1 ≤ ν)
    {y_a0 : ℤ} (F_macro : Finset Ω) (q_macro x : Ω → ℝ) (env : Ω → Fin n → Bool)
    (hq : ∀ w ∈ F_macro, 0 ≤ q_macro w) (hq₁ : ∑ w ∈ F_macro, q_macro w = 1)
    (hx : ∀ w ∈ F_macro, rounded ((b : ℝ) / a) α (((b : ℝ) / a) ^ a₀ * x w) 0 = y_a0) :
    let β := (b : ℝ) / a
    let C_ext := ((2 / 3 : ℝ) * (a + b) / ((b : ℝ) - a)) + (2 / 3 : ℝ) / (1 - β⁻¹)
    let C_res := (2 / 3 : ℝ) * (a + b) / ((b : ℝ) - a)
    let y (w : Ω) := rounded β α (x w)
    let x' (w : Ω) := β ^ a₀ * x w
    let e' (w : Ω) := error a b (rounded β α (x' w))
    let P := Fintype.piFinset (fun _ : Fin M => F_macro)
    let Q := productMass (fun _ : Fin M => q_macro)
    let X := shiftedCopies ha hab hc hα y_a0 m x' (M := M)
    let k_bar := ∑ w ∈ F_macro, q_macro w * (eventCount a b (y w) a₀ m : ℝ)
    meanShifts ell M (fun s =>
      (∑ r ∈ range L, ∑ t ∈ offsetWindowStarts m L r,
        let subHist (z : Fin M → Ω) (u : Fin M) (j : Fin t) := shiftedDigit (s u) (e' (z u)) j.val
        let W_sub (p : (Fin M → Ω) × (Fin L → Bool)) := subwindowAggWord a b a₀ R₀ t s y env p.1 p.2
        let Y_sub (p : (Fin M → Ω) × (Fin L → Bool)) (j : Fin (L + 1)) :=
          ∑ u : Fin M, rounded β α (X s p.1 u) (t + j.val)
        ∑ hv ∈ P.image subHist,
          let P_H := P.filter (fun z => subHist z = hv)
          let P_H_aug := P_H ×ˢ (univ : Finset (Fin L → Bool))
          let Q_aug (p : (Fin M → Ω) × (Fin L → Bool)) := Q p.1 * bernoulliProductMass p₀ L p.2
          ∑ w ∈ (P_H_aug.image W_sub).filter (fun w => wordTrueFrac w ≤ d₀),
            entropy (P_H_aug.filter (fun p => W_sub p = w)) Q_aug Y_sub) / (L : ℝ)) ≤
      (M : ℝ) * (∑ w ∈ F_macro, q_macro w *
        orbitCost β G (fun j : Fin m => env w ⟨a₀ + j.val, by omega⟩) (x' w)) +
      (M : ℝ) * ((L_lip : ℝ) * ((2 / 3 : ℝ) / (1 - β⁻¹))) +
      2 * ν * ((M : ℝ) * ∑ w ∈ F_macro, q_macro w * (boundaryCount β α η (x' w) m : ℝ)) +
      ((K_lip : ℝ) + 16 * ν / η) *
        ((M : ℝ) * ((M : ℝ) - 1) / 2 * (C_ext ^ 2 * (k_bar + 1) ^ 2 / ((ell : ℝ) + 1))) +
      2 * G_max * ((M : ℝ) * ((M : ℝ) - 1) / 2 * (((R₀ : ℝ) * k_bar) ^ 2 / ((ell : ℝ) + 1))) +
      (K_lip : ℝ) * (β⁻¹ ^ R₀ + (R₀ : ℝ) / (L : ℝ)) * C_res * ((M : ℝ) * (k_bar + 1)) +
      8 * (m : ℝ) * Real.exp (-ν) +
      ((m : ℝ) / (L : ℝ)) * ((L_lip : ℝ) / (β - 1) + Real.log 3 + Real.log ((L : ℝ) + 2)) +
      meanShifts ell M (fun s => ∑ z ∈ P, Q z * ∑ r_full : Fin m → Bool, bernoulliProductMass p₀ m r_full *
        ((∑ r ∈ range L, ∑ t ∈ offsetWindowStarts m L r,
          let w_sub := subwindowAggWord a b a₀ R₀ t s y env z (sliceWordTotal t L r_full)
          if wordTrueFrac w_sub ≤ d₀ then normalWindowCost β G w_sub else 0) / (L : ℝ))) := by
  dsimp only
  let β := (b : ℝ) / a
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hβ : 1 < β := (one_lt_div haR).mpr (by exact_mod_cast hab)
  have hLposR : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  let C_ext := ((2 / 3 : ℝ) * (a + b) / ((b : ℝ) - a)) + (2 / 3 : ℝ) / (1 - β⁻¹)
  let C_res := (2 / 3 : ℝ) * (a + b) / ((b : ℝ) - a)
  let y (w : Ω) := rounded β α (x w)
  let x' (w : Ω) := β ^ a₀ * x w
  let e' (w : Ω) := error a b (rounded β α (x' w))
  let P := Fintype.piFinset (fun _ : Fin M => F_macro)
  let Q := productMass (fun _ : Fin M => q_macro)
  let X := shiftedCopies ha hab hc hα y_a0 m x' (M := M)
  let k_bar := ∑ w ∈ F_macro, q_macro w * (eventCount a b (y w) a₀ m : ℝ)
  have hQ (z : Fin M → Ω) (hz : z ∈ P) : 0 ≤ Q z := prodMass_nonneg F_macro q_macro hq hz
  have hQ₁ : ∑ z ∈ P, Q z = 1 := by
    rw [sum_prodMass, hq₁, one_pow]
  have hπL_pos := bernoulliProductMass_pos hp₀ hp₀1 L
  have hπL_sum := sum_bernoulliProductMass p₀ L
  have hrebase_y (w : Ω) (k : ℕ) : rounded β α (x' w) k = y w (a₀ + k) := by
    change ⌊β ^ k * (β ^ a₀ * x w) + α⌋ = ⌊β ^ (a₀ + k) * x w + α⌋
    rw [pow_add]; congr 2; ring
  have hrebase_e (w : Ω) (k : ℕ) : error a b (rounded β α (x' w)) k = error a b (y w) (a₀ + k) := by
    unfold error; rw [hrebase_y, hrebase_y, Nat.add_assoc]
  have hrebase_ev (w : Ω) : eventCount a b (rounded β α (x' w)) 0 m = eventCount a b (y w) a₀ m := by
    unfold eventCount; simp only [Nat.zero_add, hrebase_e]
  have hsum_copies (f : Ω → ℝ) :
      (∑ z ∈ P, Q z * ∑ u : Fin M, f (z u)) = (M : ℝ) * ∑ w ∈ F_macro, q_macro w * f w :=
    sum_prodMass_mul_sum_coord F_macro q_macro hq₁ f
  let V_res (s : Fin M → ℕ) := ∑ z ∈ P, Q z * residualInteraction univ β α (X s z) m
  let V_conf (s : Fin M → ℕ) := ∑ z ∈ P, Q z * ∑ q ∈ range m,
    pairInteraction univ (fun u : Fin M =>
      if isMacroUseCand a b a₀ m R₀ s (fun u' => y (z u')) u q then (1 : ℝ) else 0)
  let P_norm (s : Fin M → ℕ) := ∑ z ∈ P, Q z * ∑ r_full : Fin m → Bool, bernoulliProductMass p₀ m r_full *
    ((∑ r ∈ range L, ∑ t ∈ offsetWindowStarts m L r,
      let w_sub := subwindowAggWord a b a₀ R₀ t s y env z (sliceWordTotal t L r_full)
      if wordTrueFrac w_sub ≤ d₀ then normalWindowCost β G w_sub else 0) / (L : ℝ))
  have hfixed (s : Fin M → ℕ) (_ : s ∈ shiftConfigurations ell M) :
      ((∑ r ∈ range L, ∑ t ∈ offsetWindowStarts m L r,
        let subHist (z : Fin M → Ω) (u : Fin M) (j : Fin t) := shiftedDigit (s u) (e' (z u)) j.val
        let W_sub (p : (Fin M → Ω) × (Fin L → Bool)) := subwindowAggWord a b a₀ R₀ t s y env p.1 p.2
        let Y_sub (p : (Fin M → Ω) × (Fin L → Bool)) (j : Fin (L + 1)) :=
          ∑ u : Fin M, rounded β α (X s p.1 u) (t + j.val)
        ∑ hv ∈ P.image subHist,
          let P_H := P.filter (fun z => subHist z = hv)
          let P_H_aug := P_H ×ˢ (univ : Finset (Fin L → Bool))
          let Q_aug (p : (Fin M → Ω) × (Fin L → Bool)) := Q p.1 * bernoulliProductMass p₀ L p.2
          ∑ w ∈ (P_H_aug.image W_sub).filter (fun w => wordTrueFrac w ≤ d₀),
            entropy (P_H_aug.filter (fun p => W_sub p = w)) Q_aug Y_sub) / (L : ℝ)) ≤
      (M : ℝ) * (∑ w ∈ F_macro, q_macro w *
        orbitCost β G (fun j : Fin m => env w ⟨a₀ + j.val, by omega⟩) (x' w)) +
      (M : ℝ) * ((L_lip : ℝ) * ((2 / 3 : ℝ) / (1 - β⁻¹))) +
      2 * ν * ((M : ℝ) * ∑ w ∈ F_macro, q_macro w * (boundaryCount β α η (x' w) m : ℝ)) +
      ((K_lip : ℝ) + 16 * ν / η) * V_res s +
      2 * G_max * V_conf s +
      (K_lip : ℝ) * (β⁻¹ ^ R₀ + (R₀ : ℝ) / (L : ℝ)) * C_res * ((M : ℝ) * (k_bar + 1)) +
      8 * (m : ℝ) * Real.exp (-ν) +
      ((m : ℝ) / (L : ℝ)) * ((L_lip : ℝ) / (β - 1) + Real.log 3 + Real.log ((L : ℝ) + 2)) +
      P_norm s := by
    have hsub (r : ℕ) (t : ℕ) (ht : t ∈ offsetWindowStarts m L r) :
        let subHist (z : Fin M → Ω) (u : Fin M) (j : Fin t) := shiftedDigit (s u) (e' (z u)) j.val
        let W_sub (p : (Fin M → Ω) × (Fin L → Bool)) := subwindowAggWord a b a₀ R₀ t s y env p.1 p.2
        let Y_sub (p : (Fin M → Ω) × (Fin L → Bool)) (j : Fin (L + 1)) :=
          ∑ u : Fin M, rounded β α (X s p.1 u) (t + j.val)
        (∑ hv ∈ P.image subHist,
          let P_H := P.filter (fun z => subHist z = hv)
          let P_H_aug := P_H ×ˢ (univ : Finset (Fin L → Bool))
          let Q_aug (p : (Fin M → Ω) × (Fin L → Bool)) := Q p.1 * bernoulliProductMass p₀ L p.2
          ∑ w ∈ (P_H_aug.image W_sub).filter (fun w => wordTrueFrac w ≤ d₀),
            entropy (P_H_aug.filter (fun p => W_sub p = w)) Q_aug Y_sub) ≤
        ν * (∑ z ∈ P, Q z * ∑ j ∈ range (L + 1),
          |(roundingDifference univ β α (X s z) (t + j) : ℝ)|) +
        (4 * ((L : ℝ) + 1) * Real.exp (-ν) + (L_lip : ℝ) / (β - 1) +
          Real.log 3 + Real.log ((L : ℝ) + 2)) +
        (∑ z ∈ P, Q z * ∑ r_sub : Fin L → Bool, bernoulliProductMass p₀ L r_sub *
          orbitCost β G (subwindowAggWord a b a₀ R₀ t s y env z r_sub) (β ^ t * ∑ u : Fin M, X s z u)) +
        (∑ z ∈ P, Q z * ∑ r_full : Fin m → Bool, bernoulliProductMass p₀ m r_full *
          (if wordTrueFrac (subwindowAggWord a b a₀ R₀ t s y env z (sliceWordTotal t L r_full)) ≤ d₀
           then normalWindowCost β G (subwindowAggWord a b a₀ R₀ t s y env z (sliceWordTotal t L r_full))
           else 0)) := by
      dsimp only
      have htL := offsetWindowStarts_subset t ht
      have hfib := sum_le_sum fun hv (_ : hv ∈ P.image (fun z u (j : Fin t) => shiftedDigit (s u) (e' (z u)) j.val)) =>
        subwindow_term2_fiber_le (R₀ := R₀) (d₀ := d₀) ha hab hc htL hG hL_lip hp₀ hp₀1 hν hα F_macro q_macro x env hq hx s hv
      simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at hfib
      have hf1 := sum_fiberwise_of_maps_to (s := P)
        (g := fun z u (j : Fin t) => shiftedDigit (s u) (e' (z u)) j.val)
        (fun z hz => mem_image_of_mem _ hz)
        (fun z => Q z * ∑ j ∈ range (L + 1), |(roundingDifference univ β α (X s z) (t + j) : ℝ)|)
      have hf2 := sum_fiberwise_of_maps_to (s := P)
        (g := fun z u (j : Fin t) => shiftedDigit (s u) (e' (z u)) j.val)
        (fun z hz => mem_image_of_mem _ hz) Q
      have hf3 := sum_fiberwise_of_maps_to (s := P)
        (g := fun z u (j : Fin t) => shiftedDigit (s u) (e' (z u)) j.val)
        (fun z hz => mem_image_of_mem _ hz)
        (fun z => Q z * ∑ r_sub : Fin L → Bool, bernoulliProductMass p₀ L r_sub *
          orbitCost β G (subwindowAggWord a b a₀ R₀ t s y env z r_sub) (β ^ t * ∑ u : Fin M, X s z u))
      have hf4 := sum_fiberwise_of_maps_to (s := P)
        (g := fun z u (j : Fin t) => shiftedDigit (s u) (e' (z u)) j.val)
        (fun z hz => mem_image_of_mem _ hz)
        (fun z => Q z * ∑ r_sub : Fin L → Bool, bernoulliProductMass p₀ L r_sub *
          (if wordTrueFrac (subwindowAggWord a b a₀ R₀ t s y env z r_sub) ≤ d₀
           then normalWindowCost β G (subwindowAggWord a b a₀ R₀ t s y env z r_sub) else 0))
      rw [hf1, hf2, hQ₁, one_mul, hf3, hf4] at hfib
      refine hfib.trans_eq ?_
      congr 1
      refine sum_congr rfl fun z _ => ?_
      congr 1
      symm
      calc
        ∑ r_full : Fin m → Bool, bernoulliProductMass p₀ m r_full *
            (if wordTrueFrac (subwindowAggWord a b a₀ R₀ t s y env z (sliceWordTotal t L r_full)) ≤ d₀
             then normalWindowCost β G (subwindowAggWord a b a₀ R₀ t s y env z (sliceWordTotal t L r_full))
             else 0)
            = ∑ r_full : Fin m → Bool, bernoulliProductMass p₀ m r_full *
                (if wordTrueFrac (subwindowAggWord a b a₀ R₀ t s y env z (sliceWord htL r_full)) ≤ d₀
                 then normalWindowCost β G (subwindowAggWord a b a₀ R₀ t s y env z (sliceWord htL r_full))
                 else 0) :=
          sum_congr rfl fun r_full _ => by rw [sliceWordTotal_eq_sliceWord htL r_full]
        _ = _ := sum_bernoulli_slice_eq htL p₀ (fun r_sub =>
              if wordTrueFrac (subwindowAggWord a b a₀ R₀ t s y env z r_sub) ≤ d₀
              then normalWindowCost β G (subwindowAggWord a b a₀ R₀ t s y env z r_sub) else 0)
    have horb_sub (r : ℕ) (t : ℕ) (ht : t ∈ offsetWindowStarts m L r) :
        (∑ z ∈ P, Q z * ∑ r_sub : Fin L → Bool, bernoulliProductMass p₀ L r_sub *
          orbitCost β G (subwindowAggWord a b a₀ R₀ t s y env z r_sub) (β ^ t * ∑ u : Fin M, X s z u)) ≤
        (∑ z ∈ P, Q z * ∑ u : Fin M, ∑ j ∈ range L,
          if hsu : s u ≤ t + j ∧ a₀ + (t + j - s u) < n then
            G (env (z u) ⟨a₀ + (t + j - s u), hsu.2⟩) (β ^ (a₀ + (t + j - s u)) * x (z u))
          else
            (L_lip : ℝ) * |extendedResidual β α (x' (z u)) ((t + j : ℤ) - s u)|) +
        (K_lip : ℝ) * (∑ z ∈ P, Q z * ∑ j ∈ range L,
          pairInteraction univ (fun u : Fin M => residual β α (X s z u) (t + j))) +
        2 * G_max * (∑ z ∈ P, Q z * ∑ j ∈ range L,
          pairInteraction univ (fun u : Fin M =>
            if isMacroUseCand a b a₀ m R₀ s (fun u' => y (z u')) u (t + j) then (1 : ℝ) else 0)) +
        (K_lip : ℝ) * β⁻¹ ^ R₀ * (∑ z ∈ P, Q z * ∑ u : Fin M, ∑ j ∈ range L,
          if s u ≤ t + j ∧ j + R₀ ≤ L then |residual β α (x' (z u)) (t + j - s u + R₀)| else 0) +
        (K_lip : ℝ) * (∑ z ∈ P, Q z * ∑ u : Fin M, ∑ j ∈ range L,
          if s u ≤ t + j ∧ L < j + R₀ + 1 then |residual β α (x' (z u)) (t + j - s u)| else 0) := by
      have htL := offsetWindowStarts_subset t ht
      have hz_pt (z : Fin M → Ω) (hz : z ∈ P) :
          (∑ r_sub : Fin L → Bool, bernoulliProductMass p₀ L r_sub *
            orbitCost β G (subwindowAggWord a b a₀ R₀ t s y env z r_sub) (∑ u : Fin M, β ^ t * X s z u)) ≤
          (∑ u : Fin M, ∑ j ∈ range L,
            if hsu : s u ≤ t + j ∧ a₀ + (t + j - s u) < n then
              G (env (z u) ⟨a₀ + (t + j - s u), hsu.2⟩) (β ^ (a₀ + (t + j - s u)) * x (z u))
            else
              (L_lip : ℝ) * |extendedResidual β α (x' (z u)) ((t + j : ℤ) - s u)|) +
          (K_lip : ℝ) * (∑ j ∈ range L, pairInteraction univ (fun u : Fin M => residual β α (X s z u) (t + j))) +
          2 * G_max * (∑ j ∈ range L,
            pairInteraction univ (fun u : Fin M =>
              if isMacroUseCand a b a₀ m R₀ s (fun u' => y (z u')) u (t + j) then (1 : ℝ) else 0)) +
          (K_lip : ℝ) * β⁻¹ ^ R₀ * (∑ u : Fin M, ∑ j ∈ range L,
            if s u ≤ t + j ∧ j + R₀ ≤ L then |residual β α (x' (z u)) (t + j - s u + R₀)| else 0) +
          (K_lip : ℝ) * (∑ u : Fin M, ∑ j ∈ range L,
            if s u ≤ t + j ∧ L < j + R₀ + 1 then |residual β α (x' (z u)) (t + j - s u)| else 0) := by
        calc
          _ ≤ ∑ r_sub : Fin L → Bool, bernoulliProductMass p₀ L r_sub * _ :=
            sum_le_sum fun r_sub _ => mul_le_mul_of_nonneg_left
              (subwindow_potential_superposition_le ha hab hc htL ham hG hL_lip hK_lip hGmax hG_le
                hα x env s z (fun u => hx (z u) (Fintype.mem_piFinset.mp hz u)) r_sub)
              (hπL_pos r_sub).le
          _ = _ := by rw [← sum_mul, hπL_sum, one_mul]
      have hsumz := sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hz_pt z hz) (hQ z hz)
      simp only [mul_add, sum_add_distrib, mul_left_comm (Q _), ← mul_sum] at hsumz
      exact hsumz
    have hcard_starts (r : ℕ) : ((offsetWindowStarts m L r).card : ℝ) ≤ (m : ℝ) / (L : ℝ) := by
      have hle : (offsetWindowStarts m L r).card ≤ (m - r) / L :=
        card_image_le.trans_eq (card_range _)
      have hle2 : (m - r) / L ≤ m / L := Nat.div_le_div_right (Nat.sub_le m r)
      have hleR : ((offsetWindowStarts m L r).card : ℝ) ≤ ((m / L : ℕ) : ℝ) := by
        exact_mod_cast hle.trans hle2
      exact hleR.trans (by
        rw [le_div_iff₀ hLposR]
        exact_mod_cast Nat.div_mul_le_self m L)
    have hround_r (r : ℕ) :
        (∑ t ∈ offsetWindowStarts m L r, ∑ z ∈ P, Q z * ∑ j ∈ range (L + 1),
          |(roundingDifference univ β α (X s z) (t + j) : ℝ)|) ≤
        2 * ((M : ℝ) * ∑ w ∈ F_macro, q_macro w * (boundaryCount β α η (x' w) m : ℝ)) +
        (16 / η) * V_res s := by
      rw [sum_comm]
      have hz_bd (z : Fin M → Ω) (hz : z ∈ P) :
          (∑ t ∈ offsetWindowStarts m L r, ∑ j ∈ range (L + 1),
            |(roundingDifference univ β α (X s z) (t + j) : ℝ)|) ≤
          2 * (∑ u : Fin M, (boundaryCount β α η (x' (z u)) m : ℝ)) +
          (16 / η) * residualInteraction univ β α (X s z) m := by
        have h1 := sum_offsetWindowStarts_closed_le m L r
          (fun i => |(roundingDifference univ β α (X s z) i : ℝ)|) (fun _ _ => abs_nonneg _)
        have h2 := sum_abs_roundingDifference_le univ β (X s z) m hα hη hη₁
        rw [Fin.sum_univ_eq_sum_range (fun j => |(roundingDifference univ β α (X s z) j : ℝ)|) (m + 1)] at h2
        have h3 : (∑ u : Fin M, (boundaryCount β α η (X s z u) m : ℝ)) ≤
            ∑ u : Fin M, (boundaryCount β α η (x' (z u)) m : ℝ) :=
          sum_le_sum fun u _ => by
            exact_mod_cast boundaryCount_shiftedStart_le (s := s u) ha hab hc hα
              (hx (z u) (Fintype.mem_piFinset.mp hz u)) hgap
        have h16 : 2 * (8 / η * residualInteraction univ β α (X s z) m) =
            16 / η * residualInteraction univ β α (X s z) m := by ring
        linarith
      calc
        ∑ z ∈ P, ∑ t ∈ offsetWindowStarts m L r, Q z * ∑ j ∈ range (L + 1),
            |(roundingDifference univ β α (X s z) (t + j) : ℝ)|
            = ∑ z ∈ P, Q z * ∑ t ∈ offsetWindowStarts m L r, ∑ j ∈ range (L + 1),
                |(roundingDifference univ β α (X s z) (t + j) : ℝ)| :=
          sum_congr rfl fun z _ => (mul_sum ..).symm
        _ ≤ ∑ z ∈ P, Q z * (2 * (∑ u : Fin M, (boundaryCount β α η (x' (z u)) m : ℝ)) +
              (16 / η) * residualInteraction univ β α (X s z) m) :=
          sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hz_bd z hz) (hQ z hz)
        _ = 2 * ((M : ℝ) * ∑ w ∈ F_macro, q_macro w * (boundaryCount β α η (x' w) m : ℝ)) +
              (16 / η) * V_res s := by
          simp only [mul_add, sum_add_distrib, mul_left_comm (Q _), ← mul_sum, V_res]
          rw [hsum_copies (fun w => (boundaryCount β α η (x' w) m : ℝ))]
    have hpot_r (r : ℕ) :
        (∑ t ∈ offsetWindowStarts m L r, ∑ z ∈ P, Q z * ∑ u : Fin M, ∑ j ∈ range L,
          if hsu : s u ≤ t + j ∧ a₀ + (t + j - s u) < n then
            G (env (z u) ⟨a₀ + (t + j - s u), hsu.2⟩) (β ^ (a₀ + (t + j - s u)) * x (z u))
          else
            (L_lip : ℝ) * |extendedResidual β α (x' (z u)) ((t + j : ℤ) - s u)|) ≤
        (M : ℝ) * (∑ w ∈ F_macro, q_macro w *
          orbitCost β G (fun j : Fin m => env w ⟨a₀ + j.val, by omega⟩) (x' w)) +
        (M : ℝ) * ((L_lip : ℝ) * ((2 / 3 : ℝ) / (1 - β⁻¹))) := by
      rw [sum_comm]
      have hz_bd (z : Fin M → Ω) (_ : z ∈ P) :
          (∑ t ∈ offsetWindowStarts m L r, ∑ u : Fin M, ∑ j ∈ range L,
            if hsu : s u ≤ t + j ∧ a₀ + (t + j - s u) < n then
              G (env (z u) ⟨a₀ + (t + j - s u), hsu.2⟩) (β ^ (a₀ + (t + j - s u)) * x (z u))
            else
              (L_lip : ℝ) * |extendedResidual β α (x' (z u)) ((t + j : ℤ) - s u)|) ≤
          (∑ u : Fin M, orbitCost β G (fun j : Fin m => env (z u) ⟨a₀ + j.val, by omega⟩) (x' (z u))) +
          (M : ℝ) * ((L_lip : ℝ) * ((2 / 3 : ℝ) / (1 - β⁻¹))) := by
        rw [sum_comm]
        have hu_bd (u : Fin M) :
            (∑ t ∈ offsetWindowStarts m L r, ∑ j ∈ range L,
              if hsu : s u ≤ t + j ∧ a₀ + (t + j - s u) < n then
                G (env (z u) ⟨a₀ + (t + j - s u), hsu.2⟩) (β ^ (a₀ + (t + j - s u)) * x (z u))
              else
                (L_lip : ℝ) * |extendedResidual β α (x' (z u)) ((t + j : ℤ) - s u)|) ≤
            orbitCost β G (fun j : Fin m => env (z u) ⟨a₀ + j.val, by omega⟩) (x' (z u)) +
            (L_lip : ℝ) * ((2 / 3 : ℝ) / (1 - β⁻¹)) := by
          have h1 := sum_offsetWindowStarts_inner_le m L r
            (fun i => if hsu : s u ≤ i ∧ a₀ + (i - s u) < n then
                G (env (z u) ⟨a₀ + (i - s u), hsu.2⟩) (β ^ (a₀ + (i - s u)) * x (z u))
              else
                (L_lip : ℝ) * |extendedResidual β α (x' (z u)) ((i : ℤ) - s u)|)
            (fun i _ => by split_ifs; exacts [(hG _).nonneg _, by positivity])
          refine h1.trans ?_
          rw [← sum_filter_add_sum_filter_not (range m) (fun i => s u ≤ i)]
          have hpost : (∑ i ∈ (range m).filter (fun i => s u ≤ i),
              if hsu : s u ≤ i ∧ a₀ + (i - s u) < n then
                G (env (z u) ⟨a₀ + (i - s u), hsu.2⟩) (β ^ (a₀ + (i - s u)) * x (z u))
              else
                (L_lip : ℝ) * |extendedResidual β α (x' (z u)) ((i : ℤ) - s u)|) ≤
              orbitCost β G (fun j : Fin m => env (z u) ⟨a₀ + j.val, by omega⟩) (x' (z u)) := by
            have hsub_post : ((range m).filter (fun i => s u ≤ i)).image (fun i => i - s u) ⊆ range m := by
              intro k hk
              obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
              exact mem_range.mpr (by have := mem_range.mp (mem_filter.mp hi).1; omega)
            have hinj_post : Set.InjOn (fun i => i - s u) (↑((range m).filter (fun i => s u ≤ i)) : Set ℕ) := by
              intro i₁ hi₁ i₂ hi₂ heq
              dsimp only at heq
              have h1 := (mem_filter.mp hi₁).2
              have h2 := (mem_filter.mp hi₂).2
              omega
            have heq_f : ∀ i ∈ (range m).filter (fun i => s u ≤ i),
                (if hsu : s u ≤ i ∧ a₀ + (i - s u) < n then
                  G (env (z u) ⟨a₀ + (i - s u), hsu.2⟩) (β ^ (a₀ + (i - s u)) * x (z u))
                else
                  (L_lip : ℝ) * |extendedResidual β α (x' (z u)) ((i : ℤ) - s u)|) =
                (fun k => if hk : a₀ + k < n then
                  G (env (z u) ⟨a₀ + k, hk⟩) (β ^ (a₀ + k) * x (z u)) else 0) (i - s u) := by
              intro i hi
              have hi_m := mem_range.mp (mem_filter.mp hi).1
              have hsu := (mem_filter.mp hi).2
              have hlt_n : a₀ + (i - s u) < n := by omega
              dsimp only
              rw [dif_pos ⟨hsu, hlt_n⟩, dif_pos hlt_n]
            rw [sum_congr rfl heq_f]
            rw [← sum_image (f := fun k => if hk : a₀ + k < n then
              G (env (z u) ⟨a₀ + k, hk⟩) (β ^ (a₀ + k) * x (z u)) else 0) hinj_post]
            refine (sum_le_sum_of_subset_of_nonneg hsub_post fun k _ _ => by
              split_ifs; exacts [(hG _).nonneg _, le_rfl]).trans_eq ?_
            unfold orbitCost
            rw [← Fin.sum_univ_eq_sum_range (fun k => if hk : a₀ + k < n then
              G (env (z u) ⟨a₀ + k, hk⟩) (β ^ (a₀ + k) * x (z u)) else 0) m]
            refine sum_congr rfl fun j _ => ?_
            have hjlt : a₀ + j.val < n := by omega
            rw [dif_pos hjlt]
            congr 1
            dsimp only [x']; rw [pow_add]; ring
          have hpre : (∑ i ∈ (range m).filter (fun i => ¬ s u ≤ i),
              if hsu : s u ≤ i ∧ a₀ + (i - s u) < n then
                G (env (z u) ⟨a₀ + (i - s u), hsu.2⟩) (β ^ (a₀ + (i - s u)) * x (z u))
              else
                (L_lip : ℝ) * |extendedResidual β α (x' (z u)) ((i : ℤ) - s u)|) ≤
              (L_lip : ℝ) * ((2 / 3 : ℝ) / (1 - β⁻¹)) := by
            have heq_p : ∀ i ∈ (range m).filter (fun i => ¬ s u ≤ i),
                (if hsu : s u ≤ i ∧ a₀ + (i - s u) < n then
                  G (env (z u) ⟨a₀ + (i - s u), hsu.2⟩) (β ^ (a₀ + (i - s u)) * x (z u))
                else
                  (L_lip : ℝ) * |extendedResidual β α (x' (z u)) ((i : ℤ) - s u)|) =
                (L_lip : ℝ) * |extendedResidual β α (x' (z u)) (-(((s u - 1 - i) + 1 : ℕ) : ℤ))| := by
              intro i hi
              have hlt : i < s u := Nat.lt_of_not_ge (mem_filter.mp hi).2
              rw [dif_neg (fun h => not_le_of_gt hlt h.1)]
              congr 3; omega
            rw [sum_congr rfl heq_p, ← mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ L_lip.coe_nonneg
            have hinj_p : Set.InjOn (fun i => s u - 1 - i)
                (↑((range m).filter (fun i => ¬ s u ≤ i)) : Set ℕ) := by
              intro i₁ hi₁ i₂ hi₂ heq
              dsimp only at heq
              have h1 : i₁ < s u := Nat.lt_of_not_ge (mem_filter.mp hi₁).2
              have h2 : i₂ < s u := Nat.lt_of_not_ge (mem_filter.mp hi₂).2
              omega
            have hsub_p : ((range m).filter (fun i => ¬ s u ≤ i)).image (fun i => s u - 1 - i) ⊆
                range (s u) := by
              intro k hk
              obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
              have hlt : i < s u := Nat.lt_of_not_ge (mem_filter.mp hi).2
              exact mem_range.mpr (by omega)
            rw [← sum_image (f := fun k => |extendedResidual β α (x' (z u)) (-((k + 1 : ℕ) : ℤ))|) hinj_p]
            exact (sum_le_sum_of_subset_of_nonneg hsub_p fun _ _ _ => abs_nonneg _).trans
              (sum_abs_extendedResidual_past_le hβ hα (s u))
          linarith
        calc
          _ ≤ ∑ u : Fin M, (orbitCost β G (fun j : Fin m => env (z u) ⟨a₀ + j.val, by omega⟩) (x' (z u)) +
                (L_lip : ℝ) * ((2 / 3 : ℝ) / (1 - β⁻¹))) := sum_le_sum fun u _ => hu_bd u
          _ = _ := by rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc
        ∑ z ∈ P, ∑ t ∈ offsetWindowStarts m L r, Q z * _
            = ∑ z ∈ P, Q z * ∑ t ∈ offsetWindowStarts m L r, _ :=
          sum_congr rfl fun z _ => (mul_sum ..).symm
        _ ≤ ∑ z ∈ P, Q z * ((∑ u : Fin M, orbitCost β G (fun j : Fin m => env (z u) ⟨a₀ + j.val, by omega⟩) (x' (z u))) +
              (M : ℝ) * ((L_lip : ℝ) * ((2 / 3 : ℝ) / (1 - β⁻¹)))) :=
          sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hz_bd z hz) (hQ z hz)
        _ = _ := by
          simp only [mul_add, sum_add_distrib, ← sum_mul, hQ₁, one_mul]
          rw [hsum_copies (fun w => orbitCost β G (fun j : Fin m => env w ⟨a₀ + j.val, by omega⟩) (x' w))]
    have hres_r (r : ℕ) :
        (∑ t ∈ offsetWindowStarts m L r, ∑ z ∈ P, Q z * ∑ j ∈ range L,
          pairInteraction univ (fun u : Fin M => residual β α (X s z u) (t + j))) ≤ V_res s := by
      rw [sum_comm]
      refine sum_le_sum fun z hz => ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (hQ z hz)
      exact (sum_offsetWindowStarts_inner_le m L r
          (fun i => pairInteraction univ (fun u : Fin M => residual β α (X s z u) i))
          fun _ _ => pairInteraction_nonneg _ _).trans
        (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ m)) fun _ _ _ => pairInteraction_nonneg _ _)
    have hconf_r (r : ℕ) :
        (∑ t ∈ offsetWindowStarts m L r, ∑ z ∈ P, Q z * ∑ j ∈ range L,
          pairInteraction univ (fun u : Fin M =>
            if isMacroUseCand a b a₀ m R₀ s (fun u' => y (z u')) u (t + j) then (1 : ℝ) else 0)) ≤
        V_conf s := by
      rw [sum_comm]
      refine sum_le_sum fun z hz => ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (hQ z hz)
      exact sum_offsetWindowStarts_inner_le m L r
        (fun i => pairInteraction univ (fun u : Fin M =>
          if isMacroUseCand a b a₀ m R₀ s (fun u' => y (z u')) u i then (1 : ℝ) else 0))
        fun _ _ => pairInteraction_nonneg _ _
    have hdec_r (r : ℕ) :
        (∑ t ∈ offsetWindowStarts m L r, ∑ z ∈ P, Q z * ∑ u : Fin M, ∑ j ∈ range L,
          if s u ≤ t + j ∧ j + R₀ ≤ L then |residual β α (x' (z u)) (t + j - s u + R₀)| else 0) ≤
        C_res * ((M : ℝ) * (k_bar + 1)) := by
      rw [sum_comm]
      have hz_bd (z : Fin M → Ω) (_ : z ∈ P) :
          (∑ t ∈ offsetWindowStarts m L r, ∑ u : Fin M, ∑ j ∈ range L,
            if s u ≤ t + j ∧ j + R₀ ≤ L then |residual β α (x' (z u)) (t + j - s u + R₀)| else 0) ≤
          C_res * ∑ u : Fin M, ((eventCount a b (y (z u)) a₀ m : ℝ) + 1) := by
        rw [sum_comm, mul_sum]
        refine sum_le_sum fun u _ => ?_
        have h1 :
            (∑ t ∈ offsetWindowStarts m L r, ∑ j ∈ range L,
              if s u ≤ t + j ∧ j + R₀ ≤ L then |residual β α (x' (z u)) (t + j - s u + R₀)| else 0) ≤
            ∑ t ∈ offsetWindowStarts m L r, ∑ j ∈ range L,
              if s u ≤ t + j ∧ t + j + R₀ ≤ m then |residual β α (x' (z u)) (t + j - s u + R₀)| else 0 := by
          refine sum_le_sum fun t ht => sum_le_sum fun j _ => ?_
          have htL := offsetWindowStarts_subset t ht
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; exact h2 ⟨h1.1, by omega⟩
          · exact abs_nonneg _
          · exact le_rfl
        refine h1.trans ((sum_offsetWindowStarts_inner_le m L r
          (fun i => if s u ≤ i ∧ i + R₀ ≤ m then |residual β α (x' (z u)) (i - s u + R₀)| else 0)
          fun _ _ => by split_ifs; exacts [abs_nonneg _, le_rfl]).trans ?_)
        rw [← sum_filter]
        have hinj : Set.InjOn (fun i => i - s u + R₀)
            (↑((range m).filter (fun i => s u ≤ i ∧ i + R₀ ≤ m)) : Set ℕ) := by
          intro i₁ hi₁ i₂ hi₂ heq
          dsimp only at heq
          have h1 := (mem_filter.mp hi₁).2.1
          have h2 := (mem_filter.mp hi₂).2.1
          omega
        have hsub : ((range m).filter (fun i => s u ≤ i ∧ i + R₀ ≤ m)).image (fun i => i - s u + R₀) ⊆
            range (m + 1) := by
          intro k hk
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
          have h2 := (mem_filter.mp hi).2.2
          exact mem_range.mpr (by omega)
        rw [← sum_image (f := fun k => |residual β α (x' (z u)) k|) hinj]
        refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _).trans ?_
        have hres := sum_abs_residual_le (x := x' (z u)) ha hab hα m
        dsimp only at hres
        rwa [hrebase_ev (z u)] at hres
      calc
        ∑ z ∈ P, ∑ t ∈ offsetWindowStarts m L r, Q z * _
            = ∑ z ∈ P, Q z * ∑ t ∈ offsetWindowStarts m L r, _ :=
          sum_congr rfl fun z _ => (mul_sum ..).symm
        _ ≤ ∑ z ∈ P, Q z * (C_res * ∑ u : Fin M, ((eventCount a b (y (z u)) a₀ m : ℝ) + 1)) :=
          sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hz_bd z hz) (hQ z hz)
        _ = C_res * ((M : ℝ) * (k_bar + 1)) := by
          simp only [mul_left_comm (Q _) C_res, ← mul_sum]
          rw [hsum_copies (fun w => (eventCount a b (y w) a₀ m : ℝ) + 1)]
          simp only [mul_add, mul_one, sum_add_distrib, hq₁, k_bar]
    have hlast_avg :
        ((∑ r ∈ range L, ∑ t ∈ offsetWindowStarts m L r, ∑ z ∈ P, Q z * ∑ u : Fin M, ∑ j ∈ range L,
          if s u ≤ t + j ∧ L < j + R₀ + 1 then |residual β α (x' (z u)) (t + j - s u)| else 0) / (L : ℝ)) ≤
        ((R₀ : ℝ) / (L : ℝ)) * (C_res * ((M : ℝ) * (k_bar + 1))) := by
      have hswap' :
          (∑ r ∈ range L, ∑ t ∈ offsetWindowStarts m L r, ∑ z ∈ P, Q z * ∑ u : Fin M, ∑ j ∈ range L,
            if s u ≤ t + j ∧ L < j + R₀ + 1 then |residual β α (x' (z u)) (t + j - s u)| else 0) / (L : ℝ) =
          ∑ z ∈ P, Q z * ∑ u : Fin M,
            ((∑ r ∈ range L, ∑ t ∈ offsetWindowStarts m L r, ∑ j ∈ range L,
              if L < j + R₀ + 1 then
                (if s u ≤ t + j then |residual β α (x' (z u)) (t + j - s u)| else 0)
              else 0) / (L : ℝ)) := by
        have hinner (r : ℕ) :
            (∑ t ∈ offsetWindowStarts m L r, ∑ z ∈ P, Q z * ∑ u : Fin M, ∑ j ∈ range L,
              if s u ≤ t + j ∧ L < j + R₀ + 1 then |residual β α (x' (z u)) (t + j - s u)| else 0) =
            ∑ z ∈ P, Q z * ∑ u : Fin M, ∑ t ∈ offsetWindowStarts m L r, ∑ j ∈ range L,
              if L < j + R₀ + 1 then
                (if s u ≤ t + j then |residual β α (x' (z u)) (t + j - s u)| else 0)
              else 0 := by
          rw [sum_comm]
          refine sum_congr rfl fun z _ => ?_
          rw [← mul_sum, sum_comm]
          congr 1
          refine sum_congr rfl fun u _ => sum_congr rfl fun t _ => sum_congr rfl fun j _ => ?_
          by_cases h1 : s u ≤ t + j <;> by_cases h2 : L < j + R₀ + 1 <;> simp [h1, h2]
        simp_rw [hinner]
        rw [sum_comm, sum_div]
        refine sum_congr rfl fun z _ => ?_
        rw [← mul_sum, mul_div_assoc, sum_comm, sum_div]
      rw [hswap']
      have hzu_bd (z : Fin M → Ω) (u : Fin M) :
          ((∑ r ∈ range L, ∑ t ∈ offsetWindowStarts m L r, ∑ j ∈ range L,
            if L < j + R₀ + 1 then
              (if s u ≤ t + j then |residual β α (x' (z u)) (t + j - s u)| else 0)
            else 0) / (L : ℝ)) ≤
          ((R₀ : ℝ) / (L : ℝ)) * (C_res * ((eventCount a b (y (z u)) a₀ m : ℝ) + 1)) := by
        refine (sum_offset_lastR0_le m R₀ hL
          (fun q => if s u ≤ q then |residual β α (x' (z u)) (q - s u)| else 0)
          (fun _ _ => by split_ifs; exacts [abs_nonneg _, le_rfl])).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← sum_filter]
        have hinj : Set.InjOn (fun q => q - s u) (↑((range m).filter (fun q => s u ≤ q)) : Set ℕ) := by
          intro q₁ hq₁ q₂ hq₂ heq
          dsimp only at heq
          have h1 := (mem_filter.mp hq₁).2
          have h2 := (mem_filter.mp hq₂).2
          omega
        have hsub : ((range m).filter (fun q => s u ≤ q)).image (fun q => q - s u) ⊆ range (m + 1) := by
          intro k hk
          obtain ⟨q, hq, rfl⟩ := mem_image.mp hk
          exact mem_range.mpr (by have := mem_range.mp (mem_filter.mp hq).1; omega)
        rw [← sum_image (f := fun k => |residual β α (x' (z u)) k|) hinj]
        refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _).trans ?_
        have hres := sum_abs_residual_le (x := x' (z u)) ha hab hα m
        dsimp only at hres
        rwa [hrebase_ev (z u)] at hres
      calc
        ∑ z ∈ P, Q z * ∑ u : Fin M, _
            ≤ ∑ z ∈ P, Q z * ∑ u : Fin M, (((R₀ : ℝ) / (L : ℝ)) * (C_res * ((eventCount a b (y (z u)) a₀ m : ℝ) + 1))) :=
          sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => hzu_bd z u) (hQ z hz)
        _ = ((R₀ : ℝ) / (L : ℝ)) * (C_res * ((M : ℝ) * (k_bar + 1))) := by
          simp only [← mul_sum, mul_left_comm (Q _)]
          rw [hsum_copies (fun w => (eventCount a b (y w) a₀ m : ℝ) + 1)]
          simp only [mul_add, mul_one, sum_add_distrib, hq₁, k_bar]
    have hover_r (r : ℕ) :
        ((offsetWindowStarts m L r).card : ℝ) *
          (4 * ((L : ℝ) + 1) * Real.exp (-ν) + (L_lip : ℝ) / (β - 1) +
            Real.log 3 + Real.log ((L : ℝ) + 2)) ≤
        8 * (m : ℝ) * Real.exp (-ν) +
        ((m : ℝ) / (L : ℝ)) * ((L_lip : ℝ) / (β - 1) + Real.log 3 + Real.log ((L : ℝ) + 2)) := by
      have h1 : 0 ≤ 4 * ((L : ℝ) + 1) * Real.exp (-ν) + (L_lip : ℝ) / (β - 1) +
          Real.log 3 + Real.log ((L : ℝ) + 2) := by
        have ha1 : 0 ≤ (L_lip : ℝ) / (β - 1) := div_nonneg L_lip.coe_nonneg (sub_pos.mpr hβ).le
        have ha2 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
        have ha3 : 0 ≤ Real.log ((L : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) L])
        positivity
      have hm1 := mul_le_mul_of_nonneg_right (hcard_starts r) h1
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      have h4L : ((m : ℝ) / (L : ℝ)) * (4 * ((L : ℝ) + 1) * Real.exp (-ν)) ≤ 8 * (m : ℝ) * Real.exp (-ν) := by
        have hle : 4 * ((L : ℝ) + 1) ≤ 8 * (L : ℝ) := by linarith
        have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-ν)).le
        have hmul2 := mul_le_mul_of_nonneg_left hmul (show 0 ≤ (m : ℝ) / (L : ℝ) by positivity)
        have hsimp : ((m : ℝ) / (L : ℝ)) * (8 * (L : ℝ) * Real.exp (-ν)) = 8 * (m : ℝ) * Real.exp (-ν) := by
          field_simp [hLposR.ne']
        linarith
      linarith
    let C_per_r : ℝ :=
      ν * (2 * ((M : ℝ) * ∑ w ∈ F_macro, q_macro w * (boundaryCount β α η (x' w) m : ℝ)) +
            (16 / η) * V_res s) +
      (8 * (m : ℝ) * Real.exp (-ν) +
        ((m : ℝ) / (L : ℝ)) * ((L_lip : ℝ) / (β - 1) + Real.log 3 + Real.log ((L : ℝ) + 2))) +
      ((M : ℝ) * (∑ w ∈ F_macro, q_macro w *
          orbitCost β G (fun j : Fin m => env w ⟨a₀ + j.val, by omega⟩) (x' w)) +
        (M : ℝ) * ((L_lip : ℝ) * ((2 / 3 : ℝ) / (1 - β⁻¹)))) +
      (K_lip : ℝ) * V_res s +
      2 * G_max * V_conf s +
      (K_lip : ℝ) * β⁻¹ ^ R₀ * (C_res * ((M : ℝ) * (k_bar + 1)))
    have hstep_r (r : ℕ) :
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
              entropy (P_H_aug.filter (fun p => W_sub p = w)) Q_aug Y_sub) ≤
        C_per_r +
        (K_lip : ℝ) * (∑ t ∈ offsetWindowStarts m L r, ∑ z ∈ P, Q z * ∑ u : Fin M, ∑ j ∈ range L,
          if s u ≤ t + j ∧ L < j + R₀ + 1 then |residual β α (x' (z u)) (t + j - s u)| else 0) +
        (∑ t ∈ offsetWindowStarts m L r, ∑ z ∈ P, Q z * ∑ r_full : Fin m → Bool, bernoulliProductMass p₀ m r_full *
          (if wordTrueFrac (subwindowAggWord a b a₀ R₀ t s y env z (sliceWordTotal t L r_full)) ≤ d₀
           then normalWindowCost β G (subwindowAggWord a b a₀ R₀ t s y env z (sliceWordTotal t L r_full))
           else 0)) := by
      have h1 := sum_le_sum fun t ht =>
        (hsub r t ht).trans (add_le_add (add_le_add le_rfl (horb_sub r t ht)) le_rfl)
      simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h1
      have hr1 := mul_le_mul_of_nonneg_left (hround_r r) (zero_le_one.trans hν)
      have hr2 := hover_r r
      have hr3 := hpot_r r
      have hr4 := mul_le_mul_of_nonneg_left (hres_r r) K_lip.coe_nonneg
      have hr5 := mul_le_mul_of_nonneg_left (hconf_r r) (by positivity : 0 ≤ 2 * G_max)
      have hr6 := mul_le_mul_of_nonneg_left (hdec_r r) (by positivity : 0 ≤ (K_lip : ℝ) * β⁻¹ ^ R₀)
      dsimp only [C_per_r]
      linarith only [h1, hr1, hr2, hr3, hr4, hr5, hr6]
    have hsum_r := sum_le_sum fun r (_ : r ∈ range L) => hstep_r r
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at hsum_r
    have hdiv := div_le_div_of_nonneg_right hsum_r hLposR.le
    rw [add_div, add_div, mul_div_cancel_left₀ _ hLposR.ne', mul_div_assoc] at hdiv
    have hlast_mul := mul_le_mul_of_nonneg_left hlast_avg K_lip.coe_nonneg
    have hPnorm_eq :
        (∑ r ∈ range L, ∑ t ∈ offsetWindowStarts m L r, ∑ z ∈ P, Q z * ∑ r_full : Fin m → Bool,
          bernoulliProductMass p₀ m r_full *
            (if wordTrueFrac (subwindowAggWord a b a₀ R₀ t s y env z (sliceWordTotal t L r_full)) ≤ d₀
             then normalWindowCost β G (subwindowAggWord a b a₀ R₀ t s y env z (sliceWordTotal t L r_full))
             else 0)) / (L : ℝ) = P_norm s := by
      dsimp only [P_norm]
      have h1 (r : ℕ) :
          (∑ t ∈ offsetWindowStarts m L r, ∑ z ∈ P, Q z * ∑ r_full : Fin m → Bool,
            bernoulliProductMass p₀ m r_full *
              (if wordTrueFrac (subwindowAggWord a b a₀ R₀ t s y env z (sliceWordTotal t L r_full)) ≤ d₀
               then normalWindowCost β G (subwindowAggWord a b a₀ R₀ t s y env z (sliceWordTotal t L r_full))
               else 0)) =
          ∑ z ∈ P, Q z * ∑ r_full : Fin m → Bool, bernoulliProductMass p₀ m r_full *
            ∑ t ∈ offsetWindowStarts m L r,
              (if wordTrueFrac (subwindowAggWord a b a₀ R₀ t s y env z (sliceWordTotal t L r_full)) ≤ d₀
               then normalWindowCost β G (subwindowAggWord a b a₀ R₀ t s y env z (sliceWordTotal t L r_full))
               else 0) := by
        rw [sum_comm]
        refine sum_congr rfl fun z _ => ?_
        rw [← mul_sum, sum_comm]
        congr 1
        refine sum_congr rfl fun r_full _ => (mul_sum ..).symm
      simp_rw [h1]
      rw [sum_comm, sum_div]
      refine sum_congr rfl fun z _ => ?_
      rw [← mul_sum, mul_div_assoc, sum_comm, sum_div]
      congr 1
      refine sum_congr rfl fun r_full _ => ?_
      rw [← mul_sum, mul_div_assoc]
    rw [hPnorm_eq] at hdiv
    have hfin : C_per_r + (K_lip : ℝ) * (((R₀ : ℝ) / (L : ℝ)) * (C_res * ((M : ℝ) * (k_bar + 1)))) + P_norm s =
        (M : ℝ) * (∑ w ∈ F_macro, q_macro w *
          orbitCost β G (fun j : Fin m => env w ⟨a₀ + j.val, by omega⟩) (x' w)) +
        (M : ℝ) * ((L_lip : ℝ) * ((2 / 3 : ℝ) / (1 - β⁻¹))) +
        2 * ν * ((M : ℝ) * ∑ w ∈ F_macro, q_macro w * (boundaryCount β α η (x' w) m : ℝ)) +
        ((K_lip : ℝ) + 16 * ν / η) * V_res s +
        2 * G_max * V_conf s +
        (K_lip : ℝ) * (β⁻¹ ^ R₀ + (R₀ : ℝ) / (L : ℝ)) * C_res * ((M : ℝ) * (k_bar + 1)) +
        8 * (m : ℝ) * Real.exp (-ν) +
        ((m : ℝ) / (L : ℝ)) * ((L_lip : ℝ) / (β - 1) + Real.log 3 + Real.log ((L : ℝ) + 2)) +
        P_norm s := by
      dsimp only [C_per_r]; ring
    linarith only [hdiv, hlast_mul, hfin]
  have hmean := meanShifts_le (ell := ell) (M := M) hfixed
  simp only [meanShifts_add, meanShifts_const, meanShifts_mul] at hmean
  have hVres : meanShifts ell M V_res ≤
      (M : ℝ) * ((M : ℝ) - 1) / 2 * (C_ext ^ 2 * (k_bar + 1) ^ 2 / ((ell : ℝ) + 1)) := by
    have hh := shifted_residual_interaction_le ha hab hα F_macro q_macro x' hq hq₁ m ell M
    dsimp only at hh
    have hk_eq : (∑ w ∈ F_macro, q_macro w * (eventCount a b (rounded β α (x' w)) 0 m : ℝ)) = k_bar :=
      sum_congr rfl fun w _ => by rw [hrebase_ev w]
    rw [hk_eq] at hh
    let f (z : Fin M → Ω) (s : Fin M → ℕ) :=
      ∑ j ∈ range (m + 1), pairInteraction univ (fun u => extendedResidual β α (x' (z u)) ((j : ℤ) - s u))
    have hfe (s : Fin M → ℕ) : V_res s = ∑ z ∈ P, Q z * f z s := by
      refine sum_congr rfl fun z hz => ?_
      congr 1
      unfold residualInteraction f
      refine sum_congr rfl fun j hj => ?_
      congr 1
      funext u
      exact residual_shiftedStart ha hab hc hα (hx (z u) (Fintype.mem_piFinset.mp hz u))
        (Nat.lt_succ_iff.mp (mem_range.mp hj))
    have hmean_eq :
        meanShifts ell M V_res =
        (∑ w ∈ Fintype.piFinset (fun _ : Fin M => F_macro ×ˢ range (ell + 1)),
          productMass (fun _ => shiftSampleMass q_macro ell) w *
            f (fun i => (w i).1) (fun i => (w i).2)) := by
      symm
      refine (sum_congr (piFinset_congr_decEq _ _ _) fun _ _ => rfl).trans
        ((sum_shiftProduct_eq F_macro q_macro ell M f).trans ?_)
      unfold meanShifts shiftConfigurations
      congr 1
      refine sum_congr (piFinset_congr_decEq _ _ _) fun s _ => ?_
      rw [hfe s]
      exact sum_congr (piFinset_congr_decEq _ _ _) fun _ _ => rfl
    rw [hmean_eq]
    refine le_trans (le_of_eq ?_) hh
    exact sum_congr (piFinset_congr_decEq _ _ _) fun _ _ => rfl
  have hVconf : meanShifts ell M V_conf ≤
      (M : ℝ) * ((M : ℝ) - 1) / 2 * (((R₀ : ℝ) * k_bar) ^ 2 / ((ell : ℝ) + 1)) :=
    meanShifts_macroUseCand_interaction_le F_macro q_macro y hq hq₁
  have h1 := mul_le_mul_of_nonneg_left hVres (by positivity : 0 ≤ (K_lip : ℝ) + 16 * ν / η)
  have h2 := mul_le_mul_of_nonneg_left hVconf (by positivity : 0 ≤ 2 * G_max)
  exact hmean.trans (by linarith only [h1, h2])

end
end RationalSelfSimilarMeasures.RoundedOrbit
