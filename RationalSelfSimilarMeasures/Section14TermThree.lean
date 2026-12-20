import RationalSelfSimilarMeasures.Section14TermTwo
import RationalSelfSimilarMeasures.ShiftAverage

/-!
# Section 14 (Phase 4): Term 3 Exception-Window Bound (Equation (57))

This module formalizes §14.6 of `rational-self-similar-ac.md` following Audit §1.2
and Audit §3.2:

1. **Two-copy independent-shift overlap (`meanShifts_distinct_pair_overlap_le`)**:
   For fixed pre-shift nonnegative arrays `a, b : Ω → ℤ → ℝ` and `M` independent
   copies with independent uniform shifts in `{0, …, ell}`, the expected sum of
   `shiftedOverlap I J (a (z u)) (b (z v)) (s u) (s v) d` over all ordered pairs
   `u ≠ v` is at most
   `M * (M - 1) * ((2 * d + 1) / (ell + 1)) * E[‖a‖₁] * E[‖b‖₁]`.
2. **Supplement large deviation (`bernoulli_single_block_exception_le`)**:
   Under `π^L`, the probability that a length-`L` supplement block has at least
   `(d₀ / 4) * L` exceptional bits is at most `exp(-binaryKL p₀ (d₀ / 4) * L)`.
3. **Macro-window exception family (`macroMaxExceptionCard`)**:
   The maximum cardinality of a disjoint length-`L` exception family contained in
   `[a₀, a₀ + m)` is independent of shift `s` and offset `r`, and its sum over
   any pairwise-disjoint partition of `[0, n)` into macro-windows is at most
   `(maxExceptionFamily ...).card` (`sum_macroMaxExceptionCard_le`).
4. **Macro-window Term 3 bound (`macro_offsetAvg_term3_le`)**:
   Combining the exact subwindow self-information chain rule
   (`neg_log_subwindow_eq_sum_selfInfo`), self-information truncation `l_i - l_i*`,
   supplement Chernoff bound, distinct-copy shift overlap (canceling `1 / L`),
   straddling subwindows, light-info subwindows (`H_u* < δ L`), and heavy-info
   exception subwindows (`H_u* ≥ δ L`), we obtain the full macro-window Term 3
   upper bound ready for Phase 5's global assembly and single global application
   of Equations (39) and (42).
-/

namespace RationalSelfSimilarMeasures.RoundedOrbit

open Finset FiniteInformation
open scoped BigOperators Classical

noncomputable section

/-! ### Part 1: Two-copy marginal identity and independent-shift overlap -/

/-- For a product weight `productMass (fun _ => q)` on `Fin M → Ω` with `∑ w ∈ F, q w = 1`
and distinct coordinates `u ≠ v`, the expectation of a function depending only on `(z u, z v)`
equals the two-variable product expectation. -/
theorem sum_prodMass_pair {Ω : Type*} {M : ℕ} (F : Finset Ω) (q : Ω → ℝ)
    (hq₁ : ∑ w ∈ F, q w = 1) {u v : Fin M} (huv : u ≠ v) (g : Ω → Ω → ℝ) :
    (∑ z ∈ Fintype.piFinset (fun _ : Fin M => F),
      productMass (fun _ : Fin M => q) z * g (z u) (z v)) =
      ∑ w₁ ∈ F, q w₁ * ∑ w₂ ∈ F, q w₂ * g w₁ w₂ := by
  classical
  let rest : Finset (Fin M) := (univ.erase u).erase v
  have hv_mem : v ∈ univ.erase u := mem_erase.mpr ⟨huv.symm, mem_univ v⟩
  have hu_not_rest : u ∉ rest := fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl
  have hv_not_rest : v ∉ rest := fun h => (mem_erase.mp h).1 rfl
  let R : Finset ({i : Fin M // i ∈ rest} → Ω) :=
    Fintype.piFinset (fun _ : {i : Fin M // i ∈ rest} => F)
  let mk (w₁ w₂ : Ω) (r : {i : Fin M // i ∈ rest} → Ω) (i : Fin M) : Ω :=
    if h1 : i = u then w₁ else if h2 : i = v then w₂ else r ⟨i, by
      simp only [rest, mem_erase, mem_univ, and_true]; exact ⟨h2, h1⟩⟩
  have hprod_mk (w₁ w₂ : Ω) (r : {i : Fin M // i ∈ rest} → Ω) :
      productMass (fun _ : Fin M => q) (mk w₁ w₂ r) =
        q w₁ * q w₂ * ∏ k : {i : Fin M // i ∈ rest}, q (r k) := by
    unfold productMass
    rw [← mul_prod_erase univ (fun i => q (mk w₁ w₂ r i)) (mem_univ u),
      ← mul_prod_erase (univ.erase u) (fun i => q (mk w₁ w₂ r i)) hv_mem]
    have h1 : mk w₁ w₂ r u = w₁ := by simp [mk]
    have h2 : mk w₁ w₂ r v = w₂ := by simp [mk, huv.symm]
    rw [h1, h2, ← mul_assoc]
    congr 1
    rw [← prod_attach rest (fun i => q (mk w₁ w₂ r i))]
    refine prod_congr rfl fun k _ => ?_
    have hk1 : k.1 ≠ u := (mem_erase.mp (mem_erase.mp k.2).2).1
    have hk2 : k.1 ≠ v := (mem_erase.mp k.2).1
    simp [mk, hk1, hk2]
  have hsum_R : (∑ r ∈ R, ∏ k : {i : Fin M // i ∈ rest}, q (r k)) = 1 := by
    dsimp only [R]
    rw [← Finset.prod_univ_sum (fun _ : {i : Fin M // i ∈ rest} => F) (fun _ w => q w)]
    exact prod_eq_one fun _ _ => hq₁
  have hbij :
      (∑ z ∈ Fintype.piFinset (fun _ : Fin M => F),
        productMass (fun _ : Fin M => q) z * g (z u) (z v)) =
      ∑ p ∈ (F ×ˢ F) ×ˢ R,
        productMass (fun _ : Fin M => q) (mk p.1.1 p.1.2 p.2) * g p.1.1 p.1.2 := by
    symm
    refine sum_nbij (fun p => mk p.1.1 p.1.2 p.2) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Fintype.mem_piFinset]
      intro i
      have hp1 : p.1.1 ∈ F := (mem_product.mp (mem_product.mp hp).1).1
      have hp2 : p.1.2 ∈ F := (mem_product.mp (mem_product.mp hp).1).2
      have hpR : p.2 ∈ R := (mem_product.mp hp).2
      dsimp only [mk]
      split_ifs
      · exact hp1
      · exact hp2
      · exact Fintype.mem_piFinset.mp hpR _
    · intro p₁ _ p₂ _ heq
      have h1 : p₁.1.1 = p₂.1.1 := by
        have := congrFun heq u; simpa [mk] using this
      have h2 : p₁.1.2 = p₂.1.2 := by
        have := congrFun heq v; simpa [mk, huv.symm] using this
      have h3 : p₁.2 = p₂.2 := by
        funext k
        have hk1 : k.1 ≠ u := (mem_erase.mp (mem_erase.mp k.2).2).1
        have hk2 : k.1 ≠ v := (mem_erase.mp k.2).1
        have := congrFun heq k.1
        simpa [mk, hk1, hk2] using this
      exact Prod.ext (Prod.ext h1 h2) h3
    · intro z hz
      refine ⟨((z u, z v), fun k => z k.1), ?_, ?_⟩
      · refine mem_product.mpr ⟨mem_product.mpr ⟨Fintype.mem_piFinset.mp hz u,
          Fintype.mem_piFinset.mp hz v⟩, Fintype.mem_piFinset.mpr fun k =>
          Fintype.mem_piFinset.mp hz k.1⟩
      · funext i
        dsimp only [mk]
        split_ifs with h1 h2
        · rw [h1]
        · rw [h2]
        · rfl
    · intro p _
      have h1 : mk p.1.1 p.1.2 p.2 u = p.1.1 := by simp [mk]
      have h2 : mk p.1.1 p.1.2 p.2 v = p.1.2 := by simp [mk, huv.symm]
      rw [h1, h2]
  rw [hbij]
  simp_rw [hprod_mk]
  rw [sum_product, sum_product]
  refine sum_congr rfl fun w₁ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun w₂ _ => ?_
  have hpull : (∑ r ∈ R, q w₁ * q w₂ * (∏ k : {i : Fin M // i ∈ rest}, q (r k)) * g w₁ w₂) =
      (q w₁ * (q w₂ * g w₁ w₂)) * ∑ r ∈ R, ∏ k : {i : Fin M // i ∈ rest}, q (r k) := by
    rw [mul_sum]
    exact sum_congr rfl fun r _ => by ring
  rw [hpull, hsum_R, mul_one]

/-- Expectation over `meanShifts ell M` of a function depending only on two distinct
coordinates `s u, s v` equals the uniform average over `(s₁, s₂) ∈ range (ell + 1)²`. -/
theorem meanShifts_pair {ell M : ℕ} {u v : Fin M} (huv : u ≠ v) (h : ℕ → ℕ → ℝ) :
    meanShifts ell M (fun s => h (s u) (s v)) =
      (∑ s₁ ∈ range (ell + 1), ∑ s₂ ∈ range (ell + 1), h s₁ s₂) / ((ell : ℝ) + 1) ^ (2 : ℕ) := by
  have hpos : (0 : ℝ) < (ell : ℝ) + 1 := by positivity
  let q_s : ℕ → ℝ := fun _ => ((ell : ℝ) + 1)⁻¹
  have hqs_sum : ∑ _s ∈ range (ell + 1), q_s _s = 1 := by
    rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    exact mul_inv_cancel₀ hpos.ne'
  have hprod_s (s : Fin M → ℕ) :
      productMass (fun _ : Fin M => q_s) s = (((ell : ℝ) + 1) ^ M)⁻¹ := by
    unfold productMass q_s
    rw [prod_const, card_univ, Fintype.card_fin, inv_pow]
  have hmean_eq :
      meanShifts ell M (fun s => h (s u) (s v)) =
        ∑ s ∈ Fintype.piFinset (fun _ : Fin M => range (ell + 1)),
          productMass (fun _ : Fin M => q_s) s * h (s u) (s v) := by
    unfold meanShifts shiftConfigurations
    simp_rw [hprod_s]
    rw [← mul_sum, div_eq_inv_mul]
    congr 1
    exact sum_congr (piFinset_congr_decEq _ _ _) fun _ _ => rfl
  rw [hmean_eq, sum_prodMass_pair (range (ell + 1)) q_s hqs_sum huv h]
  dsimp only [q_s]
  have hrew : (∑ s₁ ∈ range (ell + 1), ((ell : ℝ) + 1)⁻¹ * ∑ s₂ ∈ range (ell + 1),
      ((ell : ℝ) + 1)⁻¹ * h s₁ s₂) =
      (((ell : ℝ) + 1) ^ (2 : ℕ))⁻¹ * ∑ s₁ ∈ range (ell + 1), ∑ s₂ ∈ range (ell + 1), h s₁ s₂ := by
    simp_rw [← mul_sum, ← mul_assoc]
    congr 1
    field_simp [hpos.ne']
  rw [hrew, div_eq_inv_mul]

/-- Linearity of `meanShifts` with respect to finite sums. -/
theorem meanShifts_sum {ι : Type*} (s : Finset ι) {ell M : ℕ} (f : ι → (Fin M → ℕ) → ℝ) :
    meanShifts ell M (fun cfg => ∑ i ∈ s, f i cfg) = ∑ i ∈ s, meanShifts ell M (f i) := by
  unfold meanShifts
  rw [sum_comm, sum_div]

/-- **Audit §1.2 two-copy independent-shift overlap bound**:
For any two fixed nonnegative pre-shift arrays `a, b : Ω → ℤ → ℝ` supported on `I, J`,
the expected sum of `shiftedOverlap I J (a (z u)) (b (z v)) (s u) (s v) d` over all
ordered pairs `u ≠ v` under independent copies `(P, Q)` and independent uniform shifts
`meanShifts ell M` is at most
`M * (M - 1) * ((2 * d + 1) / (ell + 1)) * E[‖a‖₁] * E[‖b‖₁]`. -/
theorem meanShifts_distinct_pair_overlap_le {Ω : Type*} {ell M d : ℕ}
    (F_macro : Finset Ω) (q_macro : Ω → ℝ)
    (hq : ∀ w ∈ F_macro, 0 ≤ q_macro w) (hq₁ : ∑ w ∈ F_macro, q_macro w = 1)
    (I J : Finset ℤ) (a b : Ω → ℤ → ℝ)
    (ha : ∀ w ∈ F_macro, ∀ i ∈ I, 0 ≤ a w i)
    (hb : ∀ w ∈ F_macro, ∀ j ∈ J, 0 ≤ b w j) :
    let P := Fintype.piFinset (fun _ : Fin M => F_macro)
    let Q := productMass (fun _ : Fin M => q_macro)
    meanShifts ell M (fun s => ∑ z ∈ P, Q z *
      ∑ u : Fin M, ∑ v ∈ univ.erase u, shiftedOverlap I J (a (z u)) (b (z v)) (s u) (s v) d) ≤
      (M : ℝ) * ((M : ℝ) - 1) * (((2 * (d : ℝ) + 1) / ((ell : ℝ) + 1)) *
        (∑ w ∈ F_macro, q_macro w * ∑ i ∈ I, a w i) *
        (∑ w ∈ F_macro, q_macro w * ∑ j ∈ J, b w j)) := by
  dsimp only
  let P := Fintype.piFinset (fun _ : Fin M => F_macro)
  let Q := productMass (fun _ : Fin M => q_macro)
  let f (u v : Fin M) (s : Fin M → ℕ) : ℝ :=
    ∑ z ∈ P, Q z * shiftedOverlap I J (a (z u)) (b (z v)) (s u) (s v) d
  have hrewrite (s : Fin M → ℕ) :
      (∑ z ∈ P, Q z * ∑ u : Fin M, ∑ v ∈ univ.erase u,
        shiftedOverlap I J (a (z u)) (b (z v)) (s u) (s v) d) =
      ∑ u : Fin M, ∑ v ∈ univ.erase u, f u v s := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
  rw [show (fun s => ∑ z ∈ P, Q z * ∑ u : Fin M, ∑ v ∈ univ.erase u,
      shiftedOverlap I J (a (z u)) (b (z v)) (s u) (s v) d) =
      (fun s => ∑ u : Fin M, ∑ v ∈ univ.erase u, f u v s) from funext hrewrite,
    meanShifts_sum]
  simp_rw [meanShifts_sum]
  have hpair (u : Fin M) (v : Fin M) (hv : v ∈ univ.erase u) :
      meanShifts ell M (f u v) ≤
        ((2 * (d : ℝ) + 1) / ((ell : ℝ) + 1)) *
          (∑ w ∈ F_macro, q_macro w * ∑ i ∈ I, a w i) *
          (∑ w ∈ F_macro, q_macro w * ∑ j ∈ J, b w j) := by
    have huv : u ≠ v := (mem_erase.mp hv).1.symm
    have hf_eq (s : Fin M → ℕ) :
        f u v s = ∑ w₁ ∈ F_macro, q_macro w₁ * ∑ w₂ ∈ F_macro, q_macro w₂ *
          shiftedOverlap I J (a w₁) (b w₂) (s u) (s v) d :=
      sum_prodMass_pair F_macro q_macro hq₁ huv (fun w₁ w₂ =>
        shiftedOverlap I J (a w₁) (b w₂) (s u) (s v) d)
    rw [show f u v = fun s => ∑ w₁ ∈ F_macro, q_macro w₁ * ∑ w₂ ∈ F_macro, q_macro w₂ *
      shiftedOverlap I J (a w₁) (b w₂) (s u) (s v) d from funext hf_eq, meanShifts_sum]
    simp_rw [meanShifts_mul, meanShifts_sum, meanShifts_mul]
    have hinner (w₁ : Ω) (hw₁ : w₁ ∈ F_macro) (w₂ : Ω) (hw₂ : w₂ ∈ F_macro) :
        meanShifts ell M (fun s => shiftedOverlap I J (a w₁) (b w₂) (s u) (s v) d) ≤
          ((2 * (d : ℝ) + 1) / ((ell : ℝ) + 1)) * (∑ i ∈ I, a w₁ i) * (∑ j ∈ J, b w₂ j) := by
      rw [meanShifts_pair huv (fun s₁ s₂ => shiftedOverlap I J (a w₁) (b w₂) s₁ s₂ d), sum_comm]
      exact shift_average_le I J (a w₁) (b w₂) (ha w₁ hw₁) (hb w₂ hw₂) ell d
    calc
      ∑ w₁ ∈ F_macro, q_macro w₁ * ∑ w₂ ∈ F_macro, q_macro w₂ *
          meanShifts ell M (fun s => shiftedOverlap I J (a w₁) (b w₂) (s u) (s v) d)
          ≤ ∑ w₁ ∈ F_macro, q_macro w₁ * ∑ w₂ ∈ F_macro, q_macro w₂ *
              (((2 * (d : ℝ) + 1) / ((ell : ℝ) + 1)) * (∑ i ∈ I, a w₁ i) * (∑ j ∈ J, b w₂ j)) :=
        sum_le_sum fun w₁ hw₁ => mul_le_mul_of_nonneg_left
          (sum_le_sum fun w₂ hw₂ => mul_le_mul_of_nonneg_left (hinner w₁ hw₁ w₂ hw₂) (hq w₂ hw₂))
          (hq w₁ hw₁)
      _ = ((2 * (d : ℝ) + 1) / ((ell : ℝ) + 1)) *
            (∑ w₁ ∈ F_macro, q_macro w₁ * ∑ i ∈ I, a w₁ i) *
            (∑ w₂ ∈ F_macro, q_macro w₂ * ∑ j ∈ J, b w₂ j) := by
        rw [mul_assoc, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun w₁ _ => ?_
        rw [mul_sum]
        symm
        rw [mul_sum]
        refine sum_congr rfl fun w₂ _ => by ring
  calc
    ∑ u : Fin M, ∑ v ∈ univ.erase u, meanShifts ell M (f u v)
        ≤ ∑ u : Fin M, ∑ _v ∈ univ.erase u,
            (((2 * (d : ℝ) + 1) / ((ell : ℝ) + 1)) *
              (∑ w ∈ F_macro, q_macro w * ∑ i ∈ I, a w i) *
              (∑ w ∈ F_macro, q_macro w * ∑ j ∈ J, b w j)) :=
      sum_le_sum fun u _ => sum_le_sum fun v hv => hpair u v hv
    _ = (M : ℝ) * ((M : ℝ) - 1) * (((2 * (d : ℝ) + 1) / ((ell : ℝ) + 1)) *
          (∑ w ∈ F_macro, q_macro w * ∑ i ∈ I, a w i) *
          (∑ w ∈ F_macro, q_macro w * ∑ j ∈ J, b w j)) := by
      cases M with
      | zero => simp
      | succ k =>
        simp only [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
          Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_succ, add_sub_cancel_right]
        ring

/-! ### Part 2: Single-block Bernoulli Chernoff bound for the supplement -/

/-- Under the IID Bernoulli(`p₀`) law on `Fin L → Bool`, the probability of having at least
`d * L` `true` bits is at most `exp(-binaryKL p₀ d * L)`. -/
theorem bernoulli_single_block_exception_le {p₀ d : ℝ}
    (hp₀ : 0 < p₀) (hp₀d : p₀ < d) (hd1 : d < 1) (L : ℕ) :
    (∑ r_sub : Fin L → Bool,
      if d * (L : ℝ) ≤ ((univ.filter (fun j : Fin L => r_sub j = true)).card : ℝ)
      then bernoulliProductMass p₀ L r_sub else 0) ≤
      Real.exp (-binaryKL p₀ d * (L : ℝ)) := by
  have hdisj : IsDisjointIntervalFamily L L {0} := by
    refine ⟨fun t ht => by rw [mem_singleton.mp ht, zero_add], fun t₁ ht₁ t₂ ht₂ hne => ?_⟩
    exact absurd ((mem_singleton.mp ht₁).trans (mem_singleton.mp ht₂).symm) hne
  have hch := bernoulli_disjoint_exception_le hp₀ hp₀d hd1 hdisj
  rw [card_singleton, Nat.cast_one, mul_one] at hch
  rw [← sum_filter]
  refine le_trans (le_of_eq ?_) hch
  refine sum_congr ?_ fun _ _ => rfl
  ext r_sub
  rw [mem_filter, mem_envExceptionEvent]
  simp only [mem_univ, true_and, mem_singleton, forall_eq, isEnvException, zero_add, le_refl, true_and]
  have hcnt : envExceptionCount r_sub 0 L = (univ.filter (fun j : Fin L => r_sub j = true)).card := by
    unfold envExceptionCount
    refine card_bij (fun j hj => ⟨j, mem_range.mp (mem_filter.mp hj).1⟩) ?_ ?_ ?_
    · intro j hj
      have h1 := mem_range.mp (mem_filter.mp hj).1
      have h2 := (mem_filter.mp hj).2
      rw [zero_add, dif_pos h1] at h2
      exact mem_filter.mpr ⟨mem_univ _, h2⟩
    · intro j₁ _ j₂ _ heq
      exact congrArg Fin.val heq
    · intro j hj
      refine ⟨j.val, mem_filter.mpr ⟨mem_range.mpr j.isLt, ?_⟩, Fin.eta j j.isLt⟩
      rw [zero_add, dif_pos j.isLt]
      exact (mem_filter.mp hj).2
  rw [hcnt]

/-! ### Part 3: Macro-window maximum exception family and global subadditivity (Audit §3.2) -/

/-- All valid disjoint length-`L` exception families for `w` that lie completely inside
the macro-window `[a₀, a₀ + m)`. -/
def validMacroExceptionFamilies {Ω : Type*} (a b n K : ℕ) (B : ℝ)
    (I : Finset Ω) (p : Ω → ℝ) (y : Ω → ℕ → ℤ) (env : Fin n → Bool)
    (d δ : ℝ) (L a₀ m : ℕ) (w : Ω) : Finset (Finset ℕ) :=
  (range n).powerset.filter fun V =>
    IsExceptionFamily a b n K B I p y env d δ L w V ∧ ∀ t ∈ V, a₀ ≤ t ∧ t + L ≤ a₀ + m

theorem empty_mem_validMacroExceptionFamilies {Ω : Type*} (a b n K : ℕ) (B : ℝ)
    (I : Finset Ω) (p : Ω → ℝ) (y : Ω → ℕ → ℤ) (env : Fin n → Bool)
    (d δ : ℝ) (L a₀ m : ℕ) (w : Ω) :
    ∅ ∈ validMacroExceptionFamilies a b n K B I p y env d δ L a₀ m w := by
  classical
  unfold validMacroExceptionFamilies
  exact mem_filter.mpr ⟨empty_mem_powerset _, ⟨⟨⟨by simp, by simp⟩, by simp⟩, by simp⟩⟩

theorem validMacroExceptionFamilies_nonempty {Ω : Type*} (a b n K : ℕ) (B : ℝ)
    (I : Finset Ω) (p : Ω → ℝ) (y : Ω → ℕ → ℤ) (env : Fin n → Bool)
    (d δ : ℝ) (L a₀ m : ℕ) (w : Ω) :
    (validMacroExceptionFamilies a b n K B I p y env d δ L a₀ m w).Nonempty :=
  ⟨∅, empty_mem_validMacroExceptionFamilies a b n K B I p y env d δ L a₀ m w⟩

/-- Canonical maximum-cardinality disjoint exception family contained in `[a₀, a₀ + m)`.
Importantly (Audit §3.2), this depends ONLY on the original distribution and `[a₀, a₀ + m)`,
NOT on any shift `s` or offset `r`. -/
def macroMaxExceptionFamily {Ω : Type*} (a b n K : ℕ) (B : ℝ)
    (I : Finset Ω) (p : Ω → ℝ) (y : Ω → ℕ → ℤ) (env : Fin n → Bool)
    (d δ : ℝ) (L a₀ m : ℕ) (w : Ω) : Finset ℕ :=
  (Finset.exists_max_image (validMacroExceptionFamilies a b n K B I p y env d δ L a₀ m w)
    Finset.card (validMacroExceptionFamilies_nonempty a b n K B I p y env d δ L a₀ m w)).choose

/-- Maximum cardinality of a disjoint length-`L` exception family inside `[a₀, a₀ + m)`. -/
def macroMaxExceptionCard {Ω : Type*} (a b n K : ℕ) (B : ℝ)
    (I : Finset Ω) (p : Ω → ℝ) (y : Ω → ℕ → ℤ) (env : Fin n → Bool)
    (d δ : ℝ) (L a₀ m : ℕ) (w : Ω) : ℕ :=
  (macroMaxExceptionFamily a b n K B I p y env d δ L a₀ m w).card

theorem macroMaxExceptionFamily_spec {Ω : Type*} (a b n K : ℕ) (B : ℝ)
    (I : Finset Ω) (p : Ω → ℝ) (y : Ω → ℕ → ℤ) (env : Fin n → Bool)
    (d δ : ℝ) (L a₀ m : ℕ) (w : Ω) :
    IsExceptionFamily a b n K B I p y env d δ L w
        (macroMaxExceptionFamily a b n K B I p y env d δ L a₀ m w) ∧
      ∀ t ∈ macroMaxExceptionFamily a b n K B I p y env d δ L a₀ m w,
        a₀ ≤ t ∧ t + L ≤ a₀ + m := by
  classical
  have h := (Finset.exists_max_image (validMacroExceptionFamilies a b n K B I p y env d δ L a₀ m w)
    Finset.card (validMacroExceptionFamilies_nonempty a b n K B I p y env d δ L a₀ m w)).choose_spec.1
  exact (mem_filter.mp h).2

theorem card_le_macroMaxExceptionCard {Ω : Type*} (a b n K : ℕ) (B : ℝ)
    (I : Finset Ω) (p : Ω → ℝ) (y : Ω → ℕ → ℤ) (env : Fin n → Bool)
    (d δ : ℝ) {L a₀ m : ℕ} (hL : 0 < L) (w : Ω) {V : Finset ℕ}
    (hV : IsExceptionFamily a b n K B I p y env d δ L w V)
    (hwin : ∀ t ∈ V, a₀ ≤ t ∧ t + L ≤ a₀ + m) :
    V.card ≤ macroMaxExceptionCard a b n K B I p y env d δ L a₀ m w := by
  classical
  have hmem : V ∈ validMacroExceptionFamilies a b n K B I p y env d δ L a₀ m w := by
    unfold validMacroExceptionFamilies
    refine mem_filter.mpr ⟨mem_powerset.mpr fun t ht => mem_range.mpr ?_, hV, hwin⟩
    have := hV.1.1 t ht
    omega
  exact (Finset.exists_max_image (validMacroExceptionFamilies a b n K B I p y env d δ L a₀ m w)
    Finset.card (validMacroExceptionFamilies_nonempty a b n K B I p y env d δ L a₀ m w)).choose_spec.2 V hmem

/-- **Audit §3.2 global subadditivity**: for any pairwise-disjoint collection of macro-windows
`[a₀ k, a₀ k + m k)` inside `[0, n)`, the sum of `macroMaxExceptionCard` over the windows is
at most the global `(maxExceptionFamily ...).card`. -/
theorem sum_macroMaxExceptionCard_le {ι Ω : Type*} (a b n K : ℕ) (B : ℝ)
    (I : Finset Ω) (p : Ω → ℝ) (y : Ω → ℕ → ℤ) (env : Fin n → Bool)
    (d δ : ℝ) {L : ℕ} (hL : 0 < L) (w : Ω)
    (J : Finset ι) (a₀ m : ι → ℕ)
    (hdisj : ∀ k₁ ∈ J, ∀ k₂ ∈ J, k₁ ≠ k₂ →
      a₀ k₁ + m k₁ ≤ a₀ k₂ ∨ a₀ k₂ + m k₂ ≤ a₀ k₁) :
    (∑ k ∈ J, macroMaxExceptionCard a b n K B I p y env d δ L (a₀ k) (m k) w) ≤
      (maxExceptionFamily a b n K B I p y env d δ L w).card := by
  classical
  let V (k : ι) : Finset ℕ := macroMaxExceptionFamily a b n K B I p y env d δ L (a₀ k) (m k) w
  have hpw : (J : Set ι).PairwiseDisjoint V := by
    intro k₁ hk₁ k₂ hk₂ hne
    change Disjoint (V k₁) (V k₂)
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    have h1 := (macroMaxExceptionFamily_spec a b n K B I p y env d δ L (a₀ k₁) (m k₁) w).2 t ht₁
    have h2 := (macroMaxExceptionFamily_spec a b n K B I p y env d δ L (a₀ k₂) (m k₂) w).2 t ht₂
    rcases hdisj k₁ hk₁ k₂ hk₂ hne with h | h <;> omega
  have hfam : IsExceptionFamily a b n K B I p y env d δ L w (J.biUnion V) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro t ht
      obtain ⟨k, _, htk⟩ := mem_biUnion.mp ht
      exact (macroMaxExceptionFamily_spec a b n K B I p y env d δ L (a₀ k) (m k) w).1.1.1 t htk
    · intro t₁ ht₁ t₂ ht₂ hne
      obtain ⟨k₁, hk₁, htk₁⟩ := mem_biUnion.mp ht₁
      obtain ⟨k₂, hk₂, htk₂⟩ := mem_biUnion.mp ht₂
      by_cases hk : k₁ = k₂
      · subst hk
        exact (macroMaxExceptionFamily_spec a b n K B I p y env d δ L (a₀ k₁) (m k₁) w).1.1.2
          t₁ htk₁ t₂ htk₂ hne
      · have h1 := (macroMaxExceptionFamily_spec a b n K B I p y env d δ L (a₀ k₁) (m k₁) w).2 t₁ htk₁
        have h2 := (macroMaxExceptionFamily_spec a b n K B I p y env d δ L (a₀ k₂) (m k₂) w).2 t₂ htk₂
        rcases hdisj k₁ hk₁ k₂ hk₂ hk with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
    · intro t ht
      obtain ⟨k, _, htk⟩ := mem_biUnion.mp ht
      exact (macroMaxExceptionFamily_spec a b n K B I p y env d δ L (a₀ k) (m k) w).1.2 t htk
  have hcard : (∑ k ∈ J, (V k).card) = (J.biUnion V).card := (card_biUnion hpw).symm
  exact hcard.le.trans (card_le_maxExceptionFamily_card a b n K B I p y env d δ hL w hfam)

/-! ### Part 4: Pointwise exception-bit counting on a subwindow -/

/-- Number of subwindow use-candidate positions for copy `u` in `[t, t + L)`. -/
def subwindowUseCandCount {Ω : Type*} (a b a₀ M L R₀ t : ℕ)
    (s : Fin M → ℕ) (y : Ω → ℕ → ℤ) (z : Fin M → Ω) (u : Fin M) : ℕ :=
  (univ.filter fun j : Fin L =>
    isSubwindowUseCand M L R₀ t s
      (fun u' j' => shiftedMacroError a b a₀ (s u') (y (z u')) (t + j'.val)) u j).card

/-- Number of active exceptional bits of copy `u` in `[t, t + L)`. -/
def copySubwindowExcCount {Ω : Type*} (a₀ n L t : ℕ)
    (env : Ω → Fin n → Bool) (su : ℕ) (w : Ω) : ℕ :=
  (univ.filter fun j : Fin L =>
    su ≤ t + j.val ∧
      if h : a₀ + (t + j.val - su) < n then env w ⟨a₀ + (t + j.val - su), h⟩ = true else false).card

/-- Every `true` bit in `subwindowAggWord` comes from either the supplement `r_sub`,
some other copy `v ≠ u` being a subwindow use-candidate, or copy `u` itself being both
a use-candidate and having an exceptional bit. -/
theorem card_true_subwindowAggWord_le {Ω : Type*}
    (a b a₀ n M L R₀ t : ℕ) (s : Fin M → ℕ) (y : Ω → ℕ → ℤ)
    (env : Ω → Fin n → Bool) (z : Fin M → Ω) (r_sub : Fin L → Bool) (u : Fin M) :
    (univ.filter fun j : Fin L => subwindowAggWord a b a₀ R₀ t s y env z r_sub j = true).card ≤
      (univ.filter fun j : Fin L => r_sub j = true).card +
      (∑ v ∈ univ.erase u, subwindowUseCandCount a b a₀ M L R₀ t s y z v) +
      min (subwindowUseCandCount a b a₀ M L R₀ t s y z u)
          (copySubwindowExcCount a₀ n L t env (s u) (z u)) := by
  let v_sub (u' : Fin M) (j' : Fin L) := shiftedMacroError a b a₀ (s u') (y (z u')) (t + j'.val)
  let S_all : Finset (Fin L) := univ.filter fun j : Fin L =>
    subwindowAggWord a b a₀ R₀ t s y env z r_sub j = true
  let S_sup : Finset (Fin L) := univ.filter fun j : Fin L => r_sub j = true
  let S_oth : Finset (Fin L) := (univ.erase u).biUnion fun v =>
    univ.filter fun j : Fin L => isSubwindowUseCand M L R₀ t s v_sub v j
  let S_self : Finset (Fin L) := univ.filter fun j : Fin L =>
    isSubwindowUseCand M L R₀ t s v_sub u j ∧
      (s u ≤ t + j.val ∧
        if h : a₀ + (t + j.val - s u) < n then env (z u) ⟨a₀ + (t + j.val - s u), h⟩ = true else false)
  have hsub : S_all ⊆ S_sup ∪ S_oth ∪ S_self := by
    intro j hj
    have htrue : subwindowAggWord a b a₀ R₀ t s y env z r_sub j = true := (mem_filter.mp hj).2
    dsimp only [subwindowAggWord, aggEnv, subwindowSelector] at htrue
    split_ifs at htrue with hne
    · let u' : Fin M := (univ.filter fun u'' : Fin M => isSubwindowUseCand M L R₀ t s v_sub u'' j).min' hne
      have hu'_cand : isSubwindowUseCand M L R₀ t s v_sub u' j :=
        (mem_filter.mp (Finset.min'_mem _ hne)).2
      dsimp only at htrue
      change packSubwindowEnv a₀ t s env z (finProdFinEquiv (u', j)) = true at htrue
      rw [packSubwindowEnv_finProd] at htrue
      by_cases hu : u' = u
      · refine mem_union_right _ (mem_filter.mpr ⟨mem_univ j, ?_, ?_⟩)
        · rwa [← hu]
        · rw [hu] at htrue
          by_cases h1 : s u ≤ t + j.val ∧ a₀ + (t + j.val - s u) < n
          · rw [dif_pos h1] at htrue
            exact ⟨h1.1, by rw [dif_pos h1.2]; exact htrue⟩
          · rw [dif_neg h1] at htrue
            cases htrue
      · refine mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨u', mem_erase.mpr ⟨hu, mem_univ _⟩,
          mem_filter.mpr ⟨mem_univ j, hu'_cand⟩⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ j, htrue⟩))
  have hcard_self : S_self.card ≤ min (subwindowUseCandCount a b a₀ M L R₀ t s y z u)
      (copySubwindowExcCount a₀ n L t env (s u) (z u)) := by
    refine le_min ?_ ?_
    · exact card_le_card fun j hj => mem_filter.mpr ⟨mem_univ j, (mem_filter.mp hj).2.1⟩
    · exact card_le_card fun j hj => mem_filter.mpr ⟨mem_univ j, (mem_filter.mp hj).2.2⟩
  have hcard_oth : S_oth.card ≤ ∑ v ∈ univ.erase u, subwindowUseCandCount a b a₀ M L R₀ t s y z v :=
    card_biUnion_le
  change S_all.card ≤ _
  calc
    S_all.card ≤ (S_sup ∪ S_oth ∪ S_self).card := card_le_card hsub
    _ ≤ (S_sup ∪ S_oth).card + S_self.card := card_union_le _ _
    _ ≤ S_sup.card + S_oth.card + S_self.card := Nat.add_le_add_right (card_union_le _ _) _
    _ ≤ S_sup.card + (∑ v ∈ univ.erase u, subwindowUseCandCount a b a₀ M L R₀ t s y z v) +
          min (subwindowUseCandCount a b a₀ M L R₀ t s y z u)
              (copySubwindowExcCount a₀ n L t env (s u) (z u)) := by omega

/-- Helper: `shiftedDigit` of the rebased error equals `shiftedMacroError`. -/
theorem shiftedDigit_rebase_eq_shiftedMacroError {a b a₀ s : ℕ} {α x : ℝ} (j : ℕ) :
    shiftedDigit s (error a b (rounded ((b : ℝ) / a) α (((b : ℝ) / a) ^ a₀ * x))) j =
      shiftedMacroError a b a₀ s (rounded ((b : ℝ) / a) α x) j := by
  unfold shiftedDigit shiftedMacroError
  split_ifs with h
  · rfl
  · have hreb (k : ℕ) : rounded ((b : ℝ) / a) α (((b : ℝ) / a) ^ a₀ * x) k =
        rounded ((b : ℝ) / a) α x (a₀ + k) := by
      unfold rounded; congr 1; rw [pow_add]; ring
    unfold error
    rw [hreb (j - s + 1), hreb (j - s), Nat.add_assoc]

/-! ### Part 5: Macro-window Term 3 upper bound (Equation (57) pre-global form) -/

/-- Helper: integer embedding `ℕ ↪ ℤ` for shift-overlap arrays. -/
private def natToIntEmb3 : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩

/-- **Macro-window Term 3 bound (Section 14.6, pre-global form)**:
On a macro-window `[a₀, a₀ + m)` conditioned on past `h₀` at time `a₀`, after averaging
over offsets `r ∈ range L` and independent shifts `s ∈ shiftConfigurations ell M`, the
Term 3 contribution (sum of bad-window conditional cross-entropies) is bounded by:
1. Truncation loss `M * E[∑_{i ∈ [a₀, a₀ + m)} (l_i - l_i*)]`,
2. Supplement large deviation `M * exp(-binaryKL p₀ (d₀/4) * L) * H_bar`,
3. Distinct-copy overlap `(12 * R₀ / d₀) * (M * (M - 1) / (ell + 1)) * H_bar * k_bar`
   (note `1 / L` cancels completely!),
4. Shift-straddling boundary term `M * B * L`,
5. Light-info self-exception term `(2 * δ * R₀ / d₀) * M * k_bar`,
6. Heavy-info self-exception term `M * B * L * E[macroMaxExceptionCard ... (d₀ / 4) δ L a₀ m]`
   (completely independent of shift `s` and offset `r`, ready for Audit §3.2 global aggregation!). -/
theorem macro_offsetAvg_term3_le {Ω : Type*}
    {a b a₀ n m ell M R₀ L K : ℕ}
    (ham : a₀ + m ≤ n) (hL : 0 < L)
    {d₀ p₀ δ B : ℝ} (hp₀ : 0 < p₀) (hp₀d : p₀ < d₀ / 4) (hd₀ : d₀ < 1)
    (hδ : 0 < δ) (hB : 0 ≤ B)
    (α : ℝ)
    (F_orig : Finset Ω) (p_orig x : Ω → ℝ) (env : Ω → Fin n → Bool)
    (hp : ∀ w ∈ F_orig, 0 ≤ p_orig w)
    (h₀ : ℤ × (Fin a₀ → ℤ))
    (hm₀ : 0 < ∑ u ∈ F_orig.filter (fun u =>
      (rounded ((b : ℝ) / a) α (x u) 0, errorHistory a b (rounded ((b : ℝ) / a) α (x u)) a₀) = h₀),
      p_orig u) :
    let β := (b : ℝ) / a
    let y (w : Ω) := rounded β α (x w)
    let e' (w : Ω) := error a b (rounded β α (β ^ a₀ * x w))
    let hist0 (u : Ω) := (y u 0, errorHistory a b (y u) a₀)
    let F_macro := F_orig.filter (fun u => hist0 u = h₀)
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
    let N_bar := ∑ w ∈ F_macro, q_macro w *
      (macroMaxExceptionCard a b n K B F_orig p_orig y (env w) (d₀ / 4) δ L a₀ m w : ℝ)
    meanShifts ell M (fun s =>
      (∑ r ∈ range L, ∑ t ∈ offsetWindowStarts m L r,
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
            Q_aug p * (-Real.log (outputMass P_H Q_H subErr (subErr p.1)))) / (L : ℝ)) ≤
      (M : ℝ) * L_bar +
      (M : ℝ) * Real.exp (-binaryKL p₀ (d₀ / 4) * (L : ℝ)) * H_bar +
      (12 * (R₀ : ℝ) / d₀) * ((M : ℝ) * ((M : ℝ) - 1) / ((ell : ℝ) + 1)) * H_bar * k_bar +
      (M : ℝ) * B * (L : ℝ) +
      (2 * δ * (R₀ : ℝ) / d₀) * ((M : ℝ) * k_bar) +
      (M : ℝ) * B * (L : ℝ) * N_bar := by
  dsimp only
  let β := (b : ℝ) / a
  let y (w : Ω) := rounded β α (x w)
  let e' (w : Ω) := error a b (rounded β α (β ^ a₀ * x w))
  let hist0 (u : Ω) := (y u 0, errorHistory a b (y u) a₀)
  let F_macro := F_orig.filter (fun u => hist0 u = h₀)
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
  let N_bar := ∑ w ∈ F_macro, q_macro w *
    (macroMaxExceptionCard a b n K B F_orig p_orig y (env w) (d₀ / 4) δ L a₀ m w : ℝ)
  have hLposR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hd₀_pos : 0 < d₀ := by linarith
  have hd₀4_lt1 : d₀ / 4 < 1 := by linarith
  have hp₀1 : p₀ < 1 := by linarith
  have hπL_pos (r_sub : Fin L → Bool) : 0 < bernoulliProductMass p₀ L r_sub :=
    bernoulliProductMass_pos hp₀ hp₀1 L r_sub
  have hπL_sum : ∑ r_sub : Fin L → Bool, bernoulliProductMass p₀ L r_sub = 1 :=
    sum_bernoulliProductMass p₀ L
  have hq : ∀ w ∈ F_macro, 0 ≤ q_macro w := fun w hw =>
    div_nonneg (hp w (mem_filter.mp hw).1) hm₀.le
  have hq₁ : ∑ w ∈ F_macro, q_macro w = 1 := by
    dsimp only [q_macro]; rw [← sum_div, div_self hm₀.ne']
  have hQ (z : Fin M → Ω) (hz : z ∈ P) : 0 ≤ Q z := prodMass_nonneg F_macro q_macro hq hz
  have hQ₁ : ∑ z ∈ P, Q z = 1 := (sum_prodMass F_macro q_macro).trans (by rw [hq₁, one_pow])
  have hsum_copies (f : Ω → ℝ) :
      (∑ z ∈ P, Q z * ∑ u : Fin M, f (z u)) = (M : ℝ) * ∑ w ∈ F_macro, q_macro w * f w :=
    sum_prodMass_mul_sum_coord F_macro q_macro hq₁ f
  -- Useful abbreviations for pre-shift nonnegative arrays on `D = range m`.
  let D : Finset ℤ := (range m).map natToIntEmb3
  let A_info (w : Ω) (i : ℤ) : ℝ := truncSelfInfo a b n K B F_orig p_orig y (a₀ + i.toNat) w
  let B_cand (w : Ω) (j : ℤ) : ℝ := preShiftUseCandBit a b a₀ m R₀ (y w) j.toNat
  have hA_nonneg (w : Ω) (i : ℤ) : 0 ≤ A_info w i :=
    truncSelfInfo_nonneg a b n K hB F_orig p_orig y hp _ w
  have hB_nonneg (w : Ω) (j : ℤ) : 0 ≤ B_cand w j := by
    dsimp only [B_cand, preShiftUseCandBit]; split_ifs <;> norm_num
  -- Fixed-shift `s` upper bound, leaving only the `shiftedOverlap` term depending on `s`.
  let V_ov (s : Fin M → ℕ) : ℝ :=
    ∑ z ∈ P, Q z * ∑ u : Fin M, ∑ v ∈ univ.erase u,
      shiftedOverlap D D (A_info (z u)) (B_cand (z v)) (s u) (s v) L
  have hfixed (s : Fin M → ℕ) (_ : s ∈ shiftConfigurations ell M) :
      ((∑ r ∈ range L, ∑ t ∈ offsetWindowStarts m L r,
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
            Q_aug p * (-Real.log (outputMass P_H Q_H subErr (subErr p.1)))) / (L : ℝ)) ≤
      (M : ℝ) * L_bar +
      (M : ℝ) * Real.exp (-binaryKL p₀ (d₀ / 4) * (L : ℝ)) * H_bar +
      (4 / (d₀ * (L : ℝ))) * V_ov s +
      (M : ℝ) * B * (L : ℝ) +
      (2 * δ * (R₀ : ℝ) / d₀) * ((M : ℝ) * k_bar) +
      (M : ℝ) * B * (L : ℝ) * N_bar := by
    -- Prove the same upper bound for EVERY single offset `r ∈ range L`, then average over `r`!
    have hstep_r (r : ℕ) :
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
              Q_aug p * (-Real.log (outputMass P_H Q_H subErr (subErr p.1)))) ≤
        (M : ℝ) * L_bar +
        (M : ℝ) * Real.exp (-binaryKL p₀ (d₀ / 4) * (L : ℝ)) * H_bar +
        (4 / (d₀ * (L : ℝ))) * V_ov s +
        (M : ℝ) * B * (L : ℝ) +
        (2 * δ * (R₀ : ℝ) / d₀) * ((M : ℝ) * k_bar) +
        (M : ℝ) * B * (L : ℝ) * N_bar := by
      -- Step 1: Rewrite the `hv` sum for each `t` via `neg_log_subwindow_eq_sum_selfInfo`.
      have hrew_t (t : ℕ) :
          (let subHist (z : Fin M → Ω) (u : Fin M) (j : Fin t) := shiftedDigit (s u) (e' (z u)) j.val
           let subErr (z : Fin M → Ω) (u : Fin M) (j : Fin L) := shiftedDigit (s u) (e' (z u)) (t + j.val)
           let W_sub (p : (Fin M → Ω) × (Fin L → Bool)) := subwindowAggWord a b a₀ R₀ t s y env p.1 p.2
           ∑ hv ∈ P.image subHist,
             let P_H := P.filter (fun z => subHist z = hv)
             let m_H := ∑ z ∈ P_H, Q z
             let Q_H (z : Fin M → Ω) := Q z / m_H
             let P_H_aug := P_H ×ˢ (univ : Finset (Fin L → Bool))
             let Q_aug (p : (Fin M → Ω) × (Fin L → Bool)) := Q p.1 * bernoulliProductMass p₀ L p.2
             ∑ p ∈ P_H_aug.filter (fun p => ¬ (wordTrueFrac (W_sub p) ≤ d₀)),
               Q_aug p * (-Real.log (outputMass P_H Q_H subErr (subErr p.1)))) =
          ∑ z ∈ P, Q z * ∑ r_sub : Fin L → Bool, bernoulliProductMass p₀ L r_sub *
            if d₀ < wordTrueFrac (subwindowAggWord a b a₀ R₀ t s y env z r_sub) then
              ∑ u : Fin M, ∑ i ∈ Ico (a₀ + (t - s u)) (a₀ + (t + L - s u)),
                selfInfo a b F_orig p_orig y i (z u)
            else 0 := by
        dsimp only
        let subHist (z : Fin M → Ω) (u : Fin M) (j : Fin t) := shiftedDigit (s u) (e' (z u)) j.val
        let subErr (z : Fin M → Ω) (u : Fin M) (j : Fin L) := shiftedDigit (s u) (e' (z u)) (t + j.val)
        let W_sub (p : (Fin M → Ω) × (Fin L → Bool)) := subwindowAggWord a b a₀ R₀ t s y env p.1 p.2
        have hhist_eq : subHist = fun z u (j : Fin t) => shiftedMacroError a b a₀ (s u) (y (z u)) j.val := by
          funext z u j; exact shiftedDigit_rebase_eq_shiftedMacroError j.val
        have herr_eq : subErr = fun z u (j : Fin L) => shiftedMacroError a b a₀ (s u) (y (z u)) (t + j.val) := by
          funext z u j; exact shiftedDigit_rebase_eq_shiftedMacroError (t + j.val)
        have hfib_eq (hv : Fin M → Fin t → ℤ) :
            (let P_H := P.filter (fun z => subHist z = hv)
             let m_H := ∑ z ∈ P_H, Q z
             let Q_H (z : Fin M → Ω) := Q z / m_H
             let P_H_aug := P_H ×ˢ (univ : Finset (Fin L → Bool))
             let Q_aug (p : (Fin M → Ω) × (Fin L → Bool)) := Q p.1 * bernoulliProductMass p₀ L p.2
             ∑ p ∈ P_H_aug.filter (fun p => ¬ (wordTrueFrac (W_sub p) ≤ d₀)),
               Q_aug p * (-Real.log (outputMass P_H Q_H subErr (subErr p.1)))) =
            ∑ z ∈ P.filter (fun z => subHist z = hv), Q z * ∑ r_sub : Fin L → Bool,
              bernoulliProductMass p₀ L r_sub *
                if d₀ < wordTrueFrac (subwindowAggWord a b a₀ R₀ t s y env z r_sub) then
                  ∑ u : Fin M, ∑ i ∈ Ico (a₀ + (t - s u)) (a₀ + (t + L - s u)),
                    selfInfo a b F_orig p_orig y i (z u)
                else 0 := by
          dsimp only
          rw [sum_filter, sum_product]
          refine sum_congr rfl fun z hz => ?_
          rw [mul_sum]
          refine sum_congr rfl fun r_sub _ => ?_
          simp only [not_le]
          by_cases hbad : d₀ < wordTrueFrac (W_sub (z, r_sub))
          · rw [if_pos hbad, if_pos hbad]
            by_cases hQz : Q z = 0
            · simp [hQz]
            · have hQz_pos : 0 < Q z := lt_of_le_of_ne (hQ z (mem_filter.mp hz).1) (Ne.symm hQz)
              have hchain := neg_log_subwindow_eq_sum_selfInfo (L := L) a b F_orig p_orig y hp a₀ h₀ s hv z
                (by rwa [← hhist_eq]) hQz_pos
              rw [← hhist_eq, ← herr_eq] at hchain
              rw [hchain]; ring
          · rw [if_neg hbad, if_neg hbad, mul_zero, mul_zero]
        exact (sum_congr rfl fun hv _ => hfib_eq hv).trans
          (sum_fiberwise_of_maps_to (fun z hz => mem_image_of_mem subHist hz) _)
      simp_rw [hrew_t]
      -- Swap `∑ t` inside `∑ z ∈ P, Q z * ...` and prove the bound pointwise for each `z ∈ P`!
      rw [sum_comm]
      have hpull_z (z : Fin M → Ω) :
          (∑ t ∈ offsetWindowStarts m L r, Q z * ∑ r_sub : Fin L → Bool,
            bernoulliProductMass p₀ L r_sub *
              if d₀ < wordTrueFrac (subwindowAggWord a b a₀ R₀ t s y env z r_sub) then
                ∑ u : Fin M, ∑ i ∈ Ico (a₀ + (t - s u)) (a₀ + (t + L - s u)),
                  selfInfo a b F_orig p_orig y i (z u)
              else 0) =
          Q z * ∑ u : Fin M, ∑ t ∈ offsetWindowStarts m L r, ∑ r_sub : Fin L → Bool,
            bernoulliProductMass p₀ L r_sub *
              if d₀ < wordTrueFrac (subwindowAggWord a b a₀ R₀ t s y env z r_sub) then
                ∑ i ∈ Ico (a₀ + (t - s u)) (a₀ + (t + L - s u)),
                  selfInfo a b F_orig p_orig y i (z u)
              else 0 := by
        rw [← mul_sum]
        congr 1
        have hswap_t (t : ℕ) :
            (∑ r_sub : Fin L → Bool, bernoulliProductMass p₀ L r_sub *
              if d₀ < wordTrueFrac (subwindowAggWord a b a₀ R₀ t s y env z r_sub) then
                ∑ u : Fin M, ∑ i ∈ Ico (a₀ + (t - s u)) (a₀ + (t + L - s u)),
                  selfInfo a b F_orig p_orig y i (z u)
              else 0) =
            ∑ u : Fin M, ∑ r_sub : Fin L → Bool, bernoulliProductMass p₀ L r_sub *
              if d₀ < wordTrueFrac (subwindowAggWord a b a₀ R₀ t s y env z r_sub) then
                ∑ i ∈ Ico (a₀ + (t - s u)) (a₀ + (t + L - s u)),
                  selfInfo a b F_orig p_orig y i (z u)
              else 0 := by
          have hinner (r_sub : Fin L → Bool) :
              bernoulliProductMass p₀ L r_sub *
                (if d₀ < wordTrueFrac (subwindowAggWord a b a₀ R₀ t s y env z r_sub) then
                  ∑ u : Fin M, ∑ i ∈ Ico (a₀ + (t - s u)) (a₀ + (t + L - s u)),
                    selfInfo a b F_orig p_orig y i (z u)
                else 0) =
              ∑ u : Fin M, bernoulliProductMass p₀ L r_sub *
                (if d₀ < wordTrueFrac (subwindowAggWord a b a₀ R₀ t s y env z r_sub) then
                  ∑ i ∈ Ico (a₀ + (t - s u)) (a₀ + (t + L - s u)),
                    selfInfo a b F_orig p_orig y i (z u)
                else 0) := by
            split_ifs <;> simp [mul_sum]
          simp_rw [hinner]
          exact sum_comm
        simp_rw [hswap_t]
        exact sum_comm
      simp_rw [hpull_z]
      -- Helper: disjointness of `offsetWindowStarts m L r` implies pairwise disjointness
      -- of `Ico (a₀ + (t - su)) (a₀ + (t + L - su)) ⊆ Ico a₀ (a₀ + m)`.
      have hdisj_starts (t₁ t₂ : ℕ) (ht₁ : t₁ ∈ offsetWindowStarts m L r)
          (ht₂ : t₂ ∈ offsetWindowStarts m L r) (hne : t₁ ≠ t₂) :
          t₁ + L ≤ t₂ ∨ t₂ + L ≤ t₁ := by
        unfold offsetWindowStarts at ht₁ ht₂
        obtain ⟨k₁, _, rfl⟩ := mem_image.mp ht₁
        obtain ⟨k₂, _, rfl⟩ := mem_image.mp ht₂
        have hk : k₁ ≠ k₂ := fun h => hne (by rw [h])
        rcases lt_or_gt_of_ne hk with hlt | hgt
        · left; nlinarith
        · right; nlinarith
      have hsum_Ico_starts (su : ℕ) (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) :
          (∑ t ∈ offsetWindowStarts m L r,
            ∑ i ∈ Ico (a₀ + (t - su)) (a₀ + (t + L - su)), g i) ≤
          ∑ i ∈ Ico a₀ (a₀ + m), g i := by
        have hpw : ((offsetWindowStarts m L r : Set ℕ)).PairwiseDisjoint
            (fun t => Ico (a₀ + (t - su)) (a₀ + (t + L - su))) := by
          intro t₁ ht₁ t₂ ht₂ hne
          change Disjoint (Ico (a₀ + (t₁ - su)) (a₀ + (t₁ + L - su)))
            (Ico (a₀ + (t₂ - su)) (a₀ + (t₂ + L - su)))
          rw [Finset.disjoint_left]
          intro i hi₁ hi₂
          rw [mem_Ico] at hi₁ hi₂
          rcases hdisj_starts t₁ t₂ ht₁ ht₂ hne with h | h <;> omega
        rw [← sum_biUnion hpw]
        refine sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => hg i
        intro i hi
        obtain ⟨t, ht, hit⟩ := mem_biUnion.mp hi
        have htL := offsetWindowStarts_subset t ht
        rw [mem_Ico] at hit ⊢
        omega
      -- Main copy-wise bound for fixed `z ∈ P` and `u : Fin M`.
      have hcopy_bd (z : Fin M → Ω) (u : Fin M) :
          (∑ t ∈ offsetWindowStarts m L r, ∑ r_sub : Fin L → Bool,
            bernoulliProductMass p₀ L r_sub *
              if d₀ < wordTrueFrac (subwindowAggWord a b a₀ R₀ t s y env z r_sub) then
                ∑ i ∈ Ico (a₀ + (t - s u)) (a₀ + (t + L - s u)),
                  selfInfo a b F_orig p_orig y i (z u)
              else 0) ≤
          (∑ i ∈ Ico a₀ (a₀ + m),
            (selfInfo a b F_orig p_orig y i (z u) - truncSelfInfo a b n K B F_orig p_orig y i (z u))) +
          Real.exp (-binaryKL p₀ (d₀ / 4) * (L : ℝ)) *
            (∑ i ∈ Ico a₀ (a₀ + m), truncSelfInfo a b n K B F_orig p_orig y i (z u)) +
          (4 / (d₀ * (L : ℝ))) * ∑ v ∈ univ.erase u,
            shiftedOverlap D D (A_info (z u)) (B_cand (z v)) (s u) (s v) L +
          B * (L : ℝ) +
          (2 * δ * (R₀ : ℝ) / d₀) * (eventCount a b (y (z u)) a₀ m : ℝ) +
          B * (L : ℝ) *
            (macroMaxExceptionCard a b n K B F_orig p_orig y (env (z u)) (d₀ / 4) δ L a₀ m (z u) : ℝ) := by
        let H_star (t : ℕ) : ℝ :=
          ∑ i ∈ Ico (a₀ + (t - s u)) (a₀ + (t + L - s u)),
            truncSelfInfo a b n K B F_orig p_orig y i (z u)
        let L_loss (t : ℕ) : ℝ :=
          ∑ i ∈ Ico (a₀ + (t - s u)) (a₀ + (t + L - s u)),
            (selfInfo a b F_orig p_orig y i (z u) - truncSelfInfo a b n K B F_orig p_orig y i (z u))
        let A_cnt (t : ℕ) (v : Fin M) : ℕ := subwindowUseCandCount a b a₀ M L R₀ t s y z v
        let E_cnt (t : ℕ) : ℕ := copySubwindowExcCount a₀ n L t env (s u) (z u)
        have hH_nn (t : ℕ) : 0 ≤ H_star t :=
          sum_nonneg fun i _ => truncSelfInfo_nonneg a b n K hB F_orig p_orig y hp i (z u)
        have hL_nn (t : ℕ) : 0 ≤ L_loss t :=
          sum_nonneg fun i _ => sub_nonneg.mpr (truncSelfInfo_le_selfInfo a b n K B F_orig p_orig y hp i (z u))
        have hH_le_BL (t : ℕ) : H_star t ≤ B * (L : ℝ) := by
          have h1 : H_star t ≤ ∑ _i ∈ Ico (a₀ + (t - s u)) (a₀ + (t + L - s u)), B :=
            sum_le_sum fun i _ => truncSelfInfo_le_bound a b n K hB F_orig p_orig y i (z u)
          rw [sum_const, nsmul_eq_mul, Nat.card_Ico] at h1
          have hcard : a₀ + (t + L - s u) - (a₀ + (t - s u)) ≤ L := by omega
          exact h1.trans (by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hB)
        have hsplit_self (t : ℕ) :
            (∑ i ∈ Ico (a₀ + (t - s u)) (a₀ + (t + L - s u)),
              selfInfo a b F_orig p_orig y i (z u)) = L_loss t + H_star t := by
          dsimp only [L_loss, H_star]
          rw [← sum_add_distrib]
          exact sum_congr rfl fun i _ => by ring
        -- Pointwise inequality for each `(t, r_sub)`.
        have hpt_tr (t : ℕ) (ht : t ∈ offsetWindowStarts m L r) (r_sub : Fin L → Bool) :
            (if d₀ < wordTrueFrac (subwindowAggWord a b a₀ R₀ t s y env z r_sub) then
              ∑ i ∈ Ico (a₀ + (t - s u)) (a₀ + (t + L - s u)),
                selfInfo a b F_orig p_orig y i (z u)
            else 0) ≤
            L_loss t +
            (if (d₀ / 4) * (L : ℝ) ≤ ((univ.filter fun j : Fin L => r_sub j = true).card : ℝ)
             then H_star t else 0) +
            (4 / (d₀ * (L : ℝ))) * ∑ v ∈ univ.erase u, H_star t * (A_cnt t v : ℝ) +
            (if t < s u ∧ s u < t + L then B * (L : ℝ) else 0) +
            (2 * δ / d₀) * (A_cnt t u : ℝ) +
            (if s u ≤ t ∧ isExceptionInterval a b n K B F_orig p_orig y (env (z u))
                (d₀ / 4) δ (a₀ + (t - s u)) L (z u)
             then B * (L : ℝ) else 0) := by
          have htL := offsetWindowStarts_subset t ht
          have ht1 : 0 ≤ (if (d₀ / 4) * (L : ℝ) ≤ ((univ.filter fun j : Fin L => r_sub j = true).card : ℝ)
              then H_star t else 0) := by split_ifs; exacts [hH_nn t, le_rfl]
          have ht2 : 0 ≤ (4 / (d₀ * (L : ℝ))) * ∑ v ∈ univ.erase u, H_star t * (A_cnt t v : ℝ) :=
            mul_nonneg (by positivity) (sum_nonneg fun v _ => mul_nonneg (hH_nn t) (Nat.cast_nonneg _))
          have ht3 : 0 ≤ (if t < s u ∧ s u < t + L then B * (L : ℝ) else 0) := by
            split_ifs; exacts [mul_nonneg hB hLposR.le, le_rfl]
          have ht4 : 0 ≤ (2 * δ / d₀) * (A_cnt t u : ℝ) := by positivity
          have ht5 : 0 ≤ (if s u ≤ t ∧ isExceptionInterval a b n K B F_orig p_orig y (env (z u))
              (d₀ / 4) δ (a₀ + (t - s u)) L (z u) then B * (L : ℝ) else 0) := by
            split_ifs; exacts [mul_nonneg hB hLposR.le, le_rfl]
          by_cases hbad : d₀ < wordTrueFrac (subwindowAggWord a b a₀ R₀ t s y env z r_sub)
          · rw [if_pos hbad, hsplit_self t]
            have hcnt_gt : d₀ * (L : ℝ) <
                ((univ.filter fun j : Fin L => subwindowAggWord a b a₀ R₀ t s y env z r_sub j = true).card : ℝ) := by
              unfold wordTrueFrac at hbad
              exact (lt_div_iff₀ hLposR).mp hbad
            have hcnt_le := card_true_subwindowAggWord_le a b a₀ n M L R₀ t s y env z r_sub u
            have hcnt_leR :
                ((univ.filter fun j : Fin L => subwindowAggWord a b a₀ R₀ t s y env z r_sub j = true).card : ℝ) ≤
                ((univ.filter fun j : Fin L => r_sub j = true).card : ℝ) +
                (∑ v ∈ univ.erase u, (A_cnt t v : ℝ)) +
                ((min (A_cnt t u) (E_cnt t) : ℕ) : ℝ) := by
              have hcast :
                  (((univ.filter fun j : Fin L => subwindowAggWord a b a₀ R₀ t s y env z r_sub j = true).card : ℕ) : ℝ) ≤
                  (((univ.filter fun j : Fin L => r_sub j = true).card +
                    (∑ v ∈ univ.erase u, A_cnt t v) + min (A_cnt t u) (E_cnt t) : ℕ) : ℝ) := by
                exact_mod_cast hcnt_le
              simpa only [Nat.cast_add, Nat.cast_sum] using hcast
            -- Case split on which of the 3 summands exceeds its threshold.
            by_cases hsup : (d₀ / 4) * (L : ℝ) ≤ ((univ.filter fun j : Fin L => r_sub j = true).card : ℝ)
            · rw [if_pos hsup]; linarith
            · by_cases hoth : (d₀ / 4) * (L : ℝ) ≤ ∑ v ∈ univ.erase u, (A_cnt t v : ℝ)
              · have hH_oth : H_star t ≤ (4 / (d₀ * (L : ℝ))) * ∑ v ∈ univ.erase u, H_star t * (A_cnt t v : ℝ) := by
                  rw [← mul_sum]
                  have h1 : 1 ≤ (4 / (d₀ * (L : ℝ))) * ∑ v ∈ univ.erase u, (A_cnt t v : ℝ) := by
                    rw [div_mul_eq_mul_div, one_le_div (mul_pos hd₀_pos hLposR)]
                    linarith
                  calc
                    H_star t = 1 * H_star t := (one_mul _).symm
                    _ ≤ ((4 / (d₀ * (L : ℝ))) * ∑ v ∈ univ.erase u, (A_cnt t v : ℝ)) * H_star t :=
                      mul_le_mul_of_nonneg_right h1 (hH_nn t)
                    _ = (4 / (d₀ * (L : ℝ))) * (H_star t * ∑ v ∈ univ.erase u, (A_cnt t v : ℝ)) := by ring
                linarith
              · -- Self copy `u` has `(d₀ / 2) * L < min (A_cnt t u) (E_cnt t)`.
                push Not at hsup hoth
                have hmin_gt : (d₀ / 2) * (L : ℝ) < ((min (A_cnt t u) (E_cnt t) : ℕ) : ℝ) := by linarith
                have hAu_gt : (d₀ / 2) * (L : ℝ) < (A_cnt t u : ℝ) :=
                  lt_of_lt_of_le hmin_gt (by exact_mod_cast Nat.min_le_left _ _)
                have hEu_gt : (d₀ / 2) * (L : ℝ) < (E_cnt t : ℝ) :=
                  lt_of_lt_of_le hmin_gt (by exact_mod_cast Nat.min_le_right _ _)
                by_cases hstr : t < s u
                · have hEu_pos : 0 < E_cnt t := by
                    by_contra h0
                    have h0' : E_cnt t = 0 := Nat.eq_zero_of_not_pos h0
                    rw [h0', Nat.cast_zero] at hEu_gt
                    have : 0 < (d₀ / 2) * (L : ℝ) := by positivity
                    linarith
                  obtain ⟨j, hj⟩ := card_pos.mp hEu_pos
                  have hsu_lt : s u < t + L := by
                    have h1 := (mem_filter.mp hj).2.1
                    omega
                  have hterm_str : (if t < s u ∧ s u < t + L then B * (L : ℝ) else 0) = B * (L : ℝ) :=
                    if_pos ⟨hstr, hsu_lt⟩
                  rw [hterm_str]
                  linarith [hH_le_BL t]
                · push Not at hstr
                  by_cases hlight : H_star t < δ * (L : ℝ)
                  · have hH_light : H_star t ≤ (2 * δ / d₀) * (A_cnt t u : ℝ) := by
                      have h1 : (L : ℝ) ≤ (2 / d₀) * (A_cnt t u : ℝ) := by
                        rw [div_mul_eq_mul_div, le_div_iff₀ hd₀_pos]; linarith
                      calc
                        H_star t ≤ δ * (L : ℝ) := hlight.le
                        _ ≤ δ * ((2 / d₀) * (A_cnt t u : ℝ)) := mul_le_mul_of_nonneg_left h1 hδ.le
                        _ = (2 * δ / d₀) * (A_cnt t u : ℝ) := by ring
                    linarith
                  · push Not at hlight
                    -- Heavy self-exception interval `[a₀ + (t - s u), a₀ + (t - s u) + L)`!
                    have hexc : isExceptionInterval a b n K B F_orig p_orig y (env (z u))
                        (d₀ / 4) δ (a₀ + (t - s u)) L (z u) := by
                      refine ⟨⟨by omega, ?_⟩, ?_⟩
                      · have hE_eq : envExceptionCount (env (z u)) (a₀ + (t - s u)) L = E_cnt t := by
                          unfold envExceptionCount E_cnt copySubwindowExcCount
                          refine card_bij (fun j hj => ⟨j, mem_range.mp (mem_filter.mp hj).1⟩) ?_ ?_ ?_
                          · intro j hj
                            have hjL := mem_range.mp (mem_filter.mp hj).1
                            have hj2 := (mem_filter.mp hj).2
                            have hidx : a₀ + (t - s u) + j = a₀ + (t + j - s u) := by omega
                            rw [hidx] at hj2
                            exact mem_filter.mpr ⟨mem_univ _, by omega, hj2⟩
                          · intro _ _ _ _ heq; exact congrArg Fin.val heq
                          · intro j hj
                            have hj2 := (mem_filter.mp hj).2.2
                            refine ⟨j.val, mem_filter.mpr ⟨mem_range.mpr j.isLt, ?_⟩, Fin.eta j j.isLt⟩
                            have hidx : a₀ + (t - s u) + j.val = a₀ + (t + j.val - s u) := by omega
                            rwa [hidx]
                        rw [hE_eq]
                        have : (d₀ / 4) * (L : ℝ) ≤ (d₀ / 2) * (L : ℝ) := by nlinarith
                        linarith
                      · unfold hasHeavyInfo
                        have hsum_eq : (∑ j ∈ range L, truncSelfInfo a b n K B F_orig p_orig y
                            (a₀ + (t - s u) + j) (z u)) = H_star t := by
                          dsimp only [H_star]
                          have htop : a₀ + (t + L - s u) = a₀ + (t - s u) + L := by omega
                          rw [htop, sum_Ico_eq_sum_range, add_tsub_cancel_left]
                        rwa [hsum_eq]
                    have hterm_exc : (if s u ≤ t ∧ isExceptionInterval a b n K B F_orig p_orig y (env (z u))
                        (d₀ / 4) δ (a₀ + (t - s u)) L (z u) then B * (L : ℝ) else 0) = B * (L : ℝ) :=
                      if_pos ⟨hstr, hexc⟩
                    rw [hterm_exc]
                    linarith [hH_le_BL t]
          · rw [if_neg hbad]
            linarith [hL_nn t]
        -- Average `hpt_tr` over `r_sub` using `bernoulli_single_block_exception_le`.
        have havg_t (t : ℕ) (ht : t ∈ offsetWindowStarts m L r) :
            (∑ r_sub : Fin L → Bool, bernoulliProductMass p₀ L r_sub *
              if d₀ < wordTrueFrac (subwindowAggWord a b a₀ R₀ t s y env z r_sub) then
                ∑ i ∈ Ico (a₀ + (t - s u)) (a₀ + (t + L - s u)),
                  selfInfo a b F_orig p_orig y i (z u)
              else 0) ≤
            L_loss t +
            Real.exp (-binaryKL p₀ (d₀ / 4) * (L : ℝ)) * H_star t +
            (4 / (d₀ * (L : ℝ))) * ∑ v ∈ univ.erase u, H_star t * (A_cnt t v : ℝ) +
            (if t < s u ∧ s u < t + L then B * (L : ℝ) else 0) +
            (2 * δ / d₀) * (A_cnt t u : ℝ) +
            (if s u ≤ t ∧ isExceptionInterval a b n K B F_orig p_orig y (env (z u))
                (d₀ / 4) δ (a₀ + (t - s u)) L (z u)
             then B * (L : ℝ) else 0) := by
          have h1 := sum_le_sum fun r_sub (_ : r_sub ∈ (univ : Finset (Fin L → Bool))) =>
            mul_le_mul_of_nonneg_left (hpt_tr t ht r_sub) (hπL_pos r_sub).le
          simp only [mul_add, sum_add_distrib, ← sum_mul, hπL_sum, one_mul] at h1
          have hsup_bd :
              (∑ r_sub : Fin L → Bool, bernoulliProductMass p₀ L r_sub *
                if (d₀ / 4) * (L : ℝ) ≤ ((univ.filter fun j : Fin L => r_sub j = true).card : ℝ)
                then H_star t else 0) ≤
              Real.exp (-binaryKL p₀ (d₀ / 4) * (L : ℝ)) * H_star t := by
            have heq : (∑ r_sub : Fin L → Bool, bernoulliProductMass p₀ L r_sub *
                if (d₀ / 4) * (L : ℝ) ≤ ((univ.filter fun j : Fin L => r_sub j = true).card : ℝ)
                then H_star t else 0) =
                (∑ r_sub : Fin L → Bool,
                  if (d₀ / 4) * (L : ℝ) ≤ ((univ.filter fun j : Fin L => r_sub j = true).card : ℝ)
                  then bernoulliProductMass p₀ L r_sub else 0) * H_star t := by
              rw [sum_mul]
              refine sum_congr rfl fun r_sub _ => by split_ifs <;> ring
            rw [heq]
            exact mul_le_mul_of_nonneg_right
              (bernoulli_single_block_exception_le hp₀ hp₀d hd₀4_lt1 L) (hH_nn t)
          linarith only [h1, hsup_bd]
        -- Sum over `t ∈ offsetWindowStarts m L r` and bound each of the 6 resulting sums!
        have hsum_t := sum_le_sum fun t ht => havg_t t ht
        simp only [sum_add_distrib, ← mul_sum] at hsum_t
        -- Term 1: truncation loss.
        have hb1 : (∑ t ∈ offsetWindowStarts m L r, L_loss t) ≤
            ∑ i ∈ Ico a₀ (a₀ + m),
              (selfInfo a b F_orig p_orig y i (z u) - truncSelfInfo a b n K B F_orig p_orig y i (z u)) :=
          hsum_Ico_starts (s u) _ fun i =>
            sub_nonneg.mpr (truncSelfInfo_le_selfInfo a b n K B F_orig p_orig y hp i (z u))
        -- Term 2: supplement large deviation.
        have hb2 : (∑ t ∈ offsetWindowStarts m L r, H_star t) ≤
            ∑ i ∈ Ico a₀ (a₀ + m), truncSelfInfo a b n K B F_orig p_orig y i (z u) :=
          hsum_Ico_starts (s u) _ fun i =>
            truncSelfInfo_nonneg a b n K hB F_orig p_orig y hp i (z u)
        -- Term 3: distinct-copy overlap (`∑ t, H_star t * A_cnt t v ≤ shiftedOverlap ...`).
        have hb3_v (v : Fin M) :
            (∑ t ∈ offsetWindowStarts m L r, H_star t * (A_cnt t v : ℝ)) ≤
            shiftedOverlap D D (A_info (z u)) (B_cand (z v)) (s u) (s v) L := by
          have hH_le (t : ℕ) (ht : t ∈ offsetWindowStarts m L r) :
              H_star t ≤ ∑ k ∈ range m,
                if t ≤ k + s u ∧ k + s u < t + L then A_info (z u) (k : ℤ) else 0 := by
            have htL := offsetWindowStarts_subset t ht
            dsimp only [H_star]
            rw [← sum_filter]
            have hinj : Set.InjOn (fun i => i - a₀) (↑(Ico (a₀ + (t - s u)) (a₀ + (t + L - s u))) : Set ℕ) := by
              intro i₁ hi₁ i₂ hi₂ heq
              rw [mem_coe, mem_Ico] at hi₁ hi₂
              dsimp only at heq; omega
            have hsub : (Ico (a₀ + (t - s u)) (a₀ + (t + L - s u))).image (fun i => i - a₀) ⊆
                (range m).filter (fun k => t ≤ k + s u ∧ k + s u < t + L) := by
              intro k hk
              obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
              rw [mem_Ico] at hi
              exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by omega⟩
            have heq_f : ∀ i ∈ Ico (a₀ + (t - s u)) (a₀ + (t + L - s u)),
                truncSelfInfo a b n K B F_orig p_orig y i (z u) =
                  A_info (z u) ((i - a₀ : ℕ) : ℤ) := by
              intro i hi
              rw [mem_Ico] at hi
              dsimp only [A_info]
              rw [Int.toNat_natCast, show a₀ + (i - a₀) = i by omega]
            rw [sum_congr rfl heq_f]
            have himg := sum_image (s := Ico (a₀ + (t - s u)) (a₀ + (t + L - s u)))
              (g := fun i : ℕ => i - a₀) (f := fun k : ℕ => A_info (z u) (k : ℤ)) hinj
            rw [← himg]
            exact sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hA_nonneg (z u) (k : ℤ)
          have hAv_le (t : ℕ) (ht : t ∈ offsetWindowStarts m L r) :
              (A_cnt t v : ℝ) ≤ ∑ k' ∈ range m,
                if t ≤ k' + s v ∧ k' + s v < t + L then B_cand (z v) (k' : ℤ) else 0 := by
            have htL := offsetWindowStarts_subset t ht
            let S_j : Finset (Fin L) := univ.filter fun j : Fin L =>
              isSubwindowUseCand M L R₀ t s
                (fun u' j' => shiftedMacroError a b a₀ (s u') (y (z u')) (t + j'.val)) v j
            have hinj : Set.InjOn (fun j : Fin L => t + j.val - s v) (↑S_j : Set (Fin L)) := by
              intro j₁ hj₁ j₂ hj₂ heq
              have h1 := (mem_filter.mp hj₁).2.1
              have h2 := (mem_filter.mp hj₂).2.1
              dsimp only at heq
              exact Fin.ext (by omega)
            have hsub : S_j.image (fun j : Fin L => t + j.val - s v) ⊆
                (range m).filter (fun k' => t ≤ k' + s v ∧ k' + s v < t + L ∧ B_cand (z v) (k' : ℤ) = 1) := by
              intro k' hk'
              obtain ⟨j, hj, rfl⟩ := mem_image.mp hk'
              have hcand := (mem_filter.mp hj).2
              have hsv : s v ≤ t + j.val := hcand.1
              obtain ⟨d, hdR, hdjL, hne⟩ := hcand.2
              refine mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by omega, ?_⟩
              dsimp only [B_cand, preShiftUseCandBit]
              rw [Int.toNat_natCast, if_pos]
              refine ⟨d, hdR, by omega, ?_⟩
              dsimp only [shiftedMacroError] at hne
              rw [if_neg (by omega)] at hne
              have hidx : a₀ + (t + j.val - s v + d) = a₀ + (t + (j.val + d) - s v) := by omega
              rwa [hidx]
            have hcard : (A_cnt t v : ℝ) = ∑ _k' ∈ S_j.image (fun j : Fin L => t + j.val - s v), (1 : ℝ) := by
              rw [sum_const, nsmul_eq_mul, mul_one, card_image_of_injOn hinj]; rfl
            rw [hcard, ← sum_filter]
            calc
              ∑ _k' ∈ S_j.image (fun j : Fin L => t + j.val - s v), (1 : ℝ)
                  = ∑ k' ∈ S_j.image (fun j : Fin L => t + j.val - s v), B_cand (z v) (k' : ℤ) :=
                sum_congr rfl fun k' hk' => ((mem_filter.mp (hsub hk')).2.2.2).symm
              _ ≤ ∑ k' ∈ (range m).filter (fun k' => t ≤ k' + s v ∧ k' + s v < t + L), B_cand (z v) (k' : ℤ) :=
                sum_le_sum_of_subset_of_nonneg (hsub.trans fun k' hk' =>
                  mem_filter.mpr ⟨(mem_filter.mp hk').1, (mem_filter.mp hk').2.1, (mem_filter.mp hk').2.2.1⟩)
                  fun k' _ _ => hB_nonneg (z v) (k' : ℤ)
          calc
            ∑ t ∈ offsetWindowStarts m L r, H_star t * (A_cnt t v : ℝ)
                ≤ ∑ t ∈ offsetWindowStarts m L r,
                    (∑ k ∈ range m, if t ≤ k + s u ∧ k + s u < t + L then A_info (z u) (k : ℤ) else 0) *
                    (∑ k' ∈ range m, if t ≤ k' + s v ∧ k' + s v < t + L then B_cand (z v) (k' : ℤ) else 0) :=
              sum_le_sum fun t ht => mul_le_mul (hH_le t ht) (hAv_le t ht) (Nat.cast_nonneg _)
                (sum_nonneg fun k _ => by split_ifs; exacts [hA_nonneg (z u) (k : ℤ), le_rfl])
            _ = ∑ k ∈ range m, ∑ k' ∈ range m,
                  ∑ t ∈ offsetWindowStarts m L r,
                    if (t ≤ k + s u ∧ k + s u < t + L) ∧ (t ≤ k' + s v ∧ k' + s v < t + L)
                    then A_info (z u) (k : ℤ) * B_cand (z v) (k' : ℤ) else 0 := by
              have hexp (t : ℕ) :
                  (∑ k ∈ range m, if t ≤ k + s u ∧ k + s u < t + L then A_info (z u) (k : ℤ) else 0) *
                  (∑ k' ∈ range m, if t ≤ k' + s v ∧ k' + s v < t + L then B_cand (z v) (k' : ℤ) else 0) =
                  ∑ k ∈ range m, ∑ k' ∈ range m,
                    if (t ≤ k + s u ∧ k + s u < t + L) ∧ (t ≤ k' + s v ∧ k' + s v < t + L)
                    then A_info (z u) (k : ℤ) * B_cand (z v) (k' : ℤ) else 0 := by
                rw [sum_mul_sum]
                refine sum_congr rfl fun k _ => sum_congr rfl fun k' _ => ?_
                by_cases h1 : t ≤ k + s u ∧ k + s u < t + L <;>
                  by_cases h2 : t ≤ k' + s v ∧ k' + s v < t + L <;> simp [h1, h2]
              simp_rw [hexp]
              rw [sum_comm]
              refine sum_congr rfl fun k _ => sum_comm
            _ ≤ ∑ k ∈ range m, ∑ k' ∈ range m,
                  if |(k : ℤ) + (s u : ℤ) - (k' : ℤ) - (s v : ℤ)| ≤ (L : ℤ)
                  then A_info (z u) (k : ℤ) * B_cand (z v) (k' : ℤ) else 0 := by
              refine sum_le_sum fun k _ => sum_le_sum fun k' _ => ?_
              let T_kk := (offsetWindowStarts m L r).filter fun t =>
                (t ≤ k + s u ∧ k + s u < t + L) ∧ (t ≤ k' + s v ∧ k' + s v < t + L)
              rw [← sum_filter, sum_const, nsmul_eq_mul]
              change (T_kk.card : ℝ) * (A_info (z u) (k : ℤ) * B_cand (z v) (k' : ℤ)) ≤ _
              by_cases hne : T_kk.Nonempty
              · obtain ⟨t₀, ht₀⟩ := hne
                have hmem := mem_filter.mp ht₀
                have hdist : |(k : ℤ) + (s u : ℤ) - (k' : ℤ) - (s v : ℤ)| ≤ (L : ℤ) := by
                  rw [abs_le]; constructor <;> omega
                rw [if_pos hdist]
                have hcard1 : T_kk.card ≤ 1 := by
                  refine Finset.card_le_one.mpr fun t₁ ht₁ t₂ ht₂ => ?_
                  by_contra hneq
                  have h1 := mem_filter.mp ht₁
                  have h2 := mem_filter.mp ht₂
                  rcases hdisj_starts t₁ t₂ h1.1 h2.1 hneq with h | h <;> omega
                have hle1 : (T_kk.card : ℝ) ≤ 1 := by exact_mod_cast hcard1
                calc
                  (T_kk.card : ℝ) * (A_info (z u) (k : ℤ) * B_cand (z v) (k' : ℤ))
                      ≤ 1 * (A_info (z u) (k : ℤ) * B_cand (z v) (k' : ℤ)) :=
                    mul_le_mul_of_nonneg_right hle1 (mul_nonneg (hA_nonneg (z u) (k : ℤ)) (hB_nonneg (z v) (k' : ℤ)))
                  _ = A_info (z u) (k : ℤ) * B_cand (z v) (k' : ℤ) := one_mul _
              · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero, zero_mul]
                split_ifs
                · exact mul_nonneg (hA_nonneg (z u) (k : ℤ)) (hB_nonneg (z v) (k' : ℤ))
                · exact le_rfl
            _ = shiftedOverlap D D (A_info (z u)) (B_cand (z v)) (s u) (s v) L := by
              unfold shiftedOverlap
              rw [show D = (range m).map natToIntEmb3 from rfl, sum_map]
              refine sum_congr rfl fun k _ => by rw [sum_map]; rfl
        have hb3 : (∑ t ∈ offsetWindowStarts m L r, ∑ v ∈ univ.erase u, H_star t * (A_cnt t v : ℝ)) ≤
            ∑ v ∈ univ.erase u, shiftedOverlap D D (A_info (z u)) (B_cand (z v)) (s u) (s v) L := by
          rw [sum_comm]
          exact sum_le_sum fun v _ => hb3_v v
        -- Term 4: shift-straddling subwindow (at most 1 in `offsetWindowStarts m L r`).
        have hb4 : (∑ t ∈ offsetWindowStarts m L r, if t < s u ∧ s u < t + L then B * (L : ℝ) else 0) ≤
            B * (L : ℝ) := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          have hcard1 : ((offsetWindowStarts m L r).filter (fun t => t < s u ∧ s u < t + L)).card ≤ 1 := by
            refine Finset.card_le_one.mpr fun t₁ ht₁ t₂ ht₂ => ?_
            by_contra hneq
            have h1 := mem_filter.mp ht₁
            have h2 := mem_filter.mp ht₂
            rcases hdisj_starts t₁ t₂ h1.1 h2.1 hneq with h | h <;> omega
          have hle1 : (((offsetWindowStarts m L r).filter (fun t => t < s u ∧ s u < t + L)).card : ℝ) ≤ 1 := by
            exact_mod_cast hcard1
          calc
            _ ≤ 1 * (B * (L : ℝ)) := mul_le_mul_of_nonneg_right hle1 (mul_nonneg hB hLposR.le)
            _ = B * (L : ℝ) := one_mul _
        -- Term 5: light-info self-exception (`∑ t, A_cnt t u ≤ R₀ * eventCount`).
        have hb5 : (∑ t ∈ offsetWindowStarts m L r, (A_cnt t u : ℝ)) ≤
            (R₀ : ℝ) * (eventCount a b (y (z u)) a₀ m : ℝ) := by
          have hAu_le_t (t : ℕ) (ht : t ∈ offsetWindowStarts m L r) :
              (A_cnt t u : ℝ) ≤ ∑ j ∈ range L,
                if s u ≤ t + j then preShiftUseCandBit a b a₀ m R₀ (y (z u)) (t + j - s u) else 0 := by
            have htL := offsetWindowStarts_subset t ht
            dsimp only [A_cnt, subwindowUseCandCount]
            rw [card_filter, Nat.cast_sum]
            rw [show (∑ x : Fin L, ((if isSubwindowUseCand M L R₀ t s
                (fun u' j' => shiftedMacroError a b a₀ (s u') (y (z u')) (t + j'.val)) u x then 1 else 0 : ℕ) : ℝ)) =
                ∑ j ∈ range L, if h : j < L then
                  (if isSubwindowUseCand M L R₀ t s
                    (fun u' j' => shiftedMacroError a b a₀ (s u') (y (z u')) (t + j'.val)) u ⟨j, h⟩ then (1 : ℝ) else 0)
                else 0 by
              rw [← Fin.sum_univ_eq_sum_range]
              refine sum_congr rfl fun j _ => ?_
              rw [dif_pos j.isLt, Fin.eta]
              split_ifs <;> simp]
            refine sum_le_sum fun j hj => ?_
            have hjL := mem_range.mp hj
            rw [dif_pos hjL]
            by_cases hcand : isSubwindowUseCand M L R₀ t s
                (fun u' j' => shiftedMacroError a b a₀ (s u') (y (z u')) (t + j'.val)) u ⟨j, hjL⟩
            · rw [if_pos hcand, if_pos hcand.1]
              have hsu : s u ≤ t + j := hcand.1
              obtain ⟨d, hdR, hdjL, hne⟩ := hcand.2
              dsimp only at hdjL hne
              unfold preShiftUseCandBit
              rw [if_pos]
              · refine ⟨d, hdR, by omega, ?_⟩
                dsimp only [shiftedMacroError] at hne
                rw [if_neg (by omega)] at hne
                have hidx : a₀ + (t + j - s u + d) = a₀ + (t + (j + d) - s u) := by omega
                rwa [hidx]
            · rw [if_neg hcand]
              split_ifs
              · exact hB_nonneg (z u) ((t + j - s u : ℕ) : ℤ)
              · exact le_rfl
          have h1 := (sum_le_sum fun t ht => hAu_le_t t ht).trans
            (sum_offsetWindowStarts_inner_le m L r
              (fun q => if s u ≤ q then preShiftUseCandBit a b a₀ m R₀ (y (z u)) (q - s u) else 0)
              fun q _ => by split_ifs; exacts [hB_nonneg (z u) ((q - s u : ℕ) : ℤ), le_rfl])
          rw [← sum_filter] at h1
          have hinj : Set.InjOn (fun q => q - s u) (↑((range m).filter (fun q => s u ≤ q)) : Set ℕ) := by
            intro q₁ hq₁ q₂ hq₂ heq
            have h1 := (mem_filter.mp hq₁).2
            have h2 := (mem_filter.mp hq₂).2
            dsimp only at heq; omega
          have hsub : ((range m).filter (fun q => s u ≤ q)).image (fun q => q - s u) ⊆ range m := by
            intro k hk
            obtain ⟨q, hq, rfl⟩ := mem_image.mp hk
            have := mem_range.mp (mem_filter.mp hq).1
            exact mem_range.mpr (by omega)
          rw [← sum_image (f := fun k => preShiftUseCandBit a b a₀ m R₀ (y (z u)) k) hinj] at h1
          exact h1.trans ((sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
            hB_nonneg (z u) (k : ℤ)).trans (sum_preShiftUseCandBit_le a b a₀ m R₀ (y (z u))))
        -- Term 6: heavy-info self-exception (`≤ B * L * macroMaxExceptionCard`).
        have hb6 :
            (∑ t ∈ offsetWindowStarts m L r,
              if s u ≤ t ∧ isExceptionInterval a b n K B F_orig p_orig y (env (z u))
                  (d₀ / 4) δ (a₀ + (t - s u)) L (z u)
              then B * (L : ℝ) else 0) ≤
            B * (L : ℝ) *
              (macroMaxExceptionCard a b n K B F_orig p_orig y (env (z u)) (d₀ / 4) δ L a₀ m (z u) : ℝ) := by
          let T_exc := (offsetWindowStarts m L r).filter fun t =>
            s u ≤ t ∧ isExceptionInterval a b n K B F_orig p_orig y (env (z u))
              (d₀ / 4) δ (a₀ + (t - s u)) L (z u)
          let V_exc := T_exc.image fun t => a₀ + (t - s u)
          have hinj : Set.InjOn (fun t => a₀ + (t - s u)) (↑T_exc : Set ℕ) := by
            intro t₁ ht₁ t₂ ht₂ heq
            have h1 := (mem_filter.mp ht₁).2.1
            have h2 := (mem_filter.mp ht₂).2.1
            dsimp only at heq; omega
          have hfam : IsExceptionFamily a b n K B F_orig p_orig y (env (z u)) (d₀ / 4) δ L (z u) V_exc := by
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · intro t' ht'
              obtain ⟨t, ht, rfl⟩ := mem_image.mp ht'
              exact (mem_filter.mp ht).2.2.1.1
            · intro t₁' ht₁' t₂' ht₂' hne
              obtain ⟨t₁, ht₁, rfl⟩ := mem_image.mp ht₁'
              obtain ⟨t₂, ht₂, rfl⟩ := mem_image.mp ht₂'
              have hne_t : t₁ ≠ t₂ := fun h => hne (by rw [h])
              have h1 := mem_filter.mp ht₁
              have h2 := mem_filter.mp ht₂
              rcases hdisj_starts t₁ t₂ h1.1 h2.1 hne_t with h | h
              · left; omega
              · right; omega
            · intro t' ht'
              obtain ⟨t, ht, rfl⟩ := mem_image.mp ht'
              exact (mem_filter.mp ht).2.2
          have hwin : ∀ t' ∈ V_exc, a₀ ≤ t' ∧ t' + L ≤ a₀ + m := by
            intro t' ht'
            obtain ⟨t, ht, rfl⟩ := mem_image.mp ht'
            have htL := offsetWindowStarts_subset t (mem_filter.mp ht).1
            have hsu := (mem_filter.mp ht).2.1
            omega
          have hcard_le : T_exc.card ≤
              macroMaxExceptionCard a b n K B F_orig p_orig y (env (z u)) (d₀ / 4) δ L a₀ m (z u) := by
            rw [← card_image_of_injOn hinj]
            exact card_le_macroMaxExceptionCard a b n K B F_orig p_orig y (env (z u))
              (d₀ / 4) δ hL (z u) hfam hwin
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard_le) (mul_nonneg hB hLposR.le)
        have h2 := mul_le_mul_of_nonneg_left hb2 (Real.exp_pos (-binaryKL p₀ (d₀ / 4) * (L : ℝ))).le
        simp_rw [← mul_sum] at hb3
        have h3 := mul_le_mul_of_nonneg_left hb3 (by positivity : 0 ≤ 4 / (d₀ * (L : ℝ)))
        have h5 := mul_le_mul_of_nonneg_left hb5 (by positivity : 0 ≤ 2 * δ / d₀)
        have h5' : (2 * δ / d₀) * ((R₀ : ℝ) * (eventCount a b (y (z u)) a₀ m : ℝ)) =
            (2 * δ * (R₀ : ℝ) / d₀) * (eventCount a b (y (z u)) a₀ m : ℝ) := by ring
        linarith only [hsum_t, hb1, h2, h3, hb4, h5, h5', hb6]
      -- Sum `hcopy_bd` over `u : Fin M` and `z ∈ P` with weight `Q z`.
      have hz_bd (z : Fin M → Ω) :
          (∑ u : Fin M, ∑ t ∈ offsetWindowStarts m L r, ∑ r_sub : Fin L → Bool,
            bernoulliProductMass p₀ L r_sub *
              if d₀ < wordTrueFrac (subwindowAggWord a b a₀ R₀ t s y env z r_sub) then
                ∑ i ∈ Ico (a₀ + (t - s u)) (a₀ + (t + L - s u)),
                  selfInfo a b F_orig p_orig y i (z u)
              else 0) ≤
          (∑ u : Fin M, ∑ i ∈ Ico a₀ (a₀ + m),
            (selfInfo a b F_orig p_orig y i (z u) - truncSelfInfo a b n K B F_orig p_orig y i (z u))) +
          Real.exp (-binaryKL p₀ (d₀ / 4) * (L : ℝ)) *
            (∑ u : Fin M, ∑ i ∈ Ico a₀ (a₀ + m), truncSelfInfo a b n K B F_orig p_orig y i (z u)) +
          (4 / (d₀ * (L : ℝ))) *
            (∑ u : Fin M, ∑ v ∈ univ.erase u,
              shiftedOverlap D D (A_info (z u)) (B_cand (z v)) (s u) (s v) L) +
          (M : ℝ) * (B * (L : ℝ)) +
          (2 * δ * (R₀ : ℝ) / d₀) * (∑ u : Fin M, (eventCount a b (y (z u)) a₀ m : ℝ)) +
          (B * (L : ℝ)) * (∑ u : Fin M,
            (macroMaxExceptionCard a b n K B F_orig p_orig y (env (z u)) (d₀ / 4) δ L a₀ m (z u) : ℝ)) := by
        have h := sum_le_sum fun u (_ : u ∈ (univ : Finset (Fin M))) => hcopy_bd z u
        simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
        refine h.trans_eq (by ring)
      have hsum_z := sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hz_bd z) (hQ z hz)
      simp only [mul_add, sum_add_distrib, mul_left_comm (Q _), ← mul_sum, ← sum_mul, hQ₁, one_mul] at hsum_z
      rw [hsum_copies (fun w => ∑ i ∈ Ico a₀ (a₀ + m),
            (selfInfo a b F_orig p_orig y i w - truncSelfInfo a b n K B F_orig p_orig y i w)),
          hsum_copies (fun w => ∑ i ∈ Ico a₀ (a₀ + m), truncSelfInfo a b n K B F_orig p_orig y i w),
          hsum_copies (fun w => (eventCount a b (y w) a₀ m : ℝ)),
          hsum_copies (fun w =>
            (macroMaxExceptionCard a b n K B F_orig p_orig y (env w) (d₀ / 4) δ L a₀ m w : ℝ))] at hsum_z
      refine hsum_z.trans_eq ?_
      dsimp only [L_bar, H_bar, k_bar, N_bar, V_ov]
      ring
    -- Average `hstep_r` over `r ∈ range L`.
    have hsum_r := sum_le_sum fun r (_ : r ∈ range L) => hstep_r r
    rw [sum_const, card_range, nsmul_eq_mul] at hsum_r
    have hdiv := div_le_div_of_nonneg_right hsum_r hLposR.le
    rwa [mul_div_cancel_left₀ _ hLposR.ne'] at hdiv
  -- Average over independent shifts `s ∈ shiftConfigurations ell M`.
  have hmean := meanShifts_le (ell := ell) (M := M) hfixed
  simp only [meanShifts_add, meanShifts_const, meanShifts_mul] at hmean
  have hVov :
      meanShifts ell M V_ov ≤
        (M : ℝ) * ((M : ℝ) - 1) * (((2 * (L : ℝ) + 1) / ((ell : ℝ) + 1)) * H_bar * ((R₀ : ℝ) * k_bar)) := by
    have hbase := meanShifts_distinct_pair_overlap_le (ell := ell) (M := M) (d := L)
      F_macro q_macro hq hq₁ D D A_info B_cand
      (fun w _ i _ => hA_nonneg w i) (fun w _ j _ => hB_nonneg w j)
    have hA_eq (w : Ω) : (∑ i ∈ D, A_info w i) =
        ∑ i ∈ Ico a₀ (a₀ + m), truncSelfInfo a b n K B F_orig p_orig y i w := by
      rw [show D = (range m).map natToIntEmb3 from rfl, sum_map]
      rw [sum_Ico_eq_sum_range, add_tsub_cancel_left]
      exact sum_congr rfl fun k _ => by dsimp [natToIntEmb3, A_info]; rfl
    have hB_le (w : Ω) : (∑ j ∈ D, B_cand w j) ≤ (R₀ : ℝ) * (eventCount a b (y w) a₀ m : ℝ) := by
      rw [show D = (range m).map natToIntEmb3 from rfl, sum_map]
      exact (sum_congr rfl fun k _ => by dsimp [natToIntEmb3, B_cand]; rfl).le.trans
        (sum_preShiftUseCandBit_le a b a₀ m R₀ (y w))
    have hsumA : (∑ w ∈ F_macro, q_macro w * ∑ i ∈ D, A_info w i) = H_bar :=
      sum_congr rfl fun w _ => by rw [hA_eq w]
    have hsumB : (∑ w ∈ F_macro, q_macro w * ∑ j ∈ D, B_cand w j) ≤ (R₀ : ℝ) * k_bar := by
      calc
        ∑ w ∈ F_macro, q_macro w * ∑ j ∈ D, B_cand w j
            ≤ ∑ w ∈ F_macro, q_macro w * ((R₀ : ℝ) * (eventCount a b (y w) a₀ m : ℝ)) :=
          sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (hB_le w) (hq w hw)
        _ = (R₀ : ℝ) * k_bar := by
          dsimp only [k_bar]; rw [mul_sum]; exact sum_congr rfl fun w _ => by ring
    have hMcoef : 0 ≤ (M : ℝ) * ((M : ℝ) - 1) := by
      cases M with
      | zero => simp
      | succ k => simp only [Nat.cast_succ, add_sub_cancel_right]; positivity
    have hHbar_nn : 0 ≤ H_bar :=
      sum_nonneg fun w hw => mul_nonneg (hq w hw) (sum_nonneg fun i _ =>
        truncSelfInfo_nonneg a b n K hB F_orig p_orig y hp i w)
    rw [hsumA] at hbase
    exact hbase.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsumB (by positivity)) hMcoef)
  -- Cancel `1 / L` with `2 * L + 1 ≤ 3 * L`!
  have hcancel :
      (4 / (d₀ * (L : ℝ))) * meanShifts ell M V_ov ≤
        (12 * (R₀ : ℝ) / d₀) * ((M : ℝ) * ((M : ℝ) - 1) / ((ell : ℝ) + 1)) * H_bar * k_bar := by
    have h1 := mul_le_mul_of_nonneg_left hVov (by positivity : 0 ≤ 4 / (d₀ * (L : ℝ)))
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have h2L : (2 * (L : ℝ) + 1) / (L : ℝ) ≤ 3 := by
      rw [div_le_iff₀ hLposR]; linarith
    have hMcoef : 0 ≤ (M : ℝ) * ((M : ℝ) - 1) := by
      cases M with
      | zero => simp
      | succ k => simp only [Nat.cast_succ, add_sub_cancel_right]; positivity
    have hHbar_nn : 0 ≤ H_bar :=
      sum_nonneg fun w hw => mul_nonneg (hq w hw) (sum_nonneg fun i _ =>
        truncSelfInfo_nonneg a b n K hB F_orig p_orig y hp i w)
    have hkbar_nn : 0 ≤ k_bar :=
      sum_nonneg fun w hw => mul_nonneg (hq w hw) (Nat.cast_nonneg _)
    have hre1 : (4 / (d₀ * (L : ℝ))) * ((M : ℝ) * ((M : ℝ) - 1) *
        (((2 * (L : ℝ) + 1) / ((ell : ℝ) + 1)) * H_bar * ((R₀ : ℝ) * k_bar))) =
        ((2 * (L : ℝ) + 1) / (L : ℝ)) *
          ((4 * (R₀ : ℝ) / d₀) * ((M : ℝ) * ((M : ℝ) - 1) / ((ell : ℝ) + 1)) * H_bar * k_bar) := by
      field_simp [hd₀_pos.ne', hLposR.ne', (show (0 : ℝ) < (ell : ℝ) + 1 by positivity).ne']
    have hre2 : 3 * ((4 * (R₀ : ℝ) / d₀) * ((M : ℝ) * ((M : ℝ) - 1) / ((ell : ℝ) + 1)) * H_bar * k_bar) =
        (12 * (R₀ : ℝ) / d₀) * ((M : ℝ) * ((M : ℝ) - 1) / ((ell : ℝ) + 1)) * H_bar * k_bar := by ring
    refine h1.trans ?_
    rw [hre1, ← hre2]
    exact mul_le_mul_of_nonneg_right h2L (by positivity)
  linarith only [hmean, hcancel]

end
end RationalSelfSimilarMeasures.RoundedOrbit
