import RationalSelfSimilarMeasures.MaskedFourier
import RationalSelfSimilarMeasures.FiberBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.GCDMonoid.Finset

/-! Score normalization, affine invariance of `h₂`, and the positive mask
potential of §8.1. -/

open scoped BigOperators ENNReal
open Finset Filter

namespace RationalSelfSimilarMeasures

private theorem exists_int_linear_combination_gcd (A : Finset ℤ) :
    ∃ c : ℤ → ℤ, ∑ k ∈ A, c k * k = ((A.gcd (fun k : ℤ => k.natAbs) : ℕ) : ℤ) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0, by simp⟩
  | @insert a s has ih =>
    obtain ⟨c, hc⟩ := ih
    rw [Finset.gcd_insert]
    change ∃ c' : ℤ → ℤ, ∑ k ∈ insert a s, c' k * k =
      ((Nat.gcd a.natAbs (s.gcd fun k : ℤ => k.natAbs) : ℕ) : ℤ)
    rw [Nat.gcd_eq_gcd_ab a.natAbs (s.gcd fun k : ℤ => k.natAbs)]
    let u := Nat.gcdA a.natAbs (s.gcd fun k : ℤ => k.natAbs)
    let v := Nat.gcdB a.natAbs (s.gcd fun k : ℤ => k.natAbs)
    let sg : ℤ := if 0 ≤ a then 1 else -1
    have hsg : (a.natAbs : ℤ) = sg * a := by
      dsimp [sg]
      split_ifs with h
      · simp [Int.natAbs_of_nonneg h]
      · push Not at h
        have h' : (a.natAbs : ℤ) = -a := Int.ofNat_natAbs_of_nonpos h.le
        linarith
    refine ⟨fun k => if k = a then u * sg else v * c k, ?_⟩
    rw [sum_insert has]
    dsimp only
    rw [if_pos rfl]
    have hsum : ∑ k ∈ s, (if k = a then u * sg else v * c k) * k =
        v * ∑ k ∈ s, c k * k := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have hne : k ≠ a := fun h => has (h ▸ hk)
      rw [if_neg hne]
      ring
    rw [hsum, hc, hsg]
    change u * sg * a + v * ((s.gcd fun k : ℤ => k.natAbs : ℕ) : ℤ) =
      (sg * a) * u + ((s.gcd fun k : ℤ => k.natAbs : ℕ) : ℤ) * v
    ring

private theorem int_of_mul_int_of_gcd_eq_one (A : Finset ℤ)
    (hg : A.gcd (fun k : ℤ => k.natAbs) = 1)
    {t : ℝ} (ht : ∀ k ∈ A, ∃ m : ℤ, (k : ℝ) * t = m) : ∃ m : ℤ, t = m := by
  classical
  obtain ⟨c, hc⟩ := exists_int_linear_combination_gcd A
  rw [hg] at hc
  choose m hm using ht
  refine ⟨∑ k ∈ A, c k * if hk : k ∈ A then m k hk else 0, ?_⟩
  have h1 : (∑ k ∈ A, (c k : ℝ) * (k : ℝ)) = 1 := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hc
    push_cast at this
    exact this
  calc
    t = 1 * t := (one_mul t).symm
    _ = (∑ k ∈ A, (c k : ℝ) * (k : ℝ)) * t := by rw [h1]
    _ = ∑ k ∈ A, (c k : ℝ) * ((k : ℝ) * t) := by
      rw [sum_mul]
      exact sum_congr rfl fun _ _ => mul_assoc _ _ _
    _ = ∑ k ∈ A, (c k : ℝ) * ((if hk : k ∈ A then m k hk else 0 : ℤ) : ℝ) := by
      refine sum_congr rfl fun k hk => ?_
      rw [dif_pos hk, hm k hk]
    _ = _ := by push_cast; rfl

private theorem one_sub_cos_two_pi (x : ℝ) :
    1 - Real.cos (2 * Real.pi * x) = 2 * Real.sin (Real.pi * x) ^ 2 := by
  have h1 := Real.cos_two_mul' (Real.pi * x)
  have h2 := Real.cos_sq_add_sin_sq (Real.pi * x)
  rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, h1]
  linarith

private theorem eight_mul_sq_le_one_sub_cos {x : ℝ} (hx : |x| ≤ 1 / 2) :
    8 * x ^ 2 ≤ 1 - Real.cos (2 * Real.pi * x) := by
  have hsin : 2 * |x| ≤ |Real.sin (Real.pi * x)| := by
    have h0 : 0 ≤ Real.pi * |x| := mul_nonneg Real.pi_pos.le (abs_nonneg _)
    have h1 : Real.pi * |x| ≤ Real.pi / 2 := by
      have := mul_le_mul_of_nonneg_left hx Real.pi_pos.le
      linarith
    have hmul := Real.mul_le_sin h0 h1
    have hsimp : 2 / Real.pi * (Real.pi * |x|) = 2 * |x| := by
      field_simp [Real.pi_ne_zero]
    rw [hsimp] at hmul
    have hsin_nonneg : 0 ≤ Real.sin (Real.pi * |x|) :=
      Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
    have habs : |Real.sin (Real.pi * x)| = Real.sin (Real.pi * |x|) := by
      rcases le_total 0 x with h | h
      · rw [abs_of_nonneg h] at hsin_nonneg ⊢
        exact abs_of_nonneg hsin_nonneg
      · rw [abs_of_nonpos h] at hsin_nonneg ⊢
        rw [show Real.pi * x = -(Real.pi * -x) by ring, Real.sin_neg, abs_neg,
          abs_of_nonneg hsin_nonneg]
    rw [habs]
    exact hmul
  have hsq : (2 * |x|) ^ 2 ≤ |Real.sin (Real.pi * x)| ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsin 2
  rw [mul_pow, sq_abs, sq_abs] at hsq
  rw [one_sub_cos_two_pi]
  linarith

namespace System

noncomputable section

variable (S : System)

/-- Affine transformation of the rational scores (`q ↦ c * q + t` with `c ≠ 0`). -/
def affineScores (c t : ℚ) : System where
  a := S.a
  b := S.b
  one_lt_a := S.one_lt_a
  a_lt_b := S.a_lt_b
  coprime := S.coprime
  scores := S.scores.image (fun q => c * q + t)
  weights := S.weights.map (fun q => ⟨c * q.1 + t, mem_image_of_mem _ q.2⟩)

private theorem affineScores_r (c t : ℚ) : (S.affineScores c t).r = S.r := rfl

/-- Translation and nonzero scaling of scores preserve the collision probability. -/
theorem affineScores_collisionProbability {c : ℚ} (hc : c ≠ 0) (t : ℚ) (n : ℕ) :
    (S.affineScores c t).collisionProbability n = S.collisionProbability n := by
  classical
  let f : ℚ → ℚ := fun q => c * q + t
  have hf_inj : Function.Injective f := fun x y h =>
    mul_left_cancel₀ hc (add_right_cancel h)
  let e : S.scores ≃ (S.affineScores c t).scores :=
    { toFun := fun q => ⟨f q.1, mem_image_of_mem f q.2⟩
      invFun := fun q =>
        ⟨(mem_image.mp q.2).choose, (mem_image.mp q.2).choose_spec.1⟩
      left_inv := fun q => Subtype.ext (hf_inj (mem_image.mp (mem_image_of_mem f q.2)).choose_spec.2)
      right_inv := fun q => Subtype.ext (mem_image.mp q.2).choose_spec.2 }
  have hweights (q : S.scores) : (S.affineScores c t).weights (e q) = S.weights q := by
    change (S.weights.map e) (e q) = S.weights q
    rw [PMF.map_apply]
    convert tsum_ite_eq q (fun a => S.weights a) using 1
    congr 1
    ext a
    simp [e.injective.eq_iff, eq_comm]
  let g : ℝ → ℝ := fun x => (c : ℝ) * x + (t : ℝ) * ∑ j : Fin n, S.r ^ j.val
  have hg_inj : Function.Injective g := by
    intro x y h
    have hcR : (c : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc
    exact mul_left_cancel₀ hcR (add_right_cancel h)
  let ew : (Fin n → S.scores) ≃ (Fin n → (S.affineScores c t).scores) :=
    Equiv.piCongrRight fun _ => e
  have hsum_eq (w : Fin n → S.scores) :
      (S.affineScores c t).prefixSum n (ew w) = g (S.prefixSum n w) := by
    change ∑ j : Fin n, S.r ^ j.val * (((c * (w j : ℚ) + t : ℚ) : ℝ)) =
      (c : ℝ) * (∑ j : Fin n, S.r ^ j.val * ((w j : ℚ) : ℝ)) +
        (t : ℝ) * (∑ j : Fin n, S.r ^ j.val)
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    push_cast
    ring
  have hwt_eq (w : Fin n → S.scores) :
      (S.affineScores c t).wordWeight n (ew w) = S.wordWeight n w := by
    unfold wordWeight
    refine prod_congr rfl fun j _ => ?_
    change ((S.affineScores c t).weights (e (w j))).toReal = (S.weights (w j)).toReal
    rw [hweights]
  have hvals : (S.affineScores c t).prefixValues n = (S.prefixValues n).image g := by
    ext y
    simp only [prefixValues, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨w', rfl⟩
      exact ⟨S.prefixSum n (ew.symm w'), ⟨ew.symm w', rfl⟩, by
        rw [← hsum_eq (ew.symm w'), ew.apply_symm_apply]⟩
    · rintro ⟨x, ⟨w, rfl⟩, rfl⟩
      exact ⟨ew w, hsum_eq w⟩
  have hmass (x : ℝ) : (S.affineScores c t).prefixMass n (g x) = S.prefixMass n x := by
    unfold prefixMass
    rw [sum_filter, sum_filter, ← Equiv.sum_comp ew]
    refine sum_congr rfl fun w _ => ?_
    simp only [hsum_eq w, hg_inj.eq_iff, hwt_eq w]
  unfold collisionProbability
  rw [hvals, sum_image (fun _ _ _ _ h => hg_inj h)]
  exact sum_congr rfl fun x _ => by rw [hmass x]

/-- Translation and nonzero scaling of scores preserve the collision entropy rate `h₂`. -/
theorem affineScores_h₂ {c : ℚ} (hc : c ≠ 0) (t : ℚ) :
    (S.affineScores c t).h₂ = S.h₂ := by
  unfold h₂
  congr 1
  ext y
  simp only [Set.mem_image, S.affineScores_collisionProbability hc t]

/-- Scores carrying strictly positive weight. -/
def positiveScores : Finset S.scores :=
  univ.filter fun q => 0 < (S.weights q).toReal

theorem sum_positiveScores_weights :
    ∑ q ∈ S.positiveScores, (S.weights q).toReal = 1 := by
  rw [positiveScores, sum_filter, ← S.sum_weights_toReal]
  refine sum_congr rfl fun q _ => ?_
  by_cases h : 0 < (S.weights q).toReal
  · simp [h]
  · simp [le_antisymm (le_of_not_gt h) ENNReal.toReal_nonneg]

theorem chi_pos : 0 < S.chi := by
  unfold chi
  apply Real.log_pos
  exact (one_lt_div (Nat.cast_pos.mpr (zero_lt_one.trans S.one_lt_a))).mpr
    (Nat.cast_lt.mpr S.a_lt_b)

theorem prefixSum_one (w : Fin 1 → S.scores) : S.prefixSum 1 w = ((w 0 : ℚ) : ℝ) := by
  simp [prefixSum]

theorem prefixMass_one_eq_weight (q : S.scores) :
    S.prefixMass 1 ((q : ℚ) : ℝ) = (S.weights q).toReal := by
  classical
  unfold prefixMass wordWeight
  let w₀ : Fin 1 → S.scores := fun _ => q
  have hfilt : (univ.filter fun w : Fin 1 → S.scores => S.prefixSum 1 w = ((q : ℚ) : ℝ)) = {w₀} := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_singleton, prefixSum_one]
    constructor
    · intro h
      funext i
      rw [Fin.eq_zero i]
      exact Subtype.ext (Rat.cast_injective h)
    · rintro rfl
      rfl
  rw [hfilt, sum_singleton]
  simp [w₀]

/-- Strictly supercritical collision entropy forces at least two positive-weight scores. -/
theorem two_le_card_positiveScores (hh : S.chi < S.h₂) : 2 ≤ S.positiveScores.card := by
  by_contra! hlt
  have hne : S.positiveScores.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    have hsum := S.sum_positiveScores_weights
    rw [hempty, sum_empty] at hsum
    norm_num at hsum
  have hcard1 : S.positiveScores.card = 1 := by
    have hpos := card_pos.mpr hne
    omega
  obtain ⟨q₀, hq₀⟩ := card_eq_one.mp hcard1
  have hw1 : (S.weights q₀).toReal = 1 := by
    have hsum := S.sum_positiveScores_weights
    rw [hq₀, sum_singleton] at hsum
    exact hsum
  have hmem : ((q₀ : ℚ) : ℝ) ∈ S.prefixValues 1 :=
    mem_image.mpr ⟨fun _ => q₀, mem_univ _, S.prefixSum_one _⟩
  have hQ1 : 1 ≤ S.collisionProbability 1 := by
    have hle := single_le_sum (f := fun x => S.prefixMass 1 x ^ 2)
      (fun _ _ => sq_nonneg _) hmem
    rw [S.prefixMass_one_eq_weight, hw1, one_pow] at hle
    exact hle
  have hQeq : S.collisionProbability 1 = 1 :=
    le_antisymm (S.collisionProbability_le_one 1) hQ1
  obtain ⟨C, hC, hbounds⟩ := S.exists_entropy_rate_bounds
  have hh2_le := (hbounds 1 Nat.zero_lt_one).2.2.2
  rw [hQeq, Real.log_one, neg_zero, Nat.cast_one, div_one] at hh2_le
  linarith [S.chi_pos]

theorem exists_two_positiveScores (hh : S.chi < S.h₂) :
    ∃ q₁ ∈ S.positiveScores, ∃ q₂ ∈ S.positiveScores, q₁ ≠ q₂ := by
  have hcard := S.two_le_card_positiveScores hh
  exact Finset.one_lt_card.mp (by omega)

/-- Integer representing `S.scale * q`. -/
def scaledScoreInt (q : S.scores) : ℤ := (S.scaled_digit q).choose

theorem scaledScoreInt_spec (q : S.scores) :
    (S.scale : ℚ) * (q : ℚ) = (S.scaledScoreInt q : ℚ) :=
  (S.scaled_digit q).choose_spec

/-- Integer differences of positive-weight scores after clearing denominators. -/
def diffIntSet : Finset ℤ :=
  (S.positiveScores ×ˢ S.positiveScores).image
    (fun p => S.scaledScoreInt p.1 - S.scaledScoreInt p.2)

/-- Greatest common divisor of the scaled integer score differences. -/
def diffGcd : ℕ := S.diffIntSet.gcd (fun k : ℤ => k.natAbs)

theorem diffGcd_pos (hh : S.chi < S.h₂) : 0 < S.diffGcd := by
  obtain ⟨q₁, h₁, q₂, h₂, hne⟩ := S.exists_two_positiveScores hh
  have hmem : S.scaledScoreInt q₁ - S.scaledScoreInt q₂ ∈ S.diffIntSet :=
    mem_image.mpr ⟨(q₁, q₂), mem_product.mpr ⟨h₁, h₂⟩, rfl⟩
  have hdiff_ne : S.scaledScoreInt q₁ - S.scaledScoreInt q₂ ≠ 0 := by
    intro h0
    have heq : (S.scaledScoreInt q₁ : ℚ) = (S.scaledScoreInt q₂ : ℚ) := by
      exact_mod_cast sub_eq_zero.mp h0
    rw [← S.scaledScoreInt_spec q₁, ← S.scaledScoreInt_spec q₂] at heq
    have hq : (q₁ : ℚ) = (q₂ : ℚ) :=
      mul_left_cancel₀ (Nat.cast_ne_zero.mpr S.scale_pos.ne') heq
    exact hne (Subtype.ext hq)
  have hdvd : S.diffGcd ∣ (S.scaledScoreInt q₁ - S.scaledScoreInt q₂).natAbs :=
    Finset.gcd_dvd hmem
  have hpos : 0 < (S.scaledScoreInt q₁ - S.scaledScoreInt q₂).natAbs :=
    Int.natAbs_pos.mpr hdiff_ne
  exact Nat.pos_of_dvd_of_pos hdvd hpos

/-- Rational normalization factor making positive-weight score differences coprime integers. -/
def diffScale : ℚ := (S.scale : ℚ) / (S.diffGcd : ℚ)

theorem diffScale_pos (hh : S.chi < S.h₂) : 0 < S.diffScale :=
  div_pos (Nat.cast_pos.mpr S.scale_pos) (Nat.cast_pos.mpr (S.diffGcd_pos hh))

/-- Normalized integer difference of two scores. -/
def normDiffInt (q₁ q₂ : S.scores) : ℤ :=
  (S.scaledScoreInt q₁ - S.scaledScoreInt q₂) / (S.diffGcd : ℤ)

theorem diffGcd_dvd_diff {q₁ q₂ : S.scores}
    (h₁ : q₁ ∈ S.positiveScores) (h₂ : q₂ ∈ S.positiveScores) :
    (S.diffGcd : ℤ) ∣ (S.scaledScoreInt q₁ - S.scaledScoreInt q₂) := by
  have hmem : S.scaledScoreInt q₁ - S.scaledScoreInt q₂ ∈ S.diffIntSet :=
    mem_image.mpr ⟨(q₁, q₂), mem_product.mpr ⟨h₁, h₂⟩, rfl⟩
  exact Int.natCast_dvd.mpr (Finset.gcd_dvd hmem)

theorem normDiffInt_eq (hh : S.chi < S.h₂) {q₁ q₂ : S.scores}
    (h₁ : q₁ ∈ S.positiveScores) (h₂ : q₂ ∈ S.positiveScores) :
    (S.normDiffInt q₁ q₂ : ℚ) = S.diffScale * ((q₁ : ℚ) - (q₂ : ℚ)) := by
  have hdvd := S.diffGcd_dvd_diff h₁ h₂
  have hg : (S.diffGcd : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (S.diffGcd_pos hh).ne'
  have hmul : (S.diffGcd : ℤ) * S.normDiffInt q₁ q₂ =
      S.scaledScoreInt q₁ - S.scaledScoreInt q₂ :=
    Int.mul_ediv_cancel' hdvd
  have hmulQ : (S.diffGcd : ℚ) * (S.normDiffInt q₁ q₂ : ℚ) =
      (S.scaledScoreInt q₁ : ℚ) - (S.scaledScoreInt q₂ : ℚ) := by
    exact_mod_cast hmul
  rw [← S.scaledScoreInt_spec q₁, ← S.scaledScoreInt_spec q₂, ← mul_sub] at hmulQ
  unfold diffScale
  rw [div_mul_eq_mul_div, eq_div_iff hg, mul_comm]
  exact hmulQ

/-- The normalized integer differences of positive-weight scores have gcd `1`. -/
def normDiffIntSet : Finset ℤ :=
  (S.positiveScores ×ˢ S.positiveScores).image (fun p => S.normDiffInt p.1 p.2)

theorem normDiffIntSet_gcd_eq_one (hh : S.chi < S.h₂) :
    S.normDiffIntSet.gcd (fun k : ℤ => k.natAbs) = 1 := by
  let g' := S.normDiffIntSet.gcd (fun k : ℤ => k.natAbs)
  have hdvd_all : ∀ k ∈ S.diffIntSet, S.diffGcd * g' ∣ k.natAbs := by
    intro k hk
    obtain ⟨⟨q₁, q₂⟩, hp, rfl⟩ := mem_image.mp hk
    obtain ⟨h₁, h₂⟩ := mem_product.mp hp
    have hmul : (S.diffGcd : ℤ) * S.normDiffInt q₁ q₂ =
        S.scaledScoreInt q₁ - S.scaledScoreInt q₂ :=
      Int.mul_ediv_cancel' (S.diffGcd_dvd_diff h₁ h₂)
    have habs : (S.scaledScoreInt q₁ - S.scaledScoreInt q₂).natAbs =
        S.diffGcd * (S.normDiffInt q₁ q₂).natAbs := by
      rw [← hmul, Int.natAbs_mul, Int.natAbs_natCast]
    rw [habs]
    exact Nat.mul_dvd_mul_left S.diffGcd
      (Finset.gcd_dvd (mem_image.mpr ⟨(q₁, q₂), hp, rfl⟩))
  have hdvd : S.diffGcd * g' ∣ S.diffGcd := Finset.dvd_gcd hdvd_all
  have h1 : g' ∣ 1 := by
    rcases hdvd with ⟨m, hm⟩
    have hmul : S.diffGcd * (g' * m) = S.diffGcd * 1 := by
      rw [mul_one, ← mul_assoc, ← hm]
    exact ⟨m, (mul_left_cancel₀ (S.diffGcd_pos hh).ne' hmul).symm⟩
  exact Nat.dvd_one.mp h1

theorem digitChar_eq_sum (t : ℝ) :
    S.digitChar t =
      ∑ q : S.scores, ((S.weights q).toReal : ℂ) *
        Complex.exp (↑(((q : ℚ) : ℝ) * t) * Complex.I) := by
  classical
  unfold digitChar
  change ∑ s ∈ S.prefixValues 1,
      (S.prefixMass 1 s : ℂ) * Complex.exp (↑(s * t) * Complex.I) = _
  have hvals : S.prefixValues 1 = univ.image (fun q : S.scores => ((q : ℚ) : ℝ)) := by
    ext x
    simp only [prefixValues, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨w 0, (S.prefixSum_one w).symm⟩
    · rintro ⟨q, rfl⟩
      exact ⟨fun _ => q, S.prefixSum_one _⟩
  rw [hvals, sum_image (fun q₁ _ q₂ _ h => Subtype.ext (Rat.cast_injective h))]
  refine sum_congr rfl fun q _ => ?_
  rw [S.prefixMass_one_eq_weight]

theorem digitChar_eq_sum_positive (t : ℝ) :
    S.digitChar t =
      ∑ q ∈ S.positiveScores, ((S.weights q).toReal : ℂ) *
        Complex.exp (↑(((q : ℚ) : ℝ) * t) * Complex.I) := by
  rw [S.digitChar_eq_sum, positiveScores, sum_filter]
  refine sum_congr rfl fun q _ => ?_
  by_cases h : 0 < (S.weights q).toReal
  · simp [h]
  · have hz : (S.weights q).toReal = 0 := le_antisymm (le_of_not_gt h) ENNReal.toReal_nonneg
    simp [hz]

theorem norm_sq_digitChar_eq_complex (t : ℝ) :
    ((‖S.digitChar t‖ ^ 2 : ℝ) : ℂ) =
      ∑ q₁ ∈ S.positiveScores, ∑ q₂ ∈ S.positiveScores,
        (((S.weights q₁).toReal * (S.weights q₂).toReal : ℝ) : ℂ) *
          Complex.exp (Complex.I * (((((q₁ : ℚ) : ℝ) - ((q₂ : ℚ) : ℝ)) * t : ℝ) : ℂ)) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    S.digitChar_eq_sum_positive, map_sum, sum_mul]
  refine sum_congr rfl fun q₁ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun q₂ _ => ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  have hconj : starRingEnd ℂ (↑(((q₂ : ℚ) : ℝ) * t) * Complex.I) =
      -(↑(((q₂ : ℚ) : ℝ) * t) * Complex.I) := by
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hconj]
  have hexp : Complex.exp (↑(((q₁ : ℚ) : ℝ) * t) * Complex.I) *
      Complex.exp (-(↑(((q₂ : ℚ) : ℝ) * t) * Complex.I)) =
      Complex.exp (Complex.I * (((((q₁ : ℚ) : ℝ) - ((q₂ : ℚ) : ℝ)) * t : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    (((S.weights q₁).toReal : ℂ) * Complex.exp (↑(((q₁ : ℚ) : ℝ) * t) * Complex.I)) *
        (((S.weights q₂).toReal : ℂ) * Complex.exp (-(↑(((q₂ : ℚ) : ℝ) * t) * Complex.I)))
      = (((S.weights q₁).toReal * (S.weights q₂).toReal : ℝ) : ℂ) *
          (Complex.exp (↑(((q₁ : ℚ) : ℝ) * t) * Complex.I) *
            Complex.exp (-(↑(((q₂ : ℚ) : ℝ) * t) * Complex.I))) := by
        push_cast; ring
    _ = _ := by rw [hexp]

theorem norm_sq_digitChar_eq_cos (t : ℝ) :
    ‖S.digitChar t‖ ^ 2 =
      ∑ q₁ ∈ S.positiveScores, ∑ q₂ ∈ S.positiveScores,
        (S.weights q₁).toReal * (S.weights q₂).toReal *
          Real.cos ((((q₁ : ℚ) : ℝ) - ((q₂ : ℚ) : ℝ)) * t) := by
  have h := congrArg Complex.re (S.norm_sq_digitChar_eq_complex t)
  simp only [Complex.ofReal_re, Complex.re_sum, Complex.re_ofReal_mul] at h
  rw [h]
  refine sum_congr rfl fun q₁ _ => sum_congr rfl fun q₂ _ => ?_
  congr 1
  rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]

theorem norm_sq_digitChar_scaled_eq_cos (hh : S.chi < S.h₂) (t : ℝ) :
    ‖S.digitChar (2 * Real.pi * (S.diffScale : ℝ) * t)‖ ^ 2 =
      ∑ q₁ ∈ S.positiveScores, ∑ q₂ ∈ S.positiveScores,
        (S.weights q₁).toReal * (S.weights q₂).toReal *
          Real.cos (2 * Real.pi * (S.normDiffInt q₁ q₂ : ℝ) * t) := by
  rw [S.norm_sq_digitChar_eq_cos]
  refine sum_congr rfl fun q₁ h₁ => sum_congr rfl fun q₂ h₂ => ?_
  congr 2
  have hq := congrArg (fun q : ℚ => (q : ℝ)) (S.normDiffInt_eq hh h₁ h₂)
  push_cast at hq
  rw [hq]
  ring

/-- The frequency-scaled regularized potential satisfies all five axioms of `Potential`. -/
theorem maskedDigitPotential_potential (hh : S.chi < S.h₂) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    Potential (fun t => S.maskedDigitPotential δ (2 * Real.pi * (S.diffScale : ℝ) * t)) := by
  let c : ℝ := 2 * Real.pi * (S.diffScale : ℝ)
  let u (t : ℝ) : ℝ := ‖S.digitChar (c * t)‖ ^ 2
  let w (t : ℝ) : ℝ := positiveMask δ (u t)
  let G (t : ℝ) : ℝ := S.maskedDigitPotential δ (c * t)
  have hu_eq (t : ℝ) : u t =
      ∑ q₁ ∈ S.positiveScores, ∑ q₂ ∈ S.positiveScores,
        (S.weights q₁).toReal * (S.weights q₂).toReal *
          Real.cos (2 * Real.pi * (S.normDiffInt q₁ q₂ : ℝ) * t) :=
    S.norm_sq_digitChar_scaled_eq_cos hh t
  have hu_le (t : ℝ) : u t ≤ 1 := by
    have hn := S.norm_digitChar_le_one (c * t)
    nlinarith [norm_nonneg (S.digitChar (c * t))]
  have hw_pos (t : ℝ) : 0 < w t := positiveMask_pos hδ (sq_nonneg _)
  have hw_le (t : ℝ) : w t ≤ 1 := positiveMask_le_one hδ (hu_le t)
  have hsum_pp : ∑ q₁ ∈ S.positiveScores, ∑ q₂ ∈ S.positiveScores,
      (S.weights q₁).toReal * (S.weights q₂).toReal = 1 := by
    rw [← sum_mul_sum, S.sum_positiveScores_weights, mul_one]
  have h1_sub_u (t : ℝ) : 1 - u t =
      ∑ q₁ ∈ S.positiveScores, ∑ q₂ ∈ S.positiveScores,
        (S.weights q₁).toReal * (S.weights q₂).toReal *
          (1 - Real.cos (2 * Real.pi * (S.normDiffInt q₁ q₂ : ℝ) * t)) := by
    rw [hu_eq]
    nth_rw 1 [← hsum_pp]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun q₁ _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun q₂ _ => by ring
  have hperiodic : Function.Periodic G 1 := by
    intro t
    change -Real.log (positiveMask δ (u (t + 1))) = -Real.log (positiveMask δ (u t))
    refine congrArg (fun z => -Real.log (positiveMask δ z)) ?_
    rw [hu_eq, hu_eq]
    refine sum_congr rfl fun q₁ _ => sum_congr rfl fun q₂ _ => ?_
    congr 1
    rw [show 2 * Real.pi * (S.normDiffInt q₁ q₂ : ℝ) * (t + 1) =
        2 * Real.pi * (S.normDiffInt q₁ q₂ : ℝ) * t +
          (S.normDiffInt q₁ q₂ : ℤ) * (2 * Real.pi) by ring]
    exact Real.cos_add_int_mul_two_pi _ _
  have hu_smooth : ContDiff ℝ 2 u := by
    have hfun : u = fun t => ∑ q₁ ∈ S.positiveScores, ∑ q₂ ∈ S.positiveScores,
        (S.weights q₁).toReal * (S.weights q₂).toReal *
          Real.cos (2 * Real.pi * (S.normDiffInt q₁ q₂ : ℝ) * t) := funext hu_eq
    rw [hfun]
    refine ContDiff.sum fun q₁ _ => ContDiff.sum fun q₂ _ => ?_
    exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  refine ⟨?_, hperiodic, ?_, ?_, ?_⟩
  · intro t
    change 0 ≤ -Real.log (w t)
    exact neg_nonneg.mpr (Real.log_nonpos (hw_pos t).le (hw_le t))
  · have hw_smooth : ContDiff ℝ 2 w :=
      (contDiff_const.mul hu_smooth).add contDiff_const
    exact (hw_smooth.log (fun t => (hw_pos t).ne')).neg
  · change -Real.log (positiveMask δ (u 0)) = 0
    have hu0 : u 0 = 1 := by
      rw [hu_eq]
      simpa using hsum_pp
    rw [hu0, positiveMask, mul_one, sub_add_cancel, Real.log_one, neg_zero]
  · -- Quadratic lower bound via `1 - cos(2π k t)` and compactness off zero.
    obtain ⟨q₁, h₁, q₂, h₂, hne⟩ := S.exists_two_positiveScores hh
    let d₀ : ℤ := S.normDiffInt q₁ q₂
    have hd₀_ne : d₀ ≠ 0 := by
      intro h0
      have hq := S.normDiffInt_eq hh h₁ h₂
      change (d₀ : ℚ) = _ at hq
      rw [h0, Int.cast_zero] at hq
      have hsub : (q₁ : ℚ) - (q₂ : ℚ) = 0 :=
        mul_left_cancel₀ (S.diffScale_pos hh).ne' (by rw [mul_zero]; exact hq.symm)
      exact hne (Subtype.ext (sub_eq_zero.mp hsub))
    have hd₀_ge : (1 : ℝ) ≤ |(d₀ : ℝ)| := by
      have : (1 : ℤ) ≤ |d₀| := Int.one_le_abs hd₀_ne
      exact_mod_cast this
    let r₀ : ℝ := 1 / (2 * |(d₀ : ℝ)|)
    have hr₀_pos : 0 < r₀ := by dsimp [r₀]; positivity
    have hr₀_le : r₀ ≤ 1 / 2 := by
      dsimp [r₀]
      rw [div_le_div_iff_of_pos_left one_pos (by positivity) (by norm_num)]
      linarith
    have hp₁ : 0 < (S.weights q₁).toReal := (mem_filter.mp h₁).2
    have hp₂ : 0 < (S.weights q₂).toReal := (mem_filter.mp h₂).2
    -- Positivity of `1 - u t` on non-integers via gcd = 1.
    have hpos_nonint : ∀ t : ℝ, (∀ m : ℤ, t ≠ m) → 0 < 1 - u t := by
      intro t hnt
      have hnn : ∀ a ∈ S.positiveScores, ∀ b ∈ S.positiveScores,
          0 ≤ (S.weights a).toReal * (S.weights b).toReal *
            (1 - Real.cos (2 * Real.pi * (S.normDiffInt a b : ℝ) * t)) := fun a _ b _ =>
        mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          (sub_nonneg.mpr (Real.cos_le_one _))
      have hnonneg : 0 ≤ 1 - u t := by
        rw [h1_sub_u]
        exact sum_nonneg fun a ha => sum_nonneg fun b hb => hnn a ha b hb
      rcases hnonneg.eq_or_lt with h0 | hpos
      · exfalso
        have hzero_all : ∀ a ∈ S.positiveScores, ∀ b ∈ S.positiveScores,
            (S.weights a).toReal * (S.weights b).toReal *
              (1 - Real.cos (2 * Real.pi * (S.normDiffInt a b : ℝ) * t)) = 0 := by
          have hsum0 : ∑ a ∈ S.positiveScores, ∑ b ∈ S.positiveScores,
              (S.weights a).toReal * (S.weights b).toReal *
                (1 - Real.cos (2 * Real.pi * (S.normDiffInt a b : ℝ) * t)) = 0 := by
            rw [← h1_sub_u]; exact h0.symm
          rw [sum_eq_zero_iff_of_nonneg (fun a ha => sum_nonneg fun b hb => hnn a ha b hb)] at hsum0
          intro a ha b hb
          exact (sum_eq_zero_iff_of_nonneg (fun b hb => hnn a ha b hb)).mp (hsum0 a ha) b hb
        have ht_int : ∀ k ∈ S.normDiffIntSet, ∃ m : ℤ, (k : ℝ) * t = m := by
          intro k hk
          obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp hk
          obtain ⟨ha, hb⟩ := mem_product.mp hab
          have hpa : 0 < (S.weights a).toReal := (mem_filter.mp ha).2
          have hpb : 0 < (S.weights b).toReal := (mem_filter.mp hb).2
          have h1c : 1 - Real.cos (2 * Real.pi * ((S.normDiffInt a b : ℝ) * t)) = 0 := by
            have hz := hzero_all a ha b hb
            rw [← mul_assoc]
            exact (mul_eq_zero.mp hz).resolve_left (mul_pos hpa hpb).ne'
          rw [one_sub_cos_two_pi] at h1c
          have hsin0 : Real.sin (Real.pi * ((S.normDiffInt a b : ℝ) * t)) = 0 := by
            nlinarith [sq_nonneg (Real.sin (Real.pi * ((S.normDiffInt a b : ℝ) * t)))]
          obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin0
          refine ⟨m, ?_⟩
          apply mul_left_cancel₀ Real.pi_ne_zero
          linarith [hm]
        obtain ⟨m, hm⟩ := int_of_mul_int_of_gcd_eq_one S.normDiffIntSet
          (S.normDiffIntSet_gcd_eq_one hh) ht_int
        exact hnt m hm
      · exact hpos
    -- Minimum of `1 - u` on the compact interval `[r₀, 1/2]`.
    have hcont : Continuous (fun t => 1 - u t) :=
      continuous_const.sub hu_smooth.continuous
    have hne_Icc : (Set.Icc r₀ (1 / 2 : ℝ)).Nonempty := ⟨r₀, le_rfl, hr₀_le⟩
    obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := isCompact_Icc.exists_isMinOn hne_Icc hcont.continuousOn
    have hm_pos : 0 < 1 - u t₀ := by
      apply hpos_nonint t₀
      intro m hm
      have hgt : (0 : ℝ) < (m : ℝ) := by linarith [ht₀_mem.1, hr₀_pos]
      have hlt : (m : ℝ) < 1 := by linarith [ht₀_mem.2]
      have hm_gt : (0 : ℤ) < m := by exact_mod_cast hgt
      have hm_lt : m < 1 := by exact_mod_cast hlt
      omega
    let c₀ : ℝ := min (8 * (S.weights q₁).toReal * (S.weights q₂).toReal) (4 * (1 - u t₀))
    have hc₀_pos : 0 < c₀ := lt_min (by positivity) (by positivity)
    have hquad_Icc : ∀ x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), c₀ * x ^ 2 ≤ 1 - u x := by
      intro x hx
      have heven : 1 - u (-x) = 1 - u x := by
        rw [h1_sub_u, h1_sub_u]
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        congr 2
        rw [mul_neg, Real.cos_neg]
      have hnonneg_x : ∀ y ∈ Set.Icc (0 : ℝ) (1 / 2), c₀ * y ^ 2 ≤ 1 - u y := by
        intro y hy
        by_cases hsmall : y ≤ r₀
        · have hterm : (S.weights q₁).toReal * (S.weights q₂).toReal *
              (1 - Real.cos (2 * Real.pi * (d₀ : ℝ) * y)) ≤ 1 - u y := by
            rw [h1_sub_u]
            have hinner := single_le_sum
              (f := fun b => (S.weights q₁).toReal * (S.weights b).toReal *
                (1 - Real.cos (2 * Real.pi * (S.normDiffInt q₁ b : ℝ) * y)))
              (fun b _ => mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
                (sub_nonneg.mpr (Real.cos_le_one _))) h₂
            have houter := single_le_sum
              (f := fun a => ∑ b ∈ S.positiveScores,
                (S.weights a).toReal * (S.weights b).toReal *
                  (1 - Real.cos (2 * Real.pi * (S.normDiffInt a b : ℝ) * y)))
              (fun a _ => sum_nonneg fun b _ =>
                mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
                  (sub_nonneg.mpr (Real.cos_le_one _))) h₁
            exact hinner.trans houter
          have hdy : |(d₀ : ℝ) * y| ≤ 1 / 2 := by
            rw [abs_mul, abs_of_nonneg hy.1]
            have := mul_le_mul_of_nonneg_left hsmall (abs_nonneg (d₀ : ℝ))
            have hr₀_mul : |(d₀ : ℝ)| * r₀ = 1 / 2 := by
              dsimp [r₀]
              have : |(d₀ : ℝ)| ≠ 0 := by linarith
              field_simp
            linarith
          have hcos := eight_mul_sq_le_one_sub_cos hdy
          rw [show 2 * Real.pi * ((d₀ : ℝ) * y) = 2 * Real.pi * (d₀ : ℝ) * y by ring] at hcos
          have hdsq : 1 ≤ (d₀ : ℝ) ^ 2 := by
            have := pow_le_pow_left₀ zero_le_one hd₀_ge 2
            rwa [one_pow, sq_abs] at this
          have h8y : 8 * y ^ 2 ≤ 1 - Real.cos (2 * Real.pi * (d₀ : ℝ) * y) := by
            calc
              8 * y ^ 2 ≤ 8 * ((d₀ : ℝ) ^ 2 * y ^ 2) := by
                nlinarith [sq_nonneg y]
              _ = 8 * ((d₀ : ℝ) * y) ^ 2 := by ring
              _ ≤ _ := hcos
          calc
            c₀ * y ^ 2 ≤ (8 * (S.weights q₁).toReal * (S.weights q₂).toReal) * y ^ 2 :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
            _ = (S.weights q₁).toReal * (S.weights q₂).toReal * (8 * y ^ 2) := by ring
            _ ≤ (S.weights q₁).toReal * (S.weights q₂).toReal *
                (1 - Real.cos (2 * Real.pi * (d₀ : ℝ) * y)) :=
              mul_le_mul_of_nonneg_left h8y (mul_pos hp₁ hp₂).le
            _ ≤ 1 - u y := hterm
        · have hy_mem : y ∈ Set.Icc r₀ (1 / 2) := ⟨le_of_not_ge hsmall, hy.2⟩
          have hmin_y : 1 - u t₀ ≤ 1 - u y := ht₀_min hy_mem
          have hysq : 4 * y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
          calc
            c₀ * y ^ 2 ≤ (4 * (1 - u t₀)) * y ^ 2 :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
            _ = (1 - u t₀) * (4 * y ^ 2) := by ring
            _ ≤ (1 - u t₀) * 1 := mul_le_mul_of_nonneg_left hysq hm_pos.le
            _ = 1 - u t₀ := mul_one _
            _ ≤ 1 - u y := hmin_y
      rcases le_total 0 x with h | h
      · exact hnonneg_x x ⟨h, hx.2⟩
      · have hneg := hnonneg_x (-x) ⟨neg_nonneg.mpr h, by linarith [hx.1]⟩
        rwa [neg_sq, heven] at hneg
    refine ⟨(1 - δ) * c₀, mul_pos (sub_pos.mpr hδ.2) hc₀_pos, fun t => ?_⟩
    let k : ℤ := ⌊t + 1 / 2⌋
    let x : ℝ := t - (k : ℝ)
    have hx_mem : x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
      dsimp [x, k]
      constructor
      · linarith [Int.floor_le (t + 1 / 2)]
      · linarith [Int.lt_floor_add_one (t + 1 / 2)]
    have hGt : G t = G x := by
      have h := hperiodic.int_mul k x
      have htx : x + (k : ℝ) * 1 = t := by dsimp [x]; ring
      rw [htx] at h
      exact h
    have hlog_ge : (1 - δ) * (1 - u x) ≤ G x := by
      change (1 - δ) * (1 - u x) ≤ -Real.log (w x)
      have hle := Real.log_le_sub_one_of_pos (hw_pos x)
      unfold w positiveMask at hle ⊢
      linarith
    have hdist : distanceToInteger t ^ 2 = x ^ 2 := by
      unfold distanceToInteger
      exact sq_abs x
    change (1 - δ) * c₀ * distanceToInteger t ^ 2 ≤ G t
    rw [hGt, hdist]
    calc
      (1 - δ) * c₀ * x ^ 2 = (1 - δ) * (c₀ * x ^ 2) := by ring
      _ ≤ (1 - δ) * (1 - u x) :=
        mul_le_mul_of_nonneg_left (hquad_Icc x hx_mem) (sub_pos.mpr hδ.2).le
      _ ≤ G x := hlog_ge

/-- Normalized integer alphabet for the single-digit masked difference variable. -/
def diffAlphabet : Finset ℚ :=
  insert (0 : ℚ) ((S.positiveScores ×ˢ S.positiveScores).image
    (fun p => (S.normDiffInt p.1 p.2 : ℚ)))

theorem zero_mem_diffAlphabet : (0 : ℚ) ∈ S.diffAlphabet :=
  mem_insert_self _ _

theorem diffAlphabet_isInt {x : ℚ} (hx : x ∈ S.diffAlphabet) :
    ∃ k : ℤ, x = (k : ℚ) := by
  rcases mem_insert.mp hx with rfl | hx'
  · exact ⟨0, by simp⟩
  · obtain ⟨p, _, rfl⟩ := mem_image.mp hx'
    exact ⟨S.normDiffInt p.1 p.2, rfl⟩

/-- Unregularized difference point mass on the normalized alphabet. -/
def rawDiffMass (x : ℚ) : ℝ :=
  ∑ p ∈ (S.positiveScores ×ˢ S.positiveScores).filter
      (fun p => (S.normDiffInt p.1 p.2 : ℚ) = x),
    (S.weights p.1).toReal * (S.weights p.2).toReal

theorem rawDiffMass_nonneg (x : ℚ) : 0 ≤ S.rawDiffMass x :=
  sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem sum_rawDiffMass : ∑ x ∈ S.diffAlphabet, S.rawDiffMass x = 1 := by
  classical
  unfold rawDiffMass
  rw [sum_fiberwise_of_maps_to (t := S.diffAlphabet)
    (g := fun p : S.scores × S.scores => (S.normDiffInt p.1 p.2 : ℚ))
    (fun p hp => mem_insert_of_mem (mem_image.mpr ⟨p, hp, rfl⟩))]
  simp only [sum_product, ← sum_mul_sum, S.sum_positiveScores_weights, mul_one]

/-- Regularized difference point mass with parameter `δ`. -/
def maskedDiffMass (δ : ℝ) (x : ℚ) : ℝ :=
  (1 - δ) * S.rawDiffMass x + if x = 0 then δ else 0

theorem maskedDiffMass_nonneg {δ : ℝ} (hδ : δ ∈ Set.Icc 0 1) (x : ℚ) :
    0 ≤ S.maskedDiffMass δ x := by
  unfold maskedDiffMass
  have h1 : 0 ≤ (1 - δ) * S.rawDiffMass x :=
    mul_nonneg (sub_nonneg.mpr hδ.2) (S.rawDiffMass_nonneg x)
  split_ifs
  · linarith [hδ.1]
  · linarith

theorem sum_maskedDiffMass (δ : ℝ) : ∑ x ∈ S.diffAlphabet, S.maskedDiffMass δ x = 1 := by
  unfold maskedDiffMass
  rw [sum_add_distrib, ← mul_sum, S.sum_rawDiffMass, mul_one,
    sum_ite_eq' S.diffAlphabet (0 : ℚ) (fun _ => δ), if_pos S.zero_mem_diffAlphabet]
  ring

/-- The masked single-digit difference distribution as a `PMF` on `S.diffAlphabet`. -/
def maskedDiffPMF (δ : ℝ) (hδ : δ ∈ Set.Icc 0 1) : PMF S.diffAlphabet :=
  PMF.ofFintype (fun x : S.diffAlphabet => ENNReal.ofReal (S.maskedDiffMass δ x.1)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => S.maskedDiffMass_nonneg hδ x.1)]
    have hsum : ∑ x : S.diffAlphabet, S.maskedDiffMass δ x.1 = 1 := by
      rw [Finset.sum_coe_sort S.diffAlphabet (S.maskedDiffMass δ)]
      exact S.sum_maskedDiffMass δ
    rw [hsum, ENNReal.ofReal_one])

theorem maskedDiffPMF_toReal {δ : ℝ} (hδ : δ ∈ Set.Icc 0 1) (x : S.diffAlphabet) :
    (S.maskedDiffPMF δ hδ x).toReal = S.maskedDiffMass δ x.1 := by
  unfold maskedDiffPMF
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (S.maskedDiffMass_nonneg hδ x.1)]

/-- Characteristic function identity connecting `maskedDiffPMF` to `maskedDigitPotential`. -/
theorem charFun_maskedDiffPMF (hh : S.chi < S.h₂) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (u : ℝ) :
    (∑ x : S.diffAlphabet,
      ((S.maskedDiffPMF δ (Set.Ioo_subset_Icc_self hδ) x).toReal : ℂ) *
        Complex.exp (Complex.I * (((x : ℚ) : ℝ) * (2 * Real.pi * u) : ℝ))) =
      ((Real.exp (-S.maskedDigitPotential δ (2 * Real.pi * (S.diffScale : ℝ) * u)) : ℝ) : ℂ) := by
  classical
  have hpos : 0 < positiveMask δ (‖S.digitChar (2 * Real.pi * (S.diffScale : ℝ) * u)‖ ^ 2) :=
    positiveMask_pos hδ (sq_nonneg _)
  rw [maskedDigitPotential, neg_neg, Real.exp_log hpos]
  simp_rw [S.maskedDiffPMF_toReal]
  rw [Finset.sum_coe_sort S.diffAlphabet
    (fun x : ℚ => (S.maskedDiffMass δ x : ℂ) *
      Complex.exp (Complex.I * (((x : ℚ) : ℝ) * (2 * Real.pi * u) : ℝ)))]
  unfold maskedDiffMass
  simp_rw [Complex.ofReal_add, add_mul, sum_add_distrib]
  have hsecond : (∑ x ∈ S.diffAlphabet,
      ((if x = 0 then δ else 0 : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((x : ℚ) : ℝ) * (2 * Real.pi * u) : ℝ))) = (δ : ℂ) := by
    have hite : ∀ x ∈ S.diffAlphabet,
        ((if x = 0 then δ else 0 : ℝ) : ℂ) *
          Complex.exp (Complex.I * (((x : ℚ) : ℝ) * (2 * Real.pi * u) : ℝ)) =
        if x = 0 then (δ : ℂ) else 0 := by
      intro x _
      split_ifs with h
      · subst h; simp
      · simp
    rw [sum_congr rfl hite, sum_ite_eq' S.diffAlphabet (0 : ℚ) (fun _ => (δ : ℂ)),
      if_pos S.zero_mem_diffAlphabet]
  rw [hsecond]
  have hfirst : (∑ x ∈ S.diffAlphabet,
      (((1 - δ) * S.rawDiffMass x : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((x : ℚ) : ℝ) * (2 * Real.pi * u) : ℝ))) =
      ((1 - δ : ℝ) : ℂ) * ((‖S.digitChar (2 * Real.pi * (S.diffScale : ℝ) * u)‖ ^ 2 : ℝ) : ℂ) := by
    have hstep : ∀ x ∈ S.diffAlphabet,
        (((1 - δ) * S.rawDiffMass x : ℝ) : ℂ) *
          Complex.exp (Complex.I * (((x : ℚ) : ℝ) * (2 * Real.pi * u) : ℝ)) =
        ((1 - δ : ℝ) : ℂ) *
          ((S.rawDiffMass x : ℂ) *
            Complex.exp (Complex.I * (((x : ℚ) : ℝ) * (2 * Real.pi * u) : ℝ))) := fun x _ => by
      rw [Complex.ofReal_mul, mul_assoc]
    rw [sum_congr rfl hstep, ← mul_sum]
    congr 1
    rw [S.norm_sq_digitChar_eq_complex, ← sum_product']
    unfold rawDiffMass
    simp_rw [Complex.ofReal_sum, sum_mul]
    refine (sum_congr rfl fun x _ => sum_congr rfl fun p hp => ?_).trans
      (sum_fiberwise_of_maps_to (t := S.diffAlphabet)
        (g := fun p : S.scores × S.scores => (S.normDiffInt p.1 p.2 : ℚ))
        (fun p hp => mem_insert_of_mem (mem_image.mpr ⟨p, hp, rfl⟩)) _)
    obtain ⟨hp_mem, hp_eq⟩ := mem_filter.mp hp
    obtain ⟨h₁, h₂⟩ := mem_product.mp hp_mem
    congr 4
    have hq := congrArg (fun q : ℚ => (q : ℝ)) (S.normDiffInt_eq hh h₁ h₂)
    have hx_eq := congrArg (fun q : ℚ => (q : ℝ)) hp_eq
    push_cast at hq hx_eq
    rw [← hx_eq, hq]
    ring
  rw [hfirst]
  unfold positiveMask
  push_cast
  rfl

end
end System
end RationalSelfSimilarMeasures
