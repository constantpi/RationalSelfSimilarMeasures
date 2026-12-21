import RationalSelfSimilarMeasures.Section15Normalize
import RationalSelfSimilarMeasures.ThinnedBlock
import RationalSelfSimilarMeasures.Arithmetic
import RationalSelfSimilarMeasures.PositiveMask

/-!
# Section 15.2 (Part B): Block Decomposition, Equations (59)–(60), and the `p = 0` Branch

Given a normalized system `S : System` with `S.chi < S.h`:
1. Proves a general positive-mask `Potential` theorem (`intDistPotential_potential`) for any
   finite probability distribution on `ℤ` whose positive-mass differences have gcd `1`.
2. Constructs the length-`N` integer-scaled blocks `V = b^(N-1) ∑_{i<N} r^i D_i`, splits into
   typical (`ω = false`) and exceptional (`ω = true`) events based on the middle `N - 2` digits,
   and chooses `(κ, θ, d₀, g, N)` without circularity.
3. Proves **Equation (59)** (`condBlockMass_false_le`), gcd `1` for both conditional block
   distributions using the independent endpoint digits, **Equation (60)** (`exists_mask_param_eq60`),
   and `Potential (G b')` for both `b' : Bool`.
4. Handles the **`p = 0` case** (see [Block parameters and the two conditional masks](../PROOF.md#block-parameters-and-the-two-conditional-masks)): proves injectivity of finite sums of aggregated
   block values first via `blockSum_injective_of_gap`, deduces `Q_k^blk = (∑ q(v)^2)^k`, and
   proves `S_blk.chi < S_blk.h₂` so Section 8 applies directly.
-/

open scoped BigOperators ENNReal Classical
open Finset Filter Topology

namespace RationalSelfSimilarMeasures

noncomputable section

/-! ### Part 1: Positive-mask potential for a general finite integer distribution -/

private theorem exists_int_lincomb_gcd (A : Finset ℤ) :
    ∃ c : ℤ → ℤ, ∑ k ∈ A, c k * k = ((A.gcd (fun k : ℤ => k.natAbs) : ℕ) : ℤ) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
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
    have hsum : ∑ k ∈ s, (if k = a then u * sg else v * c k) * k = v * ∑ k ∈ s, c k * k := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have hne : k ≠ a := fun h => has (h ▸ hk)
      rw [if_neg hne]
      ring
    rw [hsum, hc, hsg]
    change u * sg * a + v * ((s.gcd fun k : ℤ => k.natAbs : ℕ) : ℤ) =
      (sg * a) * u + ((s.gcd fun k : ℤ => k.natAbs : ℕ) : ℤ) * v
    ring

private theorem int_of_mul_int_of_gcd_one (A : Finset ℤ)
    (hg : A.gcd (fun k : ℤ => k.natAbs) = 1)
    {t : ℝ} (ht : ∀ k ∈ A, ∃ m : ℤ, (k : ℝ) * t = m) : ∃ m : ℤ, t = m := by
  obtain ⟨c, hc⟩ := exists_int_lincomb_gcd A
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
      rw [sum_mul]; exact sum_congr rfl fun _ _ => mul_assoc _ _ _
    _ = ∑ k ∈ A, (c k : ℝ) * ((if hk : k ∈ A then m k hk else 0 : ℤ) : ℝ) :=
      sum_congr rfl fun k hk => by rw [dif_pos hk, hm k hk]
    _ = _ := by push_cast; rfl

private theorem one_sub_cos_two_pi' (x : ℝ) :
    1 - Real.cos (2 * Real.pi * x) = 2 * Real.sin (Real.pi * x) ^ 2 := by
  have h1 := Real.cos_two_mul' (Real.pi * x)
  have h2 := Real.cos_sq_add_sin_sq (Real.pi * x)
  rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, h1]
  linarith

private theorem eight_sq_le_one_sub_cos {x : ℝ} (hx : |x| ≤ 1 / 2) :
    8 * x ^ 2 ≤ 1 - Real.cos (2 * Real.pi * x) := by
  have hsin : 2 * |x| ≤ |Real.sin (Real.pi * x)| := by
    have h0 : 0 ≤ Real.pi * |x| := mul_nonneg Real.pi_pos.le (abs_nonneg _)
    have h1 : Real.pi * |x| ≤ Real.pi / 2 := by
      have := mul_le_mul_of_nonneg_left hx Real.pi_pos.le
      linarith
    have hmul := Real.mul_le_sin h0 h1
    have hsimp : 2 / Real.pi * (Real.pi * |x|) = 2 * |x| := by field_simp [Real.pi_ne_zero]
    rw [hsimp] at hmul
    have hsin_nn : 0 ≤ Real.sin (Real.pi * |x|) :=
      Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
    have habs : |Real.sin (Real.pi * x)| = Real.sin (Real.pi * |x|) := by
      rcases le_total 0 x with h | h
      · rw [abs_of_nonneg h] at hsin_nn ⊢; exact abs_of_nonneg hsin_nn
      · rw [abs_of_nonpos h] at hsin_nn ⊢
        rw [show Real.pi * x = -(Real.pi * -x) by ring, Real.sin_neg, abs_neg, abs_of_nonneg hsin_nn]
    rw [habs]
    exact hmul
  have hsq : (2 * |x|) ^ 2 ≤ |Real.sin (Real.pi * x)| ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsin 2
  rw [mul_pow, sq_abs, sq_abs] at hsq
  rw [one_sub_cos_two_pi']
  linarith

/-- Characteristic function of a finite integer distribution `(I, μ)` at frequency `t`. -/
def intDistChar (I : Finset ℤ) (μ : ℤ → ℝ) (t : ℝ) : ℂ :=
  ∑ v ∈ I, (μ v : ℂ) * Complex.exp (↑((v : ℝ) * t) * Complex.I)

/-- Positive mask `w(t) = (1 - ε₀) |φ(2π t)|² + ε₀`. -/
def intDistMask (I : Finset ℤ) (μ : ℤ → ℝ) (ε₀ t : ℝ) : ℝ :=
  positiveMask ε₀ (‖intDistChar I μ (2 * Real.pi * t)‖ ^ 2)

/-- Regularized potential `G(t) = -log w(t)`. -/
def intDistPotential (I : Finset ℤ) (μ : ℤ → ℝ) (ε₀ t : ℝ) : ℝ :=
  -Real.log (intDistMask I μ ε₀ t)

/-- Alphabet of integer differences (always containing `0`). -/
def intDistDiffAlphabet (I : Finset ℤ) : Finset ℤ :=
  insert 0 ((I ×ˢ I).image fun p => p.1 - p.2)

/-- Unregularized difference point mass `(μ - μ')(d)`. -/
def intDistRawDiffMass (I : Finset ℤ) (μ : ℤ → ℝ) (d : ℤ) : ℝ :=
  ∑ p ∈ (I ×ˢ I).filter (fun p => p.1 - p.2 = d), μ p.1 * μ p.2

/-- Regularized difference point mass `Δ(d) = (1 - ε₀)(μ - μ')(d) + ε₀ 1_{d=0}`. -/
def intDistMaskedDiffMass (I : Finset ℤ) (μ : ℤ → ℝ) (ε₀ : ℝ) (d : ℤ) : ℝ :=
  (1 - ε₀) * intDistRawDiffMass I μ d + if d = 0 then ε₀ else 0

theorem norm_intDistChar_le_one {I : Finset ℤ} {μ : ℤ → ℝ}
    (hμ_nn : ∀ v ∈ I, 0 ≤ μ v) (hμ_sum : ∑ v ∈ I, μ v = 1) (t : ℝ) :
    ‖intDistChar I μ t‖ ≤ 1 := by
  unfold intDistChar
  refine (norm_sum_le _ _).trans ?_
  rw [← hμ_sum]
  refine sum_le_sum fun v hv => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ_nn v hv),
    Complex.norm_exp_ofReal_mul_I, mul_one]

theorem norm_sq_intDistChar_eq_complex (I : Finset ℤ) (μ : ℤ → ℝ) (t : ℝ) :
    ((‖intDistChar I μ t‖ ^ 2 : ℝ) : ℂ) =
      ∑ v₁ ∈ I, ∑ v₂ ∈ I,
        ((μ v₁ * μ v₂ : ℝ) : ℂ) * Complex.exp (Complex.I * ((((v₁ - v₂ : ℤ) : ℝ) * t : ℝ) : ℂ)) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, intDistChar, map_sum, sum_mul]
  refine sum_congr rfl fun v₁ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v₂ _ => ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  have hconj : starRingEnd ℂ (↑((v₂ : ℝ) * t) * Complex.I) = -(↑((v₂ : ℝ) * t) * Complex.I) := by
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [hconj]
  have hexp : Complex.exp (↑((v₁ : ℝ) * t) * Complex.I) *
      Complex.exp (-(↑((v₂ : ℝ) * t) * Complex.I)) =
      Complex.exp (Complex.I * ((((v₁ - v₂ : ℤ) : ℝ) * t : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc
    ((μ v₁ : ℂ) * Complex.exp (↑((v₁ : ℝ) * t) * Complex.I)) *
        ((μ v₂ : ℂ) * Complex.exp (-(↑((v₂ : ℝ) * t) * Complex.I)))
        = ((μ v₁ * μ v₂ : ℝ) : ℂ) *
            (Complex.exp (↑((v₁ : ℝ) * t) * Complex.I) *
              Complex.exp (-(↑((v₂ : ℝ) * t) * Complex.I))) := by push_cast; ring
    _ = _ := by rw [hexp]

theorem norm_sq_intDistChar_eq_cos (I : Finset ℤ) (μ : ℤ → ℝ) (t : ℝ) :
    ‖intDistChar I μ (2 * Real.pi * t)‖ ^ 2 =
      ∑ v₁ ∈ I, ∑ v₂ ∈ I, μ v₁ * μ v₂ * Real.cos (2 * Real.pi * ((v₁ - v₂ : ℤ) : ℝ) * t) := by
  have h := congrArg Complex.re (norm_sq_intDistChar_eq_complex I μ (2 * Real.pi * t))
  simp only [Complex.ofReal_re, Complex.re_sum, Complex.re_ofReal_mul] at h
  rw [h]
  refine sum_congr rfl fun v₁ _ => sum_congr rfl fun v₂ _ => ?_
  congr 1
  rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  congr 1; ring

theorem intDistRawDiffMass_nonneg {I : Finset ℤ} {μ : ℤ → ℝ}
    (hμ_nn : ∀ v ∈ I, 0 ≤ μ v) (d : ℤ) : 0 ≤ intDistRawDiffMass I μ d :=
  sum_nonneg fun p hp =>
    mul_nonneg (hμ_nn p.1 (mem_product.mp (mem_filter.mp hp).1).1)
      (hμ_nn p.2 (mem_product.mp (mem_filter.mp hp).1).2)

theorem sum_intDistRawDiffMass {I : Finset ℤ} {μ : ℤ → ℝ} (hμ_sum : ∑ v ∈ I, μ v = 1) :
    ∑ d ∈ intDistDiffAlphabet I, intDistRawDiffMass I μ d = 1 := by
  unfold intDistRawDiffMass
  rw [sum_fiberwise_of_maps_to (t := intDistDiffAlphabet I)
    (g := fun p : ℤ × ℤ => p.1 - p.2)
    (fun p hp => mem_insert_of_mem (mem_image.mpr ⟨p, hp, rfl⟩))]
  simp only [sum_product, ← sum_mul_sum, hμ_sum, mul_one]

theorem intDistMaskedDiffMass_nonneg {I : Finset ℤ} {μ : ℤ → ℝ}
    (hμ_nn : ∀ v ∈ I, 0 ≤ μ v) {ε₀ : ℝ} (hε : ε₀ ∈ Set.Icc (0 : ℝ) 1) (d : ℤ) :
    0 ≤ intDistMaskedDiffMass I μ ε₀ d := by
  unfold intDistMaskedDiffMass
  have h1 : 0 ≤ (1 - ε₀) * intDistRawDiffMass I μ d :=
    mul_nonneg (sub_nonneg.mpr hε.2) (intDistRawDiffMass_nonneg hμ_nn d)
  split_ifs <;> linarith [hε.1]

theorem sum_intDistMaskedDiffMass {I : Finset ℤ} {μ : ℤ → ℝ}
    (hμ_sum : ∑ v ∈ I, μ v = 1) (ε₀ : ℝ) :
    ∑ d ∈ intDistDiffAlphabet I, intDistMaskedDiffMass I μ ε₀ d = 1 := by
  unfold intDistMaskedDiffMass
  have h0mem : (0 : ℤ) ∈ intDistDiffAlphabet I := mem_insert_self _ _
  rw [sum_add_distrib, ← mul_sum, sum_intDistRawDiffMass hμ_sum, mul_one,
    sum_ite_eq' (intDistDiffAlphabet I) (0 : ℤ) (fun _ => ε₀), if_pos h0mem]
  ring

theorem intDistRawDiffMass_le_max {I : Finset ℤ} {μ : ℤ → ℝ}
    (hμ_nn : ∀ v ∈ I, 0 ≤ μ v) (hμ_sum : ∑ v ∈ I, μ v = 1)
    {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ v ∈ I, μ v ≤ M) (d : ℤ) :
    intDistRawDiffMass I μ d ≤ M := by
  unfold intDistRawDiffMass
  rw [sum_filter, sum_product]
  calc
    ∑ v₁ ∈ I, ∑ v₂ ∈ I, (if v₁ - v₂ = d then μ v₁ * μ v₂ else 0)
        ≤ ∑ v₁ ∈ I, μ v₁ * M := by
          refine sum_le_sum fun v₁ hv₁ => ?_
          have hrew : ∀ v₂ ∈ I, (if v₁ - v₂ = d then μ v₁ * μ v₂ else 0) =
              if v₂ = v₁ - d then μ v₁ * μ v₂ else 0 := fun v₂ _ => by
            congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩
          rw [sum_congr rfl hrew, sum_ite_eq' I (v₁ - d) (fun v₂ => μ v₁ * μ v₂)]
          split_ifs with hmem
          · exact mul_le_mul_of_nonneg_left (hM (v₁ - d) hmem) (hμ_nn v₁ hv₁)
          · exact mul_nonneg (hμ_nn v₁ hv₁) hM_nn
    _ = M := by rw [← sum_mul, hμ_sum, one_mul]

theorem intDistMaskedDiffMass_le {I : Finset ℤ} {μ : ℤ → ℝ}
    (hμ_nn : ∀ v ∈ I, 0 ≤ μ v) (hμ_sum : ∑ v ∈ I, μ v = 1)
    {ε₀ : ℝ} (hε : ε₀ ∈ Set.Icc (0 : ℝ) 1)
    {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ v ∈ I, μ v ≤ M) (d : ℤ) :
    intDistMaskedDiffMass I μ ε₀ d ≤ (1 - ε₀) * M + ε₀ := by
  unfold intDistMaskedDiffMass
  have hraw := intDistRawDiffMass_le_max hμ_nn hμ_sum hM_nn hM d
  have h1 := mul_le_mul_of_nonneg_left hraw (sub_nonneg.mpr hε.2)
  split_ifs <;> linarith [hε.1]

/-- Characteristic function of the regularized difference distribution `Δ` at `2π u` equals
`exp(-G(u))`. -/
theorem charFun_intDistMaskedDiffMass {I : Finset ℤ} {μ : ℤ → ℝ}
    {ε₀ : ℝ} (hε : ε₀ ∈ Set.Ioo (0 : ℝ) 1) (u : ℝ) :
    (∑ d ∈ intDistDiffAlphabet I,
      (intDistMaskedDiffMass I μ ε₀ d : ℂ) *
        Complex.exp (Complex.I * (((d : ℝ) * (2 * Real.pi * u) : ℝ) : ℂ))) =
      ((Real.exp (-intDistPotential I μ ε₀ u) : ℝ) : ℂ) := by
  have hpos : 0 < intDistMask I μ ε₀ u := positiveMask_pos hε (sq_nonneg _)
  rw [intDistPotential, neg_neg, Real.exp_log hpos]
  unfold intDistMaskedDiffMass
  simp_rw [Complex.ofReal_add, add_mul, sum_add_distrib]
  have hsecond : (∑ d ∈ intDistDiffAlphabet I,
      ((if d = 0 then ε₀ else 0 : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((d : ℝ) * (2 * Real.pi * u) : ℝ) : ℂ))) = (ε₀ : ℂ) := by
    have hite : ∀ d ∈ intDistDiffAlphabet I,
        ((if d = 0 then ε₀ else 0 : ℝ) : ℂ) *
          Complex.exp (Complex.I * (((d : ℝ) * (2 * Real.pi * u) : ℝ) : ℂ)) =
        if d = 0 then (ε₀ : ℂ) else 0 := fun d _ => by
      split_ifs with h
      · subst h; simp
      · simp
    have h0mem : (0 : ℤ) ∈ intDistDiffAlphabet I := mem_insert_self _ _
    rw [sum_congr rfl hite, sum_ite_eq' (intDistDiffAlphabet I) (0 : ℤ) (fun _ => (ε₀ : ℂ)),
      if_pos h0mem]
  rw [hsecond]
  have hfirst : (∑ d ∈ intDistDiffAlphabet I,
      (((1 - ε₀) * intDistRawDiffMass I μ d : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((d : ℝ) * (2 * Real.pi * u) : ℝ) : ℂ))) =
      ((1 - ε₀ : ℝ) : ℂ) * ((‖intDistChar I μ (2 * Real.pi * u)‖ ^ 2 : ℝ) : ℂ) := by
    have hstep : ∀ d ∈ intDistDiffAlphabet I,
        (((1 - ε₀) * intDistRawDiffMass I μ d : ℝ) : ℂ) *
          Complex.exp (Complex.I * (((d : ℝ) * (2 * Real.pi * u) : ℝ) : ℂ)) =
        ((1 - ε₀ : ℝ) : ℂ) *
          ((intDistRawDiffMass I μ d : ℂ) *
            Complex.exp (Complex.I * (((d : ℝ) * (2 * Real.pi * u) : ℝ) : ℂ))) := fun d _ => by
      rw [Complex.ofReal_mul, mul_assoc]
    rw [sum_congr rfl hstep, ← mul_sum]
    congr 1
    rw [norm_sq_intDistChar_eq_complex, ← sum_product']
    unfold intDistRawDiffMass
    simp_rw [Complex.ofReal_sum, sum_mul]
    refine (sum_congr rfl fun d _ => sum_congr rfl fun p hp => ?_).trans
      (sum_fiberwise_of_maps_to (t := intDistDiffAlphabet I) (g := fun p : ℤ × ℤ => p.1 - p.2)
        (fun p hp => mem_insert_of_mem (mem_image.mpr ⟨p, hp, rfl⟩)) _)
    rw [(mem_filter.mp hp).2]
  rw [hfirst]
  unfold intDistMask positiveMask
  push_cast
  rfl

/-- Any finite integer probability distribution whose positive-mass differences have gcd `1`
produces a valid `Potential` under positive-mask regularization. -/
theorem intDistPotential_potential {I : Finset ℤ} {μ : ℤ → ℝ}
    (hμ_nn : ∀ v ∈ I, 0 ≤ μ v) (hμ_sum : ∑ v ∈ I, μ v = 1)
    (hgcd : (((I.filter fun v => 0 < μ v) ×ˢ (I.filter fun v => 0 < μ v)).image
      (fun p => p.1 - p.2)).gcd (fun k : ℤ => k.natAbs) = 1)
    {ε₀ : ℝ} (hε : ε₀ ∈ Set.Ioo (0 : ℝ) 1) :
    Potential (intDistPotential I μ ε₀) := by
  let Ipos : Finset ℤ := I.filter fun v => 0 < μ v
  let Dset : Finset ℤ := (Ipos ×ˢ Ipos).image (fun p => p.1 - p.2)
  let u (t : ℝ) : ℝ := ‖intDistChar I μ (2 * Real.pi * t)‖ ^ 2
  let w (t : ℝ) : ℝ := intDistMask I μ ε₀ t
  let G (t : ℝ) : ℝ := intDistPotential I μ ε₀ t
  have hu_eq (t : ℝ) : u t =
      ∑ v₁ ∈ I, ∑ v₂ ∈ I, μ v₁ * μ v₂ * Real.cos (2 * Real.pi * ((v₁ - v₂ : ℤ) : ℝ) * t) :=
    norm_sq_intDistChar_eq_cos I μ t
  have hu_le (t : ℝ) : u t ≤ 1 := by
    have hn := norm_intDistChar_le_one hμ_nn hμ_sum (2 * Real.pi * t)
    nlinarith [norm_nonneg (intDistChar I μ (2 * Real.pi * t))]
  have hw_pos (t : ℝ) : 0 < w t := positiveMask_pos hε (sq_nonneg _)
  have hw_le (t : ℝ) : w t ≤ 1 := positiveMask_le_one hε (hu_le t)
  have hsum_pp : ∑ v₁ ∈ I, ∑ v₂ ∈ I, μ v₁ * μ v₂ = 1 := by
    rw [← sum_mul_sum, hμ_sum, mul_one]
  have h1_sub_u (t : ℝ) : 1 - u t =
      ∑ v₁ ∈ I, ∑ v₂ ∈ I, μ v₁ * μ v₂ * (1 - Real.cos (2 * Real.pi * ((v₁ - v₂ : ℤ) : ℝ) * t)) := by
    rw [hu_eq]
    nth_rw 1 [← hsum_pp]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun v₁ _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun v₂ _ => by ring
  have hperiodic : Function.Periodic G 1 := by
    intro t
    change -Real.log (positiveMask ε₀ (u (t + 1))) = -Real.log (positiveMask ε₀ (u t))
    refine congrArg (fun z => -Real.log (positiveMask ε₀ z)) ?_
    rw [hu_eq, hu_eq]
    refine sum_congr rfl fun v₁ _ => sum_congr rfl fun v₂ _ => ?_
    congr 1
    rw [show 2 * Real.pi * ((v₁ - v₂ : ℤ) : ℝ) * (t + 1) =
        2 * Real.pi * ((v₁ - v₂ : ℤ) : ℝ) * t + ((v₁ - v₂ : ℤ) : ℝ) * (2 * Real.pi) by ring]
    exact Real.cos_add_int_mul_two_pi _ _
  have hu_smooth : ContDiff ℝ 2 u := by
    have hfun : u = fun t => ∑ v₁ ∈ I, ∑ v₂ ∈ I,
        μ v₁ * μ v₂ * Real.cos (2 * Real.pi * ((v₁ - v₂ : ℤ) : ℝ) * t) := funext hu_eq
    rw [hfun]
    refine ContDiff.sum fun v₁ _ => ContDiff.sum fun v₂ _ => ?_
    exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  refine ⟨?_, hperiodic, ?_, ?_, ?_⟩
  · intro t
    change 0 ≤ -Real.log (w t)
    exact neg_nonneg.mpr (Real.log_nonpos (hw_pos t).le (hw_le t))
  · have hw_smooth : ContDiff ℝ 2 w := (contDiff_const.mul hu_smooth).add contDiff_const
    exact (hw_smooth.log (fun t => (hw_pos t).ne')).neg
  · change -Real.log (positiveMask ε₀ (u 0)) = 0
    have hu0 : u 0 = 1 := by rw [hu_eq]; simpa using hsum_pp
    rw [hu0, positiveMask, mul_one, sub_add_cancel, Real.log_one, neg_zero]
  · -- Extract two distinct positive-mass points from `gcd = 1`.
    have hex_pair : ∃ v₁ ∈ Ipos, ∃ v₂ ∈ Ipos, v₁ ≠ v₂ := by
      by_contra! hall
      have h0 : ∀ k ∈ Dset, k.natAbs = 0 := by
        intro k hk
        obtain ⟨⟨v₁, v₂⟩, hp, rfl⟩ := mem_image.mp hk
        obtain ⟨h1, h2⟩ := mem_product.mp hp
        rw [hall v₁ h1 v₂ h2, sub_self]; rfl
      have hgcd0 : Dset.gcd (fun k : ℤ => k.natAbs) = 0 := by
        rw [Finset.gcd_eq_zero_iff]
        exact h0
      exact absurd (hgcd0.symm.trans hgcd) (by norm_num)
    obtain ⟨v₁, h₁, v₂, h₂, hne⟩ := hex_pair
    let d₀ : ℤ := v₁ - v₂
    have hd₀_ne : d₀ ≠ 0 := sub_ne_zero.mpr hne
    have hd₀_ge : (1 : ℝ) ≤ |(d₀ : ℝ)| := by
      have : (1 : ℤ) ≤ |d₀| := Int.one_le_abs hd₀_ne
      exact_mod_cast this
    let r₀ : ℝ := 1 / (2 * |(d₀ : ℝ)|)
    have hr₀_pos : 0 < r₀ := by dsimp [r₀]; positivity
    have hr₀_le : r₀ ≤ 1 / 2 := by
      dsimp [r₀]
      rw [div_le_div_iff_of_pos_left one_pos (by positivity) (by norm_num)]
      linarith
    have h₁I : v₁ ∈ I := (mem_filter.mp h₁).1
    have h₂I : v₂ ∈ I := (mem_filter.mp h₂).1
    have hp₁ : 0 < μ v₁ := (mem_filter.mp h₁).2
    have hp₂ : 0 < μ v₂ := (mem_filter.mp h₂).2
    have hpos_nonint : ∀ t : ℝ, (∀ m : ℤ, t ≠ m) → 0 < 1 - u t := by
      intro t hnt
      have hnn : ∀ a ∈ I, ∀ b ∈ I,
          0 ≤ μ a * μ b * (1 - Real.cos (2 * Real.pi * ((a - b : ℤ) : ℝ) * t)) := fun a ha b hb =>
        mul_nonneg (mul_nonneg (hμ_nn a ha) (hμ_nn b hb)) (sub_nonneg.mpr (Real.cos_le_one _))
      have hnonneg : 0 ≤ 1 - u t := by
        rw [h1_sub_u]; exact sum_nonneg fun a ha => sum_nonneg fun b hb => hnn a ha b hb
      rcases hnonneg.eq_or_lt with h0 | hpos
      · exfalso
        have hzero_all : ∀ a ∈ I, ∀ b ∈ I,
            μ a * μ b * (1 - Real.cos (2 * Real.pi * ((a - b : ℤ) : ℝ) * t)) = 0 := by
          have hsum0 : ∑ a ∈ I, ∑ b ∈ I,
              μ a * μ b * (1 - Real.cos (2 * Real.pi * ((a - b : ℤ) : ℝ) * t)) = 0 := by
            rw [← h1_sub_u]; exact h0.symm
          rw [sum_eq_zero_iff_of_nonneg (fun a ha => sum_nonneg fun b hb => hnn a ha b hb)] at hsum0
          intro a ha b hb
          exact (sum_eq_zero_iff_of_nonneg (fun b hb => hnn a ha b hb)).mp (hsum0 a ha) b hb
        have ht_int : ∀ k ∈ Dset, ∃ m : ℤ, (k : ℝ) * t = m := by
          intro k hk
          obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp hk
          obtain ⟨ha, hb⟩ := mem_product.mp hab
          have hpa : 0 < μ a := (mem_filter.mp ha).2
          have hpb : 0 < μ b := (mem_filter.mp hb).2
          have h1c : 1 - Real.cos (2 * Real.pi * (((a - b : ℤ) : ℝ) * t)) = 0 := by
            have hz := hzero_all a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
            rw [← mul_assoc]
            exact (mul_eq_zero.mp hz).resolve_left (mul_pos hpa hpb).ne'
          rw [one_sub_cos_two_pi'] at h1c
          have hsin0 : Real.sin (Real.pi * (((a - b : ℤ) : ℝ) * t)) = 0 := by
            nlinarith [sq_nonneg (Real.sin (Real.pi * (((a - b : ℤ) : ℝ) * t)))]
          obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin0
          refine ⟨m, ?_⟩
          apply mul_left_cancel₀ Real.pi_ne_zero
          linarith [hm]
        obtain ⟨m, hm⟩ := int_of_mul_int_of_gcd_one Dset hgcd ht_int
        exact hnt m hm
      · exact hpos
    have hcont : Continuous (fun t => 1 - u t) := continuous_const.sub hu_smooth.continuous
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
    let c₀ : ℝ := min (8 * μ v₁ * μ v₂) (4 * (1 - u t₀))
    have hc₀_pos : 0 < c₀ := lt_min (by positivity) (by positivity)
    have hquad_Icc : ∀ x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), c₀ * x ^ 2 ≤ 1 - u x := by
      intro x hx
      have heven : 1 - u (-x) = 1 - u x := by
        rw [h1_sub_u, h1_sub_u]
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        congr 2; rw [mul_neg, Real.cos_neg]
      have hnonneg_x : ∀ y ∈ Set.Icc (0 : ℝ) (1 / 2), c₀ * y ^ 2 ≤ 1 - u y := by
        intro y hy
        by_cases hsmall : y ≤ r₀
        · have hterm : μ v₁ * μ v₂ * (1 - Real.cos (2 * Real.pi * (d₀ : ℝ) * y)) ≤ 1 - u y := by
            rw [h1_sub_u]
            have hinner := single_le_sum
              (f := fun b => μ v₁ * μ b * (1 - Real.cos (2 * Real.pi * ((v₁ - b : ℤ) : ℝ) * y)))
              (fun b hb => mul_nonneg (mul_nonneg (hμ_nn v₁ h₁I) (hμ_nn b hb))
                (sub_nonneg.mpr (Real.cos_le_one _))) h₂I
            have houter := single_le_sum
              (f := fun a => ∑ b ∈ I, μ a * μ b *
                (1 - Real.cos (2 * Real.pi * ((a - b : ℤ) : ℝ) * y)))
              (fun a ha => sum_nonneg fun b hb =>
                mul_nonneg (mul_nonneg (hμ_nn a ha) (hμ_nn b hb))
                  (sub_nonneg.mpr (Real.cos_le_one _))) h₁I
            exact hinner.trans houter
          have hdy : |(d₀ : ℝ) * y| ≤ 1 / 2 := by
            rw [abs_mul, abs_of_nonneg hy.1]
            have := mul_le_mul_of_nonneg_left hsmall (abs_nonneg (d₀ : ℝ))
            have hr₀_mul : |(d₀ : ℝ)| * r₀ = 1 / 2 := by
              dsimp [r₀]
              have hne0 : |(d₀ : ℝ)| ≠ 0 := by linarith
              field_simp [hne0]
            linarith
          have hcos := eight_sq_le_one_sub_cos hdy
          rw [show 2 * Real.pi * ((d₀ : ℝ) * y) = 2 * Real.pi * (d₀ : ℝ) * y by ring] at hcos
          have hdsq : 1 ≤ (d₀ : ℝ) ^ 2 := by
            have := pow_le_pow_left₀ zero_le_one hd₀_ge 2
            rwa [one_pow, sq_abs] at this
          have h8y : 8 * y ^ 2 ≤ 1 - Real.cos (2 * Real.pi * (d₀ : ℝ) * y) := by
            calc
              8 * y ^ 2 ≤ 8 * ((d₀ : ℝ) ^ 2 * y ^ 2) := by nlinarith [sq_nonneg y]
              _ = 8 * ((d₀ : ℝ) * y) ^ 2 := by ring
              _ ≤ _ := hcos
          calc
            c₀ * y ^ 2 ≤ (8 * μ v₁ * μ v₂) * y ^ 2 :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
            _ = μ v₁ * μ v₂ * (8 * y ^ 2) := by ring
            _ ≤ μ v₁ * μ v₂ * (1 - Real.cos (2 * Real.pi * (d₀ : ℝ) * y)) :=
              mul_le_mul_of_nonneg_left h8y (mul_pos hp₁ hp₂).le
            _ ≤ 1 - u y := hterm
        · have hy_mem : y ∈ Set.Icc r₀ (1 / 2) := ⟨le_of_not_ge hsmall, hy.2⟩
          have hysq : 4 * y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
          calc
            c₀ * y ^ 2 ≤ (4 * (1 - u t₀)) * y ^ 2 :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
            _ = (1 - u t₀) * (4 * y ^ 2) := by ring
            _ ≤ (1 - u t₀) * 1 := mul_le_mul_of_nonneg_left hysq hm_pos.le
            _ = 1 - u t₀ := mul_one _
            _ ≤ 1 - u y := ht₀_min hy_mem
      rcases le_total 0 x with h | h
      · exact hnonneg_x x ⟨h, hx.2⟩
      · have hneg := hnonneg_x (-x) ⟨neg_nonneg.mpr h, by linarith [hx.1]⟩
        rwa [neg_sq, heven] at hneg
    refine ⟨(1 - ε₀) * c₀, mul_pos (sub_pos.mpr hε.2) hc₀_pos, fun t => ?_⟩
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
    have hlog_ge : (1 - ε₀) * (1 - u x) ≤ G x := by
      change (1 - ε₀) * (1 - u x) ≤ -Real.log (w x)
      have hle := Real.log_le_sub_one_of_pos (hw_pos x)
      unfold w intDistMask positiveMask at hle ⊢
      linarith
    have hdist : distanceToInteger t ^ 2 = x ^ 2 := by
      unfold distanceToInteger; exact sq_abs x
    change (1 - ε₀) * c₀ * distanceToInteger t ^ 2 ≤ G t
    rw [hGt, hdist]
    calc
      (1 - ε₀) * c₀ * x ^ 2 = (1 - ε₀) * (c₀ * x ^ 2) := by ring
      _ ≤ (1 - ε₀) * (1 - u x) :=
        mul_le_mul_of_nonneg_left (hquad_Icc x hx_mem) (sub_pos.mpr hε.2).le
      _ ≤ G x := hlog_ge

/-! ### Part 2: Integer-scaled length-`N` blocks and typical/exceptional splitting -/

namespace System

variable (S : System)

/-- Integer-scaled length-`N` block score `V = b^(N-1) ∑_{i<N} (a/b)^i D_i`. -/
def blockInt (N : ℕ) (w : Fin N → S.scores) : ℤ :=
  ∑ i : Fin N, (S.a : ℤ) ^ i.val * (S.b : ℤ) ^ (N - 1 - i.val) * (w i).1.num

/-- Finite set of aggregated integer block values. -/
def blockIntAlphabet (N : ℕ) : Finset ℤ :=
  univ.image (S.blockInt N)

/-- Unconditional probability mass of an integer block value `v`. -/
def blockIntMass (N : ℕ) (v : ℤ) : ℝ :=
  ∑ w ∈ univ.filter (fun w : Fin N → S.scores => S.blockInt N w = v), S.wordWeight N w

theorem blockIntMass_nonneg (N : ℕ) (v : ℤ) : 0 ≤ S.blockIntMass N v :=
  sum_nonneg fun w _ => S.wordWeight_nonneg N w

theorem sum_blockIntMass (N : ℕ) : ∑ v ∈ S.blockIntAlphabet N, S.blockIntMass N v = 1 := by
  unfold blockIntAlphabet blockIntMass
  rw [sum_fiberwise_of_maps_to (fun w hw => mem_image_of_mem (S.blockInt N) hw)]
  exact S.sum_wordWeight N

theorem blockInt_cast_div (hnorm : S.IsNormalized) (N : ℕ) (w : Fin N → S.scores) :
    ((S.blockInt N w : ℚ) / (S.b : ℚ) ^ (N - 1) : ℚ) =
      ∑ i : Fin N, S.rQ ^ i.val * (w i).1 := by
  have hb : (S.b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ((zero_lt_one.trans S.one_lt_a).trans S.a_lt_b).ne'
  rw [div_eq_iff (pow_ne_zero _ hb), sum_mul]
  unfold blockInt
  rw [Int.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨k, hk⟩ := hnorm.is_nat (w i).1 (w i).2
  have hnum : ((w i).1.num : ℚ) = (w i).1 := by rw [hk, Rat.num_natCast]; push_cast; rfl
  have hi : i.val ≤ N - 1 := by have := i.isLt; omega
  have hpow : (S.b : ℚ) ^ (N - 1) = (S.b : ℚ) ^ (N - 1 - i.val) * (S.b : ℚ) ^ i.val := by
    rw [← pow_add, Nat.sub_add_cancel hi]
  unfold rQ
  rw [div_pow, hpow]
  push_cast
  rw [hnum]
  field_simp [hb]

/-- Extract the middle `N - 2` digits from a length-`N` word (`3 ≤ N`). -/
def middleWord (N : ℕ) (hN : 3 ≤ N) (w : Fin N → S.scores) : Fin (N - 2) → S.scores :=
  fun j => w ⟨j.val + 1, by omega⟩

/-- Reassemble a length-`N` word from `(first digit, middle N-2 digits, last digit)`. -/
def assembleWord (N : ℕ) (hN : 3 ≤ N)
    (t : S.scores × (Fin (N - 2) → S.scores) × S.scores) : Fin N → S.scores :=
  fun i =>
    if h0 : i.val = 0 then t.1
    else if hlast : i.val = N - 1 then t.2.2
    else t.2.1 ⟨i.val - 1, by omega⟩

/-- Equivalence decomposing `Fin N → S.scores` into `(first, middle, last)`. -/
def splitWordEquiv (N : ℕ) (hN : 3 ≤ N) :
    (S.scores × (Fin (N - 2) → S.scores) × S.scores) ≃ (Fin N → S.scores) where
  toFun := S.assembleWord N hN
  invFun := fun w => (w ⟨0, by omega⟩, S.middleWord N hN w, w ⟨N - 1, by omega⟩)
  left_inv := by
    rintro ⟨d₀, mid, dL⟩
    ext1
    · simp [assembleWord]
    · ext1
      · funext j
        have hj2 : j.val + 1 ≠ N - 1 := by have := j.isLt; omega
        simp [middleWord, assembleWord, hj2]
      · simp [assembleWord, show N - 1 ≠ 0 by omega]
  right_inv := by
    intro w
    funext i
    dsimp only [assembleWord, middleWord]
    split_ifs with h0 hlast
    · congr 1; exact Fin.ext h0.symm
    · congr 1; exact Fin.ext hlast.symm
    · congr 1; exact Fin.ext (show i.val - 1 + 1 = i.val by omega)

theorem wordWeight_assembleWord (N : ℕ) (hN : 3 ≤ N)
    (d₀ : S.scores) (mid : Fin (N - 2) → S.scores) (dL : S.scores) :
    S.wordWeight N (S.assembleWord N hN (d₀, mid, dL)) =
      (S.weights d₀).toReal * S.wordWeight (N - 2) mid * (S.weights dL).toReal := by
  unfold wordWeight
  let i0 : Fin N := ⟨0, by omega⟩
  let iL : Fin N := ⟨N - 1, by omega⟩
  have hne : i0 ≠ iL := fun h => by have := congrArg Fin.val h; dsimp [i0, iL] at this; omega
  rw [← mul_prod_erase univ _ (mem_univ i0),
    ← mul_prod_erase (univ.erase i0) _ (mem_erase.mpr ⟨hne.symm, mem_univ iL⟩)]
  have h0_eq : S.assembleWord N hN (d₀, mid, dL) i0 = d₀ := by simp [assembleWord, i0]
  have hL_eq : S.assembleWord N hN (d₀, mid, dL) iL = dL := by
    simp [assembleWord, iL, show N - 1 ≠ 0 by omega]
  rw [h0_eq, hL_eq]
  have hmid :
      (∏ i ∈ (univ.erase i0).erase iL,
        (S.weights (S.assembleWord N hN (d₀, mid, dL) i)).toReal) =
      ∏ j : Fin (N - 2), (S.weights (mid j)).toReal := by
    let emb : Fin (N - 2) → Fin N := fun j => ⟨j.val + 1, by omega⟩
    have himg : univ.image emb = (univ.erase i0).erase iL := by
      ext i
      simp only [mem_image, mem_univ, true_and, mem_erase, and_true]
      constructor
      · rintro ⟨j, hj⟩
        have hval : j.val + 1 = i.val := congrArg Fin.val hj
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have := congrArg Fin.val h; dsimp [iL] at this; have := j.isLt; omega
        · have := congrArg Fin.val h; dsimp [i0] at this; omega
      · rintro ⟨h1, h2⟩
        have hiL : i.val ≠ N - 1 := fun h => h1 (Fin.ext h)
        have hi0 : i.val ≠ 0 := fun h => h2 (Fin.ext h)
        exact ⟨⟨i.val - 1, by omega⟩, Fin.ext (by dsimp [emb]; omega)⟩
    rw [← himg, prod_image (fun j₁ _ j₂ _ h => Fin.ext (by
      have := congrArg Fin.val h; dsimp [emb] at this; omega))]
    refine prod_congr rfl fun j _ => ?_
    have hj2 : j.val + 1 ≠ N - 1 := by have := j.isLt; omega
    simp [assembleWord, emb, hj2]
  rw [hmid]; ring

theorem blockInt_assembleWord_eq (hnorm : S.IsNormalized) (N : ℕ) (hN : 3 ≤ N)
    (d₀ : S.scores) (mid : Fin (N - 2) → S.scores) (dL : S.scores) :
    ((S.blockInt N (S.assembleWord N hN (d₀, mid, dL)) : ℝ) / (S.b : ℝ) ^ (N - 1)) =
      ((d₀ : ℚ) : ℝ) + S.r * S.prefixSum (N - 2) mid + S.r ^ (N - 1) * ((dL : ℚ) : ℝ) := by
  have hq := congrArg (fun q : ℚ => (q : ℝ)) (S.blockInt_cast_div hnorm N (S.assembleWord N hN (d₀, mid, dL)))
  push_cast at hq
  rw [hq]
  let i0 : Fin N := ⟨0, by omega⟩
  let iL : Fin N := ⟨N - 1, by omega⟩
  have hne : i0 ≠ iL := fun h => by have := congrArg Fin.val h; dsimp [i0, iL] at this; omega
  rw [← add_sum_erase univ _ (mem_univ i0),
    ← add_sum_erase (univ.erase i0) _ (mem_erase.mpr ⟨hne.symm, mem_univ iL⟩)]
  have h0_eq : S.assembleWord N hN (d₀, mid, dL) i0 = d₀ := by simp [assembleWord, i0]
  have hL_eq : S.assembleWord N hN (d₀, mid, dL) iL = dL := by
    simp [assembleWord, iL, show N - 1 ≠ 0 by omega]
  have hmid :
      (∑ i ∈ (univ.erase i0).erase iL,
        (S.rQ : ℝ) ^ i.val * (((S.assembleWord N hN (d₀, mid, dL) i : ℚ) : ℝ))) =
      S.r * S.prefixSum (N - 2) mid := by
    let emb : Fin (N - 2) → Fin N := fun j => ⟨j.val + 1, by omega⟩
    have himg : univ.image emb = (univ.erase i0).erase iL := by
      ext i
      simp only [mem_image, mem_univ, true_and, mem_erase, and_true]
      constructor
      · rintro ⟨j, hj⟩
        have hval : j.val + 1 = i.val := congrArg Fin.val hj
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have := congrArg Fin.val h; dsimp [iL] at this; have := j.isLt; omega
        · have := congrArg Fin.val h; dsimp [i0] at this; omega
      · rintro ⟨h1, h2⟩
        have hiL : i.val ≠ N - 1 := fun h => h1 (Fin.ext h)
        have hi0 : i.val ≠ 0 := fun h => h2 (Fin.ext h)
        exact ⟨⟨i.val - 1, by omega⟩, Fin.ext (by dsimp [emb]; omega)⟩
    rw [← himg, sum_image (fun j₁ _ j₂ _ h => Fin.ext (by
      have := congrArg Fin.val h; dsimp [emb] at this; omega))]
    unfold prefixSum
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have hj2 : j.val + 1 ≠ N - 1 := by have := j.isLt; omega
    have hidx : (⟨j.val + 1 - 1, by omega⟩ : Fin (N - 2)) = j :=
      Fin.ext (show j.val + 1 - 1 = j.val by omega)
    simp only [assembleWord, emb, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, hj2,
      hidx, S.rQ_cast, pow_succ', mul_assoc]
  rw [h0_eq, hL_eq, hmid, S.rQ_cast]
  simp only [i0, iL, pow_zero, one_mul]
  ring

theorem blockInt_assembleWord_sub_first (N : ℕ) (hN : 3 ≤ N)
    (d₁ d₂ : S.scores) (mid : Fin (N - 2) → S.scores) (dL : S.scores) :
    S.blockInt N (S.assembleWord N hN (d₁, mid, dL)) -
      S.blockInt N (S.assembleWord N hN (d₂, mid, dL)) =
      (S.b : ℤ) ^ (N - 1) * ((d₁ : ℚ).num - (d₂ : ℚ).num) := by
  unfold blockInt
  rw [← sum_sub_distrib]
  let i0 : Fin N := ⟨0, by omega⟩
  rw [← add_sum_erase univ _ (mem_univ i0)]
  have hrest : ∑ i ∈ univ.erase i0,
      ((S.a : ℤ) ^ i.val * (S.b : ℤ) ^ (N - 1 - i.val) * (S.assembleWord N hN (d₁, mid, dL) i).1.num -
       (S.a : ℤ) ^ i.val * (S.b : ℤ) ^ (N - 1 - i.val) * (S.assembleWord N hN (d₂, mid, dL) i).1.num) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have hi0 : i.val ≠ 0 := fun h => (mem_erase.mp hi).1 (Fin.ext h)
    simp [assembleWord, hi0]
  rw [hrest, add_zero]
  simp only [i0, assembleWord, ↓reduceDIte, pow_zero, one_mul, Nat.sub_zero]
  ring

theorem blockInt_assembleWord_sub_last (N : ℕ) (hN : 3 ≤ N)
    (d₀ : S.scores) (mid : Fin (N - 2) → S.scores) (d₁ d₂ : S.scores) :
    S.blockInt N (S.assembleWord N hN (d₀, mid, d₁)) -
      S.blockInt N (S.assembleWord N hN (d₀, mid, d₂)) =
      (S.a : ℤ) ^ (N - 1) * ((d₁ : ℚ).num - (d₂ : ℚ).num) := by
  unfold blockInt
  rw [← sum_sub_distrib]
  let iL : Fin N := ⟨N - 1, by omega⟩
  rw [← add_sum_erase univ _ (mem_univ iL)]
  have hrest : ∑ i ∈ univ.erase iL,
      ((S.a : ℤ) ^ i.val * (S.b : ℤ) ^ (N - 1 - i.val) * (S.assembleWord N hN (d₀, mid, d₁) i).1.num -
       (S.a : ℤ) ^ i.val * (S.b : ℤ) ^ (N - 1 - i.val) * (S.assembleWord N hN (d₀, mid, d₂) i).1.num) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have hiL : i.val ≠ N - 1 := fun h => (mem_erase.mp hi).1 (Fin.ext h)
    by_cases hi0 : i.val = 0 <;> simp [assembleWord, hi0, hiL]
  rw [hrest, add_zero]
  simp only [iL, assembleWord, show N - 1 ≠ 0 by omega, ↓reduceDIte, Nat.sub_self, pow_zero, mul_one]
  ring

/-- Exception indicator for a length-`N` word based on the middle `N - 2` digits. -/
def isExcWord (N : ℕ) (hN : 3 ≤ N) (c₀ : ℝ) (w : Fin N → S.scores) : Bool :=
  decide (Real.exp (-c₀ * ((N - 2 : ℕ) : ℝ)) <
    S.prefixMass (N - 2) (S.prefixSum (N - 2) (S.middleWord N hN w)))

theorem isExcWord_assembleWord (N : ℕ) (hN : 3 ≤ N) (c₀ : ℝ)
    (d₀ : S.scores) (mid : Fin (N - 2) → S.scores) (dL : S.scores) :
    S.isExcWord N hN c₀ (S.assembleWord N hN (d₀, mid, dL)) =
      decide (Real.exp (-c₀ * ((N - 2 : ℕ) : ℝ)) < S.prefixMass (N - 2) (S.prefixSum (N - 2) mid)) := by
  unfold isExcWord
  have hm : S.middleWord N hN (S.assembleWord N hN (d₀, mid, dL)) = mid := by
    have h := (S.splitWordEquiv N hN).left_inv (d₀, mid, dL)
    exact congrArg (fun t => t.2.1) h
  rw [hm]

/-- Total probability of the exceptional block event equals `S.exceptionProb c₀ (N - 2)`. -/
theorem sum_wordWeight_isExcWord_true (N : ℕ) (hN : 3 ≤ N) (c₀ : ℝ) :
    (∑ w ∈ univ.filter (fun w => S.isExcWord N hN c₀ w = true), S.wordWeight N w) =
      S.exceptionProb c₀ (N - 2) := by
  rw [sum_filter, ← Equiv.sum_comp (S.splitWordEquiv N hN)]
  change (∑ t : S.scores × (Fin (N - 2) → S.scores) × S.scores,
      if S.isExcWord N hN c₀ (S.assembleWord N hN t) = true
      then S.wordWeight N (S.assembleWord N hN t) else 0) = _
  rw [Fintype.sum_prod_type]
  have h1 : ∀ d₀ : S.scores,
      (∑ p : (Fin (N - 2) → S.scores) × S.scores,
        if S.isExcWord N hN c₀ (S.assembleWord N hN (d₀, p)) = true
        then S.wordWeight N (S.assembleWord N hN (d₀, p)) else 0) =
      (S.weights d₀).toReal * S.exceptionProb c₀ (N - 2) := by
    intro d₀
    rw [Fintype.sum_prod_type]
    have h2 : ∀ mid : Fin (N - 2) → S.scores,
        (∑ dL : S.scores,
          if S.isExcWord N hN c₀ (S.assembleWord N hN (d₀, mid, dL)) = true
          then S.wordWeight N (S.assembleWord N hN (d₀, mid, dL)) else 0) =
        if Real.exp (-c₀ * ((N - 2 : ℕ) : ℝ)) < S.prefixMass (N - 2) (S.prefixSum (N - 2) mid)
        then (S.weights d₀).toReal * S.wordWeight (N - 2) mid else 0 := by
      intro mid
      simp_rw [S.isExcWord_assembleWord, S.wordWeight_assembleWord, decide_eq_true_eq]
      split_ifs
      · rw [← mul_sum, S.sum_weights_toReal, mul_one]
      · simp
    simp_rw [h2]
    rw [← sum_filter, ← mul_sum]
    congr 1
    unfold exceptionProb
    rw [← sum_fiberwise_of_maps_to (t := (S.prefixValues (N - 2)).filter
        (fun x => Real.exp (-c₀ * ((N - 2 : ℕ) : ℝ)) < S.prefixMass (N - 2) x))
      (g := S.prefixSum (N - 2)) (fun mid hmid => mem_filter.mpr
        ⟨mem_image_of_mem _ (mem_univ mid), (mem_filter.mp hmid).2⟩)]
    refine sum_congr rfl fun x hx => ?_
    unfold prefixMass
    refine sum_congr ?_ (fun _ _ => rfl)
    ext mid
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨_, hsum⟩; exact hsum
    · intro hsum; exact ⟨hsum ▸ (mem_filter.mp hx).2, hsum⟩
  simp_rw [h1, ← sum_mul, S.sum_weights_toReal, one_mul]

/-- Total probability of typical length-`N` words equals `1 - S.exceptionProb c₀ (N - 2)`. -/
theorem sum_wordWeight_isExcWord_false (N : ℕ) (hN : 3 ≤ N) (c₀ : ℝ) :
    (∑ w ∈ univ.filter (fun w => S.isExcWord N hN c₀ w = false), S.wordWeight N w) =
      1 - S.exceptionProb c₀ (N - 2) := by
  have hadd := sum_filter_add_sum_filter_not (s := (univ : Finset (Fin N → S.scores)))
    (p := fun w => S.isExcWord N hN c₀ w = true) (f := S.wordWeight N)
  have hneg : univ.filter (fun w => ¬ S.isExcWord N hN c₀ w = true) =
      univ.filter (fun w => S.isExcWord N hN c₀ w = false) := by
    ext w; simp
  rw [hneg, S.sum_wordWeight_isExcWord_true, S.sum_wordWeight] at hadd
  linarith

/-- Unnormalized typical point mass bound: for every block value `v`, the probability of
getting `blockInt N w = v` from a typical word is at most `exp(-c₀ (N - 2))`. -/
theorem sum_wordWeight_typical_eq_le (hnorm : S.IsNormalized) (N : ℕ) (hN : 3 ≤ N)
    (c₀ : ℝ) (v : ℤ) :
    (∑ w ∈ univ.filter (fun w => S.isExcWord N hN c₀ w = false ∧ S.blockInt N w = v),
      S.wordWeight N w) ≤ Real.exp (-c₀ * ((N - 2 : ℕ) : ℝ)) := by
  rw [sum_filter, ← Equiv.sum_comp (S.splitWordEquiv N hN)]
  change (∑ t : S.scores × (Fin (N - 2) → S.scores) × S.scores,
      if S.isExcWord N hN c₀ (S.assembleWord N hN t) = false ∧
         S.blockInt N (S.assembleWord N hN t) = v
      then S.wordWeight N (S.assembleWord N hN t) else 0) ≤ _
  rw [Fintype.sum_prod_type]
  have houter : ∀ d₀ : S.scores,
      (∑ p : (Fin (N - 2) → S.scores) × S.scores,
        if S.isExcWord N hN c₀ (S.assembleWord N hN (d₀, p)) = false ∧
           S.blockInt N (S.assembleWord N hN (d₀, p)) = v
        then S.wordWeight N (S.assembleWord N hN (d₀, p)) else 0) ≤
      (S.weights d₀).toReal * Real.exp (-c₀ * ((N - 2 : ℕ) : ℝ)) := by
    intro d₀
    rw [Fintype.sum_prod_type, sum_comm]
    have hinner : ∀ dL : S.scores,
        (∑ mid : Fin (N - 2) → S.scores,
          if S.isExcWord N hN c₀ (S.assembleWord N hN (d₀, mid, dL)) = false ∧
             S.blockInt N (S.assembleWord N hN (d₀, mid, dL)) = v
          then S.wordWeight N (S.assembleWord N hN (d₀, mid, dL)) else 0) ≤
        (S.weights d₀).toReal * (S.weights dL).toReal * Real.exp (-c₀ * ((N - 2 : ℕ) : ℝ)) := by
      intro dL
      let s_target : ℝ :=
        (((v : ℝ) / (S.b : ℝ) ^ (N - 1)) - ((d₀ : ℚ) : ℝ) - S.r ^ (N - 1) * ((dL : ℚ) : ℝ)) / S.r
      have hmid_eq (mid : Fin (N - 2) → S.scores)
          (hv : S.blockInt N (S.assembleWord N hN (d₀, mid, dL)) = v) :
          S.prefixSum (N - 2) mid = s_target := by
        have hcast := S.blockInt_assembleWord_eq hnorm N hN d₀ mid dL
        rw [hv] at hcast
        dsimp only [s_target]
        rw [eq_div_iff S.r_pos.ne']
        linarith
      have hterm_le (mid : Fin (N - 2) → S.scores) :
          (if S.isExcWord N hN c₀ (S.assembleWord N hN (d₀, mid, dL)) = false ∧
              S.blockInt N (S.assembleWord N hN (d₀, mid, dL)) = v
           then S.wordWeight N (S.assembleWord N hN (d₀, mid, dL)) else 0) ≤
          if ¬ Real.exp (-c₀ * ((N - 2 : ℕ) : ℝ)) < S.prefixMass (N - 2) s_target ∧
             S.prefixSum (N - 2) mid = s_target
          then (S.weights d₀).toReal * (S.weights dL).toReal * S.wordWeight (N - 2) mid else 0 := by
        split_ifs with h1 h2
        · rw [S.wordWeight_assembleWord]; apply le_of_eq; ring
        · exfalso; apply h2
          have hs := hmid_eq mid h1.2
          have hexc := h1.1
          rw [S.isExcWord_assembleWord, decide_eq_false_iff_not, hs] at hexc
          exact ⟨hexc, hs⟩
        · exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            (S.wordWeight_nonneg _ _)
        · exact le_rfl
      calc
        _ ≤ ∑ mid : Fin (N - 2) → S.scores,
              if ¬ Real.exp (-c₀ * ((N - 2 : ℕ) : ℝ)) < S.prefixMass (N - 2) s_target ∧
                 S.prefixSum (N - 2) mid = s_target
              then (S.weights d₀).toReal * (S.weights dL).toReal * S.wordWeight (N - 2) mid else 0 :=
          sum_le_sum fun mid _ => hterm_le mid
        _ ≤ (S.weights d₀).toReal * (S.weights dL).toReal * Real.exp (-c₀ * ((N - 2 : ℕ) : ℝ)) := by
          by_cases hsmall : ¬ Real.exp (-c₀ * ((N - 2 : ℕ) : ℝ)) < S.prefixMass (N - 2) s_target
          · have hle : S.prefixMass (N - 2) s_target ≤ Real.exp (-c₀ * ((N - 2 : ℕ) : ℝ)) :=
              le_of_not_gt hsmall
            have hrew : ∀ mid : Fin (N - 2) → S.scores,
                (if ¬ Real.exp (-c₀ * ((N - 2 : ℕ) : ℝ)) < S.prefixMass (N - 2) s_target ∧
                    S.prefixSum (N - 2) mid = s_target
                 then (S.weights d₀).toReal * (S.weights dL).toReal * S.wordWeight (N - 2) mid else 0) =
                (S.weights d₀).toReal * (S.weights dL).toReal *
                  (if S.prefixSum (N - 2) mid = s_target then S.wordWeight (N - 2) mid else 0) := by
              intro mid
              by_cases hms : S.prefixSum (N - 2) mid = s_target
              · rw [if_pos ⟨hsmall, hms⟩, if_pos hms]
              · rw [if_neg (fun h => hms h.2), if_neg hms, mul_zero]
            simp_rw [hrew, ← mul_sum, ← sum_filter]
            exact mul_le_mul_of_nonneg_left hle (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          · have hzero : ∀ mid : Fin (N - 2) → S.scores,
                (if ¬ Real.exp (-c₀ * ((N - 2 : ℕ) : ℝ)) < S.prefixMass (N - 2) s_target ∧
                    S.prefixSum (N - 2) mid = s_target
                 then (S.weights d₀).toReal * (S.weights dL).toReal * S.wordWeight (N - 2) mid else 0) = 0 := by
              intro mid
              rw [if_neg (fun h => hsmall h.1)]
            simp_rw [hzero, sum_const_zero]
            exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Real.exp_pos _).le
    calc
      _ ≤ ∑ dL : S.scores,
            (S.weights d₀).toReal * (S.weights dL).toReal * Real.exp (-c₀ * ((N - 2 : ℕ) : ℝ)) :=
        sum_le_sum fun dL _ => hinner dL
      _ = (S.weights d₀).toReal * Real.exp (-c₀ * ((N - 2 : ℕ) : ℝ)) := by
        have hrew : ∀ dL : S.scores,
            (S.weights d₀).toReal * (S.weights dL).toReal * Real.exp (-c₀ * ((N - 2 : ℕ) : ℝ)) =
            (S.weights dL).toReal * ((S.weights d₀).toReal * Real.exp (-c₀ * ((N - 2 : ℕ) : ℝ))) :=
          fun _ => by ring
        simp_rw [hrew, ← sum_mul, S.sum_weights_toReal, one_mul]
  calc
    _ ≤ ∑ d₀ : S.scores, (S.weights d₀).toReal * Real.exp (-c₀ * ((N - 2 : ℕ) : ℝ)) :=
      sum_le_sum fun d₀ _ => houter d₀
    _ = Real.exp (-c₀ * ((N - 2 : ℕ) : ℝ)) := by rw [← sum_mul, S.sum_weights_toReal, one_mul]

/-- Rational score bound for a normalized system. -/
def normScoreBound : ℚ := ∑ q ∈ S.scores, |q|

theorem normScoreBound_nonneg : 0 ≤ S.normScoreBound :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem abs_le_normScoreBound {q : ℚ} (hq : q ∈ S.scores) : |q| ≤ S.normScoreBound :=
  single_le_sum (fun _ _ => abs_nonneg _) hq

/-- Diameter constant `4 * M / (1 - r)` covering both raw block sums and difference block sums. -/
def normDiffBlockDiameter : ℚ := 4 * S.normScoreBound / (1 - S.rQ)

theorem normDiffBlockDiameter_nonneg : 0 ≤ S.normDiffBlockDiameter :=
  div_nonneg (mul_nonneg (by norm_num) S.normScoreBound_nonneg) (sub_nonneg.mpr S.rQ_lt_one.le)

theorem blockInt_div_diameter (hnorm : S.IsNormalized) (N g : ℕ)
    {v₁ v₂ : ℤ} (hv₁ : v₁ ∈ S.blockIntAlphabet N) (hv₂ : v₂ ∈ S.blockIntAlphabet N) :
    |(v₁ : ℚ) / (S.b : ℚ) ^ (N - 1) - (v₂ : ℚ) / (S.b : ℚ) ^ (N - 1)| ≤
      (1 - S.rQ ^ (N + g)) * S.normDiffBlockDiameter := by
  obtain ⟨u, _, rfl⟩ := mem_image.mp hv₁
  obtain ⟨w, _, rfl⟩ := mem_image.mp hv₂
  rw [S.blockInt_cast_div hnorm N u, S.blockInt_cast_div hnorm N w]
  have h1r : 0 < 1 - S.rQ := sub_pos.mpr S.rQ_lt_one
  have hgeom : ∑ j : Fin N, S.rQ ^ j.val = (1 - S.rQ ^ N) / (1 - S.rQ) := by
    rw [Fin.sum_univ_eq_sum_range, eq_div_iff h1r.ne']
    have h := geom_sum_mul S.rQ N; linarith
  have hpow_le : S.rQ ^ (N + g) ≤ S.rQ ^ N :=
    pow_le_pow_of_le_one S.rQ_pos.le S.rQ_lt_one.le (Nat.le_add_right N g)
  calc
    |∑ j : Fin N, S.rQ ^ j.val * (u j).1 - ∑ j : Fin N, S.rQ ^ j.val * (w j).1|
        = |∑ j : Fin N, S.rQ ^ j.val * ((u j).1 - (w j).1)| := by
          rw [← sum_sub_distrib]; congr 1; exact sum_congr rfl fun j _ => by ring
    _ ≤ ∑ j : Fin N, |S.rQ ^ j.val * ((u j).1 - (w j).1)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin N, S.rQ ^ j.val * (4 * S.normScoreBound) := by
          refine sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg S.rQ_pos.le _)]
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg S.rQ_pos.le _)
          have h1 := S.abs_le_normScoreBound (u j).2
          have h2 := S.abs_le_normScoreBound (w j).2
          have hsub : |(u j).1 - (w j).1| ≤ |(u j).1| + |(w j).1| := abs_sub _ _
          linarith [S.normScoreBound_nonneg]
    _ = (1 - S.rQ ^ N) * S.normDiffBlockDiameter := by
          rw [← sum_mul, hgeom]; unfold normDiffBlockDiameter; ring
    _ ≤ (1 - S.rQ ^ (N + g)) * S.normDiffBlockDiameter :=
          mul_le_mul_of_nonneg_right (by linarith) S.normDiffBlockDiameter_nonneg

theorem blockDiff_div_diameter (hnorm : S.IsNormalized) (N g : ℕ)
    {d₁ d₂ : ℤ} (hd₁ : d₁ ∈ intDistDiffAlphabet (S.blockIntAlphabet N))
    (hd₂ : d₂ ∈ intDistDiffAlphabet (S.blockIntAlphabet N)) :
    |(d₁ : ℚ) / (S.b : ℚ) ^ (N - 1) - (d₂ : ℚ) / (S.b : ℚ) ^ (N - 1)| ≤
      (1 - S.rQ ^ (N + g)) * S.normDiffBlockDiameter := by
  have h1r : 0 < 1 - S.rQ := sub_pos.mpr S.rQ_lt_one
  have hgeom : ∑ j : Fin N, S.rQ ^ j.val = (1 - S.rQ ^ N) / (1 - S.rQ) := by
    rw [Fin.sum_univ_eq_sum_range, eq_div_iff h1r.ne']
    have h := geom_sum_mul S.rQ N; linarith
  have hpow_le : S.rQ ^ (N + g) ≤ S.rQ ^ N :=
    pow_le_pow_of_le_one S.rQ_pos.le S.rQ_lt_one.le (Nat.le_add_right N g)
  have hbound_one (d : ℤ) (hd : d ∈ intDistDiffAlphabet (S.blockIntAlphabet N)) :
      |(d : ℚ) / (S.b : ℚ) ^ (N - 1)| ≤ (1 - S.rQ ^ N) / (1 - S.rQ) * (2 * S.normScoreBound) := by
    rcases mem_insert.mp hd with rfl | hmem
    · simp only [Int.cast_zero, zero_div, abs_zero]
      exact mul_nonneg (div_nonneg (sub_nonneg.mpr (pow_le_one₀ S.rQ_pos.le S.rQ_lt_one.le)) h1r.le)
        (mul_nonneg (by norm_num) S.normScoreBound_nonneg)
    · obtain ⟨⟨v₁, v₂⟩, hp, rfl⟩ := mem_image.mp hmem
      obtain ⟨hv₁, hv₂⟩ := mem_product.mp hp
      obtain ⟨u, _, rfl⟩ := mem_image.mp hv₁
      obtain ⟨w, _, rfl⟩ := mem_image.mp hv₂
      rw [Int.cast_sub, sub_div, S.blockInt_cast_div hnorm N u, S.blockInt_cast_div hnorm N w]
      calc
        |∑ j : Fin N, S.rQ ^ j.val * (u j).1 - ∑ j : Fin N, S.rQ ^ j.val * (w j).1|
            = |∑ j : Fin N, S.rQ ^ j.val * ((u j).1 - (w j).1)| := by
              rw [← sum_sub_distrib]; congr 1; exact sum_congr rfl fun j _ => by ring
        _ ≤ ∑ j : Fin N, |S.rQ ^ j.val * ((u j).1 - (w j).1)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin N, S.rQ ^ j.val * (2 * S.normScoreBound) := by
              refine sum_le_sum fun j _ => ?_
              rw [abs_mul, abs_of_nonneg (pow_nonneg S.rQ_pos.le _)]
              refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg S.rQ_pos.le _)
              have h1 := S.abs_le_normScoreBound (u j).2
              have h2 := S.abs_le_normScoreBound (w j).2
              have hsub : |(u j).1 - (w j).1| ≤ |(u j).1| + |(w j).1| := abs_sub _ _
              linarith
        _ = (1 - S.rQ ^ N) / (1 - S.rQ) * (2 * S.normScoreBound) := by rw [← sum_mul, hgeom]
  calc
    |(d₁ : ℚ) / (S.b : ℚ) ^ (N - 1) - (d₂ : ℚ) / (S.b : ℚ) ^ (N - 1)|
        ≤ |(d₁ : ℚ) / (S.b : ℚ) ^ (N - 1)| + |(d₂ : ℚ) / (S.b : ℚ) ^ (N - 1)| := abs_sub _ _
    _ ≤ (1 - S.rQ ^ N) / (1 - S.rQ) * (2 * S.normScoreBound) +
          (1 - S.rQ ^ N) / (1 - S.rQ) * (2 * S.normScoreBound) :=
        add_le_add (hbound_one d₁ hd₁) (hbound_one d₂ hd₂)
    _ = (1 - S.rQ ^ N) * S.normDiffBlockDiameter := by
        unfold normDiffBlockDiameter; ring
    _ ≤ (1 - S.rQ ^ (N + g)) * S.normDiffBlockDiameter :=
        mul_le_mul_of_nonneg_right (by linarith) S.normDiffBlockDiameter_nonneg

/-! ### Part 3: Non-circular parameter selection for Section 15.2–15.3 -/

/-- Non-circular choice of `(κ, θ, d₀, g, N)` for a normalized system with `S.chi < S.h`. -/
theorem exists_section15_parameters (hh : S.chi < S.h) :
    ∃ (κ θ d₀ : ℝ) (g N : ℕ),
      0 < κ ∧ 4 * κ < S.h - S.chi ∧
      0 < d₀ ∧ d₀ < θ ∧ θ < 1 ∧
      S.chi < (1 - θ) * (S.chi + κ) ∧
      S.normDiffBlockDiameter < (S.b : ℚ) ^ (g + 1) ∧
      3 ≤ N ∧
      S.exceptionProb (S.chi + 3 * κ) (N - 2) < d₀ / 8 ∧
      (1 - S.exceptionProb (S.chi + 3 * κ) (N - 2))⁻¹ *
        Real.exp (-(S.chi + 3 * κ) * ((N - 2 : ℕ) : ℝ)) ≤
        Real.exp (-(S.chi + 2 * κ) * ((N + g : ℕ) : ℝ)) := by
  let κ : ℝ := (S.h - S.chi) / 5
  have hκ : 0 < κ := by dsimp [κ]; linarith
  have h4κ : 4 * κ < S.h - S.chi := by dsimp [κ]; linarith
  have hc₀_lt : S.chi + 3 * κ < S.h := by dsimp [κ]; linarith
  have hchi_pos : 0 < S.chi := S.chi_pos
  let θ : ℝ := κ / (2 * (S.chi + κ))
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_lt1 : θ < 1 := by
    dsimp [θ]
    rw [div_lt_one (by positivity)]
    linarith
  have hθ_margin : S.chi < (1 - θ) * (S.chi + κ) := by
    have hmul : θ * (S.chi + κ) = κ / 2 := by
      dsimp [θ]; field_simp [(by positivity : S.chi + κ ≠ 0)]
    linarith
  let d₀ : ℝ := θ / 2
  have hd₀_pos : 0 < d₀ := by dsimp [d₀]; positivity
  have hd₀θ : d₀ < θ := by dsimp [d₀]; linarith
  let g : ℕ := ⌈S.normDiffBlockDiameter⌉₊
  have hb2 : (2 : ℚ) ≤ (S.b : ℚ) := by
    have : 2 ≤ S.b := by have := S.one_lt_a; have := S.a_lt_b; omega
    exact_mod_cast this
  have hgap : S.normDiffBlockDiameter < (S.b : ℚ) ^ (g + 1) := by
    have h1 : S.normDiffBlockDiameter ≤ (g : ℚ) := Nat.le_ceil _
    have h2 : (g : ℚ) < (2 : ℚ) ^ (g + 1) := by
      have : g < 2 ^ (g + 1) := (Nat.lt_succ_self g).trans Nat.lt_two_pow_self
      exact_mod_cast this
    have h3 : (2 : ℚ) ^ (g + 1) ≤ (S.b : ℚ) ^ (g + 1) := pow_le_pow_left₀ (by norm_num) hb2 (g + 1)
    linarith
  have htend := S.exceptionProb_tendsto_zero hc₀_lt
  have hev_p : ∀ᶠ k : ℕ in atTop, S.exceptionProb (S.chi + 3 * κ) k < min (d₀ / 8) (1 / 2) :=
    htend.eventually (gt_mem_nhds (lt_min (by positivity) (by norm_num)))
  let A_const : ℝ := Real.log 2 + (S.chi + 3 * κ) * 2 + (S.chi + 2 * κ) * (g : ℝ)
  obtain ⟨K_exp, hK_exp⟩ := exists_nat_gt (A_const / κ)
  obtain ⟨k, hk_p, hk_ge⟩ := (hev_p.and (eventually_ge_atTop (max K_exp 1))).exists
  let N : ℕ := k + 2
  have hN3 : 3 ≤ N := by have := (le_max_right K_exp 1).trans hk_ge; omega
  have hNsub : N - 2 = k := by omega
  have hp_lt_d : S.exceptionProb (S.chi + 3 * κ) (N - 2) < d₀ / 8 := by
    rw [hNsub]; exact hk_p.trans_le (min_le_left _ _)
  have hp_lt_half : S.exceptionProb (S.chi + 3 * κ) (N - 2) < 1 / 2 := by
    rw [hNsub]; exact hk_p.trans_le (min_le_right _ _)
  have hinv_le2 : (1 - S.exceptionProb (S.chi + 3 * κ) (N - 2))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hexp_bound :
      (1 - S.exceptionProb (S.chi + 3 * κ) (N - 2))⁻¹ *
        Real.exp (-(S.chi + 3 * κ) * ((N - 2 : ℕ) : ℝ)) ≤
      Real.exp (-(S.chi + 2 * κ) * ((N + g : ℕ) : ℝ)) := by
    have hk_gt : A_const < κ * (N : ℝ) := by
      have h1 : A_const / κ < (k : ℝ) :=
        hK_exp.trans_le (Nat.cast_le.mpr ((le_max_left K_exp 1).trans hk_ge))
      have h2 : A_const < (k : ℝ) * κ := (div_lt_iff₀ hκ).mp h1
      have hkN : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show k ≤ N by omega)
      nlinarith
    have hlog2 : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
    calc
      (1 - S.exceptionProb (S.chi + 3 * κ) (N - 2))⁻¹ *
          Real.exp (-(S.chi + 3 * κ) * ((N - 2 : ℕ) : ℝ))
          ≤ 2 * Real.exp (-(S.chi + 3 * κ) * ((N - 2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hinv_le2 (Real.exp_pos _).le
      _ = Real.exp (Real.log 2 + -(S.chi + 3 * κ) * ((N - 2 : ℕ) : ℝ)) := by
        rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ Real.exp (-(S.chi + 2 * κ) * ((N + g : ℕ) : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hNcast : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ N)]; norm_num
        have hNgcast : ((N + g : ℕ) : ℝ) = (N : ℝ) + (g : ℝ) := Nat.cast_add N g
        rw [hNcast, hNgcast]
        dsimp only [A_const] at hk_gt
        linarith only [hk_gt]
  exact ⟨κ, θ, d₀, g, N, hκ, h4κ, hd₀_pos, hd₀θ, hθ_lt1, hθ_margin, hgap, hN3, hp_lt_d, hexp_bound⟩

/-! ### Part 4: The `p = 0` branch -/

/-- Aggregated block `System` with contraction `r^(N + g)` and rational scores `V / b^(N - 1)`. -/
def blockSystem (N g : ℕ) (hN : 1 ≤ N) : System where
  a := S.a ^ (N + g)
  b := S.b ^ (N + g)
  one_lt_a := one_lt_pow₀ S.one_lt_a (by omega)
  a_lt_b := Nat.pow_lt_pow_left S.a_lt_b (by omega)
  coprime := S.coprime.pow (N + g) (N + g)
  scores := (S.blockIntAlphabet N).image (fun z : ℤ => (z : ℚ) / (S.b : ℚ) ^ (N - 1))
  weights :=
    PMF.ofFintype
      (fun q : (S.blockIntAlphabet N).image (fun z : ℤ => (z : ℚ) / (S.b : ℚ) ^ (N - 1)) =>
        ENNReal.ofReal (S.blockIntMass N (mem_image.mp q.2).choose))
      (by
        have hb : (S.b : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr ((zero_lt_one.trans S.one_lt_a).trans S.a_lt_b).ne'
        have hinj : Function.Injective (fun z : ℤ => (z : ℚ) / (S.b : ℚ) ^ (N - 1)) := by
          intro z₁ z₂ h
          exact_mod_cast div_left_inj' (pow_ne_zero _ hb) |>.mp h
        let f : ℤ → ℚ := fun z => (z : ℚ) / (S.b : ℚ) ^ (N - 1)
        let e : S.blockIntAlphabet N ≃
            (S.blockIntAlphabet N).image f :=
          { toFun := fun z => ⟨f z.1, mem_image_of_mem f z.2⟩
            invFun := fun q => ⟨(mem_image.mp q.2).choose, (mem_image.mp q.2).choose_spec.1⟩
            left_inv := fun z => Subtype.ext (hinj (mem_image.mp (mem_image_of_mem f z.2)).choose_spec.2)
            right_inv := fun q => Subtype.ext (mem_image.mp q.2).choose_spec.2 }
        rw [← Equiv.sum_comp e,
          ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => S.blockIntMass_nonneg N _)]
        have hsum : (∑ z : S.blockIntAlphabet N, S.blockIntMass N (mem_image.mp (e z).2).choose) = 1 := by
          have hcongr : ∀ z : S.blockIntAlphabet N,
              S.blockIntMass N (mem_image.mp (e z).2).choose = S.blockIntMass N z.1 := fun z => by
            congr 1; exact hinj (mem_image.mp (e z).2).choose_spec.2
          rw [sum_congr rfl fun z _ => hcongr z,
            Finset.sum_coe_sort (S.blockIntAlphabet N) (S.blockIntMass N)]
          exact S.sum_blockIntMass N
        rw [hsum, ENNReal.ofReal_one])

theorem blockSystem_r (N g : ℕ) (hN : 1 ≤ N) :
    (S.blockSystem N g hN).r = S.r ^ (N + g) := by
  unfold blockSystem System.r
  push_cast
  rw [div_pow]

theorem blockSystem_chi (N g : ℕ) (hN : 1 ≤ N) :
    (S.blockSystem N g hN).chi = ((N + g : ℕ) : ℝ) * S.chi := by
  unfold blockSystem System.chi
  rw [Nat.cast_pow, Nat.cast_pow, ← div_pow, Real.log_pow]

theorem blockSystem_weight_toReal (N g : ℕ) (hN : 1 ≤ N) (z : ℤ) (hz : z ∈ S.blockIntAlphabet N) :
    ((S.blockSystem N g hN).weights
      ⟨(z : ℚ) / (S.b : ℚ) ^ (N - 1),
        mem_image_of_mem (fun u : ℤ => (u : ℚ) / (S.b : ℚ) ^ (N - 1)) hz⟩).toReal =
      S.blockIntMass N z := by
  have hb : (S.b : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr ((zero_lt_one.trans S.one_lt_a).trans S.a_lt_b).ne'
  let f : ℤ → ℚ := fun u => (u : ℚ) / (S.b : ℚ) ^ (N - 1)
  have hinj : Function.Injective f := by
    intro z₁ z₂ h
    exact_mod_cast div_left_inj' (pow_ne_zero _ hb) |>.mp h
  change (ENNReal.ofReal (S.blockIntMass N (mem_image.mp (mem_image_of_mem f hz)).choose)).toReal = _
  rw [ENNReal.toReal_ofReal (S.blockIntMass_nonneg N _)]
  congr 1
  exact hinj (mem_image.mp (mem_image_of_mem f hz)).choose_spec.2

private theorem blockSum_ofFn_rat (r : ℚ) {k : ℕ} (f : Fin k → ℚ) :
    blockSum r (List.ofFn f) = ∑ j : Fin k, r ^ j.val * f j := by
  induction k with
  | zero => simp [blockSum]
  | succ k ih =>
    rw [List.ofFn_succ, blockSum, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ', mul_sum, mul_assoc]

/-- Injectivity of finite sums of aggregated block values under the gap condition. -/
theorem blockSystem_prefixSum_injective (hnorm : S.IsNormalized) {N g : ℕ} (hN : 1 ≤ N)
    (hgap : S.normDiffBlockDiameter < (S.b : ℚ) ^ (g + 1)) (k : ℕ) :
    Function.Injective ((S.blockSystem N g hN).prefixSum k) := by
  intro u v heq
  have ha : S.a ≠ 0 := (zero_lt_one.trans S.one_lt_a).ne'
  let D : Set ℚ := ((S.blockIntAlphabet N).image (fun z : ℤ => (z : ℚ) / (S.b : ℚ) ^ (N - 1)) : Set ℚ)
  let uL : List ℚ := List.ofFn (fun j : Fin k => (u j : ℚ))
  let vL : List ℚ := List.ofFn (fun j : Fin k => (v j : ℚ))
  have hsum_cast (w : Fin k → (S.blockSystem N g hN).scores) :
      ((blockSum (((S.a : ℚ) / S.b) ^ (N + g)) (List.ofFn fun j => (w j : ℚ)) : ℚ) : ℝ) =
      (S.blockSystem N g hN).prefixSum k w := by
    rw [blockSum_ofFn_rat, Rat.cast_sum]
    unfold prefixSum
    refine sum_congr rfl fun j _ => ?_
    rw [S.blockSystem_r]
    push_cast
    rfl
  have hQeq : blockSum (((S.a : ℚ) / S.b) ^ (N + g)) uL =
      blockSum (((S.a : ℚ) / S.b) ^ (N + g)) vL := by
    apply Rat.cast_injective (α := ℝ)
    rw [hsum_cast u, hsum_cast v]
    exact heq
  have hden : ∀ x ∈ D, ∃ z : ℤ, x = (z : ℚ) / (S.b : ℚ) ^ (N - 1) := by
    intro x hx
    obtain ⟨z, _, rfl⟩ := mem_image.mp hx
    exact ⟨z, rfl⟩
  have hdiam : ∀ x ∈ D, ∀ y ∈ D,
      |x - y| ≤ (1 - ((S.a : ℚ) / S.b) ^ (N + g)) * S.normDiffBlockDiameter := by
    intro x hx y hy
    obtain ⟨z₁, hz₁, rfl⟩ := mem_image.mp hx
    obtain ⟨z₂, hz₂, rfl⟩ := mem_image.mp hy
    exact S.blockInt_div_diameter hnorm N g hz₁ hz₂
  have huL : ∀ x ∈ uL, x ∈ D := by
    intro x hx; rw [List.mem_ofFn] at hx; obtain ⟨j, rfl⟩ := hx; exact (u j).2
  have hvL : ∀ x ∈ vL, x ∈ D := by
    intro x hx; rw [List.mem_ofFn] at hx; obtain ⟨j, rfl⟩ := hx; exact (v j).2
  have hListEq := blockSum_injective_of_gap ha S.a_lt_b S.coprime hN D
    S.normDiffBlockDiameter_nonneg hgap hden hdiam (by simp [uL, vL]) huL hvL hQeq
  funext j
  have hj := congrArg (fun L : List ℚ => L[j.val]?) hListEq
  simp only [uL, vL, List.getElem?_ofFn, j.isLt, ↓reduceDIte, Option.some.injEq] at hj
  exact Subtype.ext hj

/-- When `p = 0`, the aggregated block system has strictly supercritical collision entropy `h₂ > χ`. -/
theorem blockSystem_chi_lt_h₂_of_exceptionProb_zero (hnorm : S.IsNormalized)
    {κ : ℝ} {N g : ℕ} (hκ : 0 < κ) (hN : 3 ≤ N)
    (hgap : S.normDiffBlockDiameter < (S.b : ℚ) ^ (g + 1))
    (hp0 : S.exceptionProb (S.chi + 3 * κ) (N - 2) = 0)
    (hbound : Real.exp (-(S.chi + 3 * κ) * ((N - 2 : ℕ) : ℝ)) ≤
      Real.exp (-(S.chi + 2 * κ) * ((N + g : ℕ) : ℝ))) :
    (S.blockSystem N g (by omega)).chi < (S.blockSystem N g (by omega)).h₂ := by
  let SB := S.blockSystem N g (by omega)
  have hN1 : 1 ≤ N := by omega
  have hinj (k : ℕ) : Function.Injective (SB.prefixSum k) :=
    S.blockSystem_prefixSum_injective hnorm hN1 hgap k
  -- For injective prefix sums, `Q_k = (Q_1)^k`.
  have hQk (k : ℕ) : SB.collisionProbability k = (SB.collisionProbability 1) ^ k := by
    have hmass (m : ℕ) (w : Fin m → SB.scores) :
        SB.prefixMass m (SB.prefixSum m w) = SB.wordWeight m w := by
      unfold prefixMass
      have hfilt : (univ.filter fun w' : Fin m → SB.scores => SB.prefixSum m w' = SB.prefixSum m w) = {w} := by
        ext w'; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun h => hinj m h, fun h => h ▸ rfl⟩
      rw [hfilt, sum_singleton]
    have hQ_eq (m : ℕ) : SB.collisionProbability m =
        (∑ q : SB.scores, ((SB.weights q).toReal) ^ 2) ^ m := by
      unfold collisionProbability prefixValues
      rw [sum_image (fun a _ b _ h => hinj m h)]
      simp_rw [hmass m]
      unfold wordWeight
      simp_rw [← prod_pow]
      rw [← Fintype.prod_sum (fun (_ : Fin m) (q : SB.scores) => ((SB.weights q).toReal) ^ 2),
        Finset.prod_const, card_univ, Fintype.card_fin]
    rw [hQ_eq k, hQ_eq 1, pow_one]
  -- Bound `Q_1 ≤ max_v blockIntMass N v ≤ exp(-(χ + 2κ)(N + g))`.
  have hmax_v (v : ℤ) : S.blockIntMass N v ≤ Real.exp (-(S.chi + 2 * κ) * ((N + g : ℕ) : ℝ)) := by
    have htyp : S.blockIntMass N v =
        ∑ w ∈ univ.filter (fun w => S.isExcWord N hN (S.chi + 3 * κ) w = false ∧ S.blockInt N w = v),
          S.wordWeight N w := by
      unfold blockIntMass
      rw [sum_filter, sum_filter]
      refine sum_congr rfl fun w _ => ?_
      by_cases he : S.isExcWord N hN (S.chi + 3 * κ) w = false
      · simp [he]
      · have htrue : S.isExcWord N hN (S.chi + 3 * κ) w = true := by
          cases h : S.isExcWord N hN (S.chi + 3 * κ) w <;> simp_all
        have hwt0 : S.wordWeight N w = 0 := by
          have hmem_exc : w ∈ univ.filter (fun u => S.isExcWord N hN (S.chi + 3 * κ) u = true) :=
            mem_filter.mpr ⟨mem_univ w, htrue⟩
          have hle := single_le_sum (f := S.wordWeight N) (fun u _ => S.wordWeight_nonneg N u) hmem_exc
          rw [S.sum_wordWeight_isExcWord_true, hp0] at hle
          exact le_antisymm hle (S.wordWeight_nonneg N w)
        simp [he, hwt0]
    rw [htyp]
    exact (S.sum_wordWeight_typical_eq_le hnorm N hN (S.chi + 3 * κ) v).trans hbound
  have hQ1_le : SB.collisionProbability 1 ≤ Real.exp (-(S.chi + 2 * κ) * ((N + g : ℕ) : ℝ)) := by
    have hmass1 (q : SB.scores) : (SB.weights q).toReal ≤ Real.exp (-(S.chi + 2 * κ) * ((N + g : ℕ) : ℝ)) := by
      obtain ⟨z, hz, hzq⟩ := mem_image.mp q.2
      have hqeq : q = ⟨(z : ℚ) / (S.b : ℚ) ^ (N - 1), mem_image_of_mem _ hz⟩ := Subtype.ext hzq.symm
      rw [hqeq, S.blockSystem_weight_toReal N g hN1 z hz]
      exact hmax_v z
    have hQ1_sum : SB.collisionProbability 1 = ∑ q : SB.scores, ((SB.weights q).toReal) ^ 2 := by
      unfold collisionProbability prefixValues
      rw [sum_image (fun a _ b _ h => hinj 1 h)]
      have h1 : ∀ w : Fin 1 → SB.scores, SB.prefixMass 1 (SB.prefixSum 1 w) ^ 2 =
          ((SB.weights (w 0)).toReal) ^ 2 := fun w => by
        rw [SB.prefixSum_one, SB.prefixMass_one_eq_weight]
      simp_rw [h1]
      let e1 : SB.scores ≃ (Fin 1 → SB.scores) :=
        { toFun := fun q _ => q, invFun := fun w => w 0,
          left_inv := fun _ => rfl, right_inv := fun w => funext fun i => by rw [Fin.eq_zero i] }
      rw [← Equiv.sum_comp e1]
      rfl
    rw [hQ1_sum]
    calc
      ∑ q : SB.scores, ((SB.weights q).toReal) ^ 2
          ≤ ∑ q : SB.scores, (SB.weights q).toReal * Real.exp (-(S.chi + 2 * κ) * ((N + g : ℕ) : ℝ)) :=
        sum_le_sum fun q _ => by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_left (hmass1 q) ENNReal.toReal_nonneg
      _ = Real.exp (-(S.chi + 2 * κ) * ((N + g : ℕ) : ℝ)) := by
        rw [← sum_mul, SB.sum_weights_toReal, one_mul]
  have hh2_eq : SB.h₂ = -Real.log (SB.collisionProbability 1) := by
    have htend : Tendsto (fun k : ℕ => -Real.log (SB.collisionProbability k) / k)
        atTop (𝓝 (-Real.log (SB.collisionProbability 1))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hQk k, Real.log_pow]
      field_simp [hkR]
    exact tendsto_nhds_unique SB.tendsto_collisionEntropy_div htend
  have hlog_ge : (S.chi + 2 * κ) * ((N + g : ℕ) : ℝ) ≤ -Real.log (SB.collisionProbability 1) := by
    have hlog := Real.log_le_log (SB.collisionProbability_pos 1) hQ1_le
    rw [Real.log_exp] at hlog
    linarith
  rw [hh2_eq, S.blockSystem_chi N g hN1]
  have hNg_pos : (0 : ℝ) < ((N + g : ℕ) : ℝ) := by exact_mod_cast (show 0 < N + g by omega)
  nlinarith

/-! ### Part 5: Conditional block distributions (`p > 0`), Equations (59)–(60), and Potentials -/

/-- Conditional block distribution given `ω = false` (typical) or `ω = true` (exceptional). -/
def condBlockMass (N : ℕ) (hN : 3 ≤ N) (c₀ : ℝ) (b' : Bool) (v : ℤ) : ℝ :=
  let p := S.exceptionProb c₀ (N - 2)
  (if b' then p⁻¹ else (1 - p)⁻¹) *
    ∑ w ∈ univ.filter (fun w : Fin N → S.scores => S.isExcWord N hN c₀ w = b' ∧ S.blockInt N w = v),
      S.wordWeight N w

theorem condBlockMass_nonneg (N : ℕ) (hN : 3 ≤ N) (c₀ : ℝ)
    (hp0 : 0 < S.exceptionProb c₀ (N - 2)) (hp1 : S.exceptionProb c₀ (N - 2) < 1)
    (b' : Bool) (v : ℤ) :
    0 ≤ S.condBlockMass N hN c₀ b' v := by
  unfold condBlockMass
  refine mul_nonneg ?_ (sum_nonneg fun w _ => S.wordWeight_nonneg N w)
  cases b'
  · exact inv_nonneg.mpr (sub_pos.mpr hp1).le
  · exact inv_nonneg.mpr hp0.le

theorem sum_condBlockMass (N : ℕ) (hN : 3 ≤ N) (c₀ : ℝ)
    (hp0 : 0 < S.exceptionProb c₀ (N - 2)) (hp1 : S.exceptionProb c₀ (N - 2) < 1)
    (b' : Bool) :
    ∑ v ∈ S.blockIntAlphabet N, S.condBlockMass N hN c₀ b' v = 1 := by
  unfold condBlockMass
  rw [← mul_sum]
  have hfib :
      (∑ v ∈ S.blockIntAlphabet N,
        ∑ w ∈ univ.filter (fun w => S.isExcWord N hN c₀ w = b' ∧ S.blockInt N w = v), S.wordWeight N w) =
      ∑ w ∈ univ.filter (fun w => S.isExcWord N hN c₀ w = b'), S.wordWeight N w := by
    have hcongr : ∀ v ∈ S.blockIntAlphabet N,
        (univ.filter fun w => S.isExcWord N hN c₀ w = b' ∧ S.blockInt N w = v) =
        (univ.filter fun w => S.isExcWord N hN c₀ w = b').filter (fun w => S.blockInt N w = v) := by
      intro v _; ext w; simp [and_comm]
    rw [sum_congr rfl fun v hv => sum_congr (hcongr v hv) (fun _ _ => rfl)]
    exact sum_fiberwise_of_maps_to (fun w _ => mem_image_of_mem _ (mem_univ w)) _
  rw [hfib]
  cases b'
  · rw [if_neg Bool.false_ne_true, S.sum_wordWeight_isExcWord_false N hN c₀,
      inv_mul_cancel₀ (sub_pos.mpr hp1).ne']
  · rw [if_pos rfl, S.sum_wordWeight_isExcWord_true N hN c₀, inv_mul_cancel₀ hp0.ne']

/-- Mixture identity: averaging the two conditional block laws with `(1 - p, p)` recovers
the unconditional block law `S.blockIntMass N`. -/
theorem condBlockMass_mixture (N : ℕ) (hN : 3 ≤ N) (c₀ : ℝ)
    (hp0 : 0 < S.exceptionProb c₀ (N - 2)) (hp1 : S.exceptionProb c₀ (N - 2) < 1) (v : ℤ) :
    (1 - S.exceptionProb c₀ (N - 2)) * S.condBlockMass N hN c₀ false v +
      S.exceptionProb c₀ (N - 2) * S.condBlockMass N hN c₀ true v = S.blockIntMass N v := by
  unfold condBlockMass blockIntMass
  simp only [Bool.false_eq_true, ↓reduceIte, ← mul_assoc,
    mul_inv_cancel₀ (sub_pos.mpr hp1).ne', mul_inv_cancel₀ hp0.ne', one_mul]
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  cases S.isExcWord N hN c₀ w <;> simp

/-- **Equation (59)**: Maximum point mass of the typical conditional block distribution. -/
theorem condBlockMass_false_le (hnorm : S.IsNormalized) (N : ℕ) (hN : 3 ≤ N)
    (c₀ : ℝ) (hp1 : S.exceptionProb c₀ (N - 2) < 1) (v : ℤ) :
    S.condBlockMass N hN c₀ false v ≤
      (1 - S.exceptionProb c₀ (N - 2))⁻¹ * Real.exp (-c₀ * ((N - 2 : ℕ) : ℝ)) := by
  unfold condBlockMass
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact mul_le_mul_of_nonneg_left (S.sum_wordWeight_typical_eq_le hnorm N hN c₀ v)
    (inv_nonneg.mpr (sub_pos.mpr hp1).le)

/-- Both conditional block distributions (`ω = false` and `ω = true`) have difference gcd `1`,
because the first and last digits remain independent of the middle `N - 2` digits. -/
theorem condBlockMass_diff_gcd_eq_one (hnorm : S.IsNormalized) (N : ℕ) (hN : 3 ≤ N)
    (c₀ : ℝ) (hp0 : 0 < S.exceptionProb c₀ (N - 2)) (hp1 : S.exceptionProb c₀ (N - 2) < 1)
    (b' : Bool) :
    let Ipos := (S.blockIntAlphabet N).filter fun v => 0 < S.condBlockMass N hN c₀ b' v
    ((Ipos ×ˢ Ipos).image fun p => p.1 - p.2).gcd (fun k : ℤ => k.natAbs) = 1 := by
  dsimp only
  let Ipos := (S.blockIntAlphabet N).filter fun v => 0 < S.condBlockMass N hN c₀ b' v
  let Dset := (Ipos ×ˢ Ipos).image fun p => p.1 - p.2
  let G : ℕ := Dset.gcd (fun k : ℤ => k.natAbs)
  -- There exists at least one middle word `mid₀` realizing the event `b'`.
  have hex_mid : ∃ mid₀ : Fin (N - 2) → S.scores,
      decide (Real.exp (-c₀ * ((N - 2 : ℕ) : ℝ)) < S.prefixMass (N - 2) (S.prefixSum (N - 2) mid₀)) = b' := by
    have hsum_pos : 0 < ∑ w ∈ univ.filter (fun w => S.isExcWord N hN c₀ w = b'), S.wordWeight N w := by
      cases b'
      · rw [S.sum_wordWeight_isExcWord_false]; linarith
      · rw [S.sum_wordWeight_isExcWord_true]; exact hp0
    have hne : (univ.filter fun w : Fin N → S.scores => S.isExcWord N hN c₀ w = b').Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty.mp hempty, sum_empty] at hsum_pos
      exact lt_irrefl 0 hsum_pos
    obtain ⟨w, hw⟩ := hne
    exact ⟨S.middleWord N hN w, (mem_filter.mp hw).2⟩
  obtain ⟨mid₀, hmid₀⟩ := hex_mid
  let z₀ : S.scores := ⟨0, hnorm.zero_mem⟩
  have hpos_val (d₀ dL : S.scores) :
      S.blockInt N (S.assembleWord N hN (d₀, mid₀, dL)) ∈ Ipos := by
    refine mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), ?_⟩
    unfold condBlockMass
    have hcoeff : 0 < (if b' then (S.exceptionProb c₀ (N - 2))⁻¹ else (1 - S.exceptionProb c₀ (N - 2))⁻¹) := by
      cases b'
      · exact inv_pos.mpr (sub_pos.mpr hp1)
      · exact inv_pos.mpr hp0
    refine mul_pos hcoeff ?_
    let w := S.assembleWord N hN (d₀, mid₀, dL)
    have hw_mem : w ∈ univ.filter (fun u => S.isExcWord N hN c₀ u = b' ∧ S.blockInt N u = S.blockInt N w) := by
      refine mem_filter.mpr ⟨mem_univ _, ?_, rfl⟩
      rw [S.isExcWord_assembleWord, hmid₀]
    have hw_pos : 0 < S.wordWeight N w := by
      unfold wordWeight
      exact prod_pos fun i _ => hnorm.pos_weight (w i)
    exact hw_pos.trans_le (single_le_sum (fun u _ => S.wordWeight_nonneg N u) hw_mem)
  have hdvd_b : G ∣ S.b ^ (N - 1) := by
    have hdvd_all : ∀ q ∈ S.scores, G ∣ S.b ^ (N - 1) * q.num.natAbs := by
      intro q hq
      let d : S.scores := ⟨q, hq⟩
      let v₁ := S.blockInt N (S.assembleWord N hN (d, mid₀, z₀))
      let v₂ := S.blockInt N (S.assembleWord N hN (z₀, mid₀, z₀))
      have hmem : v₁ - v₂ ∈ Dset :=
        mem_image.mpr ⟨(v₁, v₂), mem_product.mpr ⟨hpos_val d z₀, hpos_val z₀ z₀⟩, rfl⟩
      have hsub : v₁ - v₂ = (S.b : ℤ) ^ (N - 1) * q.num := by
        have h := S.blockInt_assembleWord_sub_first N hN d z₀ mid₀ z₀
        simpa only [z₀, Rat.num_zero, sub_zero] using h
      have hdvd := Finset.gcd_dvd (s := Dset) (f := fun k : ℤ => k.natAbs) hmem
      rw [hsub, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hdvd
      exact hdvd
    have hmul_gcd : S.b ^ (N - 1) * S.scores.gcd (fun q : ℚ => q.num.natAbs) =
        S.scores.gcd (fun q : ℚ => S.b ^ (N - 1) * q.num.natAbs) := by
      simpa using (Finset.gcd_mul_left (s := S.scores) (a := S.b ^ (N - 1))
        (f := fun q : ℚ => q.num.natAbs)).symm
    rw [hnorm.gcd_eq_one, mul_one] at hmul_gcd
    rw [hmul_gcd]
    exact Finset.dvd_gcd hdvd_all
  have hdvd_a : G ∣ S.a ^ (N - 1) := by
    have hdvd_all : ∀ q ∈ S.scores, G ∣ S.a ^ (N - 1) * q.num.natAbs := by
      intro q hq
      let d : S.scores := ⟨q, hq⟩
      let v₁ := S.blockInt N (S.assembleWord N hN (z₀, mid₀, d))
      let v₂ := S.blockInt N (S.assembleWord N hN (z₀, mid₀, z₀))
      have hmem : v₁ - v₂ ∈ Dset :=
        mem_image.mpr ⟨(v₁, v₂), mem_product.mpr ⟨hpos_val z₀ d, hpos_val z₀ z₀⟩, rfl⟩
      have hsub : v₁ - v₂ = (S.a : ℤ) ^ (N - 1) * q.num := by
        have h := S.blockInt_assembleWord_sub_last N hN z₀ mid₀ d z₀
        simpa only [z₀, Rat.num_zero, sub_zero] using h
      have hdvd := Finset.gcd_dvd (s := Dset) (f := fun k : ℤ => k.natAbs) hmem
      rw [hsub, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hdvd
      exact hdvd
    have hmul_gcd : S.a ^ (N - 1) * S.scores.gcd (fun q : ℚ => q.num.natAbs) =
        S.scores.gcd (fun q : ℚ => S.a ^ (N - 1) * q.num.natAbs) := by
      simpa using (Finset.gcd_mul_left (s := S.scores) (a := S.a ^ (N - 1))
        (f := fun q : ℚ => q.num.natAbs)).symm
    rw [hnorm.gcd_eq_one, mul_one] at hmul_gcd
    rw [hmul_gcd]
    exact Finset.dvd_gcd hdvd_all
  have hcop : Nat.Coprime (S.a ^ (N - 1)) (S.b ^ (N - 1)) := S.coprime.pow (N - 1) (N - 1)
  exact Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hdvd_a hdvd_b)

/-- **Equation (60)** and **`Potential`**: given the parameters of §15.2 with `p > 0`,
there exists `ε₀ ∈ (0, 1)` such that both conditional block potentials `G false, G true`
satisfy `Potential`, and the typical masked difference distribution satisfies
`‖Δ₀‖_∞ ≤ exp(-(χ + κ)(N + g))`. -/
theorem exists_mask_param_eq60 (hnorm : S.IsNormalized)
    {κ : ℝ} {N g : ℕ} (hκ : 0 < κ) (hN : 3 ≤ N)
    (hp0 : 0 < S.exceptionProb (S.chi + 3 * κ) (N - 2))
    (hp1 : S.exceptionProb (S.chi + 3 * κ) (N - 2) < 1)
    (h59 : (1 - S.exceptionProb (S.chi + 3 * κ) (N - 2))⁻¹ *
      Real.exp (-(S.chi + 3 * κ) * ((N - 2 : ℕ) : ℝ)) ≤
      Real.exp (-(S.chi + 2 * κ) * ((N + g : ℕ) : ℝ))) :
    ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1,
      (∀ b' : Bool,
        Potential (intDistPotential (S.blockIntAlphabet N)
          (S.condBlockMass N hN (S.chi + 3 * κ) b') ε₀)) ∧
      (∀ d : ℤ,
        intDistMaskedDiffMass (S.blockIntAlphabet N)
          (S.condBlockMass N hN (S.chi + 3 * κ) false) ε₀ d ≤
          Real.exp (-(S.chi + κ) * ((N + g : ℕ) : ℝ))) := by
  let M₂ : ℝ := Real.exp (-(S.chi + 2 * κ) * ((N + g : ℕ) : ℝ))
  let M₁ : ℝ := Real.exp (-(S.chi + κ) * ((N + g : ℕ) : ℝ))
  have hNg : (0 : ℝ) < ((N + g : ℕ) : ℝ) := by exact_mod_cast (show 0 < N + g by omega)
  have hM₂_lt : M₂ < M₁ := by
    dsimp only [M₂, M₁]
    exact Real.exp_lt_exp.mpr (by nlinarith)
  let ε₀ : ℝ := min (1 / 2) ((M₁ - M₂) / 2)
  have hε : ε₀ ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor
    · dsimp [ε₀]; exact lt_min (by norm_num) (by linarith)
    · dsimp [ε₀]; exact (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨ε₀, hε, ?_, ?_⟩
  · intro b'
    exact intDistPotential_potential
      (fun v _ => S.condBlockMass_nonneg N hN _ hp0 hp1 b' v)
      (S.sum_condBlockMass N hN _ hp0 hp1 b')
      (S.condBlockMass_diff_gcd_eq_one hnorm N hN _ hp0 hp1 b')
      hε
  · intro d
    have hle := intDistMaskedDiffMass_le
      (fun v _ => S.condBlockMass_nonneg N hN _ hp0 hp1 false v)
      (S.sum_condBlockMass N hN _ hp0 hp1 false)
      (Set.Ioo_subset_Icc_self hε)
      (Real.exp_pos _).le
      (fun v _ => (S.condBlockMass_false_le hnorm N hN _ hp1 v).trans h59)
      d
    have hε_le : ε₀ ≤ (M₁ - M₂) / 2 := min_le_right _ _
    have hM₂_nn : 0 ≤ M₂ := (Real.exp_pos _).le
    have hεM₂ : 0 ≤ ε₀ * M₂ := mul_nonneg hε.1.le hM₂_nn
    change intDistMaskedDiffMass _ _ _ d ≤ M₁
    linarith

end System
end
end RationalSelfSimilarMeasures
