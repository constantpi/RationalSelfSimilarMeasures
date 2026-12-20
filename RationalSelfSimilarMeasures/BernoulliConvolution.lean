import RationalSelfSimilarMeasures.CollisionSufficiency

/-! Section 8.4: fair Bernoulli convolutions for all rational parameters
`r ∈ (1/2, 1)`, including explicit `L²` density and absolute continuity
theorems for `r = 2/3`. -/

open scoped BigOperators ENNReal
open Finset Filter MeasureTheory Topology

namespace RationalSelfSimilarMeasures

noncomputable section

/-- The two-element score alphabet `{0, 1}` for fair Bernoulli convolutions. -/
def bernoulliScores : Finset ℚ := {0, 1}

theorem zero_mem_bernoulliScores : (0 : ℚ) ∈ bernoulliScores := by
  simp [bernoulliScores]

theorem one_mem_bernoulliScores : (1 : ℚ) ∈ bernoulliScores := by
  simp [bernoulliScores]

theorem card_bernoulliScores : bernoulliScores.card = 2 := by
  decide

private theorem two_mul_inv_two : (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 1 :=
  ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

/-- Fair coin flip distribution on `Bool` (`1/2` each). -/
def fairBit : PMF Bool :=
  PMF.ofFintype (fun _ : Bool => (2 : ℝ≥0∞)⁻¹) (by
    rw [Fintype.sum_bool, ← two_mul, two_mul_inv_two])

/-- Uniform probability distribution on `{0, 1}` (weight `1/2` each). -/
def fairBernoulliWeights : PMF bernoulliScores :=
  PMF.ofFintype (fun _ : bernoulliScores => (2 : ℝ≥0∞)⁻¹) (by
    rw [sum_const, card_univ, Fintype.card_coe, card_bernoulliScores, nsmul_eq_mul,
      Nat.cast_ofNat, two_mul_inv_two])

/-- The fair two-score `System` with contraction `a / b`. -/
def fairBernoulliSystem (a b : ℕ) (ha : 1 < a) (hab : a < b) (hc : a.Coprime b) : System where
  a := a
  b := b
  one_lt_a := ha
  a_lt_b := hab
  coprime := hc
  scores := bernoulliScores
  weights := fairBernoulliWeights

/-- Law of `∑_{j=0}^∞ r^j B_j` where `B_j ∈ {0, 1}` are IID fair Bernoulli random variables. -/
def bernoulliConvolution (r : ℝ) : Measure ℝ :=
  (Measure.infinitePi (fun _ : ℕ => fairBit.toMeasure)).map
    (fun ω => ∑' j : ℕ, r ^ j * if ω j then (1 : ℝ) else 0)

/-- The fair Bernoulli convolution at parameter `r = 2/3`. -/
def bernoulliTwoThirds : Measure ℝ :=
  bernoulliConvolution (2 / 3)

private def boolToBernoulliScore : Bool ≃ bernoulliScores where
  toFun b := if b then ⟨1, one_mem_bernoulliScores⟩ else ⟨0, zero_mem_bernoulliScores⟩
  invFun q := q.1 ≠ 0
  left_inv b := by cases b <;> simp
  right_inv q := by
    apply Subtype.ext
    have hq := q.2
    simp only [bernoulliScores, mem_insert, mem_singleton] at hq
    rcases hq with h0 | h1
    · simp [h0]
    · simp [h1]

private theorem fairBernoulliWeights_apply (q : bernoulliScores) :
    fairBernoulliWeights q = (2 : ℝ≥0∞)⁻¹ := by
  unfold fairBernoulliWeights
  rw [PMF.ofFintype_apply]

private theorem fairBernoulliWeights_toReal (q : bernoulliScores) :
    (fairBernoulliWeights q).toReal = 1 / 2 := by
  rw [fairBernoulliWeights_apply, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]

private theorem map_boolToBernoulliScore :
    fairBit.toMeasure.map boolToBernoulliScore = fairBernoulliWeights.toMeasure := by
  apply Measure.ext_of_singleton
  intro q
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have hpre : boolToBernoulliScore ⁻¹' {q} = {boolToBernoulliScore.symm q} := by
    ext b
    simp [Equiv.eq_symm_apply]
  rw [hpre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    fairBernoulliWeights_apply]
  unfold fairBit
  rw [PMF.ofFintype_apply]

/-- The `System.law` of `fairBernoulliSystem` is literally `bernoulliConvolution (a / b)`. -/
theorem fairBernoulliSystem_law {a b : ℕ} (ha : 1 < a) (hab : a < b) (hc : a.Coprime b) :
    (fairBernoulliSystem a b ha hab hc).law = bernoulliConvolution ((a : ℝ) / b) := by
  let S := fairBernoulliSystem a b ha hab hc
  let μB : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ => fairBit.toMeasure)
  let Φ : (ℕ → Bool) → (ℕ → S.scores) := fun ω j => boolToBernoulliScore (ω j)
  have hΦ_meas : Measurable Φ :=
    measurable_pi_iff.mpr fun j => Measurable.of_discrete.comp (measurable_pi_apply j)
  have hmap_pi : μB.map Φ = S.scoreMeasure := by
    apply Measure.eq_infinitePi
    intro s t ht
    rw [Measure.map_apply hΦ_meas (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
    have hpre : Φ ⁻¹' Set.pi (s : Set ℕ) t =
        Set.pi (s : Set ℕ) (fun i => boolToBernoulliScore ⁻¹' t i) := by
      ext ω
      rfl
    rw [hpre, Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
    refine prod_congr rfl fun i _ => ?_
    let ti : Set bernoulliScores := t i
    have hti : MeasurableSet ti := ht i
    change fairBit.toMeasure (boolToBernoulliScore ⁻¹' ti) =
      fairBernoulliWeights.toMeasure ti
    rw [← Measure.map_apply Measurable.of_discrete hti, map_boolToBernoulliScore]
  have hcomp : (fun ω : ℕ → Bool =>
      ∑' j : ℕ, ((a : ℝ) / b) ^ j * if ω j then (1 : ℝ) else 0) = S.randomSum ∘ Φ := by
    ext ω
    change _ = ∑' j : ℕ, S.r ^ j * ((boolToBernoulliScore (ω j) : ℚ) : ℝ)
    congr 1
    ext j
    cases ω j <;> simp [S, fairBernoulliSystem, System.r, boolToBernoulliScore]
  unfold bernoulliConvolution
  rw [hcomp, ← Measure.map_map S.measurable_randomSum hΦ_meas, hmap_pi]
  rfl

private theorem bernoulliScore_eq_zero_or_one (q : bernoulliScores) :
    (q : ℚ) = 0 ∨ (q : ℚ) = 1 := by
  have hq := q.2
  simpa only [bernoulliScores, mem_insert, mem_singleton] using hq

/-- Different binary words of length `n` give distinct partial sums for any
reduced rational contraction `a / b` (`1 < a < b`). -/
theorem fairBernoulliSystem_prefixSum_injective {a b : ℕ} (ha : 1 < a) (hab : a < b)
    (hc : a.Coprime b) (n : ℕ) :
    Function.Injective ((fairBernoulliSystem a b ha hab hc).prefixSum n) := by
  let S := fairBernoulliSystem a b ha hab hc
  have hb_pos : 0 < b := (zero_lt_one.trans ha).trans hab
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
  induction n with
  | zero =>
    intro u v _
    funext j
    exact j.elim0
  | succ n ih =>
    intro u v huv
    -- First show the last digits coincide by clearing denominators and reducing mod `b`.
    have huv' : (∑ j : Fin (n + 1), ((a : ℝ) / b) ^ j.val * ((u j : ℚ) : ℝ)) =
        ∑ j : Fin (n + 1), ((a : ℝ) / b) ^ j.val * ((v j : ℚ) : ℝ) := huv
    have huvQ : (∑ j : Fin (n + 1), ((a : ℚ) / b) ^ j.val * (u j : ℚ)) =
        ∑ j : Fin (n + 1), ((a : ℚ) / b) ^ j.val * (v j : ℚ) := by
      apply Rat.cast_injective (α := ℝ)
      simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_div,
        Rat.cast_natCast] using huv'
    let d (w : Fin (n + 1) → bernoulliScores) (j : Fin (n + 1)) : ℤ :=
      if (w j : ℚ) = 0 then 0 else 1
    have hd_cast (w : Fin (n + 1) → bernoulliScores) (j : Fin (n + 1)) :
        (d w j : ℚ) = (w j : ℚ) := by
      rcases bernoulliScore_eq_zero_or_one (w j) with h0 | h1
      · simp [d, h0]
      · simp [d, h1]
    have hmul := congrArg (fun x : ℚ => x * (b : ℚ) ^ n) huvQ
    have hterm (w : Fin (n + 1) → bernoulliScores) :
        (∑ j : Fin (n + 1), ((a : ℚ) / b) ^ j.val * (w j : ℚ)) * (b : ℚ) ^ n =
        ((∑ j : Fin (n + 1), (a : ℤ) ^ j.val * (b : ℤ) ^ (n - j.val) * d w j : ℤ) : ℚ) := by
      rw [sum_mul, Int.cast_sum]
      refine sum_congr rfl fun j _ => ?_
      have hj : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
      have hpow : (b : ℚ) ^ n = (b : ℚ) ^ (n - j.val) * (b : ℚ) ^ j.val := by
        rw [← pow_add, Nat.sub_add_cancel hj]
      rw [div_pow, hpow, ← hd_cast w j]
      push_cast
      field_simp [hbQ]
    rw [hterm u, hterm v] at hmul
    have hint : (∑ j : Fin (n + 1), (a : ℤ) ^ j.val * (b : ℤ) ^ (n - j.val) * d u j) =
        ∑ j : Fin (n + 1), (a : ℤ) ^ j.val * (b : ℤ) ^ (n - j.val) * d v j :=
      Int.cast_injective hmul
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hint
    simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one, Fin.val_castSucc] at hint
    have hdiff : (a : ℤ) ^ n * (d u (Fin.last n) - d v (Fin.last n)) =
        ∑ j : Fin n, (a : ℤ) ^ j.val * (b : ℤ) ^ (n - j.val) *
          (d v j.castSucc - d u j.castSucc) := by
      have hsub : (∑ j : Fin n, (a : ℤ) ^ j.val * (b : ℤ) ^ (n - j.val) * d v j.castSucc) -
          (∑ j : Fin n, (a : ℤ) ^ j.val * (b : ℤ) ^ (n - j.val) * d u j.castSucc) =
          ∑ j : Fin n, (a : ℤ) ^ j.val * (b : ℤ) ^ (n - j.val) *
            (d v j.castSucc - d u j.castSucc) := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun _ _ => by ring
      linarith
    have hdvd_rhs : (b : ℤ) ∣
        ∑ j : Fin n, (a : ℤ) ^ j.val * (b : ℤ) ^ (n - j.val) *
          (d v j.castSucc - d u j.castSucc) := by
      refine dvd_sum fun j _ => ?_
      have hpos_sub : 1 ≤ n - j.val := by have := j.isLt; omega
      have hbdvd : (b : ℤ) ∣ (b : ℤ) ^ (n - j.val) := dvd_pow_self _ (by omega)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hbdvd _) _
    rw [← hdiff] at hdvd_rhs
    have hcop : IsCoprime (b : ℤ) ((a : ℤ) ^ n) := hc.symm.isCoprime.pow_right
    have hdvd_d : (b : ℤ) ∣ (d u (Fin.last n) - d v (Fin.last n)) :=
      hcop.dvd_of_dvd_mul_left hdvd_rhs
    have hd_eq : d u (Fin.last n) = d v (Fin.last n) := by
      rcases hdvd_d with ⟨k, hk⟩
      have hu_bound : d u (Fin.last n) = 0 ∨ d u (Fin.last n) = 1 := by
        dsimp [d]; split_ifs <;> simp
      have hv_bound : d v (Fin.last n) = 0 ∨ d v (Fin.last n) = 1 := by
        dsimp [d]; split_ifs <;> simp
      have hb3 : (3 : ℤ) ≤ (b : ℤ) := by omega
      have habs_le : |d u (Fin.last n) - d v (Fin.last n)| ≤ 1 := by
        rcases hu_bound with h1 | h1 <;> rcases hv_bound with h2 | h2 <;>
          simp [h1, h2]
      have hk0 : k = 0 := by
        by_contra hkne
        have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hkne
        have hmul_abs : |d u (Fin.last n) - d v (Fin.last n)| = (b : ℤ) * |k| := by
          rw [hk, abs_mul, abs_of_nonneg (by omega)]
        nlinarith
      rw [hk0, mul_zero] at hk
      omega
    have hlast : u (Fin.last n) = v (Fin.last n) := by
      apply Subtype.ext
      rw [← hd_cast u, ← hd_cast v, hd_eq]
    -- Cancel the last term and apply the induction hypothesis to the prefix.
    have hpref : S.prefixSum n (fun j => u j.castSucc) = S.prefixSum n (fun j => v j.castSucc) := by
      change (∑ j : Fin (n + 1), S.r ^ j.val * ((u j : ℚ) : ℝ)) =
        ∑ j : Fin (n + 1), S.r ^ j.val * ((v j : ℚ) : ℝ) at huv
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, hlast] at huv
      exact add_right_cancel huv
    have hinit := ih hpref
    funext j
    refine Fin.lastCases hlast (fun i => congrFun hinit i) j

theorem fairBernoulliSystem_wordWeight {a b : ℕ} (ha : 1 < a) (hab : a < b) (hc : a.Coprime b)
    (n : ℕ) (w : Fin n → (fairBernoulliSystem a b ha hab hc).scores) :
    (fairBernoulliSystem a b ha hab hc).wordWeight n w = (1 / 2 : ℝ) ^ n := by
  let w' : Fin n → bernoulliScores := w
  change ∏ j : Fin n, (fairBernoulliWeights (w' j)).toReal = (1 / 2 : ℝ) ^ n
  simp_rw [fairBernoulliWeights_toReal]
  simp

theorem fairBernoulliSystem_prefixMass {a b : ℕ} (ha : 1 < a) (hab : a < b) (hc : a.Coprime b)
    (n : ℕ) (w : Fin n → (fairBernoulliSystem a b ha hab hc).scores) :
    (fairBernoulliSystem a b ha hab hc).prefixMass n
        ((fairBernoulliSystem a b ha hab hc).prefixSum n w) = (1 / 2 : ℝ) ^ n := by
  classical
  let S := fairBernoulliSystem a b ha hab hc
  have hinj := fairBernoulliSystem_prefixSum_injective ha hab hc n
  unfold System.prefixMass
  have hfilt : (univ.filter fun u : Fin n → S.scores => S.prefixSum n u = S.prefixSum n w) = {w} := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact hinj.eq_iff
  rw [hfilt, sum_singleton]
  exact fairBernoulliSystem_wordWeight ha hab hc n w

theorem fairBernoulliSystem_prefixValues_card {a b : ℕ} (ha : 1 < a) (hab : a < b)
    (hc : a.Coprime b) (n : ℕ) :
    ((fairBernoulliSystem a b ha hab hc).prefixValues n).card = 2 ^ n := by
  unfold System.prefixValues
  rw [card_image_of_injective _ (fairBernoulliSystem_prefixSum_injective ha hab hc n),
    card_univ, Fintype.card_fun, Fintype.card_fin]
  change (Fintype.card bernoulliScores) ^ n = 2 ^ n
  rw [Fintype.card_coe, card_bernoulliScores]

/-- Exact collision probability `Q_n = 2⁻ⁿ` for fair Bernoulli convolutions. -/
theorem fairBernoulliSystem_collisionProbability {a b : ℕ} (ha : 1 < a) (hab : a < b)
    (hc : a.Coprime b) (n : ℕ) :
    (fairBernoulliSystem a b ha hab hc).collisionProbability n = (1 / 2 : ℝ) ^ n := by
  let S := fairBernoulliSystem a b ha hab hc
  unfold System.collisionProbability
  have hterm : ∀ x ∈ S.prefixValues n, S.prefixMass n x ^ 2 = ((1 / 2 : ℝ) ^ n) ^ 2 := by
    intro x hx
    obtain ⟨w, _, rfl⟩ := mem_image.mp hx
    rw [fairBernoulliSystem_prefixMass ha hab hc n w]
  rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul,
    fairBernoulliSystem_prefixValues_card ha hab hc n]
  push_cast
  rw [pow_two, ← mul_assoc, ← mul_pow]
  norm_num

/-- Exact collision entropy rate `h₂ = log 2` for fair Bernoulli convolutions. -/
theorem fairBernoulliSystem_h₂ {a b : ℕ} (ha : 1 < a) (hab : a < b) (hc : a.Coprime b) :
    (fairBernoulliSystem a b ha hab hc).h₂ = Real.log 2 := by
  let S := fairBernoulliSystem a b ha hab hc
  have hconst : ∀ᶠ n : ℕ in atTop, -Real.log (S.collisionProbability n) / (n : ℝ) = Real.log 2 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [fairBernoulliSystem_collisionProbability ha hab hc n, Real.log_pow,
      one_div, Real.log_inv]
    field_simp [hnR]
  have ht : Tendsto (fun n : ℕ => -Real.log (S.collisionProbability n) / (n : ℝ))
      atTop (𝓝 (Real.log 2)) :=
    tendsto_const_nhds.congr' (hconst.mono fun _ h => h.symm)
  exact tendsto_nhds_unique S.tendsto_collisionEntropy_div ht

/-- For `r = a / b > 1 / 2`, we have `χ = log (b / a) < log 2 = h₂`. -/
theorem fairBernoulliSystem_chi_lt_h₂ {a b : ℕ} (ha : 1 < a) (hab : a < b)
    (hc : a.Coprime b) (hgt : b < 2 * a) :
    (fairBernoulliSystem a b ha hab hc).chi < (fairBernoulliSystem a b ha hab hc).h₂ := by
  rw [fairBernoulliSystem_h₂ ha hab hc]
  unfold System.chi
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans ha)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr ((zero_lt_one.trans ha).trans hab)
  apply Real.log_lt_log (div_pos hb_pos ha_pos)
  rw [div_lt_iff₀ ha_pos]
  exact_mod_cast hgt

/-- Every reduced rational parameter `r = a / b ∈ (1/2, 1)` yields a fair
Bernoulli convolution with a square-integrable Lebesgue density. -/
theorem bernoulliConvolution_hasSquareIntegrableDensity_of_reduced
    (subspace : External.SchlickeweiSubspaceTheorem)
    (smallBall : External.ShmerkinSmallBallBound)
    (fourier : External.FiniteMeasureFourierCriterion)
    {a b : ℕ} (ha : 1 < a) (hab : a < b) (hc : a.Coprime b) (hgt : b < 2 * a) :
    HasSquareIntegrableDensity (bernoulliConvolution ((a : ℝ) / b)) := by
  rw [← fairBernoulliSystem_law ha hab hc]
  exact collisionEntropySufficiency_of_external subspace smallBall fourier
    (fairBernoulliSystem a b ha hab hc)
    (fairBernoulliSystem_chi_lt_h₂ ha hab hc hgt)

/-- Every rational parameter `r ∈ (1/2, 1)` yields a fair Bernoulli convolution
with a square-integrable Lebesgue density. -/
theorem bernoulliConvolution_hasSquareIntegrableDensity_of_rat
    (subspace : External.SchlickeweiSubspaceTheorem)
    (smallBall : External.ShmerkinSmallBallBound)
    (fourier : External.FiniteMeasureFourierCriterion)
    {r : ℚ} (hlo : (1 / 2 : ℚ) < r) (hhi : r < 1) :
    HasSquareIntegrableDensity (bernoulliConvolution (r : ℝ)) := by
  have hr_pos : (0 : ℚ) < r := lt_trans (by norm_num) hlo
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
  let a : ℕ := r.num.toNat
  let b : ℕ := r.den
  have ha_eq : (a : ℤ) = r.num := Int.toNat_of_nonneg hnum_pos.le
  have hr_eq : ((a : ℚ) / b) = r := by
    rw [← Rat.num_div_den r, ← ha_eq, Int.cast_natCast]
  have hr_eqR : ((a : ℝ) / b) = (r : ℝ) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) hr_eq
    simpa only [Rat.cast_div, Rat.cast_natCast] using this
  have hcop : a.Coprime b := by
    have hred := r.reduced
    have habs : r.num.natAbs = a := by
      dsimp [a]
      omega
    rwa [habs] at hred
  have hb_pos : 0 < b := r.den_pos
  have hab : a < b := by
    have h1 : (a : ℚ) / b < 1 := hr_eq.symm ▸ hhi
    rw [div_lt_one (Nat.cast_pos.mpr hb_pos)] at h1
    exact_mod_cast h1
  have hgt : b < 2 * a := by
    have h2 : (1 / 2 : ℚ) < (a : ℚ) / b := hr_eq.symm ▸ hlo
    have h2' : (b : ℚ) < 2 * (a : ℚ) := by
      have hbQ : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb_pos
      have := (div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 2) hbQ).mp h2
      linarith
    exact_mod_cast h2'
  have ha : 1 < a := by omega
  rw [← hr_eqR]
  exact bernoulliConvolution_hasSquareIntegrableDensity_of_reduced
    subspace smallBall fourier ha hab hcop hgt

/-- Every rational parameter `r ∈ (1/2, 1)` yields an absolutely continuous
fair Bernoulli convolution. -/
theorem bernoulliConvolution_absolutelyContinuous_of_rat
    (subspace : External.SchlickeweiSubspaceTheorem)
    (smallBall : External.ShmerkinSmallBallBound)
    (fourier : External.FiniteMeasureFourierCriterion)
    {r : ℚ} (hlo : (1 / 2 : ℚ) < r) (hhi : r < 1) :
    bernoulliConvolution (r : ℝ) ≪ volume :=
  (bernoulliConvolution_hasSquareIntegrableDensity_of_rat
    subspace smallBall fourier hlo hhi).absolutelyContinuous

/-- The fair Bernoulli convolution at `r = 2/3` has a square-integrable Lebesgue density. -/
theorem bernoulli_two_thirds_L2
    (subspace : External.SchlickeweiSubspaceTheorem)
    (smallBall : External.ShmerkinSmallBallBound)
    (fourier : External.FiniteMeasureFourierCriterion) :
    HasSquareIntegrableDensity bernoulliTwoThirds := by
  unfold bernoulliTwoThirds
  have hcast : ((2 / 3 : ℚ) : ℝ) = (2 / 3 : ℝ) := by norm_num
  rw [← hcast]
  exact bernoulliConvolution_hasSquareIntegrableDensity_of_rat
    subspace smallBall fourier (r := 2 / 3) (by norm_num) (by norm_num)

/-- The fair Bernoulli convolution at `r = 2/3` is absolutely continuous with
respect to Lebesgue measure. -/
theorem bernoulli_two_thirds_absolutelyContinuous
    (subspace : External.SchlickeweiSubspaceTheorem)
    (smallBall : External.ShmerkinSmallBallBound)
    (fourier : External.FiniteMeasureFourierCriterion) :
    bernoulliTwoThirds ≪ volume :=
  (bernoulli_two_thirds_L2 subspace smallBall fourier).absolutelyContinuous

end
end RationalSelfSimilarMeasures
