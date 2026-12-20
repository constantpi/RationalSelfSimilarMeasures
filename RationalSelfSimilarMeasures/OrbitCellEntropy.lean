import RationalSelfSimilarMeasures.OrbitPotential
import RationalSelfSimilarMeasures.FiniteInformation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Equation (16): entropy of a rounded orbit under the hypothesis (P). -/

open Finset MeasureTheory Set
open scoped NNReal Classical

namespace RationalSelfSimilarMeasures.RoundedOrbit

noncomputable section

/-- Sum of the potential over the first `m` times. -/
def potentialSum (β : ℝ) (G : ℝ → ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range m, G (β ^ j * x)

theorem potentialSum_eq_orbitCost (β : ℝ) (G : ℝ → ℝ) (m : ℕ) (x : ℝ) :
    potentialSum β G m x = orbitCost β (fun _ => G) (fun _ : Fin m => false) x :=
  (Fin.sum_univ_eq_sum_range (fun j => G (β ^ j * x)) m).symm

theorem continuous_potentialSum {G : ℝ → ℝ} (h : Continuous G) (β : ℝ) (m : ℕ) :
    Continuous (potentialSum β G m) :=
  continuous_finsetSum _ fun _ _ => h.comp (continuous_const.mul continuous_id)

private theorem potentialSum_oscillation {β : ℝ} (hβ : 1 < β)
    {G : ℝ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L G) (m : ℕ)
    {x y : ℝ} (hxy : |x - y| ≤ (β ^ m)⁻¹) :
    |potentialSum β G m x - potentialSum β G m y| ≤ (L : ℝ) / (β - 1) := by
  have hb : 0 < β := zero_lt_one.trans hβ
  have hgeom (n : ℕ) : (∑ j ∈ range n, β ^ j) * (β - 1) = β ^ n - 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, add_mul, ih, pow_succ]
      ring
  have hpoint (j : ℕ) : |G (β ^ j * x) - G (β ^ j * y)| ≤ (L : ℝ) * ((β ^ m)⁻¹ * β ^ j) := by
    have hl := hL.dist_le_mul (β ^ j * x) (β ^ j * y)
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hb.le _)] at hl
    exact hl.trans (by
      rw [mul_comm ((β ^ m)⁻¹)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hxy (pow_nonneg hb.le _)) L.coe_nonneg)
  unfold potentialSum
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (s := range m) fun j _ => hpoint j).trans ?_)
  simp only [← mul_sum]
  have hm := pow_pos hb m
  rw [le_div_iff₀ (sub_pos.mpr hβ), mul_assoc, mul_assoc, hgeom m, inv_mul_eq_div]
  apply mul_le_of_le_one_right L.coe_nonneg
  exact (div_le_one hm).mpr (by linarith)

private theorem rounded_word_entropy_in_cell {Ω : Type*} (I : Finset Ω) (p : Ω → ℝ)
    (hp : ∀ ω ∈ I, 0 ≤ p ω) {β α v : ℝ} (hβ : 1 < β) (m : ℕ) (x : Ω → ℝ)
    (hx : ∀ ω ∈ I, v ≤ x ω ∧ x ω < v + (β ^ m)⁻¹) :
    FiniteInformation.entropy I p (fun ω (j : Fin (m + 1)) => rounded β α (x ω) j) ≤
      (∑ ω ∈ I, p ω) * Real.log ((m : ℝ) + 2) := by
  let y (ω : Ω) (j : Fin (m + 1)) := rounded β α (x ω) j
  let code (ω : Ω) := ∑ j : Fin (m + 1), (y ω j - rounded β α v j)
  have hb := zero_lt_one.trans hβ
  have hdiff (ω : Ω) (hω : ω ∈ I) (j : Fin (m + 1)) :
      0 ≤ y ω j - rounded β α v j ∧ y ω j - rounded β α v j ≤ 1 := by
    let t := β ^ j.val
    have ht : 0 < t := pow_pos hb _
    have ht' : t ≤ β ^ m := pow_le_pow_right₀ hβ.le (Nat.le_of_lt_succ j.isLt)
    have h₁ : t * v + α ≤ t * x ω + α := by linarith [mul_le_mul_of_nonneg_left (hx ω hω).1 ht.le]
    have h₂ : t * x ω + α < t * v + α + 1 := by
      have hi := mul_lt_mul_of_pos_left (hx ω hω).2 ht
      have hunit : t * (β ^ m)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one (pow_pos hb _)]; exact ht'
      linarith only [hi, mul_add t v ((β ^ m)⁻¹), hunit]
    change 0 ≤ ⌊t * x ω + α⌋ - ⌊t * v + α⌋ ∧
      ⌊t * x ω + α⌋ - ⌊t * v + α⌋ ≤ 1
    have hh := Int.floor_mono h₂.le
    rw [Int.floor_add_one] at hh
    exact ⟨sub_nonneg.mpr (Int.floor_mono h₁), by omega⟩
  have hcode (ω : Ω) (hω : ω ∈ I) : code ω ∈ Finset.Icc (0 : ℤ) (m + 1 : ℕ) := by
    apply Finset.mem_Icc.mpr
    refine ⟨sum_nonneg (fun j _ => (hdiff ω hω j).1), ?_⟩
    calc
      code ω ≤ ∑ _j : Fin (m + 1), (1 : ℤ) := sum_le_sum (fun j _ => (hdiff ω hω j).2)
      _ = (m + 1 : ℕ) := by simp
  have hinj (ω : Ω) (hω : ω ∈ I) (ω' : Ω) (hω' : ω' ∈ I) (heq : code ω = code ω') :
      y ω = y ω' := by
    have h (w w' : Ω) (hxx : x w ≤ x w') (hcode : code w = code w') : y w = y w' := by
      have hmono (j : Fin (m + 1)) : y w j ≤ y w' j :=
        Int.floor_mono (add_le_add_left
          (mul_le_mul_of_nonneg_left hxx (pow_nonneg hb.le _)) α)
      have hs : (∑ j, (y w' j - y w j)) = 0 := by
        unfold code at hcode
        simp only [sum_sub_distrib] at *
        omega
      funext j
      have hh := (sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (hmono j))).mp hs j (mem_univ j)
      omega
    rcases le_total (x ω) (x ω') with hle | hle
    · exact h ω ω' hle heq
    · exact (h ω' ω hle heq.symm).symm
  have hc : (Finset.Icc (0 : ℤ) (m + 1 : ℕ)).card = m + 2 := by
    rw [Int.card_Icc]
    simp only [sub_zero, ← Int.natCast_one, ← Int.natCast_add, Int.toNat_natCast]
  exact (FiniteInformation.entropy_le_of_determines I p y code hp hinj).trans
    (by
      have h := FiniteInformation.entropy_le_log_card I p code (Finset.Icc (0 : ℤ) (m + 1 : ℕ)) hcode hp
      rw [hc] at h
      exact_mod_cast h)

/-- Equation (16) with an explicit subexponential-rate parameter. The
enclosing interval may start anywhere on the real line. -/
theorem rounded_orbit_entropy_le_of_growth {β : ℝ} (hβ : 1 < β)
    {G : ℝ → ℝ} (hG : Potential G) (growth : SinglePotentialGrowth β G)
    {L : ℝ≥0} (hL : LipschitzWith L G) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (M : ℕ) (v α : ℝ)
      {Ω : Type} (I : Finset Ω) (p x : Ω → ℝ),
      (∀ ω ∈ I, 0 ≤ p ω) → (∑ ω ∈ I, p ω = 1) →
      (∀ ω ∈ I, v ≤ x ω ∧ x ω ≤ v + M) →
      FiniteInformation.entropy I p (fun ω (j : Fin (m + 1)) => rounded β α (x ω) j) ≤
        (∑ ω ∈ I, p ω * potentialSum β G m (x ω)) +
          (L : ℝ) / (β - 1) + δ * m + Real.log ((M : ℝ) + 2) + Real.log ((m : ℝ) + 2) := by
  obtain ⟨m₀, hg⟩ := growth δ hδ
  refine ⟨m₀, fun m hm M v α Ω I p x hp hp₁ hx => ?_⟩
  let R := β ^ m
  have hR : 0 < R := pow_pos (zero_lt_one.trans hβ) _
  have hR₁ : 1 ≤ R := one_le_pow₀ hβ.le
  let F := potentialSum β G m
  let f (t : ℝ) := Real.exp (-F t)
  have hcont : Continuous f := Real.continuous_exp.comp (continuous_potentialSum hG.smooth.continuous β m).neg
  have hpos (t : ℝ) : 0 < f t := Real.exp_pos _
  let k₀ := ⌊R * v⌋
  let k₁ := ⌊R * (v + M)⌋
  have hk : k₀ ≤ k₁ := Int.floor_mono (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg M)) hR.le)
  let N := (k₁ - k₀).toNat + 1
  let lo (i : ℕ) : ℝ := ((k₀ : ℝ) + i) / R
  let J := range N
  let cell (ω : Ω) := (⌊R * x ω⌋ - k₀).toNat
  let w (i : ℕ) := R * (∫ t in lo i..lo (i + 1), f t)
  let Z := ∑ i ∈ J, w i
  let y (ω : Ω) (j : Fin (m + 1)) := rounded β α (x ω) j
  let V : ℝ := (L : ℝ) / (β - 1)
  have hcellK (ω : Ω) (hω : ω ∈ I) : (cell ω : ℤ) = ⌊R * x ω⌋ - k₀ := by
    apply Int.toNat_of_nonneg
    exact sub_nonneg.mpr (Int.floor_mono (mul_le_mul_of_nonneg_left (hx ω hω).1 hR.le))
  have hcell (ω : Ω) (hω : ω ∈ I) : cell ω ∈ J := by
    apply mem_range.mpr (Nat.lt_succ_of_le ?_)
    exact Int.toNat_le_toNat (sub_le_sub_right (Int.floor_mono
      (mul_le_mul_of_nonneg_left (hx ω hω).2 hR.le)) _)
  have hspan (ω : Ω) (hω : ω ∈ I) :
      lo (cell ω) ≤ x ω ∧ x ω < lo (cell ω) + R⁻¹ := by
    have he : ((cell ω : ℕ) : ℝ) = (⌊R * x ω⌋ : ℝ) - k₀ := by
      exact_mod_cast hcellK ω hω
    dsimp [lo]
    rw [he, add_sub_cancel, div_le_iff₀ hR, mul_comm (x ω)]
    exact ⟨Int.floor_le _, by
      rw [← one_div, ← add_div, lt_div_iff₀ hR, mul_comm (x ω)]
      exact Int.lt_floor_add_one _⟩
  have hwidth (i : ℕ) : lo (i + 1) = lo i + R⁻¹ := by
    simp only [lo, Nat.cast_add, Nat.cast_one, ← one_div, ← add_div]
    ring
  have hloadj (i : ℕ) : lo i < lo (i + 1) := by rw [hwidth]; exact lt_add_of_pos_right _ (inv_pos.mpr hR)
  have hw (i : ℕ) : 0 < w i := by
    exact mul_pos hR (intervalIntegral.intervalIntegral_pos_of_pos (hcont.intervalIntegrable _ _) hpos (hloadj i))
  have hJ : J.Nonempty := ⟨0, mem_range.mpr (Nat.succ_pos _)⟩
  have hZ : 0 < Z := sum_pos (fun i _ => hw i) hJ
  have hpoint (ω : Ω) (hω : ω ∈ I) : Real.exp (-F (x ω) - V) ≤ w (cell ω) := by
    obtain ⟨hl, hr⟩ := hspan ω hω
    have hlower (t : ℝ) (ht : t ∈ Set.Icc (lo (cell ω)) (lo (cell ω + 1))) :
        Real.exp (-F (x ω) - V) ≤ f t := by
      apply Real.exp_le_exp.mpr
      have ht' := ht.2
      rw [hwidth] at ht'
      have hd : |t - x ω| ≤ R⁻¹ := abs_le.mpr ⟨by linarith [ht.1], by linarith⟩
      have hh := potentialSum_oscillation hβ hL m hd
      linarith only [(abs_le.mp hh).2]
    have hi := intervalIntegral.integral_mono_on (μ := volume) (hloadj (cell ω)).le
      (continuous_const.intervalIntegrable _ _) (hcont.intervalIntegrable _ _) hlower
    rw [intervalIntegral.integral_const, hwidth, add_sub_cancel_left, smul_eq_mul] at hi
    have h := mul_le_mul_of_nonneg_left hi hR.le
    rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul] at h
    simpa only [w, hwidth] using h
  have hsum : Z ≤ ((M : ℝ) + 2) * Real.exp (δ * m) := by
    have hZeq : Z = R * (∫ t in lo 0..lo N, f t) := by
      unfold Z J w
      rw [← mul_sum, intervalIntegral.sum_integral_adjacent_intervals
        (fun _ _ => hcont.intervalIntegrable _ _)]
    have hN : (N : ℝ) = (k₁ : ℝ) - k₀ + 1 := by
      have h := Int.toNat_of_nonneg (sub_nonneg.mpr hk)
      simp only [N, Nat.cast_add, Nat.cast_one]
      exact congrArg (· + 1) (by exact_mod_cast h)
    have hend : lo N ≤ lo 0 + ((M : ℝ) + 2) := by
      simp only [lo, Nat.cast_zero, add_zero, hN]
      have hkl := Int.lt_floor_add_one (R * v)
      have hkh := Int.floor_le (R * (v + M))
      rw [div_le_iff₀ hR, add_mul, div_mul_cancel₀ _ hR.ne']
      nlinarith only [hkl, hkh, hR₁]
    have hlow : lo 0 ≤ lo N := by dsimp [lo]; gcongr; positivity
    have hi := intervalIntegral.integral_mono_interval (μ := volume) le_rfl hlow hend
      (ae_of_all _ fun t => (hpos t).le) (hcont.intervalIntegrable _ _)
    let u (j : ℕ) := lo 0 + j
    have htel : (∑ j ∈ range (M + 2), ∫ t in u j..u (j + 1), f t) =
        ∫ t in lo 0..lo 0 + ((M : ℝ) + 2), f t := by
      simpa only [u, Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_ofNat] using
        (intervalIntegral.sum_integral_adjacent_intervals (a := u) (n := M + 2)
          (f := f) (fun _ _ => hcont.intervalIntegrable _ _))
    rw [hZeq]
    refine (mul_le_mul_of_nonneg_left hi hR.le).trans ?_
    rw [← htel, mul_sum]
    calc
      _ ≤ ∑ _j ∈ range (M + 2), Real.exp (δ * m) := by
        apply sum_le_sum
        intro j hj
        have hh : ∫ t in u j..u (j + 1), f t ≤ ∫ t in u j - 2..u j + 2, f t :=
          intervalIntegral.integral_mono_interval (by linarith)
            (by dsimp [u]; push_cast; linarith) (by dsimp [u]; push_cast; linarith)
            (ae_of_all _ fun t => (hpos t).le) (hcont.intervalIntegrable _ _)
        exact (mul_le_mul_of_nonneg_left hh hR.le).trans (by
          simpa only [R, f, F, potentialSum_eq_orbitCost] using hg m hm (u j))
      _ = _ := by simp [nsmul_eq_mul]
  have hlogZ : Real.log Z ≤ Real.log ((M : ℝ) + 2) + δ * m := by
    have hh := Real.log_le_log hZ hsum
    rwa [Real.log_mul (by positivity : (M : ℝ) + 2 ≠ 0) (Real.exp_pos _).ne', Real.log_exp] at hh
  have hEnt := FiniteInformation.entropy_le_gibbs_weight I p cell J w hcell hp
    (fun i _ => hw i) hJ
  rw [hp₁, one_mul] at hEnt
  have hEnt' : FiniteInformation.entropy I p cell ≤
      (∑ ω ∈ I, p ω * F (x ω)) + V + δ * m + Real.log ((M : ℝ) + 2) := by
    have hC : (∑ ω ∈ I, p ω * (-Real.log (w (cell ω)))) ≤
        (∑ ω ∈ I, p ω * F (x ω)) + V := by
      rw [← show (∑ ω ∈ I, p ω * V) = V by rw [← sum_mul, hp₁, one_mul], ← sum_add_distrib]
      refine sum_le_sum fun ω hω => ?_
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (hp ω hω)
      have h := Real.log_le_log (Real.exp_pos _) (hpoint ω hω)
      rw [Real.log_exp] at h
      linarith only [h]
    linarith only [hEnt, hC, hlogZ]
  have hcond : FiniteInformation.condEntropy I p y cell ≤ Real.log ((m : ℝ) + 2) := by
    let _ : DecidableEq ℕ := FiniteInformation.classicalEq ℕ
    unfold FiniteInformation.condEntropy
    have h (i : ℕ) (hi : i ∈ I.image cell) :
        FiniteInformation.entropy (I.filter (fun ω => cell ω = i)) p y ≤
          (∑ ω ∈ I.filter (fun ω => cell ω = i), p ω) * Real.log ((m : ℝ) + 2) :=
      rounded_word_entropy_in_cell _ p (fun ω hω => hp ω (mem_filter.mp hω).1)
        hβ m x (fun ω hω => by
          simpa only [(mem_filter.mp hω).2, R] using hspan ω (mem_filter.mp hω).1)
    refine (sum_le_sum h).trans_eq ?_
    rw [← sum_mul, sum_fiberwise_of_maps_to (fun ω hω => mem_image_of_mem cell hω), hp₁, one_mul]
  change FiniteInformation.entropy I p y ≤ _
  have hy := FiniteInformation.entropy_le_of_determines I p y (fun ω => (cell ω, y ω))
    hp (fun _ _ _ _ h => congrArg Prod.snd h)
  rw [FiniteInformation.entropy_joint I p y cell hp] at hy
  linarith only [hy, hcond, hEnt']

end
end RationalSelfSimilarMeasures.RoundedOrbit
