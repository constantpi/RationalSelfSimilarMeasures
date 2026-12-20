import RationalSelfSimilarMeasures.DyadicPhase
import RationalSelfSimilarMeasures.OrbitWindowEntropy
import RationalSelfSimilarMeasures.OrbitBoundaryAverage
import RationalSelfSimilarMeasures.PotentialSummation

/-! The global entropy estimate and the one-potential conclusion of §7. -/

open Finset
open scoped Classical

namespace RationalSelfSimilarMeasures.RoundedOrbit

open FiniteInformation

noncomputable section

private theorem floor_entropy_le_of_increments {Ω : Type*} {a b : ℕ} (ha : 0 < a)
    {α : ℝ} (hα : 1 / 3 ≤ α ∧ α ≤ 2 / 3) (n : ℕ)
    (F : Finset Ω) (p x : Ω → ℝ) (hp : ∀ w ∈ F, 0 ≤ p w) (hp₁ : ∑ w ∈ F, p w = 1)
    (hx : ∀ w ∈ F, x w ∈ Set.Icc 1 ((b : ℝ) / a)) :
    let β := (b : ℝ) / a
    let y (w : Ω) := rounded β α (x w)
    entropy F p (fun w => ⌊β ^ n * x w⌋) ≤
      (∑ j ∈ range n, orbitEntropyIncrement a b F p y j) +
        Real.log ((Finset.Icc (0 : ℤ) ⌊β + 1⌋).card : ℝ) + Real.log 2 := by
  dsimp only
  let β := (b : ℝ) / a
  let y (w : Ω) := rounded β α (x w)
  let e (w : Ω) := error a b (y w)
  let g (w : Ω) := y w 0
  let d (w : Ω) := ⌊β ^ n * x w⌋ - y w n
  let f (w : Ω) := (g w, fun j : Fin n => e w j)
  have hdet (w : Ω) (_ : w ∈ F) (v : Ω) (_ : v ∈ F)
      (h : (f w, d w) = (f v, d v)) : ⌊β ^ n * x w⌋ = ⌊β ^ n * x v⌋ := by
    have h₁ := (Prod.mk.inj h).1
    have h₂ := (Prod.mk.inj h).2
    have hy : y w n = y v n := intOrbit_eq_of_errors (b := b) ha (congrArg Prod.fst h₁)
      (fun j hj => congrFun (congrArg Prod.snd h₁) ⟨j, hj⟩) n le_rfl
    change ⌊β ^ n * x w⌋ - y w n = ⌊β ^ n * x v⌋ - y v n at h₂
    omega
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
  have he := (entropy_le_of_determines F p _ (fun w => (f w, d w)) hp hdet).trans
    (entropy_joint_le F p d f hp)
  have hG := entropy_le_log_card F p g _ hg hp
  have hD := entropy_le_log_card F p d _ hd hp
  have hDC : ({-1, 0} : Finset ℤ).card = 2 := by decide
  rw [hp₁, one_mul] at hG hD
  rw [hDC, Nat.cast_ofNat] at hD
  have hf := entropy_joint F p (fun w (j : Fin n) => e w j) g hp
  rw [condEntropy_prefix F p e g hp n] at hf
  change entropy F p f = entropy F p g + ∑ j ∈ range n, orbitEntropyIncrement a b F p y j at hf
  change entropy F p (fun w => ⌊β ^ n * x w⌋) ≤
    (∑ j ∈ range n, orbitEntropyIncrement a b F p y j) + Real.log ((Finset.Icc (0 : ℤ) ⌊β + 1⌋).card : ℝ) + Real.log 2
  linarith only [he, hG, hD, hf]

private theorem rounded_residual_rebase (β α x : ℝ) (l j : ℕ) :
    residual β α (β ^ l * x) j = residual β α x (l + j) := by
  have h : β ^ j * (β ^ l * x) = β ^ (l + j) * x := by rw [pow_add]; ring
  simp only [residual, rounded, h]

/-- Equation (20) for every finite weighted law on `[1, β]`. -/
theorem floor_entropy_le_of_growth (subspace : External.SchlickeweiSubspaceTheorem)
    {a b : ℕ} (ha : 1 < a) (hab : a < b) (hc : a.Coprime b)
    {G : ℝ → ℝ} (hG : Potential G) (growth : SinglePotentialGrowth ((b : ℝ) / a) G)
    {σ : ℝ} (hσ : 0 < σ) :
    let β := (b : ℝ) / a
    ∃ C : ℝ, ∀ (n : ℕ) {Ω : Type} (F : Finset Ω) (p x : Ω → ℝ),
      (∀ w ∈ F, x w ∈ Set.Icc 1 β) →
      (∀ w ∈ F, 0 ≤ p w) → (∑ w ∈ F, p w = 1) →
      entropy F p (fun w => ⌊β ^ n * x w⌋) ≤
        (1 + σ) * (∑ w ∈ F, p w * potentialSum β G n (x w)) +
          C * Real.log ((n : ℝ) + 2) := by
  dsimp only
  let ha₀ : 0 < a := zero_lt_one.trans ha
  let β := (b : ℝ) / a
  let L := Real.log 2
  have hL : 0 < L := Real.log_pos (by norm_num)
  let s := min σ 1 / 8
  have hs : 0 < s := div_pos (lt_min hσ zero_lt_one) (by norm_num)
  have hs₀ : s ≤ 1 / 8 := by unfold s; exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hsσ : s ≤ σ / 8 := by unfold s; exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hs₁ : 0 < 1 - s := by linarith
  let τ := min (1 / 8) (s * L / 4)
  have hτ : 0 < τ := lt_min (by norm_num) (by positivity)
  have hτ' : τ < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have hθ : Real.logb 2 (1 + 2 * τ) + s / 2 ≤ s := by
    unfold Real.logb
    have hh := Real.log_le_sub_one_of_pos (show 0 < 1 + 2 * τ by positivity)
    have ht : τ ≤ s * L / 4 := min_le_right _ _
    have hi : Real.log (1 + 2 * τ) / L ≤ s / 2 := by
      rw [div_le_iff₀ hL]
      linarith
    linarith
  obtain ⟨Ck, hCk, hk⟩ := eventCount_le_cost_add_one (b := b) ha₀ hG
  obtain ⟨Cb, hCb, hb⟩ := exists_rounding_with_boundaryCount_le (β := β) hG
  let ε := s / Ck
  have hε : 0 < ε := div_pos hs hCk
  obtain ⟨ν₀, hν₀, hw⟩ := window_error_entropy_le subspace ha hab hc hG growth hε hτ
    (hτ'.le.trans (by norm_num))
  let ν := max 4 (max ν₀ (2 * Cb / s))
  have hν : ν₀ ≤ ν := (le_max_left _ _).trans (le_max_right _ _)
  have hν₄ : 4 ≤ ν := le_max_left _ _
  have hν₀' : 0 < ν := by linarith
  let η := (ν ^ 2)⁻¹
  have hη : 0 < η := by positivity
  have hη' : η ≤ 1 / 12 := by
    dsimp only [η]
    rw [inv_eq_one_div, div_le_div_iff_of_pos_left one_pos (by positivity) (by norm_num)]
    nlinarith
  have hBoundaryCoeff : ν * 2 * Cb * η ≤ s := by
    have hh : 2 * Cb / s ≤ ν := (le_max_right _ _).trans (le_max_right _ _)
    have hh' := (div_le_iff₀ hs).mp hh
    dsimp only [η]
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity : 0 < ν ^ 2)]
    nlinarith only [mul_le_mul_of_nonneg_right hh' hν₀'.le]
  obtain ⟨A, hA, hWin⟩ := hw ν hν
  let B := Real.log ((Finset.Icc (0 : ℤ) ⌊β + 1⌋).card : ℝ) + L
  let C := ((A + ε) * (3 / L) + (ε + s) / L) / (1 - s) + max B 0 / L
  refine ⟨C, fun n {Ω} F p x hx hp hp₁ => ?_⟩
  let E := ∑ w ∈ F, p w * potentialSum β G n (x w)
  have hE : 0 ≤ E := sum_nonneg fun w hw => mul_nonneg (hp w hw) (sum_nonneg fun _ _ => hG.nonneg _)
  obtain ⟨α, hα, hbc⟩ := hb F p x n hη hη' hp hp₁
  let y (w : Ω) := rounded β α (x w)
  let f := orbitEntropyIncrement a b F p y
  let H := ∑ j ∈ range n, f j
  let T := ∑ w ∈ F, p w * (boundaryCount β α η (x w) n : ℝ)
  let k := ∑ w ∈ F, p w * (eventCount a b (y w) 0 n : ℝ)
  have hf (j : ℕ) (_ : j ∈ range n) : 0 ≤ f j := condEntropy_nonneg _ _ _ _ hp
  have hH : 0 ≤ H := sum_nonneg hf
  obtain ⟨u, hu, htail⟩ := exists_dyadicPhase_tail_sum_le n f hf hτ hτ' (δ := s / 2) (by positivity)
  let lab (j : ℕ) := dyadicPhaseLabel u (n - j)
  let J := (range n).image lab
  let l := dyadicWindowStart n u
  let m := dyadicWindowLength n u
  let x' (t : ℤ) (w : Ω) := β ^ l t * x w
  have hpots : (∑ t ∈ J, ∑ w ∈ F, p w * potentialSum β G (m t) (x' t w)) = E := by
    rw [sum_comm]
    apply sum_congr rfl
    intro w _
    rw [← mul_sum]
    simp only [potentialSum, x', ← mul_assoc, ← pow_add, Nat.add_comm _ (l _)]
    exact congrArg (p w * ·) (sum_dyadic_windows n u (fun j => G (β ^ j * x w)))
  have hcount : (∑ t ∈ J, ∑ w ∈ F, p w * (eventCount a b (y w) (l t) (m t) : ℝ)) = k := by
    rw [sum_comm]
    apply sum_congr rfl
    intro w _
    rw [← mul_sum]
    simp only [eventCount, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Nat.zero_add]
    exact congrArg (p w * ·) (sum_dyadic_windows n u (fun j => if error a b (y w) j ≠ 0 then 1 else 0))
  have hbcs : (∑ t ∈ J, ∑ w ∈ F, p w * (boundaryCount β α η (x' t w) (m t) : ℝ)) ≤ 2 * T := by
    rw [sum_comm, show 2 * T = ∑ w ∈ F, p w * (2 * ↑(boundaryCount β α η (x w) n)) by
      dsimp only [T]
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring]
    refine sum_le_sum fun w hω => ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (hp w hω)
    simp only [boundaryCount, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, x',
      rounded_residual_rebase]
    exact sum_dyadic_closed_windows_le n u
      (fun j => if nearBoundary α η (residual β α (x w) j) then 1 else 0)
      (fun j _ => by split <;> norm_num)
  have hpt (t : ℤ) : (∑ j ∈ range (m t), f (l t + j)) ≤
      (∑ w ∈ F, p w * potentialSum β G (m t) (x' t w)) +
        ε * ((∑ w ∈ F, p w * (eventCount a b (y w) (l t) (m t) : ℝ)) + 1) +
        ν * (∑ w ∈ F, p w * (boundaryCount β α η (x' t w) (m t) : ℝ)) + A +
        ∑ j ∈ Finset.Ico (m t - ⌊τ * (m t : ℝ)⌋₊) (m t), f (l t + j) :=
    hWin (l t) (m t) F p x hα hp hp₁
  have hSum := sum_le_sum (s := J) fun t _ => hpt t
  have hh : (∑ t ∈ J, ∑ j ∈ range (m t), f (l t + j)) = H :=
    sum_dyadic_windows n u f
  have ht (t : ℤ) : (∑ j ∈ Finset.Ico (m t - ⌊τ * (m t : ℝ)⌋₊) (m t), f (l t + j)) =
      ∑ j ∈ Finset.Ico (l t + (m t - ⌊τ * (m t : ℝ)⌋₊)) (l t + m t), f j :=
    sum_window_translate f (l t)
  rw [hh] at hSum
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_add, mul_one] at hSum
  simp_rw [ht] at hSum
  rw [hpots, hcount] at hSum
  have htail' := htail.trans (mul_le_mul_of_nonneg_right hθ hH)
  have hk' : k ≤ Ck * E + 1 := by
    calc
      _ ≤ ∑ w ∈ F, p w * (Ck * potentialSum β G n (x w) + 1) := by
        refine sum_le_sum fun w hw => mul_le_mul_of_nonneg_left ?_ (hp w hw)
        rw [potentialSum_eq_orbitCost]
        exact hk α (x w) hα n
      _ = _ := by simp only [E, mul_add, mul_one, sum_add_distrib, mul_left_comm (p _), ← mul_sum, hp₁]
  have hk'' := mul_le_mul_of_nonneg_left hk' hε.le
  have hkcoef : ε * Ck = s := by dsimp [ε]; field_simp
  have hk'' : ε * k ≤ s * E + ε := by
    rw [mul_add, mul_one, ← mul_assoc, hkcoef] at hk''
    exact hk''
  have hb' := mul_le_mul_of_nonneg_left hbcs hν₀'.le
  have hb'' := mul_le_mul_of_nonneg_left hbc (show 0 ≤ ν * 2 by positivity)
  have hbCoef := mul_le_mul_of_nonneg_right hBoundaryCoeff (show 0 ≤ E + 1 by positivity)
  have hb''' : ν * T * 2 ≤ s * (E + 1) := by linarith only [hb'', hbCoef]
  have hlog : L ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hJ : (J.card : ℝ) ≤ (3 / L) * Real.log ((n : ℝ) + 2) := by
    have h := card_dyadicPhaseLabels_le n hu
    have hh := Real.log_le_log (x := (n : ℝ) + 1) (y := (n : ℝ) + 2) (by positivity) (by linarith)
    have h' := div_le_div_of_nonneg_right hh hL.le
    have h'' : (1 : ℝ) ≤ Real.log ((n : ℝ) + 2) / L := (le_div_iff₀ hL).mpr (by simpa using hlog)
    change (J.card : ℝ) ≤ _ at h
    change (J.card : ℝ) ≤ Real.log ((n : ℝ) + 1) / L + 2 at h
    rw [show (3 / L) * Real.log ((n : ℝ) + 2) = 3 * (Real.log ((n : ℝ) + 2) / L) by ring]
    linarith only [h, h', h'']
  have hJ' := mul_le_mul_of_nonneg_left hJ (add_nonneg hA hε.le)
  have hOne : (1 : ℝ) ≤ Real.log ((n : ℝ) + 2) / L := (le_div_iff₀ hL).mpr (by simpa using hlog)
  have hadd := mul_le_mul_of_nonneg_left hOne (add_nonneg hε.le hs.le)
  let C₀ := (A + ε) * (3 / L) + (ε + s) / L
  have hMain : (1 - s) * H ≤ (1 + 2 * s) * E + C₀ * Real.log ((n : ℝ) + 2) := by
    unfold C₀
    change (∑ t ∈ J, ∑ j ∈ Finset.Ico (l t + (m t - ⌊τ * (m t : ℝ)⌋₊)) (l t + m t), f j) ≤ s * H at htail'
    simp only [div_eq_mul_inv] at hJ' hadd ⊢
    linarith only [hSum, htail', hk'', hb', hb''', hJ', hadd]
  have hcoef : 1 + 2 * s ≤ (1 - s) * (1 + σ) := by
    by_cases h : σ ≤ 1
    · have hh := mul_le_mul_of_nonneg_right hsσ (show 0 ≤ 3 + σ by positivity)
      nlinarith only [hh, h, mul_nonneg hσ.le (sub_nonneg.mpr h)]
    · have hh := mul_le_mul_of_nonneg_right hs₀ (show 0 ≤ 3 + σ by positivity)
      linarith only [hh, le_of_not_ge h]
  have hHbound : H ≤ (1 + σ) * E + C₀ / (1 - s) * Real.log ((n : ℝ) + 2) := by
    apply le_of_mul_le_mul_left _ hs₁
    have hh := mul_le_mul_of_nonneg_right hcoef hE
    rw [mul_add, ← mul_assoc]
    rw [show (1 - s) * (C₀ / (1 - s) * Real.log ((n : ℝ) + 2)) =
      C₀ * Real.log ((n : ℝ) + 2) by rw [← mul_assoc, mul_div_cancel₀ _ hs₁.ne']]
    linarith only [hMain, hh]
  have hflo := floor_entropy_le_of_increments ha₀ hα n F p x hp hp₁ hx
  change entropy F p (fun w => ⌊β ^ n * x w⌋) ≤ H + _ + _ at hflo
  have hbB := mul_le_mul_of_nonneg_left hOne (le_max_right B 0)
  change entropy F p (fun w => ⌊β ^ n * x w⌋) ≤ (1 + σ) * E +
    (C₀ / (1 - s) + max B 0 / L) * Real.log ((n : ℝ) + 2)
  rw [add_assoc] at hflo
  change entropy F p (fun w => ⌊β ^ n * x w⌋) ≤ H + B at hflo
  simp only [div_eq_mul_inv] at hbB hHbound ⊢
  linarith only [hflo, hHbound, hbB, le_max_left B 0]

end
end RationalSelfSimilarMeasures.RoundedOrbit

namespace RationalSelfSimilarMeasures

/-- The implication (P) ⇒ (S) of §7. The only external mathematical
input is the explicitly stated Schlickewei subspace theorem. -/
theorem singlePotentialClaim_of_subspace
    (subspace : External.SchlickeweiSubspaceTheorem) : SinglePotentialClaim := by
  intro S G hG growth
  let β := (S.b : ℝ) / S.a
  have ha₀ : (0 : ℝ) < S.a := by exact_mod_cast (zero_lt_one.trans S.one_lt_a)
  have ha₁ : (1 : ℝ) < S.a := by exact_mod_cast S.one_lt_a
  have hloga : 0 < Real.log (S.a : ℝ) := Real.log_pos ha₁
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (Real.log β / Real.log (S.a : ℝ)))
  have hN₀ : 0 < N := by
    have hN' : (1 : ℝ) < N := (le_max_left _ _).trans_lt hN
    exact_mod_cast (zero_lt_one.trans hN')
  have hA : Real.log β < (((N + 1) - 1 : ℕ) : ℝ) * Real.log (S.a : ℝ) := by
    rw [Nat.add_sub_cancel]
    exact (div_lt_iff₀ hloga).mp ((le_max_right _ _).trans_lt hN)
  apply singlePotentialSummability_of_eventCount_and_cell_entropy S hG (A := N + 1)
    (Nat.succ_lt_succ hN₀)
  · intro q
    obtain ⟨L, hL⟩ := RoundedOrbit.proportional_eventCount_unbounded subspace
      S.one_lt_a S.a_lt_b S.coprime hA q
    refine ⟨L, fun l hl x hx => hL l hl (1 / 2) x (by norm_num) ?_⟩
    have hb : β ≤ S.b := by
      unfold β
      exact div_le_self (Nat.cast_nonneg _) ha₁.le
    rw [abs_of_nonneg (zero_le_one.trans hx.1)]
    exact ⟨(by norm_num : (1 : ℝ) / 3 ≤ 1).trans hx.1, hx.2.trans (by linarith [Nat.cast_nonneg (α := ℝ) S.b])⟩
  · intro σ hσ
    obtain ⟨C, hC⟩ := RoundedOrbit.floor_entropy_le_of_growth subspace
      S.one_lt_a S.a_lt_b S.coprime hG growth hσ
    refine ⟨C, fun n I x p hx hp hp₁ => ?_⟩
    let f (i : ℤ) := ⌊β ^ n * x i⌋
    have hf (i : ℤ) (hi : i ∈ I) : f i = i := (hx i hi).2
    have hfI (i : ℤ) (hi : i ∈ I) : f i ∈ I := by rwa [hf i hi]
    have hpos (i : ℤ) (hi : i ∈ I) : 0 ≤ p i := (hp i hi).le
    have hinj : Set.InjOn f (↑I : Set ℤ) := fun i hi j hj he => by rwa [hf i hi, hf j hj] at he
    have he : FiniteInformation.entropy I p f = -(∑ i ∈ I, p i * Real.log (p i)) := by
      rw [FiniteInformation.entropy_eq_alphabet I p f I hfI]
      have h := @massEntropy_injective_image ℤ ℤ (FiniteInformation.classicalEq ℤ)
        I I f p hfI hinj hpos
      change massEntropy I (FiniteInformation.outputMass I p f) = massEntropy I p at h
      rw [h, massEntropy_eq_sub I p hpos, hp₁]
      simp only [Real.negMulLog, Real.log_one, mul_zero, sub_zero, ← Finset.sum_neg_distrib, neg_mul]
    have hh := hC n I p x (fun i hi => (hx i hi).1) hpos hp₁
    change FiniteInformation.entropy I p f ≤ _ at hh
    rw [he] at hh
    simpa only [RoundedOrbit.potentialSum_eq_orbitCost] using hh

end RationalSelfSimilarMeasures
