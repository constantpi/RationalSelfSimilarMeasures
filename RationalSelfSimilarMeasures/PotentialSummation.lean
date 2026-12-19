import RationalSelfSimilarMeasures.OrbitCostBound
import RationalSelfSimilarMeasures.OrbitEventGrowth
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The final comparison with a convergent power series in §7.3. -/

open scoped ENNReal
open Filter MeasureTheory Set Finset

namespace RationalSelfSimilarMeasures

private noncomputable def cost (β : ℝ) (G : ℝ → ℝ) (n : ℕ) (x : ℝ) :=
  orbitCost β (fun _ => G) (fun _ : Fin n => false) x

private theorem continuous_cost {β : ℝ} {G : ℝ → ℝ} (hG : Continuous G) (n : ℕ) :
    Continuous (cost β G n) := by
  unfold cost orbitCost
  exact continuous_finsetSum _ fun j _ => hG.comp (continuous_const.mul continuous_id)

/-- The cell selection and Gibbs step of §7.3. The supplied entropy bound is
the specialization of (20) to distributions on one representative per cell. -/
theorem polynomial_bound_of_cell_entropy {β : ℝ} {G : ℝ → ℝ}
    (hβ : 1 < β) (hG : Potential G) {σ C : ℝ} (hσ : 0 < σ)
    (h20 : ∀ (n : ℕ) (I : Finset ℤ) (x : ℤ → ℝ) (p : ℤ → ℝ),
      (∀ i ∈ I, x i ∈ Set.Icc 1 β ∧ ⌊β ^ n * x i⌋ = i) →
      (∀ i ∈ I, 0 < p i) → (∑ i ∈ I, p i = 1) →
      -(∑ i ∈ I, p i * Real.log (p i)) ≤
        (1 + σ) * (∑ i ∈ I, p i * orbitCost β (fun _ => G) (fun _ : Fin n => false) (x i)) +
          C * Real.log ((n : ℝ) + 2)) (n : ℕ) :
    β ^ n * (∫ x in 1..β, Real.exp (-(1 + σ) *
      orbitCost β (fun _ => G) (fun _ : Fin n => false) x)) ≤
      Real.exp (1 + σ) * ((n : ℝ) + 2) ^ C := by
  classical
  let R := β ^ n
  have hR : 0 < R := pow_pos (zero_lt_one.trans hβ) n
  let F := cost β G n
  let cell (k : ℤ) := Set.Ioc 1 β ∩ Set.Ico ((k : ℝ) / R) (((k : ℝ) + 1) / R)
  let I := (Finset.Icc ⌊R⌋ ⌊R * β⌋).filter fun k => (cell k).Nonempty
  have hkey (k : ℤ) (x : ℝ) : x ∈ cell k ↔ x ∈ Set.Ioc 1 β ∧ ⌊R * x⌋ = k := by
    simp only [cell, mem_inter_iff, Set.mem_Ico, div_le_iff₀ hR, lt_div_iff₀ hR,
      Int.floor_eq_iff, mul_comm x R]
  have hki (x : ℝ) (hx : x ∈ Set.Ioc 1 β) : ⌊R * x⌋ ∈ I := by
    refine mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Int.floor_mono ?_, Int.floor_mono ?_⟩,
      ⟨x, (hkey _ _).mpr ⟨hx, rfl⟩⟩⟩
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left hx.1.le hR.le
    · exact mul_le_mul_of_nonneg_left hx.2 hR.le
  have hI : I.Nonempty := ⟨⌊R * β⌋, hki β ⟨hβ, le_rfl⟩⟩
  have hcover : (⋃ k ∈ I, cell k) = Set.Ioc 1 β := by
    ext x
    simp only [mem_iUnion, hkey]
    exact ⟨fun ⟨k, _, h, _⟩ => h, fun h => ⟨_, hki x h, h, rfl⟩⟩
  have hdisj : Set.Pairwise (I : Set ℤ) (fun i j => Disjoint (cell i) (cell j)) := by
    intro i hi j hj hij
    exact Set.disjoint_left.mpr fun x hx hx' => hij
      (((hkey i x).mp hx).2.symm.trans ((hkey j x).mp hx').2)
  have hmeas (k : ℤ) : MeasurableSet (cell k) := measurableSet_Ioc.inter measurableSet_Ico
  have hF₀ (x : ℝ) : 0 ≤ F x := by
    unfold F cost orbitCost
    exact sum_nonneg fun j _ => hG.nonneg _
  have hrep (k : ℤ) (hk : k ∈ I) :
      ∃ x ∈ cell k, ∀ t ∈ cell k, F x ≤ F t + 1 := by
    have hne := ((mem_filter.mp hk).2).image F
    have hbounded : BddBelow (F '' cell k) := ⟨0, fun _ ⟨t, _, he⟩ => he ▸ hF₀ t⟩
    have hlt : sInf (F '' cell k) < sInf (F '' cell k) + 1 := by linarith
    obtain ⟨_, ⟨x, hx, rfl⟩, hmin⟩ := exists_lt_of_csInf_lt hne hlt
    exact ⟨x, hx, fun t ht => hmin.le.trans (add_le_add_left (csInf_le hbounded ⟨t, ht, rfl⟩) _)⟩
  let x (k : ℤ) := if hk : k ∈ I then Classical.choose (hrep k hk) else 1
  have hx (k : ℤ) (hk : k ∈ I) : x k ∈ cell k ∧ ∀ t ∈ cell k, F (x k) ≤ F t + 1 := by
    rw [show x k = Classical.choose (hrep k hk) by simp [x, hk]]
    exact Classical.choose_spec (hrep k hk)
  let f (x : ℝ) := Real.exp (-(1 + σ) * F x)
  have hf : Continuous f := Real.continuous_exp.comp
    (continuous_const.mul (continuous_cost hG.smooth.continuous n))
  let Z := ∑ k ∈ I, f (x k)
  let p (k : ℤ) := f (x k) / Z
  obtain ⟨hp, hpsum, hlog⟩ := log_sum_exp_eq_entropy_sub_cost hI (fun k => (1 + σ) * F (x k))
  simp only [← neg_mul] at hp hpsum hlog
  change (∀ k, 0 < p k) at hp
  change ∑ k ∈ I, p k = 1 at hpsum
  change Real.log Z = -(∑ k ∈ I, p k * Real.log (p k)) -
    ∑ k ∈ I, p k * ((1 + σ) * F (x k)) at hlog
  have hl := h20 n I x p (fun k hk =>
    let hk' := (hkey k (x k)).mp (hx k hk).1
    ⟨Ioc_subset_Icc_self hk'.1, hk'.2⟩) (fun k _ => hp k) hpsum
  have hZ : 0 < Z := sum_pos (fun _ _ => Real.exp_pos _) hI
  have hbZ : Z ≤ ((n : ℝ) + 2) ^ C := by
    have hlogle : Real.log Z ≤ C * Real.log ((n : ℝ) + 2) := by
      change _ ≤ (1 + σ) * (∑ k ∈ I, p k * F (x k)) + _ at hl
      have hcost : (∑ k ∈ I, p k * ((1 + σ) * F (x k))) =
          (1 + σ) * ∑ k ∈ I, p k * F (x k) := by
        rw [mul_sum]
        exact sum_congr rfl fun k _ => mul_left_comm _ _ _
      rw [hcost] at hlog
      linarith only [hlog, hl]
    rw [← Real.exp_log hZ, Real.rpow_def_of_pos (by positivity), mul_comm _ C]
    exact Real.exp_le_exp.mpr hlogle
  have hfint (k : ℤ) : IntegrableOn f (cell k) volume :=
    (hf.intervalIntegrable (μ := volume) 1 β).1.mono_set inter_subset_left
  have hcell (k : ℤ) (hk : k ∈ I) : (∫ t in cell k, f t) ≤
      R⁻¹ * (Real.exp (1 + σ) * f (x k)) := by
    let c := Real.exp (1 + σ) * f (x k)
    have hc : 0 ≤ c := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    have hb : ∀ t ∈ cell k, f t ≤ c := by
      intro t ht
      dsimp only [f, c]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left ((hx k hk).2 t ht)
        (show 0 ≤ 1 + σ by linarith)]
    have hm : volume (Set.Ico ((k : ℝ) / R) (((k : ℝ) + 1) / R)) = ENNReal.ofReal (R⁻¹) := by
      rw [Real.volume_Ico]
      congr 1
      field_simp
      ring
    have hmeasure : volume (cell k) ≤ ENNReal.ofReal (R⁻¹) := hm ▸ measure_mono inter_subset_right
    have hci : IntegrableOn (fun _ : ℝ => c) (cell k) volume :=
      (continuous_const.intervalIntegrable (μ := volume) 1 β).1.mono_set inter_subset_left
    calc
      _ ≤ ∫ _ in cell k, c := setIntegral_mono_on (hfint k) hci (hmeas k) hb
      _ = (volume (cell k)).toReal * c := by rw [setIntegral_const]; rfl
      _ ≤ _ := by
        have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeasure
        rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hR.le)] at hh
        exact mul_le_mul_of_nonneg_right hh hc
  change R * (∫ x in 1..β, f x) ≤ _
  rw [intervalIntegral.integral_of_le hβ.le, ← hcover,
    integral_biUnion_finset I (fun k _ => hmeas k) hdisj (fun k _ => hfint k)]
  calc
    R * (∑ k ∈ I, ∫ t in cell k, f t) ≤
        R * (∑ k ∈ I, R⁻¹ * (Real.exp (1 + σ) * f (x k))) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hcell) hR.le
    _ = Real.exp (1 + σ) * Z := by
      simp only [← mul_sum]
      change R * (R⁻¹ * (Real.exp (1 + σ) * Z)) = _
      rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hbZ (Real.exp_pos _).le

/-- In §7.3 the extra exponent absorbs any polynomial bound, provided the
minimum orbit cost on the frequency shell grows faster than the logarithm. -/
theorem singlePotentialSummability_of_polynomial_bound {β : ℝ} {G : ℝ → ℝ}
    (hβ : 1 < β) (hG : Continuous G)
    (hbound : ∀ σ : ℝ, 0 < σ → ∃ B C : ℝ, 0 ≤ B ∧
      ∀ n : ℕ, β ^ n * (∫ x in 1..β, Real.exp (-(1 + σ) *
        orbitCost β (fun _ => G) (fun _ : Fin n => false) x)) ≤ B * ((n : ℝ) + 2) ^ C)
    (hmin : ∀ L : ℝ, ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc 1 β,
      L * Real.log ((n : ℝ) + 2) ≤ orbitCost β (fun _ => G) (fun _ : Fin n => false) x) :
    SinglePotentialSummability β G := by
  intro γ hγ
  set σ : ℝ := γ / 2 with hσ
  have hσpos : 0 < σ := by linarith
  obtain ⟨B, C, hB, hBC⟩ := hbound σ hσpos
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hmin ((C + 2) / σ))
  have hcont (t : ℝ) (n : ℕ) : Continuous (fun x => Real.exp (-(1 + t) * cost β G n x)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_cost hG n))
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (f := fun i : ℕ => B * ((i : ℝ) + 2) ^ (-2 : ℝ)) ?_ ?_ ?_
  · intro i
    exact mul_nonneg (pow_nonneg (by linarith) _) (intervalIntegral.integral_nonneg hβ.le
      fun _ _ => (Real.exp_pos _).le)
  · intro i
    set n := i + N
    let q : ℝ := (n : ℝ) + 2
    have hq : 0 < q := by dsimp [q]; positivity
    have hn : N ≤ n := Nat.le_add_left _ _
    have hpoint (x : ℝ) (hx : x ∈ Icc 1 β) :
        Real.exp (-(1 + γ) * cost β G n x) ≤
          q ^ (-(C + 2)) * Real.exp (-(1 + σ) * cost β G n x) := by
      have h := mul_le_mul_of_nonneg_left (hN n hn x hx) hσpos.le
      have hd : σ * ((C + 2) / σ * Real.log q) = (C + 2) * Real.log q := by
        field_simp [hσpos.ne']
      change σ * ((C + 2) / σ * Real.log q) ≤ σ * cost β G n x at h
      rw [hd] at h
      rw [Real.rpow_def_of_pos hq, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [h, show γ * cost β G n x = (σ + σ) * cost β G n x by rw [hσ]; ring]
    have hi := intervalIntegral.integral_mono_on (μ := volume) hβ.le
      ((hcont γ n).intervalIntegrable 1 β)
      ((continuous_const.mul (hcont σ n)).intervalIntegrable 1 β) hpoint
    change _ ≤ ∫ x in 1..β, q ^ (-(C + 2)) * Real.exp (-(1 + σ) * cost β G n x) at hi
    rw [intervalIntegral.integral_const_mul] at hi
    change β ^ n * (∫ x in 1..β, Real.exp (-(1 + γ) * cost β G n x)) ≤ _
    calc
      _ ≤ q ^ (-(C + 2)) * (β ^ n * (∫ x in 1..β, Real.exp (-(1 + σ) * cost β G n x))) := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left hi (pow_nonneg (by linarith) _)
      _ ≤ q ^ (-(C + 2)) * (B * q ^ C) :=
        mul_le_mul_of_nonneg_left (hBC n) (Real.rpow_nonneg hq.le _)
      _ = B * q ^ (-2 : ℝ) := by
        rw [mul_left_comm, ← Real.rpow_add hq, show -(C + 2) + C = -2 by ring]
      _ ≤ B * ((i : ℝ) + 2) ^ (-2 : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) ?_
          (by norm_num)) hB
        dsimp [q, n]
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) N]
  · have hp := (Real.summable_nat_rpow (p := -2)).mpr (by norm_num)
    have hs := (summable_nat_add_iff 2).mpr hp
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hs.mul_left B

/-- Section 7.3 combines the cell-entropy inequality with the divergent
event bound on proportional windows. -/
theorem singlePotentialSummability_of_eventCount_and_cell_entropy (S : System)
    {G : ℝ → ℝ} (hG : Potential G) {A : ℕ} (hA : 1 < A)
    (hw : ∀ q : ℕ, ∃ L : ℕ, ∀ l ≥ L, ∀ x ∈ Set.Icc 1 ((S.b : ℝ) / S.a),
      q ≤ RoundedOrbit.eventCount S.a S.b
        (RoundedOrbit.rounded ((S.b : ℝ) / S.a) (1 / 2) x) l ((A - 1) * l))
    (h20 : ∀ σ : ℝ, 0 < σ → ∃ C : ℝ, ∀ (n : ℕ) (I : Finset ℤ) (x p : ℤ → ℝ),
      (∀ i ∈ I, x i ∈ Set.Icc 1 ((S.b : ℝ) / S.a) ∧ ⌊((S.b : ℝ) / S.a) ^ n * x i⌋ = i) →
      (∀ i ∈ I, 0 < p i) → (∑ i ∈ I, p i = 1) →
      -(∑ i ∈ I, p i * Real.log (p i)) ≤
        (1 + σ) * (∑ i ∈ I, p i * orbitCost ((S.b : ℝ) / S.a)
          (fun _ => G) (fun _ : Fin n => false) (x i)) + C * Real.log ((n : ℝ) + 2)) :
    SinglePotentialSummability ((S.b : ℝ) / S.a) G := by
  let β := (S.b : ℝ) / S.a
  have ha := Nat.zero_lt_of_lt S.one_lt_a
  have hβ : 1 < β := (one_lt_div (Nat.cast_pos.mpr ha)).mpr (by exact_mod_cast S.a_lt_b)
  apply singlePotentialSummability_of_polynomial_bound hβ hG.smooth.continuous
  · intro σ hσ
    obtain ⟨C, hC⟩ := h20 σ hσ
    exact ⟨Real.exp (1 + σ), C, (Real.exp_pos _).le,
      polynomial_bound_of_cell_entropy hβ hG hσ hC⟩
  · intro T
    obtain ⟨C, hCpos, hC⟩ := RoundedOrbit.eventCount_le_cost_add_one (b := S.b) ha hG
    let y (x : Set.Icc 1 β) := RoundedOrbit.rounded β (1 / 2) x
    have hwin (q : ℕ) : ∃ L : ℕ, ∀ l ≥ L, ∀ x : Set.Icc 1 β,
        q ≤ RoundedOrbit.eventCount S.a S.b (y x) l ((A - 1) * l) := by
      obtain ⟨L, hL⟩ := hw q
      exact ⟨L, fun l hl x => hL l hl x x.property⟩
    have ht := RoundedOrbit.eventCount_eventually_ge_mul_log hA y hwin
      (C * T + (Real.log 2)⁻¹)
    filter_upwards [ht] with n hn x hx
    have h₁ := hn ⟨x, hx⟩
    have h₂ := hC (1 / 2) x (by norm_num) n
    have hlog₂ : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hlog := Real.log_le_log (x := 2) (by norm_num : (0 : ℝ) < 2)
      (show (2 : ℝ) ≤ (n : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) n])
    have h₃ := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hlog₂.le)
    rw [inv_mul_cancel₀ hlog₂.ne'] at h₃
    change (C * T + (Real.log 2)⁻¹) * Real.log ((n : ℝ) + 2) ≤ _ at h₁
    apply (le_of_mul_le_mul_left _ hCpos)
    nlinarith only [h₁, h₂, h₃]

end RationalSelfSimilarMeasures
