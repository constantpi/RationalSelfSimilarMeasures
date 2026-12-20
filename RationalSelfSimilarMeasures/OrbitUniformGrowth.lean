import RationalSelfSimilarMeasures.OrbitSubspace
import RationalSelfSimilarMeasures.SparseErrorExtraction
import RationalSelfSimilarMeasures.OrbitEventGrowth

/-! Uniform divergence of event counts on proportional windows, §6.1. -/

open Filter Finset Topology

namespace RationalSelfSimilarMeasures.RoundedOrbit

private theorem empty_sparse_orbit_contradiction {a b d : ℕ}
    (ha : 1 < a) (hab : a < b) (hc : a.Coprime b) (l : ℕ → ℕ)
    (hl : Tendsto l atTop atTop) (y z : ℕ → ℤ) {C : ℝ}
    (hY : Tendsto (fun n => |(y n : ℝ)|) atTop atTop)
    (hbound : ∀ n, |(y n : ℝ)| ≤ C * ((b : ℝ) / a) ^ l n)
    (hd : Real.log ((b : ℝ) / a) < d * Real.log a)
    (h : ∀ n, ((a : ℚ) / b) ^ (d * l n) * (z n : ℚ) = (y n : ℚ)) : False := by
  have ha₀ : 0 < a := by omega
  have hb₀ : 0 < b := ha₀.trans hab
  have haR : 0 < (a : ℝ) := Nat.cast_pos.mpr ha₀
  have hbR : 0 < (b : ℝ) := Nat.cast_pos.mpr hb₀
  let β := (b : ℝ) / a
  have hβ₀ : 0 < β := div_pos hbR haR
  have hβ : β < (a : ℝ) ^ d := by
    apply (Real.log_lt_log_iff hβ₀ (pow_pos haR _)).mp
    rwa [Real.log_pow]
  have hlim : Tendsto (fun n => C * (β / (a : ℝ) ^ d) ^ l n) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      tendsto_const_nhds.mul ((tendsto_pow_atTop_nhds_zero_of_lt_one
        (div_nonneg hβ₀.le (pow_nonneg haR.le _))
        ((div_lt_one (pow_pos haR _)).mpr hβ)).comp hl)
  have hbad : ∀ᶠ _ : ℕ in atTop, False := by
    filter_upwards [hY.eventually_ge_atTop 1, hlim.eventually_lt_const zero_lt_one] with n hn hn'
    have hyn : y n ≠ 0 := by
      intro h0
      norm_num [h0] at hn
    have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₀.ne'
    have heqQ := h n
    rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hbQ)] at heqQ
    have heq : (a : ℤ) ^ (d * l n) * z n = (b : ℤ) ^ (d * l n) * y n := by
      rw [mul_comm ((b : ℤ) ^ (d * l n))]
      exact_mod_cast heqQ
    have hcop : IsCoprime ((a : ℤ) ^ (d * l n)) ((b : ℤ) ^ (d * l n)) := hc.isCoprime.pow
    have hdiv := hcop.dvd_of_dvd_mul_left (show (a : ℤ) ^ (d * l n) ∣
        (b : ℤ) ^ (d * l n) * y n by rw [← heq]; exact dvd_mul_right _ _)
    have hdivN : a ^ (d * l n) ∣ (y n).natAbs := by
      rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast] at hdiv
      exact hdiv
    have hlowerN := Nat.le_of_dvd (Int.natAbs_pos.mpr hyn) hdivN
    have hlower : (a : ℝ) ^ (d * l n) ≤ |(y n : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact_mod_cast hlowerN
    rw [div_pow, ← pow_mul, ← mul_div_assoc, div_lt_one (pow_pos haR _)] at hn'
    exact (not_lt_of_ge (hlower.trans (hbound n))) hn'
  exact hbad.exists.elim fun _ h => h

private theorem rounded_abs_estimates {β α x : ℝ} (hβ : 1 < β)
    (hα : 1 / 3 ≤ α ∧ α ≤ 2 / 3) {B : ℝ}
    (hx : 1 / 3 ≤ |x| ∧ |x| ≤ B) (j : ℕ) :
    β ^ j / 3 - 2 / 3 ≤ |(rounded β α x j : ℝ)| ∧
      |(rounded β α x j : ℝ)| ≤ (B + 1) * β ^ j := by
  have hp := pow_nonneg (zero_lt_one.trans hβ).le j
  have h1 : 1 ≤ β ^ j := one_le_pow₀ hβ.le
  have hz : |β ^ j * x - (rounded β α x j : ℝ)| ≤ 2 / 3 := abs_residual_le hα j
  have h₁ := abs_sub_le (β ^ j * x) (rounded β α x j) (0 : ℝ)
  have h₂ := abs_sub_le (rounded β α x j : ℝ) (β ^ j * x) (0 : ℝ)
  simp only [sub_zero, abs_mul, abs_of_nonneg hp] at h₁ h₂
  rw [abs_sub_comm (rounded β α x j : ℝ) (β ^ j * x)] at h₂
  constructor
  · nlinarith only [h₁, hz, mul_le_mul_of_nonneg_left hx.1 hp]
  · nlinarith only [h₂, hz, h1, mul_le_mul_of_nonneg_left hx.2 hp]

/-- Lemma 6.1. For every sufficiently large fixed integer enlargement
`A`, the threshold `L` is uniform in the starting point and the rounding. -/
theorem proportional_eventCount_unbounded (subspace : External.SchlickeweiSubspaceTheorem)
    {a b A : ℕ} (ha : 1 < a) (hab : a < b) (hc : a.Coprime b)
    (hA : Real.log ((b : ℝ) / a) < (↑(A - 1) : ℝ) * Real.log a) :
    ∀ q : ℕ, ∃ L : ℕ, ∀ l ≥ L, ∀ α x : ℝ,
      (1 / 3 ≤ α ∧ α ≤ 2 / 3) → (1 / 3 ≤ |x| ∧ |x| ≤ 2 * (b : ℝ) + 3) →
      q ≤ eventCount a b (rounded ((b : ℝ) / a) α x) l ((A - 1) * l) := by
  classical
  let β := (b : ℝ) / a
  have ha₀ : 0 < a := by omega
  have hb₀ : 0 < b := ha₀.trans hab
  have hβ : 1 < β := (one_lt_div (Nat.cast_pos.mpr ha₀)).mpr (by exact_mod_cast hab)
  intro q
  by_contra h
  push Not at h
  choose l hl α x hα hx hcount using h
  let y (n : ℕ) := rounded β (α n) (x n)
  let m (n : ℕ) := (A - 1) * l n
  have hltop : Tendsto l atTop atTop := tendsto_atTop.mpr fun k =>
    (eventually_ge_atTop k).mono fun n hn => hn.trans (hl n)
  have hcount' (n : ℕ) : eventCount a b (y n) (l n) (m n) ≤ q := (hcount n).le
  have herr (n i : ℕ) : |error a b (y n) i| ≤ ((a + b : ℕ) : ℤ) := by
    have hh := abs_error_le (b := b) (ne_of_gt ha₀) (x := x n) (hα n) i
    have hh' : |(error a b (y n) i : ℝ)| ≤ (a : ℝ) + b := by
      exact hh.trans (mul_le_of_le_one_left (by positivity) (by norm_num))
    exact_mod_cast hh'
  obtain ⟨u, hu, I, c, e, _, hmono, he, hgap, hrel⟩ :=
    extract_sparse_error_identity hb₀.ne' y l m (a + b) q hcount' herr
  let L := l ∘ u
  let Y (n : ℕ) := y (u n) (L n)
  let Z (n : ℕ) := y (u n) (L n + (A - 1) * L n)
  have hL : Tendsto L atTop atTop := hltop.comp hu.tendsto_atTop
  have hYb (n : ℕ) : |(Y n : ℝ)| ≤ (2 * (b : ℝ) + 3 + 1) * β ^ L n :=
    (rounded_abs_estimates hβ (hα (u n)) (hx (u n)) (L n)).2
  have hY : Tendsto (fun n => |(Y n : ℝ)|) atTop atTop := by
    apply tendsto_atTop.mpr
    intro B
    filter_upwards [((tendsto_pow_atTop_atTop_of_one_lt hβ).comp hL).eventually_ge_atTop
      (3 * B + 2)] with n hn
    have hb := (rounded_abs_estimates hβ (hα (u n)) (hx (u n)) (L n)).1
    change β ^ L n / 3 - 2 / 3 ≤ |(Y n : ℝ)| at hb
    change 3 * B + 2 ≤ β ^ L n at hn
    linarith only [hb, hn]
  have hC : (1 : ℝ) ≤ 2 * (b : ℝ) + 3 + 1 := by linarith [Nat.cast_nonneg (α := ℝ) b]
  by_cases hI : I.Nonempty
  · exact sparse_orbit_subspace_contradiction subspace ha hab hc hA I hI c e L Y Z hC
      hY hYb hmono hgap (fun n i hi => (he n i hi).le) hrel
  · rw [not_nonempty_iff_eq_empty] at hI
    exact empty_sparse_orbit_contradiction ha hab hc L hL Y Z hY hYb hA
      (fun n => by simpa [hI, Y, Z, L, m] using hrel n)

/-- Equation (10), with uniform quantifiers over the initial frequency and
rounding parameter. -/
theorem rounded_eventCount_eventually_ge_mul_log (subspace : External.SchlickeweiSubspaceTheorem)
    {a b : ℕ} (ha : 1 < a) (hab : a < b) (hc : a.Coprime b) (T : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ α x : ℝ, (1 / 3 ≤ α ∧ α ≤ 2 / 3) →
      1 ≤ x → x ≤ (b : ℝ) / a →
      T * Real.log ((n : ℝ) + 2) ≤
        (eventCount a b (rounded ((b : ℝ) / a) α x) 0 n : ℝ) := by
  let β := (b : ℝ) / a
  have haR : 1 < (a : ℝ) := by exact_mod_cast ha
  have hlog : 0 < Real.log (a : ℝ) := Real.log_pos haR
  obtain ⟨d, hd⟩ := exists_nat_gt (Real.log β / Real.log (a : ℝ))
  have hd' := (div_lt_iff₀ hlog).mp hd
  have hβ : 1 < β := (one_lt_div (zero_lt_one.trans haR)).mpr (by exact_mod_cast hab)
  have hd0 : 0 < d := by
    by_contra! hh
    have h0 : d = 0 := by omega
    rw [h0, Nat.cast_zero, zero_mul] at hd'
    exact (not_lt_of_ge (Real.log_nonneg hβ.le)) hd'
  let X := {p : ℝ × ℝ // (1 / 3 ≤ p.1 ∧ p.1 ≤ 2 / 3) ∧ 1 ≤ p.2 ∧ p.2 ≤ β}
  let y (p : X) := rounded β p.val.1 p.val.2
  have hw (q : ℕ) : ∃ L : ℕ, ∀ l ≥ L, ∀ p : X,
      q ≤ eventCount a b (y p) l ((d + 1 - 1) * l) := by
    obtain ⟨L, hL⟩ := proportional_eventCount_unbounded subspace ha hab hc
      (A := d + 1) (by simpa only [Nat.add_sub_cancel] using hd') q
    refine ⟨L, fun l hl p => hL l hl _ _ p.property.1 ?_⟩
    have hp := p.property.2
    rw [abs_of_nonneg (zero_le_one.trans hp.1)]
    have hb : β ≤ b := div_le_self (Nat.cast_nonneg b) haR.le
    constructor <;> linarith [hp.1, hp.2, Nat.cast_nonneg (α := ℝ) b]
  filter_upwards [eventCount_eventually_ge_mul_log (by omega : 1 < d + 1) y hw T]
    with n hn α x hα hx hxb
  exact hn ⟨(α, x), hα, hx, hxb⟩

end RationalSelfSimilarMeasures.RoundedOrbit
