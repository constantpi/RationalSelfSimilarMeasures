import RationalSelfSimilarMeasures.ExternalResults
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! The open-ball conclusion of Shmerkin's Theorem 6.2. -/

open Filter MeasureTheory Set Finset
open scoped Topology

namespace RationalSelfSimilarMeasures
namespace External

noncomputable section

/-- The maximum point mass of a finite digit law. -/
def maxDigitMass {D : Finset ℚ} (p : PMF D) : ℝ :=
  sSup (Set.range fun d : D => (p d).toReal)

/-- Shmerkin's polynomial criterion on the positive-mass digit support.
Using an ambient finite digit set permits letters of zero probability. -/
def PolynomialExponentialSeparation (D : Finset ℚ) (r : ℝ) (p : PMF D) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∃ᶠ n : ℕ in atTop,
    ∀ P : Polynomial ℚ, P ≠ 0 → P.natDegree ≤ n →
      (∀ j ≤ n, ∃ u ∈ p.support, ∃ v ∈ p.support,
        P.coeff j = (u : ℚ) - (v : ℚ)) →
      r ^ (R * (n : ℝ)) ≤ |P.eval₂ (Rat.castHom ℝ) r|

/-- The small-ball conclusion of Shmerkin's Theorem 6.2 (v3), specialized
to rational digits with an arbitrary real contraction. The digit law is
encoded by a finite PMF and its infinite convolution by the independent
series law. Only positive-mass digits enter the separation hypothesis. -/
def ShmerkinTheorem62 : Prop :=
  ∀ (D : Finset ℚ) (r : ℝ) (p : PMF D), 0 < r → r < 1 →
    PolynomialExponentialSeparation D r p →
    ∀ α : ℝ, 0 < α → α < min (Real.log (maxDigitMass p) / Real.log r) 1 →
      ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ x h : ℝ, 0 < h → h < h₀ →
        ((seriesLaw D r (fun _ => p)) (Metric.ball x h)).toReal ≤ h ^ α

private theorem polynomialSeparation_of_wordSeparation
    {D : Finset ℚ} {r : ℝ} {p : PMF D} (hr : 0 < r) (hr' : r < 1)
    (h : UniformExponentialSeparation D r ({fun _ => p} : Set (ℕ → PMF D))) :
    PolynomialExponentialSeparation D r p := by
  obtain ⟨c, hc, hc', hsep⟩ := h
  let R := 2 * Real.log c / Real.log r
  have hlr := Real.log_neg hr hr'
  have hlc := Real.log_neg hc hc'
  have hR : 0 < R := div_pos_of_neg_of_neg (by linarith) hlr
  refine ⟨R, hR, frequently_atTop.mpr fun n₀ => ?_⟩
  obtain ⟨N, hN, hsepN⟩ := frequently_atTop.mp hsep (max (n₀ + 1) 2)
  have hn₀ : n₀ ≤ N - 1 := by have := (le_max_left (n₀ + 1) 2).trans hN; omega
  have hN₂ := (le_max_right (n₀ + 1) 2).trans hN
  refine ⟨N - 1, hn₀, fun P hP hdeg hcoeff => ?_⟩
  have hj (i : Fin N) : i.val ≤ N - 1 := by have := i.isLt; omega
  choose u hu v hv huv using fun i : Fin N => hcoeff i (hj i)
  have hpos (w : Fin N → D) (hw : ∀ i, w i ∈ p.support) :
      0 < ∏ i, (p (w i)).toReal := by
    refine Finset.prod_pos fun i _ => ENNReal.toReal_pos ?_ (p.apply_ne_top _)
    exact (p.mem_support_iff _).mp (hw i)
  have hne : u ≠ v := by
    intro heq
    apply hP
    ext j
    by_cases h : j < N
    · have he := huv ⟨j, h⟩
      rw [heq, sub_self] at he
      simpa using he
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hword := hsepN (fun _ => p) (Set.mem_singleton _)
    u v (hpos u hu) (hpos v hv) hne
  have heval :
      P.eval₂ (Rat.castHom ℝ) r =
        (∑ i : Fin N, r ^ i.val * (u i : ℚ).cast) -
        (∑ i : Fin N, r ^ i.val * (v i : ℚ).cast) := by
    rw [Polynomial.eval₂_eq_sum_range' _ (show P.natDegree < N by omega),
      ← Fin.sum_univ_eq_sum_range, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [huv i]
    change (((u i : ℚ) - (v i : ℚ) : ℚ) : ℝ) * r ^ i.val = _
    push_cast
    ring
  have hpow : r ^ (R * ((N - 1 : ℕ) : ℝ)) = c ^ (2 * (N - 1)) := by
    rw [Real.rpow_def_of_pos hr, ← Real.rpow_natCast, Real.rpow_def_of_pos hc]
    congr 1
    unfold R
    push_cast
    rw [div_eq_mul_inv]
    calc
      _ = (Real.log r * (Real.log r)⁻¹) * (Real.log c * (2 * ((N - 1 : ℕ) : ℝ))) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hlr.ne, one_mul]
  rw [hpow, heval]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show N ≤ 2 * (N - 1) by omega)
  rw [hk, pow_add]
  exact (mul_le_of_le_one_right (pow_nonneg hc.le _) (pow_le_one₀ hc.le hc'.le)).trans hword

/-- Convert the open-ball estimate to the closed-interval bound used
in the block arguments, preserving a uniform constant of one. -/
theorem shmerkinSmallBallBound_of_source (source : ShmerkinTheorem62) :
    ShmerkinSmallBallBound := by
  intro D r p hr hr' hsep M α hM _ hmass hα hα'
  obtain ⟨d, hd⟩ := p.support_nonempty
  have hrange : (Set.range fun d : D => (p d).toReal).Nonempty := ⟨_, d, rfl⟩
  have hM' : maxDigitMass p ≤ M := csSup_le hrange (by rintro _ ⟨i, rfl⟩; exact hmass i)
  have hpos : 0 < maxDigitMass p := by
    have hbd : BddAbove (Set.range fun d : D => (p d).toReal) := ⟨M, by
      rintro _ ⟨i, rfl⟩; exact hmass i⟩
    exact (ENNReal.toReal_pos ((p.mem_support_iff _).mp hd) (p.apply_ne_top _)).trans_le
      (le_csSup hbd ⟨d, rfl⟩)
  have hrat : Real.log M / Real.log r ≤ Real.log (maxDigitMass p) / Real.log r := by
    simp only [div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_right (Real.log_le_log hpos hM') (inv_nonpos.mpr (Real.log_neg hr hr').le)
  obtain ⟨γ, hαγ, hγ⟩ := exists_between hα'
  have hγ' : γ < min (Real.log (maxDigitMass p) / Real.log r) 1 :=
    hγ.trans_le (min_le_min hrat le_rfl)
  obtain ⟨ε, hε, hbound⟩ := source D r p hr hr'
    (polynomialSeparation_of_wordSeparation hr hr' hsep) γ (hα.trans hαγ) hγ'
  let δ := ((2 : ℝ) ^ (-γ)) ^ ((γ - α)⁻¹)
  have hδ : 0 < δ := by positivity
  refine ⟨min (ε / 2) δ, lt_min (by positivity) hδ, fun x h hh hh' => ?_⟩
  have h₂ : 2 * h < ε := by linarith [(lt_min_iff.mp hh').1]
  have hsub : Icc (x - h) (x + h) ⊆ Metric.ball x (2 * h) := by
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hpow : h ^ (γ - α) ≤ (2 : ℝ) ^ (-γ) := by
    refine (Real.rpow_le_rpow hh.le (lt_min_iff.mp hh').2.le (sub_nonneg.mpr hαγ.le)).trans_eq ?_
    unfold δ
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (sub_pos.mpr hαγ).ne', Real.rpow_one]
  have hfinal : (2 * h) ^ γ ≤ h ^ α := by
    have hsplit : h ^ γ = h ^ α * h ^ (γ - α) := by
      rw [← Real.rpow_add hh]
      congr 1
      ring
    rw [Real.mul_rpow (by norm_num) hh.le, hsplit]
    calc
      _ ≤ (2 : ℝ) ^ γ * (h ^ α * (2 : ℝ) ^ (-γ)) := by gcongr
      _ = h ^ α * ((2 : ℝ) ^ γ * (2 : ℝ) ^ (-γ)) := by ring
      _ = _ := by
        rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, mul_one]
  let μ := seriesLaw D r (fun _ => p)
  have : IsFiniteMeasure μ := by
    unfold μ seriesLaw
    infer_instance
  exact ((ENNReal.toReal_mono (measure_lt_top μ _).ne (measure_mono hsub)).trans
    (hbound x (2 * h) (by positivity) h₂)).trans hfinal

end
end External
end RationalSelfSimilarMeasures
