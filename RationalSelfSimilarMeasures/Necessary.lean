import RationalSelfSimilarMeasures.ResidueEntropy
import RationalSelfSimilarMeasures.WordCount
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! Strict necessity and critical singularity (Section 3). -/

open scoped ENNReal Pointwise
open MeasureTheory Finset Filter Topology

namespace RationalSelfSimilarMeasures.System

noncomputable section

variable (S : System)

private theorem exists_density_overlap (h : S.law ≪ volume) :
    ∃ η : ℝ, 0 < η ∧ ∀ d : ℝ, |d| < η →
      0 < volume {y : ℝ | 0 < S.density y ∧ 0 < S.density (y + d)} := by
  let E := {y : ℝ | 0 < S.density y}
  have hE : MeasurableSet E := measurableSet_lt measurable_const S.measurable_density
  have hEpos : 0 < (volume : Measure ℝ) E := by
    by_contra! hz
    have hzero := h (nonpos_iff_eq_zero.mp hz)
    have hone : S.law E = 1 := by
      have hh : ∀ᵐ y ∂S.law, y ∈ E := S.density_pos_ae h
      have hc : S.law Eᶜ = 0 := ae_iff.mp hh
      simpa only [hc, add_zero, measure_univ] using measure_add_measure_compl (μ := S.law) hE
    exact zero_ne_one (hzero.symm.trans hone)
  obtain ⟨K, hKE, hK, hKpos⟩ := hE.exists_lt_isCompact hEpos
  have he := eventually_nhds_zero_measure_vadd_sdiff_lt (μ := (volume : Measure ℝ))
    hK hK.isClosed hKpos.ne'
  obtain ⟨η, hη, hnear⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨η, hη, fun d hd => ?_⟩
  have hdiff := hnear (y := -d) (by simpa [Real.dist_eq] using hd)
  have hinter : 0 < volume (((-d) +ᵥ K) ∩ K) := by
    have hh := measure_inter_add_sdiff (μ := (volume : Measure ℝ)) ((-d) +ᵥ K) hK.measurableSet
    by_contra! hz
    rw [nonpos_iff_eq_zero.mp hz, zero_add, measure_vadd] at hh
    exact (ne_of_lt hdiff) hh
  exact hinter.trans_le (measure_mono fun y hy => by
    obtain ⟨z, hz, heq⟩ := hy.1
    have he : y + d = z := by
      change -d + z = y at heq
      linarith
    exact ⟨hKE hy.2, he ▸ hKE hz⟩)

private theorem labelEntropy_pos_of_close (h : S.law ≪ volume) {n : ℕ} {s t : ℝ}
    (hs : s ∈ S.prefixSupport n) (ht : t ∈ S.prefixSupport n) (a : ℝ → Bool)
    (ha : a s ≠ a t)
    (hoverlap : 0 < volume {y : ℝ | 0 < S.density y ∧
        0 < S.density (y + (s - t) / S.r ^ n)}) :
    0 < S.labelEntropy n a := by
  let e := S.affineEquiv n s
  let G (x : ℝ) := massEntropy (univ : Finset Bool) (fun j => S.labelDensity n a j x)
  have hp y : 0 ≤ G y := massEntropy_nonneg _ _ fun j _ => S.labelDensity_nonneg n a j y
  have hsupport : MeasurableSet (Function.support G) := by
    change MeasurableSet {x | G x ≠ 0}
    exact (measurableSet_eq_fun (S.measurable_labelEntropy_integrand n a) measurable_const).compl
  have himage : {y : ℝ | 0 < S.density y ∧ 0 < S.density (y + (s - t) / S.r ^ n)} ⊆
      e ⁻¹' Function.support G := by
    intro y hy
    have he : (S.affineEquiv n t).symm (e y) = y + (s - t) / S.r ^ n := by
      change (s + S.r ^ n * y - t) / S.r ^ n = _
      field_simp [(pow_pos S.r_pos n).ne']
      ring
    have hjs : 0 < S.jointDensity n s (e y) := by
      unfold jointDensity affineDensity
      rw [e.symm_apply_apply]
      exact mul_pos (Real.toNNReal_pos.mpr (mem_filter.mp hs).2)
        (mul_pos (Real.toNNReal_pos.mpr (inv_pos.mpr (pow_pos S.r_pos n))) hy.1)
    have hjt : 0 < S.jointDensity n t (e y) := by
      unfold jointDensity affineDensity
      rw [he]
      exact mul_pos (Real.toNNReal_pos.mpr (mem_filter.mp ht).2)
        (mul_pos (Real.toNNReal_pos.mpr (inv_pos.mpr (pow_pos S.r_pos n))) hy.2)
    have hd (u : ℝ) (hu : u ∈ S.prefixSupport n)
        (hh : 0 < S.jointDensity n u (e y)) : 0 < S.labelDensity n a (a u) (e y) := by
      exact (NNReal.coe_pos.mpr hh).trans_le (single_le_sum
        (f := fun v => (S.jointDensity n v (e y) : ℝ)) (fun _ _ => NNReal.coe_nonneg _)
        (mem_filter.mpr ⟨(mem_filter.mp hu).1, rfl⟩))
    exact (massEntropy_pos_of_two_pos univ _ (fun j _ => S.labelDensity_nonneg n a j (e y))
      (mem_univ (a s)) (mem_univ (a t)) ha (hd s hs hjs) (hd t ht hjt)).ne'
  have hpre := hoverlap.trans_le (measure_mono himage)
  have hpos : 0 < volume (Function.support G) := by
    by_contra! hz
    rw [← Measure.map_apply e.measurable hsupport] at hpre
    change 0 < S.affinePart n s volume (Function.support G) at hpre
    rw [S.affinePart_volume, Measure.smul_apply, nonpos_iff_eq_zero.mp hz, smul_zero] at hpre
    exact (lt_irrefl _ hpre)
  exact (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ hp)
    (S.integrable_labelEntropy h n a)).mpr hpos

/-- Under absolute continuity at the critical entropy, the positive-mass prefix
values are uniformly separated at the scale `r^n`. -/
theorem critical_prefix_separation (h : S.law ≪ volume) (hc : S.h = S.chi) :
    ∃ η : ℝ, 0 < η ∧ ∀ n s t, s ∈ S.prefixSupport n → t ∈ S.prefixSupport n →
      s ≠ t → η * S.r ^ n ≤ |s - t| := by
  classical
  obtain ⟨δ, hδ, hd⟩ := S.exists_density_overlap h
  have hscale : 0 < (S.scale : ℝ) := Nat.cast_pos.mpr S.scale_pos
  let η := min δ (S.scale : ℝ)⁻¹
  refine ⟨η, lt_min hδ (inv_pos.mpr hscale), fun n s t hs ht hne => ?_⟩
  by_contra! hnear
  have hr := pow_pos S.r_pos n
  have hdist : |(s - t) / S.r ^ n| < η := by
    rw [abs_div, abs_of_pos hr, div_lt_iff₀ hr]
    simpa [mul_comm] using hnear
  have hnot : ¬ S.SamePrefixResidue n s t := by
    rintro ⟨k, hk⟩
    have hnorm := congrArg abs hk
    rw [abs_mul, abs_mul, abs_of_pos hscale, abs_of_pos hr] at hnorm
    have hsmall := hdist.trans_le (min_le_right _ _)
    rw [abs_div, abs_of_pos hr, div_lt_iff₀ hr] at hsmall
    have hkk : k ≠ 0 := by
      intro h0
      rw [h0, Int.cast_zero, mul_zero, mul_eq_zero] at hk
      exact hne (sub_eq_zero.mp (hk.resolve_left hscale.ne'))
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast abs_pos.mpr hkk
    have hh := mul_lt_mul_of_pos_left hsmall hscale
    have hRight : (S.scale : ℝ) * ((S.scale : ℝ)⁻¹ * S.r ^ n) = S.r ^ n := by
      rw [← mul_assoc, mul_inv_cancel₀ hscale.ne', one_mul]
    rw [hnorm, hRight] at hh
    exact (not_lt_of_ge (show S.r ^ n ≤ S.r ^ n * |(k : ℝ)| from
      by simpa using mul_le_mul_of_nonneg_left hk1 hr.le)) hh
  let a (u : ℝ) : Bool := decide (S.SamePrefixResidue n u s)
  have ha (u v : ℝ) (huv : S.SamePrefixResidue n u v) : a u = a v := by
    apply congrArg (fun p : Prop => @decide p (Classical.propDecidable p))
    exact propext ⟨fun h' => S.samePrefixResidue_trans (S.samePrefixResidue_symm huv) h',
      S.samePrefixResidue_trans huv⟩
  have has : a s = true := decide_eq_true (S.samePrefixResidue_refl n s)
  have hat : a t = false := decide_eq_false fun hh => hnot (S.samePrefixResidue_symm hh)
  have hh := S.labelEntropy_pos_of_close h hs ht a (by rw [has, hat]; decide)
    (hd _ (hdist.trans_le (min_le_left _ _)))
  have hn : 0 < n := by
    by_contra! hn
    have h0 : n = 0 := Nat.eq_zero_of_le_zero hn
    subst n
    have hval (x) (hx : x ∈ S.prefixSupport 0) : x = 0 := by
      obtain ⟨w, _, rfl⟩ := mem_image.mp (mem_filter.mp hx).1
      simp [prefixSum]
    exact hne ((hval s hs).trans (hval t ht).symm)
  have hle := S.labelEntropy_le_rate h hn a ha
  simp [hc] at hle
  exact (not_lt_of_ge hle) hh

private theorem card_le_of_separated (I : Finset ℝ) {B d : ℝ} (hB : 0 ≤ B) (hd : 0 < d)
    (hI : ∀ s ∈ I, |s| ≤ B) (hsep : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → d ≤ |x - y|) :
    (I.card : ℝ) ≤ 1 + 2 * B / d := by
  let f (x : ℝ) : ℤ := ⌊(x + B) / d⌋
  let H : ℤ := ⌊2 * B / d⌋
  have hmap : ∀ x ∈ I, f x ∈ Icc (0 : ℤ) H := by
    intro x hx
    have hh := abs_le.mp (hI x hx)
    exact mem_Icc.mpr ⟨Int.floor_nonneg.mpr (div_nonneg (by linarith) hd.le),
      Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hd.le)⟩
  have hinj : Set.InjOn f I := by
    intro x hx y hy he
    by_contra hn
    have hxx := Int.lt_floor_add_one ((x + B) / d)
    have hyy := Int.lt_floor_add_one ((y + B) / d)
    have hlx := Int.floor_le ((x + B) / d)
    have hly := Int.floor_le ((y + B) / d)
    change (x + B) / d < (f x : ℝ) + 1 at hxx
    change (y + B) / d < (f y : ℝ) + 1 at hyy
    change (f x : ℝ) ≤ (x + B) / d at hlx
    change (f y : ℝ) ≤ (y + B) / d at hly
    have hlt : |(x - y) / d| < 1 := by
      rw [show (x - y) / d = (x + B) / d - (y + B) / d by rw [← sub_div]; ring]
      apply abs_lt.mpr
      rw [he] at hxx hlx
      exact ⟨by linarith, by linarith⟩
    rw [abs_div, abs_of_pos hd, div_lt_one hd] at hlt
    exact (not_lt_of_ge (hsep x hx y hy hn)) hlt
  by_cases hne : I.Nonempty
  · obtain ⟨x, hx⟩ := hne
    have hH : 0 ≤ H := (mem_Icc.mp (hmap x hx)).1.trans (mem_Icc.mp (hmap x hx)).2
    have hb := card_le_card_of_injOn f hmap hinj
    rw [Int.card_Icc, sub_zero] at hb
    have hb' : (I.card : ℤ) ≤ H + 1 := by omega
    have hh : (I.card : ℝ) ≤ (H : ℝ) + 1 := by exact_mod_cast hb'
    exact hh.trans (by linarith [Int.floor_le (2 * B / d)])
  · have hh := div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hB) hd.le
    rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero]
    linarith

/-- Section 3, equation (6). Absolute continuity forces strict Shannon entropy
above the expansion exponent. -/
theorem chi_lt_h_of_absolutelyContinuous (h : S.law ≪ volume) : S.chi < S.h := by
  by_contra! hle
  have hc := le_antisymm hle (S.chi_le_h_of_absolutelyContinuous h)
  obtain ⟨η, hη, hsep⟩ := S.critical_prefix_separation h hc
  let β := (S.b : ℝ) / S.a
  have hβ : S.r⁻¹ = β := by simp [r, β, inv_div]
  have hβone : 1 ≤ β := by
    rw [← hβ, le_inv_comm₀ zero_lt_one S.r_pos, inv_one]
    exact S.r_lt_one.le
  have hβpos : 0 < β := zero_lt_one.trans_le hβone
  have hB : 0 ≤ S.prefixBound := div_nonneg (sum_nonneg fun _ _ => abs_nonneg _)
    (sub_nonneg.mpr S.r_lt_one.le)
  have hlow (n : ℕ) : β ^ n ≤ ((S.prefixSupport n).card : ℝ) := by
    have hE : (n : ℝ) * S.chi ≤ S.prefixEntropy n := by
      by_cases hn : 0 < n
      · obtain ⟨_, _, hb⟩ := S.exists_entropy_rate_bounds
        have h' := (le_div_iff₀ (Nat.cast_pos.mpr hn)).mp (hb n hn).2.1
        rw [hc] at h'
        simpa [mul_comm] using h'
      · have h0 : n = 0 := by omega
        simpa [h0] using S.prefixEntropy_nonneg 0
    have hex : β ^ n = Real.exp ((n : ℝ) * S.chi) := by
      change β ^ n = Real.exp ((n : ℝ) * Real.log β)
      rw [← Real.log_pow, Real.exp_log (pow_pos hβpos n)]
    have hh := (Real.exp_le_exp.mpr (hE.trans (S.prefixEntropy_le_log_card_support n)))
    rw [← hex, Real.exp_log (Nat.cast_pos.mpr (card_pos.mpr ?_))] at hh
    · exact hh
    · by_contra hzero
      have he := not_nonempty_iff_eq_empty.mp hzero
      have hsum := S.sum_mass_support n
      rw [he, sum_empty] at hsum
      exact zero_ne_one hsum
  have hupp (n : ℕ) :
      ((S.prefixSupport n).card : ℝ) ≤ (1 + 2 * S.prefixBound / η) * β ^ n := by
    have hr := pow_pos S.r_pos n
    refine (card_le_of_separated (S.prefixSupport n) hB (mul_pos hη hr)
      (fun s hs => S.prefix_abs_le (mem_filter.mp hs).1) (fun s hs t ht => hsep n s t hs ht)).trans ?_
    have hpow : (S.r ^ n)⁻¹ = β ^ n := by rw [← inv_pow, hβ]
    have hratio : 2 * S.prefixBound / (η * S.r ^ n) =
        (2 * S.prefixBound / η) * β ^ n := by
      rw [← hpow]
      field_simp [hr.ne', hη.ne']
    rw [hratio, add_mul, one_mul]
    exact add_le_add (one_le_pow₀ hβone) (le_refl _)
  obtain ⟨σ, hσ, hd, M, L, hL⟩ := S.prefixSupport_card_matrix
  have hlo (n : ℕ) : (1 : ℝ) * β ^ n ≤ (L (M ^ n) : ℝ) := by
    rw [one_mul, hL, Int.cast_natCast]
    exact hlow n
  have hhi (n : ℕ) : (L (M ^ n) : ℝ) ≤ (1 + 2 * S.prefixBound / η) * β ^ n := by
    rw [hL, Int.cast_natCast]
    exact hupp n
  exact no_matrix_power_counts_at_noninteger_base S.one_lt_a S.a_lt_b S.coprime
    M L zero_lt_one hlo hhi

/-- At the critical entropy the self-similar law is Lebesgue-singular. -/
theorem law_singular_of_h_eq_chi (h : S.h = S.chi) : S.law ⟂ₘ volume := by
  rcases S.law_pure_type with hac | hsing
  · exact (ne_of_gt (S.chi_lt_h_of_absolutelyContinuous hac) h).elim
  · exact hsing

end
end RationalSelfSimilarMeasures.System
