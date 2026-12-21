import RationalSelfSimilarMeasures.StoppedSeparation
import RationalSelfSimilarMeasures.DyadicAffineEnergy

/-! Shmerkin–Usuki (arXiv:2611.00962v1) for one-dimensional,
fixed-ratio, finite-branching Markov models. -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Classical Topology ENNReal

namespace RationalSelfSimilarMeasures

namespace FixedRatioMarkovModel

noncomputable section

variable {X : Type*} [MeasurableSpace X]

/-- Definition 5.1 at integer scales. A uniform finite bound is
required at every scale, with a subexponential bound at large scales. -/
def subexponentialEndpoints (M : FixedRatioMarkovModel X) : Prop :=
  (∀ m, ∃ K : ℕ, ∀ x : X, ∃ t : Finset (ℝ × X),
    M.endpoints m x ⊆ t ∧ t.card ≤ K) ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ x : X, ∃ t : Finset (ℝ × X),
    M.endpoints m x ⊆ t ∧ (t.card : ℝ) ≤ Real.exp (ε * m)

/-- Definition 6.4 using labels for the parts of each finite partition.
Unused labels are allowed, so the label count bounds the number of parts. -/
def uniformlySeparated (M : FixedRatioMarkovModel X) : Prop :=
  ∃ (R : ℝ) (parts : ℕ → ℕ)
    (label : ∀ m, X → (Finset.Iic (M.stop m) → X) → Fin (parts m)),
    1 < R ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, (parts m : ℝ) ≤ Real.exp (ε * m)) ∧
    ∃ᶠ m : ℕ in atTop, ∀ x : X, ∀ u ∈ M.stoppedSupport m x, ∀ v ∈ M.stoppedSupport m x,
      label m x u = label m x v → u ≠ v →
      (1 / 2 : ℝ) ^ (R * m) ≤ |M.prefixCode u - M.prefixCode v|

/-- The sequence in (4.1), with base-two logarithms. -/
def spectrumSequence (M : FixedRatioMarkovModel X) (q : ℝ) (m : ℕ) : ℝ :=
  -Real.log (sSup (Set.range fun x => External.dyadicEnergy (M.lawKernel x) q m)) /
    ((m : ℝ) * Real.log 2)

/-- The infimum over initial states of the stopped-path exponent. -/
def stoppedRate (M : FixedRatioMarkovModel X) (q : ℝ) (m : ℕ) : ℝ :=
  sInf (Set.range fun x => -Real.log (M.stoppedEnergy q m x) / ((m : ℝ) * Real.log 2))

end
end FixedRatioMarkovModel

namespace External

/-- Lemma 4.4, Corollary 5.5 and Theorem 6.1 of Shmerkin–Usuki v1,
restricted to compact phase spaces, bounded real scores, a fixed
contraction, and finite branching. In dimension one, q-unsaturation on
lines is the inequality `T < q - 1`. The limit is both the one in (4.1)
and the input to the subcritical estimate. -/
def ShmerkinUsukiSource : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] (M : FixedRatioMarkovModel X) (q : ℝ), 1 < q →
      ∃ T : ℝ, Tendsto (M.spectrumSequence q) atTop (𝓝 T) ∧
        (T < q - 1 → M.subexponentialEndpoints → M.uniformlySeparated →
          liminf (M.stoppedRate q) atTop ≤ T)

end External

namespace FullShiftMarkov

noncomputable section

variable {D : Finset ℚ} (menu : Finset (PMF D))

theorem subexponentialEndpoints_model {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    (model menu r hr hr').subexponentialEndpoints := by
  have hcard (m : ℕ) (x : State menu) : ∃ t : Finset (ℝ × State menu),
      (model menu r hr hr').endpoints m x ⊆ t ∧ t.card ≤ D.card := by
    let M := model menu r hr hr'
    let f (d : Fin D.card) := (r ^ M.stop m, (shiftBy menu x.1 (M.stop m), d))
    refine ⟨Finset.univ.image f, by simpa [f, M] using endpoints_subset menu x hr hr' m, ?_⟩
    simpa using (Finset.card_image_le (s := Finset.univ) (f := f))
  refine ⟨fun m => ⟨D.card, hcard m⟩, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_ge ((D.card : ℝ) / ε)
  filter_upwards [eventually_ge_atTop N] with m hm
  intro x
  obtain ⟨t, ht, hc⟩ := hcard m x
  have hbound : (D.card : ℝ) ≤ ε * m := by
    have h := (div_le_iff₀ hε).mp (hN.trans (Nat.cast_le.mpr hm))
    linarith
  refine ⟨t, ht, (Nat.cast_le.mpr hc).trans (hbound.trans ?_)⟩
  linarith [Real.add_one_le_exp (ε * m)]

theorem uniformlySeparated_model {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (sep : External.UniformExponentialSeparation D r (External.fullShift menu)) :
    (model menu r hr hr').uniformlySeparated := by
  obtain ⟨R, hR, hs⟩ := stoppedSupport_separation hr hr' menu sep
  refine ⟨R, fun _ => 1, fun _ _ _ => 0, hR, ?_, ?_⟩
  · intro ε hε
    exact Eventually.of_forall fun m => by simpa using Real.one_le_exp (x := ε * m) (by positivity)
  · exact hs.mono fun m h x u hu v hv _ huv => h x u hu v hv huv

private theorem series_probability (r : ℝ) (p : ℕ → PMF D) :
    IsProbabilityMeasure (External.seriesLaw D r p) := by
  apply Measure.isProbabilityMeasure_map
  apply Measurable.aemeasurable
  exact Measurable.tsum fun j => measurable_const.mul
    ((measurable_of_finite (fun d : D => ((d : ℚ) : ℝ))).comp (measurable_pi_apply j))

private theorem law_probability {r : ℝ} (hr : 0 < r) (hr' : r < 1) (x : State menu) :
    IsProbabilityMeasure ((model menu r hr hr').lawKernel x) := by
  unfold FixedRatioMarkovModel.lawKernel
  rw [Kernel.map_apply _ ((model menu r hr hr').measurable_orbitCode)]
  exact Measure.isProbabilityMeasure_map ((model menu r hr hr').measurable_orbitCode.aemeasurable)

private def seriesSpectrum (r q : ℝ) (m : ℕ) : ℝ :=
  -Real.log (sSup ((fun p => External.dyadicEnergy (External.seriesLaw D r p) q m) ''
      External.fullShift menu)) / ((m : ℝ) * Real.log 2)

private theorem spectrum_eq_of_tendsto [Nonempty (State menu)] {r q T : ℝ}
    (hr : 0 < r) (hr' : r < 1) (hq : 1 < q)
    (hT : Tendsto ((model menu r hr hr').spectrumSequence q) atTop (𝓝 T)) :
    External.worstSpectrum D r q menu = T := by
  let M := model menu r hr hr'
  obtain ⟨C, hC, hcomp⟩ := DyadicAffineEnergy.affine_comparison hr hq.le
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  let A (m : ℕ) := Set.range (fun x => External.dyadicEnergy (M.lawKernel x) q m)
  let B (m : ℕ) := (fun p => External.dyadicEnergy (External.seriesLaw D r p) q m) ''
    External.fullShift menu
  have hA (m) : BddAbove (A m) ∧ 0 < sSup (A m) := by
    have hall (x : State menu) := @DyadicAffineEnergy.dyadicEnergy_bounds
      (M.lawKernel x) (law_probability menu hr hr' x) q hq.le m
    have hb : BddAbove (A m) := ⟨1, by rintro _ ⟨x, rfl⟩; exact (hall x).2⟩
    let x := Classical.choice (inferInstance : Nonempty (State menu))
    exact ⟨hb, (hall x).1.trans_le (le_csSup hb ⟨x, rfl⟩)⟩
  have hB (m) : BddAbove (B m) ∧ 0 < sSup (B m) := by
    have hall (p : ℕ → PMF D) := @DyadicAffineEnergy.dyadicEnergy_bounds
      (External.seriesLaw D r p) (series_probability r p) q hq.le m
    have hb : BddAbove (B m) := ⟨1, by rintro _ ⟨p, _, rfl⟩; exact (hall p).2⟩
    let x := Classical.choice (inferInstance : Nonempty (State menu))
    exact ⟨hb, (hall (environment menu x)).1.trans_le
      (le_csSup hb ⟨_, environment_mem menu x, rfl⟩)⟩
  have hpoint (m : ℕ) (x : State menu) :
      External.dyadicEnergy (M.lawKernel x) q m ≤
        C * External.dyadicEnergy (External.seriesLaw D r (environment menu x)) q m ∧
      External.dyadicEnergy (External.seriesLaw D r (environment menu x)) q m ≤
        C * External.dyadicEnergy (M.lawKernel x) q m := by
    let := series_probability r (environment menu x)
    simpa only [M, lawKernel_eq_seriesLaw] using
      hcomp (External.seriesLaw D r (environment menu x)) m (digit menu x)
  have hsup (m) : sSup (A m) ≤ C * sSup (B m) ∧ sSup (B m) ≤ C * sSup (A m) := by
    constructor
    · refine csSup_le (range_nonempty _) ?_
      rintro _ ⟨x, rfl⟩
      exact (hpoint m x).1.trans (mul_le_mul_of_nonneg_left
        (le_csSup (hB m).1 ⟨_, environment_mem menu x, rfl⟩) hCpos.le)
    · have hn : (B m).Nonempty := by
        let x := Classical.choice (inferInstance : Nonempty (State menu))
        exact ⟨_, _, environment_mem menu x, rfl⟩
      refine csSup_le hn ?_
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨x, rfl⟩ := environment_surj menu p hp
      exact (hpoint m x).2.trans (mul_le_mul_of_nonneg_left
        (le_csSup (hA m).1 ⟨x, rfl⟩) hCpos.le)
  let err (m : ℕ) := Real.log C / ((m : ℝ) * Real.log 2)
  have hl₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have herr : Tendsto err atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hl₂)
  have hlower : ∀ᶠ m in atTop, M.spectrumSequence q m - err m ≤ seriesSpectrum menu r q m := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hlog := Real.log_le_log (hB m).2 (hsup m).2
    rw [Real.log_mul hCpos.ne' (hA m).2.ne'] at hlog
    change -Real.log (sSup (A m)) / _ - Real.log C / _ ≤ -Real.log (sSup (B m)) / _
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hupper : ∀ᶠ m in atTop, seriesSpectrum menu r q m ≤ M.spectrumSequence q m + err m := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hlog := Real.log_le_log (hA m).2 (hsup m).1
    rw [Real.log_mul hCpos.ne' (hB m).2.ne'] at hlog
    change -Real.log (sSup (B m)) / _ ≤ -Real.log (sSup (A m)) / _ + Real.log C / _
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hf : Tendsto (seriesSpectrum menu r q) atTop (𝓝 T) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hT.sub herr)
      (by simpa using hT.add herr) hlower hupper
  exact hf.liminf_eq

private theorem wordEnergy_bounds (r : ℝ) (p : ℕ → PMF D) {q : ℝ} (hq : 1 < q) (m : ℕ) :
    0 < External.stoppedEnergy D r q m p ∧ External.stoppedEnergy D r q m p ≤ 1 := by
  let n := External.stoppingLength r m
  let W := Fin n → D
  let f : W → ℝ := External.pathMass D p n
  have hnon (w : W) : 0 ≤ f w := Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hsum : ∑ w, f w = 1 := by
    dsimp only [f, External.pathMass]
    rw [← Fintype.prod_sum (fun (j : Fin n) (d : D) => (p j d).toReal)]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [← ENNReal.toReal_sum (fun d _ => (p j).apply_ne_top d),
      ← tsum_fintype (L := SummationFilter.unconditional _) (fun d : D => p j d),
      (p j).tsum_coe, ENNReal.toReal_one]
  obtain ⟨w, hw⟩ : ∃ w, 0 < f w := by
    by_contra! h
    have hz : ∀ w, f w = 0 := fun w => le_antisymm (h w) (hnon w)
    simp [hz] at hsum
  change 0 < ∑ w, f w ^ q ∧ ∑ w, f w ^ q ≤ 1
  constructor
  · exact (Real.rpow_pos_of_pos hw q).trans_le
      (Finset.single_le_sum (fun j _ => Real.rpow_nonneg (hnon j) q) (Finset.mem_univ w))
  · rw [← hsum]
    refine Finset.sum_le_sum fun w _ => Real.rpow_le_self_of_le_one (hnon w) ?_ hq.le
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => hnon j) (Finset.mem_univ w)

private theorem sInf_neg_log_div {S : Set ℝ} (hS : S.Nonempty)
    (hI : ∀ x ∈ S, 0 < x ∧ x ≤ 1) {b : ℝ} (hb : 0 < b) :
    sInf ((fun x => -Real.log x / b) '' S) = -Real.log (sSup S) / b := by
  have hB : BddAbove S := ⟨1, fun x hx => (hI x hx).2⟩
  have ⟨x, hx⟩ := hS
  have hsup : 0 < sSup S := (hI x hx).1.trans_le (le_csSup hB hx)
  have hnon : (0 : ℝ) ∈ lowerBounds ((fun x => -Real.log x / b) '' S) := by
    rintro _ ⟨y, hy, rfl⟩
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (hI y hy).1.le (hI y hy).2)) hb.le
  apply le_antisymm ?_ (le_csInf (hS.image _) ?_)
  · by_contra! hn
    let a := sInf ((fun x => -Real.log x / b) '' S)
    have ha : -Real.log (sSup S) / b < a := hn
    have hle : sSup S ≤ Real.exp (-(a * b)) := by
      refine csSup_le hS fun y hy => ?_
      have h := csInf_le ⟨0, hnon⟩ (Set.mem_image_of_mem (fun x => -Real.log x / b) hy)
      have hl := (le_div_iff₀ hb).mp h
      rw [← Real.exp_log (hI y hy).1]
      exact Real.exp_le_exp.mpr (by linarith)
    have hh := Real.log_le_log hsup hle
    rw [Real.log_exp] at hh
    have hlt := (div_lt_iff₀ hb).mp ha
    linarith
  · rintro _ ⟨y, hy, rfl⟩
    exact div_le_div_of_nonneg_right
      (neg_le_neg (Real.log_le_log (hI y hy).1 (le_csSup hB hy))) hb.le

private theorem stoppedRate_eq [Nonempty (State menu)] {r q : ℝ}
    (hr : 0 < r) (hr' : r < 1) (hq : 1 < q) (m : ℕ) :
    (model menu r hr hr').stoppedRate q m =
      -Real.log (sSup ((External.stoppedEnergy D r q m) '' External.fullShift menu)) /
        ((m : ℝ) * Real.log 2) := by
  let S := (External.stoppedEnergy D r q m) '' External.fullShift menu
  have hS : S.Nonempty := by
    let x := Classical.choice (inferInstance : Nonempty (State menu))
    exact ⟨_, _, environment_mem menu x, rfl⟩
  have hset : Set.range ((model menu r hr hr').stoppedEnergy q m) = S := by
    ext a
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, environment_mem menu x, (stoppedEnergy_eq menu x hr hr' q
        (zero_lt_one.trans hq) m).symm⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨x, rfl⟩ := environment_surj menu p hp
      exact ⟨x, stoppedEnergy_eq menu x hr hr' q (zero_lt_one.trans hq) m⟩
  let g (y : ℝ) := -Real.log y / ((m : ℝ) * Real.log 2)
  change sInf (Set.range (g ∘ (model menu r hr hr').stoppedEnergy q m)) = _
  rw [Set.range_comp, hset]
  by_cases hm : m = 0
  · subst m
    have hg : g = fun _ => (0 : ℝ) := by funext y; simp [g]
    rw [hg, hS.image_const]
    simp
  · apply sInf_neg_log_div hS
    · rintro _ ⟨p, _, rfl⟩
      exact wordEnergy_bounds r p hq m
    · exact mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)) (Real.log_pos (by norm_num))

/-- The original Markov-model theorem implies the finite-menu estimate
used in §15.3. -/
theorem shmerkinUsukiStoppedPathBound_of_source (source : External.ShmerkinUsukiSource) :
    External.ShmerkinUsukiStoppedPathBound := by
  intro D r menu hr hr' hmenu sep q hq hsub
  obtain ⟨p, hp⟩ := hmenu
  obtain ⟨x, _⟩ := environment_surj menu (fun _ => p) (fun _ => hp)
  have : Nonempty (State menu) := ⟨x⟩
  obtain ⟨T, hT, hbound⟩ := source (State menu) (model menu r hr hr') q hq
  have he := spectrum_eq_of_tendsto menu hr hr' hq hT
  have hh := hbound (he ▸ hsub) (subexponentialEndpoints_model menu hr hr')
    (uniformlySeparated_model menu hr hr' sep)
  rwa [show (model menu r hr hr').stoppedRate q =
    (fun m => -Real.log (sSup ((External.stoppedEnergy D r q m) '' External.fullShift menu)) /
      ((m : ℝ) * Real.log 2)) from funext (stoppedRate_eq menu hr hr' hq), ← he] at hh

end
end FullShiftMarkov
end RationalSelfSimilarMeasures
