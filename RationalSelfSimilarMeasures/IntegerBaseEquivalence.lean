import RationalSelfSimilarMeasures.IntegerBaseFractional
import RationalSelfSimilarMeasures.BernoulliConvolution
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Integer-base self-similar measures (`r = 1 / b`, `b ≥ 2`): full characterization

This module proves Main Lemmas 3, 4, and 5 (§§8–11), completely without any external axioms
or cited propositions:
- **Main Lemma 3 (§8)**: `h = χ ⇒ Z = {Y}` is uniformly distributed on `[0, 1)`;
- **Main Lemma 4 (§9)**: uniform `Z ⇒ Law(Y) ≤ volume ⇒ HasEssentiallyBoundedDensity S.law`
  (and hence `HasSquareIntegrableDensity S.law`, `S.HasDensity`, and `S.law ≪ volume`);
- **Main Lemma 5 (§10)**: `S.law ≪ volume ⇒ h = χ` (via truncation of `dLaw(Z)/dLeb` and
  concavity of `negMulLog`);
- **Final integer-base equivalences (§11)**:
  `S.law ≪ volume ↔ S.HasDensity ↔ HasSquareIntegrableDensity S.law ↔ HasEssentiallyBoundedDensity S.law ↔ S.h = S.chi`,
  and `S.law ⟂ₘ volume ↔ S.h < S.chi` (combining with pure type);
- **Concrete example (§11)**: fair `r = 1 / 2` Bernoulli convolution satisfies `h = χ` and has
  an essentially bounded (`L^∞`) Lebesgue probability density.
-/

open scoped BigOperators ENNReal NNReal
open Filter MeasureTheory Finset Topology

namespace RationalSelfSimilarMeasures

noncomputable section

/-! ### Strict maximum-entropy characterization of the uniform distribution (§8) -/

/-- A finite probability distribution achieves maximum Shannon entropy `log |I|` if and only
if it is uniform (`p i = 1 / |I|` for all `i ∈ I`). -/
theorem eq_inv_card_of_sum_negMulLog_eq_log_card {ι : Type*} (I : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ I, 0 ≤ p i) (hsum : ∑ i ∈ I, p i = 1)
    (hent : ∑ i ∈ I, Real.negMulLog (p i) = Real.log (I.card : ℝ)) :
    ∀ i ∈ I, p i = 1 / (I.card : ℝ) := by
  have hI : I.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty.mp hne, sum_empty] at hsum
    exact zero_ne_one hsum
  let k : ℝ := I.card
  have hk : 0 < k := Nat.cast_pos.mpr (card_pos.mpr hI)
  let u : ℝ := 1 / k
  have hu : 0 < u := div_pos zero_lt_one hk
  let d : ι → ℝ := fun i => u - p i + p i * Real.log (p i) - p i * Real.log u
  have hd_nonneg : ∀ i ∈ I, 0 ≤ d i := by
    intro i hi
    rcases (hp i hi).eq_or_lt with hp0 | hp_pos
    · simp [d, ← hp0, hu.le]
    · have hlog := Real.log_le_sub_one_of_pos (div_pos hu hp_pos)
      rw [Real.log_div hu.ne' hp_pos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
      have hrhs : p i * (u / p i - 1) = u - p i := by field_simp [hp_pos.ne']
      dsimp [d]
      linarith
  have hd_sum : ∑ i ∈ I, d i = 0 := by
    have h1 : ∑ i ∈ I, u = 1 := by
      rw [sum_const, nsmul_eq_mul]
      change k * (1 / k) = 1
      field_simp [hk.ne']
    have h2 : ∑ i ∈ I, p i * Real.log (p i) = -Real.log k := by
      have : ∑ i ∈ I, p i * Real.log (p i) = -(∑ i ∈ I, Real.negMulLog (p i)) := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [Real.negMulLog]; ring
      rw [this, hent]
    have h3 : ∑ i ∈ I, p i * Real.log u = -Real.log k := by
      rw [← sum_mul, hsum, one_mul]
      dsimp [u]
      rw [one_div, Real.log_inv]
    have hsplit : ∑ i ∈ I, d i =
        (∑ i ∈ I, u) - (∑ i ∈ I, p i) + (∑ i ∈ I, p i * Real.log (p i)) -
          (∑ i ∈ I, p i * Real.log u) := by
      simp only [d, sum_sub_distrib, sum_add_distrib]
    rw [hsplit, h1, hsum, h2, h3]
    ring
  have hd_zero : ∀ i ∈ I, d i = 0 := (sum_eq_zero_iff_of_nonneg hd_nonneg).mp hd_sum
  intro i hi
  by_contra hne
  have hd_i := hd_zero i hi
  rcases (hp i hi).eq_or_lt with hp0 | hp_pos
  · simp [d, ← hp0] at hd_i
    exact hu.ne' hd_i
  · have hratio_ne : u / p i ≠ 1 := by
      intro h1
      have : u = p i := (div_eq_one_iff_eq hp_pos.ne').mp h1
      exact hne this.symm
    have hlt := Real.log_lt_sub_one_of_pos (div_pos hu hp_pos) hratio_ne
    rw [Real.log_div hu.ne' hp_pos.ne'] at hlt
    have hmul := mul_lt_mul_of_pos_left hlt hp_pos
    have hrhs : p i * (u / p i - 1) = u - p i := by field_simp [hp_pos.ne']
    dsimp [d] at hd_i
    linarith

namespace IntegerBaseSystem

variable (S : IntegerBaseSystem)

/-! ### Main Lemma 3 (§8): `h = χ` implies `Z` is uniform on `[0, 1)` -/

theorem cellProb_eq_inv_pow_of_h_eq_chi (heq : S.h = S.chi) (n : ℕ) (k : Fin (S.b ^ n)) :
    S.cellProb n k = 1 / (S.b : ℝ) ^ n := by
  cases n with
  | zero =>
    have hk0 : k = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp (by simpa using k.isLt))
    subst hk0
    unfold cellProb cellInterval
    simpa using congrArg ENNReal.toReal S.fractLaw_Ico_zero_one
  | succ m =>
    have hn : 0 < m + 1 := Nat.succ_pos m
    have hnR : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hn
    have hlo : ((m + 1 : ℕ) : ℝ) * Real.log S.b ≤ S.partEntropy (m + 1) := by
      have h1 := S.h_le_partEntropy_div hn
      rw [heq, chi, le_div_iff₀ hnR] at h1
      linarith
    have hhi := S.partEntropy_le (m + 1)
    have hent_eq : S.partEntropy (m + 1) = Real.log (((univ : Finset (Fin (S.b ^ (m + 1)))).card : ℕ) : ℝ) := by
      have hcard : (((univ : Finset (Fin (S.b ^ (m + 1)))).card : ℕ) : ℝ) = (S.b : ℝ) ^ (m + 1) := by
        simp [Fintype.card_fin]
      rw [hcard, Real.log_pow]
      exact le_antisymm hhi hlo
    have hunif := eq_inv_card_of_sum_negMulLog_eq_log_card
      (univ : Finset (Fin (S.b ^ (m + 1)))) (S.cellProb (m + 1))
      (fun j _ => S.cellProb_nonneg (m + 1) j) (S.sum_cellProb (m + 1)) hent_eq k (mem_univ k)
    simpa [Fintype.card_fin] using hunif

theorem fractLaw_Ico_zero_div_pow_of_h_eq_chi (heq : S.h = S.chi) (n m : ℕ) (hm : m ≤ S.b ^ n) :
    S.fractLaw (Set.Ico (0 : ℝ) ((m : ℝ) / (S.b : ℝ) ^ n)) =
      ENNReal.ofReal ((m : ℝ) / (S.b : ℝ) ^ n) := by
  have hbn : (0 : ℝ) < (S.b : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr S.b_pos) n
  induction m with
  | zero => simp
  | succ m ih =>
    have hm_lt : m < S.b ^ n := Nat.lt_of_succ_le hm
    have hsplit : Set.Ico (0 : ℝ) (((m + 1 : ℕ) : ℝ) / (S.b : ℝ) ^ n) =
        Set.Ico (0 : ℝ) ((m : ℝ) / (S.b : ℝ) ^ n) ∪ S.cellInterval n ⟨m, hm_lt⟩ := by
      unfold cellInterval
      ext x
      simp only [Set.mem_Ico, Set.mem_union, Nat.cast_add, Nat.cast_one]
      constructor
      · intro ⟨h0, hhi⟩
        by_cases hx : x < (m : ℝ) / (S.b : ℝ) ^ n
        · exact Or.inl ⟨h0, hx⟩
        · exact Or.inr ⟨le_of_not_gt hx, hhi⟩
      · rintro (⟨h0, hx⟩ | ⟨hlo, hhi⟩)
        · refine ⟨h0, hx.trans ?_⟩
          exact div_lt_div_of_pos_right (by linarith) hbn
        · exact ⟨(div_nonneg (Nat.cast_nonneg m) hbn.le).trans hlo, hhi⟩
    have hdisj : Disjoint (Set.Ico (0 : ℝ) ((m : ℝ) / (S.b : ℝ) ^ n))
        (S.cellInterval n ⟨m, hm_lt⟩) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact not_lt_of_ge hx2.1 hx1.2
    rw [hsplit, measure_union hdisj measurableSet_Ico, ih hm_lt.le]
    have hcell : S.fractLaw (S.cellInterval n ⟨m, hm_lt⟩) =
        ENNReal.ofReal (1 / (S.b : ℝ) ^ n) := by
      have hne : S.fractLaw (S.cellInterval n ⟨m, hm_lt⟩) ≠ ⊤ := measure_ne_top _ _
      rw [← ENNReal.ofReal_toReal hne]
      exact congrArg ENNReal.ofReal (S.cellProb_eq_inv_pow_of_h_eq_chi heq n ⟨m, hm_lt⟩)
    rw [hcell, ← ENNReal.ofReal_add (div_nonneg (Nat.cast_nonneg _) hbn.le)
      (div_nonneg zero_le_one hbn.le)]
    congr 1
    push_cast
    ring

/-- **Main Lemma 3 (§8)**: If `h = χ = log b`, then `Z = {Y}` is uniformly distributed
on `[0, 1)`, i.e. `S.fractLaw = volume.restrict (Set.Ico 0 1)`. -/
theorem fractLaw_eq_volume_restrict_Ico_of_h_eq_chi (heq : S.h = S.chi) :
    S.fractLaw = volume.restrict (Set.Ico (0 : ℝ) 1) := by
  have hfull : S.fractLaw (Set.Ico (0 : ℝ) 1)ᶜ = 0 := by
    have h := measure_add_measure_compl (μ := S.fractLaw) (s := Set.Ico (0 : ℝ) 1) measurableSet_Ico
    rw [S.fractLaw_Ico_zero_one, measure_univ] at h
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa using h)
  have : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.restrict_apply measurableSet_Iic]
  by_cases hx0 : x < 0
  · have h1 : Set.Iic x ∩ Set.Ico (0 : ℝ) 1 = ∅ := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ico, Set.mem_empty_iff_false,
        iff_false, not_and]; intro hle h0; linarith
    have h2 : S.fractLaw (Set.Iic x) = 0 :=
      measure_mono_null (fun y hy => by
        simp only [Set.mem_compl_iff, Set.mem_Ico, not_and_or, not_le]
        exact Or.inl (lt_of_le_of_lt hy hx0)) hfull
    rw [h1, measure_empty, h2]
  · push Not at hx0
    by_cases hx1 : 1 ≤ x
    · have h1 : Set.Iic x ∩ Set.Ico (0 : ℝ) 1 = Set.Ico (0 : ℝ) 1 :=
        Set.inter_eq_right.mpr fun y hy => (hy.2.trans_le hx1).le
      have h2 : S.fractLaw (Set.Iic x) = 1 := by
        apply le_antisymm
        · calc S.fractLaw (Set.Iic x) ≤ S.fractLaw Set.univ := measure_mono (Set.subset_univ _)
            _ = 1 := measure_univ
        · rw [← S.fractLaw_Ico_zero_one]
          exact measure_mono fun y hy => (hy.2.trans_le hx1).le
      rw [h1, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, h2]
    · push Not at hx1
      have h1 : Set.Iic x ∩ Set.Ico (0 : ℝ) 1 = Set.Icc (0 : ℝ) x := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ico, Set.mem_Icc]
        exact ⟨fun ⟨h, h0, _⟩ => ⟨h0, h⟩, fun ⟨h0, h⟩ => ⟨h, h0, h.trans_lt hx1⟩⟩
      rw [h1, Real.volume_Icc, sub_zero]
      have hIic_eq : S.fractLaw (Set.Iic x) = S.fractLaw (Set.Icc (0 : ℝ) x) := by
        have h := measure_inter_add_sdiff (μ := S.fractLaw) (Set.Iic x)
          (t := Set.Ico (0 : ℝ) 1) measurableSet_Ico
        have hdiff0 : S.fractLaw (Set.Iic x \ Set.Ico (0 : ℝ) 1) = 0 :=
          measure_mono_null (fun _ hy => hy.2) hfull
        rw [hdiff0, add_zero, h1] at h
        exact h.symm
      rw [hIic_eq]
      have hne_top : S.fractLaw (Set.Icc (0 : ℝ) x) ≠ ⊤ := measure_ne_top _ _
      rw [← ENNReal.ofReal_toReal hne_top]
      congr 1
      -- Sandwich `(S.fractLaw (Icc 0 x)).toReal` within `1 / b^n` of `x` for every `n`.
      have hclose : ∀ n : ℕ, |(S.fractLaw (Set.Icc (0 : ℝ) x)).toReal - x| ≤ 1 / (S.b : ℝ) ^ n := by
        intro n
        have hbn : (0 : ℝ) < (S.b : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr S.b_pos) n
        let k : ℕ := ⌊(S.b : ℝ) ^ n * x⌋₊
        have hk_lt : k < S.b ^ n := by
          rw [Nat.floor_lt (mul_nonneg hbn.le hx0)]
          simpa [Nat.cast_pow] using mul_lt_mul_of_pos_left hx1 hbn
        have hkx_lo : (k : ℝ) / (S.b : ℝ) ^ n ≤ x := by
          rw [div_le_iff₀ hbn]
          have := Nat.floor_le (mul_nonneg hbn.le hx0)
          linarith
        have hkx_hi : x < ((k + 1 : ℕ) : ℝ) / (S.b : ℝ) ^ n := by
          rw [lt_div_iff₀ hbn]
          have := Nat.lt_floor_add_one ((S.b : ℝ) ^ n * x)
          push_cast; linarith
        have hmeas_lo : (k : ℝ) / (S.b : ℝ) ^ n ≤ (S.fractLaw (Set.Icc (0 : ℝ) x)).toReal := by
          have hsub : Set.Ico (0 : ℝ) ((k : ℝ) / (S.b : ℝ) ^ n) ⊆ Set.Icc (0 : ℝ) x :=
            fun y hy => ⟨hy.1, hy.2.le.trans hkx_lo⟩
          have hm := ENNReal.toReal_mono hne_top (measure_mono (μ := S.fractLaw) hsub)
          rw [S.fractLaw_Ico_zero_div_pow_of_h_eq_chi heq n k hk_lt.le,
            ENNReal.toReal_ofReal (div_nonneg (Nat.cast_nonneg _) hbn.le)] at hm
          exact hm
        have hmeas_hi : (S.fractLaw (Set.Icc (0 : ℝ) x)).toReal ≤
            ((k + 1 : ℕ) : ℝ) / (S.b : ℝ) ^ n := by
          have hsub : Set.Icc (0 : ℝ) x ⊆ Set.Ico (0 : ℝ) (((k + 1 : ℕ) : ℝ) / (S.b : ℝ) ^ n) :=
            fun y hy => ⟨hy.1, hy.2.trans_lt hkx_hi⟩
          have hm := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (μ := S.fractLaw) hsub)
          rw [S.fractLaw_Ico_zero_div_pow_of_h_eq_chi heq n (k + 1) hk_lt,
            ENNReal.toReal_ofReal (div_nonneg (Nat.cast_nonneg _) hbn.le)] at hm
          exact hm
        have hgap : ((k + 1 : ℕ) : ℝ) / (S.b : ℝ) ^ n - (k : ℝ) / (S.b : ℝ) ^ n =
            1 / (S.b : ℝ) ^ n := by
          push_cast; ring
        rw [abs_le]
        constructor <;> linarith
      have ht0 : Tendsto (fun n : ℕ => 1 / (S.b : ℝ) ^ n) atTop (𝓝 0) := by
        simpa [one_div, inv_pow, r] using tendsto_pow_atTop_nhds_zero_of_lt_one S.r_pos.le S.r_lt_one
      have habs0 : |(S.fractLaw (Set.Icc (0 : ℝ) x)).toReal - x| ≤ 0 :=
        le_of_tendsto_of_tendsto' tendsto_const_nhds ht0 hclose
      exact sub_eq_zero.mp (abs_nonpos_iff.mp habs0)

/-! ### Main Lemma 4 (§9): Uniform `Z` implies `L^∞` (and `L^2`) density for `X` -/

/-- If `Z = {Y}` is uniform on `[0, 1)`, then `Law(Y) ≤ volume`. -/
theorem scaledLaw_le_volume_of_fractLaw_uniform
    (hunif : S.fractLaw = volume.restrict (Set.Ico (0 : ℝ) 1)) :
    S.scaledLaw ≤ (volume : Measure ℝ) := by
  refine Measure.le_iff.mpr fun E hE => ?_
  let Ek : ℤ → Set ℝ := fun k => E ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1)
  have hEk_meas : ∀ k : ℤ, MeasurableSet (Ek k) := fun k => hE.inter measurableSet_Ico
  have hdisj : Pairwise (Function.onFun Disjoint Ek) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy1 hy2
    have hfl1 : ⌊y⌋ = k₁ := Int.floor_eq_iff.mpr hy1.2
    have hfl2 : ⌊y⌋ = k₂ := Int.floor_eq_iff.mpr hy2.2
    exact hne (hfl1.symm.trans hfl2)
  have hunion : (⋃ k : ℤ, Ek k) = E := by
    ext y
    simp only [Set.mem_iUnion, Ek, Set.mem_inter_iff, Set.mem_Ico]
    constructor
    · rintro ⟨_, hyE, _⟩; exact hyE
    · intro hyE; exact ⟨⌊y⌋, hyE, Int.floor_le y, Int.lt_floor_add_one y⟩
  have hstep : ∀ k : ℤ, S.scaledLaw (Ek k) ≤ volume (Ek k) := by
    intro k
    let Fk : Set ℝ := (fun z : ℝ => z + (k : ℝ)) ⁻¹' Ek k
    have hFk_meas : MeasurableSet Fk := (measurable_id.add measurable_const) (hEk_meas k)
    have hsub : Ek k ⊆ Int.fract ⁻¹' Fk := by
      intro y hy
      have hfl : ⌊y⌋ = k := Int.floor_eq_iff.mpr hy.2
      change Int.fract y + (k : ℝ) ∈ Ek k
      have hsum : Int.fract y + (k : ℝ) = y := by rw [Int.fract, hfl]; ring
      rwa [hsum]
    have hFk_sub : Fk ⊆ Set.Ico (0 : ℝ) 1 := by
      intro z hz
      have hmem : z + (k : ℝ) ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1) := hz.2
      exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have hmf : Measurable (Int.fract : ℝ → ℝ) := measurable_id.fract
    calc
      S.scaledLaw (Ek k) ≤ S.scaledLaw (Int.fract ⁻¹' Fk) := measure_mono hsub
      _ = S.fractLaw Fk := (Measure.map_apply hmf hFk_meas).symm
      _ = volume (Fk ∩ Set.Ico (0 : ℝ) 1) := by rw [hunif, Measure.restrict_apply hFk_meas]
      _ = volume Fk := by rw [Set.inter_eq_left.mpr hFk_sub]
      _ = volume (Ek k) := measure_preimage_add_right volume (k : ℝ) (Ek k)
  rw [← hunion, measure_iUnion hdisj hEk_meas, measure_iUnion hdisj hEk_meas]
  exact ENNReal.tsum_le_tsum hstep

/-- **Main Lemma 4 (§9)**: If `h = χ`, then `S.law` has an essentially bounded (`L^∞`)
Lebesgue probability density. -/
theorem hasEssentiallyBoundedDensity_of_h_eq_chi (heq : S.h = S.chi) :
    HasEssentiallyBoundedDensity S.law := by
  have hle : S.scaledLaw ≤ ((1 : ℝ≥0) : ℝ≥0∞) • (volume : Measure ℝ) := by
    simpa using S.scaledLaw_le_volume_of_fractLaw_uniform
      (S.fractLaw_eq_volume_restrict_Ico_of_h_eq_chi heq)
  have hY : HasEssentiallyBoundedDensity S.scaledLaw :=
    hasEssentiallyBoundedDensity_of_le_smul_volume hle
  rw [S.scaledLaw_eq_map_law] at hY
  have hc_ne : ((S.scale : ℝ) / S.b) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr S.scale_pos.ne') (Nat.cast_ne_zero.mpr S.b_pos.ne')
  exact hasEssentiallyBoundedDensity_of_map_mul hc_ne hY

/-! ### Main Lemma 5 (§10): Absolute continuity implies `h = χ` -/

theorem fractLaw_absolutelyContinuous_of_law_ac (hac : S.law ≪ volume) :
    S.fractLaw ≪ volume := by
  have hc_ne : ((S.scale : ℝ) / S.b) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr S.scale_pos.ne') (Nat.cast_ne_zero.mpr S.b_pos.ne')
  have hY_ac : S.scaledLaw ≪ volume := by
    rw [S.scaledLaw_eq_map_law]
    refine Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_
    rw [Measure.map_apply (by fun_prop) hs]
    apply hac
    have hmap := Real.map_volume_mul_left hc_ne
    have hpre0 : (volume.map (fun x : ℝ => ((S.scale : ℝ) / S.b) * x)) s = 0 := by
      rw [hmap, Measure.smul_apply, hs0, smul_zero]
    rwa [Measure.map_apply (by fun_prop) hs] at hpre0
  have hmf : Measurable (Int.fract : ℝ → ℝ) := measurable_id.fract
  refine Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_
  rw [fractLaw, Measure.map_apply hmf hs]
  apply hY_ac
  have hsub : Int.fract ⁻¹' s ⊆ ⋃ k : ℤ, (fun y : ℝ => y - (k : ℝ)) ⁻¹' s := by
    intro y hy
    refine Set.mem_iUnion.mpr ⟨⌊y⌋, ?_⟩
    change y - (⌊y⌋ : ℝ) ∈ s
    rwa [← Int.fract]
  refine measure_mono_null hsub (measure_iUnion_null fun k => ?_)
  have hshift : (fun y : ℝ => y - (k : ℝ)) = fun y => y + (-(k : ℝ)) := by
    ext y; ring
  rw [hshift, measure_preimage_add_right volume (-(k : ℝ)) s, hs0]

private theorem alpha_mul_negMulLog_div_le {α q r : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hq0 : 0 ≤ q) (hqα : q ≤ α) (hr0 : 0 ≤ r) (hrα : r ≤ 1 - α) :
    α * Real.negMulLog (q / α) ≤ Real.negMulLog (q + r) := by
  rcases hα1.eq_or_lt with rfl | hα_lt
  · have hr0' : r = 0 := le_antisymm (by linarith) hr0
    rw [hr0', add_zero, div_one, one_mul]
  · have h1α : 0 < 1 - α := by linarith
    have hcomb : α * (q / α) + (1 - α) * (r / (1 - α)) = q + r := by
      field_simp [hα0.ne', h1α.ne']
    have hj := Real.concaveOn_negMulLog.2 (Set.mem_Ici.mpr (div_nonneg hq0 hα0.le))
      (Set.mem_Ici.mpr (div_nonneg hr0 h1α.le)) hα0.le h1α.le (by ring : α + (1 - α) = 1)
    simp only [smul_eq_mul, hcomb] at hj
    have hr_nn : 0 ≤ (1 - α) * Real.negMulLog (r / (1 - α)) :=
      mul_nonneg h1α.le (Real.negMulLog_nonneg (div_nonneg hr0 h1α.le)
        ((div_le_one h1α).mpr hrα))
    linarith

/-- **Main Lemma 5 (§10)**: If `S.law ≪ volume`, then `h = χ = log b`. -/
theorem h_eq_chi_of_absolutelyContinuous (hac : S.law ≪ volume) : S.h = S.chi := by
  apply le_antisymm S.h_le_chi
  have hZ_ac : S.fractLaw ≪ volume := S.fractLaw_absolutelyContinuous_of_law_ac hac
  let f : ℝ → ℝ≥0∞ := S.fractLaw.rnDeriv volume
  have hf_meas : Measurable f := Measure.measurable_rnDeriv S.fractLaw volume
  have hwd : volume.withDensity f = S.fractLaw := Measure.withDensity_rnDeriv_eq _ _ hZ_ac
  have hf_lt_top : ∀ᵐ x ∂volume, f x < ⊤ := Measure.rnDeriv_lt_top S.fractLaw volume
  -- Show `(1 - ε) * S.chi ≤ S.h` for every `ε ∈ (0, 1)`.
  have hlower_eps : ∀ ε : ℝ, 0 < ε → ε < 1 → (1 - ε) * S.chi ≤ S.h := by
    intro ε hε0 hε1
    -- Choose `M ≥ 1` so that `S.fractLaw {x | f x ≤ M} ≥ 1 - ε`.
    let B : ℕ → Set ℝ := fun M => {x : ℝ | f x ≤ (M : ℝ≥0∞)}
    have hB_mono : Monotone B := fun M₁ M₂ hM x hx => by
      change f x ≤ (M₂ : ℝ≥0∞)
      exact hx.trans (Nat.cast_le.mpr hM)
    have hB_union : (⋃ M : ℕ, B M) = {x : ℝ | f x < ⊤} := by
      ext x
      simp only [Set.mem_iUnion, B, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨M, hM⟩
        exact lt_of_le_of_lt hM (ENNReal.natCast_lt_top M)
      · intro hlt
        obtain ⟨M, hM⟩ := exists_nat_ge (f x).toReal
        refine ⟨M, ?_⟩
        rw [← ENNReal.ofReal_toReal hlt.ne, ← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hM
    have hfull_fin : S.fractLaw {x : ℝ | f x < ⊤} = 1 := by
      have hnull : S.fractLaw {x : ℝ | f x < ⊤}ᶜ = 0 := by
        apply hZ_ac
        have : {x : ℝ | f x < ⊤}ᶜ = {x : ℝ | ¬ f x < ⊤} := rfl
        rw [this]
        exact ae_iff.mp hf_lt_top
      have hmeas : MeasurableSet {x : ℝ | f x < ⊤} := measurableSet_lt hf_meas measurable_const
      have hsum := measure_add_measure_compl (μ := S.fractLaw) hmeas
      rw [hnull, add_zero, measure_univ] at hsum
      exact hsum
    have htB : Tendsto (fun M : ℕ => S.fractLaw (B M)) atTop (𝓝 1) := by
      rw [← hfull_fin, ← hB_union]
      exact tendsto_measure_iUnion_atTop hB_mono
    have htB_real : Tendsto (fun M : ℕ => (S.fractLaw (B M)).toReal) atTop (𝓝 1) := by
      simpa only [Function.comp_def, ENNReal.toReal_one] using
        (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp htB
    have hev := (htB_real.eventually (Ioi_mem_nhds (by linarith : 1 - ε < 1))).and
      (eventually_ge_atTop 1)
    obtain ⟨M, hM_prob, hM1⟩ := hev.exists
    let A : Set ℝ := B M
    have hA_meas : MeasurableSet A := measurableSet_le hf_meas measurable_const
    let α : ℝ := (S.fractLaw A).toReal
    have hα_lo : 1 - ε < α := hM_prob
    have hα0 : 0 < α := by linarith
    have hα1 : α ≤ 1 := by
      have hle : S.fractLaw A ≤ 1 := by
        calc S.fractLaw A ≤ S.fractLaw Set.univ := measure_mono (Set.subset_univ _)
          _ = 1 := measure_univ
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    -- For every `n ≥ 1`, lower-bound `S.partEntropy n` via `A`.
    have hpart_lower : ∀ n : ℕ, 1 ≤ n →
        α * S.chi - α * Real.log ((M : ℝ) / α) / (n : ℝ) ≤ S.partEntropy n / (n : ℝ) := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hbn : (0 : ℝ) < (S.b : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr S.b_pos) n
      let q : Fin (S.b ^ n) → ℝ := fun k => (S.fractLaw (S.cellInterval n k ∩ A)).toReal
      let r_ : Fin (S.b ^ n) → ℝ := fun k => (S.fractLaw (S.cellInterval n k \ A)).toReal
      have hq_nn : ∀ k, 0 ≤ q k := fun _ => ENNReal.toReal_nonneg
      have hr_nn : ∀ k, 0 ≤ r_ k := fun _ => ENNReal.toReal_nonneg
      have hqr_eq : ∀ k, q k + r_ k = S.cellProb n k := fun k => by
        dsimp [q, r_, cellProb]
        rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
          measure_inter_add_sdiff _ hA_meas]
      have hq_le_α : ∀ k, q k ≤ α := fun k =>
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_right)
      have hr_le_1α : ∀ k, r_ k ≤ 1 - α := fun k => by
        have hcompl : (S.fractLaw Aᶜ).toReal = 1 - α := by
          have h := measure_add_measure_compl (μ := S.fractLaw) hA_meas
          rw [measure_univ] at h
          have hr := congrArg ENNReal.toReal h
          rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hr
          dsimp [α]; linarith
        rw [← hcompl]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun _ hx => hx.2)
      -- Density bound on `A`: `q k ≤ M / b^n`.
      have hq_bound : ∀ k, q k ≤ (M : ℝ) / (S.b : ℝ) ^ n := fun k => by
        dsimp [q]
        have hcell_meas : MeasurableSet (S.cellInterval n k) := measurableSet_Ico
        have hm : S.fractLaw (S.cellInterval n k ∩ A) ≤
            ENNReal.ofReal ((M : ℝ) / (S.b : ℝ) ^ n) := by
          rw [← hwd, withDensity_apply _ (hcell_meas.inter hA_meas)]
          calc
            ∫⁻ x in S.cellInterval n k ∩ A, f x ∂volume
                ≤ ∫⁻ _ in S.cellInterval n k ∩ A, (M : ℝ≥0∞) ∂volume :=
                  setLIntegral_mono' (hcell_meas.inter hA_meas) fun x hx => hx.2
            _ = (M : ℝ≥0∞) * volume (S.cellInterval n k ∩ A) := setLIntegral_const _ (M : ℝ≥0∞)
            _ ≤ (M : ℝ≥0∞) * volume (S.cellInterval n k) :=
                  mul_le_mul_right (measure_mono Set.inter_subset_left) _
            _ = ENNReal.ofReal ((M : ℝ) / (S.b : ℝ) ^ n) := by
                  unfold cellInterval
                  rw [Real.volume_Ico]
                  have hlen : (((k.val : ℝ) + 1) / (S.b : ℝ) ^ n - (k.val : ℝ) / (S.b : ℝ) ^ n) =
                      1 / (S.b : ℝ) ^ n := by ring
                  rw [hlen, ← ENNReal.ofReal_natCast,
                    ← ENNReal.ofReal_mul (Nat.cast_nonneg M)]
                  congr 1; ring
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
        rwa [ENNReal.toReal_ofReal (div_nonneg (Nat.cast_nonneg M) hbn.le)] at this
      -- Sum of `q k` equals `α`.
      have hq_sum : ∑ k : Fin (S.b ^ n), q k = α := by
        dsimp [q, α]
        rw [← ENNReal.toReal_sum (fun k _ => measure_ne_top _ _)]
        congr 1
        have hdisj : Set.PairwiseDisjoint (univ : Finset (Fin (S.b ^ n)))
            (fun k => S.cellInterval n k ∩ A) := by
          intro k₁ _ k₂ _ hne
          rw [Function.onFun, Set.disjoint_left]
          intro x hx1 hx2
          have h1 := S.cellIndex_preimage_eq_cellInterval n k₁
          have h2 := S.cellIndex_preimage_eq_cellInterval n k₂
          have hm1 : x ∈ S.cellIndex n ⁻¹' {k₁} ∩ Set.Ico 0 1 := h1.symm ▸ hx1.1
          have hm2 : x ∈ S.cellIndex n ⁻¹' {k₂} ∩ Set.Ico 0 1 := h2.symm ▸ hx2.1
          exact hne (hm1.1.symm.trans hm2.1)
        rw [← measure_biUnion_finset hdisj (fun k _ => measurableSet_Ico.inter hA_meas)]
        have hunion : (⋃ k ∈ (univ : Finset (Fin (S.b ^ n))), S.cellInterval n k ∩ A) =
            Set.Ico (0 : ℝ) 1 ∩ A := by
          ext x
          simp only [mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_inter_iff]
          constructor
          · rintro ⟨k, hxk, hxA⟩
            have hmem : x ∈ S.cellIndex n ⁻¹' {k} ∩ Set.Ico 0 1 :=
              (S.cellIndex_preimage_eq_cellInterval n k).symm ▸ hxk
            exact ⟨hmem.2, hxA⟩
          · rintro ⟨hxI, hxA⟩
            refine ⟨S.cellIndex n x, ?_, hxA⟩
            rw [← S.cellIndex_preimage_eq_cellInterval n (S.cellIndex n x)]
            exact ⟨rfl, hxI⟩
        rw [hunion]
        have hfull : S.fractLaw (Set.Ico (0 : ℝ) 1)ᶜ = 0 := by
          have h := measure_add_measure_compl (μ := S.fractLaw) (s := Set.Ico (0 : ℝ) 1)
            measurableSet_Ico
          rw [S.fractLaw_Ico_zero_one, measure_univ] at h
          exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa using h)
        have hsplit := measure_inter_add_sdiff (μ := S.fractLaw) A
          (t := Set.Ico (0 : ℝ) 1) measurableSet_Ico
        have hdiff0 : S.fractLaw (A \ Set.Ico (0 : ℝ) 1) = 0 :=
          measure_mono_null (fun _ hx => hx.2) hfull
        rw [hdiff0, add_zero, Set.inter_comm] at hsplit
        exact hsplit
      -- Pointwise lower bound on each term of `S.partEntropy n`.
      have hterm : ∀ k : Fin (S.b ^ n),
          q k * ((n : ℝ) * S.chi - Real.log ((M : ℝ) / α)) ≤
            Real.negMulLog (S.cellProb n k) := fun k => by
        have hconc : α * Real.negMulLog (q k / α) ≤ Real.negMulLog (S.cellProb n k) := by
          rw [← hqr_eq k]
          exact alpha_mul_negMulLog_div_le hα0 hα1 (hq_nn k) (hq_le_α k) (hr_nn k) (hr_le_1α k)
        refine le_trans ?_ hconc
        rcases (hq_nn k).eq_or_lt with hq0 | hq_pos
        · simp [← hq0]
        · have hlog : Real.log (q k / α) ≤ Real.log ((M : ℝ) / α) - (n : ℝ) * S.chi := by
            have hle : q k / α ≤ ((M : ℝ) / α) / (S.b : ℝ) ^ n := by
              have h1 := div_le_div_of_nonneg_right (hq_bound k) hα0.le
              have h2 : (M : ℝ) / (S.b : ℝ) ^ n / α = ((M : ℝ) / α) / (S.b : ℝ) ^ n := by ring
              linarith
            have hlg := Real.log_le_log (div_pos hq_pos hα0) hle
            rw [Real.log_div (div_pos hM_pos hα0).ne' hbn.ne', Real.log_pow] at hlg
            exact hlg
          have hmul : α * Real.negMulLog (q k / α) = -q k * Real.log (q k / α) := by
            rw [Real.negMulLog]
            field_simp [hα0.ne']
          rw [hmul]
          nlinarith
      have hsum_le : α * ((n : ℝ) * S.chi - Real.log ((M : ℝ) / α)) ≤ S.partEntropy n := by
        unfold partEntropy
        calc
          α * ((n : ℝ) * S.chi - Real.log ((M : ℝ) / α))
              = ∑ k : Fin (S.b ^ n), q k * ((n : ℝ) * S.chi - Real.log ((M : ℝ) / α)) := by
                rw [← sum_mul, hq_sum]
          _ ≤ ∑ k : Fin (S.b ^ n), Real.negMulLog (S.cellProb n k) :=
                sum_le_sum fun k _ => hterm k
      rw [le_div_iff₀ hn_pos]
      have : (α * S.chi - α * Real.log ((M : ℝ) / α) / (n : ℝ)) * (n : ℝ) =
          α * ((n : ℝ) * S.chi - Real.log ((M : ℝ) / α)) := by
        field_simp [hn_pos.ne']
      linarith
    have ht_lhs : Tendsto (fun n : ℕ => α * S.chi - α * Real.log ((M : ℝ) / α) / (n : ℝ))
        atTop (𝓝 (α * S.chi)) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_const_div_atTop_nhds_zero_nat (α * Real.log ((M : ℝ) / α)))
    have hα_chi : α * S.chi ≤ S.h :=
      le_of_tendsto_of_tendsto ht_lhs S.tendsto_partEntropy_div
        (eventually_ge_atTop 1 |>.mono hpart_lower)
    exact (mul_le_mul_of_nonneg_right hα_lo.le S.chi_pos.le).trans hα_chi
  -- Conclude `S.chi ≤ S.h` since `ε ∈ (0, 1)` is arbitrary.
  by_contra hlt
  push Not at hlt
  let ε : ℝ := min ((S.chi - S.h) / (2 * S.chi)) (1 / 2)
  have hε0 : 0 < ε := lt_min (div_pos (by linarith) (by linarith [S.chi_pos])) (by norm_num)
  have hε1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hε_le : ε ≤ (S.chi - S.h) / (2 * S.chi) := min_le_left _ _
  have hbound := hlower_eps ε hε0 hε1
  have hprod : ε * S.chi ≤ (S.chi - S.h) / 2 := by
    have h1 := mul_le_mul_of_nonneg_right hε_le S.chi_pos.le
    have h2 : (S.chi - S.h) / (2 * S.chi) * S.chi = (S.chi - S.h) / 2 := by
      field_simp [S.chi_pos.ne']
    linarith
  linarith

/-! ### Final integer-base characterization theorems (§11, ZERO external theorems) -/

/-- **Absolute continuity characterization for integer bases**: `S.law ≪ volume ↔ S.h = S.chi`. -/
theorem absolutelyContinuous_iff_h_eq_chi : S.law ≪ volume ↔ S.h = S.chi :=
  ⟨S.h_eq_chi_of_absolutelyContinuous,
    fun heq => (S.hasEssentiallyBoundedDensity_of_h_eq_chi heq).absolutelyContinuous⟩

/-- **Probability density characterization for integer bases**: `S.HasDensity ↔ S.h = S.chi`. -/
theorem hasDensity_iff_h_eq_chi : S.HasDensity ↔ S.h = S.chi :=
  S.hasDensity_iff_absolutelyContinuous.trans S.absolutelyContinuous_iff_h_eq_chi

/-- **`L^2` density characterization for integer bases**:
`HasSquareIntegrableDensity S.law ↔ S.h = S.chi`. -/
theorem hasSquareIntegrableDensity_iff_h_eq_chi :
    HasSquareIntegrableDensity S.law ↔ S.h = S.chi :=
  ⟨fun hL2 => S.h_eq_chi_of_absolutelyContinuous hL2.absolutelyContinuous',
    fun heq => (S.hasEssentiallyBoundedDensity_of_h_eq_chi heq).hasSquareIntegrableDensity⟩

/-- **`L^∞` density characterization for integer bases**:
`HasEssentiallyBoundedDensity S.law ↔ S.h = S.chi`. -/
theorem hasEssentiallyBoundedDensity_iff_h_eq_chi :
    HasEssentiallyBoundedDensity S.law ↔ S.h = S.chi :=
  ⟨fun hLinf => S.h_eq_chi_of_absolutelyContinuous hLinf.absolutelyContinuous,
    S.hasEssentiallyBoundedDensity_of_h_eq_chi⟩

/-- **Singularity characterization for integer bases** (combining with pure type):
`S.law ⟂ₘ volume ↔ S.h < S.chi`. -/
theorem singular_iff_h_lt_chi : S.law ⟂ₘ volume ↔ S.h < S.chi := by
  constructor
  · intro hsing
    have hne : S.h ≠ S.chi := by
      intro heq
      have hac : S.law ≪ volume := S.absolutelyContinuous_iff_h_eq_chi.mpr heq
      have hzero : S.law = 0 :=
        Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hac hsing
      have h1 : S.law Set.univ = 1 := measure_univ
      rw [hzero, Measure.coe_zero, Pi.zero_apply] at h1
      exact zero_ne_one h1
    exact lt_of_le_of_ne S.h_le_chi hne
  · intro hlt
    rcases S.law_pure_type with hac | hsing
    · exact absurd (S.absolutelyContinuous_iff_h_eq_chi.mp hac) hlt.ne
    · exact hsing

end IntegerBaseSystem

/-! ### Concrete verification example: fair `r = 1 / 2` Bernoulli convolution (§11) -/

/-- The fair two-score integer-base system at `r = 1 / 2` (`b = 2`, scores `{0, 1}`, equal weights). -/
def fairBernoulliHalf : IntegerBaseSystem where
  b := 2
  one_lt_b := by norm_num
  scores := bernoulliScores
  weights := fairBernoulliWeights

private def boolToBernoulliScore' : Bool ≃ bernoulliScores where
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

/-- `fairBernoulliHalf.law` equals `bernoulliConvolution (1 / 2)`. -/
theorem fairBernoulliHalf_law :
    fairBernoulliHalf.law = bernoulliConvolution (1 / 2) := by
  let μB : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ => fairBit.toMeasure)
  let Φ : (ℕ → Bool) → (ℕ → fairBernoulliHalf.scores) := fun ω j => boolToBernoulliScore' (ω j)
  have hΦ_meas : Measurable Φ :=
    measurable_pi_iff.mpr fun j => Measurable.of_discrete.comp (measurable_pi_apply j)
  have hmap_single : fairBit.toMeasure.map boolToBernoulliScore' = fairBernoulliWeights.toMeasure := by
    apply Measure.ext_of_singleton
    intro q
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    have hpre : boolToBernoulliScore' ⁻¹' {q} = {boolToBernoulliScore'.symm q} := by
      ext b; simp [Equiv.eq_symm_apply]
    rw [hpre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    unfold fairBernoulliWeights fairBit
    rw [PMF.ofFintype_apply, PMF.ofFintype_apply]
  have hmap_pi : μB.map Φ = fairBernoulliHalf.scoreMeasure := by
    apply Measure.eq_infinitePi
    intro s t ht
    rw [Measure.map_apply hΦ_meas (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
    have hpre : Φ ⁻¹' Set.pi (s : Set ℕ) t =
        Set.pi (s : Set ℕ) (fun i => boolToBernoulliScore' ⁻¹' t i) := by
      ext ω; rfl
    rw [hpre, Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
    refine prod_congr rfl fun i _ => ?_
    let ti : Set bernoulliScores := t i
    have hti : MeasurableSet ti := ht i
    change fairBit.toMeasure (boolToBernoulliScore' ⁻¹' ti) = fairBernoulliWeights.toMeasure ti
    rw [← Measure.map_apply Measurable.of_discrete hti, hmap_single]
  have hcomp : (fun ω : ℕ → Bool =>
      ∑' j : ℕ, (1 / 2 : ℝ) ^ j * if ω j then (1 : ℝ) else 0) =
      fairBernoulliHalf.randomSum ∘ Φ := by
    ext ω
    change _ = ∑' j : ℕ, fairBernoulliHalf.r ^ j * ((boolToBernoulliScore' (ω j) : ℚ) : ℝ)
    congr 1
    ext j
    cases ω j <;> simp [fairBernoulliHalf, IntegerBaseSystem.r, boolToBernoulliScore']
  unfold bernoulliConvolution
  rw [hcomp, ← Measure.map_map fairBernoulliHalf.measurable_randomSum hΦ_meas, hmap_pi]
  rfl

/-- Binary words of length `n` give distinct partial sums at `r = 1 / 2`. -/
theorem fairBernoulliHalf_prefixSum_injective (n : ℕ) :
    Function.Injective (fairBernoulliHalf.prefixSum n) := by
  induction n with
  | zero =>
    intro u v _
    funext j
    exact j.elim0
  | succ n ih =>
    intro u v huv
    have huvQ : (∑ j : Fin (n + 1), ((1 / 2 : ℚ)) ^ j.val * (u j : ℚ)) =
        ∑ j : Fin (n + 1), ((1 / 2 : ℚ)) ^ j.val * (v j : ℚ) := by
      apply Rat.cast_injective (α := ℝ)
      simpa [IntegerBaseSystem.prefixSum, fairBernoulliHalf, IntegerBaseSystem.r] using huv
    let d (w : Fin (n + 1) → bernoulliScores) (j : Fin (n + 1)) : ℤ :=
      if (w j : ℚ) = 0 then 0 else 1
    have hd_cast (w : Fin (n + 1) → bernoulliScores) (j : Fin (n + 1)) :
        (d w j : ℚ) = (w j : ℚ) := by
      have hq := (w j).2
      simp only [bernoulliScores, mem_insert, mem_singleton] at hq
      rcases hq with h0 | h1
      · simp [d, h0]
      · simp [d, h1]
    have hmul := congrArg (fun x : ℚ => x * (2 : ℚ) ^ n) huvQ
    have hterm (w : Fin (n + 1) → bernoulliScores) :
        (∑ j : Fin (n + 1), ((1 / 2 : ℚ)) ^ j.val * (w j : ℚ)) * (2 : ℚ) ^ n =
        ((∑ j : Fin (n + 1), (2 : ℤ) ^ (n - j.val) * d w j : ℤ) : ℚ) := by
      rw [sum_mul, Int.cast_sum]
      refine sum_congr rfl fun j _ => ?_
      have hj : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
      have hpow : (2 : ℚ) ^ n = (2 : ℚ) ^ (n - j.val) * (2 : ℚ) ^ j.val := by
        rw [← pow_add, Nat.sub_add_cancel hj]
      rw [one_div, inv_pow, hpow, ← hd_cast w j]
      push_cast
      field_simp
    rw [hterm u, hterm v] at hmul
    have hint : (∑ j : Fin (n + 1), (2 : ℤ) ^ (n - j.val) * d u j) =
        ∑ j : Fin (n + 1), (2 : ℤ) ^ (n - j.val) * d v j := Int.cast_injective hmul
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hint
    simp only [Fin.val_last, Nat.sub_self, pow_zero, one_mul, Fin.val_castSucc] at hint
    have hdvd : (2 : ℤ) ∣ (d u (Fin.last n) - d v (Fin.last n)) := by
      have hdiff : d u (Fin.last n) - d v (Fin.last n) =
          ∑ j : Fin n, (2 : ℤ) ^ (n - j.val) * (d v j.castSucc - d u j.castSucc) := by
        have hsub : (∑ j : Fin n, (2 : ℤ) ^ (n - j.val) * d v j.castSucc) -
            (∑ j : Fin n, (2 : ℤ) ^ (n - j.val) * d u j.castSucc) =
            ∑ j : Fin n, (2 : ℤ) ^ (n - j.val) * (d v j.castSucc - d u j.castSucc) := by
          rw [← sum_sub_distrib]
          exact sum_congr rfl fun _ _ => by ring
        linarith
      rw [hdiff]
      refine dvd_sum fun j _ => ?_
      have hpos_sub : 1 ≤ n - j.val := by have := j.isLt; omega
      exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    have hd_eq : d u (Fin.last n) = d v (Fin.last n) := by
      have hu01 : d u (Fin.last n) = 0 ∨ d u (Fin.last n) = 1 := by dsimp [d]; split_ifs <;> simp
      have hv01 : d v (Fin.last n) = 0 ∨ d v (Fin.last n) = 1 := by dsimp [d]; split_ifs <;> simp
      rcases hu01 with h1 | h1 <;> rcases hv01 with h2 | h2 <;> simp [h1, h2] at hdvd ⊢
    have hlast : u (Fin.last n) = v (Fin.last n) := by
      apply Subtype.ext
      rw [← hd_cast u, ← hd_cast v, hd_eq]
    have hpref : fairBernoulliHalf.prefixSum n (fun j => u j.castSucc) =
        fairBernoulliHalf.prefixSum n (fun j => v j.castSucc) := by
      change (∑ j : Fin (n + 1), fairBernoulliHalf.r ^ j.val * ((u j : ℚ) : ℝ)) =
        ∑ j : Fin (n + 1), fairBernoulliHalf.r ^ j.val * ((v j : ℚ) : ℝ) at huv
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, hlast] at huv
      exact add_right_cancel huv
    have hinit := ih hpref
    funext j
    refine Fin.lastCases hlast (fun i => congrFun hinit i) j

/-- For the fair `r = 1 / 2` Bernoulli convolution, `h = χ = log 2`. -/
theorem fairBernoulliHalf_h_eq_chi : fairBernoulliHalf.h = fairBernoulliHalf.chi := by
  have hpref_ent : ∀ n : ℕ, fairBernoulliHalf.prefixEntropy n = (n : ℝ) * Real.log 2 := by
    intro n
    classical
    have hinj := fairBernoulliHalf_prefixSum_injective n
    have hw : ∀ w : Fin n → fairBernoulliHalf.scores,
        fairBernoulliHalf.wordWeight n w = (1 / 2 : ℝ) ^ n := fun w => by
      let w' : Fin n → bernoulliScores := w
      change ∏ j : Fin n, (fairBernoulliWeights (w' j)).toReal = (1 / 2 : ℝ) ^ n
      have h1 : ∀ q : bernoulliScores, (fairBernoulliWeights q).toReal = 1 / 2 := fun q => by
        unfold fairBernoulliWeights
        rw [PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
      simp_rw [h1]
      simp
    have hmass : ∀ w : Fin n → fairBernoulliHalf.scores,
        fairBernoulliHalf.prefixMass n (fairBernoulliHalf.prefixSum n w) = (1 / 2 : ℝ) ^ n := by
      intro w
      unfold IntegerBaseSystem.prefixMass
      have hfilt : (univ.filter fun u : Fin n → fairBernoulliHalf.scores =>
          fairBernoulliHalf.prefixSum n u = fairBernoulliHalf.prefixSum n w) = {w} := by
        ext u; simp only [mem_filter, mem_univ, true_and, mem_singleton]; exact hinj.eq_iff
      rw [hfilt, sum_singleton, hw w]
    have hcard : (fairBernoulliHalf.prefixValues n).card = 2 ^ n := by
      unfold IntegerBaseSystem.prefixValues
      rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fun, Fintype.card_fin]
      change (Fintype.card bernoulliScores) ^ n = 2 ^ n
      rw [Fintype.card_coe, card_bernoulliScores]
    unfold IntegerBaseSystem.prefixEntropy
    have hterm : ∀ x ∈ fairBernoulliHalf.prefixValues n,
        Real.negMulLog (fairBernoulliHalf.prefixMass n x) =
          Real.negMulLog ((1 / 2 : ℝ) ^ n) := by
      intro x hx
      obtain ⟨w, _, rfl⟩ := mem_image.mp hx
      rw [hmass w]
    rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, hcard, Real.negMulLog, Real.log_pow,
      one_div, Real.log_inv]
    push_cast
    have hpow : (2 : ℝ) ^ n * (2⁻¹ : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    have : (2 : ℝ) ^ n * (-((2⁻¹ : ℝ) ^ n) * ((n : ℝ) * -Real.log 2)) =
        ((2 : ℝ) ^ n * (2⁻¹ : ℝ) ^ n) * ((n : ℝ) * Real.log 2) := by ring
    rw [this, hpow, one_mul]
  have hconst : ∀ᶠ n : ℕ in atTop, fairBernoulliHalf.prefixEntropy n / (n : ℝ) = Real.log 2 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hpref_ent n]
    field_simp [hnR]
  have ht : Tendsto (fun n : ℕ => fairBernoulliHalf.prefixEntropy n / (n : ℝ))
      atTop (𝓝 (Real.log 2)) :=
    tendsto_const_nhds.congr' (hconst.mono fun _ h => h.symm)
  have hh : fairBernoulliHalf.h = Real.log 2 :=
    tendsto_nhds_unique fairBernoulliHalf.tendsto_prefixEntropy_div ht
  rw [hh]
  rfl

/-- Concrete verification: the fair `r = 1 / 2` Bernoulli convolution has an `L^∞` density
(no external theorems needed). -/
theorem bernoulli_half_hasEssentiallyBoundedDensity :
    HasEssentiallyBoundedDensity (bernoulliConvolution (1 / 2)) := by
  rw [← fairBernoulliHalf_law]
  exact fairBernoulliHalf.hasEssentiallyBoundedDensity_iff_h_eq_chi.mpr fairBernoulliHalf_h_eq_chi

/-- Concrete verification: the fair `r = 1 / 2` Bernoulli convolution has an `L^2` density
(no external theorems needed). -/
theorem bernoulli_half_hasSquareIntegrableDensity :
    HasSquareIntegrableDensity (bernoulliConvolution (1 / 2)) := by
  rw [← fairBernoulliHalf_law]
  exact fairBernoulliHalf.hasSquareIntegrableDensity_iff_h_eq_chi.mpr fairBernoulliHalf_h_eq_chi

end
end RationalSelfSimilarMeasures
