import RationalSelfSimilarMeasures.PrefixDensity
import RationalSelfSimilarMeasures.FiberBound

/-! The persistent residue of a prefix, and the entropy inequality (3). -/

open scoped NNReal ENNReal
open MeasureTheory Finset Filter Topology

namespace RationalSelfSimilarMeasures.System

noncomputable section

variable (S : System)

/-- Two prefix values belong to the same residue class after integerization. -/
def SamePrefixResidue (n : ℕ) (s t : ℝ) : Prop :=
  ∃ k : ℤ, (S.scale : ℝ) * (s - t) = S.r ^ n * (k : ℝ)

theorem samePrefixResidue_refl (n : ℕ) (s : ℝ) : S.SamePrefixResidue n s s :=
  ⟨0, by simp⟩

theorem samePrefixResidue_symm {n : ℕ} {s t : ℝ}
    (h : S.SamePrefixResidue n s t) : S.SamePrefixResidue n t s := by
  obtain ⟨k, hk⟩ := h
  refine ⟨-k, ?_⟩
  rw [Int.cast_neg, mul_neg, ← hk, ← mul_neg, neg_sub]

theorem samePrefixResidue_trans {n : ℕ} {s t u : ℝ}
    (h₁ : S.SamePrefixResidue n s t) (h₂ : S.SamePrefixResidue n t u) :
    S.SamePrefixResidue n s u := by
  obtain ⟨j, hj⟩ := h₁
  obtain ⟨k, hk⟩ := h₂
  refine ⟨j + k, ?_⟩
  rw [Int.cast_add, mul_add, ← hj, ← hk]
  ring

/-- The longer finite sum determines the residue of every shorter prefix. -/
theorem samePrefixResidue_of_combine_eq {n m : ℕ} {s t u v : ℝ}
    (hs : s ∈ S.prefixValues n) (ht : t ∈ S.prefixValues m)
    (hu : u ∈ S.prefixValues n) (hv : v ∈ S.prefixValues m)
    (he : S.combine n (s, t) = S.combine n (u, v)) : S.SamePrefixResidue n s u := by
  obtain ⟨k, hk⟩ := S.scaled_tail_difference (mem_product.mpr ⟨hs, ht⟩)
    (mem_product.mpr ⟨hu, hv⟩) he
  refine ⟨-k, ?_⟩
  simp only [Int.cast_neg, ← hk, combine] at he ⊢
  linear_combination (S.scale : ℝ) * he

variable {τ : Type} [Fintype τ] [DecidableEq τ]

omit [Fintype τ] [DecidableEq τ] in
/-- A function of the prefix residue can also be read from a longer
partial sum. -/
theorem exists_label_of_combine {n m : ℕ} (a : ℝ → τ)
    (ha : ∀ s u, S.SamePrefixResidue n s u → a s = a u) :
    ∃ b : ℝ → τ, ∀ s ∈ S.prefixValues n, ∀ t ∈ S.prefixValues m,
      a s = b (S.combine n (s, t)) := by
  classical
  let pred (v : ℝ) (s : ℝ) :=
    s ∈ S.prefixValues n ∧ ∃ t ∈ S.prefixValues m, S.combine n (s, t) = v
  let b (v : ℝ) : τ := if h : ∃ s, pred v s then a h.choose else a 0
  refine ⟨b, fun s hs t ht => ?_⟩
  have he : ∃ u, pred (S.combine n (s, t)) u := ⟨s, hs, t, ht, rfl⟩
  rw [show b (S.combine n (s, t)) = _ from dif_pos he]
  obtain ⟨hu, v, hv, hv'⟩ := he.choose_spec
  exact ha s he.choose (S.samePrefixResidue_of_combine_eq hs ht hu hv hv'.symm)

/-- The joint density of a finite label of the prefix and the infinite sum. -/
def labelDensity (n : ℕ) (a : ℝ → τ) (j : τ) (x : ℝ) : ℝ :=
  ∑ s ∈ (S.prefixValues n).filter (fun s => a s = j), (S.jointDensity n s x : ℝ)

/-- Conditional entropy of the finite residue label given the infinite sum. -/
def labelEntropy (n : ℕ) (a : ℝ → τ) : ℝ :=
  ∫ x, massEntropy (univ : Finset τ) (fun j => S.labelDensity n a j x) ∂volume

omit [Fintype τ] in
theorem labelDensity_nonneg (n : ℕ) (a : ℝ → τ) (j : τ) (x : ℝ) :
    0 ≤ S.labelDensity n a j x := sum_nonneg fun _ _ => NNReal.coe_nonneg _

theorem measurable_labelEntropy_integrand (n : ℕ) (a : ℝ → τ) :
    Measurable (fun x => massEntropy (univ : Finset τ) (fun j => S.labelDensity n a j x)) := by
  have hh (j : τ) : Measurable (S.labelDensity n a j) :=
    measurable_fun_sum _ (fun s _ => (S.measurable_jointDensity n s).coe_nnreal_real)
  exact measurable_fun_sum _ fun j _ => (hh j).mul
    (((measurable_fun_sum _ (fun k _ => hh k)).div (hh j)).log)

theorem integrable_labelEntropy (h : S.law ≪ volume) (n : ℕ) (a : ℝ → τ) :
    Integrable (fun x => massEntropy (univ : Finset τ) (fun j => S.labelDensity n a j x))
      volume := by
  refine (S.integrable_posteriorEntropy h n).mono'
    (S.measurable_labelEntropy_integrand n a).aestronglyMeasurable ?_
  refine ae_of_all _ fun x => ?_
  have hp (s : ℝ) (_ : s ∈ S.prefixValues n) : 0 ≤ (S.jointDensity n s x : ℝ) :=
    NNReal.coe_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg
    (massEntropy_nonneg _ _ fun j _ => S.labelDensity_nonneg n a j x),
    massEntropy_fibers _ (univ : Finset τ) a _ (fun _ _ => mem_univ _) hp]
  exact le_add_of_nonneg_right (sum_nonneg fun j _ =>
    massEntropy_nonneg _ _ fun s hs => hp s (mem_filter.mp hs).1)

private def row (n m : ℕ) (x s v : ℝ) : ℝ :=
  ∑ t ∈ (S.prefixValues m).filter (fun t => S.combine n (s, t) = v),
    S.prefixMass n s * (S.r ^ n)⁻¹ * (S.jointDensity m t ((S.affineEquiv n s).symm x) : ℝ)

private theorem row_nonneg (n m : ℕ) (x s v : ℝ) : 0 ≤ S.row n m x s v :=
  sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (S.prefixMass_nonneg n s)
    (inv_nonneg.mpr (pow_nonneg S.r_pos.le _))) (NNReal.coe_nonneg _)

private theorem coe_jointDensity (n : ℕ) (s x : ℝ) :
    (S.jointDensity n s x : ℝ) =
      S.prefixMass n s * ((S.r ^ n)⁻¹ * (S.density ((S.affineEquiv n s).symm x) : ℝ)) := by
  simp only [jointDensity, affineDensity, NNReal.coe_mul, Real.coe_toNNReal _ (S.prefixMass_nonneg n s),
    Real.coe_toNNReal _ (inv_pos.mpr (pow_pos S.r_pos n)).le]

private theorem affineEquiv_symm_combine (n m : ℕ) (s t x : ℝ) :
    (S.affineEquiv m t).symm ((S.affineEquiv n s).symm x) =
      (S.affineEquiv (n + m) (S.combine n (s, t))).symm x := by
  change ((x - s) / S.r ^ n - t) / S.r ^ m = (x - (s + S.r ^ n * t)) / S.r ^ (n + m)
  rw [pow_add]
  field_simp [(pow_pos S.r_pos n).ne', (pow_pos S.r_pos m).ne']
  ring

private theorem sum_row_column (n m : ℕ) (x v : ℝ) :
    ∑ s ∈ S.prefixValues n, S.row n m x s v = S.jointDensity (n + m) v x := by
  classical
  let U := S.prefixValues n
  let V := S.prefixValues m
  have hterm (s t : ℝ) (ht : S.combine n (s, t) = v) :
      S.prefixMass n s * (S.r ^ n)⁻¹ * (S.jointDensity m t ((S.affineEquiv n s).symm x) : ℝ) =
        S.prefixMass n s * S.prefixMass m t *
          ((S.r ^ (n + m))⁻¹ * (S.density ((S.affineEquiv (n + m) v).symm x) : ℝ)) := by
    rw [S.coe_jointDensity, S.affineEquiv_symm_combine, ht, pow_add]
    field_simp [(pow_pos S.r_pos n).ne', (pow_pos S.r_pos m).ne']
  unfold row
  simp_rw [sum_congr rfl (fun t ht => hterm _ t (mem_filter.mp ht).2)]
  simp_rw [← sum_mul]
  rw [S.coe_jointDensity, S.prefixMass_add]
  congr 1
  simp only [sum_filter, sum_product]

private theorem map_symm_affine_volume (n : ℕ) (s : ℝ) :
    (volume : Measure ℝ).map (S.affineEquiv n s).symm =
      ENNReal.ofReal (S.r ^ n) • (volume : Measure ℝ) := by
  let e := S.affineEquiv n s
  have hs : (volume : Measure ℝ).map e = ENNReal.ofReal (S.r ^ n)⁻¹ • (volume : Measure ℝ) :=
    S.affinePart_volume n s
  have he := congrArg (fun ν : Measure ℝ => ν.map e.symm) hs
  rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id,
    Measure.map_smul] at he
  have hr := pow_pos S.r_pos n
  nth_rw 2 [he]
  rw [smul_smul, ← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne',
    ENNReal.ofReal_one, one_smul]

private theorem row_total (h : S.law ≪ volume) (n m : ℕ) (s : ℝ)
    (hs : s ∈ S.prefixValues n) :
    ∀ᵐ x ∂(volume : Measure ℝ),
      ∑ v ∈ S.prefixValues (n + m), S.row n m x s v = (S.jointDensity n s x : ℝ) := by
  have hm := S.ae_sum_jointDensity h m
  have hmap : (volume : Measure ℝ).map (S.affineEquiv n s).symm ≪ volume := by
    rw [S.map_symm_affine_volume]
    exact Measure.smul_absolutelyContinuous
  have hm' := hmap.ae_le hm
  have hB : MeasurableSet {y | ∑ t ∈ S.prefixValues m, S.jointDensity m t y = S.density y} :=
    measurableSet_eq_fun (measurable_fun_sum _ fun t _ => S.measurable_jointDensity m t)
      S.measurable_density
  filter_upwards [(ae_map_iff (S.affineEquiv n s).symm.measurable.aemeasurable hB).mp hm']
    with x hx
  unfold row
  rw [sum_fiberwise_of_maps_to (fun t ht =>
    by rw [S.prefixValues_add]; exact mem_image_of_mem _ (mem_product.mpr ⟨hs, ht⟩))]
  rw [← mul_sum, S.coe_jointDensity]
  have he := congrArg (fun q : ℝ≥0 => (q : ℝ)) hx
  push_cast at he
  rw [he, mul_assoc]

private theorem row_entropy (n m : ℕ) (x s : ℝ) (hs : s ∈ S.prefixValues n) :
    massEntropy (S.prefixValues (n + m)) (S.row n m x s) =
      S.prefixMass n s * (S.r ^ n)⁻¹ *
        massEntropy (S.prefixValues m) (fun t => (S.jointDensity m t ((S.affineEquiv n s).symm x) : ℝ)) := by
  unfold row
  rw [massEntropy_injective_image _ _ (fun t => S.combine n (s, t)) _
    (fun t ht => by rw [S.prefixValues_add]; exact mem_image_of_mem _ (mem_product.mpr ⟨hs, ht⟩))
    (fun t _ u _ he => by
      have hr := (pow_pos S.r_pos n).ne'
      exact mul_left_cancel₀ hr ((add_right_inj (a := s)).mp he))
    (fun _ _ => mul_nonneg (mul_nonneg (S.prefixMass_nonneg n s) (inv_nonneg.mpr
      (pow_nonneg S.r_pos.le _))) (NNReal.coe_nonneg _))]
  exact massEntropy_scale _ _ _

private theorem row_entropy_integral (h : S.law ≪ volume) (n m : ℕ) {s : ℝ}
    (hs : s ∈ S.prefixValues n) :
    Integrable (fun x => massEntropy (S.prefixValues (n + m)) (S.row n m x s)) volume ∧
      (∫ x, massEntropy (S.prefixValues (n + m)) (S.row n m x s) ∂volume) =
        S.prefixMass n s * S.posteriorEntropy m := by
  let E (x : ℝ) := massEntropy (S.prefixValues m) (fun t => (S.jointDensity m t x : ℝ))
  have hE : Measurable E := by
    unfold E massEntropy
    exact measurable_fun_sum _ fun t _ => (S.measurable_jointDensity m t).coe_nnreal_real.mul
      (((measurable_fun_sum _ fun u _ => (S.measurable_jointDensity m u).coe_nnreal_real).div
        (S.measurable_jointDensity m t).coe_nnreal_real).log)
  let e := S.affineEquiv n s
  have hpos := pow_pos S.r_pos n
  have hint : Integrable E (volume.map e.symm) := by
    rw [show volume.map e.symm = _ from S.map_symm_affine_volume n s]
    exact (S.integrable_posteriorEntropy h m).smul_measure ENNReal.ofReal_ne_top
  have hint' := (integrable_map_measure hE.aestronglyMeasurable e.symm.measurable.aemeasurable).mp hint
  simp_rw [S.row_entropy n m _ _ hs]
  constructor
  · exact hint'.const_mul _
  · rw [integral_const_mul]
    change S.prefixMass n s * (S.r ^ n)⁻¹ * (∫ x, E (e.symm x) ∂volume) = _
    rw [← integral_map e.symm.measurable.aemeasurable hE.aestronglyMeasurable,
      show volume.map e.symm = _ from S.map_symm_affine_volume n s,
      integral_smul_measure, ENNReal.toReal_ofReal hpos.le, smul_eq_mul, ← mul_assoc,
      mul_assoc (S.prefixMass n s), inv_mul_cancel₀ hpos.ne', mul_one]
    rfl

/-- Adding a block after a prefix increases the posterior entropy by at least
the conditional entropy of any finite label determined by its persistent residue. -/
theorem posteriorEntropy_increment (h : S.law ≪ volume) (n m : ℕ) (a : ℝ → τ)
    (ha : ∀ s u, S.SamePrefixResidue n s u → a s = a u) :
    S.labelEntropy n a + S.posteriorEntropy m ≤ S.posteriorEntropy (n + m) := by
  classical
  obtain ⟨b, hb⟩ := S.exists_label_of_combine (m := m) a ha
  let I := S.prefixValues n
  let J := S.prefixValues (n + m)
  let F (x : ℝ) := ∑ s ∈ I, massEntropy J (S.row n m x s)
  have hf (s : ℝ) (hs : s ∈ I) :=
    S.row_entropy_integral h n m hs
  have hrow_ae : ∀ᵐ x ∂(volume : Measure ℝ), ∀ s ∈ I,
      ∑ v ∈ J, S.row n m x s v = (S.jointDensity n s x : ℝ) := by
    have hh : ∀ᵐ x ∂(volume : Measure ℝ), ∀ (s : I),
        ∑ v ∈ J, S.row n m x s.val v = (S.jointDensity n s.val x : ℝ) :=
      ae_all_iff.mpr fun s => S.row_total h n m s.val s.property
    exact hh.mono fun _ hx s hs => hx ⟨s, hs⟩
  have hz (x s v : ℝ) (hs : s ∈ I) (_ : v ∈ J) (he : a s ≠ b v) : S.row n m x s v = 0 :=
    sum_eq_zero fun t ht => (he ((hb s hs t (mem_filter.mp ht).1).trans
      (congrArg b (mem_filter.mp ht).2))).elim
  have hineq : ∀ᵐ x ∂(volume : Measure ℝ),
      massEntropy univ (fun j => S.labelDensity n a j x) + F x ≤
        massEntropy J (fun v => (S.jointDensity (n + m) v x : ℝ)) := by
    filter_upwards [hrow_ae] with x hx
    have he := massEntropy_shared_label I J (univ : Finset τ) (S.row n m x) a b
      (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) (fun s _ v _ => S.row_nonneg n m x s v)
      (fun s hs v hv hv' => hz x s v hs hv hv')
    have hrows (j : τ) : (∑ s ∈ I.filter (fun s => a s = j), ∑ v ∈ J, S.row n m x s v) =
        S.labelDensity n a j x :=
      sum_congr rfl fun s hs => hx s (mem_filter.mp hs).1
    have hcol (v : ℝ) : (∑ s ∈ I, S.row n m x s v) = (S.jointDensity (n + m) v x : ℝ) :=
      S.sum_row_column n m x v
    simp only [hrows, hcol] at he
    exact he
  have hF : Integrable F volume := integrable_finsetSum _ fun s hs => (hf s hs).1
  have hi := integral_mono_ae ((S.integrable_labelEntropy h n a).add hF)
    (S.integrable_posteriorEntropy h (n + m)) hineq
  change (∫ x, massEntropy univ (fun j => S.labelDensity n a j x) + F x ∂volume) ≤
    S.posteriorEntropy (n + m) at hi
  rw [integral_add (S.integrable_labelEntropy h n a) hF] at hi
  unfold F at hi
  rw [integral_finsetSum _ (fun s hs => (hf s hs).1)] at hi
  have hsum : (∑ s ∈ I, ∫ x, massEntropy J (S.row n m x s) ∂volume) =
      ∑ s ∈ I, S.prefixMass n s * S.posteriorEntropy m :=
    sum_congr rfl fun s hs => (hf s hs).2
  rw [hsum, ← sum_mul, S.sum_prefixMass, one_mul] at hi
  exact hi

theorem labelEntropy_nonneg (n : ℕ) (a : ℝ → τ) : 0 ≤ S.labelEntropy n a :=
  integral_nonneg fun x => massEntropy_nonneg _ _ fun j _ => S.labelDensity_nonneg n a j x

theorem posteriorEntropy_nonneg (n : ℕ) : 0 ≤ S.posteriorEntropy n :=
  integral_nonneg fun _ => massEntropy_nonneg _ _ fun _ _ => NNReal.coe_nonneg _

/-- Equation (3), tested on any finite-valued function of the persistent residue. -/
theorem labelEntropy_le_rate (h : S.law ≪ volume) {n : ℕ} (hn : 0 < n) (a : ℝ → τ)
    (ha : ∀ s u, S.SamePrefixResidue n s u → a s = a u) :
    S.labelEntropy n a ≤ (n : ℝ) * (S.h - S.chi) := by
  have hiter (k : ℕ) : (k : ℝ) * S.labelEntropy n a ≤ S.posteriorEntropy (k * n) := by
    induction k with
    | zero => simpa using S.posteriorEntropy_nonneg 0
    | succ k ih =>
      rw [Nat.succ_mul, Nat.cast_succ, add_mul, one_mul]
      have he := S.posteriorEntropy_increment h n (k * n) a ha
      rw [Nat.add_comm n (k * n)] at he
      have hihi := add_le_add (le_refl (S.labelEntropy n a)) ih
      linarith
  have he (k : ℕ) : S.posteriorEntropy (k * n) =
      S.prefixEntropy (k * n) - ((k * n : ℕ) : ℝ) * S.chi := by
    linarith [S.prefixEntropy_sub_posteriorEntropy h (k * n)]
  have hseq : Tendsto (fun k : ℕ => k * n) atTop atTop :=
    tendsto_atTop_mono (fun k => by simpa using Nat.mul_le_mul_left k hn) tendsto_id
  have hlim := S.tendsto_prefixEntropy_div.comp hseq
  have hle : S.labelEntropy n a / (n : ℝ) + S.chi ≤ S.h := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
    have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hkN : 0 < ((k * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (Nat.zero_lt_of_lt hk) hn)
    apply (le_div_iff₀ hkN).mpr
    have hh := hiter k
    rw [he] at hh
    push_cast at hh ⊢
    calc
      _ = (k : ℝ) * S.labelEntropy n a + ((k : ℝ) * n) * S.chi := by
        field_simp [hnR.ne']
      _ ≤ _ := by linarith
  have hnp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  simpa [mul_comm] using (div_le_iff₀ hnp).mp (le_sub_iff_add_le.mpr hle)

private def prefixResidueSetoid (n : ℕ) : Setoid (S.prefixValues n) where
  r s t := S.SamePrefixResidue n s.val t.val
  iseqv := ⟨fun s => S.samePrefixResidue_refl n s.val,
    fun h => S.samePrefixResidue_symm h, fun h₁ h₂ => S.samePrefixResidue_trans h₁ h₂⟩

/-- The classes represented among the finitely many length-`n` partial sums. -/
def PrefixResidues (n : ℕ) := Quotient (S.prefixResidueSetoid n)

instance (n : ℕ) : Fintype (S.PrefixResidues n) :=
  Fintype.ofFinite (Quotient (S.prefixResidueSetoid n))

instance (n : ℕ) : DecidableEq (S.PrefixResidues n) := Classical.decEq _

/-- Class of the scaled real value modulo the prefix contraction scale.
The extra value extends the map off the represented classes. -/
def prefixResidue (n : ℕ) (s : ℝ) : Option (S.PrefixResidues n) :=
  open Classical in
  if h : ∃ t : S.prefixValues n, S.SamePrefixResidue n s t.val then
    some (Quotient.mk (S.prefixResidueSetoid n) h.choose)
  else none

theorem prefixResidue_eq_of_same {n : ℕ} {s u : ℝ}
    (he : S.SamePrefixResidue n s u) : S.prefixResidue n s = S.prefixResidue n u := by
  classical
  by_cases hs : ∃ t : S.prefixValues n, S.SamePrefixResidue n s t.val
  · have hu : ∃ t : S.prefixValues n, S.SamePrefixResidue n u t.val :=
      ⟨hs.choose, S.samePrefixResidue_trans (S.samePrefixResidue_symm he) hs.choose_spec⟩
    unfold prefixResidue
    rw [dif_pos hs, dif_pos hu]
    apply congrArg some
    apply Quotient.sound
    exact S.samePrefixResidue_trans (S.samePrefixResidue_symm hs.choose_spec)
      (S.samePrefixResidue_trans he hu.choose_spec)
  · have hu : ¬ ∃ t : S.prefixValues n, S.SamePrefixResidue n u t.val := by
      rintro ⟨t, ht⟩
      exact hs ⟨t, S.samePrefixResidue_trans he ht⟩
    unfold prefixResidue
    rw [dif_neg hs, dif_neg hu]

theorem samePrefixResidue_iff_prefixResidue_eq {n : ℕ} {s u : ℝ}
    (hs : s ∈ S.prefixValues n) (hu : u ∈ S.prefixValues n) :
    S.SamePrefixResidue n s u ↔ S.prefixResidue n s = S.prefixResidue n u := by
  classical
  refine ⟨S.prefixResidue_eq_of_same, ?_⟩
  have hs' : ∃ t : S.prefixValues n, S.SamePrefixResidue n s t.val :=
    ⟨⟨s, hs⟩, S.samePrefixResidue_refl n s⟩
  have hu' : ∃ t : S.prefixValues n, S.SamePrefixResidue n u t.val :=
    ⟨⟨u, hu⟩, S.samePrefixResidue_refl n u⟩
  unfold prefixResidue
  rw [dif_pos hs', dif_pos hu']
  intro he
  have hh : S.SamePrefixResidue n hs'.choose.val hu'.choose.val :=
    Quotient.exact (Option.some.inj he)
  exact S.samePrefixResidue_trans hs'.choose_spec
    (S.samePrefixResidue_trans hh (S.samePrefixResidue_symm hu'.choose_spec))

/-- Equation (3) for the entire persistent residue class. -/
theorem prefixResidue_entropy_le_rate (h : S.law ≪ volume) {n : ℕ} (hn : 0 < n) :
    S.labelEntropy n (S.prefixResidue n) ≤ (n : ℝ) * (S.h - S.chi) :=
  S.labelEntropy_le_rate h hn (S.prefixResidue n)
    (fun _ _ => S.prefixResidue_eq_of_same)

theorem chi_le_h_of_absolutelyContinuous (h : S.law ≪ volume) : S.chi ≤ S.h := by
  have he := S.labelEntropy_le_rate h (n := 1) Nat.zero_lt_one (fun _ => false) (fun _ _ _ => rfl)
  have hn := S.labelEntropy_nonneg 1 (fun _ => false)
  norm_num at he
  linarith

end
end RationalSelfSimilarMeasures.System
