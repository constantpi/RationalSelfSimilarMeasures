import RationalSelfSimilarMeasures.PrefixLaw
import Mathlib.Probability.Independence.InfinitePi

/-! Independent prefix and tail, and the iterated self-similarity identity. -/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Finset

namespace RationalSelfSimilarMeasures.System

noncomputable section

variable (S : System)

instance : IsProbabilityMeasure S.scoreMeasure := by
  unfold scoreMeasure
  infer_instance

/-- Deleting the first `n` entries of the IID sequence. -/
def tail (n : ℕ) (d : ℕ → S.scores) : ℕ → S.scores := fun j => d (j + n)

theorem measurable_tail (n : ℕ) : Measurable (S.tail n) :=
  measurable_pi_iff.mpr fun j => measurable_pi_apply (j + n)

theorem map_tail (n : ℕ) : S.scoreMeasure.map (S.tail n) = S.scoreMeasure :=
  Measure.map_infinitePi_infinitePi_of_inj (fun _ _ h => Nat.add_right_cancel h)

theorem randomSum_split (n : ℕ) (d : ℕ → S.scores) :
    S.randomSum d = S.prefixSum n (S.prefixWord n d) + S.r ^ n * S.randomSum (S.tail n d) := by
  rw [randomSum, randomSum, ← (S.summable_randomSum d).sum_add_tsum_nat_add n,
    prefixSum, ← tsum_mul_left]
  simp only [prefixWord, tail]
  rw [Fin.sum_univ_eq_sum_range (fun j => S.r ^ j * ((d j : ℚ) : ℝ))]
  congr 1
  congr with j
  rw [pow_add]
  ring

/-- The initial word and the remaining sequence are independent. -/
theorem indepFun_prefixWord_tail (n : ℕ) :
    IndepFun (S.prefixWord n) (S.tail n) S.scoreMeasure := by
  let A (i : ℕ) := MeasurableSpace.comap (fun d : ℕ → S.scores => d i) inferInstance
  have hA (i) : A i ≤ (inferInstance : MeasurableSpace (ℕ → S.scores)) :=
    measurable_iff_comap_le.mp (measurable_pi_apply i)
  have hind : iIndep A S.scoreMeasure :=
    (iIndepFun_infinitePi (X := fun _ (x : S.scores) => x) (fun _ => measurable_id)).iIndep
  let L : Set ℕ := {i | i < n}
  let R : Set ℕ := {i | n ≤ i}
  have hLR : Disjoint L R := Set.disjoint_left.mpr fun _ hi hj => Nat.not_lt_of_ge hj hi
  have hIndep := indep_iSup_of_disjoint hA hind hLR
  rw [IndepFun_iff_Indep]
  apply indep_of_indep_of_le hIndep
  · change MeasurableSpace.comap (S.prefixWord n)
        (⨆ j : Fin n, MeasurableSpace.comap (fun w : Fin n → S.scores => w j) inferInstance) ≤ _
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun j => ?_
    rw [MeasurableSpace.comap_comp]
    exact le_iSup_of_le j.val (le_iSup (fun _ : j.val ∈ L => A j.val) j.isLt)
  · change MeasurableSpace.comap (S.tail n)
        (⨆ j : ℕ, MeasurableSpace.comap (fun w : ℕ → S.scores => w j) inferInstance) ≤ _
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun j => ?_
    rw [MeasurableSpace.comap_comp]
    exact le_iSup_of_le (j + n) (le_iSup (fun _ : j + n ∈ R => A (j + n)) (by dsimp [R]; omega))

private theorem ofReal_wordWeight (n : ℕ) (w : Fin n → S.scores) :
    ENNReal.ofReal (S.wordWeight n w) = ∏ j, S.weights (w j) := by
  rw [wordWeight, ENNReal.ofReal_prod_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
  simp only [ENNReal.ofReal_toReal (S.weights.apply_ne_top _)]

private theorem prefixWord_map (n : ℕ) :
    S.scoreMeasure.map (S.prefixWord n) =
      Measure.sum (fun w => ENNReal.ofReal (S.wordWeight n w) • Measure.dirac w) := by
  classical
  apply Measure.ext_of_singleton
  intro w
  rw [Measure.map_apply (S.measurable_prefixWord n) (measurableSet_singleton _),
    S.prefixWord_singleton, Measure.sum_fintype, Measure.finsetSum_apply]
  simp [Measure.smul_apply, Measure.dirac_apply', S.ofReal_wordWeight, Set.indicator, eq_comm]

/-- Pushforward under `x ↦ s + r^n x`. -/
def affinePart (n : ℕ) (s : ℝ) (ν : Measure ℝ) : Measure ℝ :=
  ν.map (fun x => s + S.r ^ n * x)

theorem measurable_affine (n : ℕ) (s : ℝ) : Measurable (fun x => s + S.r ^ n * x) :=
  measurable_const.add (measurable_const.mul measurable_id)

theorem law_eq_word_mixture (n : ℕ) :
    S.law = ∑ w : Fin n → S.scores,
      ENNReal.ofReal (S.wordWeight n w) • S.affinePart n (S.prefixSum n w) S.law := by
  let f : (Fin n → S.scores) × (ℕ → S.scores) → ℝ :=
    fun z => S.prefixSum n z.1 + S.r ^ n * S.randomSum z.2
  have hf : Measurable f :=
    ((Measurable.of_discrete (f := S.prefixSum n)).comp measurable_fst).add
      (measurable_const.mul (S.measurable_randomSum.comp measurable_snd))
  have h := (S.indepFun_prefixWord_tail n).map_prod_eq_prod_map_map
    (S.measurable_prefixWord n).aemeasurable (S.measurable_tail n).aemeasurable
  have hsplit : S.randomSum = f ∘ fun d => (S.prefixWord n d, S.tail n d) :=
    funext (S.randomSum_split n)
  change S.scoreMeasure.map S.randomSum = _
  rw [hsplit, ← Measure.map_map hf ((S.measurable_prefixWord n).prodMk (S.measurable_tail n)),
    h, map_tail, prefixWord_map, Measure.prod_sum_left, Measure.sum_fintype,
    Measure.map_finset_sum hf.aemeasurable]
  refine sum_congr rfl fun w _ => ?_
  rw [Measure.prod_smul_left, Measure.dirac_prod, Measure.map_smul,
    Measure.map_map hf measurable_prodMk_left]
  simp only [affinePart, law, Measure.map_map (S.measurable_affine n _) S.measurable_randomSum]
  rfl

/-- The law is the mixture indexed by distinct prefix values, with coincident
words contributing to the same point mass. -/
theorem law_eq_prefix_mixture (n : ℕ) :
    S.law = ∑ s ∈ S.prefixValues n, ENNReal.ofReal (S.prefixMass n s) • S.affinePart n s S.law := by
  classical
  nth_rw 1 [S.law_eq_word_mixture n]
  conv_lhs => rw [← sum_fiberwise_of_maps_to (s := univ) (t := S.prefixValues n)
    (fun w hw => mem_image_of_mem (S.prefixSum n) hw)]
  refine sum_congr rfl fun s _ => ?_
  unfold prefixMass
  rw [ENNReal.ofReal_sum_of_nonneg (fun w _ => S.wordWeight_nonneg n w), Finset.sum_smul]
  exact sum_congr rfl fun w hw => by rw [(mem_filter.mp hw).2]

end
end RationalSelfSimilarMeasures.System
