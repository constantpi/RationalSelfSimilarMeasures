import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProductMeasure

/-! The input and the two quantities compared in equation (62). -/

open scoped BigOperators ENNReal
open MeasureTheory

namespace RationalSelfSimilarMeasures

/-- A reduced noninteger contraction and a finite distribution on rational scores.
Real weights are allowed, so this includes the rational weights of the source notes. -/
structure System where
  a : ℕ
  b : ℕ
  one_lt_a : 1 < a
  a_lt_b : a < b
  coprime : a.Coprime b
  scores : Finset ℚ
  weights : PMF scores

noncomputable section

namespace System

/-- Contraction ratio. -/
def r (S : System) : ℝ := (S.a : ℝ) / S.b

/-- Expansion exponent `log (b/a)`, with natural logarithms. -/
def chi (S : System) : ℝ := Real.log ((S.b : ℝ) / S.a)

theorem r_pos (S : System) : 0 < S.r := by
  have ha : 0 < S.a := Nat.zero_lt_of_lt S.one_lt_a
  have hb : 0 < S.b := ha.trans S.a_lt_b
  exact div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)

theorem r_lt_one (S : System) : S.r < 1 := by
  apply (div_lt_one (by exact_mod_cast (show 0 < S.b from
    lt_trans (Nat.zero_lt_of_lt S.one_lt_a) S.a_lt_b))).2
  exact_mod_cast S.a_lt_b

/-- The sample space measure of independent draws from the score distribution. -/
def scoreMeasure (S : System) : Measure (ℕ → S.scores) :=
  Measure.infinitePi (fun _ => S.weights.toMeasure)

/-- The random series, starting at index zero. -/
def randomSum (S : System) (d : ℕ → S.scores) : ℝ :=
  ∑' j, S.r ^ j * ((d j : ℚ) : ℝ)

theorem summable_randomSum (S : System) (d : ℕ → S.scores) :
    Summable (fun j => S.r ^ j * ((d j : ℚ) : ℝ)) := by
  let C : ℝ := ∑ q ∈ S.scores, |(q : ℝ)|
  have hg := (summable_geometric_of_lt_one S.r_pos.le S.r_lt_one).mul_right C
  refine Summable.of_norm_bounded hg fun j => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg S.r_pos.le _)]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun q : ℚ => |(q : ℝ)|)
      (fun _ _ => abs_nonneg _) (d j).property) (pow_nonneg S.r_pos.le _)

theorem measurable_randomSum (S : System) : Measurable S.randomSum := by
  refine Measurable.tsum fun j => measurable_const.mul ?_
  exact (Measurable.of_discrete (f := fun d : S.scores => ((d : ℚ) : ℝ))).comp
    (measurable_pi_apply j)

/-- The law of `∑ j, (a/b)^j D_j` for IID scores `D_j`. -/
def law (S : System) : Measure ℝ := S.scoreMeasure.map S.randomSum

instance (S : System) : IsProbabilityMeasure S.law := by
  let : IsProbabilityMeasure S.scoreMeasure := by
    unfold scoreMeasure
    infer_instance
  exact Measure.isProbabilityMeasure_map S.measurable_randomSum.aemeasurable

/-- A Lebesgue probability density, represented by a measurable nonnegative function.
Its integral is one because it represents a probability measure. -/
def HasDensity (S : System) : Prop :=
  ∃ f : ℝ → ℝ≥0∞, Measurable f ∧ volume.withDensity f = S.law

theorem hasDensity_iff_absolutelyContinuous (S : System) :
    S.HasDensity ↔ S.law ≪ volume := by
  constructor
  · rintro ⟨f, _, hf⟩
    rw [← hf]
    exact withDensity_absolutelyContinuous _ _
  · intro h
    exact ⟨S.law.rnDeriv volume, Measure.measurable_rnDeriv _ _,
      Measure.withDensity_rnDeriv_eq _ _ h⟩

/-- First `n` scores, summed with the powers of the contraction ratio. -/
def prefixSum (S : System) (n : ℕ) (word : Fin n → S.scores) : ℝ :=
  ∑ j : Fin n, S.r ^ (j : ℕ) * ((word j : ℚ) : ℝ)

/-- Point probability of a length-`n` word. -/
def wordWeight (S : System) (n : ℕ) (word : Fin n → S.scores) : ℝ :=
  ∏ j, (S.weights (word j)).toReal

/-- Finite set of prefix values, with exact overlaps aggregated. -/
def prefixValues (S : System) (n : ℕ) : Finset ℝ :=
  Finset.univ.image (S.prefixSum n)

/-- Point mass of the finite sum, including all words giving the same value. -/
def prefixMass (S : System) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ word with S.prefixSum n word = x, S.wordWeight n word

/-- Shannon entropy of the finite sum. -/
def prefixEntropy (S : System) (n : ℕ) : ℝ :=
  ∑ x ∈ S.prefixValues n, Real.negMulLog (S.prefixMass n x)

/-- The Shannon entropy rate, defined as the infimum over positive lengths. -/
def h (S : System) : ℝ :=
  sInf ((fun n : ℕ => S.prefixEntropy n / n) '' Set.Ici 1)

/-- The probability that two independent length-`n` sums coincide. -/
def collisionProbability (S : System) (n : ℕ) : ℝ :=
  ∑ x ∈ S.prefixValues n, (S.prefixMass n x) ^ 2

/-- The order-two entropy rate, defined as the infimum over positive lengths. -/
def h₂ (S : System) : ℝ :=
  sInf ((fun n : ℕ => -Real.log (S.collisionProbability n) / n) '' Set.Ici 1)

end System
end
end RationalSelfSimilarMeasures
