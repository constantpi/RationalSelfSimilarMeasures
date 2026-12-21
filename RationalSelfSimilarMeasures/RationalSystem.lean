import RationalSelfSimilarMeasures.IntegerBaseEquivalence
import RationalSelfSimilarMeasures.Section15Main

/-!
# General rational self-similar systems (`0 < a < b`, `gcd(a, b) = 1`) and unified characterization

This module defines `RationalSystem`, covering **all** reduced rational contraction ratios
`r = a / b ∈ (0, 1)` (both integer bases `a = 1` and noninteger rational bases `a > 1`).
It proves exact equality of `law`, `chi`, `prefixEntropy`, `h`, and `HasDensity` between:
- `RationalSystem` with `a = 1` and `IntegerBaseSystem`,
- `RationalSystem` with `a > 1` and the existing `System`,

and combines `IntegerBaseEquivalence` (zero external theorems) with `Section15Main`
(four explicit external propositions) to establish the unified characterizations:
- `rational_absolutelyContinuous_iff`:
  `S.law ≪ volume ↔ (S.a = 1 ∧ S.h = S.chi) ∨ (1 < S.a ∧ S.chi < S.h)`
- `rational_hasDensity_iff`:
  `S.HasDensity ↔ (S.a = 1 ∧ S.h = S.chi) ∨ (1 < S.a ∧ S.chi < S.h)`
- `rational_singular_iff`:
  `S.law ⟂ₘ volume ↔ (S.a = 1 ∧ S.h < S.chi) ∨ (1 < S.a ∧ S.h ≤ S.chi)`
-/

open scoped BigOperators ENNReal
open Filter MeasureTheory Finset Topology

namespace RationalSelfSimilarMeasures

/-- A general reduced rational self-similar system covering all rational contraction ratios
`r = a / b ∈ (0, 1)` (`a = 1` integer bases and `a > 1` noninteger rational bases). -/
structure RationalSystem where
  a : ℕ
  b : ℕ
  a_pos : 0 < a
  a_lt_b : a < b
  coprime : a.Coprime b
  scores : Finset ℚ
  weights : PMF scores

noncomputable section

namespace RationalSystem

variable (S : RationalSystem)

/-- Contraction ratio `a / b`. -/
def r : ℝ := (S.a : ℝ) / S.b

/-- Expansion exponent `χ = log (b / a)`, with natural logarithms. -/
def chi : ℝ := Real.log ((S.b : ℝ) / S.a)

theorem b_pos : 0 < S.b := S.a_pos.trans S.a_lt_b

theorem r_pos : 0 < S.r :=
  div_pos (Nat.cast_pos.mpr S.a_pos) (Nat.cast_pos.mpr S.b_pos)

theorem r_lt_one : S.r < 1 := by
  rw [r, div_lt_one (Nat.cast_pos.mpr S.b_pos)]
  exact_mod_cast S.a_lt_b

/-- The sample space measure of independent draws from the score distribution. -/
def scoreMeasure : Measure (ℕ → S.scores) :=
  Measure.infinitePi (fun _ => S.weights.toMeasure)

instance : IsProbabilityMeasure S.scoreMeasure := by
  unfold scoreMeasure
  infer_instance

/-- The random series `∑_{j=0}^∞ (a / b)^j D_j`. -/
def randomSum (d : ℕ → S.scores) : ℝ :=
  ∑' j, S.r ^ j * ((d j : ℚ) : ℝ)

theorem summable_randomSum (d : ℕ → S.scores) :
    Summable (fun j => S.r ^ j * ((d j : ℚ) : ℝ)) := by
  let C : ℝ := ∑ q ∈ S.scores, |(q : ℝ)|
  have hg := (summable_geometric_of_lt_one S.r_pos.le S.r_lt_one).mul_right C
  refine Summable.of_norm_bounded hg fun j => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg S.r_pos.le _)]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun q : ℚ => |(q : ℝ)|)
      (fun _ _ => abs_nonneg _) (d j).property) (pow_nonneg S.r_pos.le _)

theorem measurable_randomSum : Measurable S.randomSum := by
  refine Measurable.tsum fun j => measurable_const.mul ?_
  exact (Measurable.of_discrete (f := fun d : S.scores => ((d : ℚ) : ℝ))).comp
    (measurable_pi_apply j)

/-- The law of `∑ j, (a / b)^j D_j` for IID scores `D_j`. -/
def law : Measure ℝ := S.scoreMeasure.map S.randomSum

instance : IsProbabilityMeasure S.law :=
  Measure.isProbabilityMeasure_map S.measurable_randomSum.aemeasurable

/-- A Lebesgue probability density, represented by a measurable nonnegative function. -/
def HasDensity : Prop :=
  ∃ f : ℝ → ℝ≥0∞, Measurable f ∧ volume.withDensity f = S.law

theorem hasDensity_iff_absolutelyContinuous :
    S.HasDensity ↔ S.law ≪ volume := by
  constructor
  · rintro ⟨f, _, hf⟩
    rw [← hf]
    exact withDensity_absolutelyContinuous _ _
  · intro h
    exact ⟨S.law.rnDeriv volume, Measure.measurable_rnDeriv _ _,
      Measure.withDensity_rnDeriv_eq _ _ h⟩

/-- First `n` scores, summed with powers of `a / b`. -/
def prefixSum (n : ℕ) (word : Fin n → S.scores) : ℝ :=
  ∑ j : Fin n, S.r ^ (j : ℕ) * ((word j : ℚ) : ℝ)

/-- Point probability of a length-`n` word. -/
def wordWeight (n : ℕ) (word : Fin n → S.scores) : ℝ :=
  ∏ j, (S.weights (word j)).toReal

/-- Finite set of prefix values, with exact overlaps aggregated. -/
def prefixValues (n : ℕ) : Finset ℝ :=
  Finset.univ.image (S.prefixSum n)

/-- Point mass of the finite sum, including all words giving the same value. -/
def prefixMass (n : ℕ) (x : ℝ) : ℝ :=
  ∑ word with S.prefixSum n word = x, S.wordWeight n word

/-- Shannon entropy of the aggregated finite partial sum. -/
def prefixEntropy (n : ℕ) : ℝ :=
  ∑ x ∈ S.prefixValues n, Real.negMulLog (S.prefixMass n x)

/-- The Shannon entropy rate, defined as the infimum over positive lengths. -/
def h : ℝ :=
  sInf ((fun n : ℕ => S.prefixEntropy n / n) '' Set.Ici 1)

/-! ### Exact equivalence with `IntegerBaseSystem` when `S.a = 1` -/

/-- View a `RationalSystem` with `a = 1` as an `IntegerBaseSystem`. -/
def toIntegerBase (ha : S.a = 1) : IntegerBaseSystem where
  b := S.b
  one_lt_b := ha ▸ S.a_lt_b
  scores := S.scores
  weights := S.weights

theorem toIntegerBase_r (ha : S.a = 1) : (S.toIntegerBase ha).r = S.r := by
  simp [toIntegerBase, IntegerBaseSystem.r, r, ha]

theorem toIntegerBase_chi (ha : S.a = 1) : (S.toIntegerBase ha).chi = S.chi := by
  simp [toIntegerBase, IntegerBaseSystem.chi, chi, ha]

theorem toIntegerBase_scoreMeasure (ha : S.a = 1) :
    (S.toIntegerBase ha).scoreMeasure = S.scoreMeasure := rfl

theorem toIntegerBase_randomSum (ha : S.a = 1) (d : ℕ → S.scores) :
    (S.toIntegerBase ha).randomSum d = S.randomSum d := by
  unfold IntegerBaseSystem.randomSum randomSum
  simp_rw [S.toIntegerBase_r ha]

theorem toIntegerBase_law (ha : S.a = 1) : (S.toIntegerBase ha).law = S.law := by
  unfold IntegerBaseSystem.law law
  rw [S.toIntegerBase_scoreMeasure ha]
  congr 1
  exact funext (S.toIntegerBase_randomSum ha)

theorem toIntegerBase_hasDensity (ha : S.a = 1) :
    (S.toIntegerBase ha).HasDensity ↔ S.HasDensity := by
  unfold IntegerBaseSystem.HasDensity HasDensity
  rw [S.toIntegerBase_law ha]

theorem toIntegerBase_prefixSum (ha : S.a = 1) (n : ℕ) (w : Fin n → S.scores) :
    (S.toIntegerBase ha).prefixSum n w = S.prefixSum n w := by
  unfold IntegerBaseSystem.prefixSum prefixSum
  simp_rw [S.toIntegerBase_r ha]

theorem toIntegerBase_wordWeight (ha : S.a = 1) (n : ℕ) (w : Fin n → S.scores) :
    (S.toIntegerBase ha).wordWeight n w = S.wordWeight n w := rfl

theorem toIntegerBase_prefixValues (ha : S.a = 1) (n : ℕ) :
    (S.toIntegerBase ha).prefixValues n = S.prefixValues n := by
  unfold IntegerBaseSystem.prefixValues prefixValues
  congr 1
  exact funext (S.toIntegerBase_prefixSum ha n)

theorem toIntegerBase_prefixMass (ha : S.a = 1) (n : ℕ) (x : ℝ) :
    (S.toIntegerBase ha).prefixMass n x = S.prefixMass n x := by
  unfold IntegerBaseSystem.prefixMass prefixMass
  have hfn : (S.toIntegerBase ha).prefixSum n = S.prefixSum n :=
    funext (S.toIntegerBase_prefixSum ha n)
  rw [hfn]
  rfl

theorem toIntegerBase_prefixEntropy (ha : S.a = 1) (n : ℕ) :
    (S.toIntegerBase ha).prefixEntropy n = S.prefixEntropy n := by
  unfold IntegerBaseSystem.prefixEntropy prefixEntropy
  rw [S.toIntegerBase_prefixValues ha n]
  simp_rw [S.toIntegerBase_prefixMass ha n]

theorem toIntegerBase_h (ha : S.a = 1) : (S.toIntegerBase ha).h = S.h := by
  unfold IntegerBaseSystem.h h
  simp_rw [S.toIntegerBase_prefixEntropy ha]

/-! ### Exact equivalence with existing `System` when `1 < S.a` -/

/-- View a `RationalSystem` with `1 < a` as a noninteger-base `System`. -/
def toSystem (ha : 1 < S.a) : System where
  a := S.a
  b := S.b
  one_lt_a := ha
  a_lt_b := S.a_lt_b
  coprime := S.coprime
  scores := S.scores
  weights := S.weights

theorem toSystem_r (ha : 1 < S.a) : (S.toSystem ha).r = S.r := rfl

theorem toSystem_chi (ha : 1 < S.a) : (S.toSystem ha).chi = S.chi := rfl

theorem toSystem_scoreMeasure (ha : 1 < S.a) :
    (S.toSystem ha).scoreMeasure = S.scoreMeasure := rfl

theorem toSystem_randomSum (ha : 1 < S.a) (d : ℕ → S.scores) :
    (S.toSystem ha).randomSum d = S.randomSum d := rfl

theorem toSystem_law (ha : 1 < S.a) : (S.toSystem ha).law = S.law := rfl

theorem toSystem_hasDensity (ha : 1 < S.a) :
    (S.toSystem ha).HasDensity ↔ S.HasDensity := Iff.rfl

theorem toSystem_prefixSum (ha : 1 < S.a) (n : ℕ) (w : Fin n → S.scores) :
    (S.toSystem ha).prefixSum n w = S.prefixSum n w := rfl

theorem toSystem_wordWeight (ha : 1 < S.a) (n : ℕ) (w : Fin n → S.scores) :
    (S.toSystem ha).wordWeight n w = S.wordWeight n w := rfl

theorem toSystem_prefixValues (ha : 1 < S.a) (n : ℕ) :
    (S.toSystem ha).prefixValues n = S.prefixValues n := rfl

theorem toSystem_prefixMass (ha : 1 < S.a) (n : ℕ) (x : ℝ) :
    (S.toSystem ha).prefixMass n x = S.prefixMass n x := rfl

theorem toSystem_prefixEntropy (ha : 1 < S.a) (n : ℕ) :
    (S.toSystem ha).prefixEntropy n = S.prefixEntropy n := rfl

theorem toSystem_h (ha : 1 < S.a) : (S.toSystem ha).h = S.h := rfl

/-! ### Embeddings from `IntegerBaseSystem` and `System` into `RationalSystem` -/

/-- Embed an `IntegerBaseSystem` as a `RationalSystem` with `a = 1`. -/
def ofIntegerBase (S : IntegerBaseSystem) : RationalSystem where
  a := 1
  b := S.b
  a_pos := Nat.one_pos
  a_lt_b := S.one_lt_b
  coprime := Nat.coprime_one_left S.b
  scores := S.scores
  weights := S.weights

theorem ofIntegerBase_law (S : IntegerBaseSystem) : (ofIntegerBase S).law = S.law :=
  ((ofIntegerBase S).toIntegerBase_law rfl).symm

theorem ofIntegerBase_chi (S : IntegerBaseSystem) : (ofIntegerBase S).chi = S.chi :=
  ((ofIntegerBase S).toIntegerBase_chi rfl).symm

theorem ofIntegerBase_h (S : IntegerBaseSystem) : (ofIntegerBase S).h = S.h :=
  ((ofIntegerBase S).toIntegerBase_h rfl).symm

/-- Embed a noninteger-base `System` as a `RationalSystem` with `1 < a`. -/
def ofSystem (S : System) : RationalSystem where
  a := S.a
  b := S.b
  a_pos := Nat.zero_lt_of_lt S.one_lt_a
  a_lt_b := S.a_lt_b
  coprime := S.coprime
  scores := S.scores
  weights := S.weights

theorem ofSystem_law (S : System) : (ofSystem S).law = S.law := rfl
theorem ofSystem_chi (S : System) : (ofSystem S).chi = S.chi := rfl
theorem ofSystem_h (S : System) : (ofSystem S).h = S.h := rfl

/-- Convergence `H_n / n → h` for any `RationalSystem`. -/
theorem tendsto_prefixEntropy_div :
    Tendsto (fun n : ℕ => S.prefixEntropy n / (n : ℝ)) atTop (𝓝 S.h) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt S.a_pos) with ha1 | ha1
  · have ha : S.a = 1 := ha1.symm
    simpa only [S.toIntegerBase_prefixEntropy ha, S.toIntegerBase_h ha] using
      (S.toIntegerBase ha).tendsto_prefixEntropy_div
  · simpa only [S.toSystem_prefixEntropy ha1, S.toSystem_h ha1] using
      (S.toSystem ha1).tendsto_prefixEntropy_div

/-- Pure type for any `RationalSystem`: `S.law ≪ volume ∨ S.law ⟂ₘ volume`. -/
theorem law_pure_type : S.law ≪ volume ∨ S.law ⟂ₘ volume := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt S.a_pos) with ha1 | ha1
  · have ha : S.a = 1 := ha1.symm
    simpa only [S.toIntegerBase_law ha] using (S.toIntegerBase ha).law_pure_type
  · exact (S.toSystem ha1).law_pure_type

end RationalSystem

/-! ### Unified characterizations for all reduced rational contractions `0 < a / b < 1` (§12) -/

/-- **Unified absolute-continuity characterization for all rational contractions `r = a / b ∈ (0, 1)`**:
`μ ≪ dx ↔ (a = 1 ∧ h = χ) ∨ (a > 1 ∧ h > χ)`. -/
theorem rational_absolutelyContinuous_iff
    (subspace : External.SchlickeweiSubspaceTheorem)
    (smallBall : External.ShmerkinSmallBallBound)
    (stoppedPath : External.ShmerkinUsukiStoppedPathBound)
    (fourier : External.FiniteMeasureFourierCriterion)
    (S : RationalSystem) :
    S.law ≪ volume ↔
      (S.a = 1 ∧ S.h = S.chi) ∨
      (1 < S.a ∧ S.chi < S.h) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt S.a_pos) with ha1 | ha1
  · have ha : S.a = 1 := ha1.symm
    rw [← S.toIntegerBase_law ha, (S.toIntegerBase ha).absolutelyContinuous_iff_h_eq_chi,
      S.toIntegerBase_h ha, S.toIntegerBase_chi ha]
    simp [ha]
  · have hnot : S.a ≠ 1 := by omega
    rw [← S.toSystem_law ha1,
      absolutelyContinuous_iff_chi_lt_h_of_external subspace smallBall stoppedPath fourier
        (S.toSystem ha1),
      S.toSystem_h ha1, S.toSystem_chi ha1]
    simp [ha1, hnot]

/-- **Unified probability-density characterization for all rational contractions `r = a / b ∈ (0, 1)`**:
`S.HasDensity ↔ (a = 1 ∧ h = χ) ∨ (a > 1 ∧ h > χ)`. -/
theorem rational_hasDensity_iff
    (subspace : External.SchlickeweiSubspaceTheorem)
    (smallBall : External.ShmerkinSmallBallBound)
    (stoppedPath : External.ShmerkinUsukiStoppedPathBound)
    (fourier : External.FiniteMeasureFourierCriterion)
    (S : RationalSystem) :
    S.HasDensity ↔
      (S.a = 1 ∧ S.h = S.chi) ∨
      (1 < S.a ∧ S.chi < S.h) :=
  S.hasDensity_iff_absolutelyContinuous.trans
    (rational_absolutelyContinuous_iff subspace smallBall stoppedPath fourier S)

/-- **Unified singularity characterization for all rational contractions `r = a / b ∈ (0, 1)`**:
`μ ⟂ dx ↔ (a = 1 ∧ h < χ) ∨ (a > 1 ∧ h ≤ χ)`. -/
theorem rational_singular_iff
    (subspace : External.SchlickeweiSubspaceTheorem)
    (smallBall : External.ShmerkinSmallBallBound)
    (stoppedPath : External.ShmerkinUsukiStoppedPathBound)
    (fourier : External.FiniteMeasureFourierCriterion)
    (S : RationalSystem) :
    S.law ⟂ₘ volume ↔
      (S.a = 1 ∧ S.h < S.chi) ∨
      (1 < S.a ∧ S.h ≤ S.chi) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt S.a_pos) with ha1 | ha1
  · have ha : S.a = 1 := ha1.symm
    rw [← S.toIntegerBase_law ha, (S.toIntegerBase ha).singular_iff_h_lt_chi,
      S.toIntegerBase_h ha, S.toIntegerBase_chi ha]
    simp [ha]
  · have hnot : S.a ≠ 1 := by omega
    rw [← S.toSystem_law ha1,
      singular_iff_h_le_chi_of_external subspace smallBall stoppedPath fourier
        (S.toSystem ha1),
      S.toSystem_h ha1, S.toSystem_chi ha1]
    simp [ha1, hnot]

end
end RationalSelfSimilarMeasures
