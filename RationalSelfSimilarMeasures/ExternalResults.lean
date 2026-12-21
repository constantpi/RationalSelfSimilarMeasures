import RationalSelfSimilarMeasures.Model
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! Statements of the cited results in the special cases used by the notes.
Each is a proposition to be passed explicitly to a theorem using it. -/

open scoped BigOperators NNReal ENNReal
open Filter MeasureTheory Set

namespace RationalSelfSimilarMeasures

/-- A measurable nonnegative Lebesgue density with finite L² norm. -/
def HasSquareIntegrableDensity (μ : Measure ℝ) : Prop :=
  ∃ f : ℝ → ℝ≥0, Measurable f ∧ MemLp (fun x => (f x : ℝ)) 2 volume ∧
    volume.withDensity (fun x => (f x : ℝ≥0∞)) = μ

namespace External

noncomputable section

private def height {n : ℕ} (x : Fin n → ℤ) : ℝ :=
  ((Finset.univ.sup fun i => (x i).natAbs : ℕ) : ℝ)

private def evaluation {n : ℕ} (L : (Fin n → ℚ) →ₗ[ℚ] ℚ) (x : Fin n → ℤ) : ℚ :=
  L (fun i => (x i : ℚ))

/-- Schlickewei's p-adic subspace theorem, in the rational-coefficient case with
as many forms as variables. The place at infinity is separate from the finite
set of primes. A proper rational subspace is contained in a rational hyperplane,
so the conclusion is given as a finite family of nonzero annihilating forms.
Source: Evertse's lecture notes, Theorem 1.1. -/
def SchlickeweiSubspaceTheorem : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (primes : Finset ℕ), (∀ p ∈ primes, Nat.Prime p) →
    ∀ (arch : Fin n → ((Fin n → ℚ) →ₗ[ℚ] ℚ))
      (padic : ℕ → Fin n → ((Fin n → ℚ) →ₗ[ℚ] ℚ)),
    LinearIndependent ℚ arch → (∀ p ∈ primes, LinearIndependent ℚ (padic p)) →
    ∀ (C ε : ℝ), 0 < C → 0 < ε →
    ∃ forms : Finset ((Fin n → ℚ) →ₗ[ℚ] ℚ), (∀ L ∈ forms, L ≠ 0) ∧
      ∀ x : Fin n → ℤ, Finset.univ.gcd (fun i => (x i).natAbs) = 1 →
        ((∏ i, |(evaluation (arch i) x : ℝ)|) *
            ∏ p ∈ primes, ∏ i, (padicNorm p (evaluation (padic p i) x) : ℝ)) ≤
          C * (height x) ^ (-ε) →
        ∃ L ∈ forms, evaluation L x = 0

/-- Law of the independent series associated to a sequence of finite score laws. -/
def seriesLaw (D : Finset ℚ) (r : ℝ) (p : ℕ → PMF D) : Measure ℝ :=
  (Measure.infinitePi (fun i => (p i).toMeasure)).map
    (fun d => ∑' i : ℕ, r ^ i * ((d i : ℚ) : ℝ))

/-- The sum coded by a word of length `n`. -/
def sumAt (D : Finset ℚ) (r : ℝ) (n : ℕ) (w : Fin n → D) : ℝ :=
  ∑ j : Fin n, r ^ j.val * ((w j : ℚ) : ℝ)

/-- The product of the successive score probabilities. -/
def pathMass (D : Finset ℚ) (p : ℕ → PMF D) (n : ℕ) (w : Fin n → D) : ℝ :=
  ∏ j : Fin n, (p j (w j)).toReal

/-- Exponential separation of positive-weight words simultaneously for every
sequence in a family of score laws. A singleton family gives the homogeneous case. -/
def UniformExponentialSeparation (D : Finset ℚ) (r : ℝ)
    (family : Set (ℕ → PMF D)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ c < 1 ∧
    ∃ᶠ n in atTop, ∀ p ∈ family, ∀ u v : Fin n → D,
      0 < pathMass D p n u → 0 < pathMass D p n v → u ≠ v →
      c ^ n ≤ |sumAt D r n u - sumAt D r n v|

/-- Sum of the q-th powers of the masses in the dyadic partition at level `m`. -/
def dyadicEnergy (μ : Measure ℝ) (q : ℝ) (m : ℕ) : ℝ :=
  ∑' k : ℤ, (μ (Ico ((k : ℝ) / 2 ^ m) (((k : ℝ) + 1) / 2 ^ m))).toReal ^ q

private def digitEnergy {D : Finset ℚ} (p : PMF D) (q : ℝ) : ℝ :=
  ∑ d : D, (p d).toReal ^ q

/-- The homogeneous rational-score case of Shmerkin (2019), Theorem 6.2.
The quantity in the conclusion is `(q-1)D_q`. -/
def ShmerkinDimensionFormula : Prop :=
  ∀ (D : Finset ℚ) (r : ℝ) (p : PMF D), 0 < r → r < 1 →
    UniformExponentialSeparation D r ({fun _ => p} : Set (ℕ → PMF D)) →
    ∀ q : ℝ, 1 < q →
      liminf (fun m : ℕ => -Real.log (dyadicEnergy (seriesLaw D r (fun _ => p)) q m) /
        ((m : ℝ) * Real.log 2)) atTop =
          min (q - 1) (Real.log (digitEnergy p q) / Real.log r)

/-- Small-ball conclusion of the same theorem, as used in §8.1. -/
def ShmerkinSmallBallBound : Prop :=
  ∀ (D : Finset ℚ) (r : ℝ) (p : PMF D), 0 < r → r < 1 →
    UniformExponentialSeparation D r ({fun _ => p} : Set (ℕ → PMF D)) →
    ∀ (M α : ℝ), 0 < M → M ≤ 1 → (∀ d : D, (p d).toReal ≤ M) →
      0 < α → α < min (Real.log M / Real.log r) 1 →
      ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ x h : ℝ, 0 < h → h < h₀ →
        ((seriesLaw D r (fun _ => p)) (Icc (x - h) (x + h))).toReal ≤ h ^ α

/-- The set of arbitrary sequences from a finite menu of score laws. -/
def fullShift {D : Finset ℚ} (menu : Finset (PMF D)) : Set (ℕ → PMF D) :=
  {p | ∀ i, p i ∈ menu}

/-- Worst-case L^q spectrum for the finite-menu full shift. The factor `log 2`
converts the natural logarithm in Lean to the base-2 logarithm of (4.1). -/
def worstSpectrum (D : Finset ℚ) (r q : ℝ) (menu : Finset (PMF D)) : ℝ :=
  liminf (fun m : ℕ =>
    -Real.log (sSup ((fun p => dyadicEnergy (seriesLaw D r p) q m) '' fullShift menu)) /
      ((m : ℝ) * Real.log 2)) atTop

/-- First strict crossing of a dyadic scale for a fixed ratio. -/
def stoppingLength (r : ℝ) (m : ℕ) : ℕ :=
  ⌊(m : ℝ) * Real.log 2 / Real.log (1 / r)⌋₊ + 1

/-- Sum of q-th powers of stopped word probabilities. -/
def stoppedEnergy (D : Finset ℚ) (r q : ℝ) (m : ℕ) (p : ℕ → PMF D) : ℝ :=
  ∑ w : Fin (stoppingLength r m) → D, (pathMass D p (stoppingLength r m) w) ^ q

/-- The subcritical lower bound from Shmerkin–Usuki, Corollary 5.5 and
Theorem 6.1, specialized to the fixed ratio finite-menu model of §15.3.
For each initial state there are finitely many possible recorded final values.
All paths can be taken in a single partition class at the separation scales. -/
def ShmerkinUsukiStoppedPathBound : Prop :=
  ∀ (D : Finset ℚ) (r : ℝ) (menu : Finset (PMF D)),
    0 < r → r < 1 → menu.Nonempty → UniformExponentialSeparation D r (fullShift menu) →
    ∀ q : ℝ, 1 < q → worstSpectrum D r q menu < q - 1 →
      liminf (fun m : ℕ =>
        -Real.log (sSup ((stoppedEnergy D r q m) '' fullShift menu)) /
          ((m : ℝ) * Real.log 2)) atTop ≤ worstSpectrum D r q menu

/-- The finite-measure consequence of Plancherel used in §§8.3 and 15.4.
The characteristic function convention in Mathlib differs by a fixed
frequency scaling, which preserves the L² condition. -/
def FiniteMeasureFourierCriterion : Prop :=
  ∀ μ : Measure ℝ, IsFiniteMeasure μ → MemLp (charFun μ) 2 volume →
    HasSquareIntegrableDensity μ

end
end External
end RationalSelfSimilarMeasures
