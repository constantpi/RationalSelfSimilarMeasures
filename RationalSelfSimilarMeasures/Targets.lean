import RationalSelfSimilarMeasures.ExternalResults
import RationalSelfSimilarMeasures.Gibbs
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! The statements to prove, with equation numbers from the source. -/

open scoped ENNReal NNReal
open Filter MeasureTheory Set

namespace RationalSelfSimilarMeasures

/-- The need for **strictly** supercritical Shannon entropy in (6). -/
def StrictNecessity : Prop :=
  ∀ S : System, S.HasDensity → S.chi < S.h

/-- The sufficient condition of (8). -/
def CollisionEntropySufficiency : Prop :=
  ∀ S : System, S.chi < S.h₂ → HasSquareIntegrableDensity S.law

/-- The Shannon sufficient condition of (38a). -/
def ShannonEntropySufficiency : Prop :=
  ∀ S : System, S.chi < S.h → S.HasDensity

/-- The full equivalence in (62). -/
def EntropyDensityEquivalence : Prop :=
  ∀ S : System, S.chi < S.h ↔ S.HasDensity

/-- The final equivalence combines the two directions (6) and (38a). -/
theorem entropyDensityEquivalence_of_directions
    (necessary : StrictNecessity) (sufficient : ShannonEntropySufficiency) :
    EntropyDensityEquivalence :=
  fun S => ⟨sufficient S, necessary S⟩

noncomputable section

/-- The distance to the nearest integer. -/
def distanceToInteger (x : ℝ) : ℝ := |x - (⌊x + 1 / 2⌋ : ℝ)|

/-- The local regularity and quadratic lower bound common to §§5 and 14.
The growth conditions (P) and (P′) are separate. -/
structure Potential (G : ℝ → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ G x
  periodic : Function.Periodic G 1
  smooth : ContDiff ℝ 2 G
  at_zero : G 0 = 0
  quadratic : ∃ c : ℝ, 0 < c ∧ ∀ x, c * distanceToInteger x ^ 2 ≤ G x

/-- The cost of a length-`n) orbit carrying an environment word. -/
def orbitCost (β : ℝ) (G : Bool → ℝ → ℝ) {n : ℕ} (w : Fin n → Bool) (x : ℝ) : ℝ :=
  ∑ j : Fin n, G (w j) (β ^ j.val * x)

/-- The one-potential subexponential bound (P), uniform in the interval center. -/
def SinglePotentialGrowth (β : ℝ) (G : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ v : ℝ,
      β ^ m * (∫ x in v - 2..v + 2,
        Real.exp (-orbitCost β (fun _ => G) (fun _ : Fin m => false) x)) ≤
      Real.exp (ε * m)

/-- The strengthened integrability conclusion (S) of §§6–7. -/
def SinglePotentialSummability (β : ℝ) (G : ℝ → ℝ) : Prop :=
  ∀ γ : ℝ, 0 < γ →
    Summable fun n : ℕ =>
      β ^ n * (∫ x in 1..β,
        Real.exp (-(1 + γ) * orbitCost β (fun _ => G) (fun _ : Fin n => false) x))

/-- The one-potential implication (P) ⇒ (S) from §§6–7. -/
def SinglePotentialClaim : Prop :=
  ∀ (S : System) (G : ℝ → ℝ), Potential G →
    SinglePotentialGrowth ((S.b : ℝ) / S.a) G →
    SinglePotentialSummability ((S.b : ℝ) / S.a) G

private def exceptionCount {T k : ℕ} (w : Fin (k * T) → Bool) (j : Fin k) : ℕ :=
  ∑ i : Fin T, if w ⟨j.val * T + i.val,
    (Nat.add_lt_add_left i.isLt _).trans_le
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ j.isLt)⟩ then 1 else 0

/-- The uniform growth bound (P′) of §14, for concatenations of fixed-length
blocks with exception fraction at most `θ`. -/
def TwoPotentialGrowth (β θ : ℝ) (G : Bool → ℝ → ℝ) : Prop :=
  ∀ T : ℕ, 0 < T → ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k ≥ k₀,
    ∀ w : Fin (k * T) → Bool, (∀ j : Fin k, (exceptionCount w j : ℝ) ≤ θ * T) →
      ∀ v : ℝ, β ^ (k * T) * (∫ x in v - 2..v + 2, Real.exp (-orbitCost β G w x)) ≤
        Real.exp (ε * (↑(k * T) : ℝ))

namespace FiniteLaw

private def mass {α β : Type*} {I : Finset α} (p : PMF I) (f : I → β) (y : β) : ℝ :=
  open Classical in
  ∑ i with f i = y, (p i).toReal

private def entropy {α β : Type*} {I : Finset α} (p : PMF I) (f : I → β) : ℝ :=
  open Classical in
  ∑ y ∈ Finset.univ.image f, Real.negMulLog (mass p f y)

end FiniteLaw

private def bernoulliWordMass {n : ℕ} (p : ℝ) (w : Fin n → Bool) : ℝ :=
  ∏ j : Fin n, if w j then p else 1 - p

/-- The entropy estimate (47), for arbitrary finite joint laws of `x` and the
environment. The reference word law is IID Bernoulli of parameter `p`. -/
def TwoPotentialEntropyEstimate (β p : ℝ) (G : Bool → ℝ → ℝ) : Prop :=
  ∀ σ : ℝ, 0 < σ → ∃ C : ℝ, 0 ≤ C →
    ∀ (n : ℕ) (I : Finset (ℝ × (Fin n → Bool))) (ν : PMF I),
      (∀ z ∈ I, z.1 ∈ Icc 1 β) →
      let cell := fun z : I => ⌊β ^ n * z.val.1⌋
      let env := fun z : I => z.val.2
      let conditionalEntropy :=
        FiniteLaw.entropy ν (fun z => (cell z, env z)) - FiniteLaw.entropy ν env
      let cost := ∑ z : I, (ν z).toReal * orbitCost β G (env z) z.val.1
      let relativeEntropy := finiteKL Finset.univ (FiniteLaw.mass ν env) (bernoulliWordMass p)
      conditionalEntropy ≤ (1 + σ) * cost + C * (relativeEntropy + Real.log ((n : ℝ) + 2))

/-- The entropy implication in [The two-potential estimate](../PROOF.md#the-two-potential-estimate). -/
def TwoPotentialClaim : Prop :=
  ∀ (S : System) (d₀ θ p : ℝ) (G : Bool → ℝ → ℝ),
    0 < d₀ → d₀ < θ → θ < 1 → 0 < p → p < d₀ / 8 →
    (∀ i, Potential (G i)) → TwoPotentialGrowth ((S.b : ℝ) / S.a) θ G →
    TwoPotentialEntropyEstimate ((S.b : ℝ) / S.a) p G

end
end RationalSelfSimilarMeasures
