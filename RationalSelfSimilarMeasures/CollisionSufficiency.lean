import RationalSelfSimilarMeasures.Section8Growth
import RationalSelfSimilarMeasures.OrbitGlobalEntropy

/-! Section 8.3: proof of `CollisionEntropySufficiency` (equation (8)) from the
three explicitly cited external results. -/

open MeasureTheory

namespace RationalSelfSimilarMeasures

/-- Any measure with a square-integrable Lebesgue density is absolutely continuous
with respect to Lebesgue measure. -/
theorem HasSquareIntegrableDensity.absolutelyContinuous {μ : Measure ℝ}
    (h : HasSquareIntegrableDensity μ) : μ ≪ volume := by
  obtain ⟨f, _, _, hf⟩ := h
  rw [← hf]
  exact withDensity_absolutelyContinuous _ _

/-- Equation (8): strictly supercritical collision entropy `χ < h₂` implies
existence of a square-integrable Lebesgue density. The three cited external
theorems appear as explicit arguments. -/
theorem collisionEntropySufficiency_of_external
    (subspace : External.SchlickeweiSubspaceTheorem)
    (smallBall : External.ShmerkinSmallBallBound)
    (fourier : External.FiniteMeasureFourierCriterion) :
    CollisionEntropySufficiency := by
  intro S hh
  obtain ⟨g, ℓ, δ, hℓ, hgap, hδ, hmax⟩ := S.exists_gap_length_mask hh
  have hpot := S.maskedDigitPotential_potential hh hδ
  have hP := S.maskedDigitPotential_singlePotentialGrowth smallBall hh hℓ hgap hδ
    (fun v hv => (hmax v hv).le)
  have hS := singlePotentialClaim_of_subspace subspace S _ hpot hP
  have hc : 0 < 2 * Real.pi * (S.diffScale : ℝ) :=
    mul_pos (by positivity) (Rat.cast_pos.mpr (S.diffScale_pos hh))
  exact S.hasSquareIntegrableDensity_of_maskedDigitSummability fourier hδ hc hS

end RationalSelfSimilarMeasures
