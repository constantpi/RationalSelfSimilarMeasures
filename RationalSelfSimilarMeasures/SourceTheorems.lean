import RationalSelfSimilarMeasures.BernoulliConvolution
import RationalSelfSimilarMeasures.FiniteMeasureFourier
import RationalSelfSimilarMeasures.SchlickeweiSource
import RationalSelfSimilarMeasures.ShmerkinSource

/-! Public theorems with the external inputs stated in their source forms. -/

open MeasureTheory

namespace RationalSelfSimilarMeasures

open External

theorem collisionEntropySufficiency_of_sources
    (subspace : SchlickeweiSource) (shmerkin : ShmerkinTheorem62) :
    CollisionEntropySufficiency :=
  collisionEntropySufficiency_of_external
    (schlickeweiSubspaceTheorem_of_source subspace)
    (shmerkinSmallBallBound_of_source shmerkin) finiteMeasureFourierCriterion

theorem bernoulliConvolution_hasSquareIntegrableDensity_of_rat_of_sources
    (subspace : SchlickeweiSource) (shmerkin : ShmerkinTheorem62)
    {r : ℚ} (hlo : (1 / 2 : ℚ) < r) (hhi : r < 1) :
    HasSquareIntegrableDensity (bernoulliConvolution (r : ℝ)) :=
  bernoulliConvolution_hasSquareIntegrableDensity_of_rat
    (schlickeweiSubspaceTheorem_of_source subspace)
    (shmerkinSmallBallBound_of_source shmerkin) finiteMeasureFourierCriterion hlo hhi

theorem bernoulliConvolution_absolutelyContinuous_of_rat_of_sources
    (subspace : SchlickeweiSource) (shmerkin : ShmerkinTheorem62)
    {r : ℚ} (hlo : (1 / 2 : ℚ) < r) (hhi : r < 1) :
    bernoulliConvolution (r : ℝ) ≪ volume :=
  (bernoulliConvolution_hasSquareIntegrableDensity_of_rat_of_sources
    subspace shmerkin hlo hhi).absolutelyContinuous

theorem bernoulli_two_thirds_L2_of_sources
    (subspace : SchlickeweiSource) (shmerkin : ShmerkinTheorem62) :
    HasSquareIntegrableDensity bernoulliTwoThirds :=
  bernoulli_two_thirds_L2 (schlickeweiSubspaceTheorem_of_source subspace)
    (shmerkinSmallBallBound_of_source shmerkin) finiteMeasureFourierCriterion

theorem bernoulli_two_thirds_absolutelyContinuous_of_sources
    (subspace : SchlickeweiSource) (shmerkin : ShmerkinTheorem62) :
    bernoulliTwoThirds ≪ volume :=
  (bernoulli_two_thirds_L2_of_sources subspace shmerkin).absolutelyContinuous

end RationalSelfSimilarMeasures
