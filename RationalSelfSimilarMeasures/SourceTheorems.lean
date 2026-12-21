import RationalSelfSimilarMeasures.BernoulliConvolution
import RationalSelfSimilarMeasures.FiniteMeasureFourier
import RationalSelfSimilarMeasures.SchlickeweiSource
import RationalSelfSimilarMeasures.ShmerkinSource
import RationalSelfSimilarMeasures.ShmerkinUsukiSource
import RationalSelfSimilarMeasures.RationalSystem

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

theorem shannonEntropySufficiency_of_sources
    (subspace : SchlickeweiSource) (shmerkin : ShmerkinTheorem62)
    (usuki : ShmerkinUsukiSource) : ShannonEntropySufficiency :=
  shannonEntropySufficiency_of_external
    (schlickeweiSubspaceTheorem_of_source subspace)
    (shmerkinSmallBallBound_of_source shmerkin)
    (FullShiftMarkov.shmerkinUsukiStoppedPathBound_of_source usuki)
    finiteMeasureFourierCriterion

theorem entropyDensityEquivalence_of_sources
    (subspace : SchlickeweiSource) (shmerkin : ShmerkinTheorem62)
    (usuki : ShmerkinUsukiSource) : EntropyDensityEquivalence :=
  entropyDensityEquivalence_of_external
    (schlickeweiSubspaceTheorem_of_source subspace)
    (shmerkinSmallBallBound_of_source shmerkin)
    (FullShiftMarkov.shmerkinUsukiStoppedPathBound_of_source usuki)
    finiteMeasureFourierCriterion

theorem absolutelyContinuous_iff_chi_lt_h_of_sources
    (subspace : SchlickeweiSource) (shmerkin : ShmerkinTheorem62)
    (usuki : ShmerkinUsukiSource)
    (S : System) : S.law ≪ volume ↔ S.chi < S.h :=
  absolutelyContinuous_iff_chi_lt_h_of_external
    (schlickeweiSubspaceTheorem_of_source subspace)
    (shmerkinSmallBallBound_of_source shmerkin)
    (FullShiftMarkov.shmerkinUsukiStoppedPathBound_of_source usuki)
    finiteMeasureFourierCriterion S

theorem singular_iff_h_le_chi_of_sources
    (subspace : SchlickeweiSource) (shmerkin : ShmerkinTheorem62)
    (usuki : ShmerkinUsukiSource)
    (S : System) : S.law ⟂ₘ volume ↔ S.h ≤ S.chi :=
  singular_iff_h_le_chi_of_external
    (schlickeweiSubspaceTheorem_of_source subspace)
    (shmerkinSmallBallBound_of_source shmerkin)
    (FullShiftMarkov.shmerkinUsukiStoppedPathBound_of_source usuki)
    finiteMeasureFourierCriterion S

theorem rational_absolutelyContinuous_iff_of_sources
    (subspace : SchlickeweiSource) (shmerkin : ShmerkinTheorem62)
    (usuki : ShmerkinUsukiSource)
    (S : RationalSystem) : S.law ≪ volume ↔
      (S.a = 1 ∧ S.h = S.chi) ∨ (1 < S.a ∧ S.chi < S.h) :=
  rational_absolutelyContinuous_iff
    (schlickeweiSubspaceTheorem_of_source subspace)
    (shmerkinSmallBallBound_of_source shmerkin)
    (FullShiftMarkov.shmerkinUsukiStoppedPathBound_of_source usuki)
    finiteMeasureFourierCriterion S

theorem rational_hasDensity_iff_of_sources
    (subspace : SchlickeweiSource) (shmerkin : ShmerkinTheorem62)
    (usuki : ShmerkinUsukiSource)
    (S : RationalSystem) : S.HasDensity ↔
      (S.a = 1 ∧ S.h = S.chi) ∨ (1 < S.a ∧ S.chi < S.h) :=
  rational_hasDensity_iff
    (schlickeweiSubspaceTheorem_of_source subspace)
    (shmerkinSmallBallBound_of_source shmerkin)
    (FullShiftMarkov.shmerkinUsukiStoppedPathBound_of_source usuki)
    finiteMeasureFourierCriterion S

theorem rational_singular_iff_of_sources
    (subspace : SchlickeweiSource) (shmerkin : ShmerkinTheorem62)
    (usuki : ShmerkinUsukiSource)
    (S : RationalSystem) : S.law ⟂ₘ volume ↔
      (S.a = 1 ∧ S.h < S.chi) ∨ (1 < S.a ∧ S.h ≤ S.chi) :=
  rational_singular_iff
    (schlickeweiSubspaceTheorem_of_source subspace)
    (shmerkinSmallBallBound_of_source shmerkin)
    (FullShiftMarkov.shmerkinUsukiStoppedPathBound_of_source usuki)
    finiteMeasureFourierCriterion S

end RationalSelfSimilarMeasures
