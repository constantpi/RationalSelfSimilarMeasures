import RationalSelfSimilarMeasures

open MeasureTheory RationalSelfSimilarMeasures

-- Section 3. The comparison uses chi = log (b/a) and h = lim H(S_n)/n.
#check (System.chi_lt_h_of_absolutelyContinuous :
  ∀ S : System, S.law ≪ volume → S.chi < S.h)
#check (System.law_singular_of_h_eq_chi :
  ∀ S : System, S.h = S.chi → S.law ⟂ₘ volume)

-- The remaining equivalence target and its two directions.
#print EntropyDensityEquivalence
#print StrictNecessity
#print ShannonEntropySufficiency

-- Input, the series law, and the tested interpretation of the entropy rate.
#check System
#check System.law
#check System.hasDensity_iff_absolutelyContinuous
#check System.tendsto_prefixEntropy_div

-- Additional targets (8), (S) and (47).
#print CollisionEntropySufficiency
#check (collisionEntropySufficiency_of_external :
  External.SchlickeweiSubspaceTheorem →
    External.ShmerkinSmallBallBound →
    External.FiniteMeasureFourierCriterion →
    CollisionEntropySufficiency)
#check (singlePotentialClaim_of_subspace :
  External.SchlickeweiSubspaceTheorem → SinglePotentialClaim)
#print SinglePotentialClaim
#check TwoPotentialClaim

-- Section 6, including the three uniform conclusions and the history-based candidate test.
#check RoundedOrbit.error_sum_identity
#check RoundedOrbit.proportional_eventCount_unbounded
#check RoundedOrbit.rounded_eventCount_eventually_ge_mul_log
#check RoundedOrbit.eventCount_eventually_ge_mul_log
#check RoundedOrbit.candidate_card_le
#check RoundedOrbit.noncandidate_event_log_sum_le
#check FinitePacking.sum_card_dyadic_pairs_le
#check RoundedOrbit.noncandidateConditionalEntropy
#check RoundedOrbit.noncandidate_conditional_entropy_le
#check RoundedOrbit.historyCandidate_card_le

-- Section 7.1, equations (14)–(19).
#check RoundedOrbit.local_error_entropy_le
#check RoundedOrbit.shifted_sum_entropy_lower
#check RoundedOrbit.shifted_sum_entropy_le_of_growth
#check RoundedOrbit.roundingDifference_entropy_le
#check RoundedOrbit.rounded_orbit_entropy_le_of_growth
#check RoundedOrbit.shifted_residual_interaction_le
#check FiniteInformation.entropy_integer_word_le

-- Section 7.2, equation (20) and the estimates used in its proof.
#check RoundedOrbit.floor_entropy_le_of_growth
#check RoundedOrbit.window_error_entropy_le
#check RoundedOrbit.exists_rounding_with_boundaryCount_le
#check volume_dyadic_tail_le

-- Verified connections in §§7–8.
#check singlePotentialSummability_of_eventCount_and_cell_entropy
#check singlePotentialGrowth_of_smallBall_comparison
#check System.hasSquareIntegrableDensity_of_maskedDigitSummability

-- Section 8.1–8.3: mask normalization, thinned block system, (P), and (8).
#check System.affineScores_h₂
#check System.maskedDigitPotential_potential
#check System.exists_gap_length_mask
#check System.diffBlock_uniformExponentialSeparation
#check System.diffBlock_smallBall
#check System.maskedDigitPotential_singlePotentialGrowth
#check HasSquareIntegrableDensity.absolutelyContinuous

-- Section 8.4: fair Bernoulli convolutions for all rational r ∈ (1/2, 1) and r = 2/3.
#check bernoulliConvolution
#check bernoulliTwoThirds
#check fairBernoulliSystem_law
#check fairBernoulliSystem_prefixSum_injective
#check fairBernoulliSystem_collisionProbability
#check fairBernoulliSystem_h₂
#check fairBernoulliSystem_chi_lt_h₂
#check (bernoulliConvolution_hasSquareIntegrableDensity_of_rat :
  External.SchlickeweiSubspaceTheorem →
    External.ShmerkinSmallBallBound →
    External.FiniteMeasureFourierCriterion →
    ∀ {r : ℚ}, (1 / 2 : ℚ) < r → r < 1 →
      HasSquareIntegrableDensity (bernoulliConvolution (r : ℝ)))
#check (bernoulliConvolution_absolutelyContinuous_of_rat :
  External.SchlickeweiSubspaceTheorem →
    External.ShmerkinSmallBallBound →
    External.FiniteMeasureFourierCriterion →
    ∀ {r : ℚ}, (1 / 2 : ℚ) < r → r < 1 →
      bernoulliConvolution (r : ℝ) ≪ volume)
#check (bernoulli_two_thirds_L2 :
  External.SchlickeweiSubspaceTheorem →
    External.ShmerkinSmallBallBound →
    External.FiniteMeasureFourierCriterion →
    HasSquareIntegrableDensity bernoulliTwoThirds)
#check (bernoulli_two_thirds_absolutelyContinuous :
  External.SchlickeweiSubspaceTheorem →
    External.ShmerkinSmallBallBound →
    External.FiniteMeasureFourierCriterion →
    bernoulliTwoThirds ≪ volume)
