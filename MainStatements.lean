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
