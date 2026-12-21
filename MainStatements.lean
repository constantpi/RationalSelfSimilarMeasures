import RationalSelfSimilarMeasures

open MeasureTheory RationalSelfSimilarMeasures

#check (finiteMeasureFourierCriterion : External.FiniteMeasureFourierCriterion)
#check (schlickeweiSubspaceTheorem_of_source :
  External.SchlickeweiSource → External.SchlickeweiSubspaceTheorem)
#check (External.shmerkinSmallBallBound_of_source :
  External.ShmerkinTheorem62 → External.ShmerkinSmallBallBound)
#check (collisionEntropySufficiency_of_sources :
  External.SchlickeweiSource → External.ShmerkinTheorem62 →
    ∀ S : System, S.chi < S.h₂ → HasSquareIntegrableDensity S.law)
#check (bernoulli_two_thirds_L2_of_sources :
  External.SchlickeweiSource → External.ShmerkinTheorem62 →
    HasSquareIntegrableDensity bernoulliTwoThirds)
#check (bernoulliConvolution_hasSquareIntegrableDensity_of_rat_of_sources :
  External.SchlickeweiSource → External.ShmerkinTheorem62 →
    ∀ {r : ℚ}, (1 / 2 : ℚ) < r → r < 1 → HasSquareIntegrableDensity (bernoulliConvolution (r : ℝ)))
#check (bernoulliConvolution_absolutelyContinuous_of_rat_of_sources :
  External.SchlickeweiSource → External.ShmerkinTheorem62 →
    ∀ {r : ℚ}, (1 / 2 : ℚ) < r → r < 1 → bernoulliConvolution (r : ℝ) ≪ volume)
#check (bernoulli_two_thirds_absolutelyContinuous_of_sources :
  External.SchlickeweiSource → External.ShmerkinTheorem62 → bernoulliTwoThirds ≪ volume)

-- Section 3. The comparison uses chi = log (b/a) and h = lim H(S_n)/n.
#check (System.chi_lt_h_of_absolutelyContinuous :
  ∀ S : System, S.law ≪ volume → S.chi < S.h)
#check (System.law_singular_of_h_eq_chi :
  ∀ S : System, S.h = S.chi → S.law ⟂ₘ volume)

-- The main equivalence target and its two directions.
#print EntropyDensityEquivalence
#print StrictNecessity
#print ShannonEntropySufficiency
#check (shannonEntropySufficiency_of_external :
  External.SchlickeweiSubspaceTheorem →
    External.ShmerkinSmallBallBound →
    External.ShmerkinUsukiStoppedPathBound →
    External.FiniteMeasureFourierCriterion →
    ShannonEntropySufficiency)
#check (entropyDensityEquivalence_of_external :
  External.SchlickeweiSubspaceTheorem →
    External.ShmerkinSmallBallBound →
    External.ShmerkinUsukiStoppedPathBound →
    External.FiniteMeasureFourierCriterion →
    EntropyDensityEquivalence)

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
#check (twoPotentialClaim_of_subspace :
  External.SchlickeweiSubspaceTheorem → TwoPotentialClaim)
#print TwoPotentialClaim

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

-- Section 13.1: conditional self-information, truncation (39), and all-α candidate bound.
#check RoundedOrbit.selfInfo
#check RoundedOrbit.truncSelfInfo
#check RoundedOrbit.allAlphaCandidates
#check RoundedOrbit.allAlphaCandidates_card_le
#check RoundedOrbit.truncSelfInfo_loss_le_of_alpha
#check RoundedOrbit.truncSelfInfo_loss_le

-- Section 13.2: future-error prediction from (α, past) and simultaneous bound (40).
#check RoundedOrbit.futurePred
#check RoundedOrbit.predExcess
#check RoundedOrbit.truncSelfInfo_window_pointwise_le
#check RoundedOrbit.truncSelfInfo_window_le

-- Section 13.3: exception intervals (41), marks & multiscale bound (43), good marks (44),
-- prefix coding & Kraft entropy bound (45), and main exception-family bound (42).
#check RoundedOrbit.maxExceptionFamily
#check RoundedOrbit.expected_empty_scale_harmonic_le
#check RoundedOrbit.expected_badMarks_le
#check RoundedOrbit.goodMark_neighborCount_ge
#check RoundedOrbit.goodMark_nonempty_scales_ge
#check RoundedOrbit.totalDyadicCells_goodMarks_le
#check RoundedOrbit.kraft_inequality
#check RoundedOrbit.entropy_le_prefixCode_length
#check RoundedOrbit.goodFamily_entropy_le
#check RoundedOrbit.binaryKL
#check RoundedOrbit.envLawKL
#check RoundedOrbit.bernoulli_disjoint_exception_le
#check RoundedOrbit.expected_neg_log_ref_event_le_kl_add_entropy
#check RoundedOrbit.expected_exceptionFamily_le

-- Section 14: finite-sum replacement Lemmas (A)–(C) (Audit §4), Eqs (50)–(57),
-- Eq (47), and TwoPotentialClaim.
#check RoundedOrbit.normalWindowCost
#check RoundedOrbit.normalWindowCost_windowSum_le
#check RoundedOrbit.normalWindowCost_offsetAvg_le
#check RoundedOrbit.exists_windowLengths_avg_le
#check RoundedOrbit.rounded_orbit_entropy_le_of_normalWindowCost
#check RoundedOrbit.finiteKL_pushforward_le
#check RoundedOrbit.push_aggEnv_bernoulli
#check RoundedOrbit.floor_condEntropy_le_eq50
#check RoundedOrbit.klPenalizedEntropy_split_two
#check RoundedOrbit.klPenalizedEntropy_le_condEntropy_agg
#check RoundedOrbit.condEntropy_le_three_terms
#check RoundedOrbit.neg_log_subwindow_eq_sum_selfInfo
#check RoundedOrbit.hammingCount_subwindowAggWord_le
#check RoundedOrbit.offset_complete_term1_sum_le
#check RoundedOrbit.subwindow_potential_superposition_le
#check RoundedOrbit.macro_offsetAvg_term2_le
#check RoundedOrbit.meanShifts_distinct_pair_overlap_le
#check RoundedOrbit.bernoulli_single_block_exception_le
#check RoundedOrbit.sum_macroMaxExceptionCard_le
#check RoundedOrbit.macro_offsetAvg_term3_le
#check RoundedOrbit.klPenalizedEntropy_shifted_split_offset
#check RoundedOrbit.macro_klPenalizedEntropy_le_of_windowLengths
#check RoundedOrbit.global_twoPotential_fixed_params_le
#check RoundedOrbit.twoPotential_floor_condEntropy_le
#check (twoPotentialClaim_of_subspace :
  External.SchlickeweiSubspaceTheorem → TwoPotentialClaim)

-- Section 15.1: small positive moment series (58).
#check twoPotentialBandIntegral
#check twoPotential_orbitCost_eventually_ge_mul_log
#check twoPotential_expected_bandIntegral_rpow_le
#check twoPotential_moment_summable

-- Section 15.2: score normalization, Rényi continuity (31), exception decay,
-- block distributions, (59)–(60), and the p = 0 branch.
#check System.exists_normalized_system
#check System.renyiRate_bounds
#check System.exceptionProb_tendsto_zero
#check intDistPotential_potential
#check System.exists_section15_parameters
#check System.blockSystem_prefixSum_injective
#check System.blockSystem_chi_lt_h₂_of_exceptionProb_zero
#check System.condBlockMass_false_le
#check System.condBlockMass_diff_gcd_eq_one
#check System.exists_mask_param_eq60

-- Section 15.3: admissible T-block bound (61), uniform exponential separation,
-- Shmerkin–Usuki small-ball bound, and TwoPotentialGrowth (P′).
#check worstSpectrum_ge_of_stoppedPath
#check uniform_smallBall_of_stoppedPath
#check System.tBlockDiffPMF_le_eq61
#check System.tBlockDiff_uniformExponentialSeparation
#check System.twoPotentialGrowth_of_stoppedPath

-- Section 15.4 & final theorems: conditional Fourier product, mixture AC,
-- ShannonEntropySufficiency (38a), and EntropyDensityEquivalence (62).
#check System.absolutelyContinuous_of_blockSystem_ac
#check System.measurable_condBlockSeriesLaw
#check System.bind_condBlockSeriesLaw_eq
#check System.charFun_condBlockSeriesLaw_step
#check System.norm_charFun_condBlockSeriesLaw_sq_le
#check System.absolutelyContinuous_of_twoPotential_branch
#check (shannonEntropySufficiency_of_external :
  External.SchlickeweiSubspaceTheorem →
    External.ShmerkinSmallBallBound →
    External.ShmerkinUsukiStoppedPathBound →
    External.FiniteMeasureFourierCriterion →
    ShannonEntropySufficiency)
#check (entropyDensityEquivalence_of_external :
  External.SchlickeweiSubspaceTheorem →
    External.ShmerkinSmallBallBound →
    External.ShmerkinUsukiStoppedPathBound →
    External.FiniteMeasureFourierCriterion →
    EntropyDensityEquivalence)
#check (absolutelyContinuous_iff_chi_lt_h_of_external :
  External.SchlickeweiSubspaceTheorem →
    External.ShmerkinSmallBallBound →
    External.ShmerkinUsukiStoppedPathBound →
    External.FiniteMeasureFourierCriterion →
    ∀ S : System, S.law ≪ volume ↔ S.chi < S.h)
#check (singular_iff_h_le_chi_of_external :
  External.SchlickeweiSubspaceTheorem →
    External.ShmerkinSmallBallBound →
    External.ShmerkinUsukiStoppedPathBound →
    External.FiniteMeasureFourierCriterion →
    ∀ S : System, S.law ⟂ₘ volume ↔ S.h ≤ S.chi)

-- Integer-base self-similar systems (`r = 1 / b`, `b ≥ 2`), ZERO external theorems.
#print HasEssentiallyBoundedDensity
#check HasEssentiallyBoundedDensity.hasSquareIntegrableDensity
#check IntegerBaseSystem
#check (IntegerBaseSystem.tendsto_prefixEntropy_div :
  ∀ S : IntegerBaseSystem,
    Filter.Tendsto (fun n : ℕ => S.prefixEntropy n / (n : ℝ)) Filter.atTop (nhds S.h))
#check (IntegerBaseSystem.h_le_chi :
  ∀ S : IntegerBaseSystem, S.h ≤ S.chi)
#check (IntegerBaseSystem.law_pure_type :
  ∀ S : IntegerBaseSystem, S.law ≪ volume ∨ S.law ⟂ₘ volume)
#check (IntegerBaseSystem.map_Tb_fractLaw :
  ∀ S : IntegerBaseSystem, S.fractLaw.map S.Tb = S.fractLaw)
#check (IntegerBaseSystem.partEntropy_subadditive :
  ∀ S : IntegerBaseSystem, Subadditive S.partEntropy)
#check (IntegerBaseSystem.tendsto_partEntropy_div :
  ∀ S : IntegerBaseSystem,
    Filter.Tendsto (fun n : ℕ => S.partEntropy n / (n : ℝ)) Filter.atTop (nhds S.h))
#check (IntegerBaseSystem.h_eq_sInf_partEntropy_div :
  ∀ S : IntegerBaseSystem,
    S.h = sInf ((fun n : ℕ => S.partEntropy n / (n : ℝ)) '' Set.Ici 1))
#check (IntegerBaseSystem.fractLaw_eq_volume_restrict_Ico_of_h_eq_chi :
  ∀ S : IntegerBaseSystem, S.h = S.chi → S.fractLaw = volume.restrict (Set.Ico (0 : ℝ) 1))
#check (IntegerBaseSystem.absolutelyContinuous_iff_h_eq_chi :
  ∀ S : IntegerBaseSystem, S.law ≪ volume ↔ S.h = S.chi)
#check (IntegerBaseSystem.hasDensity_iff_h_eq_chi :
  ∀ S : IntegerBaseSystem, S.HasDensity ↔ S.h = S.chi)
#check (IntegerBaseSystem.hasSquareIntegrableDensity_iff_h_eq_chi :
  ∀ S : IntegerBaseSystem, HasSquareIntegrableDensity S.law ↔ S.h = S.chi)
#check (IntegerBaseSystem.hasEssentiallyBoundedDensity_iff_h_eq_chi :
  ∀ S : IntegerBaseSystem, HasEssentiallyBoundedDensity S.law ↔ S.h = S.chi)
#check (IntegerBaseSystem.singular_iff_h_lt_chi :
  ∀ S : IntegerBaseSystem, S.law ⟂ₘ volume ↔ S.h < S.chi)

-- Concrete integer-base example: fair `r = 1 / 2` Bernoulli convolution.
#check (fairBernoulliHalf_law :
  fairBernoulliHalf.law = bernoulliConvolution (1 / 2))
#check (fairBernoulliHalf_h_eq_chi :
  fairBernoulliHalf.h = fairBernoulliHalf.chi)
#check (bernoulli_half_hasEssentiallyBoundedDensity :
  HasEssentiallyBoundedDensity (bernoulliConvolution (1 / 2)))
#check (bernoulli_half_hasSquareIntegrableDensity :
  HasSquareIntegrableDensity (bernoulliConvolution (1 / 2)))

-- Unified model (`0 < a < b`, `gcd(a, b) = 1`) and full rational characterizations.
#check RationalSystem
#check RationalSystem.toIntegerBase_law
#check RationalSystem.toIntegerBase_h
#check RationalSystem.toIntegerBase_chi
#check RationalSystem.toIntegerBase_hasDensity
#check RationalSystem.toSystem_law
#check RationalSystem.toSystem_h
#check RationalSystem.toSystem_chi
#check RationalSystem.toSystem_hasDensity
#check (rational_absolutelyContinuous_iff :
  External.SchlickeweiSubspaceTheorem →
    External.ShmerkinSmallBallBound →
    External.ShmerkinUsukiStoppedPathBound →
    External.FiniteMeasureFourierCriterion →
    ∀ S : RationalSystem,
      S.law ≪ volume ↔
        (S.a = 1 ∧ S.h = S.chi) ∨
        (1 < S.a ∧ S.chi < S.h))
#check (rational_hasDensity_iff :
  External.SchlickeweiSubspaceTheorem →
    External.ShmerkinSmallBallBound →
    External.ShmerkinUsukiStoppedPathBound →
    External.FiniteMeasureFourierCriterion →
    ∀ S : RationalSystem,
      S.HasDensity ↔
        (S.a = 1 ∧ S.h = S.chi) ∨
        (1 < S.a ∧ S.chi < S.h))
#check (rational_singular_iff :
  External.SchlickeweiSubspaceTheorem →
    External.ShmerkinSmallBallBound →
    External.ShmerkinUsukiStoppedPathBound →
    External.FiniteMeasureFourierCriterion →
    ∀ S : RationalSystem,
      S.law ⟂ₘ volume ↔
        (S.a = 1 ∧ S.h < S.chi) ∨
        (1 < S.a ∧ S.h ≤ S.chi))

-- Fixed-ratio Markov model and the strict stopping rule.
#check FullShiftMarkov.model
#check FixedRatioMarkovModel.stop_isLeast
#check FixedRatioMarkovModel.orbitKernel_map_prefix
#check FixedRatioMarkovModel.prefixKernel_singleton
#check FullShiftMarkov.prefixKernel_path_probability
#check FullShiftMarkov.prefixKernel_eq_independent
#check FullShiftMarkov.orbitKernel_eq_independent
#check FullShiftMarkov.lawKernel_eq_seriesLaw
#check FullShiftMarkov.stoppedEnergy_eq
#check FullShiftMarkov.endpoints_subset
#check FullShiftMarkov.stoppedSupport_separation

-- Shmerkin–Usuki v1 and the finite-menu specialization.
#check External.ShmerkinUsukiSource
#check FixedRatioMarkovModel.exists_bound_orbitCode
#check DyadicAffineEnergy.affine_comparison
#check FullShiftMarkov.subexponentialEndpoints_model
#check FullShiftMarkov.uniformlySeparated_model
#check (FullShiftMarkov.shmerkinUsukiStoppedPathBound_of_source :
  External.ShmerkinUsukiSource → External.ShmerkinUsukiStoppedPathBound)

-- The three-input forms of the Shannon and all-rational results.
#check (shannonEntropySufficiency_of_sources :
  External.SchlickeweiSource → External.ShmerkinTheorem62 → External.ShmerkinUsukiSource →
    ∀ S : System, S.chi < S.h → S.HasDensity)
#check (entropyDensityEquivalence_of_sources :
  External.SchlickeweiSource → External.ShmerkinTheorem62 → External.ShmerkinUsukiSource →
    ∀ S : System, S.chi < S.h ↔ S.HasDensity)
#check (absolutelyContinuous_iff_chi_lt_h_of_sources :
  External.SchlickeweiSource → External.ShmerkinTheorem62 → External.ShmerkinUsukiSource →
    ∀ S : System, S.law ≪ volume ↔ S.chi < S.h)
#check (singular_iff_h_le_chi_of_sources :
  External.SchlickeweiSource → External.ShmerkinTheorem62 → External.ShmerkinUsukiSource →
    ∀ S : System, S.law ⟂ₘ volume ↔ S.h ≤ S.chi)
#check (rational_absolutelyContinuous_iff_of_sources :
  External.SchlickeweiSource → External.ShmerkinTheorem62 → External.ShmerkinUsukiSource →
    ∀ S : RationalSystem, S.law ≪ volume ↔
      (S.a = 1 ∧ S.h = S.chi) ∨ (1 < S.a ∧ S.chi < S.h))
#check (rational_hasDensity_iff_of_sources :
  External.SchlickeweiSource → External.ShmerkinTheorem62 → External.ShmerkinUsukiSource →
    ∀ S : RationalSystem, S.HasDensity ↔
      (S.a = 1 ∧ S.h = S.chi) ∨ (1 < S.a ∧ S.chi < S.h))
#check (rational_singular_iff_of_sources :
  External.SchlickeweiSource → External.ShmerkinTheorem62 → External.ShmerkinUsukiSource →
    ∀ S : RationalSystem, S.law ⟂ₘ volume ↔
      (S.a = 1 ∧ S.h < S.chi) ∨ (1 < S.a ∧ S.h ≤ S.chi))
