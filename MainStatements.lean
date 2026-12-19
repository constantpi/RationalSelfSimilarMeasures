import RationalSelfSimilarMeasures

open RationalSelfSimilarMeasures

-- Main target (62) and its two directions (6), (38a).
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
#check SinglePotentialClaim
#check TwoPotentialClaim
