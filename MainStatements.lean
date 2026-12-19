import RationalSelfSimilarMeasures

open Filter Topology MeasureTheory RationalSelfSimilarMeasures

-- The law in (62) and the interpretation of its having a density.
#check System.law
#check System.hasDensity_iff_absolutelyContinuous

-- The rates in (1) and (8) are limits of the exact finite-sum mass functions.
#check System.tendsto_prefixEntropy_div
#check System.tendsto_collisionEntropy_div

#print axioms System.hasDensity_iff_absolutelyContinuous
#print axioms System.tendsto_prefixEntropy_div
#print axioms System.tendsto_collisionEntropy_div
