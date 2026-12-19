import RationalSelfSimilarMeasures

open Filter Topology MeasureTheory RationalSelfSimilarMeasures

-- The law in (62) and the interpretation of its having a density.
#check System.law
#check System.hasDensity_iff_absolutelyContinuous

-- The rates in (1) and (8) are limits of the exact finite-sum mass functions.
#check System.prefixMass_eq_probability
#check System.tendsto_prefixEntropy_div
#check System.tendsto_collisionEntropy_div

-- Section 3.3, and the separation argument shared by Sections 8 and 15.
#check prefix_residue_of_equal_sums
#check blockSum_injective_of_gap

#print axioms System.hasDensity_iff_absolutelyContinuous
#print axioms System.prefixMass_eq_probability
#print axioms prefix_residue_of_equal_sums
#print axioms blockSum_injective_of_gap
#print axioms System.tendsto_prefixEntropy_div
#print axioms System.tendsto_collisionEntropy_div
