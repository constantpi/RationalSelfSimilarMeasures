import RationalSelfSimilarMeasures.Entropy

/-! The finite probabilities used in the rates are those of the same IID process as `law`. -/

open scoped BigOperators ENNReal
open MeasureTheory

namespace RationalSelfSimilarMeasures.System

noncomputable section

variable (S : System)

/-- Projection from the infinite score sequence onto its first `n` entries. -/
def prefixWord (n : ℕ) (d : ℕ → S.scores) : Fin n → S.scores :=
  fun j => d j

theorem measurable_prefixWord (n : ℕ) : Measurable (S.prefixWord n) :=
  measurable_pi_iff.mpr fun j => measurable_pi_apply (j : ℕ)

theorem prefixWord_singleton (n : ℕ) (w : Fin n → S.scores) :
    S.scoreMeasure ((S.prefixWord n) ⁻¹' {w}) = ∏ j, S.weights (w j) := by
  classical
  let t (i : ℕ) : Set S.scores := if hi : i < n then {w ⟨i, hi⟩} else Set.univ
  have hcyl : (S.prefixWord n) ⁻¹' ({w} : Set (Fin n → S.scores)) =
      (↑(Finset.range n) : Set ℕ).pi t := by
    ext d
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.mem_coe,
      Finset.mem_range]
    constructor
    · intro hd i hi
      have h := congrFun hd ⟨i, hi⟩
      simpa [t, hi, prefixWord] using h
    · intro hd
      funext j
      simpa [t, j.isLt, prefixWord] using hd j j.isLt
  rw [hcyl, scoreMeasure, Measure.infinitePi_pi _ (fun i _ => MeasurableSet.of_discrete)]
  rw [← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [t, j.isLt]

/-- The finite mass used in the entropy rates equals the probability of the
corresponding point under the finite partial sum of the infinite IID process. -/
theorem prefixMass_eq_probability (n : ℕ) (x : ℝ) :
    S.prefixMass n x =
      (S.scoreMeasure {d | S.prefixSum n (S.prefixWord n d) = x}).toReal := by
  classical
  let fiber := Finset.univ.filter (fun w : Fin n → S.scores => S.prefixSum n w = x)
  have hset : {d | S.prefixSum n (S.prefixWord n d) = x} = S.prefixWord n ⁻¹' ↑fiber := by
    ext d
    simp [fiber]
  rw [hset, ← sum_measure_preimage_singleton fiber (fun _ _ => (S.measurable_prefixWord n) (measurableSet_singleton _))]
  have hfinite (w : Fin n → S.scores) : S.scoreMeasure (S.prefixWord n ⁻¹' {w}) ≠ ⊤ := by
    rw [prefixWord_singleton]
    exact ENNReal.prod_ne_top (fun j _ => S.weights.apply_ne_top (w j))
  rw [ENNReal.toReal_sum (fun w _ => hfinite w)]
  unfold prefixMass
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [S.prefixWord_singleton, ENNReal.toReal_prod]
  rfl

end
end RationalSelfSimilarMeasures.System
