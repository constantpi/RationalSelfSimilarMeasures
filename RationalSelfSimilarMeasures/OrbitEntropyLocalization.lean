import RationalSelfSimilarMeasures.OrbitPrediction

/-! Conditional-entropy localization for finite laws, §6.3. -/

open Finset

namespace RationalSelfSimilarMeasures.RoundedOrbit

/-- The past errors strictly before time `i`. -/
def errorHistory (a b : ℕ) (y : ℕ → ℤ) (i : ℕ) : Fin i → ℤ :=
  fun j => error a b y j.val

variable {Ω : Type*}

/-- Retrieve the candidate width from a past that occurs in the finite
sample set. The value off the image is immaterial and set to zero. -/
noncomputable def historyWidth (a b m i : ℕ) (I : Finset Ω) (y : Ω → ℕ → ℤ)
    (h : Fin i → ℤ) : ℕ := by
  classical
  exact if hh : h ∈ I.image (fun ω => errorHistory a b (y ω) i) then
    candidateWidth a b (y (Classical.choose (mem_image.mp hh))) m i
    else 0

/-- With a fixed initial rounded integer, the value computed from a
history is the actual width of every orbit with that history. -/
theorem historyWidth_eq_candidateWidth {a b : ℕ} (ha : 0 < a) (m i : ℕ)
    (I : Finset Ω) (y : Ω → ℕ → ℤ)
    (h₀ : ∀ ω ∈ I, ∀ ν ∈ I, y ω 0 = y ν 0) {ω : Ω} (hω : ω ∈ I) :
    historyWidth a b m i I y (errorHistory a b (y ω) i) = candidateWidth a b (y ω) m i := by
  classical
  have hmem := mem_image_of_mem (fun ω => errorHistory a b (y ω) i) hω
  unfold historyWidth
  rw [dif_pos hmem]
  obtain ⟨hν, hhist⟩ := Classical.choose_spec (mem_image.mp hmem)
  exact candidateWidth_eq_of_past_eq ha (h₀ _ hν _ hω)
    (fun j hj => congrFun hhist ⟨j, hj⟩)

/-- The candidate test run on histories has the same cardinality bound
as the test run on the actual orbit. -/
theorem historyCandidate_card_le {a b : ℕ} (ha : 0 < a) (hc : a.Coprime b) (m K : ℕ)
    (I : Finset Ω) (y : Ω → ℕ → ℤ)
    (h₀ : ∀ ω ∈ I, ∀ ν ∈ I, y ω 0 = y ν 0) {ω : Ω} (hω : ω ∈ I) :
    ((range m).filter (fun i =>
      historyWidth a b m i I y (errorHistory a b (y ω) i) ≤ K)).card ≤
      2 * (K + 1) * (eventCount a b (y ω) 0 m + 1) := by
  simp_rw [historyWidth_eq_candidateWidth ha m _ I y h₀ hω]
  exact candidate_card_le hc (y ω) m K

/-- At time `i`, the expected conditional entropy contributed by histories
outside the candidate set. For each history, `massEntropy` multiplies the
conditional Shannon entropy by the probability of the history. -/
noncomputable def noncandidateConditionalEntropy (a b K m i : ℕ) (I : Finset Ω)
    (p : Ω → ℝ) (y : Ω → ℕ → ℤ) : ℝ := by
  classical
  let past (ω : Ω) := errorHistory a b (y ω) i
  exact ∑ h ∈ I.image past,
    if K < historyWidth a b m i I y h then
      massEntropy (errorAlphabet (a + b))
        (fun e => ∑ ω ∈ (I.filter (fun ω => past ω = h)).filter
          (fun ω => error a b (y ω) i = e), p ω)
    else 0

private theorem noncandidateConditionalEntropy_le_prediction {a b : ℕ} (ha : 0 < a)
    (B : ℕ) (hB : B = a + b) (m K i : ℕ) (I : Finset Ω) (p : Ω → ℝ) (y : Ω → ℕ → ℤ)
    (hp : ∀ ω ∈ I, 0 ≤ p ω)
    (h₀ : ∀ ω ∈ I, ∀ ν ∈ I, y ω 0 = y ν 0)
    (he : ∀ ω ∈ I, error a b (y ω) i ∈ errorAlphabet B) :
    noncandidateConditionalEntropy a b K m i I p y ≤
      ∑ ω ∈ I, if K < candidateWidth a b (y ω) m i then
        p ω * (-Real.log (errorPrediction B (candidateWidth a b (y ω) m i) (error a b (y ω) i)))
        else 0 := by
  classical
  have hBp : 0 < B := by omega
  let past (ω : Ω) := errorHistory a b (y ω) i
  let digit (ω : Ω) := error a b (y ω) i
  let width (ω : Ω) := candidateWidth a b (y ω) m i
  let A := errorAlphabet B
  let H := I.image past
  let fiber (h : Fin i → ℤ) := I.filter (fun ω => past ω = h)
  let masses (h : Fin i → ℤ) (e : ℤ) := ∑ ω ∈ (fiber h).filter (fun ω => digit ω = e), p ω
  let pred (h : Fin i → ℤ) := errorPrediction B (historyWidth a b m i I y h)
  let cost (h : Fin i → ℤ) (e : ℤ) := -Real.log (pred h e)
  have hmass (h : Fin i → ℤ) (e : ℤ) : 0 ≤ masses h e :=
    sum_nonneg (fun ω hω => hp ω (mem_filter.mp (mem_filter.mp hω).1).1)
  have hsum (h : Fin i → ℤ) : (∑ e ∈ A, masses h e * cost h e) =
      ∑ ω ∈ fiber h, p ω * cost h (digit ω) := by
    have hm (ω : Ω) (hω : ω ∈ fiber h) : digit ω ∈ A := he ω (mem_filter.mp hω).1
    rw [← sum_fiberwise_of_maps_to hm]
    refine sum_congr rfl fun e _ => ?_
    unfold masses
    rw [sum_mul]
    refine sum_congr rfl fun ω hω => ?_
    rw [(mem_filter.mp hω).2]
  change (∑ h ∈ H, if K < historyWidth a b m i I y h then massEntropy (errorAlphabet (a + b))
      (masses h) else 0) ≤ _
  rw [← hB, ← sum_fiberwise_of_maps_to (fun ω hω => mem_image_of_mem past hω)]
  refine sum_le_sum fun h _ => ?_
  have hw (ω : Ω) (hω : ω ∈ fiber h) : historyWidth a b m i I y h = width ω := by
    rw [← (mem_filter.mp hω).2]
    exact historyWidth_eq_candidateWidth ha m i I y h₀ (mem_filter.mp hω).1
  by_cases hK : K < historyWidth a b m i I y h
  · rw [if_pos hK]
    have hbound := massEntropy_le_weighted_crossEntropy A (masses h) (pred h)
      (fun e _ => hmass h e) (fun e _ => errorPrediction_pos hBp _ e)
      (sum_errorPrediction hBp _)
    apply hbound.trans
    change (∑ e ∈ A, masses h e * cost h e) ≤ _
    rw [hsum]
    apply le_of_eq
    refine sum_congr rfl fun ω hω => ?_
    change p ω * cost h (digit ω) = if K < width ω then
      p ω * (-Real.log (errorPrediction B (width ω) (digit ω))) else 0
    rw [← hw ω hω, if_pos hK]
  · rw [if_neg hK]
    apply le_of_eq
    symm
    exact sum_eq_zero fun ω hω => if_neg (by
      change ¬ K < width ω
      rwa [← hw ω hω])

/-- Equation (12). For any finite distribution of starting points with a
common rounded initial integer, the total expected conditional entropy
outside the candidates is at most `ε * (E[k] + 1)`. The choice of `K` is
uniform in the finite distribution, the length and the rounding. -/
theorem noncandidate_conditional_entropy_uniform_le (subspace : External.SchlickeweiSubspaceTheorem)
    {a b : ℕ} (ha : 1 < a) (hab : a < b) (hc : a.Coprime b)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ (m : ℕ) (α : ℝ), (1 / 3 ≤ α ∧ α ≤ 2 / 3) →
      ∀ {Ω : Type u} (I : Finset Ω) (p : Ω → ℝ) (x : Ω → ℝ),
        (∀ ω ∈ I, 0 ≤ p ω) → (∑ ω ∈ I, p ω = 1) →
        let y (ω : Ω) := rounded ((b : ℝ) / a) α (x ω)
        (∀ ω ∈ I, ∀ ν ∈ I, y ω 0 = y ν 0) →
        (∑ i ∈ range m, noncandidateConditionalEntropy a b K m i I p y) ≤
          ε * ((∑ ω ∈ I, p ω * (eventCount a b (y ω) 0 m : ℝ)) + 1) := by
  classical
  have ha₀ : 0 < a := by omega
  obtain ⟨K, hK⟩ := noncandidate_prediction_cost_le subspace ha hab hc ε hε
  refine ⟨K, fun m α hα Ω I p x hp hpsum h₀ => ?_⟩
  let y (ω : Ω) := rounded ((b : ℝ) / a) α (x ω)
  let w (i : ℕ) (ω : Ω) := candidateWidth a b (y ω) m i
  let F (i : ℕ) (ω : Ω) := -Real.log (errorPrediction (a + b) (w i ω) (error a b (y ω) i))
  let k (ω : Ω) : ℝ := eventCount a b (y ω) 0 m
  have he (ω : Ω) (i : ℕ) : error a b (y ω) i ∈ errorAlphabet (a + b) := by
    have hh := abs_error_le (b := b) (ne_of_gt ha₀) (x := x ω) hα i
    have h : |(error a b (y ω) i : ℝ)| ≤ (a : ℝ) + b :=
      hh.trans (mul_le_of_le_one_left (by positivity) (by norm_num))
    exact mem_Icc.mpr (abs_le.mp (by exact_mod_cast h))
  change (∑ i ∈ range m, noncandidateConditionalEntropy a b K m i I p y) ≤ ε * (∑ ω ∈ I, p ω * k ω + 1)
  calc
    _ ≤ ∑ i ∈ range m, ∑ ω ∈ I, if K < w i ω then p ω * F i ω else 0 :=
      sum_le_sum fun i _ => noncandidateConditionalEntropy_le_prediction ha₀
        (a + b) rfl m K i I p y hp h₀ (fun ω _ => he ω i)
    _ = ∑ ω ∈ I, p ω * ∑ i ∈ (range m).filter (fun i => K < w i ω), F i ω := by
      rw [sum_comm]
      refine sum_congr rfl fun ω _ => ?_
      rw [sum_filter, mul_sum]
      exact sum_congr rfl fun j _ => by split <;> simp [*]
    _ ≤ ∑ ω ∈ I, p ω * (ε * (k ω + 1)) :=
      sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (hK m α (x ω) hα) (hp ω hω)
    _ = _ := by
      simp_rw [mul_left_comm (p _), mul_add (p _), mul_one]
      rw [← mul_sum, sum_add_distrib, hpsum]

/-- Equation (12) specialized to a fixed sample type. -/
theorem noncandidate_conditional_entropy_le (subspace : External.SchlickeweiSubspaceTheorem)
    {a b : ℕ} (ha : 1 < a) (hab : a < b) (hc : a.Coprime b)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ (m : ℕ) (α : ℝ), (1 / 3 ≤ α ∧ α ≤ 2 / 3) →
      ∀ (I : Finset Ω) (p : Ω → ℝ) (x : Ω → ℝ),
        (∀ ω ∈ I, 0 ≤ p ω) → (∑ ω ∈ I, p ω = 1) →
        let y (ω : Ω) := rounded ((b : ℝ) / a) α (x ω)
        (∀ ω ∈ I, ∀ ν ∈ I, y ω 0 = y ν 0) →
        (∑ i ∈ range m, noncandidateConditionalEntropy a b K m i I p y) ≤
          ε * ((∑ ω ∈ I, p ω * (eventCount a b (y ω) 0 m : ℝ)) + 1) := by
  obtain ⟨K, hK⟩ := noncandidate_conditional_entropy_uniform_le subspace ha hab hc ε hε
  exact ⟨K, fun m α hα I => hK m α hα I⟩

end RationalSelfSimilarMeasures.RoundedOrbit
