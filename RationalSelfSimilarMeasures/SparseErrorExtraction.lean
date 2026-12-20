import RationalSelfSimilarMeasures.RoundedOrbit
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Filter.AtTopBot.Finite

/-! Uniform counterexamples and clustering the terms of (9) on a subsequence. -/

open Filter Finset

namespace RationalSelfSimilarMeasures.RoundedOrbit

private theorem constant_or_divergent_subsequence (f : ℕ → ℕ) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      ((∃ k, ∀ n, f (u n) = k) ∨ Tendsto (f ∘ u) atTop atTop) := by
  by_cases h : ∃ k, ∃ᶠ n in atTop, f n = k
  · obtain ⟨k, hk⟩ := h
    obtain ⟨u, hu, h⟩ := extraction_of_frequently_atTop hk
    exact ⟨u, hu, Or.inl ⟨k, h⟩⟩
  · refine ⟨id, strictMono_id, Or.inr ?_⟩
    apply tendsto_atTop.2
    intro b
    have h' : ∀ k : ℕ, ∀ᶠ n in atTop, f n ≠ k := fun k =>
      not_frequently.mp (fun hk => h ⟨k, hk⟩)
    filter_upwards [(eventually_all_finset (range b)).2 (fun k _ => h' k)] with n hn
    by_contra! hlt
    exact hn (f n) (mem_range.mpr hlt) rfl

private theorem simultaneous_subsequence {ι : Type*} (I : Finset ι) (f : ι → ℕ → ℕ) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ i ∈ I,
      (∃ k, ∀ n, f i (u n) = k) ∨ Tendsto (f i ∘ u) atTop atTop := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | @insert i I hi ih =>
    obtain ⟨u, hu, hI⟩ := ih
    obtain ⟨v, hv, hv'⟩ := constant_or_divergent_subsequence (f i ∘ u)
    refine ⟨u ∘ v, hu.comp hv, fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl | hj
    · exact hv'
    · rcases hI j hj with ⟨k, hk⟩ | ht
      · exact Or.inl ⟨k, fun n => hk (v n)⟩
      · exact Or.inr (ht.comp hv.tendsto_atTop)

private theorem merge_fixed_gaps (r : ℚ) (e : ℕ → ℕ → ℕ) (I : Finset ℕ)
    (c : ℕ → ℚ) (he : ∀ n, Monotone (e n))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i < j →
      (∃ k, ∀ n, e n j - e n i = k) ∨ Tendsto (fun n => e n j - e n i) atTop atTop) :
    ∃ J ⊆ I, ∃ d : ℕ → ℚ, (∀ j ∈ J, d j ≠ 0) ∧
      (∀ i ∈ J, ∀ j ∈ J, i < j → Tendsto (fun n => e n j - e n i) atTop atTop) ∧
      ∀ n, ∑ j ∈ I, c j * r ^ e n j = ∑ j ∈ J, d j * r ^ e n j := by
  classical
  by_cases h : ∃ i ∈ I, ∃ j ∈ I, i < j ∧ ∃ k, ∀ n, e n j - e n i = k
  · obtain ⟨i, hi, j, hj, hij, k, hk⟩ := h
    let c' := Function.update c i (c i + c j * r ^ k)
    obtain ⟨J, hJ, d, hne, hg, hsum⟩ := merge_fixed_gaps r e (I.erase j) c' he
      (fun i hi j hj => hd i (mem_of_mem_erase hi) j (mem_of_mem_erase hj))
    refine ⟨J, hJ.trans (erase_subset _ _), d, hne, hg, fun n => ?_⟩
    have hi' : i ∈ I.erase j := mem_erase.mpr ⟨hij.ne, hi⟩
    have he' : e n j = e n i + k := by
      have := he n hij.le
      specialize hk n
      omega
    rw [← hsum, ← sum_erase_add _ _ hj, ← sum_erase_add _ _ hi', ← sum_erase_add _ _ hi']
    have hc : (∑ l ∈ (I.erase j).erase i, c' l * r ^ e n l) =
        ∑ l ∈ (I.erase j).erase i, c l * r ^ e n l :=
      sum_congr rfl fun l hl => by simp [c', (mem_erase.mp hl).1]
    rw [hc, show c' i = c i + c j * r ^ k by simp [c'], he', pow_add]
    ring
  · let J := I.filter fun j => c j ≠ 0
    refine ⟨J, filter_subset _ _, c, (fun j hj => (mem_filter.mp hj).2),
      fun i hi j hj hij => ?_, fun n => ?_⟩
    · obtain ⟨hi, _⟩ := mem_filter.mp hi
      obtain ⟨hj, _⟩ := mem_filter.mp hj
      exact (hd i hi j hj hij).resolve_left (fun hk => h ⟨i, hi, j, hj, hij, hk⟩)
    · rw [show J = I.filter (fun j => c j ≠ 0) from rfl, sum_filter]
      exact sum_congr rfl fun j _ => by by_cases hj : c j = 0 <;> simp [hj]
termination_by I.card
decreasing_by exact card_erase_lt_of_mem hj

/-- A finite sum of powers with fixed coefficients can be regrouped along
a subsequence so that all surviving exponent gaps diverge. -/
theorem regroup_sparse_powers (r : ℚ) (e : ℕ → ℕ → ℕ) (I : Finset ℕ)
    (c : ℕ → ℚ) (he : ∀ n, Monotone (e n)) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∃ J ⊆ I, ∃ d : ℕ → ℚ,
      (∀ j ∈ J, d j ≠ 0) ∧
      (∀ i ∈ J, ∀ j ∈ J, i < j → Tendsto (fun n => e (u n) j - e (u n) i) atTop atTop) ∧
      ∀ n, ∑ j ∈ I, c j * r ^ e (u n) j = ∑ j ∈ J, d j * r ^ e (u n) j := by
  obtain ⟨u, hu, h⟩ := simultaneous_subsequence (I ×ˢ I)
    (fun (ij : ℕ × ℕ) n => e n ij.2 - e n ij.1)
  exact ⟨u, hu, merge_fixed_gaps r (e ∘ u) I c (fun n => he (u n))
    (fun i hi j hj _ => h (i, j) (mem_product.mpr ⟨hi, hj⟩))⟩

private theorem normalized_error_sum {a b : ℕ} (hb : b ≠ 0) (y : ℕ → ℤ) (l m : ℕ) :
    ((a : ℚ) / b) ^ m * (y (l + m) : ℚ) = (y l : ℚ) +
      ∑ i ∈ (range m).filter (fun i => error a b y (l + i) ≠ 0),
        (error a b y (l + i) : ℚ) / b * ((a : ℚ) / b) ^ i := by
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hcast : (a : ℚ) ^ m * (y (l + m) : ℚ) = (b : ℚ) ^ m * (y l : ℚ) +
      ∑ i ∈ range m, (error a b y (l + i) : ℚ) * (a : ℚ) ^ i * (b : ℚ) ^ (m - 1 - i) := by
    exact_mod_cast error_sum_identity a b y l m
  rw [div_pow, div_mul_eq_mul_div, hcast, add_div, mul_div_cancel_left₀ _ (pow_ne_zero _ hbQ),
    sum_div, sum_filter]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hm : m = (m - 1 - i) + (i + 1) := by have := mem_range.mp hi; omega
  by_cases hz : error a b y (l + i) = 0
  · simp [hz]
  · rw [if_pos hz, div_pow, show (b : ℚ) ^ m = (b : ℚ) ^ (m - 1 - i) * (b : ℚ) ^ (i + 1) by
      rw [← pow_add, ← hm], pow_succ]
    field_simp

/-- Given a sequence of proportional windows with boundedly many events,
the normalized iteration identity has a fixed sparse form on a subsequence. -/
theorem extract_sparse_error_identity {a b : ℕ} (hb : b ≠ 0)
    (y : ℕ → ℕ → ℤ) (l m : ℕ → ℕ) (B Q : ℕ)
    (hcount : ∀ n, eventCount a b (y n) (l n) (m n) ≤ Q)
    (herror : ∀ n i, |error a b (y n) i| ≤ (B : ℤ)) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∃ (J : Finset ℕ) (c : ℕ → ℚ) (e : ℕ → ℕ → ℕ),
      (∀ j ∈ J, c j ≠ 0) ∧ (∀ n, Monotone (e n)) ∧
      (∀ n j, j ∈ J → e n j < m (u n)) ∧
      (∀ i ∈ J, ∀ j ∈ J, i < j → Tendsto (fun n => e n j - e n i) atTop atTop) ∧
      (∀ n, ((a : ℚ) / b) ^ m (u n) * (y (u n) (l (u n) + m (u n)) : ℚ) =
        (y (u n) (l (u n)) : ℚ) + ∑ j ∈ J, c j * ((a : ℚ) / b) ^ e n j) := by
  classical
  let events (n : ℕ) := (range (m n)).filter (fun i => error a b (y n) (l n + i) ≠ 0)
  have hfreq : ∃ᶠ n : ℕ in atTop, ∃ d : Fin (Q + 1), (events n).card = d := by
    exact (Eventually.of_forall fun n => ⟨⟨(events n).card, by
      have := hcount n
      exact Nat.lt_succ_of_le this⟩, rfl⟩).frequently
  obtain ⟨d, hd⟩ := frequently_exists.mp hfreq
  obtain ⟨u, hu, hcard⟩ := extraction_of_frequently_atTop hd
  let i (n : ℕ) := (events (u n)).orderEmbOfFin (hcard n)
  let Z := Finset.Icc (-(B : ℤ)) (B : ℤ)
  let f (n : ℕ) (j : Fin (d : ℕ)) : Z :=
    ⟨error a b (y (u n)) (l (u n) + i n j), mem_Icc.mpr (abs_le.mp (herror _ _))⟩
  have hfreq' : ∃ᶠ n : ℕ in atTop, ∃ g : Fin (d : ℕ) → Z, f n = g :=
    (Eventually.of_forall fun n => ⟨f n, rfl⟩).frequently
  obtain ⟨g, hg⟩ := frequently_exists.mp hfreq'
  obtain ⟨v, hv, hf⟩ := extraction_of_frequently_atTop hg
  let e (n j : ℕ) : ℕ := if h : j < (d : ℕ) then i (v n) ⟨j, h⟩ else m (u (v n))
  let c (j : ℕ) : ℚ := if h : j < (d : ℕ) then ((g ⟨j, h⟩ : ℤ) : ℚ) / b else 0
  have hmem (n : ℕ) (j : Fin (d : ℕ)) : i n j ∈ events (u n) := orderEmbOfFin_mem _ _ _
  have hlt (n j : ℕ) (hj : j ∈ range (d : ℕ)) : e n j < m (u (v n)) := by
    rw [show e n j = i (v n) ⟨j, mem_range.mp hj⟩ by simp [e, mem_range.mp hj]]
    exact mem_range.mp (mem_filter.mp (hmem _ _)).1
  have he (n : ℕ) : Monotone (e n) := by
    intro j k hjk
    by_cases hk : k < (d : ℕ)
    · have hj := hjk.trans_lt hk
      simpa only [e, dif_pos hj, dif_pos hk] using (i (v n)).monotone (show
        (⟨j, hj⟩ : Fin (d : ℕ)) ≤ ⟨k, hk⟩ from hjk)
    · rw [show e n k = m (u (v n)) by simp [e, hk]]
      by_cases hj : j < (d : ℕ)
      · exact (hlt n j (mem_range.mpr hj)).le
      · simp [e, hj]
  have hsum (n : ℕ) : ((a : ℚ) / b) ^ m (u (v n)) * (y (u (v n))
      (l (u (v n)) + m (u (v n))) : ℚ) = (y (u (v n)) (l (u (v n))) : ℚ) +
      ∑ j ∈ range (d : ℕ), c j * ((a : ℚ) / b) ^ e n j := by
    rw [normalized_error_sum hb, ← Fin.sum_univ_eq_sum_range
      (fun j => c j * ((a : ℚ) / b) ^ e n j)]
    congr 1
    change (∑ j ∈ events (u (v n)), (error a b (y (u (v n))) (l (u (v n)) + j) : ℚ) /
      b * ((a : ℚ) / b) ^ j) = _
    rw [← map_orderEmbOfFin_univ (events (u (v n))) (hcard (v n)), sum_map]
    refine sum_congr rfl fun j _ => ?_
    have hh : (f (v n) j : ℤ) = (g j : ℤ) := congrArg (fun z => (z j : ℤ)) (hf n)
    change ((f (v n) j : ℤ) : ℚ) / b * ((a : ℚ) / b) ^ i (v n) j = _
    rw [hh]
    simp [e, c, j.isLt]
  obtain ⟨w, hw, J, hJ, c', hc', hgap, hgroup⟩ :=
    regroup_sparse_powers ((a : ℚ) / b) e (range (d : ℕ)) c he
  refine ⟨u ∘ v ∘ w, hu.comp (hv.comp hw), J, c', e ∘ w, hc', fun n => he (w n),
    fun n j hj => hlt (w n) j (hJ hj), hgap, fun n => ?_⟩
  simpa only [Function.comp_apply, hgroup n] using hsum (w n)

end RationalSelfSimilarMeasures.RoundedOrbit
