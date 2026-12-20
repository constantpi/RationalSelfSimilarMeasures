import Mathlib.Data.Finset.Powerset
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! The finite packing argument of audit §2.1. -/

open Finset

namespace RationalSelfSimilarMeasures.FinitePacking

variable {X : Type*} [PseudoMetricSpace X]

/-- A subset is separated at scale `r` when every two distinct points
are at distance at least `r`. -/
def Separated (r : ℝ) (E : Finset X) : Prop :=
  (↑E : Set X).Pairwise fun x y => r ≤ dist x y

/-- The largest cardinality of an `r`-separated subset of `P`. -/
noncomputable def packingNumber (P : Finset X) (r : ℝ) : ℕ := by
  classical
  exact (P.powerset.filter (Separated r)).sup Finset.card

theorem card_le_packingNumber {r : ℝ} {E P : Finset X}
    (hEP : E ⊆ P) (hE : Separated r E) : E.card ≤ packingNumber P r := by
  classical
  exact le_sup (mem_filter.mpr ⟨mem_powerset.mpr hEP, hE⟩)

theorem packingNumber_le_card (P : Finset X) (r : ℝ) : packingNumber P r ≤ P.card := by
  classical
  exact Finset.sup_le fun _ h => card_le_card (mem_powerset.mp (mem_filter.mp h).1)

theorem exists_packing (P : Finset X) (r : ℝ) :
    ∃ E ⊆ P, Separated r E ∧ E.card = packingNumber P r := by
  classical
  let S := P.powerset.filter (Separated r)
  have hS : S.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by
    simp [Separated, Set.Pairwise]⟩⟩
  obtain ⟨E, hE, hmax⟩ := exists_max_image S Finset.card hS
  exact ⟨E, mem_powerset.mp (mem_filter.mp hE).1, (mem_filter.mp hE).2,
    le_antisymm (le_sup hE) (Finset.sup_le hmax)⟩

/-- Packing numbers decrease as the required separation increases. -/
theorem packingNumber_antitone (P : Finset X) : Antitone (packingNumber P) := by
  intro r R h
  obtain ⟨E, hEP, hE, hcard⟩ := exists_packing P R
  rw [← hcard]
  exact card_le_packingNumber hEP (fun _ hx _ hy hne => h.trans (hE hx hy hne))

private theorem exists_near_of_maximal {P U : Finset X} {r : ℝ}
    (hr : 0 < r) (hUP : U ⊆ P) (hsep : Separated r U) (hcard : U.card = packingNumber P r)
    (x : X) (hx : x ∈ P) : ∃ u ∈ U, dist x u < r := by
  classical
  by_contra h
  push Not at h
  have hnot : x ∉ U := fun hu => by have hh := h x hu; rw [dist_self] at hh; linarith
  have hsep' : Separated r (insert x U) := by
    intro a ha b hb hab
    have ha' : a ∈ insert x U := ha
    have hb' : b ∈ insert x U := hb
    rcases mem_insert.mp ha' with rfl | hUa <;> rcases mem_insert.mp hb' with rfl | hUb
    · exact (hab rfl).elim
    · exact h b hUb
    · rw [dist_comm]; exact h a hUa
    · exact hsep hUa hUb hab
  have hle := card_le_packingNumber (insert_subset hx hUP) hsep'
  rw [card_insert_of_notMem hnot, hcard] at hle
  omega

/-- At one scale, counting pairs via a maximal separated set costs only
the difference of the two packing numbers. The family is indexed, so
repeated pairs are allowed. The local count bound includes multiplicity. -/
theorem card_le_packing_drop {ι : Type*} (P : Finset X) (I : Finset ι)
    (x y : ι → X) {r R C : ℝ} (hr : 0 < r) (hsmall : 2 * r ≤ C)
    (hlarge : C ≤ R - 2 * r) (B : ℕ)
    (hP : ∀ i ∈ I, x i ∈ P ∧ y i ∈ P)
    (hpair : ∀ i ∈ I, 2 * r ≤ dist (x i) (y i) ∧ dist (x i) (y i) ≤ C)
    (hlocal : ∀ u, (I.filter fun i => dist (x i) u < C + r).card ≤ B) :
    I.card ≤ B * (packingNumber P r - packingNumber P R) := by
  classical
  obtain ⟨E, hEP, hE, hEcard⟩ := exists_packing P R
  let V := P.filter (fun v => ∀ u ∈ E, r ≤ dist v u)
  have hend (i : ι) (hi : i ∈ I) : x i ∈ V ∨ y i ∈ V := by
    by_contra h
    push Not at h
    obtain ⟨hx, hy⟩ := h
    have hex : ∃ u ∈ E, dist (x i) u < r := by
      have h' : ¬∀ u ∈ E, r ≤ dist (x i) u := fun h' => hx (mem_filter.mpr ⟨(hP i hi).1, h'⟩)
      push Not at h'
      exact h'
    have hey : ∃ v ∈ E, dist (y i) v < r := by
      have h' : ¬∀ v ∈ E, r ≤ dist (y i) v := fun h' => hy (mem_filter.mpr ⟨(hP i hi).2, h'⟩)
      push Not at h'
      exact h'
    obtain ⟨u, hu, hxu⟩ := hex
    obtain ⟨v, hv, hyv⟩ := hey
    by_cases huv : u = v
    · subst v
      have hh := dist_triangle (x i) u (y i)
      rw [dist_comm u (y i)] at hh
      linarith only [(hpair i hi).1, hh, hxu, hyv]
    · have hh := dist_triangle u (x i) v
      have hh' := dist_triangle (x i) (y i) v
      rw [dist_comm u (x i)] at hh
      linarith only [hE hu hv huv, hh, hh', (hpair i hi).2, hlarge, hxu, hyv]
  obtain ⟨U, hUV, hU, hUcard⟩ := exists_packing V r
  have hsep : Separated r (E ∪ U) := by
    intro a ha b hb hab
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact (by linarith : r ≤ R).trans (hE ha hb hab)
    · rw [dist_comm]; exact (mem_filter.mp (hUV hb)).2 a ha
    · exact (mem_filter.mp (hUV ha)).2 b hb
    · exact hU ha hb hab
  have hd : Disjoint E U := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    have h := (mem_filter.mp (hUV hu')).2 u hu
    rw [dist_self] at h
    linarith
  have hcardU := card_le_packingNumber (union_subset hEP (hUV.trans (filter_subset _ _))) hsep
  rw [card_union_of_disjoint hd, hEcard] at hcardU
  have hassign (i : ι) (hi : i ∈ I) : ∃ u ∈ U, dist (x i) u < C + r := by
    rcases hend i hi with hx | hy
    · obtain ⟨u, hu, hdist⟩ := exists_near_of_maximal hr hUV hU hUcard _ hx
      exact ⟨u, hu, by linarith⟩
    · obtain ⟨u, hu, hdist⟩ := exists_near_of_maximal hr hUV hU hUcard _ hy
      exact ⟨u, hu, by linarith only [hdist, (hpair i hi).2, dist_triangle (x i) (y i) u]⟩
  have hcount : I.card ≤ U.card * B := by
    have hcover : I ⊆ U.biUnion (fun u => I.filter fun i => dist (x i) u < C + r) := by
      intro i hi
      obtain ⟨u, hu, hdist⟩ := hassign i hi
      exact mem_biUnion.mpr ⟨u, hu, mem_filter.mpr ⟨hi, hdist⟩⟩
    calc
      _ ≤ _ := card_le_card hcover
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ _u ∈ U, B := sum_le_sum fun u _ => hlocal u
      _ = _ := by simp
  exact hcount.trans (by rw [mul_comm U.card]; exact Nat.mul_le_mul_left B (by omega))

/-- Telescoping bound for the packing drop across a fixed number of
scales. This permits arbitrary monotone scales, including shifted dyadic
scales and the lacunary scales used in §6.2. -/
theorem sum_packing_drop_le (P : Finset X) (r : ℕ → ℝ) (hr : Monotone r) (n h : ℕ) :
    (∑ j ∈ range n, (packingNumber P (r j) - packingNumber P (r (j + h)))) ≤ h * P.card := by
  let N (j : ℕ) := packingNumber P (r j)
  have hmono : Antitone N := (packingNumber_antitone P).comp_monotone hr
  have hs (j : ℕ) : N j - N (j + h) + N (j + h) = N j :=
    Nat.sub_add_cancel (hmono (Nat.le_add_right ..))
  have hsum := sum_congr (s₁ := range n) rfl (fun j _ => hs j)
  rw [sum_add_distrib] at hsum
  change (∑ j ∈ range n, (N j - N (j + h))) + (∑ j ∈ range n, N (j + h)) =
    (∑ j ∈ range n, N j) at hsum
  have hswap : (∑ j ∈ range n, N j) + ∑ j ∈ range h, N (n + j) =
      (∑ j ∈ range h, N j) + ∑ j ∈ range n, N (j + h) := by
    rw [← sum_range_add, Nat.add_comm n h, sum_range_add]
    simp only [Nat.add_comm]
  have hemp : (∑ j ∈ range h, N j) ≤ h * P.card := by
    simpa using (sum_le_sum (s := range h) (fun j _ => packingNumber_le_card P (r j)))
  change (∑ j ∈ range n, (N j - N (j + h))) ≤ _
  omega

/-- The total number of pairs across finitely many scales. The lower and
upper packing radii are a fixed number `h` of steps apart. -/
theorem sum_card_le_of_multiscale_pairs {ι : Type*} (P : Finset X)
    (I : ℕ → Finset ι) (x y : ℕ → ι → X) (r C : ℕ → ℝ)
    (hr : Monotone r) (n h B : ℕ)
    (hpos : ∀ j < n, 0 < r j)
    (hrange : ∀ j < n, 2 * r j ≤ C j ∧ C j ≤ r (j + h) - 2 * r j)
    (hP : ∀ j < n, ∀ i ∈ I j, x j i ∈ P ∧ y j i ∈ P)
    (hpair : ∀ j < n, ∀ i ∈ I j, 2 * r j ≤ dist (x j i) (y j i) ∧
      dist (x j i) (y j i) ≤ C j)
    (hlocal : ∀ j < n, ∀ u, (letI := Classical.propDecidable;
      (I j).filter fun i => dist (x j i) u < C j + r j).card ≤ B) :
    (∑ j ∈ range n, (I j).card) ≤ B * h * P.card := by
  classical
  calc
    _ ≤ ∑ j ∈ range n, B * (packingNumber P (r j) - packingNumber P (r (j + h))) := by
      refine sum_le_sum fun j hj => ?_
      have hj' := mem_range.mp hj
      exact card_le_packing_drop P (I j) (x j) (y j) (hpos j hj') (hrange j hj').1
        (hrange j hj').2 B (hP j hj') (hpair j hj') (hlocal j hj')
    _ ≤ _ := by
      rw [← mul_sum, mul_assoc]
      exact Nat.mul_le_mul_left B (sum_packing_drop_le P r hr n h)

end RationalSelfSimilarMeasures.FinitePacking
