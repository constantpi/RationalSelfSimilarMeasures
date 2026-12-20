import RationalSelfSimilarMeasures.FinitePacking
import RationalSelfSimilarMeasures.OrbitRebase

/-! The deterministic count of the marked windows in §6.2. -/

open Finset

namespace RationalSelfSimilarMeasures.RoundedOrbit

private def scale (A j : ℕ) := (8 * A + 9) ^ (j + 1)

private theorem scale_pos (A j : ℕ) : 0 < scale A j := by unfold scale; positivity

private theorem scale_mono (A : ℕ) : Monotone (scale A) := by
  intro j k hjk
  exact Nat.pow_le_pow_right (by omega) (by omega)

private theorem scale_gap (A : ℕ) {j k : ℕ} (h : j < k) :
    (8 * A + 9) * scale A j ≤ scale A k := by
  calc
    _ = scale A (j + 1) := by unfold scale; exact (pow_succ' _ _).symm
    _ ≤ _ := scale_mono A (Nat.succ_le_of_lt h)

private def window (A j i : ℕ) : Finset ℕ :=
  Ico (i + 1 + scale A j) (i + 1 + A * scale A j)

private def neighbor (A : ℕ) (P : Finset ℕ) (j i : ℕ) : Prop :=
  ∃ i' ∈ P, i < i' ∧ scale A j ≤ 2 * (i' - i) ∧ i' - i ≤ (2 * A + 2) * scale A j

private theorem windows_disjoint {A : ℕ} {P : Finset ℕ} {w : ℕ → ℕ}
    (hA : 1 < A)
    (hgap : ∀ i ∈ P, ∀ i' ∈ P, i < i' → w i' < i' - i)
    {j k i i' : ℕ} (hi : i ∈ P) (hi' : i' ∈ P)
    (hw : 4 * A * scale A j ≤ w i) (hw' : 4 * A * scale A k ≤ w i')
    (hn : ¬ neighbor A P j i) (hn' : ¬ neighbor A P k i')
    (hne : j ≠ k ∨ i ≠ i') : Disjoint (window A j i) (window A k i') := by
  rw [Finset.disjoint_left]
  intro t ht ht'
  obtain ⟨hl, hr⟩ := mem_Ico.mp ht
  obtain ⟨hl', hr'⟩ := mem_Ico.mp ht'
  by_cases hij : i = i'
  · subst i'
    have hh : j ≠ k := hne.resolve_right (fun h => h rfl)
    rcases lt_or_gt_of_ne hh with hh | hh
    · have h := (Nat.mul_le_mul_right (scale A j) (show A ≤ 8 * A + 9 by omega)).trans
        (scale_gap A hh)
      omega
    · have h := (Nat.mul_le_mul_right (scale A k) (show A ≤ 8 * A + 9 by omega)).trans
        (scale_gap A hh)
      omega
  · have hforward (j k i i' : ℕ) (hi : i ∈ P) (hi' : i' ∈ P) (hii : i < i')
        (hw' : 4 * A * scale A k ≤ w i') (hn : ¬ neighbor A P j i)
        (hl : i + 1 + scale A j ≤ t) (hr : t < i + 1 + A * scale A j)
        (hl' : i' + 1 + scale A k ≤ t) (hr' : t < i' + 1 + A * scale A k) : False := by
      have hg := hgap i hi i' hi' hii
      have hjk : k < j := by
        by_contra! h
        have hm := Nat.mul_le_mul_left A (scale_mono A h)
        rw [Nat.mul_assoc] at hw'
        omega
      have hsmall : 2 * (A * scale A k) ≤ scale A j := by
        rw [← Nat.mul_assoc]
        exact (Nat.mul_le_mul_right _ (by omega)).trans (scale_gap A hjk)
      have hbig : A * scale A j ≤ (2 * A + 2) * scale A j :=
        Nat.mul_le_mul_right _ (by omega)
      exact hn ⟨i', hi', hii, by omega, by omega⟩
    rcases lt_or_gt_of_ne hij with hij | hij
    · exact hforward j k i i' hi hi' hij hw' hn hl hr hl' hr'
    · exact hforward k j i' i hi' hi hij hw hn' hl' hr' hl hr

private theorem card_ball_le_two {ι : Type*} (I : Finset ι) (x : ι → ℝ) (u L : ℝ)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → L ≤ dist (x i) (x j)) :
    (I.filter fun i => dist (x i) u < L).card ≤ 2 := by
  classical
  let J := I.filter fun i => dist (x i) u < L
  have hhalf (side : Bool) :
      (J.filter fun i => if side then x i ≤ u else u < x i).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi, hiu⟩ := mem_filter.mp hi
    obtain ⟨hj, hju⟩ := mem_filter.mp hj
    obtain ⟨hi, hdi⟩ := mem_filter.mp hi
    obtain ⟨hj, hdj⟩ := mem_filter.mp hj
    by_contra h
    have hd := hsep i hi j hj h
    simp only [Real.dist_eq] at hdi hdj hd
    cases side <;> simp only [Bool.false_eq_true, if_false, if_true] at hiu hju
    all_goals
      rcases le_total (x i) (x j) with hle | hle
      · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hd
        have hlo := (abs_lt.mp hdi).1
        have hhi := (abs_lt.mp hdj).2
        linarith only [hd, hiu, hju, hlo, hhi]
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hd
        have hlo := (abs_lt.mp hdj).1
        have hhi := (abs_lt.mp hdi).2
        linarith only [hd, hiu, hju, hlo, hhi]
  have ht := hhalf true
  have hf := hhalf false
  simp only [ite_true, Bool.false_eq_true, if_false] at ht hf
  have hsum := card_filter_add_card_filter_not (s := J) (p := fun i => x i ≤ u)
  simp only [not_le] at hsum
  change J.card ≤ 2
  omega

private noncomputable def eligible (A : ℕ) (P : Finset ℕ) (w : ℕ → ℕ) (j₀ j : ℕ) :
    Finset ℕ := P.filter fun i => j₀ ≤ j ∧ 4 * A * scale A j ≤ w i

private noncomputable def crowded (A : ℕ) (P : Finset ℕ) (w : ℕ → ℕ) (j₀ j : ℕ) :
    Finset ℕ := by
  classical
  exact (eligible A P w j₀ j).filter (neighbor A P j)

private noncomputable def isolated (A : ℕ) (P : Finset ℕ) (w : ℕ → ℕ) (j₀ j : ℕ) :
    Finset ℕ := by
  classical
  exact (eligible A P w j₀ j).filter fun i => ¬neighbor A P j i

private theorem eligible_card_split (A : ℕ) (P : Finset ℕ) (w : ℕ → ℕ) (j₀ j : ℕ) :
    (eligible A P w j₀ j).card = (crowded A P w j₀ j).card + (isolated A P w j₀ j).card := by
  classical
  exact (card_filter_add_card_filter_not (p := neighbor A P j)).symm

private theorem crowded_count_le (A : ℕ) (hA : 1 < A) (P : Finset ℕ) (w : ℕ → ℕ) (j₀ n : ℕ)
    (hgap : ∀ i ∈ P, ∀ i' ∈ P, i < i' → w i' < i' - i) :
    (∑ j ∈ range n, (crowded A P w j₀ j).card) ≤ 4 * P.card := by
  classical
  let R : ℝ := (8 * A + 9 : ℕ)
  let r (j : ℕ) := R ^ j
  let C (j : ℕ) := (2 * (A : ℝ) + 2) * scale A j
  let I := crowded A P w j₀
  let x (_ i : ℕ) : ℝ := i
  let M := P.image (fun i : ℕ => (i : ℝ))
  have hw (j i : ℕ) (hi : i ∈ I j) : i ∈ P ∧ 4 * A * scale A j ≤ w i ∧ neighbor A P j i := by
    obtain ⟨h, hne⟩ := mem_filter.mp hi
    exact ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.2, hne⟩
  let j' (j i : ℕ) := if h : i ∈ I j then Classical.choose (hw j i h).2.2 else i
  have hj' (j i : ℕ) (hi : i ∈ I j) :
      j' j i ∈ P ∧ i < j' j i ∧ scale A j ≤ 2 * (j' j i - i) ∧
        j' j i - i ≤ (2 * A + 2) * scale A j := by
    rw [show j' j i = Classical.choose (hw j i hi).2.2 by simp [j', hi]]
    exact Classical.choose_spec (hw j i hi).2.2
  have hR : R = 8 * (A : ℝ) + 9 := by simp [R]
  have hRpos : 1 ≤ R := by rw [hR]; linarith [Nat.cast_nonneg (α := ℝ) A]
  have hr : Monotone r := fun _ _ h => pow_le_pow_right₀ hRpos h
  have hrpos (j : ℕ) : 0 < r j := pow_pos (zero_lt_one.trans_le hRpos) _
  have hscale (j : ℕ) : (scale A j : ℝ) = R * r j := by
    simp [scale, R, r, pow_succ']
  have hA' : (2 : ℝ) ≤ A := by exact_mod_cast hA
  have haux (j : ℕ) :
      4 * r j ≤ (scale A j : ℝ) ∧ 2 * r j ≤ C j ∧
      C j + 2 * r j ≤ r (j + 2) ∧ C j + r j ≤ 4 * (A : ℝ) * scale A j := by
    have hr₀ := (hrpos j).le
    have hrR : r (j + 2) = r j * R ^ 2 := by simp [r, pow_add]
    rw [hrR]
    dsimp only [C]
    rw [hscale, hR]
    constructor
    · nlinarith only [hr₀, mul_nonneg (Nat.cast_nonneg (α := ℝ) A) hr₀]
    constructor
    · have h₁ := mul_nonneg (show 0 ≤ (A : ℝ) by linarith) hr₀
      have h₂ := mul_nonneg (show 0 ≤ (A : ℝ) by linarith) h₁
      nlinarith only [hr₀, h₁, h₂]
    constructor
    · have h₁ := mul_nonneg (show 0 ≤ (A : ℝ) by linarith) hr₀
      have h₂ := mul_nonneg (show 0 ≤ (A : ℝ) by linarith) h₁
      nlinarith only [hr₀, h₁, h₂]
    · have h₁ := mul_nonneg (show 0 ≤ (A : ℝ) by linarith) hr₀
      have h₂ := mul_nonneg (show 0 ≤ (A : ℝ) - 2 by linarith) h₁
      have h₃ := mul_nonneg (show 0 ≤ (A : ℝ) - 2 by linarith) hr₀
      nlinarith only [hr₀, h₁, h₂, h₃]
  have hplace (j : ℕ) (_ : j < n) (i : ℕ) (hi : i ∈ I j) :
      x j i ∈ M ∧ (j' j i : ℝ) ∈ M :=
    ⟨mem_image_of_mem _ (hw j i hi).1, mem_image_of_mem _ (hj' j i hi).1⟩
  have hp (j : ℕ) (_ : j < n) (i : ℕ) (hi : i ∈ I j) :
      2 * r j ≤ dist (x j i) (j' j i : ℝ) ∧ dist (x j i) (j' j i : ℝ) ≤ C j := by
    obtain ⟨_, hi', hmin, hmax⟩ := hj' j i hi
    have heq : dist (x j i) (j' j i : ℝ) = ((j' j i - i : ℕ) : ℝ) := by
      rw [Real.dist_eq, abs_sub_comm, Nat.cast_sub hi'.le]
      exact abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hi'.le))
    rw [heq]
    have hlo : (scale A j : ℝ) ≤ 2 * ((j' j i - i : ℕ) : ℝ) := by exact_mod_cast hmin
    exact ⟨by linarith only [(haux j).1, hlo], by dsimp [C]; exact_mod_cast hmax⟩
  have hsep (j : ℕ) (i : ℕ) (hi : i ∈ I j) (k : ℕ) (hk : k ∈ I j) (hik : i ≠ k) :
      C j + r j ≤ dist (x j i) (x j k) := by
    have hf (i k : ℕ) (hi : i ∈ I j) (hk : k ∈ I j) (hik : i < k) :
        4 * (A : ℝ) * scale A j ≤ dist (x j i) (x j k) := by
      have hg := hgap i (hw j i hi).1 k (hw j k hk).1 hik
      have hh := (hw j k hk).2.1.trans (Nat.le_of_lt hg)
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hik.le))]
      change _ ≤ (k : ℝ) - i
      rw [← Nat.cast_sub hik.le]
      exact_mod_cast hh
    rcases lt_or_gt_of_ne hik with hik | hki
    · exact (haux j).2.2.2.trans (hf i k hi hk hik)
    · rw [dist_comm]; exact (haux j).2.2.2.trans (hf k i hk hi hki)
  have hsum := FinitePacking.sum_card_le_of_multiscale_pairs M I x (fun j i => (j' j i : ℝ))
    r C hr n 2 2 (fun j _ => hrpos j)
    (fun j _ => ⟨(haux j).2.1, by linarith only [(haux j).2.2.1]⟩)
    hplace hp (fun j _ u => card_ball_le_two _ _ u _ (hsep j))
  exact hsum.trans (Nat.mul_le_mul_left 4 card_image_le)

private theorem isolated_count_le (A : ℕ) (hA : 1 < A) (P E : Finset ℕ) (w : ℕ → ℕ)
    (j₀ n q : ℕ)
    (hgap : ∀ i ∈ P, ∀ i' ∈ P, i < i' → w i' < i' - i)
    (hwindow : ∀ j < n, ∀ i ∈ eligible A P w j₀ j, q ≤ (E ∩ window A j i).card) :
    q * (∑ j ∈ range n, (isolated A P w j₀ j).card) ≤ E.card := by
  classical
  let F := (range n).sigma (isolated A P w j₀)
  let f (p : Σ _ : ℕ, ℕ) := E ∩ window A p.1 p.2
  have hd : (↑F : Set (Σ _ : ℕ, ℕ)).PairwiseDisjoint f := by
    intro p hp p' hp' hne
    obtain ⟨_, hp⟩ := mem_sigma.mp hp
    obtain ⟨_, hp'⟩ := mem_sigma.mp hp'
    have h1 := mem_filter.mp (mem_filter.mp hp).1
    have h2 := mem_filter.mp (mem_filter.mp hp').1
    have hh : p.1 ≠ p'.1 ∨ p.2 ≠ p'.2 := by
      by_contra! h
      exact hne (Sigma.ext h.1 (heq_of_eq h.2))
    exact (windows_disjoint hA hgap h1.1 h2.1 h1.2.2 h2.2.2
      (mem_filter.mp hp).2 (mem_filter.mp hp').2 hh).mono inter_subset_right inter_subset_right
  have hcard (p : Σ _ : ℕ, ℕ) (hp : p ∈ F) : q ≤ (f p).card := by
    obtain ⟨hj, hi⟩ := mem_sigma.mp hp
    exact hwindow _ (mem_range.mp hj) _ (mem_filter.mp hi).1
  have hsub : F.biUnion f ⊆ E := by
    intro i hi
    obtain ⟨p, _, hp⟩ := mem_biUnion.mp hi
    exact (mem_inter.mp hp).1
  have h := (sum_le_sum hcard).trans (le_of_eq (card_biUnion hd).symm)
  simp only [sum_const, nsmul_eq_mul, F, card_sigma, mul_comm _ q] at h
  exact h.trans (card_le_card hsub)

private theorem log_width_le_scale_count {A j₀ w m : ℕ} (hA : 1 < A)
    (hw : 4 * A * (8 * A + 9) ^ (2 * j₀ + 3) ≤ w) (hwm : w ≤ m) :
    Real.log (2 + (w : ℝ)) ≤ 2 * Real.log (8 * (A : ℝ) + 9) *
      ((range m).filter fun j => j₀ ≤ j ∧ 4 * A * scale A j ≤ w).card := by
  let R := 8 * A + 9
  let D := 4 * A
  have hR : 1 < R := by dsimp [R]; omega
  have hD : 0 < D := by dsimp [D]; omega
  let t := w / D
  let J := Nat.log R t
  have hpow : R ^ (2 * j₀ + 3) ≤ t := (Nat.le_div_iff_mul_le hD).mpr
    (by rw [mul_comm]; exact hw)
  have ht : t ≠ 0 := by have hh := Nat.pow_pos (zero_lt_one.trans hR) (n := 2 * j₀ + 3); omega
  have hJ : 2 * j₀ + 3 ≤ J := (Nat.le_log_iff_pow_le hR ht).mpr hpow
  have hRJ : R ^ J ≤ t := Nat.pow_log_le_self _ ht
  have htR : t < R ^ (J + 1) := Nat.lt_pow_succ_log_self hR _
  have hJm : J ≤ m := by
    have hh := (Nat.pow_le_pow_left (show 2 ≤ R by omega) J).trans hRJ
    have hJt := J.lt_two_pow_self.le.trans hh
    exact hJt.trans ((Nat.div_le_self _ _).trans hwm)
  have hi : Ico j₀ J ⊆ (range m).filter (fun j => j₀ ≤ j ∧ D * scale A j ≤ w) := by
    intro j hj
    obtain ⟨hj₀, hjJ⟩ := mem_Ico.mp hj
    have hh := (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hR) (Nat.succ_le_of_lt hjJ)).trans hRJ
    have hm : D * scale A j ≤ w := (Nat.mul_le_mul_left D hh).trans (Nat.mul_div_le _ _)
    exact mem_filter.mpr ⟨mem_range.mpr (hjJ.trans_le hJm), hj₀, hm⟩
  have hc := card_le_card hi
  rw [Nat.card_Ico] at hc
  have hnum : w + 2 ≤ R ^ (J + 2) := by
    have hh := (Nat.div_lt_iff_lt_mul hD).mp htR
    have h1 : 0 < R ^ (J + 1) := Nat.pow_pos (zero_lt_one.trans hR)
    have h2 : R ^ (J + 1) * (D + 1) ≤ R ^ (J + 1) * R :=
      Nat.mul_le_mul_left _ (by dsimp [D, R]; omega)
    rw [show J + 2 = J + 1 + 1 by omega, pow_succ]
    rw [Nat.mul_add, mul_one] at h2
    have hlarge : 2 ≤ R ^ (J + 1) := by
      exact (show 2 ≤ R by omega).trans (by simpa using (Nat.pow_le_pow_right
        (Nat.zero_lt_of_lt hR) (show 1 ≤ J + 1 by omega)))
    omega
  have hRR : (1 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hL : Real.log (2 + (w : ℝ)) ≤ ((J + 2 : ℕ) : ℝ) * Real.log (R : ℝ) := by
    have hnum' : (2 : ℝ) + w ≤ (R : ℝ) ^ (J + 2) := by rw [add_comm]; exact_mod_cast hnum
    simpa only [Real.log_pow] using Real.log_le_log (by positivity) hnum'
  have hh : J + 2 ≤ 2 * ((range m).filter fun j => j₀ ≤ j ∧ 4 * A * scale A j ≤ w).card := by
    change _ ≤ 2 * ((range m).filter fun j => j₀ ≤ j ∧ D * scale A j ≤ w).card
    omega
  have hh' : ((J + 2 : ℕ) : ℝ) ≤ 2 * (((range m).filter fun j =>
      j₀ ≤ j ∧ 4 * A * scale A j ≤ w).card : ℝ) := by exact_mod_cast hh
  unfold R at hL
  push_cast at hL
  have hle := mul_le_mul_of_nonneg_right hh' (Real.log_nonneg hRR.le)
  have hR' : (R : ℝ) = 8 * (A : ℝ) + 9 := by simp [R]
  rw [hR'] at hle
  push_cast at hle
  exact hL.trans (by linarith only [hle])

private theorem eventCount_eq_card_interval (a b : ℕ) (y : ℕ → ℤ) (l k : ℕ) :
    eventCount a b y l k = ((Ico l (l + k)).filter fun i => error a b y i ≠ 0).card := by
  classical
  let f : ℕ ↪ ℕ := ⟨fun i => l + i, fun i j h => Nat.add_left_cancel h⟩
  rw [eventCount, ← card_map f]
  congr 1
  ext j
  constructor
  · intro hj
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
    obtain ⟨hir, he⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (mem_range.mp hir) _⟩, he⟩
  · intro hj
    obtain ⟨hjl, hjr⟩ := mem_Ico.mp (mem_filter.mp hj).1
    have he : l + (j - l) = j := Nat.add_sub_of_le hjl
    exact mem_map.mpr ⟨j - l, mem_filter.mpr ⟨mem_range.mpr (by omega),
      by rw [he]; exact (mem_filter.mp hj).2⟩, he⟩

/-- Equation (11). The width-weighted number of marked events can be made
arbitrarily small relative to the total event count, uniformly in the
length, the starting point and the rounding parameter. -/
theorem noncandidate_event_log_sum_le (subspace : External.SchlickeweiSubspaceTheorem)
    {a b : ℕ} (ha : 1 < a) (hab : a < b) (hc : a.Coprime b)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ (m : ℕ) (α x : ℝ), (1 / 3 ≤ α ∧ α ≤ 2 / 3) →
      let y := rounded ((b : ℝ) / a) α x
      (∑ i ∈ (range m).filter (fun i => error a b y i ≠ 0 ∧ K < candidateWidth a b y m i),
        Real.log (2 + (candidateWidth a b y m i : ℝ))) ≤ ε * (eventCount a b y 0 m : ℝ) := by
  classical
  let β := (b : ℝ) / a
  have haR : 1 < (a : ℝ) := by exact_mod_cast ha
  have hβ : 1 < β := (one_lt_div (zero_lt_one.trans haR)).mpr (by exact_mod_cast hab)
  have hloga := Real.log_pos haR
  obtain ⟨d, hd⟩ := exists_nat_gt (Real.log β / Real.log (a : ℝ))
  have hd' := (div_lt_iff₀ hloga).mp hd
  have hd₀ : 0 < d := by
    by_contra! h
    have hz : d = 0 := by omega
    rw [hz, Nat.cast_zero, zero_mul] at hd'
    exact (not_lt_of_ge (Real.log_nonneg hβ.le)) hd'
  let A := d + 1
  have hA : 1 < A := by dsimp [A]; omega
  let R := 8 * A + 9
  have hR : 1 < R := by dsimp [R]; omega
  let L := Real.log (R : ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hR)
  obtain ⟨q, hq⟩ := exists_nat_gt (4 * L / ε)
  have hEq : 4 * L ≤ ε * (q : ℝ) := by
    have hh := (div_lt_iff₀ hε).mp hq
    linarith only [hh, mul_comm (q : ℝ) ε]
  obtain ⟨j₀, hwin⟩ := proportional_eventCount_unbounded subspace ha hab hc
    (A := A) (by simpa [A, β] using hd') q
  let K := 4 * A * R ^ (2 * j₀ + 3) + R ^ 16
  refine ⟨K, fun m α x hα => ?_⟩
  let y := rounded β α x
  let E := (range m).filter fun i => error a b y i ≠ 0
  let w := candidateWidth a b y m
  let P := E.filter fun i => K < w i
  let W := ∑ i ∈ P, Real.log (2 + (w i : ℝ))
  have hgap (i : ℕ) (hi : i ∈ P) (i' : ℕ) (hi' : i' ∈ P) (hii : i < i') :
      w i' < i' - i := by
    have ho := lt_runStart_of_event hii (mem_filter.mp (mem_filter.mp hi).1).2
    have hy' : w i' ≤ i' - runStart a b y i' := min_le_left _ _
    have huu := runStart_le a b y i'
    omega
  have hblocks (j : ℕ) (_ : j < m) (i : ℕ) (hi : i ∈ eligible A P w j₀ j) :
      q ≤ (E ∩ window A j i).card := by
    obtain ⟨hi, hj₀, hw⟩ := mem_filter.mp hi
    obtain ⟨him, hne⟩ := mem_filter.mp (mem_filter.mp hi).1
    have him' := (mem_range.mp him).le
    let s := scale A j
    have hs : 0 < s := scale_pos _ _
    have hsj : j₀ ≤ s := hj₀.trans ((j.lt_two_pow_self.le).trans
      ((Nat.pow_le_pow_left (show 2 ≤ R by omega) j).trans
        (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hR) (Nat.le_succ _))))
    let T := runCutoff a b y m i
    have hw' : 4 * (A * s) ≤ T - i := by
      rw [← Nat.mul_assoc]
      exact hw.trans (min_le_right _ _)
    have hT : T ≤ m := runCutoff_le y him'
    have hm' : i + 1 + A * s ≤ m := by
      have hsa : s ≤ A * s := by simpa using Nat.mul_le_mul_right s (show 1 ≤ A by omega)
      omega
    have hAs : s ≤ A * s := by simpa using Nat.mul_le_mul_right s (show 1 ≤ A by omega)
    have hAs1 : A * s = s + (A - 1) * s := by rw [← one_add_mul, Nat.add_sub_of_le hA.le]
    have hTi : i < T := by omega
    have hwidth : s + (A - 1) * s + 1 ≤ T - i := by omega
    obtain ⟨hx', hreb⟩ := rebase_eventWindow ha hc hα m i him' hne hTi
    have h := hwin s hsj α (β * residual β α x i) hα hx'
    rw [hreb s ((A - 1) * s) hwidth, eventCount_eq_card_interval] at h
    have heq : E ∩ window A j i =
        (Ico (i + 1 + s) (i + 1 + s + (A - 1) * s)).filter (fun p => error a b y p ≠ 0) := by
      ext p
      have h' : i + 1 + s + (A - 1) * s = i + 1 + A * s := by omega
      rw [h']
      simp only [E, window, s, mem_inter, mem_filter, mem_range, mem_Ico]
      constructor
      · rintro ⟨⟨_, he⟩, hl, hr⟩
        exact ⟨⟨hl, hr⟩, he⟩
      · rintro ⟨⟨hl, hr⟩, he⟩
        exact ⟨⟨hr.trans_le hm', he⟩, hl, hr⟩
    rwa [heq]
  let G := ∑ j ∈ range m, (isolated A P w j₀ j).card
  let B := ∑ j ∈ range m, (crowded A P w j₀ j).card
  have hG : q * G ≤ E.card := isolated_count_le A hA P E w j₀ m q hgap hblocks
  have hB : B ≤ 4 * P.card := crowded_count_le A hA P w j₀ m hgap
  have hsum : W ≤ 2 * L * ((G : ℝ) + B) := by
    have hW : W ≤ ∑ i ∈ P, (2 * L) *
        ((range m).filter fun j => j₀ ≤ j ∧ 4 * A * scale A j ≤ w i).card := by
      refine sum_le_sum fun i hi => ?_
      have hK : K < w i := (mem_filter.mp hi).2
      have hw : 4 * A * R ^ (2 * j₀ + 3) ≤ w i :=
        (Nat.le_add_right ..).trans hK.le
      have him := mem_range.mp (mem_filter.mp (mem_filter.mp hi).1).1
      simpa [L, R] using log_width_le_scale_count hA hw
        (candidateWidth_le_horizon y m i him.le)
    have hdouble :
        (∑ i ∈ P, ((range m).filter fun j => j₀ ≤ j ∧ 4 * A * scale A j ≤ w i).card) =
          B + G := by
      unfold B G
      rw [← sum_add_distrib]
      simp_rw [← eligible_card_split, eligible, card_filter]
      rw [sum_comm]
    rwa [← mul_sum, ← Nat.cast_sum, hdouble, Nat.cast_add, add_comm (B : ℝ)] at hW
  have habsorb : 16 * L * (P.card : ℝ) ≤ W := by
    have hs : 16 * L * (P.card : ℝ) = ∑ _i ∈ P, 16 * L := by
      simp [mul_comm]
    rw [hs]
    refine sum_le_sum fun i hi => ?_
    have hK : K < w i := (mem_filter.mp hi).2
    have hKpow : R ^ 16 ≤ K := by dsimp [K]; omega
    have hpow : R ^ 16 ≤ 2 + w i := hKpow.trans (by omega)
    have hp : ((R : ℝ) ^ 16) ≤ 2 + (w i : ℝ) := by exact_mod_cast hpow
    simpa only [L, Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (pow_pos (Nat.cast_pos.mpr (zero_lt_one.trans hR)) _) hp
  have hBr : (B : ℝ) ≤ 4 * (P.card : ℝ) := by exact_mod_cast hB
  have hGr : (q : ℝ) * G ≤ (E.card : ℝ) := by exact_mod_cast hG
  have hWG : W ≤ 4 * L * (G : ℝ) := by
    nlinarith only [hsum, habsorb, mul_le_mul_of_nonneg_left hBr (show 0 ≤ 2 * L by positivity)]
  have hecount : E.card = eventCount a b y 0 m := by simp [E, eventCount]
  have hP : P = (range m).filter (fun i => error a b y i ≠ 0 ∧ K < w i) := by
    simp [P, E, filter_filter]
  change (∑ i ∈ (range m).filter (fun i => error a b y i ≠ 0 ∧ K < w i),
    Real.log (2 + (w i : ℝ))) ≤ ε * (eventCount a b y 0 m : ℝ)
  rw [← hP, ← hecount]
  calc
    W ≤ 4 * L * (G : ℝ) := hWG
    _ ≤ (ε * (q : ℝ)) * G := mul_le_mul_of_nonneg_right hEq (Nat.cast_nonneg _)
    _ = ε * ((q : ℝ) * G) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hGr hε.le

end RationalSelfSimilarMeasures.RoundedOrbit
