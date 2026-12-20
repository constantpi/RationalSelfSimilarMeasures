import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Phase averaging for the right-end dyadic partition in §7.2. -/

open MeasureTheory Set

namespace RationalSelfSimilarMeasures

/-- For a uniform phase in `[0,1)`, a fractional part lies below `θ`
with probability at most `θ`. The proof clips the two possible translates
at the endpoints of the phase interval. -/
theorem volume_small_dyadic_phase (q θ : ℝ) :
    volume {u : ℝ | u ∈ Ico 0 1 ∧ Int.fract (q - u) < θ} ≤ ENNReal.ofReal θ := by
  let r := Int.fract q
  have hr₀ : 0 ≤ r := Int.fract_nonneg _
  have hr₁ : r < 1 := Int.fract_lt_one _
  have hfrac (u : ℝ) (hu : u ∈ Ico (0 : ℝ) 1) :
      Int.fract (q - u) = if u ≤ r then r - u else r + 1 - u := by
    have he : q - u = (r - u) + (⌊q⌋ : ℝ) := by unfold r Int.fract; ring
    rw [he, Int.fract_add_intCast]
    by_cases h : u ≤ r
    · rw [if_pos h, Int.fract_eq_self.mpr ⟨sub_nonneg.mpr h, by linarith [hu.1]⟩]
    · rw [if_neg h, Int.fract]
      have hfloor : ⌊r - u⌋ = -1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hu.2],
        by norm_num; linarith⟩
      rw [hfloor]; push_cast; ring
  let S := {u : ℝ | u ∈ Ico 0 1 ∧ Int.fract (q - u) < θ}
  change volume S ≤ _
  by_cases h : θ ≤ r
  · have hs : S ⊆ Icc (r - θ) r := by
      intro u hu
      have hu₀ := hu.1
      have hu₁ := hu.2
      rw [hfrac u hu₀] at hu₁
      by_cases hr : u ≤ r
      · rw [if_pos hr] at hu₁
        exact ⟨by linarith, hr⟩
      · rw [if_neg hr] at hu₁
        have := hu₀.2
        linarith
    refine (measure_mono hs).trans_eq ?_
    rw [Real.volume_Icc, sub_sub_cancel]
  · have hs : S ⊆ Icc 0 r ∪ Icc (r + 1 - θ) 1 := by
      intro u hu
      have hu₁ := hu.2
      rw [hfrac u hu.1] at hu₁
      by_cases hr : u ≤ r
      · exact Or.inl ⟨hu.1.1, hr⟩
      · rw [if_neg hr] at hu₁
        exact Or.inr ⟨by linarith, hu.1.2.le⟩
    refine (measure_mono hs).trans ((measure_union_le _ _).trans ?_)
    rw [Real.volume_Icc, Real.volume_Icc, sub_zero, show 1 - (r + 1 - θ) = θ - r by ring,
      ← ENNReal.ofReal_add hr₀ (sub_nonneg.mpr (le_of_not_ge h)), add_sub_cancel]
/-- Lower endpoint of the dyadic phase interval containing distance `d`. -/
noncomputable def dyadicPhaseStart (u : ℝ) (d : ℕ) : ℝ :=
  (2 : ℝ) ^ ((⌊Real.logb 2 (d : ℝ) - u⌋ : ℤ) + u)

theorem dyadicPhaseStart_bounds (u : ℝ) {d : ℕ} (hd : 0 < d) :
    dyadicPhaseStart u d ≤ d ∧ (d : ℝ) < 2 * dyadicPhaseStart u d := by
  let q := Real.logb 2 (d : ℝ)
  have hq : (2 : ℝ) ^ q = d := Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hd)
  have he₁ : (⌊q - u⌋ : ℝ) + u ≤ q := by linarith [Int.floor_le (q - u)]
  have he₂ : q < (⌊q - u⌋ : ℝ) + u + 1 := by linarith [Int.lt_floor_add_one (q - u)]
  change (2 : ℝ) ^ ((⌊q - u⌋ : ℝ) + u) ≤ d ∧
    (d : ℝ) < 2 * (2 : ℝ) ^ ((⌊q - u⌋ : ℝ) + u)
  rw [← hq]
  refine ⟨Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2) |>.mpr he₁, ?_⟩
  have h := (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr he₂
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, mul_comm] at h
  exact h

private theorem dyadic_tail_fract_lt {d : ℕ} (hd : 0 < d) {τ u : ℝ}
    (hτ : 0 < τ) (hτ' : τ < 1 / 4)
    (htail : ∃ m : ℕ, (m : ℝ) ≤ dyadicPhaseStart u d + 1 ∧
      ⌈dyadicPhaseStart u d⌉₊ ≤ d ∧ d - ⌈dyadicPhaseStart u d⌉₊ < ⌊τ * (m : ℝ)⌋₊) :
    Int.fract (Real.logb 2 (d : ℝ) - u) < Real.logb 2 (1 + 2 * τ) := by
  obtain ⟨m, hm, hc, ht⟩ := htail
  let q := Real.logb 2 (d : ℝ)
  let R := dyadicPhaseStart u d
  have hR : 0 < R := Real.rpow_pos_of_pos (by norm_num) _
  have hR₁ : 1 ≤ R := by
    by_contra! h
    have hm' : (m : ℝ) < 2 := by linarith
    have hx : τ * (m : ℝ) < 1 := by
      have hh := mul_lt_mul_of_pos_left hm' hτ
      linarith
    have hf : ⌊τ * (m : ℝ)⌋₊ < 1 := Nat.floor_lt (by positivity) |>.mpr (by exact_mod_cast hx)
    omega
  have hd' : (d : ℝ) < (1 + 2 * τ) * R := by
    have hc' : (⌈R⌉₊ : ℝ) < R + 1 := Nat.ceil_lt_add_one hR.le
    -- The integer tail index is strictly smaller than its floor length.
    have hi : (d : ℝ) - (⌈R⌉₊ : ℕ) + 1 ≤ τ * (m : ℝ) := by
      have hh : d - ⌈R⌉₊ + 1 ≤ ⌊τ * (m : ℝ)⌋₊ := ht
      have hhR : ((d - ⌈R⌉₊ : ℕ) : ℝ) + 1 ≤ (⌊τ * (m : ℝ)⌋₊ : ℕ) := by exact_mod_cast hh
      rw [Nat.cast_sub hc] at hhR
      exact hhR.trans (Nat.floor_le (by positivity))
    nlinarith only [hi, hc', mul_le_mul_of_nonneg_left hm hτ.le, mul_nonneg hτ.le (sub_nonneg.mpr hR₁)]
  have hq : (2 : ℝ) ^ q = d := Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hd)
  have hprod : (2 : ℝ) ^ (Int.fract (q - u)) * R = d := by
    unfold R dyadicPhaseStart
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    convert hq using 2
    unfold Int.fract
    ring
  have hrpow := (lt_of_mul_lt_mul_right (hprod ▸ hd') hR.le)
  have hpos : 0 < 1 + 2 * τ := by positivity
  apply (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp
  rw [Real.rpow_logb (by norm_num) (by norm_num) hpos]
  exact hrpow

/-- If a distance belongs to the short tail next to the right endpoint,
the corresponding phase is in a set of measure at most `log₂(1+2τ)`.
The tail index is counted from the smallest integer in the dyadic block.
The length is allowed to be clipped by the largest available distance. -/
theorem volume_dyadic_tail_le {d : ℕ} (hd : 0 < d) {τ : ℝ}
    (hτ : 0 < τ) (hτ' : τ < 1 / 4) :
    volume {u : ℝ | u ∈ Ico 0 1 ∧
      ∃ m : ℕ, (m : ℝ) ≤ dyadicPhaseStart u d + 1 ∧
        ⌈dyadicPhaseStart u d⌉₊ ≤ d ∧ d - ⌈dyadicPhaseStart u d⌉₊ < ⌊τ * (m : ℝ)⌋₊} ≤
        ENNReal.ofReal (Real.logb 2 (1 + 2 * τ)) := by
  exact (measure_mono (fun u hu => show u ∈ {u : ℝ | u ∈ Ico 0 1 ∧
    Int.fract (Real.logb 2 (d : ℝ) - u) < Real.logb 2 (1 + 2 * τ)} from
    ⟨hu.1, dyadic_tail_fract_lt hd hτ hτ' hu.2⟩)).trans (volume_small_dyadic_phase _ _)

/-- The dyadic block label of an integer distance from the right endpoint. -/
noncomputable def dyadicPhaseLabel (u : ℝ) (d : ℕ) : ℤ :=
  ⌊Real.logb 2 (d : ℝ) - u⌋

theorem dyadicPhaseLabel_mono (u : ℝ) {d d' : ℕ} (hd : 0 < d) (h : d ≤ d') :
    dyadicPhaseLabel u d ≤ dyadicPhaseLabel u d' := by
  apply Int.floor_mono
  apply sub_le_sub_right
  have hd' := hd.trans_le h
  exact (Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2)).monotoneOn
    (mem_Ioi.mpr (by exact_mod_cast hd)) (mem_Ioi.mpr (by exact_mod_cast hd')) (by exact_mod_cast h)

/-- At most `log₂(n)+2` dyadic blocks contain an error position from a
word of length `n`. The label of position `j` uses distance `n-j`. -/
theorem card_dyadicPhaseLabels_le (n : ℕ) {u : ℝ} (hu : u ∈ Ico 0 1) :
    (((Finset.range n).image (fun j => dyadicPhaseLabel u (n - j))).card : ℝ) ≤
      Real.logb 2 ((n : ℝ) + 1) + 2 := by
  classical
  let q := Real.logb 2 ((n : ℝ) + 1)
  have hq : 0 ≤ q := Real.logb_nonneg (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg n))
  let E := (Finset.range n).image (fun j => dyadicPhaseLabel u (n - j))
  have hs : E ⊆ Finset.Icc (-1 : ℤ) ⌊q⌋ := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    have hd : 0 < n - j := Nat.sub_pos_of_lt (Finset.mem_range.mp hj)
    have hlow : 0 ≤ Real.logb 2 ((n - j : ℕ) : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hd)
    have hhigh : Real.logb 2 ((n - j : ℕ) : ℝ) ≤ q := by
      apply (Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2)).monotoneOn
        (mem_Ioi.mpr (by exact_mod_cast hd)) (mem_Ioi.mpr (by positivity))
      exact (Nat.cast_le.mpr (Nat.sub_le n j)).trans (le_add_of_nonneg_right zero_le_one)
    exact Finset.mem_Icc.mpr ⟨Int.le_floor.mpr (by push_cast; linarith [hu.2]),
      Int.floor_mono (by linarith [hu.1])⟩
  have hcard : ((Finset.Icc (-1 : ℤ) ⌊q⌋).card : ℝ) = (⌊q⌋ : ℝ) + 2 := by
    rw [Int.card_Icc]
    have hfloor : (0 : ℤ) ≤ ⌊q⌋ := Int.le_floor.mpr (by exact_mod_cast hq)
    exact_mod_cast (show ((⌊q⌋ + 1 - (-1 : ℤ)).toNat : ℤ) = ⌊q⌋ + 2 by omega)
  refine (Nat.cast_le.mpr (Finset.card_le_card hs)).trans ?_
  rw [hcard]
  linarith [Int.floor_le q]

/-- Explicit endpoints of the block of error positions at a given label. -/
noncomputable def dyadicWindowStart (n : ℕ) (u : ℝ) (k : ℤ) : ℕ :=
  n - min n (⌈2 * (2 : ℝ) ^ (k + u)⌉₊ - 1)

/-- Number of error positions in the block, with both ends clipped to the word. -/
noncomputable def dyadicWindowLength (n : ℕ) (u : ℝ) (k : ℤ) : ℕ :=
  min n (⌈2 * (2 : ℝ) ^ (k + u)⌉₊ - 1) + 1 - ⌈(2 : ℝ) ^ (k + u)⌉₊

theorem dyadicPhaseLabel_eq_iff {u : ℝ} {d : ℕ} (hd : 0 < d) (k : ℤ) :
    dyadicPhaseLabel u d = k ↔
      (2 : ℝ) ^ (k + u) ≤ d ∧ (d : ℝ) < 2 * (2 : ℝ) ^ (k + u) := by
  let q := Real.logb 2 (d : ℝ)
  have hq : (2 : ℝ) ^ q = d := Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hd)
  change ⌊q - u⌋ = k ↔ (2 : ℝ) ^ ((k : ℝ) + u) ≤ d ∧ (d : ℝ) < 2 * (2 : ℝ) ^ ((k : ℝ) + u)
  rw [Int.floor_eq_iff, ← hq,
    show 2 * (2 : ℝ) ^ ((k : ℝ) + u) = (2 : ℝ) ^ ((k : ℝ) + u + 1) by
      conv_rhs => rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      exact mul_comm ..,
    Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2),
    Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)]
  constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- The fibers of the right-distance label partition the word into the
stated consecutive windows. -/
theorem dyadicWindow_eq_filter (n : ℕ) (u : ℝ) (k : ℤ)
    (hk : k ∈ (Finset.range n).image (fun j => dyadicPhaseLabel u (n - j))) :
    let l := dyadicWindowStart n u k
    let m := dyadicWindowLength n u k
    Finset.Ico l (l + m) = (Finset.range n).filter (fun j => dyadicPhaseLabel u (n - j) = k) := by
  classical
  let R := (2 : ℝ) ^ ((k : ℝ) + u)
  let L := ⌈R⌉₊
  let V := ⌈2 * R⌉₊
  let U := min n (V - 1)
  have hR : 0 < R := Real.rpow_pos_of_pos (by norm_num) _
  have hL : 0 < L := Nat.ceil_pos.mpr hR
  have hV : 0 < V := Nat.ceil_pos.mpr (by positivity)
  have hUn : U ≤ n := min_le_left _ _
  have hUV : U ≤ V - 1 := min_le_right _ _
  have hL' : L ≤ U := by
    obtain ⟨j, hj, rfl'⟩ := Finset.mem_image.mp hk
    have hjn := Finset.mem_range.mp hj
    have hh := (dyadicPhaseLabel_eq_iff (Nat.sub_pos_of_lt hjn) k).mp rfl'
    have h₁ : L ≤ n - j := Nat.ceil_le.mpr hh.1
    have h₂ : n - j < V := Nat.lt_ceil.mpr hh.2
    exact le_min (by omega) (by omega)
  change Finset.Ico (n - U) (n - U + (U + 1 - L)) =
    (Finset.range n).filter (fun j => dyadicPhaseLabel u (n - j) = k)
  ext j
  simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
  constructor
  · intro hj
    have hn : j < n := by omega
    refine ⟨hn, (dyadicPhaseLabel_eq_iff (Nat.sub_pos_of_lt hn) k).mpr ⟨?_, ?_⟩⟩
    · exact Nat.ceil_le.mp (show L ≤ n - j by omega)
    · exact Nat.lt_ceil.mp (show n - j < V by omega)
  · rintro ⟨hj, hk⟩
    have hh := (dyadicPhaseLabel_eq_iff (Nat.sub_pos_of_lt hj) k).mp hk
    have h₁ : L ≤ n - j := Nat.ceil_le.mpr hh.1
    have h₂ : n - j < V := Nat.lt_ceil.mpr hh.2
    have h₃ : n - j ≤ U := le_min (Nat.sub_le _ _) (by omega)
    exact ⟨by omega, by omega⟩

/-- A nonempty labeled block has length at most its real lower distance
plus one. -/
theorem dyadicWindowLength_le (n : ℕ) (u : ℝ) (k : ℤ) :
    (dyadicWindowLength n u k : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) + u) + 1 := by
  let R := (2 : ℝ) ^ ((k : ℝ) + u)
  let L := ⌈R⌉₊
  let V := ⌈2 * R⌉₊
  let U := min n (V - 1)
  have hR : 0 < R := Real.rpow_pos_of_pos (by norm_num) _
  have hV : 0 < V := Nat.ceil_pos.mpr (by positivity)
  have hUV : U ≤ V - 1 := min_le_right _ _
  change ((U + 1 - L : ℕ) : ℝ) ≤ R + 1
  by_cases hL : L ≤ U + 1
  · rw [Nat.cast_sub hL]
    have h₁ : ((U + 1 : ℕ) : ℝ) ≤ V := Nat.cast_le.mpr (by omega)
    have h₂ := Nat.ceil_lt_add_one (show 0 ≤ 2 * R by positivity)
    have h₃ := Nat.le_ceil R
    linarith only [h₁, h₂, h₃]
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hL), Nat.cast_zero]
    positivity

/-- Membership in a truncated block tail implies the right-distance
criterion used in the phase estimate. -/
theorem dyadicWindow_tail_distance {n j : ℕ} (hj : j < n) (u τ : ℝ)
    {k : ℤ} (hk : dyadicPhaseLabel u (n - j) = k)
    (ht : j ∈ Finset.Ico
      (dyadicWindowStart n u k + (dyadicWindowLength n u k - ⌊τ * (dyadicWindowLength n u k : ℝ)⌋₊))
      (dyadicWindowStart n u k + dyadicWindowLength n u k)) :
    ∃ m : ℕ, (m : ℝ) ≤ dyadicPhaseStart u (n - j) + 1 ∧
      ⌈dyadicPhaseStart u (n - j)⌉₊ ≤ n - j ∧
      (n - j) - ⌈dyadicPhaseStart u (n - j)⌉₊ < ⌊τ * (m : ℝ)⌋₊ := by
  let R := (2 : ℝ) ^ ((k : ℝ) + u)
  have hR : dyadicPhaseStart u (n - j) = R := by
    change (2 : ℝ) ^ ((dyadicPhaseLabel u (n - j) : ℝ) + u) = R
    rw [hk]
  let L := ⌈R⌉₊
  let U := min n (⌈2 * R⌉₊ - 1)
  let m := dyadicWindowLength n u k
  have h₁ : L ≤ n - j :=
    Nat.ceil_le.mpr ((dyadicPhaseLabel_eq_iff (Nat.sub_pos_of_lt hj) k).mp hk).1
  have h₂ : n - j < ⌈2 * R⌉₊ :=
    Nat.lt_ceil.mpr ((dyadicPhaseLabel_eq_iff (Nat.sub_pos_of_lt hj) k).mp hk).2
  have hUn : U ≤ n := min_le_left _ _
  have h₃ : n - j ≤ U := le_min (Nat.sub_le _ _) (by omega)
  have hlm : m = U + 1 - L := rfl
  rw [hR]
  refine ⟨m, dyadicWindowLength_le n u k, h₁, ?_⟩
  change (n - j) - L < ⌊τ * (m : ℝ)⌋₊
  have ht' := (Finset.mem_Ico.mp ht).1
  change n - U + (m - ⌊τ * (m : ℝ)⌋₊) ≤ j at ht'
  omega

/-- Choose one phase whose discarded tail has small total weight. A
positive slack permits using non-strict integral monotonicity. -/
theorem exists_dyadicPhase_tail_sum_le (n : ℕ) (f : ℕ → ℝ)
    (hf : ∀ j ∈ Finset.range n, 0 ≤ f j) {τ δ : ℝ}
    (hτ : 0 < τ) (hτ' : τ < 1 / 4) (hδ : 0 < δ) :
    ∃ u : ℝ, u ∈ Ico 0 1 ∧
      ∑ k ∈ (Finset.range n).image (fun j => dyadicPhaseLabel u (n - j)),
        (let l := dyadicWindowStart n u k
         let m := dyadicWindowLength n u k
         ∑ j ∈ Finset.Ico (l + (m - ⌊τ * (m : ℝ)⌋₊)) (l + m), f j) ≤
      (Real.logb 2 (1 + 2 * τ) + δ) * ∑ j ∈ Finset.range n, f j := by
  classical
  let θ := Real.logb 2 (1 + 2 * τ)
  let I := Ico (0 : ℝ) 1
  let S (j : ℕ) := {u : ℝ | u ∈ I ∧ Int.fract (Real.logb 2 ((n - j : ℕ) : ℝ) - u) < θ}
  let H := ∑ j ∈ Finset.range n, f j
  let F (u : ℝ) := ∑ j ∈ Finset.range n, f j * (S j).indicator (fun _ => (1 : ℝ)) u
  have hθ : 0 ≤ θ := Real.logb_nonneg (by norm_num) (by linarith)
  have hS (j : ℕ) : MeasurableSet (S j) :=
    measurableSet_Ico.inter (measurableSet_lt (measurable_fract.comp (measurable_const.sub measurable_id)) measurable_const)
  have hSm (j : ℕ) : volume (S j) ≤ ENNReal.ofReal θ := volume_small_dyadic_phase _ _
  have hi (j : ℕ) : Integrable ((S j).indicator (fun _ => (1 : ℝ))) volume :=
    (integrable_indicator_iff (hS j)).mpr
      (integrableOn_const (ne_of_lt ((hSm j).trans_lt ENNReal.ofReal_lt_top)))
  have hF : Integrable F volume := integrable_finsetSum _ fun j _ => (hi j).const_mul _
  have hIF : (∫ u, F u) ≤ θ * H := by
    unfold F
    rw [integral_finsetSum _ (fun j _ => (hi j).const_mul _)]
    unfold H
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [integral_const_mul, integral_indicator_const _ (hS j), smul_eq_mul, mul_one, mul_comm θ]
    apply mul_le_mul_of_nonneg_left _ (hf j hj)
    rw [measureReal_def, ← ENNReal.toReal_ofReal hθ]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hSm j)
  have hFind : ∃ u ∈ I, F u ≤ (θ + δ) * H := by
    by_cases hH : H = 0
    · have hfz (j : ℕ) (hj : j ∈ Finset.range n) : f j = 0 :=
        le_antisymm ((Finset.single_le_sum hf hj).trans_eq hH) (hf j hj)
      refine ⟨0, by norm_num [I], ?_⟩
      rw [hH, mul_zero]
      exact (Finset.sum_eq_zero (fun j hj => by rw [hfz j hj, zero_mul])).le
    · have hH₀ : 0 < H := lt_of_le_of_ne (Finset.sum_nonneg hf) (Ne.symm hH)
      by_contra! h
      let A := (θ + δ) * H
      have hI : volume I = 1 := by simp [I, Real.volume_Ico]
      have hIntA : Integrable (I.indicator (fun _ => A)) volume :=
        (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (by simp))
      have hpt (u : ℝ) : I.indicator (fun _ => A) u ≤ F u := by
        by_cases hu : u ∈ I
        · rw [indicator_of_mem hu]
          exact (h u hu).le
        · rw [indicator_of_notMem hu]
          exact Finset.sum_nonneg fun j hj => mul_nonneg (hf j hj)
            (indicator_nonneg (fun _ _ => zero_le_one) _)
      have hh := (integral_mono hIntA hF hpt).trans hIF
      rw [integral_indicator_const _ measurableSet_Ico, measureReal_def, hI,
        ENNReal.toReal_one, one_smul] at hh
      have hpos := mul_pos hδ hH₀
      unfold A at hh
      linarith
  obtain ⟨u, hu, hFu⟩ := hFind
  refine ⟨u, hu, le_trans ?_ hFu⟩
  let lab (j : ℕ) := dyadicPhaseLabel u (n - j)
  let J := (Finset.range n).image lab
  have hsum := Finset.sum_fiberwise_of_maps_to (g := lab) (t := J)
    (fun j hj => Finset.mem_image_of_mem lab hj) (fun j => f j * (S j).indicator (fun _ => (1 : ℝ)) u)
  change _ ≤ F u
  rw [← show _ = F u from hsum]
  refine Finset.sum_le_sum fun k hk => ?_
  let l := dyadicWindowStart n u k
  let m := dyadicWindowLength n u k
  let W := Finset.Ico l (l + m)
  let T := Finset.Ico (l + (m - ⌊τ * (m : ℝ)⌋₊)) (l + m)
  have hW : W = (Finset.range n).filter (fun j => lab j = k) := dyadicWindow_eq_filter n u k hk
  change ∑ j ∈ T, f j ≤ ∑ j ∈ ((Finset.range n).filter (fun j => lab j = k)),
    f j * (S j).indicator (fun _ => (1 : ℝ)) u
  rw [← hW]
  have hTW : T ⊆ W := fun j hj => Finset.mem_Ico.mpr
    ⟨(Nat.le_add_right _ _).trans (Finset.mem_Ico.mp hj).1, (Finset.mem_Ico.mp hj).2⟩
  have hpt (j : ℕ) (hj : j ∈ T) : (S j).indicator (fun _ => (1 : ℝ)) u = 1 := by
    have hjW := hTW hj
    rw [hW] at hjW
    obtain ⟨hjn, hjk⟩ := Finset.mem_filter.mp hjW
    have hd := Nat.sub_pos_of_lt (Finset.mem_range.mp hjn)
    have hdist := dyadicWindow_tail_distance (Finset.mem_range.mp hjn) u τ hjk hj
    have hsmall : Int.fract (Real.logb 2 ((n - j : ℕ) : ℝ) - u) < θ := by
      exact dyadic_tail_fract_lt hd hτ hτ' hdist
    have hmem : u ∈ S j := ⟨hu, hsmall⟩
    exact indicator_of_mem hmem _
  refine (Finset.sum_congr rfl (g := fun j => f j * (S j).indicator (fun _ => (1 : ℝ)) u)
    (fun j hj => by rw [hpt j hj, mul_one])).le.trans ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg hTW fun j hj _ => ?_
  rw [hW] at hj
  exact mul_nonneg (hf j (Finset.mem_filter.mp hj).1) (indicator_nonneg (fun _ _ => zero_le_one) _)

/-- Translating the indices of a finite interval sum. -/
theorem sum_window_translate {A : Type*} [AddCommMonoid A] (f : ℕ → A) {i m : ℕ} (l : ℕ) :
    (∑ j ∈ Finset.Ico i m, f (l + j)) = ∑ j ∈ Finset.Ico (l + i) (l + m), f j := by
  let add : ℕ ↪ ℕ := ⟨fun j => l + j, fun _ _ h => Nat.add_left_cancel h⟩
  have he : (Finset.Ico i m).map add = Finset.Ico (l + i) (l + m) := by
    ext j
    simp only [Finset.mem_map, Finset.mem_Ico]
    change (∃ t, (i ≤ t ∧ t < m) ∧ l + t = j) ↔ _
    constructor
    · rintro ⟨t, ht, rfl⟩
      omega
    · intro hj
      exact ⟨j - l, ⟨by omega, by omega⟩, by omega⟩
  rw [← he, Finset.sum_map]
  rfl

/-- Summing over the dyadic windows adds each original index exactly once. -/
theorem sum_dyadic_windows {A : Type*} [AddCommMonoid A] (n : ℕ) (u : ℝ) (f : ℕ → A) :
    (∑ k ∈ (Finset.range n).image (fun j => dyadicPhaseLabel u (n - j)),
      ∑ j ∈ Finset.range (dyadicWindowLength n u k), f (dyadicWindowStart n u k + j)) =
      ∑ j ∈ Finset.range n, f j := by
  classical
  refine (Finset.sum_congr rfl fun k hk => ?_).trans
    (Finset.sum_fiberwise_of_maps_to (fun j hj => Finset.mem_image_of_mem _ hj) f)
  rw [← show Finset.Ico 0 (dyadicWindowLength n u k) = Finset.range (dyadicWindowLength n u k) by
      ext j; simp, sum_window_translate f _, Nat.add_zero,
    dyadicWindow_eq_filter n u k hk]

/-- Including each window's right endpoint counts a time at most twice. -/
theorem sum_dyadic_closed_windows_le (n : ℕ) (u : ℝ) (f : ℕ → ℝ)
    (hf : ∀ j ∈ Finset.range (n + 1), 0 ≤ f j) :
    (∑ k ∈ (Finset.range n).image (fun j => dyadicPhaseLabel u (n - j)),
      ∑ j ∈ Finset.range (dyadicWindowLength n u k + 1), f (dyadicWindowStart n u k + j)) ≤
      2 * ∑ j ∈ Finset.range (n + 1), f j := by
  classical
  let lab (j : ℕ) := dyadicPhaseLabel u (n - j)
  let J := (Finset.range n).image lab
  let l := dyadicWindowStart n u
  let m := dyadicWindowLength n u
  let r (k : ℤ) := l k + m k
  have he (k : ℤ) (hk : k ∈ J) : r k ≤ n ∧ 0 < r k ∧ lab (r k - 1) = k := by
    obtain ⟨j, hj, hjk⟩ := Finset.mem_image.mp hk
    have hEq := dyadicWindow_eq_filter n u k hk
    have hj' : j ∈ Finset.Ico (l k) (r k) := by
      rw [hEq]
      exact Finset.mem_filter.mpr ⟨hj, hjk⟩
    have hh := Finset.mem_Ico.mp hj'
    have hr₀ : 0 < r k := Nat.zero_lt_of_lt hh.2
    have hr : r k - 1 ∈ Finset.Ico (l k) (r k) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    rw [hEq] at hr
    exact ⟨by have := Finset.mem_range.mp (Finset.mem_filter.mp hr).1; omega,
      hr₀, (Finset.mem_filter.mp hr).2⟩
  have hsub : J.image r ⊆ Finset.range (n + 1) := by
    intro t ht
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (he k hk).1)
  have h₁ : (∑ k ∈ J, f (r k)) ≤ ∑ j ∈ Finset.range (n + 1), f j := by
    have hinj : Set.InjOn r (↑J : Set ℤ) := fun k hk t ht heq => by
      rw [← (he k hk).2.2, ← (he t ht).2.2, heq]
    calc
      _ = ∑ j ∈ J.image r, f j := (Finset.sum_image hinj).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => hf j hj)
  have h₂ : (∑ j ∈ Finset.range n, f j) ≤ ∑ j ∈ Finset.range (n + 1), f j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ _)) (fun j hj _ => hf j hj)
  change (∑ k ∈ J, ∑ j ∈ Finset.range (m k + 1), f (l k + j)) ≤ _
  conv_lhs => simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
  rw [show (∑ k ∈ J, ∑ j ∈ Finset.range (m k), f (l k + j)) = ∑ j ∈ Finset.range n, f j from
    sum_dyadic_windows n u f]
  change (∑ j ∈ Finset.range n, f j) + (∑ k ∈ J, f (r k)) ≤ 2 * ∑ j ∈ Finset.range (n + 1), f j
  linarith only [h₁, h₂]

end RationalSelfSimilarMeasures
