import RationalSelfSimilarMeasures.OrbitEntropyLocalization
import RationalSelfSimilarMeasures.OrbitCostBound
import RationalSelfSimilarMeasures.FiniteInformation
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Section 13.1: uniform averaging over the rounding parameter `α ∈ [1/3, 2/3]`,
conditional self-information `l_i`, candidate truncation `l_i*`, equation (39),
and the all-`α` candidate union cardinality bound. -/

open Finset MeasureTheory
open scoped Classical

namespace RationalSelfSimilarMeasures.RoundedOrbit

noncomputable section

/-- The uniform rounding parameter interval `[1/3, 2/3]`. -/
def alphaInterval : Set ℝ := Set.Icc (1 / 3 : ℝ) (2 / 3)

theorem measurableSet_alphaInterval : MeasurableSet alphaInterval :=
  measurableSet_Icc

theorem volume_alphaInterval : volume alphaInterval = ENNReal.ofReal (1 / 3) := by
  unfold alphaInterval
  rw [Real.volume_Icc]
  norm_num

/-- Expectation with respect to the uniform distribution on `[1/3, 2/3]`. -/
def alphaAvg (f : ℝ → ℝ) : ℝ :=
  3 * ∫ α in alphaInterval, f α

theorem alphaAvg_const (c : ℝ) : alphaAvg (fun _ => c) = c := by
  unfold alphaAvg
  rw [setIntegral_const, smul_eq_mul, measureReal_def, volume_alphaInterval,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  ring

theorem alphaAvg_add {f g : ℝ → ℝ}
    (hf : IntegrableOn f alphaInterval volume)
    (hg : IntegrableOn g alphaInterval volume) :
    alphaAvg (fun α => f α + g α) = alphaAvg f + alphaAvg g := by
  unfold alphaAvg
  rw [integral_add hf hg, mul_add]

theorem alphaAvg_const_mul (c : ℝ) (f : ℝ → ℝ) :
    alphaAvg (fun α => c * f α) = c * alphaAvg f := by
  unfold alphaAvg
  rw [integral_const_mul]
  ring

theorem alphaAvg_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntegrableOn (f i) alphaInterval volume) :
    alphaAvg (fun α => ∑ i ∈ s, f i α) = ∑ i ∈ s, alphaAvg (f i) := by
  unfold alphaAvg
  rw [integral_finsetSum s hf, mul_sum]

theorem alphaAvg_mono {f g : ℝ → ℝ}
    (hf : IntegrableOn f alphaInterval volume)
    (hg : IntegrableOn g alphaInterval volume)
    (hle : ∀ α ∈ alphaInterval, f α ≤ g α) :
    alphaAvg f ≤ alphaAvg g := by
  unfold alphaAvg
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact setIntegral_mono_on hf hg measurableSet_alphaInterval hle

theorem alphaAvg_nonneg {f : ℝ → ℝ} (hf : ∀ α ∈ alphaInterval, 0 ≤ f α) :
    0 ≤ alphaAvg f := by
  unfold alphaAvg
  exact mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_alphaInterval hf)

/-- The finite table of rounded orbit integers up to time `n` for all points in `I`. -/
def orbitProfile (β : ℝ) (n : ℕ) {Ω : Type*} (I : Finset Ω) (x : Ω → ℝ) (α : ℝ) :
    I → Fin (n + 1) → ℤ :=
  fun w j => rounded β α (x w.1) j.val

theorem measurable_orbitProfile (β : ℝ) (n : ℕ) {Ω : Type*} (I : Finset Ω) (x : Ω → ℝ) :
    Measurable (orbitProfile β n I x) := by
  refine measurable_pi_iff.mpr fun w => measurable_pi_iff.mpr fun j => ?_
  have hmono : Monotone (fun α : ℝ => rounded β α (x w.1) j.val) := by
    intro α₁ α₂ h
    exact Int.floor_mono (by linarith)
  exact hmono.measurable

/-- Any real-valued function of `α` that depends only on the rounded orbits up to time `n`
is integrable on `[1/3, 2/3]`. -/
theorem integrableOn_of_orbitProfile (β : ℝ) (n : ℕ) {Ω : Type*} (I : Finset Ω) (x : Ω → ℝ)
    (h : (I → Fin (n + 1) → ℤ) → ℝ) :
    IntegrableOn (fun α => h (orbitProfile β n I x α)) alphaInterval volume := by
  have hmeas : Measurable (fun α => h (orbitProfile β n I x α)) :=
    (Measurable.of_discrete (f := h)).comp (measurable_orbitProfile β n I x)
  let box : I → Fin (n + 1) → Finset ℤ := fun w j =>
    Icc ⌊β ^ j.val * x w.1 + 1 / 3⌋ ⌊β ^ j.val * x w.1 + 2 / 3⌋
  let P : Finset (I → Fin (n + 1) → ℤ) :=
    Fintype.piFinset fun w => Fintype.piFinset fun j => box w j
  let M : ℝ := ∑ v ∈ P, ‖h v‖
  have : IsFiniteMeasure (volume.restrict alphaInterval) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_alphaInterval]; exact ENNReal.ofReal_lt_top⟩
  refine Integrable.of_bound (μ := volume.restrict alphaInterval) hmeas.aestronglyMeasurable M ?_
  refine (ae_restrict_iff' measurableSet_alphaInterval).mpr (Filter.Eventually.of_forall fun α hα => ?_)
  have hmem : orbitProfile β n I x α ∈ P := by
    rw [Fintype.mem_piFinset]
    intro w
    rw [Fintype.mem_piFinset]
    intro j
    exact mem_Icc.mpr ⟨Int.floor_mono (by linarith [hα.1]), Int.floor_mono (by linarith [hα.2])⟩
  exact single_le_sum (f := fun v => ‖h v‖) (fun _ _ => norm_nonneg _) hmem

/-- Sum of squared distances to integers `F = ∑_{j<n} ‖β^j x‖²_{ℝ/ℤ}`. -/
def distSqSum (β : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range n, distanceToInteger (β ^ j * x) ^ 2

theorem distSqSum_nonneg (β : ℝ) (n : ℕ) (x : ℝ) : 0 ≤ distSqSum β n x :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- Mean quadratic cost `K_n = E[F + 1]` for a finite law `(I, p, x)`. -/
def meanDistSqCost {Ω : Type*} (β : ℝ) (n : ℕ) (I : Finset Ω) (p x : Ω → ℝ) : ℝ :=
  ∑ w ∈ I, p w * (distSqSum β n (x w) + 1)

theorem meanDistSqCost_nonneg {Ω : Type*} (β : ℝ) (n : ℕ) (I : Finset Ω) (p x : Ω → ℝ)
    (hp : ∀ w ∈ I, 0 ≤ p w) : 0 ≤ meanDistSqCost β n I p x :=
  sum_nonneg fun w hw => mul_nonneg (hp w hw) (by linarith [distSqSum_nonneg β n (x w)])

theorem one_le_meanDistSqCost {Ω : Type*} (β : ℝ) (n : ℕ) (I : Finset Ω) (p x : Ω → ℝ)
    (hp : ∀ w ∈ I, 0 ≤ p w) (hp₁ : ∑ w ∈ I, p w = 1) :
    1 ≤ meanDistSqCost β n I p x := by
  unfold meanDistSqCost
  calc
    1 = ∑ w ∈ I, p w * 1 := by simp [hp₁]
    _ ≤ ∑ w ∈ I, p w * (distSqSum β n (x w) + 1) :=
      sum_le_sum fun w hw => mul_le_mul_of_nonneg_left
        (by linarith [distSqSum_nonneg β n (x w)]) (hp w hw)

private theorem abs_le_two_distanceToInteger_local {z : ℝ} (hz : |z| ≤ 2 / 3) :
    |z| ≤ 2 * distanceToInteger z := by
  obtain ⟨hl, hr⟩ := abs_le.mp hz
  have h1 : (-1 : ℤ) ≤ ⌊z + 1 / 2⌋ := Int.le_floor.mpr (by norm_num; linarith)
  have h2 : ⌊z + 1 / 2⌋ < (2 : ℤ) := Int.floor_lt.mpr (by norm_num; linarith)
  have he : ⌊z + 1 / 2⌋ = -1 ∨ ⌊z + 1 / 2⌋ = 0 ∨ ⌊z + 1 / 2⌋ = 1 := by omega
  unfold distanceToInteger
  rcases he with he | he | he
  · rw [he]; push_cast; rw [abs_of_nonneg (by linarith : 0 ≤ z - (-1 : ℝ))]; linarith
  · simpa only [he, Int.cast_zero, sub_zero, two_mul] using
      (le_add_of_nonneg_right (abs_nonneg z) : |z| ≤ |z| + |z|)
  · rw [he]; push_cast; rw [abs_of_nonpos (by linarith : z - (1 : ℝ) ≤ 0)]; linarith

private theorem distanceToInteger_residual_local (β α x : ℝ) (j : ℕ) :
    distanceToInteger (residual β α x j) = distanceToInteger (β ^ j * x) := by
  unfold distanceToInteger residual
  rw [show β ^ j * x - ↑(rounded β α x j) + 1 / 2 =
      β ^ j * x + 1 / 2 - ↑(rounded β α x j) by ring,
    Int.floor_sub_intCast, Int.cast_sub]
  congr 1
  ring

/-- A nonzero error at time `j` forces either `β^j x` or `β^(j+1) x` to lie at
distance at least `1 / (2(a+b))` from the integers, independently of `α`. -/
theorem dist_ge_of_error_ne_zero {a b : ℕ} (ha : 0 < a) {α x : ℝ}
    (hα : α ∈ alphaInterval) {j : ℕ}
    (he : error a b (rounded ((b : ℝ) / a) α x) j ≠ 0) :
    1 / (2 * ((a : ℝ) + b)) ≤ distanceToInteger (((b : ℝ) / a) ^ j * x) ∨
      1 / (2 * ((a : ℝ) + b)) ≤ distanceToInteger (((b : ℝ) / a) ^ (j + 1) * x) := by
  let β := (b : ℝ) / a
  let z := residual β α x
  have haR : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hbR : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hA : (0 : ℝ) < (a : ℝ) + b := by positivity
  have he₁ : (1 : ℝ) ≤ |(error a b (rounded β α x) j : ℝ)| := by
    rw [← Int.cast_abs]
    have he' : error a b (rounded β α x) j ≠ 0 := he
    exact_mod_cast (show (1 : ℤ) ≤ |error a b (rounded β α x) j| from by
      have := abs_pos.mpr he'
      omega)
  have ht := abs_sub_le ((b : ℝ) * z j) (0 : ℝ) ((a : ℝ) * z (j + 1))
  simp only [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg haR,
    abs_of_nonneg hbR] at ht
  have heq := error_eq_residual (b := b) (ne_of_gt ha) α x j
  rw [← heq] at ht
  have hlarge : 1 / ((a : ℝ) + b) ≤ |z j| ∨ 1 / ((a : ℝ) + b) ≤ |z (j + 1)| := by
    by_contra h
    push Not at h
    obtain ⟨h₁, h₂⟩ := h
    have hmul₁ := mul_le_mul_of_nonneg_left h₁.le hbR
    have hmul₂ := mul_lt_mul_of_pos_left h₂ (Nat.cast_pos.mpr ha : 0 < (a : ℝ))
    have hu : ((a : ℝ) + b) * (1 / ((a : ℝ) + b)) = 1 := by field_simp
    nlinarith only [he₁, ht, hmul₁, hmul₂, hu]
  have hstep (k : ℕ) (hk : 1 / ((a : ℝ) + b) ≤ |z k|) :
      1 / (2 * ((a : ℝ) + b)) ≤ distanceToInteger (β ^ k * x) := by
    have hz := abs_le_two_distanceToInteger_local (abs_residual_le (β := β) (x := x) hα k)
    rw [distanceToInteger_residual_local] at hz
    have h2 : 1 / ((a : ℝ) + b) = 2 * (1 / (2 * ((a : ℝ) + b))) := by field_simp
    linarith
  rcases hlarge with h | h
  · exact Or.inl (hstep j h)
  · exact Or.inr (hstep (j + 1) h)

/-- Positions where some `α ∈ [1/3, 2/3]` can produce a nonzero error. -/
def allAlphaEventSuperset (a b n : ℕ) (x : ℝ) : Finset ℕ :=
  let β := (b : ℝ) / a
  (range n).filter fun j =>
    1 / (2 * ((a : ℝ) + b)) ≤ distanceToInteger (β ^ j * x) ∨
      1 / (2 * ((a : ℝ) + b)) ≤ distanceToInteger (β ^ (j + 1) * x)

theorem allAlphaEventSuperset_card_le {a b : ℕ} (ha : 0 < a) (n : ℕ) (x : ℝ) :
    ((allAlphaEventSuperset a b n x).card : ℝ) ≤
      8 * ((a : ℝ) + b) ^ 2 * distSqSum ((b : ℝ) / a) n x + 1 := by
  let β := (b : ℝ) / a
  let B : ℝ := 4 * ((a : ℝ) + b) ^ 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hpt (j : ℕ) :
      (if 1 / (2 * ((a : ℝ) + b)) ≤ distanceToInteger (β ^ j * x) ∨
          1 / (2 * ((a : ℝ) + b)) ≤ distanceToInteger (β ^ (j + 1) * x)
        then (1 : ℝ) else 0) ≤
        B * (distanceToInteger (β ^ j * x) ^ 2 + distanceToInteger (β ^ (j + 1) * x) ^ 2) := by
    split_ifs with h
    · have hsq (k : ℕ) (hk : 1 / (2 * ((a : ℝ) + b)) ≤ distanceToInteger (β ^ k * x)) :
          1 ≤ B * distanceToInteger (β ^ k * x) ^ 2 := by
        have hpos : 0 < 2 * ((a : ℝ) + b) := by positivity
        have h1 : 1 ≤ (2 * ((a : ℝ) + b)) * distanceToInteger (β ^ k * x) := by
          have := (div_le_iff₀ hpos).mp hk
          linarith
        have h2 := pow_le_pow_left₀ zero_le_one h1 2
        dsimp [B]
        nlinarith
      rcases h with h | h
      · exact (hsq j h).trans (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (sq_nonneg _)) hB)
      · exact (hsq (j + 1) h).trans (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (sq_nonneg _)) hB)
    · exact mul_nonneg hB (add_nonneg (sq_nonneg _) (sq_nonneg _))
  cases n with
  | zero => simp [allAlphaEventSuperset, distSqSum]
  | succ m =>
    have hcast : ((allAlphaEventSuperset a b (m + 1) x).card : ℝ) =
        ∑ j ∈ range (m + 1),
          if 1 / (2 * ((a : ℝ) + b)) ≤ distanceToInteger (β ^ j * x) ∨
              1 / (2 * ((a : ℝ) + b)) ≤ distanceToInteger (β ^ (j + 1) * x)
          then (1 : ℝ) else 0 := by
      unfold allAlphaEventSuperset
      rw [card_filter, Nat.cast_sum]
      refine sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    rw [hcast, sum_range_succ]
    have hlast : (if 1 / (2 * ((a : ℝ) + b)) ≤ distanceToInteger (β ^ m * x) ∨
          1 / (2 * ((a : ℝ) + b)) ≤ distanceToInteger (β ^ (m + 1) * x)
        then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    have hsum : (∑ j ∈ range m,
          if 1 / (2 * ((a : ℝ) + b)) ≤ distanceToInteger (β ^ j * x) ∨
              1 / (2 * ((a : ℝ) + b)) ≤ distanceToInteger (β ^ (j + 1) * x)
          then (1 : ℝ) else 0) ≤
        B * (∑ j ∈ range m, distanceToInteger (β ^ j * x) ^ 2) +
          B * (∑ j ∈ range m, distanceToInteger (β ^ (j + 1) * x) ^ 2) := by
      rw [← mul_add, ← sum_add_distrib, mul_sum]
      exact sum_le_sum fun j _ => hpt j
    have hpre : (∑ j ∈ range m, distanceToInteger (β ^ j * x) ^ 2) ≤ distSqSum β (m + 1) x := by
      unfold distSqSum; rw [sum_range_succ]; exact le_add_of_nonneg_right (sq_nonneg _)
    have hpost : (∑ j ∈ range m, distanceToInteger (β ^ (j + 1) * x) ^ 2) ≤ distSqSum β (m + 1) x := by
      unfold distSqSum; rw [sum_range_succ']; exact le_add_of_nonneg_right (sq_nonneg _)
    change _ ≤ 8 * ((a : ℝ) + b) ^ 2 * distSqSum β (m + 1) x + 1
    dsimp [B] at hsum hB
    nlinarith [hlast, hsum, mul_le_mul_of_nonneg_left hpre hB, mul_le_mul_of_nonneg_left hpost hB]

/-- Every rounded orbit's event count is bounded uniformly by `8(a+b)² F + 1`. -/
theorem eventCount_le_distSqSum_add_one {a b : ℕ} (ha : 0 < a) {α x : ℝ}
    (hα : α ∈ alphaInterval) (n : ℕ) :
    (eventCount a b (rounded ((b : ℝ) / a) α x) 0 n : ℝ) ≤
      8 * ((a : ℝ) + b) ^ 2 * distSqSum ((b : ℝ) / a) n x + 1 := by
  have hsub : (range n).filter (fun j => error a b (rounded ((b : ℝ) / a) α x) j ≠ 0) ⊆
      allAlphaEventSuperset a b n x := by
    intro j hj
    obtain ⟨hjn, he⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hjn, dist_ge_of_error_ne_zero ha hα he⟩
  have hcard : eventCount a b (rounded ((b : ℝ) / a) α x) 0 n ≤
      (allAlphaEventSuperset a b n x).card := by
    unfold eventCount
    simp only [zero_add]
    exact card_le_card hsub
  exact (Nat.cast_le.mpr hcard).trans (allAlphaEventSuperset_card_le ha n x)

/-- Superset of all candidate positions across the entire range `α ∈ [1/3, 2/3]`,
depending only on `x`, `n`, and `K`. -/
def allAlphaCandidates (a b n K : ℕ) (x : ℝ) : Finset ℕ :=
  let β := (b : ℝ) / a
  let U := insert 0 ((allAlphaEventSuperset a b n x).image (· + 1))
  let yLo (u : ℕ) : ℤ := ⌊β ^ u * x + 1 / 3⌋
  let cutoff (u : ℕ) (δ : ℤ) : ℕ :=
    u + Nat.findGreatest (fun d => (a : ℤ) ^ d ∣ (yLo u + δ)) (n - u)
  let B := U ×ˢ range (K + 1)
  (B.image (fun p => p.1 + p.2)) ∪
    ((B.image (fun p => cutoff p.1 0 - p.2)) ∪ (B.image (fun p => cutoff p.1 1 - p.2)))

theorem mem_allAlphaCandidates {a b : ℕ} (ha : 0 < a) (hc : a.Coprime b)
    {α x : ℝ} (hα : α ∈ alphaInterval) {n K i : ℕ} (hin : i < n)
    (hcand : candidateWidth a b (rounded ((b : ℝ) / a) α x) n i ≤ K) :
    i ∈ allAlphaCandidates a b n K x := by
  let β := (b : ℝ) / a
  let y := rounded β α x
  let u := runStart a b y i
  have hu_mem : u ∈ insert 0 ((allAlphaEventSuperset a b n x).image (· + 1)) := by
    rcases runStart_eq_zero_or_event y i with h0 | ⟨j, hj, he, hu_eq⟩
    · exact mem_insert.mpr (Or.inl h0)
    · exact mem_insert.mpr (Or.inr (mem_image.mpr
        ⟨j, mem_filter.mpr ⟨mem_range.mpr (hj.trans hin), dist_ge_of_error_ne_zero ha hα he⟩,
          hu_eq.symm⟩))
  have hu_le : u ≤ i := runStart_le _ _ _ _
  have hi_le : i ≤ runCutoff a b y n i := le_runCutoff hc y hin.le
  unfold allAlphaCandidates
  dsimp only
  change min (i - u) (runCutoff a b y n i - i) ≤ K at hcand
  rcases min_le_iff.mp hcand with hl | hr
  · refine mem_union.mpr (Or.inl (mem_image.mpr ⟨(u, i - u), ?_, Nat.add_sub_of_le hu_le⟩))
    exact mem_product.mpr ⟨hu_mem, mem_range.mpr (by omega)⟩
  · have hy_lo : ⌊β ^ u * x + 1 / 3⌋ ≤ y u :=
      Int.floor_mono (by linarith [hα.1])
    have hy_hi : y u ≤ ⌊β ^ u * x + 1 / 3⌋ + 1 := by
      rw [← Int.floor_add_one]
      exact Int.floor_mono (by linarith [hα.2])
    have hy_cases : y u = ⌊β ^ u * x + 1 / 3⌋ + 0 ∨ y u = ⌊β ^ u * x + 1 / 3⌋ + 1 := by omega
    refine mem_union.mpr (Or.inr ?_)
    rcases hy_cases with h0 | h1
    · refine mem_union.mpr (Or.inl (mem_image.mpr ⟨(u, runCutoff a b y n i - i),
        mem_product.mpr ⟨hu_mem, mem_range.mpr (by omega)⟩, ?_⟩))
      change u + Nat.findGreatest (fun d => (a : ℤ) ^ d ∣ (⌊β ^ u * x + 1 / 3⌋ + 0)) (n - u) -
        (runCutoff a b y n i - i) = i
      rw [← h0]
      change runCutoff a b y n i - (runCutoff a b y n i - i) = i
      omega
    · refine mem_union.mpr (Or.inr (mem_image.mpr ⟨(u, runCutoff a b y n i - i),
        mem_product.mpr ⟨hu_mem, mem_range.mpr (by omega)⟩, ?_⟩))
      change u + Nat.findGreatest (fun d => (a : ℤ) ^ d ∣ (⌊β ^ u * x + 1 / 3⌋ + 1)) (n - u) -
        (runCutoff a b y n i - i) = i
      rw [← h1]
      change runCutoff a b y n i - (runCutoff a b y n i - i) = i
      omega

/-- Cardinality of the union of candidate positions across all `α ∈ [1/3, 2/3]`
is `O_K(F + 1)`. -/
theorem allAlphaCandidates_card_le {a b : ℕ} (ha : 0 < a) (n K : ℕ) (x : ℝ) :
    ((allAlphaCandidates a b n K x).card : ℝ) ≤
      24 * ((K : ℝ) + 1) * ((a : ℝ) + b) ^ 2 * (distSqSum ((b : ℝ) / a) n x + 1) := by
  let E := allAlphaEventSuperset a b n x
  let U := insert 0 (E.image (· + 1))
  let B := U ×ˢ range (K + 1)
  have hcard : (allAlphaCandidates a b n K x).card ≤ 3 * (K + 1) * (E.card + 1) := by
    have hU : U.card ≤ E.card + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)
    have hB : B.card = U.card * (K + 1) := by rw [card_product, card_range]
    have h3 : (allAlphaCandidates a b n K x).card ≤ 3 * B.card := by
      unfold allAlphaCandidates
      dsimp only
      let S₁ := B.image (fun p => p.1 + p.2)
      let S₂ := B.image (fun p => p.1 + Nat.findGreatest (fun d => (a : ℤ) ^ d ∣ (⌊((b : ℝ) / a) ^ p.1 * x + 1 / 3⌋ + 0)) (n - p.1) - p.2)
      let S₃ := B.image (fun p => p.1 + Nat.findGreatest (fun d => (a : ℤ) ^ d ∣ (⌊((b : ℝ) / a) ^ p.1 * x + 1 / 3⌋ + 1)) (n - p.1) - p.2)
      change (S₁ ∪ (S₂ ∪ S₃)).card ≤ 3 * B.card
      have hu1 := card_union_le S₁ (S₂ ∪ S₃)
      have hu2 := card_union_le S₂ S₃
      have hi1 : S₁.card ≤ B.card := card_image_le
      have hi2 : S₂.card ≤ B.card := card_image_le
      have hi3 : S₃.card ≤ B.card := card_image_le
      omega
    calc
      (allAlphaCandidates a b n K x).card ≤ 3 * B.card := h3
      _ = 3 * (K + 1) * U.card := by rw [hB]; ring
      _ ≤ 3 * (K + 1) * (E.card + 1) := Nat.mul_le_mul_left _ hU
  have hcast : ((allAlphaCandidates a b n K x).card : ℝ) ≤
      3 * ((K : ℝ) + 1) * ((E.card : ℝ) + 1) := by exact_mod_cast hcard
  have hE := allAlphaEventSuperset_card_le (b := b) ha n x
  have h1 : (1 : ℝ) ≤ (a : ℝ) + b := by
    have : 1 ≤ a + b := by omega
    exact_mod_cast this
  have hsq : (1 : ℝ) ≤ ((a : ℝ) + b) ^ 2 := by nlinarith
  have hE2 : (E.card : ℝ) + 1 ≤ 8 * ((a : ℝ) + b) ^ 2 * (distSqSum ((b : ℝ) / a) n x + 1) := by
    nlinarith [distSqSum_nonneg ((b : ℝ) / a) n x]
  have hKpos : (0 : ℝ) ≤ 3 * ((K : ℝ) + 1) := by positivity
  calc
    ((allAlphaCandidates a b n K x).card : ℝ)
      ≤ 3 * ((K : ℝ) + 1) * ((E.card : ℝ) + 1) := hcast
    _ ≤ 3 * ((K : ℝ) + 1) * (8 * ((a : ℝ) + b) ^ 2 * (distSqSum ((b : ℝ) / a) n x + 1)) :=
      mul_le_mul_of_nonneg_left hE2 hKpos
    _ = 24 * ((K : ℝ) + 1) * ((a : ℝ) + b) ^ 2 * (distSqSum ((b : ℝ) / a) n x + 1) := by ring

/-- The past `(y_0, e_0, ..., e_{i-1})` strictly before time `i` (with `α` fixed outside). -/
def orbitPast (a b : ℕ) (y : ℕ → ℤ) (i : ℕ) : ℤ × (Fin i → ℤ) :=
  (y 0, errorHistory a b y i)

/-- Probability mass of the past `(y_0, e_0, ..., e_{i-1})` of `w`. -/
def pastMass {Ω : Type*} (a b : ℕ) (I : Finset Ω) (p : Ω → ℝ) (y : Ω → ℕ → ℤ)
    (i : ℕ) (w : Ω) : ℝ :=
  ∑ u ∈ I.filter (fun u => orbitPast a b (y u) i = orbitPast a b (y w) i), p u

/-- Joint probability mass of the past and current error `(y_0, e_0, ..., e_i)` of `w`. -/
def stepMass {Ω : Type*} (a b : ℕ) (I : Finset Ω) (p : Ω → ℝ) (y : Ω → ℕ → ℤ)
    (i : ℕ) (w : Ω) : ℝ :=
  ∑ u ∈ I.filter (fun u => orbitPast a b (y u) i = orbitPast a b (y w) i ∧
      error a b (y u) i = error a b (y w) i), p u

/-- Conditional self-information `l_i = -log Pr(e_i | α, y_0, e_0, ..., e_{i-1})`.
Returns `0` when the conditional probability is zero or undefined (mass zero). -/
def selfInfo {Ω : Type*} (a b : ℕ) (I : Finset Ω) (p : Ω → ℝ) (y : Ω → ℕ → ℤ)
    (i : ℕ) (w : Ω) : ℝ :=
  if 0 < stepMass a b I p y i w ∧ 0 < pastMass a b I p y i w then
    -Real.log (stepMass a b I p y i w / pastMass a b I p y i w)
  else 0

/-- Candidate-localized, `B`-truncated self-information `l_i* = 1_{cand} min(l_i, B)`. -/
def truncSelfInfo {Ω : Type*} (a b n K : ℕ) (B : ℝ) (I : Finset Ω) (p : Ω → ℝ)
    (y : Ω → ℕ → ℤ) (i : ℕ) (w : Ω) : ℝ :=
  if candidateWidth a b (y w) n i ≤ K then
    min (selfInfo a b I p y i w) B
  else 0

theorem stepMass_le_pastMass {Ω : Type*} (a b : ℕ) (I : Finset Ω) (p : Ω → ℝ)
    (y : Ω → ℕ → ℤ) (hp : ∀ u ∈ I, 0 ≤ p u) (i : ℕ) (w : Ω) :
    stepMass a b I p y i w ≤ pastMass a b I p y i w := by
  unfold stepMass pastMass
  refine sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) (fun u hu _ => hp u (mem_filter.mp hu).1)
  obtain ⟨huI, hpast, _⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨huI, hpast⟩

theorem selfInfo_nonneg {Ω : Type*} (a b : ℕ) (I : Finset Ω) (p : Ω → ℝ)
    (y : Ω → ℕ → ℤ) (hp : ∀ u ∈ I, 0 ≤ p u) (i : ℕ) (w : Ω) :
    0 ≤ selfInfo a b I p y i w := by
  unfold selfInfo
  split_ifs with h
  · rw [neg_nonneg]
    exact Real.log_nonpos (div_pos h.1 h.2).le
      ((div_le_one h.2).mpr (stepMass_le_pastMass a b I p y hp i w))
  · exact le_rfl

theorem truncSelfInfo_nonneg {Ω : Type*} (a b n K : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (I : Finset Ω) (p : Ω → ℝ) (y : Ω → ℕ → ℤ) (hp : ∀ u ∈ I, 0 ≤ p u) (i : ℕ) (w : Ω) :
    0 ≤ truncSelfInfo a b n K B I p y i w := by
  unfold truncSelfInfo
  split_ifs
  · exact le_min (selfInfo_nonneg a b I p y hp i w) hB
  · exact le_rfl

theorem truncSelfInfo_le_selfInfo {Ω : Type*} (a b n K : ℕ) (B : ℝ)
    (I : Finset Ω) (p : Ω → ℝ) (y : Ω → ℕ → ℤ) (hp : ∀ u ∈ I, 0 ≤ p u) (i : ℕ) (w : Ω) :
    truncSelfInfo a b n K B I p y i w ≤ selfInfo a b I p y i w := by
  unfold truncSelfInfo
  split_ifs
  · exact min_le_left _ _
  · exact selfInfo_nonneg a b I p y hp i w

theorem truncSelfInfo_le_bound {Ω : Type*} (a b n K : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (I : Finset Ω) (p : Ω → ℝ) (y : Ω → ℕ → ℤ) (i : ℕ) (w : Ω) :
    truncSelfInfo a b n K B I p y i w ≤ B := by
  unfold truncSelfInfo
  split_ifs
  · exact min_le_right _ _
  · exact hB

theorem truncSelfInfo_eq_zero_of_not_candidate {Ω : Type*} (a b n K : ℕ) (B : ℝ)
    (I : Finset Ω) (p : Ω → ℝ) (y : Ω → ℕ → ℤ) {i : ℕ} {w : Ω}
    (hnc : K < candidateWidth a b (y w) n i) :
    truncSelfInfo a b n K B I p y i w = 0 := by
  unfold truncSelfInfo
  rw [if_neg (not_le.mpr hnc)]

/-- `selfInfo` at `i < n` depends on `y` only through the values at times `0..n`. -/
theorem selfInfo_eq_of_orbit_eq {Ω : Type*} (a b n : ℕ) (I : Finset Ω) (p : Ω → ℝ)
    {y y' : Ω → ℕ → ℤ} (h : ∀ u ∈ I, ∀ j ≤ n, y u j = y' u j)
    {i : ℕ} (hi : i < n) {w : Ω} (hw : w ∈ I) :
    selfInfo a b I p y i w = selfInfo a b I p y' i w := by
  have herr (u) (hu : u ∈ I) (j : ℕ) (hj : j < n) : error a b (y u) j = error a b (y' u) j := by
    unfold error
    rw [h u hu (j + 1) hj, h u hu j hj.le]
  have hpast (u) (hu : u ∈ I) : orbitPast a b (y u) i = orbitPast a b (y' u) i := by
    apply Prod.ext
    · exact h u hu 0 (Nat.zero_le n)
    · funext k
      exact herr u hu k.val (k.isLt.trans hi)
  have hpm : pastMass a b I p y i w = pastMass a b I p y' i w := by
    unfold pastMass
    refine sum_congr (filter_congr fun u hu => ?_) (fun _ _ => rfl)
    rw [hpast u hu, hpast w hw]
  have hsm : stepMass a b I p y i w = stepMass a b I p y' i w := by
    unfold stepMass
    refine sum_congr (filter_congr fun u hu => ?_) (fun _ _ => rfl)
    rw [hpast u hu, hpast w hw, herr u hu i hi, herr w hw i hi]
  unfold selfInfo
  rw [hpm, hsm]

/-- `candidateWidth` at `i ≤ n` depends on `y` only through times `0..n`. -/
theorem candidateWidth_eq_of_orbit_eq {a b n : ℕ} {y y' : ℕ → ℤ}
    (h : ∀ j ≤ n, y j = y' j) {i : ℕ} (hi : i ≤ n) :
    candidateWidth a b y n i = candidateWidth a b y' n i := by
  have herr (j : ℕ) (hj : j < i) : error a b y j = error a b y' j := by
    unfold error
    rw [h (j + 1) (by omega), h j (by omega)]
  have hu : runStart a b y i = runStart a b y' i := runStart_eq_of_past_eq herr
  have hyu : y (runStart a b y i) = y' (runStart a b y i) :=
    h _ ((runStart_le a b y i).trans hi)
  simp only [candidateWidth, runCutoff, hu]
  rw [← hu, hyu]

/-- Expected `selfInfo` on a past fiber equals `massEntropy` of the next error on that fiber. -/
theorem sum_selfInfo_fiber {Ω : Type*} (a b : ℕ) (I : Finset Ω) (p : Ω → ℝ)
    (y : Ω → ℕ → ℤ) (hp : ∀ u ∈ I, 0 ≤ p u) (i : ℕ) (h : ℤ × (Fin i → ℤ)) :
    let E := I.filter (fun u => orbitPast a b (y u) i = h)
    (∑ w ∈ E, p w * selfInfo a b I p y i w) =
      FiniteInformation.entropy E p (fun w => error a b (y w) i) := by
  dsimp only
  let E := I.filter (fun u => orbitPast a b (y u) i = h)
  let W := ∑ u ∈ E, p u
  have hpm (w) (hw : w ∈ E) : pastMass a b I p y i w = W := by
    unfold pastMass
    dsimp [W, E]
    rw [(mem_filter.mp hw).2]
  have hsm (w) (hw : w ∈ E) :
      stepMass a b I p y i w = FiniteInformation.outputMass E p (fun u => error a b (y u) i) (error a b (y w) i) := by
    unfold stepMass FiniteInformation.outputMass
    refine sum_congr ?_ (fun _ _ => rfl)
    ext u
    simp only [E, mem_filter]
    have hwh := (mem_filter.mp hw).2
    exact ⟨fun ⟨huI, hp1, he1⟩ => ⟨⟨huI, hp1.trans hwh⟩, he1⟩,
      fun ⟨⟨huI, hp1⟩, he1⟩ => ⟨huI, hp1.trans hwh.symm, he1⟩⟩
  rw [← sum_fiberwise_of_maps_to (t := E.image (fun w => error a b (y w) i))
    (g := fun w => error a b (y w) i) (fun w hw => mem_image_of_mem _ hw)]
  unfold FiniteInformation.entropy massEntropy
  dsimp only
  have hsum_out : ∑ e ∈ E.image (fun w => error a b (y w) i),
      FiniteInformation.outputMass E p (fun w => error a b (y w) i) e = W :=
    FiniteInformation.sum_outputMass E p (fun w => error a b (y w) i) _ (fun w hw => mem_image_of_mem _ hw)
  have hW_eq : (∑ x ∈ E.image (fun w => error a b (y w) i),
      FiniteInformation.outputMass E p (fun w => error a b (y w) i) x) = W := hsum_out
  refine sum_congr (by ext; simp [E]) fun e _ => ?_
  rw [show (∑ x ∈ @Finset.image Ω ℤ (FiniteInformation.classicalEq ℤ) (fun w => error a b (y w) i) E,
      FiniteInformation.outputMass E p (fun w => error a b (y w) i) x) = W by
    convert hW_eq]
  let F := E.filter (fun w => error a b (y w) i = e)
  let m := FiniteInformation.outputMass E p (fun w => error a b (y w) i) e
  have hm_eq : ∑ w ∈ F, p w = m := by
    unfold m F FiniteInformation.outputMass
    exact sum_congr (by ext; simp) (fun _ _ => rfl)
  have hconst (w) (hw : w ∈ F) :
      selfInfo a b I p y i w = if 0 < m ∧ 0 < W then -Real.log (m / W) else 0 := by
    have hwE : w ∈ E := (mem_filter.mp hw).1
    have hwe : error a b (y w) i = e := (mem_filter.mp hw).2
    unfold selfInfo
    rw [hpm w hwE, hsm w hwE, hwe]
  rw [sum_congr rfl (fun w hw => congrArg (p w * ·) (hconst w hw)), ← sum_mul, hm_eq]
  change m * (if 0 < m ∧ 0 < W then -Real.log (m / W) else 0) = m * Real.log (W / m)
  have hm_nonneg : 0 ≤ m := FiniteInformation.outputMass_nonneg E p _ (fun u hu => hp u (mem_filter.mp hu).1) e
  have hm_le_W : m ≤ W := by
    rw [← hm_eq]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun u hu _ => hp u (mem_filter.mp hu).1)
  by_cases hm0 : m = 0
  · simp [hm0]
  · have hm_pos : 0 < m := lt_of_le_of_ne hm_nonneg (Ne.symm hm0)
    have hW_pos : 0 < W := hm_pos.trans_le hm_le_W
    rw [if_pos ⟨hm_pos, hW_pos⟩, Real.log_div hm_pos.ne' hW_pos.ne',
      Real.log_div hW_pos.ne' hm_pos.ne']
    ring

/-- The expected self-information at time `i` equals the conditional entropy
`H(e_i | y_0, e_0, ..., e_{i-1})`. -/
theorem sum_selfInfo_eq_condEntropy {Ω : Type*} (a b : ℕ) (I : Finset Ω) (p : Ω → ℝ)
    (y : Ω → ℕ → ℤ) (hp : ∀ u ∈ I, 0 ≤ p u) (i : ℕ) :
    (∑ w ∈ I, p w * selfInfo a b I p y i w) =
      FiniteInformation.condEntropy I p (fun w => error a b (y w) i)
        (fun w => orbitPast a b (y w) i) := by
  rw [← sum_fiberwise_of_maps_to (t := I.image (fun w => orbitPast a b (y w) i))
    (g := fun w => orbitPast a b (y w) i) (fun w hw => mem_image_of_mem _ hw)]
  unfold FiniteInformation.condEntropy
  refine sum_congr (by ext; simp) fun h _ => ?_
  have hf := sum_selfInfo_fiber a b I p y hp i h
  dsimp only at hf
  rw [hf]
  congr 1
  ext u
  simp

/-- Elementary truncation tail bound: `q * max(-log q - B, 0) ≤ exp(-B)` for `0 < q ≤ 1`. -/
private theorem mul_max_neg_log_sub_le {q B : ℝ} (hq : 0 < q) :
    q * max (-Real.log q - B) 0 ≤ Real.exp (-B) := by
  by_cases h : -Real.log q - B ≤ 0
  · rw [max_eq_right h, mul_zero]
    exact (Real.exp_pos _).le
  · push Not at h
    rw [max_eq_left h.le]
    let t : ℝ := q * Real.exp B
    have ht : 0 < t := mul_pos hq (Real.exp_pos B)
    have hlog_inv : Real.log (t⁻¹) ≤ t⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
    rw [Real.log_inv] at hlog_inv
    have ht_mul : t * (-Real.log t) ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_left hlog_inv ht.le
      rw [mul_sub, mul_inv_cancel₀ ht.ne', mul_one] at hm
      linarith
    have hlogt : -Real.log t = -Real.log q - B := by
      dsimp [t]
      rw [Real.log_mul hq.ne' (Real.exp_pos B).ne', Real.log_exp]
      ring
    rw [hlogt] at ht_mul
    have hmul := mul_le_mul_of_nonneg_left ht_mul (Real.exp_pos (-B)).le
    have hsimp : Real.exp (-B) * (t * (-Real.log q - B)) = q * (-Real.log q - B) := by
      dsimp [t]
      rw [← mul_assoc, mul_left_comm (Real.exp (-B)) q, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, mul_one]
    rw [hsimp, mul_one] at hmul
    exact hmul

/-- Expected excess of `selfInfo` above `B` on a past fiber is at most `|A| * exp(-B)`
times the fiber mass. -/
private theorem sum_selfInfo_tail_fiber_le {Ω : Type*} (a b : ℕ) (I : Finset Ω) (p : Ω → ℝ)
    (y : Ω → ℕ → ℤ) (hp : ∀ u ∈ I, 0 ≤ p u) {i : ℕ} (B : ℝ)
    (he : ∀ u ∈ I, error a b (y u) i ∈ errorAlphabet (a + b)) (h : ℤ × (Fin i → ℤ)) :
    let E := I.filter (fun u => orbitPast a b (y u) i = h)
    (∑ w ∈ E, p w * (selfInfo a b I p y i w - min (selfInfo a b I p y i w) B)) ≤
      (∑ w ∈ E, p w) * ((errorAlphabet (a + b)).card : ℝ) * Real.exp (-B) := by
  dsimp only
  let E := I.filter (fun u => orbitPast a b (y u) i = h)
  let A := errorAlphabet (a + b)
  let W := ∑ u ∈ E, p u
  have hW_nonneg : 0 ≤ W := sum_nonneg fun u hu => hp u (mem_filter.mp hu).1
  have hpm (w) (hw : w ∈ E) : pastMass a b I p y i w = W := by
    unfold pastMass
    dsimp [W, E]
    rw [(mem_filter.mp hw).2]
  have hsm (w) (hw : w ∈ E) :
      stepMass a b I p y i w = FiniteInformation.outputMass E p (fun u => error a b (y u) i) (error a b (y w) i) := by
    unfold stepMass FiniteInformation.outputMass
    refine sum_congr ?_ (fun _ _ => rfl)
    ext u
    simp only [E, mem_filter]
    have hwh := (mem_filter.mp hw).2
    exact ⟨fun ⟨huI, hp1, he1⟩ => ⟨⟨huI, hp1.trans hwh⟩, he1⟩,
      fun ⟨⟨huI, hp1⟩, he1⟩ => ⟨huI, hp1.trans hwh.symm, he1⟩⟩
  rw [← sum_fiberwise_of_maps_to (t := A) (g := fun w => error a b (y w) i)
    (fun w hw => he w (mem_filter.mp hw).1)]
  calc
    (∑ e ∈ A, ∑ w ∈ E.filter (fun w => error a b (y w) i = e),
        p w * (selfInfo a b I p y i w - min (selfInfo a b I p y i w) B))
      ≤ ∑ e ∈ A, W * Real.exp (-B) := by
        refine sum_le_sum fun e _ => ?_
        let m := FiniteInformation.outputMass E p (fun u => error a b (y u) i) e
        have hm_nonneg : 0 ≤ m := FiniteInformation.outputMass_nonneg E p _
          (fun u hu => hp u (mem_filter.mp hu).1) e
        have hconst (w) (hw : w ∈ E.filter (fun w => error a b (y w) i = e)) :
            selfInfo a b I p y i w - min (selfInfo a b I p y i w) B =
              max (selfInfo a b I p y i w - B) 0 := by
          rcases le_total (selfInfo a b I p y i w) B with hle | hle
          · rw [min_eq_left hle, sub_self, max_eq_right (sub_nonpos.mpr hle)]
          · rw [min_eq_right hle, max_eq_left (sub_nonneg.mpr hle)]
        have hconst2 (w) (hw : w ∈ E.filter (fun w => error a b (y w) i = e)) :
            selfInfo a b I p y i w = if 0 < m ∧ 0 < W then -Real.log (m / W) else 0 := by
          have hwE : w ∈ E := (mem_filter.mp hw).1
          have hwe : error a b (y w) i = e := (mem_filter.mp hw).2
          unfold selfInfo
          rw [hpm w hwE, hsm w hwE, hwe]
        have hm_eq : (∑ w ∈ E.filter (fun w => error a b (y w) i = e), p w) = m := by
          unfold m FiniteInformation.outputMass
          exact sum_congr (by ext; simp) (fun _ _ => rfl)
        rw [sum_congr rfl fun w hw => by rw [hconst w hw, hconst2 w hw], ← sum_mul, hm_eq]
        by_cases hpos : 0 < m ∧ 0 < W
        · rw [if_pos hpos]
          have hq : 0 < m / W := div_pos hpos.1 hpos.2
          have hh := mul_le_mul_of_nonneg_left (mul_max_neg_log_sub_le (B := B) hq) hpos.2.le
          have hsimp : W * (m / W * max (-Real.log (m / W) - B) 0) =
              m * max (-Real.log (m / W) - B) 0 := by
            rw [← mul_assoc, mul_div_cancel₀ _ hpos.2.ne']
          rwa [hsimp] at hh
        · rw [if_neg hpos]
          by_cases hm0 : m = 0
          · rw [hm0, zero_mul]
            exact mul_nonneg hW_nonneg (Real.exp_pos _).le
          · have hm_pos : 0 < m := lt_of_le_of_ne hm_nonneg (Ne.symm hm0)
            have hW0 : W ≤ 0 := by
              by_contra hWpos
              push Not at hWpos
              exact hpos ⟨hm_pos, hWpos⟩
            have hm_le_W : m ≤ W := by
              rw [← hm_eq]
              exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                (fun u hu _ => hp u (mem_filter.mp hu).1)
            linarith
    _ = W * (A.card : ℝ) * Real.exp (-B) := by
        rw [sum_const, nsmul_eq_mul]
        ring

/-- Non-candidate conditional self-information is bounded by Eq (12) summed over `y_0`-fibers. -/
theorem sum_noncandidate_selfInfo_le (subspace : External.SchlickeweiSubspaceTheorem)
    {a b : ℕ} (ha : 1 < a) (hab : a < b) (hc : a.Coprime b)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ (n : ℕ) (α : ℝ), α ∈ alphaInterval →
      ∀ {Ω : Type*} (I : Finset Ω) (p x : Ω → ℝ),
        (∀ w ∈ I, 0 ≤ p w) → (∑ w ∈ I, p w = 1) →
        let y (w : Ω) := rounded ((b : ℝ) / a) α (x w)
        (∑ i ∈ range n, ∑ w ∈ I,
            if K < candidateWidth a b (y w) n i then p w * selfInfo a b I p y i w else 0) ≤
          ε * ((∑ w ∈ I, p w * (eventCount a b (y w) 0 n : ℝ)) + 1) := by
  have ha₀ : 0 < a := zero_lt_one.trans ha
  obtain ⟨K, hK⟩ := noncandidate_conditional_entropy_uniform_le subspace ha hab hc ε hε
  refine ⟨K, fun n α hα {Ω} I p x hp hp₁ => ?_⟩
  dsimp only
  let y (w : Ω) := rounded ((b : ℝ) / a) α (x w)
  -- Partition `I` by `y w 0`.
  let Y₀ := I.image (fun w => y w 0)
  let F₀ (v : ℤ) := I.filter (fun w => y w 0 = v)
  let M₀ (v : ℤ) := ∑ w ∈ F₀ v, p w
  have hsplit_i (i : ℕ) :
      (∑ w ∈ I, if K < candidateWidth a b (y w) n i then p w * selfInfo a b I p y i w else 0) =
      ∑ v ∈ Y₀, noncandidateConditionalEntropy a b K n i (F₀ v) p y := by
    rw [← sum_fiberwise_of_maps_to (t := Y₀) (g := fun w => y w 0) (fun w hw => mem_image_of_mem _ hw)]
    refine sum_congr rfl fun v _ => ?_
    -- Inside `F₀ v`, `y w 0 = v` is constant, so `orbitPast` determines `errorHistory`.
    have hsame_selfInfo (w : Ω) (hw : w ∈ F₀ v) :
        selfInfo a b I p y i w = selfInfo a b (F₀ v) p y i w := by
      have hwv := (mem_filter.mp hw).2
      have hpm : pastMass a b I p y i w = pastMass a b (F₀ v) p y i w := by
        unfold pastMass
        refine sum_congr ?_ (fun _ _ => rfl)
        ext u
        simp only [F₀, mem_filter, orbitPast, Prod.mk.injEq]
        exact ⟨fun ⟨huI, hy0, hh⟩ => ⟨⟨huI, hy0.trans hwv⟩, hy0, hh⟩,
          fun ⟨⟨huI, _⟩, hy0, hh⟩ => ⟨huI, hy0, hh⟩⟩
      have hsm : stepMass a b I p y i w = stepMass a b (F₀ v) p y i w := by
        unfold stepMass
        refine sum_congr ?_ (fun _ _ => rfl)
        ext u
        simp only [F₀, mem_filter, orbitPast, Prod.mk.injEq]
        exact ⟨fun ⟨huI, ⟨hy0, hh⟩, he⟩ => ⟨⟨huI, hy0.trans hwv⟩, ⟨hy0, hh⟩, he⟩,
          fun ⟨⟨huI, _⟩, ⟨hy0, hh⟩, he⟩ => ⟨huI, ⟨hy0, hh⟩, he⟩⟩
      unfold selfInfo
      rw [hpm, hsm]
    rw [sum_congr rfl fun w hw => by rw [hsame_selfInfo w hw]]
    rw [← sum_fiberwise_of_maps_to (t := (F₀ v).image (fun w => errorHistory a b (y w) i))
      (g := fun w => errorHistory a b (y w) i) (fun w hw => mem_image_of_mem _ hw)]
    unfold noncandidateConditionalEntropy
    refine sum_congr rfl fun h hh => ?_
    have h₀_v : ∀ w ∈ F₀ v, ∀ u ∈ F₀ v, y w 0 = y u 0 := fun w hw u hu =>
      (mem_filter.mp hw).2.trans (mem_filter.mp hu).2.symm
    have hwidth (w : Ω) (hw : w ∈ (F₀ v).filter (fun w => errorHistory a b (y w) i = h)) :
        candidateWidth a b (y w) n i = historyWidth a b n i (F₀ v) y h := by
      rw [← (mem_filter.mp hw).2]
      exact (historyWidth_eq_candidateWidth ha₀ n i (F₀ v) y h₀_v (mem_filter.mp hw).1).symm
    by_cases hK_h : K < historyWidth a b n i (F₀ v) y h
    · rw [if_pos hK_h]
      have hrew : ∀ w ∈ (F₀ v).filter (fun w => errorHistory a b (y w) i = h),
          (if K < candidateWidth a b (y w) n i then p w * selfInfo a b (F₀ v) p y i w else 0) =
            p w * selfInfo a b (F₀ v) p y i w := fun w hw => if_pos (by rwa [hwidth w hw])
      rw [sum_congr rfl hrew]
      have hfilt_past : (F₀ v).filter (fun w => errorHistory a b (y w) i = h) =
          (F₀ v).filter (fun w => orbitPast a b (y w) i = (v, h)) := by
        ext w
        simp only [mem_filter, orbitPast, Prod.mk.injEq]
        exact ⟨fun ⟨hw, hh'⟩ => ⟨hw, (mem_filter.mp hw).2, hh'⟩, fun ⟨hw, _, hh'⟩ => ⟨hw, hh'⟩⟩
      rw [hfilt_past, sum_selfInfo_fiber a b (F₀ v) p y (fun u hu => hp u (mem_filter.mp hu).1) i (v, h)]
      rw [← hfilt_past]
      have he_mem (w) (hw : w ∈ (F₀ v).filter (fun w => errorHistory a b (y w) i = h)) :
          error a b (y w) i ∈ errorAlphabet (a + b) := by
        have h1 := abs_error_le (b := b) ha₀.ne' (x := x w) hα i
        have h2 : |(error a b (y w) i : ℝ)| ≤ (a : ℝ) + b :=
          h1.trans (mul_le_of_le_one_left (by positivity) (by norm_num))
        exact mem_Icc.mpr (abs_le.mp (by exact_mod_cast h2))
      rw [FiniteInformation.entropy_eq_alphabet _ p (fun w => error a b (y w) i)
        (errorAlphabet (a + b)) he_mem]
      congr 1
      funext e
      unfold FiniteInformation.outputMass
      exact sum_congr (by ext; simp) (fun _ _ => rfl)
    · rw [if_neg hK_h]
      exact sum_eq_zero fun w hw => if_neg (by rwa [hwidth w hw])
  change (∑ i ∈ range n, ∑ w ∈ I,
      if K < candidateWidth a b (y w) n i then p w * selfInfo a b I p y i w else 0) ≤
    ε * ((∑ w ∈ I, p w * (eventCount a b (y w) 0 n : ℝ)) + 1)
  simp_rw [hsplit_i]
  rw [sum_comm]
  have hfiber_bound (v : ℤ) (hv : v ∈ Y₀) :
      (∑ i ∈ range n, noncandidateConditionalEntropy a b K n i (F₀ v) p y) ≤
        ε * ((∑ w ∈ F₀ v, p w * (eventCount a b (y w) 0 n : ℝ)) + M₀ v) := by
    have hpF (w : Ω) (hw : w ∈ F₀ v) : 0 ≤ p w := hp w (mem_filter.mp hw).1
    have hM_nonneg : 0 ≤ M₀ v := sum_nonneg hpF
    by_cases hM0 : M₀ v = 0
    · have hpz (w : Ω) (hw : w ∈ F₀ v) : p w = 0 :=
        le_antisymm ((single_le_sum hpF hw).trans_eq hM0) (hpF w hw)
      have h0 : ∀ i ∈ range n, noncandidateConditionalEntropy a b K n i (F₀ v) p y = 0 := by
        intro i _
        unfold noncandidateConditionalEntropy
        refine sum_eq_zero fun h _ => ?_
        split_ifs
        · unfold massEntropy
          dsimp only
          refine sum_eq_zero fun e _ => ?_
          have hz : ∑ ω ∈ ((F₀ v).filter (fun ω => errorHistory a b (y ω) i = h)).filter
              (fun ω => error a b (y ω) i = e), p ω = 0 :=
            sum_eq_zero fun w hw => hpz w (mem_filter.mp (mem_filter.mp hw).1).1
          rw [hz, zero_mul]
        · rfl
      rw [sum_eq_zero h0, hM0, add_zero, sum_eq_zero fun w hw => by rw [hpz w hw, zero_mul], mul_zero]
    · have hM_pos : 0 < M₀ v := lt_of_le_of_ne hM_nonneg (Ne.symm hM0)
      let q (w : Ω) := p w / M₀ v
      have hq (w : Ω) (hw : w ∈ F₀ v) : 0 ≤ q w := div_nonneg (hpF w hw) hM_pos.le
      have hq₁ : ∑ w ∈ F₀ v, q w = 1 := by
        unfold q; rw [← sum_div]; exact div_self hM0
      have h₀_v : ∀ w ∈ F₀ v, ∀ u ∈ F₀ v, y w 0 = y u 0 := fun w hw u hu =>
        (mem_filter.mp hw).2.trans (mem_filter.mp hu).2.symm
      have hbound := hK n α hα (F₀ v) q x hq hq₁ h₀_v
      have hscale (i : ℕ) :
          noncandidateConditionalEntropy a b K n i (F₀ v) p y =
            M₀ v * noncandidateConditionalEntropy a b K n i (F₀ v) q y := by
        unfold noncandidateConditionalEntropy
        rw [mul_sum]
        refine sum_congr rfl fun h _ => ?_
        split_ifs
        · rw [← massEntropy_scale]
          congr 1
          funext e
          rw [mul_sum]
          refine sum_congr rfl fun w _ => ?_
          dsimp [q]
          exact (mul_div_cancel₀ (p w) hM0).symm
        · rw [mul_zero]
      simp_rw [hscale, ← mul_sum]
      calc
        M₀ v * ∑ i ∈ range n, noncandidateConditionalEntropy a b K n i (F₀ v) q y
          ≤ M₀ v * (ε * ((∑ w ∈ F₀ v, q w * (eventCount a b (y w) 0 n : ℝ)) + 1)) :=
            mul_le_mul_of_nonneg_left hbound hM_pos.le
        _ = ε * ((∑ w ∈ F₀ v, p w * (eventCount a b (y w) 0 n : ℝ)) + M₀ v) := by
            rw [mul_left_comm, mul_add, mul_one, mul_sum]
            congr 2
            refine sum_congr rfl fun w _ => ?_
            dsimp [q]
            rw [← mul_assoc, mul_div_cancel₀ _ hM0]
  calc
    (∑ v ∈ Y₀, ∑ i ∈ range n, noncandidateConditionalEntropy a b K n i (F₀ v) p y)
      ≤ ∑ v ∈ Y₀, ε * ((∑ w ∈ F₀ v, p w * (eventCount a b (y w) 0 n : ℝ)) + M₀ v) :=
        sum_le_sum hfiber_bound
    _ = ε * ((∑ w ∈ I, p w * (eventCount a b (y w) 0 n : ℝ)) + 1) := by
        rw [← mul_sum, sum_add_distrib]
        rw [sum_fiberwise_of_maps_to (t := Y₀) (g := fun w => y w 0)
          (fun w hw => mem_image_of_mem _ hw)]
        have hMsum : ∑ v ∈ Y₀, M₀ v = 1 := by
          unfold M₀
          rw [sum_fiberwise_of_maps_to (t := Y₀) (g := fun w => y w 0)
            (fun w hw => mem_image_of_mem _ hw), hp₁]
        rw [hMsum]

/-- Equation (39) pointwise for every `α ∈ [1/3, 2/3]`: choosing `K` and `B`
appropriately makes the total expected truncation and localization loss at most `ε K_n`. -/
theorem truncSelfInfo_loss_le_of_alpha (subspace : External.SchlickeweiSubspaceTheorem)
    {a b : ℕ} (ha : 1 < a) (hab : a < b) (hc : a.Coprime b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (B : ℝ), 0 < B ∧ ∀ (n : ℕ) (α : ℝ), α ∈ alphaInterval →
      ∀ {Ω : Type*} (I : Finset Ω) (p x : Ω → ℝ),
        (∀ w ∈ I, 0 ≤ p w) → (∑ w ∈ I, p w = 1) →
        let β := (b : ℝ) / a
        let y (w : Ω) := rounded β α (x w)
        (∑ i ∈ range n, ∑ w ∈ I,
            p w * (selfInfo a b I p y i w - truncSelfInfo a b n K B I p y i w)) ≤
          ε * meanDistSqCost β n I p x := by
  have ha₀ : 0 < a := zero_lt_one.trans ha
  let C_k : ℝ := 8 * ((a : ℝ) + b) ^ 2 + 2
  have hC_k : 0 < C_k := by dsimp [C_k]; positivity
  obtain ⟨K, hK⟩ := sum_noncandidate_selfInfo_le subspace ha hab hc (ε / (2 * C_k)) (by positivity)
  let A_card : ℝ := ((errorAlphabet (a + b)).card : ℝ)
  have hA_card : 0 < A_card := by
    dsimp [A_card]
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨0, mem_Icc.mpr ⟨by omega, by omega⟩⟩)
  let D : ℝ := 2 * ((K : ℝ) + 1) * A_card * C_k
  have hD : 0 < D := by dsimp [D]; positivity
  let B : ℝ := max 1 (Real.log (2 * D / ε))
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hB_exp : D * Real.exp (-B) ≤ ε / 2 := by
    have hle : Real.log (2 * D / ε) ≤ B := le_max_right _ _
    have h1 : Real.exp (-B) ≤ (2 * D / ε)⁻¹ := by
      rw [Real.exp_neg, ← Real.exp_log (show 0 < 2 * D / ε by positivity)]
      exact inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr hle)
    have h2 := mul_le_mul_of_nonneg_left h1 hD.le
    have h3 : D * (2 * D / ε)⁻¹ = ε / 2 := by field_simp [hD.ne', hε.ne']
    rwa [h3] at h2
  refine ⟨K, B, hB_pos, fun n α hα {Ω} I p x hp hp₁ => ?_⟩
  dsimp only
  let β := (b : ℝ) / a
  let y (w : Ω) := rounded β α (x w)
  have he_mem (w : Ω) (i : ℕ) : error a b (y w) i ∈ errorAlphabet (a + b) := by
    have h1 := abs_error_le (b := b) ha₀.ne' (x := x w) hα i
    have h2 : |(error a b (y w) i : ℝ)| ≤ (a : ℝ) + b :=
      h1.trans (mul_le_of_le_one_left (by positivity) (by norm_num))
    exact mem_Icc.mpr (abs_le.mp (by exact_mod_cast h2))
  -- Split each term into non-candidate part and candidate truncation tail.
  have hsplit (i : ℕ) (w : Ω) :
      p w * (selfInfo a b I p y i w - truncSelfInfo a b n K B I p y i w) =
        (if K < candidateWidth a b (y w) n i then p w * selfInfo a b I p y i w else 0) +
        (if candidateWidth a b (y w) n i ≤ K
          then p w * (selfInfo a b I p y i w - min (selfInfo a b I p y i w) B) else 0) := by
    unfold truncSelfInfo
    by_cases hcw : candidateWidth a b (y w) n i ≤ K
    · rw [if_pos hcw, if_neg (not_lt.mpr hcw), if_pos hcw, zero_add]
    · rw [if_neg hcw, sub_zero, if_pos (lt_of_not_ge hcw), if_neg hcw, add_zero]
  change (∑ i ∈ range n, ∑ w ∈ I,
      p w * (selfInfo a b I p y i w - truncSelfInfo a b n K B I p y i w)) ≤
    ε * meanDistSqCost β n I p x
  simp_rw [hsplit, sum_add_distrib]
  -- Bound the candidate truncation tail via `sum_selfInfo_tail_fiber_le` and `candidate_card_le`.
  have htail_i (i : ℕ) :
      (∑ w ∈ I, if candidateWidth a b (y w) n i ≤ K
          then p w * (selfInfo a b I p y i w - min (selfInfo a b I p y i w) B) else 0) ≤
        (∑ w ∈ I, if candidateWidth a b (y w) n i ≤ K then p w else 0) * A_card * Real.exp (-B) := by
    rw [← sum_fiberwise_of_maps_to (t := I.image (fun w => orbitPast a b (y w) i))
      (g := fun w => orbitPast a b (y w) i) (fun w hw => mem_image_of_mem _ hw)]
    rw [← sum_fiberwise_of_maps_to (t := I.image (fun w => orbitPast a b (y w) i))
      (g := fun w => orbitPast a b (y w) i) (fun w hw => mem_image_of_mem _ hw)
      (fun w => if candidateWidth a b (y w) n i ≤ K then p w else 0)]
    rw [sum_mul, sum_mul]
    refine sum_le_sum fun h hh => ?_
    obtain ⟨w₀, hw₀I, hw₀h⟩ := mem_image.mp hh
    have hcw_eq (w : Ω) (hw : w ∈ I.filter (fun u => orbitPast a b (y u) i = h)) :
        candidateWidth a b (y w) n i = candidateWidth a b (y w₀) n i := by
      have hpast := (mem_filter.mp hw).2.trans hw₀h.symm
      exact candidateWidth_eq_of_past_eq ha₀ (congrArg Prod.fst hpast)
        (fun j hj => congrFun (congrArg Prod.snd hpast) ⟨j, hj⟩)
    by_cases hcw : candidateWidth a b (y w₀) n i ≤ K
    · have h1 : ∀ w ∈ I.filter (fun u => orbitPast a b (y u) i = h),
          (if candidateWidth a b (y w) n i ≤ K
            then p w * (selfInfo a b I p y i w - min (selfInfo a b I p y i w) B) else 0) =
            p w * (selfInfo a b I p y i w - min (selfInfo a b I p y i w) B) := fun w hw =>
        if_pos (by rwa [hcw_eq w hw])
      have h2 : ∀ w ∈ I.filter (fun u => orbitPast a b (y u) i = h),
          (if candidateWidth a b (y w) n i ≤ K then p w else 0) = p w := fun w hw =>
        if_pos (by rwa [hcw_eq w hw])
      rw [sum_congr rfl h1, sum_congr rfl h2]
      exact sum_selfInfo_tail_fiber_le a b I p y hp B (fun u _ => he_mem u i) h
    · have h1 : ∀ w ∈ I.filter (fun u => orbitPast a b (y u) i = h),
          (if candidateWidth a b (y w) n i ≤ K
            then p w * (selfInfo a b I p y i w - min (selfInfo a b I p y i w) B) else 0) = 0 :=
        fun w hw => if_neg (by rwa [hcw_eq w hw])
      have h2 : ∀ w ∈ I.filter (fun u => orbitPast a b (y u) i = h),
          (if candidateWidth a b (y w) n i ≤ K then p w else 0) = 0 :=
        fun w hw => if_neg (by rwa [hcw_eq w hw])
      rw [sum_eq_zero h1, sum_eq_zero h2, zero_mul, zero_mul]
  have htail_sum :
      (∑ i ∈ range n, ∑ w ∈ I, if candidateWidth a b (y w) n i ≤ K
          then p w * (selfInfo a b I p y i w - min (selfInfo a b I p y i w) B) else 0) ≤
        2 * ((K : ℝ) + 1) * ((∑ w ∈ I, p w * (eventCount a b (y w) 0 n : ℝ)) + 1) *
          A_card * Real.exp (-B) := by
    calc
      _ ≤ ∑ i ∈ range n,
            (∑ w ∈ I, if candidateWidth a b (y w) n i ≤ K then p w else 0) *
              A_card * Real.exp (-B) := sum_le_sum fun i _ => htail_i i
      _ = (∑ w ∈ I, p w * (((range n).filter (fun i => candidateWidth a b (y w) n i ≤ K)).card : ℝ)) *
            A_card * Real.exp (-B) := by
          rw [← sum_mul, ← sum_mul, sum_comm]
          congr 2
          refine sum_congr rfl fun w _ => ?_
          rw [card_filter, Nat.cast_sum, mul_sum]
          refine sum_congr rfl fun i _ => ?_
          split_ifs <;> simp
      _ ≤ (∑ w ∈ I, p w * (2 * ((K : ℝ) + 1) * ((eventCount a b (y w) 0 n : ℝ) + 1))) *
            A_card * Real.exp (-B) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hA_card.le)
            (Real.exp_pos _).le
          refine sum_le_sum fun w hw => mul_le_mul_of_nonneg_left ?_ (hp w hw)
          exact_mod_cast candidate_card_le hc (y w) n K
      _ = 2 * ((K : ℝ) + 1) * ((∑ w ∈ I, p w * (eventCount a b (y w) 0 n : ℝ)) + 1) *
            A_card * Real.exp (-B) := by
          have hrew : (∑ w ∈ I, p w * (2 * ((K : ℝ) + 1) * ((eventCount a b (y w) 0 n : ℝ) + 1))) =
              2 * ((K : ℝ) + 1) * ((∑ w ∈ I, p w * (eventCount a b (y w) 0 n : ℝ)) + 1) := by
            have h1 : ∀ w ∈ I, p w * (2 * ((K : ℝ) + 1) * ((eventCount a b (y w) 0 n : ℝ) + 1)) =
                2 * ((K : ℝ) + 1) * (p w * (eventCount a b (y w) 0 n : ℝ) + p w) := fun w _ => by ring
            rw [sum_congr rfl h1, ← mul_sum, sum_add_distrib, hp₁]
          rw [hrew]
  -- Bound `E[k] + 1 ≤ C_k * meanDistSqCost`.
  have hk_le : (∑ w ∈ I, p w * (eventCount a b (y w) 0 n : ℝ)) + 1 ≤
      C_k * meanDistSqCost β n I p x := by
    have hpt (w : Ω) (hw : w ∈ I) :
        p w * ((eventCount a b (y w) 0 n : ℝ) + 1) ≤
          C_k * (p w * (distSqSum β n (x w) + 1)) := by
      have hev := eventCount_le_distSqSum_add_one (b := b) ha₀ hα n (x := x w)
      have h1 : (eventCount a b (y w) 0 n : ℝ) + 1 ≤ C_k * (distSqSum β n (x w) + 1) := by
        dsimp [C_k]
        nlinarith [distSqSum_nonneg β n (x w)]
      calc
        p w * ((eventCount a b (y w) 0 n : ℝ) + 1)
          ≤ p w * (C_k * (distSqSum β n (x w) + 1)) := mul_le_mul_of_nonneg_left h1 (hp w hw)
        _ = C_k * (p w * (distSqSum β n (x w) + 1)) := by ring
    have hsum := sum_le_sum hpt
    simp only [mul_add, mul_one, sum_add_distrib, hp₁, ← mul_sum] at hsum
    unfold meanDistSqCost
    simp only [mul_add, mul_one, sum_add_distrib, hp₁]
    linarith
  have hnoncand := hK n α hα I p x hp hp₁
  have hpart1 : (∑ i ∈ range n, ∑ w ∈ I,
      if K < candidateWidth a b (y w) n i then p w * selfInfo a b I p y i w else 0) ≤
      (ε / 2) * meanDistSqCost β n I p x := by
    refine hnoncand.trans ?_
    calc
      ε / (2 * C_k) * ((∑ w ∈ I, p w * (eventCount a b (y w) 0 n : ℝ)) + 1)
        ≤ ε / (2 * C_k) * (C_k * meanDistSqCost β n I p x) :=
          mul_le_mul_of_nonneg_left hk_le (by positivity)
      _ = (ε / 2) * meanDistSqCost β n I p x := by field_simp [hC_k.ne']
  have hpart2 : (∑ i ∈ range n, ∑ w ∈ I, if candidateWidth a b (y w) n i ≤ K
        then p w * (selfInfo a b I p y i w - min (selfInfo a b I p y i w) B) else 0) ≤
      (ε / 2) * meanDistSqCost β n I p x := by
    refine htail_sum.trans ?_
    calc
      2 * ((K : ℝ) + 1) * ((∑ w ∈ I, p w * (eventCount a b (y w) 0 n : ℝ)) + 1) *
          A_card * Real.exp (-B)
        ≤ 2 * ((K : ℝ) + 1) * (C_k * meanDistSqCost β n I p x) *
            A_card * Real.exp (-B) := by
          have hpos : 0 ≤ 2 * ((K : ℝ) + 1) := by positivity
          have h1 := mul_le_mul_of_nonneg_left hk_le hpos
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hA_card.le)
            (Real.exp_pos _).le
      _ = (D * Real.exp (-B)) * meanDistSqCost β n I p x := by dsimp [D]; ring
      _ ≤ (ε / 2) * meanDistSqCost β n I p x :=
          mul_le_mul_of_nonneg_right hB_exp (meanDistSqCost_nonneg β n I p x hp)
  linarith

/-- Equation (39) averaged over the independent uniform rounding parameter `α ∈ [1/3, 2/3]`. -/
theorem truncSelfInfo_loss_le (subspace : External.SchlickeweiSubspaceTheorem)
    {a b : ℕ} (ha : 1 < a) (hab : a < b) (hc : a.Coprime b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (B : ℝ), 0 < B ∧ ∀ (n : ℕ) {Ω : Type*} (I : Finset Ω) (p x : Ω → ℝ),
      (∀ w ∈ I, 0 ≤ p w) → (∑ w ∈ I, p w = 1) →
      let β := (b : ℝ) / a
      alphaAvg (fun α =>
        let y (w : Ω) := rounded β α (x w)
        ∑ i ∈ range n, ∑ w ∈ I,
          p w * (selfInfo a b I p y i w - truncSelfInfo a b n K B I p y i w)) ≤
        ε * meanDistSqCost β n I p x := by
  obtain ⟨K, B, hB, hα_bound⟩ := truncSelfInfo_loss_le_of_alpha subspace ha hab hc hε
  refine ⟨K, B, hB, fun n {Ω} I p x hp hp₁ => ?_⟩
  dsimp only
  let β := (b : ℝ) / a
  -- Express the integrand as a function of `orbitProfile β n I x α` for integrability.
  let lift (prof : I → Fin (n + 1) → ℤ) (w : Ω) (j : ℕ) : ℤ :=
    if hw : w ∈ I then
      if hj : j ≤ n then prof ⟨w, hw⟩ ⟨j, Nat.lt_succ_of_le hj⟩ else 0
    else 0
  let hfun (prof : I → Fin (n + 1) → ℤ) : ℝ :=
    ∑ i ∈ range n, ∑ w ∈ I,
      p w * (selfInfo a b I p (lift prof) i w - truncSelfInfo a b n K B I p (lift prof) i w)
  have heq (α : ℝ) :
      (∑ i ∈ range n, ∑ w ∈ I,
        p w * (selfInfo a b I p (fun w => rounded β α (x w)) i w -
          truncSelfInfo a b n K B I p (fun w => rounded β α (x w)) i w)) =
      hfun (orbitProfile β n I x α) := by
    refine sum_congr rfl fun i hi => sum_congr rfl fun w hw => ?_
    have hin : i < n := mem_range.mp hi
    have horb : ∀ u ∈ I, ∀ j ≤ n, rounded β α (x u) j = lift (orbitProfile β n I x α) u j := by
      intro u hu j hj
      simp [lift, hu, hj, orbitProfile]
    have hsi := selfInfo_eq_of_orbit_eq a b n I p horb hin hw
    have hcw := candidateWidth_eq_of_orbit_eq (a := a) (b := b) (horb w hw) hin.le
    unfold truncSelfInfo
    rw [hsi, hcw]
  have hint : IntegrableOn (fun α =>
      ∑ i ∈ range n, ∑ w ∈ I,
        p w * (selfInfo a b I p (fun w => rounded β α (x w)) i w -
          truncSelfInfo a b n K B I p (fun w => rounded β α (x w)) i w))
      alphaInterval volume := by
    rw [show (fun α => ∑ i ∈ range n, ∑ w ∈ I,
        p w * (selfInfo a b I p (fun w => rounded β α (x w)) i w -
          truncSelfInfo a b n K B I p (fun w => rounded β α (x w)) i w)) =
      (fun α => hfun (orbitProfile β n I x α)) from funext heq]
    exact integrableOn_of_orbitProfile β n I x hfun
  have hint_const : IntegrableOn (fun _ : ℝ => ε * meanDistSqCost β n I p x) alphaInterval volume :=
    integrableOn_const (by rw [volume_alphaInterval]; exact ENNReal.ofReal_ne_top)
  rw [← alphaAvg_const (ε * meanDistSqCost β n I p x)]
  exact alphaAvg_mono hint hint_const (fun α hα => hα_bound n α hα I p x hp hp₁)

end
end RationalSelfSimilarMeasures.RoundedOrbit
