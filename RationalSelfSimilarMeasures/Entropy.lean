import RationalSelfSimilarMeasures.Model
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Logic.Equiv.Fin.Basic

/-! Section 3.1 and Section 5: finite distributions and existence of the rates. -/

open scoped BigOperators ENNReal
open Filter Topology Finset

namespace RationalSelfSimilarMeasures

noncomputable section

private theorem negMulLog_sum_le {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hn : ∀ i ∈ s, 0 ≤ w i) :
    Real.negMulLog (∑ i ∈ s, w i) ≤ ∑ i ∈ s, Real.negMulLog (w i) := by
  let W := ∑ i ∈ s, w i
  change Real.negMulLog W ≤ _
  calc
    Real.negMulLog W = ∑ i ∈ s, -w i * Real.log W := by
      rw [← sum_mul, sum_neg_distrib]
      rfl
    _ ≤ _ := sum_le_sum fun i hi => ?_
  change -w i * Real.log W ≤ -w i * Real.log (w i)
  by_cases hz : w i = 0
  · simp [hz]
  have hw : 0 < w i := lt_of_le_of_ne (hn i hi) (Ne.symm hz)
  have hle : w i ≤ W := single_le_sum hn hi
  exact mul_le_mul_of_nonpos_left (Real.log_le_log hw hle) (neg_nonpos.mpr hw.le)

private theorem entropy_image_le {ι κ : Type*} [DecidableEq κ]
    (s : Finset ι) (f : ι → κ) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∑ x ∈ s.image f, Real.negMulLog (∑ i ∈ s.filter (fun i => f i = x), w i)
      ≤ ∑ i ∈ s, Real.negMulLog (w i) := by
  calc
    _ ≤ ∑ x ∈ s.image f, ∑ i ∈ s.filter (fun i => f i = x), Real.negMulLog (w i) :=
      sum_le_sum fun x _ => negMulLog_sum_le _ _ fun i hi => hw i (mem_filter.mp hi).1
    _ = _ := sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem f hi) _

private theorem sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∑ x ∈ s, (w x) ^ 2 ≤ (∑ x ∈ s, w x) ^ 2 := by
  simp_rw [pow_two]
  calc
    _ ≤ ∑ i ∈ s, (∑ j ∈ s, w j) * w i :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (single_le_sum hw hi) (hw i hi)
    _ = _ := by rw [← mul_sum]

private theorem collision_le_collision_image {ι κ : Type*} [DecidableEq κ]
    (s : Finset ι) (f : ι → κ) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∑ i ∈ s, (w i) ^ 2 ≤
      ∑ x ∈ s.image f, (∑ i ∈ s.filter (fun i => f i = x), w i) ^ 2 := by
  calc
    _ = ∑ x ∈ s.image f, ∑ i ∈ s.filter (fun i => f i = x), (w i) ^ 2 :=
      (sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem f hi) _).symm
    _ ≤ _ :=
      sum_le_sum fun x _ => sum_sq_le_sq_sum _ _ fun i hi => hw i (mem_filter.mp hi).1

private theorem entropy_sum_le_of_card_le {ι : Type*} (I : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ I, 0 ≤ p i) {C : ℕ} (hIC : I.card ≤ C) :
    (∑ i ∈ I, Real.negMulLog (p i)) ≤ Real.negMulLog (∑ i ∈ I, p i) +
      (∑ i ∈ I, p i) * Real.log C := by
  by_cases hI : I.Nonempty
  · let k : ℝ := I.card
    have hk : 0 < k := Nat.cast_pos.mpr (card_pos.mpr hI)
    have hk' : k ≠ 0 := hk.ne'
    let W := ∑ i ∈ I, p i
    have hW : 0 ≤ W := sum_nonneg hp
    have wsum : ∑ _i ∈ I, k⁻¹ = 1 := by
      rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hk']
    have hj := Real.concaveOn_negMulLog.le_map_sum (t := I) (w := fun _ => k⁻¹)
      (p := p) (fun _ _ => inv_nonneg.mpr hk.le) wsum hp
    simp only [smul_eq_mul, ← mul_sum] at hj
    change k⁻¹ * (∑ i ∈ I, Real.negMulLog (p i)) ≤ Real.negMulLog (k⁻¹ * W) at hj
    rw [Real.negMulLog_mul, Real.negMulLog, Real.log_inv] at hj
    have hlog := Real.log_le_log hk (show k ≤ (C : ℝ) from Nat.cast_le.mpr hIC)
    calc
      _ ≤ Real.negMulLog W + W * Real.log k := by
        have hh := mul_le_mul_of_nonneg_left hj hk.le
        rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hk', one_mul] at hh
        have hr : k * (W * (-k⁻¹ * -Real.log k)) + k * (k⁻¹ * W.negMulLog) =
            W.negMulLog + W * Real.log k := by
          field_simp [hk']
          ring
        exact hr ▸ hh
      _ ≤ _ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hlog hW)
  · simp [not_nonempty_iff_eq_empty.mp hI]

private theorem collision_sum_le_of_card_le {ι : Type*} (I : Finset ι) (p : ι → ℝ)
    {C : ℕ} (hIC : I.card ≤ C) :
    (∑ i ∈ I, p i) ^ 2 ≤ (C : ℝ) * ∑ i ∈ I, (p i) ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) p
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hIC) (sum_nonneg fun i _ => sq_nonneg _))

namespace System

variable (S : System)

theorem sum_weights_toReal : ∑ x : S.scores, (S.weights x).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun x _ => S.weights.apply_ne_top x),
    ← tsum_fintype (L := SummationFilter.unconditional _) (fun x : S.scores => S.weights x),
    S.weights.tsum_coe, ENNReal.toReal_one]

theorem wordWeight_nonneg (n : ℕ) (word : Fin n → S.scores) :
    0 ≤ S.wordWeight n word :=
  prod_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem sum_wordWeight (n : ℕ) : ∑ word, S.wordWeight n word = 1 := by
  have hp : Fintype.piFinset (fun _ : Fin n => (univ : Finset S.scores)) = univ := by
    ext
    simp
  unfold wordWeight
  rw [← hp, Finset.sum_prod_piFinset (ι := Fin n) univ
    (fun (_ : Fin n) (x : S.scores) => (S.weights x).toReal)]
  simp only [S.sum_weights_toReal, Finset.prod_const_one]

theorem prefixMass_nonneg (n : ℕ) (x : ℝ) : 0 ≤ S.prefixMass n x :=
  sum_nonneg fun _ _ => S.wordWeight_nonneg _ _

theorem sum_prefixMass (n : ℕ) : ∑ x ∈ S.prefixValues n, S.prefixMass n x = 1 := by
  unfold prefixValues prefixMass
  rw [sum_fiberwise_of_maps_to (fun w hw => mem_image_of_mem (S.prefixSum n) hw)]
  exact S.sum_wordWeight n

theorem prefixMass_le_one {n : ℕ} {x : ℝ} (hx : x ∈ S.prefixValues n) :
    S.prefixMass n x ≤ 1 := by
  rw [← S.sum_prefixMass n]
  exact single_le_sum (fun y _ => S.prefixMass_nonneg n y) hx

/-- Values of positive mass in the finite prefix law. -/
def prefixSupport (n : ℕ) : Finset ℝ :=
  (S.prefixValues n).filter fun x => 0 < S.prefixMass n x

theorem sum_mass_support (n : ℕ) : ∑ x ∈ S.prefixSupport n, S.prefixMass n x = 1 := by
  classical
  unfold prefixSupport
  rw [sum_filter, ← S.sum_prefixMass n]
  refine sum_congr rfl fun x _ => ?_
  by_cases hh : 0 < S.prefixMass n x
  · simp [hh]
  · simp [le_antisymm (le_of_not_gt hh) (S.prefixMass_nonneg n x)]

theorem prefixEntropy_eq_sum_support (n : ℕ) :
    S.prefixEntropy n = ∑ x ∈ S.prefixSupport n, Real.negMulLog (S.prefixMass n x) := by
  classical
  unfold prefixEntropy prefixSupport
  rw [sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases hh : 0 < S.prefixMass n x
  · simp [hh]
  · simp [le_antisymm (le_of_not_gt hh) (S.prefixMass_nonneg n x)]

theorem prefixEntropy_le_log_card_support (n : ℕ) :
    S.prefixEntropy n ≤ Real.log (S.prefixSupport n).card := by
  rw [S.prefixEntropy_eq_sum_support]
  simpa [S.sum_mass_support] using entropy_sum_le_of_card_le (S.prefixSupport n)
    (S.prefixMass n) (fun x _ => S.prefixMass_nonneg n x) (C := (S.prefixSupport n).card) le_rfl

theorem prefixEntropy_nonneg (n : ℕ) : 0 ≤ S.prefixEntropy n :=
  sum_nonneg fun x hx => Real.negMulLog_nonneg (S.prefixMass_nonneg n x)
    (S.prefixMass_le_one hx)

theorem prefixSum_append {n m : ℕ} (u : Fin n → S.scores) (v : Fin m → S.scores) :
    S.prefixSum (n + m) (Fin.append u v) = S.prefixSum n u + S.r ^ n * S.prefixSum m v := by
  simp only [prefixSum, Fin.sum_univ_add, Fin.val_castAdd, Fin.append_left,
    Fin.val_natAdd, Fin.append_right, pow_add, mul_assoc, mul_sum]

theorem wordWeight_append {n m : ℕ} (u : Fin n → S.scores) (v : Fin m → S.scores) :
    S.wordWeight (n + m) (Fin.append u v) = S.wordWeight n u * S.wordWeight m v := by
  simp only [wordWeight, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

/-- Combining two consecutive partial sums into one value. -/
def combine (n : ℕ) (xy : ℝ × ℝ) : ℝ := xy.1 + S.r ^ n * xy.2

theorem prefixValues_add (n m : ℕ) :
    S.prefixValues (n + m) = ((S.prefixValues n) ×ˢ (S.prefixValues m)).image (S.combine n) := by
  ext z
  simp only [prefixValues, mem_image, mem_univ, true_and, mem_product, Prod.exists]
  constructor
  · rintro ⟨word, rfl⟩
    obtain ⟨⟨u, v⟩, rfl⟩ := (Fin.appendEquiv n m).surjective word
    exact ⟨_, _, ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩, (S.prefixSum_append u v).symm⟩
  · rintro ⟨x, y, ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩, rfl⟩
    exact ⟨Fin.append u v, S.prefixSum_append u v⟩

theorem prefixMass_add (n m : ℕ) (z : ℝ) :
    S.prefixMass (n + m) z =
      ∑ xy ∈ ((S.prefixValues n) ×ˢ (S.prefixValues m)).filter (fun xy => S.combine n xy = z),
        S.prefixMass n xy.1 * S.prefixMass m xy.2 := by
  classical
  simp only [sum_filter, prefixMass]
  rw [← (Fin.appendEquiv n m).sum_comp
    (fun word => if S.prefixSum (n + m) word = z then S.wordWeight (n + m) word else 0)]
  change (∑ uv : (Fin n → S.scores) × (Fin m → S.scores),
    if S.prefixSum (n + m) (Fin.append uv.1 uv.2) = z
    then S.wordWeight (n + m) (Fin.append uv.1 uv.2) else 0) = _
  simp only [prefixSum_append, wordWeight_append]
  let f := fun uv : (Fin n → S.scores) × (Fin m → S.scores) =>
    (S.prefixSum n uv.1, S.prefixSum m uv.2)
  have hf : ∀ uv ∈ (univ : Finset ((Fin n → S.scores) × (Fin m → S.scores))),
      f uv ∈ S.prefixValues n ×ˢ S.prefixValues m :=
    fun uv _ => mem_product.mpr ⟨mem_image_of_mem _ (mem_univ uv.1),
      mem_image_of_mem _ (mem_univ uv.2)⟩
  rw [← sum_fiberwise_of_maps_to hf]
  refine sum_congr rfl fun xy _ => ?_
  have hfilter :
      univ.filter (fun uv => f uv = xy) =
        (univ.filter (fun u => S.prefixSum n u = xy.1)) ×ˢ
          (univ.filter (fun v => S.prefixSum m v = xy.2)) := by
    ext uv
    simp [f, Prod.ext_iff]
  rw [hfilter]
  have hchange (uv) (huv : uv ∈
      (univ.filter (fun u => S.prefixSum n u = xy.1)) ×ˢ
        (univ.filter (fun v => S.prefixSum m v = xy.2))) :
      (if S.prefixSum n uv.1 + S.r ^ n * S.prefixSum m uv.2 = z
        then S.wordWeight n uv.1 * S.wordWeight m uv.2 else 0) =
      if S.combine n xy = z then S.wordWeight n uv.1 * S.wordWeight m uv.2 else 0 := by
    obtain ⟨hu, hv⟩ := mem_product.mp huv
    have hu' := (mem_filter.mp hu).2
    have hv' := (mem_filter.mp hv).2
    by_cases he : S.combine n xy = z <;> simp [hu', hv', combine] at he ⊢ <;> simp [he]
  rw [sum_congr rfl hchange]
  split_ifs
  · simpa only [← sum_filter] using
      (show ∑ uv ∈ (univ.filter (fun u => S.prefixSum n u = xy.1)) ×ˢ
          (univ.filter (fun v => S.prefixSum m v = xy.2)),
          S.wordWeight n uv.1 * S.wordWeight m uv.2 =
        (∑ u with S.prefixSum n u = xy.1, S.wordWeight n u) *
          ∑ v with S.prefixSum m v = xy.2, S.wordWeight m v by
        rw [sum_product, sum_mul_sum])
  · simp

/-- Shannon entropy of the partial sums is subadditive, including exact overlaps. -/
theorem prefixEntropy_subadditive : Subadditive S.prefixEntropy := by
  classical
  intro n m
  unfold prefixEntropy
  rw [S.prefixValues_add n m]
  simp_rw [S.prefixMass_add n m]
  refine (entropy_image_le _ (S.combine n) _ (fun xy _ => mul_nonneg
    (S.prefixMass_nonneg n xy.1) (S.prefixMass_nonneg m xy.2))).trans ?_
  rw [sum_product]
  have he (x : ℝ) :
      ∑ y ∈ S.prefixValues m, Real.negMulLog (S.prefixMass n x * S.prefixMass m y) =
        Real.negMulLog (S.prefixMass n x) + S.prefixMass n x * S.prefixEntropy m := by
    simp only [Real.negMulLog_mul, sum_add_distrib, ← sum_mul, ← mul_sum,
      S.sum_prefixMass, one_mul, prefixEntropy]
  simp_rw [he, sum_add_distrib]
  rw [← sum_mul, S.sum_prefixMass, one_mul]
  rfl

/-- A bound on the number of prefix *value* pairs giving the same concatenated
value. The individual words have already been grouped by their value. -/
def BoundedConcatenationFibers (C : ℕ) : Prop :=
  ∀ (n m : ℕ) (z : ℝ),
    (((S.prefixValues n) ×ˢ (S.prefixValues m)).filter (fun xy => S.combine n xy = z)).card ≤ C

/-- The reverse Shannon inequality in §3.1, given the concatenation fiber bound. -/
theorem prefixEntropy_add_lower {C : ℕ}
    (hf : S.BoundedConcatenationFibers C) (n m : ℕ) :
    S.prefixEntropy n + S.prefixEntropy m - Real.log C ≤ S.prefixEntropy (n + m) := by
  classical
  let I := (S.prefixValues n) ×ˢ (S.prefixValues m)
  let w (xy : ℝ × ℝ) := S.prefixMass n xy.1 * S.prefixMass m xy.2
  have hw (xy) : 0 ≤ w xy := mul_nonneg (S.prefixMass_nonneg n xy.1) (S.prefixMass_nonneg m xy.2)
  have hI : ∑ xy ∈ I, Real.negMulLog (w xy) = S.prefixEntropy n + S.prefixEntropy m := by
    simp only [I, w, sum_product, Real.negMulLog_mul, sum_add_distrib, ← sum_mul, ← mul_sum,
      S.sum_prefixMass, one_mul]
    rfl
  have hmass (x) : ∑ xy ∈ I.filter (fun xy => S.combine n xy = x), w xy =
      S.prefixMass (n + m) x := (S.prefixMass_add n m x).symm
  have hsum := sum_le_sum (s := S.prefixValues (n + m)) (fun x _ =>
    entropy_sum_le_of_card_le (I.filter (fun xy => S.combine n xy = x)) w
      (fun xy _ => hw xy) (hf n m x))
  simp only [hmass, sum_add_distrib, ← sum_mul, S.sum_prefixMass, one_mul] at hsum
  have himage (xy) (hxy : xy ∈ I) : S.combine n xy ∈ S.prefixValues (n + m) := by
    rw [S.prefixValues_add]
    exact mem_image_of_mem _ hxy
  rw [sum_fiberwise_of_maps_to himage, hI] at hsum
  exact sub_le_iff_le_add.mpr hsum

/-- The reverse collision inequality in §5, given the same fiber bound. -/
theorem collisionProbability_add_upper {C : ℕ} (hf : S.BoundedConcatenationFibers C) (n m : ℕ) :
    S.collisionProbability (n + m) ≤ C * (S.collisionProbability n * S.collisionProbability m) := by
  classical
  let I := (S.prefixValues n) ×ˢ (S.prefixValues m)
  let w (xy : ℝ × ℝ) := S.prefixMass n xy.1 * S.prefixMass m xy.2
  have himage (xy) (hxy : xy ∈ I) : S.combine n xy ∈ S.prefixValues (n + m) := by
    rw [S.prefixValues_add]
    exact mem_image_of_mem _ hxy
  have hsum := sum_le_sum (s := S.prefixValues (n + m)) (fun x _ =>
    collision_sum_le_of_card_le (I.filter (fun xy => S.combine n xy = x)) w (hf n m x))
  simp only [show ∀ x, (∑ xy ∈ I.filter (fun xy => S.combine n xy = x), w xy) =
    S.prefixMass (n + m) x from fun x => (S.prefixMass_add n m x).symm, ← mul_sum] at hsum
  rw [sum_fiberwise_of_maps_to himage] at hsum
  simpa only [collisionProbability, I, w, sum_product, mul_pow, ← mul_sum, ← sum_mul] using hsum

/-- The infimum in the definition of `h` is the limit of `H(S_n)/n`. -/
theorem tendsto_prefixEntropy_div :
    Tendsto (fun n : ℕ => S.prefixEntropy n / n) atTop (𝓝 S.h) := by
  have hbounded : BddBelow (Set.range fun n : ℕ => S.prefixEntropy n / n) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (S.prefixEntropy_nonneg n) (Nat.cast_nonneg n)⟩
  simpa [h, Subadditive.lim] using S.prefixEntropy_subadditive.tendsto_lim hbounded

theorem collisionProbability_pos (n : ℕ) : 0 < S.collisionProbability n := by
  have he : ∃ x ∈ S.prefixValues n, S.prefixMass n x ≠ 0 := by
    by_contra! hz
    have h0 := sum_eq_zero hz
    rw [S.sum_prefixMass] at h0
    exact one_ne_zero h0
  obtain ⟨x, hx, hne⟩ := he
  exact (sq_pos_of_ne_zero hne).trans_le (single_le_sum (fun y _ => sq_nonneg _) hx)

theorem collisionProbability_le_one (n : ℕ) : S.collisionProbability n ≤ 1 := by
  rw [← S.sum_prefixMass n]
  exact sum_le_sum fun x hx => by
    rw [pow_two]
    exact mul_le_of_le_one_right (S.prefixMass_nonneg n x) (S.prefixMass_le_one hx)

theorem collisionProbability_mul_le (n m : ℕ) :
    S.collisionProbability n * S.collisionProbability m ≤ S.collisionProbability (n + m) := by
  classical
  unfold collisionProbability
  rw [S.prefixValues_add n m]
  simp_rw [S.prefixMass_add n m]
  have hc := collision_le_collision_image ((S.prefixValues n) ×ˢ (S.prefixValues m))
    (S.combine n) (fun xy => S.prefixMass n xy.1 * S.prefixMass m xy.2)
    (fun xy _ => mul_nonneg (S.prefixMass_nonneg n xy.1) (S.prefixMass_nonneg m xy.2))
  simpa [sum_product, mul_pow, ← mul_sum, ← sum_mul] using hc

/-- The infimum in the definition of `h₂` is the limit of `-log Q_n / n`. -/
theorem tendsto_collisionEntropy_div :
    Tendsto (fun n : ℕ => -Real.log (S.collisionProbability n) / n) atTop (𝓝 S.h₂) := by
  have hsub : Subadditive (fun n => -Real.log (S.collisionProbability n)) := by
    intro n m
    have hc := Real.log_le_log
      (mul_pos (S.collisionProbability_pos n) (S.collisionProbability_pos m))
      (S.collisionProbability_mul_le n m)
    rw [Real.log_mul (S.collisionProbability_pos n).ne'
      (S.collisionProbability_pos m).ne'] at hc
    linarith
  have hbounded : BddBelow (Set.range fun n : ℕ => -Real.log (S.collisionProbability n) / n) :=
    ⟨0, by
      rintro _ ⟨n, rfl⟩
      exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos
        (S.collisionProbability_pos n).le (S.collisionProbability_le_one n))) (Nat.cast_nonneg n)⟩
  simpa [h₂, Subadditive.lim] using hsub.tendsto_lim hbounded

/-- For every finite prefix the order-two entropy is at most the Shannon entropy. -/
theorem collisionEntropy_le_prefixEntropy (n : ℕ) :
    -Real.log (S.collisionProbability n) ≤ S.prefixEntropy n := by
  let Q := S.collisionProbability n
  have hQ : 0 < Q := S.collisionProbability_pos n
  have hx (x : ℝ) (hx : x ∈ S.prefixValues n) :
      S.prefixMass n x * (Real.log (S.prefixMass n x) - Real.log Q) ≤
        (S.prefixMass n x) ^ 2 / Q - S.prefixMass n x := by
    obtain hp | hp := (S.prefixMass_nonneg n x).eq_or_lt
    · simp [← hp]
    · have hh := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos hp hQ)) hp.le
      rw [Real.log_div hp.ne' hQ.ne'] at hh
      calc
        _ ≤ _ := hh
        _ = _ := by rw [mul_sub, mul_one, ← mul_div_assoc, pow_two]
  have hsum := sum_le_sum (s := S.prefixValues n) hx
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at hsum
  have hsumQ : (∑ x ∈ S.prefixValues n, S.prefixMass n x ^ 2 / Q) = 1 := by
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ hQ.ne'
  rw [hsumQ, sum_prefixMass, one_mul, sub_self, sub_nonpos] at hsum
  simp only [prefixEntropy, Real.negMulLog, neg_mul, sum_neg_distrib]
  exact neg_le_neg hsum

/-- The collision entropy rate bounds the Shannon entropy rate from below. -/
theorem h₂_le_h : S.h₂ ≤ S.h := by
  refine le_of_tendsto_of_tendsto' S.tendsto_collisionEntropy_div
    S.tendsto_prefixEntropy_div fun n => ?_
  exact div_le_div_of_nonneg_right (S.collisionEntropy_le_prefixEntropy n) (Nat.cast_nonneg n)

theorem chi_eq_neg_log_r : S.chi = -Real.log S.r := by
  have ha : (S.a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt S.one_lt_a).ne'
  have hb : (S.b : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt S.a_lt_b).ne'
  simp only [chi, r, Real.log_div ha hb, Real.log_div hb ha]
  ring

/-- The strict rate comparison in §8.1 eventually absorbs any fixed gap length. -/
theorem eventually_collisionProbability_lt_r_pow_add (hh : S.chi < S.h₂) (g : ℕ) :
    ∀ᶠ n in atTop, S.collisionProbability n < S.r ^ (n + g) := by
  let ε := (S.h₂ - S.chi) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hε' : S.chi + ε < S.h₂ := by dsimp [ε]; linarith
  have he := S.tendsto_collisionEntropy_div.eventually (lt_mem_nhds hε')
  obtain ⟨M, hM⟩ := exists_nat_gt (S.chi * g / ε)
  have hM' : S.chi * g < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM
  filter_upwards [he, eventually_ge_atTop (max M 1)] with n hn hnM
  have hnpos : 0 < (n : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right M 1).trans hnM))
  have hmul : (S.chi + ε) * n < -Real.log (S.collisionProbability n) :=
    (lt_div_iff₀ hnpos).mp hn
  have hext : S.chi * g < (n : ℝ) * ε :=
    hM'.trans_le (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((le_max_left M 1).trans hnM)) hε.le)
  apply (Real.log_lt_log_iff (S.collisionProbability_pos n) (pow_pos S.r_pos _)).mp
  have hlog : Real.log S.r = -S.chi := by rw [S.chi_eq_neg_log_r, neg_neg]
  rw [Real.log_pow, hlog, Nat.cast_add]
  linarith

end System
end
end RationalSelfSimilarMeasures
