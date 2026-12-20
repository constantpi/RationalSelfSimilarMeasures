import RationalSelfSimilarMeasures.DifferenceMask
import RationalSelfSimilarMeasures.CollisionMaskMass
import RationalSelfSimilarMeasures.Arithmetic
import RationalSelfSimilarMeasures.ExternalResults

/-! Section 8.1: aggregated difference blocks, equation (21), exponential
separation of the thinned block system, and Shmerkin's small-ball estimate (22). -/

open scoped BigOperators ENNReal
open Finset Filter Topology

namespace RationalSelfSimilarMeasures

private theorem blockSum_ofFn (r : ℚ) {n : ℕ} (f : Fin n → ℚ) :
    blockSum r (List.ofFn f) = ∑ j : Fin n, r ^ j.val * f j := by
  induction n with
  | zero => simp [blockSum]
  | succ n ih =>
    rw [List.ofFn_succ, blockSum, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ', mul_sum, mul_assoc]

namespace System

noncomputable section

variable (S : System)

/-- Rational contraction ratio `a / b`. -/
def rQ : ℚ := (S.a : ℚ) / S.b

theorem rQ_cast : (S.rQ : ℝ) = S.r := by
  unfold rQ r
  push_cast
  rfl

theorem rQ_pos : 0 < S.rQ := by
  have ha : 0 < S.a := zero_lt_one.trans S.one_lt_a
  have hb : 0 < S.b := ha.trans S.a_lt_b
  exact div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)

theorem rQ_lt_one : S.rQ < 1 := by
  have hb : 0 < S.b := (zero_lt_one.trans S.one_lt_a).trans S.a_lt_b
  exact (div_lt_one (Nat.cast_pos.mpr hb)).mpr (Nat.cast_lt.mpr S.a_lt_b)

/-- Length-`ℓ` block sum of normalized difference digits. -/
def diffBlockSum (ℓ : ℕ) (w : Fin ℓ → S.diffAlphabet) : ℚ :=
  ∑ j : Fin ℓ, S.rQ ^ j.val * (w j : ℚ)

/-- Finite set of aggregated length-`ℓ` block values. -/
def diffBlockAlphabet (ℓ : ℕ) : Finset ℚ :=
  univ.image (S.diffBlockSum ℓ)

/-- Product weight of a length-`ℓ` difference word under `maskedDiffMass δ`. -/
def diffBlockWordWeight (δ : ℝ) (ℓ : ℕ) (w : Fin ℓ → S.diffAlphabet) : ℝ :=
  ∏ j : Fin ℓ, S.maskedDiffMass δ (w j).1

/-- Aggregated point mass of a block value `v` under parameter `δ`. -/
def diffBlockMass (δ : ℝ) (ℓ : ℕ) (v : ℚ) : ℝ :=
  ∑ w ∈ univ.filter (fun w : Fin ℓ → S.diffAlphabet => S.diffBlockSum ℓ w = v),
    S.diffBlockWordWeight δ ℓ w

theorem diffBlockWordWeight_nonneg {δ : ℝ} (hδ : δ ∈ Set.Icc 0 1) (ℓ : ℕ)
    (w : Fin ℓ → S.diffAlphabet) : 0 ≤ S.diffBlockWordWeight δ ℓ w :=
  prod_nonneg fun j _ => S.maskedDiffMass_nonneg hδ (w j).1

theorem diffBlockMass_nonneg {δ : ℝ} (hδ : δ ∈ Set.Icc 0 1) (ℓ : ℕ) (v : ℚ) :
    0 ≤ S.diffBlockMass δ ℓ v :=
  sum_nonneg fun w _ => S.diffBlockWordWeight_nonneg hδ ℓ w

theorem sum_diffBlockWordWeight (δ : ℝ) (ℓ : ℕ) :
    ∑ w : Fin ℓ → S.diffAlphabet, S.diffBlockWordWeight δ ℓ w = 1 := by
  have hp : Fintype.piFinset (fun _ : Fin ℓ => (univ : Finset S.diffAlphabet)) = univ := by
    ext; simp
  unfold diffBlockWordWeight
  rw [← hp, Finset.sum_prod_piFinset (ι := Fin ℓ) univ
    (fun (_ : Fin ℓ) (x : S.diffAlphabet) => S.maskedDiffMass δ x.1)]
  have h1 : ∑ x : S.diffAlphabet, S.maskedDiffMass δ x.1 = 1 := by
    rw [Finset.sum_coe_sort S.diffAlphabet (S.maskedDiffMass δ)]
    exact S.sum_maskedDiffMass δ
  simp_rw [h1]
  simp

theorem sum_diffBlockMass (δ : ℝ) (ℓ : ℕ) :
    ∑ v ∈ S.diffBlockAlphabet ℓ, S.diffBlockMass δ ℓ v = 1 := by
  classical
  unfold diffBlockAlphabet diffBlockMass
  rw [sum_fiberwise_of_maps_to (fun w hw => mem_image_of_mem (S.diffBlockSum ℓ) hw)]
  exact S.sum_diffBlockWordWeight δ ℓ

theorem continuous_diffBlockMass (ℓ : ℕ) (v : ℚ) :
    Continuous (fun δ : ℝ => S.diffBlockMass δ ℓ v) := by
  unfold diffBlockMass diffBlockWordWeight maskedDiffMass
  refine continuous_finsetSum _ fun w _ => continuous_finsetProd _ fun j _ => ?_
  split_ifs <;> fun_prop

/-- The aggregated block distribution as a `PMF` on `S.diffBlockAlphabet ℓ`. -/
def diffBlockPMF (δ : ℝ) (hδ : δ ∈ Set.Icc 0 1) (ℓ : ℕ) : PMF (S.diffBlockAlphabet ℓ) :=
  PMF.ofFintype (fun v : S.diffBlockAlphabet ℓ => ENNReal.ofReal (S.diffBlockMass δ ℓ v.1)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => S.diffBlockMass_nonneg hδ ℓ v.1)]
    have hsum : ∑ v : S.diffBlockAlphabet ℓ, S.diffBlockMass δ ℓ v.1 = 1 := by
      rw [Finset.sum_coe_sort (S.diffBlockAlphabet ℓ) (S.diffBlockMass δ ℓ)]
      exact S.sum_diffBlockMass δ ℓ
    rw [hsum, ENNReal.ofReal_one])

theorem diffBlockPMF_toReal {δ : ℝ} (hδ : δ ∈ Set.Icc 0 1) (ℓ : ℕ)
    (v : S.diffBlockAlphabet ℓ) :
    (S.diffBlockPMF δ hδ ℓ v).toReal = S.diffBlockMass δ ℓ v.1 := by
  unfold diffBlockPMF
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (S.diffBlockMass_nonneg hδ ℓ v.1)]

/-- At `δ = 0`, the aggregated block mass equals the unregularized difference mass
evaluated at the rescaled value `v / diffScale`. -/
theorem diffBlockMass_zero (hh : S.chi < S.h₂) (ℓ : ℕ) (v : ℚ) :
    S.diffBlockMass 0 ℓ v = S.prefixDifferenceMass ℓ ((v : ℝ) / (S.diffScale : ℝ)) := by
  classical
  have hscale_pos : (0 : ℝ) < (S.diffScale : ℝ) := Rat.cast_pos.mpr (S.diffScale_pos hh)
  let posPairs : Finset (S.scores × S.scores) := S.positiveScores ×ˢ S.positiveScores
  let posWords : Finset (Fin ℓ → S.scores × S.scores) :=
    Fintype.piFinset (fun _ : Fin ℓ => posPairs)
  -- Step 1: Expand `diffBlockWordWeight 0 ℓ w` as a sum over pairs of positive-weight words.
  have hword_expand (w : Fin ℓ → S.diffAlphabet) :
      S.diffBlockWordWeight 0 ℓ w =
        ∑ ps ∈ posWords.filter
            (fun ps => ∀ j : Fin ℓ, (S.normDiffInt (ps j).1 (ps j).2 : ℚ) = (w j).1),
          ∏ j : Fin ℓ, (S.weights (ps j).1).toReal * (S.weights (ps j).2).toReal := by
    have h0 (x : ℚ) : S.maskedDiffMass 0 x = S.rawDiffMass x := by
      unfold maskedDiffMass
      simp
    unfold diffBlockWordWeight
    simp_rw [h0, rawDiffMass, sum_filter]
    rw [← Finset.sum_prod_piFinset (ι := Fin ℓ) posPairs
      (fun (j : Fin ℓ) (p : S.scores × S.scores) =>
        if (S.normDiffInt p.1 p.2 : ℚ) = (w j).1
        then (S.weights p.1).toReal * (S.weights p.2).toReal else 0)]
    refine sum_congr rfl fun ps _ => ?_
    by_cases hmatch : ∀ j : Fin ℓ, (S.normDiffInt (ps j).1 (ps j).2 : ℚ) = (w j).1
    · rw [if_pos hmatch]
      exact prod_congr rfl fun j _ => if_pos (hmatch j)
    · rw [if_neg hmatch]
      push Not at hmatch
      obtain ⟨j, hj⟩ := hmatch
      exact prod_eq_zero (mem_univ j) (if_neg hj)
  -- Step 2: Collapse the sum over `w` with `diffBlockSum ℓ w = v`.
  let f (ps : Fin ℓ → S.scores × S.scores) : Fin ℓ → S.diffAlphabet :=
    fun j => if h : (S.normDiffInt (ps j).1 (ps j).2 : ℚ) ∈ S.diffAlphabet
      then ⟨(S.normDiffInt (ps j).1 (ps j).2 : ℚ), h⟩
      else ⟨0, S.zero_mem_diffAlphabet⟩
  have hf_val (ps) (hps : ps ∈ posWords) (j : Fin ℓ) :
      (f ps j : ℚ) = (S.normDiffInt (ps j).1 (ps j).2 : ℚ) := by
    have hmem : (S.normDiffInt (ps j).1 (ps j).2 : ℚ) ∈ S.diffAlphabet :=
      mem_insert_of_mem (mem_image.mpr ⟨ps j, Fintype.mem_piFinset.mp hps j, rfl⟩)
    simp [f, hmem]
  let S_pos := posWords.filter (fun ps =>
    (∑ j : Fin ℓ, S.rQ ^ j.val * (S.normDiffInt (ps j).1 (ps j).2 : ℚ)) = v)
  have hsum_pos : S.diffBlockMass 0 ℓ v =
      ∑ ps ∈ S_pos, ∏ j : Fin ℓ, (S.weights (ps j).1).toReal * (S.weights (ps j).2).toReal := by
    unfold diffBlockMass
    simp_rw [hword_expand]
    have hcongr : ∀ w ∈ univ.filter (fun w : Fin ℓ → S.diffAlphabet => S.diffBlockSum ℓ w = v),
        (∑ ps ∈ posWords.filter
            (fun ps => ∀ j : Fin ℓ, (S.normDiffInt (ps j).1 (ps j).2 : ℚ) = (w j).1),
          ∏ j : Fin ℓ, (S.weights (ps j).1).toReal * (S.weights (ps j).2).toReal) =
        ∑ ps ∈ S_pos.filter (fun ps => f ps = w),
          ∏ j : Fin ℓ, (S.weights (ps j).1).toReal * (S.weights (ps j).2).toReal := by
      intro w hw
      have hwv : S.diffBlockSum ℓ w = v := (mem_filter.mp hw).2
      refine sum_congr ?_ (fun _ _ => rfl)
      ext ps
      simp only [mem_filter, S_pos]
      constructor
      · rintro ⟨hps, hmatch⟩
        have hf_eq : f ps = w := by
          funext j
          apply Subtype.ext
          rw [hf_val ps hps j, hmatch j]
        have hsum_eq : (∑ j : Fin ℓ, S.rQ ^ j.val * (S.normDiffInt (ps j).1 (ps j).2 : ℚ)) = v := by
          rw [← hwv, diffBlockSum]
          exact sum_congr rfl fun j _ => by rw [hmatch j]
        exact ⟨⟨hps, hsum_eq⟩, hf_eq⟩
      · rintro ⟨⟨hps, _⟩, rfl⟩
        exact ⟨hps, fun j => (hf_val ps hps j).symm⟩
    rw [sum_congr rfl hcongr]
    refine sum_fiberwise_of_maps_to (s := S_pos)
      (t := univ.filter (fun w : Fin ℓ → S.diffAlphabet => S.diffBlockSum ℓ w = v))
      (g := f) (fun ps hps => ?_) _
    obtain ⟨hps_mem, hps_sum⟩ := mem_filter.mp hps
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    unfold diffBlockSum
    rw [← hps_sum]
    exact sum_congr rfl fun j _ => by rw [hf_val ps hps_mem j]
  -- Step 3: Rewrite the sum over `S_pos` as a sum over all word pairs `(u, u')`.
  let t : ℝ := (v : ℝ) / (S.diffScale : ℝ)
  have hcond_iff (ps) (hps : ps ∈ posWords) :
      ((∑ j : Fin ℓ, S.rQ ^ j.val * (S.normDiffInt (ps j).1 (ps j).2 : ℚ)) = v) ↔
        S.prefixSum ℓ (fun j => (ps j).1) - S.prefixSum ℓ (fun j => (ps j).2) = t := by
    have hcast :
        (((∑ j : Fin ℓ, S.rQ ^ j.val * (S.normDiffInt (ps j).1 (ps j).2 : ℚ) : ℚ) : ℝ)) =
        (S.diffScale : ℝ) *
          (S.prefixSum ℓ (fun j => (ps j).1) - S.prefixSum ℓ (fun j => (ps j).2)) := by
      unfold prefixSum
      rw [← sum_sub_distrib, mul_sum, Rat.cast_sum]
      refine sum_congr rfl fun j _ => ?_
      have hpj := mem_product.mp (Fintype.mem_piFinset.mp hps j)
      have hq := congrArg (fun q : ℚ => (q : ℝ)) (S.normDiffInt_eq hh hpj.1 hpj.2)
      rw [Rat.cast_mul, Rat.cast_pow, S.rQ_cast]
      push_cast at hq ⊢
      rw [hq]
      ring
    constructor
    · intro h
      have hR := congrArg (fun q : ℚ => (q : ℝ)) h
      rw [hcast] at hR
      dsimp [t]
      rw [eq_div_iff hscale_pos.ne', mul_comm]
      exact hR
    · intro h
      apply Rat.cast_injective (α := ℝ)
      rw [hcast, h]
      dsimp [t]
      exact mul_div_cancel₀ _ hscale_pos.ne'
  have hsum_all :
      S.diffBlockMass 0 ℓ v =
        ∑ ps : Fin ℓ → S.scores × S.scores,
          if S.prefixSum ℓ (fun j => (ps j).1) - S.prefixSum ℓ (fun j => (ps j).2) = t
          then ∏ j : Fin ℓ, (S.weights (ps j).1).toReal * (S.weights (ps j).2).toReal
          else 0 := by
    rw [hsum_pos, show S_pos = univ.filter (fun ps => ps ∈ posWords ∧
        (∑ j : Fin ℓ, S.rQ ^ j.val * (S.normDiffInt (ps j).1 (ps j).2 : ℚ)) = v) by
      ext ps; simp [S_pos], sum_filter]
    refine sum_congr rfl fun ps _ => ?_
    by_cases hps : ps ∈ posWords
    · simp only [hps, true_and, hcond_iff ps hps]
    · simp only [hps, false_and, ↓reduceIte]
      split_ifs
      · symm
        rw [Fintype.mem_piFinset] at hps
        push Not at hps
        obtain ⟨j, hj⟩ := hps
        apply prod_eq_zero (mem_univ j)
        simp only [posPairs, mem_product, positiveScores, mem_filter, mem_univ, true_and] at hj
        by_cases h1 : 0 < (S.weights (ps j).1).toReal
        · have h2 : ¬ 0 < (S.weights (ps j).2).toReal := fun h2 => hj ⟨h1, h2⟩
          have hz : (S.weights (ps j).2).toReal = 0 :=
            le_antisymm (le_of_not_gt h2) ENNReal.toReal_nonneg
          rw [hz, mul_zero]
        · have hz : (S.weights (ps j).1).toReal = 0 :=
            le_antisymm (le_of_not_gt h1) ENNReal.toReal_nonneg
          rw [hz, zero_mul]
      · rfl
  -- Step 4: Split into two words `(u, u')` and aggregate by `prefixSum`.
  rw [hsum_all]
  let e : ((Fin ℓ → S.scores) × (Fin ℓ → S.scores)) ≃ (Fin ℓ → S.scores × S.scores) :=
    { toFun := fun uu j => (uu.1 j, uu.2 j)
      invFun := fun ps => (fun j => (ps j).1, fun j => (ps j).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e]
  change ∑ uu : (Fin ℓ → S.scores) × (Fin ℓ → S.scores),
      (if S.prefixSum ℓ uu.1 - S.prefixSum ℓ uu.2 = t
       then ∏ j : Fin ℓ, (S.weights (uu.1 j)).toReal * (S.weights (uu.2 j)).toReal
       else 0) = S.prefixDifferenceMass ℓ t
  simp_rw [prod_mul_distrib]
  change ∑ uu : (Fin ℓ → S.scores) × (Fin ℓ → S.scores),
      (if S.prefixSum ℓ uu.1 - S.prefixSum ℓ uu.2 = t
       then S.wordWeight ℓ uu.1 * S.wordWeight ℓ uu.2
       else 0) = S.prefixDifferenceMass ℓ t
  rw [Fintype.sum_prod_type]
  have hinner (u : Fin ℓ → S.scores) :
      (∑ u' : Fin ℓ → S.scores,
        if S.prefixSum ℓ u - S.prefixSum ℓ u' = t
        then S.wordWeight ℓ u * S.wordWeight ℓ u' else 0) =
      S.wordWeight ℓ u * S.prefixMass ℓ (S.prefixSum ℓ u - t) := by
    unfold prefixMass
    rw [sum_filter, mul_sum]
    refine sum_congr rfl fun u' _ => ?_
    have hiff : (S.prefixSum ℓ u - S.prefixSum ℓ u' = t) ↔
        (S.prefixSum ℓ u' = S.prefixSum ℓ u - t) := by
      constructor <;> intro h <;> linarith
    simp [hiff]
  simp_rw [hinner]
  rw [← sum_fiberwise_of_maps_to (t := S.prefixValues ℓ) (g := S.prefixSum ℓ)
    (fun u hu => mem_image_of_mem _ hu)]
  unfold prefixDifferenceMass
  refine sum_congr rfl fun x _ => ?_
  have hrew : ∀ u ∈ univ.filter (fun u : Fin ℓ → S.scores => S.prefixSum ℓ u = x),
      S.wordWeight ℓ u * S.prefixMass ℓ (S.prefixSum ℓ u - t) =
      S.wordWeight ℓ u * S.prefixMass ℓ (x - t) := fun u hu => by
    rw [(mem_filter.mp hu).2]
  rw [sum_congr rfl hrew, ← sum_mul]
  rfl

/-- At `δ = 0`, every block atom mass is at most `Q_ℓ`. -/
theorem diffBlockMass_zero_le_collisionProbability (hh : S.chi < S.h₂) (ℓ : ℕ) (v : ℚ) :
    S.diffBlockMass 0 ℓ v ≤ S.collisionProbability ℓ := by
  rw [S.diffBlockMass_zero hh ℓ v]
  exact S.prefixDifferenceMass_le_collisionProbability ℓ _

/-- Uniform bound on `|d|` for `d ∈ S.diffAlphabet`. -/
def diffAlphabetBound : ℚ := ∑ d ∈ S.diffAlphabet, |d|

theorem diffAlphabetBound_nonneg : 0 ≤ S.diffAlphabetBound :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem abs_le_diffAlphabetBound {d : ℚ} (hd : d ∈ S.diffAlphabet) :
    |d| ≤ S.diffAlphabetBound :=
  single_le_sum (fun _ _ => abs_nonneg _) hd

/-- Rational diameter constant `2 * M / (1 - r)` for the normalized difference blocks. -/
def diffBlockDiameter : ℚ := 2 * S.diffAlphabetBound / (1 - S.rQ)

theorem diffBlockDiameter_nonneg : 0 ≤ S.diffBlockDiameter :=
  div_nonneg (mul_nonneg (by norm_num) S.diffAlphabetBound_nonneg)
    (sub_nonneg.mpr S.rQ_lt_one.le)

theorem diffBlockAlphabet_den (ℓ : ℕ) {x : ℚ} (hx : x ∈ S.diffBlockAlphabet ℓ) :
    ∃ z : ℤ, x = (z : ℚ) / (S.b : ℚ) ^ (ℓ - 1) := by
  obtain ⟨w, _, rfl⟩ := mem_image.mp hx
  choose d hd using fun j : Fin ℓ => S.diffAlphabet_isInt (w j).2
  have hb : S.b ≠ 0 := ((zero_lt_one.trans S.one_lt_a).trans S.a_lt_b).ne'
  obtain ⟨z, hz⟩ := exists_prefix_numerator (a := S.a) hb d
  refine ⟨z, ?_⟩
  rw [← hz, diffBlockSum, rQ]
  refine sum_congr rfl fun j _ => ?_
  rw [hd j]

theorem diffBlockAlphabet_diameter (ℓ g : ℕ) {x y : ℚ}
    (hx : x ∈ S.diffBlockAlphabet ℓ) (hy : y ∈ S.diffBlockAlphabet ℓ) :
    |x - y| ≤ (1 - S.rQ ^ (ℓ + g)) * S.diffBlockDiameter := by
  obtain ⟨u, _, rfl⟩ := mem_image.mp hx
  obtain ⟨v, _, rfl⟩ := mem_image.mp hy
  have h1r : 0 < 1 - S.rQ := sub_pos.mpr S.rQ_lt_one
  have hgeom : ∑ j : Fin ℓ, S.rQ ^ j.val = (1 - S.rQ ^ ℓ) / (1 - S.rQ) := by
    rw [Fin.sum_univ_eq_sum_range, eq_div_iff h1r.ne']
    have h := geom_sum_mul S.rQ ℓ
    linarith
  have hpow_le : S.rQ ^ (ℓ + g) ≤ S.rQ ^ ℓ :=
    pow_le_pow_of_le_one S.rQ_pos.le S.rQ_lt_one.le (Nat.le_add_right ℓ g)
  calc
    |S.diffBlockSum ℓ u - S.diffBlockSum ℓ v|
      = |∑ j : Fin ℓ, S.rQ ^ j.val * ((u j : ℚ) - (v j : ℚ))| := by
        unfold diffBlockSum
        rw [← sum_sub_distrib]
        congr 1
        exact sum_congr rfl fun j _ => by ring
    _ ≤ ∑ j : Fin ℓ, |S.rQ ^ j.val * ((u j : ℚ) - (v j : ℚ))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin ℓ, S.rQ ^ j.val * (2 * S.diffAlphabetBound) := by
        refine sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (pow_nonneg S.rQ_pos.le _)]
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg S.rQ_pos.le _)
        have h1 := S.abs_le_diffAlphabetBound (u j).2
        have h2 := S.abs_le_diffAlphabetBound (v j).2
        have hsub : |(u j : ℚ) - (v j : ℚ)| ≤ |(u j : ℚ)| + |(v j : ℚ)| := abs_sub _ _
        linarith
    _ = ((1 - S.rQ ^ ℓ) / (1 - S.rQ)) * (2 * S.diffAlphabetBound) := by
        rw [← sum_mul, hgeom]
    _ = (1 - S.rQ ^ ℓ) * S.diffBlockDiameter := by
        unfold diffBlockDiameter; ring
    _ ≤ (1 - S.rQ ^ (ℓ + g)) * S.diffBlockDiameter :=
        mul_le_mul_of_nonneg_right (by linarith) S.diffBlockDiameter_nonneg

/-- Choice of gap `g`, block length `ℓ ≥ 1`, and mask parameter `δ ∈ (0, 1)`
satisfying both the gap separation condition and equation (21). -/
theorem exists_gap_length_mask (hh : S.chi < S.h₂) :
    ∃ (g ℓ : ℕ) (δ : ℝ), 0 < ℓ ∧ S.diffBlockDiameter < (S.b : ℚ) ^ (g + 1) ∧
      δ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ v ∈ S.diffBlockAlphabet ℓ, S.diffBlockMass δ ℓ v < S.r ^ (ℓ + g) := by
  -- Step 1: Choose `g` so that `diffBlockDiameter < b ^ (g + 1)`.
  let g : ℕ := ⌈S.diffBlockDiameter⌉₊
  have hb2 : (2 : ℚ) ≤ (S.b : ℚ) := by
    have : 2 ≤ S.b := by have := S.one_lt_a; have := S.a_lt_b; omega
    exact_mod_cast this
  have hgap : S.diffBlockDiameter < (S.b : ℚ) ^ (g + 1) := by
    have h1 : S.diffBlockDiameter ≤ (g : ℚ) := Nat.le_ceil S.diffBlockDiameter
    have h2 : (g : ℚ) < (2 : ℚ) ^ (g + 1) := by
      have : g < 2 ^ (g + 1) := (Nat.lt_succ_self g).trans (Nat.lt_two_pow_self)
      exact_mod_cast this
    have h3 : (2 : ℚ) ^ (g + 1) ≤ (S.b : ℚ) ^ (g + 1) :=
      pow_le_pow_left₀ (by norm_num) hb2 (g + 1)
    linarith
  -- Step 2: Choose `ℓ ≥ 1` with `Q_ℓ < r ^ (ℓ + g)`.
  have hev := (S.eventually_collisionProbability_lt_r_pow_add hh g).and (eventually_ge_atTop 1)
  obtain ⟨ℓ, hQ, hℓ1⟩ := hev.exists
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero (by omega)
  -- Step 3: Choose `δ ∈ (0, 1)` by continuity at `0` for the finitely many block values.
  have hcont_all : ∀ᶠ δ in 𝓝 (0 : ℝ),
      ∀ v ∈ S.diffBlockAlphabet ℓ, S.diffBlockMass δ ℓ v < S.r ^ (ℓ + g) := by
    rw [Finset.eventually_all]
    intro v _
    have h0 : S.diffBlockMass 0 ℓ v < S.r ^ (ℓ + g) :=
      (S.diffBlockMass_zero_le_collisionProbability hh ℓ v).trans_lt hQ
    exact (S.continuous_diffBlockMass ℓ v).continuousAt.eventually (gt_mem_nhds h0)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hcont_all
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ : δ ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor
    · dsimp [δ]; exact lt_min (by positivity) (by norm_num)
    · dsimp [δ]; exact (min_le_right _ _).trans_lt (by norm_num)
  have hδ_dist : dist δ 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ.1]
    exact (min_le_left _ _).trans_lt (by linarith)
  exact ⟨g, ℓ, δ, hℓ, hgap, hδ, hball hδ_dist⟩

/-- The aggregated thinned block system satisfies `External.UniformExponentialSeparation`. -/
theorem diffBlock_uniformExponentialSeparation {g ℓ : ℕ} (hℓ : 0 < ℓ)
    (hgap : S.diffBlockDiameter < (S.b : ℚ) ^ (g + 1))
    (p : PMF (S.diffBlockAlphabet ℓ)) :
    External.UniformExponentialSeparation (S.diffBlockAlphabet ℓ) (S.r ^ (ℓ + g))
      ({fun _ => p} : Set (ℕ → PMF (S.diffBlockAlphabet ℓ))) := by
  have ha : S.a ≠ 0 := (zero_lt_one.trans S.one_lt_a).ne'
  have hb_pos : 0 < S.b := (zero_lt_one.trans S.one_lt_a).trans S.a_lt_b
  have hb2 : 2 ≤ S.b := by have := S.one_lt_a; have := S.a_lt_b; omega
  let c : ℝ := 1 / (S.b : ℝ) ^ (ℓ + g)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_lt : c < 1 := by
    dsimp [c]
    rw [div_lt_one (pow_pos (Nat.cast_pos.mpr hb_pos) _)]
    have h1 : (1 : ℝ) < (S.b : ℝ) := by exact_mod_cast (show 1 < S.b by omega)
    exact one_lt_pow₀ h1 (by omega)
  refine ⟨c, hc_pos, hc_lt, Frequently.of_forall fun n _ _ u v _ _ hne => ?_⟩
  let uL : List ℚ := List.ofFn (fun j : Fin n => (u j : ℚ))
  let vL : List ℚ := List.ofFn (fun j : Fin n => (v j : ℚ))
  have hlen : uL.length = vL.length := by simp [uL, vL]
  have huL : ∀ x ∈ uL, x ∈ (S.diffBlockAlphabet ℓ : Set ℚ) := by
    intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨j, rfl⟩ := hx
    exact (u j).2
  have hvL : ∀ x ∈ vL, x ∈ (S.diffBlockAlphabet ℓ : Set ℚ) := by
    intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨j, rfl⟩ := hx
    exact (v j).2
  have hneL : uL ≠ vL := by
    intro heq
    apply hne
    funext j
    have hj := congrArg (fun L : List ℚ => L[j.val]?) heq
    simp only [uL, vL, List.getElem?_ofFn, j.isLt, ↓reduceDIte, Option.some.injEq] at hj
    exact Subtype.ext hj
  have hsep := blockSum_exponential_separation ha S.a_lt_b S.coprime hℓ
    (S.diffBlockAlphabet ℓ : Set ℚ) S.diffBlockDiameter_nonneg hgap
    (fun x hx => S.diffBlockAlphabet_den ℓ hx)
    (fun x hx y hy => S.diffBlockAlphabet_diameter ℓ g hx hy)
    hlen huL hvL hneL
  have hcast := Rat.cast_le (K := ℝ).mpr hsep
  have hlhs : ((1 / (S.b : ℚ) ^ ((ℓ + g) * uL.length) : ℚ) : ℝ) = c ^ n := by
    have hul : uL.length = n := by simp [uL]
    rw [hul]
    dsimp [c]
    push_cast
    rw [one_div_pow, pow_mul]
  have hsum_cast (w : Fin n → S.diffBlockAlphabet ℓ) :
      ((blockSum (((S.a : ℚ) / S.b) ^ (ℓ + g)) (List.ofFn fun j => (w j : ℚ)) : ℚ) : ℝ) =
      ∑ j : Fin n, (S.r ^ (ℓ + g)) ^ j.val * ((w j : ℚ) : ℝ) := by
    rw [blockSum_ofFn, Rat.cast_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_pow, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
    rfl
  rw [hlhs] at hcast
  rw [Rat.cast_abs, Rat.cast_sub, hsum_cast u, hsum_cast v] at hcast
  exact hcast

/-- Shmerkin's small-ball estimate (22) for the thinned block self-similar measure. -/
theorem diffBlock_smallBall (smallBall : External.ShmerkinSmallBallBound)
    {g ℓ : ℕ} {δ : ℝ} (hℓ : 0 < ℓ) (hgap : S.diffBlockDiameter < (S.b : ℚ) ^ (g + 1))
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (hmax : ∀ v ∈ S.diffBlockAlphabet ℓ, S.diffBlockMass δ ℓ v ≤ S.r ^ (ℓ + g))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ x h : ℝ, 0 < h → h < h₀ →
      ((External.seriesLaw (S.diffBlockAlphabet ℓ) (S.r ^ (ℓ + g))
        (fun _ => S.diffBlockPMF δ hδ ℓ)) (Set.Icc (x - h) (x + h))).toReal ≤ h ^ α := by
  let rB : ℝ := S.r ^ (ℓ + g)
  have hrB_pos : 0 < rB := pow_pos S.r_pos _
  have hrB_lt : rB < 1 := pow_lt_one₀ S.r_pos.le S.r_lt_one (by omega)
  have hlog_ne : Real.log rB ≠ 0 := (Real.log_neg hrB_pos hrB_lt).ne
  have hmin : min (Real.log rB / Real.log rB) 1 = 1 := by
    rw [div_self hlog_ne, min_self]
  exact smallBall (S.diffBlockAlphabet ℓ) rB (S.diffBlockPMF δ hδ ℓ)
    hrB_pos hrB_lt (S.diffBlock_uniformExponentialSeparation hℓ hgap _)
    rB α hrB_pos hrB_lt.le
    (fun v => by rw [S.diffBlockPMF_toReal]; exact hmax v.1 v.2)
    hα.1 (by rw [hmin]; exact hα.2)

end
end System
end RationalSelfSimilarMeasures
