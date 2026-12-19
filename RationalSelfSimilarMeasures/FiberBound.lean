import RationalSelfSimilarMeasures.Arithmetic
import RationalSelfSimilarMeasures.Entropy
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Order.LiminfLimsup

/-! Uniform bounded multiplicity of concatenation fibers for rational inputs (§3.1). -/

open Finset Filter Topology

namespace RationalSelfSimilarMeasures.System

noncomputable section

variable (S : System)

private def scale : ℕ := ∏ q ∈ S.scores, q.den

private theorem scale_pos : 0 < S.scale := Finset.prod_pos fun q _ => q.den_pos

private theorem scaled_digit (q : S.scores) : ∃ z : ℤ, (S.scale : ℚ) * (q : ℚ) = z := by
  obtain ⟨k, hk⟩ := dvd_prod_of_mem Rat.den q.property
  have hd : (↑((q : ℚ).den) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q : ℚ).den_ne_zero
  refine ⟨(q : ℚ).num * k, ?_⟩
  change (↑(∏ q ∈ S.scores, q.den) : ℚ) * (q : ℚ) = _
  rw [hk]
  conv_lhs => enter [2]; rw [← Rat.num_div_den (q : ℚ)]
  push_cast
  field_simp

private theorem scaled_prefix {n : ℕ} {x : ℝ} (hx : x ∈ S.prefixValues n) :
    ∃ z : ℤ, (S.scale : ℝ) * x = ((↑z : ℚ) / (S.b : ℚ) ^ (n - 1) : ℚ) := by
  obtain ⟨word, _, rfl⟩ := mem_image.mp hx
  choose d hd using (fun j : Fin n => S.scaled_digit (word j))
  have hb : S.b ≠ 0 := (Nat.zero_lt_of_lt S.a_lt_b).ne'
  obtain ⟨z, hz⟩ := exists_prefix_numerator (a := S.a) hb d
  refine ⟨z, ?_⟩
  rw [← hz, prefixSum, mul_sum]
  push_cast
  apply sum_congr rfl
  intro j _
  have hj := congrArg (fun q : ℚ => (q : ℝ)) (hd j)
  push_cast at hj
  rw [← hj, r]
  ring

private def prefixBound : ℝ := (∑ q ∈ S.scores, |(q : ℝ)|) / (1 - S.r)

private theorem prefix_abs_le {n : ℕ} {x : ℝ} (hx : x ∈ S.prefixValues n) :
    |x| ≤ S.prefixBound := by
  obtain ⟨word, _, rfl⟩ := mem_image.mp hx
  let B := ∑ q ∈ S.scores, |(q : ℝ)|
  calc
    _ ≤ ∑ j : Fin n, |S.r ^ j.val * ((word j : ℚ) : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin n, S.r ^ j.val * B := by
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul, abs_of_nonneg (pow_nonneg S.r_pos.le _)]
      exact mul_le_mul_of_nonneg_left
        (single_le_sum (f := fun q : ℚ => |(q : ℝ)|)
          (fun _ _ => abs_nonneg _) (word j).property) (pow_nonneg S.r_pos.le _)
    _ ≤ _ := by
      rw [← sum_mul, Fin.sum_univ_eq_sum_range]
      have hgeom := (summable_geometric_of_lt_one S.r_pos.le S.r_lt_one).sum_le_tsum
        (range n) (fun (j : ℕ) _ => pow_nonneg S.r_pos.le j)
      rw [tsum_geometric_of_lt_one S.r_pos.le S.r_lt_one] at hgeom
      change (∑ i ∈ range n, S.r ^ i) * B ≤ B / (1 - S.r)
      rw [div_eq_mul_inv, mul_comm B]
      exact mul_le_mul_of_nonneg_right hgeom (sum_nonneg fun q _ => abs_nonneg (q : ℝ))

private theorem scaled_tail_difference {n m : ℕ} {xy uv : ℝ × ℝ}
    (hxy : xy ∈ S.prefixValues n ×ˢ S.prefixValues m)
    (huv : uv ∈ S.prefixValues n ×ˢ S.prefixValues m)
    (he : S.combine n xy = S.combine n uv) :
    ∃ z : ℤ, (S.scale : ℝ) * (xy.2 - uv.2) = z := by
  obtain ⟨hx, hy⟩ := mem_product.mp hxy
  obtain ⟨hu, hv⟩ := mem_product.mp huv
  obtain ⟨x, hx'⟩ := S.scaled_prefix hx
  obtain ⟨y, hy'⟩ := S.scaled_prefix hy
  obtain ⟨u, hu'⟩ := S.scaled_prefix hu
  obtain ⟨v, hv'⟩ := S.scaled_prefix hv
  have he' := congrArg (fun t : ℝ => (S.scale : ℝ) * t) he
  change (S.scale : ℝ) * (xy.1 + S.r ^ n * xy.2) =
    (S.scale : ℝ) * (uv.1 + S.r ^ n * uv.2) at he'
  have hm (x : ℝ) : (S.scale : ℝ) * (S.r ^ n * x) = S.r ^ n * ((S.scale : ℝ) * x) := by ring
  rw [mul_add, mul_add, hm, hm, hx', hy', hu', hv', r] at he'
  have heQ : (x : ℚ) / (S.b : ℚ) ^ (n - 1) + ((S.a : ℚ) / S.b) ^ n *
      ((y : ℚ) / (S.b : ℚ) ^ (m - 1)) =
      (u : ℚ) / (S.b : ℚ) ^ (n - 1) + ((S.a : ℚ) / S.b) ^ n *
      ((v : ℚ) / (S.b : ℚ) ^ (m - 1)) := by
    apply (Rat.cast_injective (α := ℝ))
    push_cast at he' ⊢
    exact he'
  have ha := (Nat.zero_lt_of_lt S.one_lt_a).ne'
  have hb := (Nat.zero_lt_of_lt S.a_lt_b).ne'
  obtain ⟨k, hk⟩ := prefix_residue_of_equal_sums ha hb S.coprime
    ⟨m - 1, y, rfl⟩ ⟨m - 1, v, rfl⟩ heQ
  have hprod : ((S.a : ℚ) / S.b) ^ n * ((v : ℚ) / (S.b : ℚ) ^ (m - 1) -
      (y : ℚ) / (S.b : ℚ) ^ (m - 1)) = ((S.a : ℚ) / S.b) ^ n * (k : ℚ) := by
    rw [mul_sub]
    linear_combination hk - heQ
  have hk' := mul_left_cancel₀ (pow_ne_zero n (div_ne_zero
    (Nat.cast_ne_zero.mpr ha) (Nat.cast_ne_zero.mpr hb))) hprod
  have hr := congrArg (fun q : ℚ => (q : ℝ)) hk'
  rw [Rat.cast_sub, ← hv', ← hy', Rat.cast_intCast] at hr
  refine ⟨-k, ?_⟩
  rw [mul_sub, Int.cast_neg]
  linarith

/-- A uniform bound on concatenation fibers for every finite rational scoring
system. The proof clears all score denominators using one common integer. -/
theorem exists_boundedConcatenationFibers :
    ∃ C : ℕ, 0 < C ∧ S.BoundedConcatenationFibers C := by
  obtain ⟨B, hB⟩ := exists_nat_gt (2 * (S.scale : ℝ) * S.prefixBound)
  refine ⟨2 * B + 1, by omega, ?_⟩
  intro n m z
  let I := ((S.prefixValues n) ×ˢ (S.prefixValues m)).filter (fun xy => S.combine n xy = z)
  change I.card ≤ 2 * B + 1
  by_cases hI : I.Nonempty
  · obtain ⟨uv, huv⟩ := hI
    let f (xy : ℝ × ℝ) : ℤ := ⌊(S.scale : ℝ) * (xy.2 - uv.2)⌋
    have hf (xy) (hxy : xy ∈ I) : (f xy : ℝ) = (S.scale : ℝ) * (xy.2 - uv.2) := by
      obtain ⟨k, hk⟩ := S.scaled_tail_difference (mem_filter.mp hxy).1 (mem_filter.mp huv).1
        ((mem_filter.mp hxy).2.trans (mem_filter.mp huv).2.symm)
      rw [hk]
      simp [f, hk]
    have hc : (Icc (-(B : ℤ)) (B : ℤ)).card = 2 * B + 1 := by
      rw [Int.card_Icc]
      omega
    rw [← hc]
    apply card_le_card_of_injOn f
    · intro xy hxy
      have hxy' := (mem_product.mp (mem_filter.mp hxy).1).2
      have huv' := (mem_product.mp (mem_filter.mp huv).1).2
      have habs : |(f xy : ℝ)| ≤ 2 * (S.scale : ℝ) * S.prefixBound := by
        rw [hf _ hxy, abs_mul, abs_of_pos (Nat.cast_pos.mpr S.scale_pos)]
        have hd := (abs_sub xy.2 uv.2).trans
          (add_le_add (S.prefix_abs_le hxy') (S.prefix_abs_le huv'))
        calc
          _ ≤ (S.scale : ℝ) * (S.prefixBound + S.prefixBound) :=
            mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)
          _ = _ := by ring
      obtain ⟨hl, hr⟩ := abs_le.mp (habs.trans hB.le)
      exact mem_Icc.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩
    · intro xy hxy st hst he
      have hsame : (S.scale : ℝ) * (xy.2 - uv.2) = (S.scale : ℝ) * (st.2 - uv.2) := by
        rw [← hf _ hxy, ← hf _ hst, he]
      have hsnd : xy.2 = st.2 := sub_left_inj.mp
        (mul_left_cancel₀ (Nat.cast_ne_zero.mpr S.scale_pos.ne') hsame)
      have hfst : xy.1 = st.1 := by
        have he' := (mem_filter.mp hxy).2.trans (mem_filter.mp hst).2.symm
        change xy.1 + S.r ^ n * xy.2 = st.1 + S.r ^ n * st.2 at he'
        rwa [hsnd, add_left_inj] at he'
      exact Prod.ext hfst hsnd
  · simp [not_nonempty_iff_eq_empty.mp hI]

private theorem rate_ge_of_almost_superadditive {u : ℕ → ℝ} {d L : ℝ}
    (hu : ∀ n m, u n + u m - d ≤ u (n + m))
    (ht : Tendsto (fun n : ℕ => u n / n) atTop (𝓝 L))
    {n : ℕ} (hn : 0 < n) : (u n - d) / n ≤ L := by
  have hd : Subadditive (fun j => d - u j) := fun m n => by dsimp; linarith [hu m n]
  have htd : Tendsto (fun j : ℕ => (d - u j) / j) atTop (𝓝 (-L)) := by
    simpa only [sub_div, zero_sub] using (tendsto_const_div_atTop_nhds_zero_nat d).sub ht
  have heq := tendsto_nhds_unique (hd.tendsto_lim htd.bddBelow_range) htd
  have hlo := hd.lim_le_div htd.bddBelow_range hn.ne'
  rw [heq] at hlo
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  apply (div_le_iff₀ hnR).2
  have hp := (le_div_iff₀ hnR).mp hlo
  linarith

/-- The rate bounds of (1) and §5 with a uniform
fiber bound `C`. The bound obtained here also applies to non-normalized
rational alphabets. -/
theorem exists_entropy_rate_bounds :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (S.prefixEntropy n - Real.log C) / n ≤ S.h ∧ S.h ≤ S.prefixEntropy n / n ∧
      (-Real.log (S.collisionProbability n) - Real.log C) / n ≤ S.h₂ ∧
        S.h₂ ≤ -Real.log (S.collisionProbability n) / n := by
  obtain ⟨C, hC, hF⟩ := S.exists_boundedConcatenationFibers
  refine ⟨C, hC, fun n hn => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact rate_ge_of_almost_superadditive (S.prefixEntropy_add_lower hF)
      S.tendsto_prefixEntropy_div hn
  · unfold h
    exact csInf_le
      (S.tendsto_prefixEntropy_div.bddBelow_range.mono (Set.image_subset_range _ _))
      ⟨n, hn, rfl⟩
  · refine rate_ge_of_almost_superadditive (d := Real.log (C : ℝ)) ?_
      S.tendsto_collisionEntropy_div hn
    intro i j
    have hlog := Real.log_le_log (S.collisionProbability_pos (i + j))
      (S.collisionProbability_add_upper hF i j)
    rw [Real.log_mul (Nat.cast_ne_zero.mpr hC.ne')
      (mul_ne_zero (S.collisionProbability_pos i).ne' (S.collisionProbability_pos j).ne'),
      Real.log_mul (S.collisionProbability_pos i).ne' (S.collisionProbability_pos j).ne'] at hlog
    linarith
  · unfold h₂
    exact csInf_le
      (S.tendsto_collisionEntropy_div.bddBelow_range.mono (Set.image_subset_range _ _))
      ⟨n, hn, rfl⟩

end
end RationalSelfSimilarMeasures.System
