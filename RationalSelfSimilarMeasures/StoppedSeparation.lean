import RationalSelfSimilarMeasures.FixedRatioMarkov

/-! Transfer of uniform word separation to strict stopping scales. -/

open Filter Finset
open scoped Classical Topology ENNReal

namespace RationalSelfSimilarMeasures
namespace FullShiftMarkov

noncomputable section

private theorem wordMass_pos_iff {D : Finset ℚ} (p : ℕ → PMF D) {n : ℕ} (w : Fin n → D) :
    0 < External.pathMass D p n w ↔ ∀ j : Fin n, p j (w j) ≠ 0 := by
  unfold External.pathMass
  rw [lt_iff_le_and_ne, and_iff_right (Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)), ne_comm]
  simp [Finset.prod_ne_zero_iff, ENNReal.toReal_eq_zero_iff, PMF.apply_ne_top]

/-- Positive shorter words can be extended with the same positive tail.
Their sum difference is unchanged. -/
private theorem separation_of_le {D : Finset ℚ} {r c : ℝ} {n k : ℕ} (hkn : k ≤ n)
    (p : ℕ → PMF D)
    (hsep : ∀ u v : Fin n → D, 0 < External.pathMass D p n u →
      0 < External.pathMass D p n v → u ≠ v →
      c ^ n ≤ |External.sumAt D r n u - External.sumAt D r n v|)
    (u v : Fin k → D) (hu : 0 < External.pathMass D p k u)
    (hv : 0 < External.pathMass D p k v) (hne : u ≠ v) :
    c ^ n ≤ |External.sumAt D r k u - External.sumAt D r k v| := by
  let tail (i : ℕ) : D := (p i).support_nonempty.some
  let extend (w : Fin k → D) (j : Fin n) : D :=
    if hj : j.val < k then w ⟨j, hj⟩ else tail j
  have hext (w : Fin k → D) (hw : 0 < External.pathMass D p k w) :
      0 < External.pathMass D p n (extend w) := by
    rw [wordMass_pos_iff] at hw ⊢
    intro j
    by_cases hj : j.val < k
    · simpa [extend, hj] using hw ⟨j.val, hj⟩
    · simpa [extend, hj, tail, ← PMF.mem_support_iff] using (p j).support_nonempty.some_mem
  have hd : extend u ≠ extend v := by
    intro h
    apply hne
    funext j
    simpa [extend, j.isLt] using congrFun h (Fin.castLE hkn j)
  have hsum :
      External.sumAt D r n (extend u) - External.sumAt D r n (extend v) =
        External.sumAt D r k u - External.sumAt D r k v := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hkn
    simp [External.sumAt, Fin.sum_univ_add, extend, Fin.val_natAdd]
  simpa only [hsum] using hsep _ _ (hext _ hu) (hext _ hv) hd

/-- Word separation at arbitrarily large lengths gives separation for
positive stopped words at arbitrarily large dyadic scales. -/
theorem stoppedWord_separation {D : Finset ℚ} {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (menu : Finset (PMF D)) (sep : External.UniformExponentialSeparation D r (External.fullShift menu)) :
    ∃ R : ℝ, 1 < R ∧ ∃ᶠ m : ℕ in atTop, ∀ p ∈ External.fullShift menu,
      ∀ u v : Fin (External.stoppingLength r m) → D,
        0 < External.pathMass D p _ u → 0 < External.pathMass D p _ v → u ≠ v →
          (1 / 2 : ℝ) ^ (R * m) ≤ r * |External.sumAt D r _ u - External.sumAt D r _ v| := by
  obtain ⟨c, hc, hc', hs⟩ := sep
  let L := Real.log (1 / r) / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0 < L := div_pos (Real.log_pos ((one_lt_div hr).mpr hr')) hlog2
  have hlogc : 0 < -Real.log c := neg_pos.mpr (Real.log_neg hc hc')
  have hlogr : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr hr')
  let R := 2 + (-Real.log r + (4 / L) * (-Real.log c)) / Real.log 2
  have hR : 1 < R := by
    dsimp only [R]
    linarith [div_pos (add_pos hlogr (mul_pos (div_pos (by norm_num : (0 : ℝ) < 4) hL) hlogc)) hlog2]
  refine ⟨R, hR, frequently_atTop.mpr fun m₀ => ?_⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((max m₀ 1 : ℕ) * 2 / L : ℝ)
  obtain ⟨N, hN, hsep⟩ := frequently_atTop.mp hs N₀
  let m := ⌊(N : ℝ) * L / 2⌋₊
  have hb : (max m₀ 1 : ℕ) ≤ m := Nat.le_floor (by
    have h : ((max m₀ 1 : ℕ) : ℝ) * 2 < (N : ℝ) * L :=
      (div_lt_iff₀ hL).mp (hN₀.trans_le (Nat.cast_le.mpr hN))
    linarith)
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (le_max_right m₀ 1).trans hb
  have hf := Nat.floor_le (show 0 ≤ (N : ℝ) * L / 2 by positivity)
  have hNpos : 0 < (N : ℝ) := by nlinarith
  have hk : External.stoppingLength r m ≤ N := by
    have hl : 0 < Real.log (1 / r) := Real.log_pos ((one_lt_div hr).mpr hr')
    unfold External.stoppingLength
    rw [Nat.succ_le_iff, Nat.floor_lt (by positivity), div_lt_iff₀ hl]
    have hhalf : (m : ℝ) < N * L :=
      hf.trans_lt (by linarith [mul_pos hNpos hL])
    have hmul := mul_lt_mul_of_pos_right hhalf hlog2
    dsimp only [L] at hmul
    rwa [mul_assoc, div_mul_cancel₀ _ hlog2.ne'] at hmul
  have hNbound : (N : ℝ) < (4 / L) * m := by
    have h := Nat.lt_floor_add_one ((N : ℝ) * L / 2)
    have h' : (N : ℝ) * L < 4 * m := by linarith
    calc
      (N : ℝ) < (4 * m) / L := (lt_div_iff₀ hL).mpr h'
      _ = (4 / L) * m := by ring
  have hbound : (1 / 2 : ℝ) ^ (R * m) ≤ r * c ^ N := by
    rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos (by norm_num) _)
      (mul_pos hr (pow_pos hc _)), Real.log_rpow (by norm_num : 0 < (1 / 2 : ℝ)),
      Real.log_mul hr.ne' (pow_ne_zero _ hc.ne'), Real.log_pow,
      Real.log_div one_ne_zero (by norm_num : (2 : ℝ) ≠ 0), Real.log_one, zero_sub]
    have h₁ := mul_le_mul_of_nonneg_right hm hlogr.le
    have h₂ := mul_le_mul_of_nonneg_right hNbound.le hlogc.le
    have hRm : R * Real.log 2 =
        2 * Real.log 2 + (-Real.log r + (4 / L) * (-Real.log c)) := by
      dsimp only [R]
      rw [add_mul, div_mul_cancel₀ _ hlog2.ne']
    calc
      R * (m : ℝ) * -Real.log 2 =
          -((2 * Real.log 2 + (-Real.log r + (4 / L) * (-Real.log c))) * m) := by
        rw [← hRm]
        ring
      _ ≤ Real.log r + N * Real.log c := by nlinarith
  refine ⟨m, (le_max_left m₀ 1).trans hb, fun p hp u v hu hv huv => ?_⟩
  exact hbound.trans (mul_le_mul_of_nonneg_left
    (separation_of_le hk p (hsep p hp) u v hu hv huv) hr.le)

/-- All positive stopped paths are uniformly separated at a common
unbounded set of scales. One partition class suffices. -/
theorem stoppedSupport_separation {D : Finset ℚ} {r : ℝ}
    (hr : 0 < r) (hr' : r < 1)
    (menu : Finset (PMF D)) (sep : External.UniformExponentialSeparation D r (External.fullShift menu)) :
    ∃ R : ℝ, 1 < R ∧ ∃ᶠ m : ℕ in atTop, ∀ x : State menu,
      ∀ u ∈ (model menu r hr hr').stoppedSupport m x,
      ∀ v ∈ (model menu r hr hr').stoppedSupport m x, u ≠ v →
        (1 / 2 : ℝ) ^ (R * m) ≤
          |(model menu r hr hr').prefixCode u - (model menu r hr hr').prefixCode v| := by
  obtain ⟨R, hR, hs⟩ := stoppedWord_separation hr hr' menu sep
  refine ⟨R, hR, hs.mono fun m h x u hu v hv huv => ?_⟩
  obtain ⟨a, rfl, ha⟩ := (mem_stoppedSupport_iff menu x hr hr' m u).mp hu
  obtain ⟨b, rfl, hb⟩ := (mem_stoppedSupport_iff menu x hr hr' m v).mp hv
  have hne : a ≠ b := fun he => huv (congrArg (prefixOfWord menu x) he)
  have hsep := h _ (environment_mem menu x) a b ha hb hne
  change _ ≤ |(model menu r hr hr').prefixCode (n := External.stoppingLength r m)
      (prefixOfWord menu x a) -
        (model menu r hr hr').prefixCode (n := External.stoppingLength r m) (prefixOfWord menu x b)|
  rw [prefixCode_prefixOfWord menu x hr hr' a, prefixCode_prefixOfWord menu x hr hr' b,
    add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos hr]
  exact hsep

end
end FullShiftMarkov
end RationalSelfSimilarMeasures
