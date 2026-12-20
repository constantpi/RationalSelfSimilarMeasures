import RationalSelfSimilarMeasures.SubspaceOrbitArithmetic
import RationalSelfSimilarMeasures.SparseOrbitRelation
import Mathlib.Data.Finset.Sort

/-! Application of the rational Schlickewei theorem to a sparse orbit identity. -/

open Filter Finset

namespace RationalSelfSimilarMeasures.RoundedOrbit

private abbrev Form (s : ℕ) := (Fin (s + 1) → ℚ) →ₗ[ℚ] ℚ

private noncomputable def rows {s : ℕ} (c : Fin s → ℚ) : Fin (s + 1) → Form s :=
  Fin.cons (LinearMap.proj 0 + ∑ j, c j • LinearMap.proj j.succ)
    (fun j => LinearMap.proj j.succ)

private theorem rows_zero_apply {s : ℕ} (c : Fin s → ℚ) (x : Fin (s + 1) → ℚ) :
    rows c 0 x = x 0 + ∑ j, c j * x j.succ := by
  simp [rows, LinearMap.sum_apply, smul_eq_mul]

private theorem rows_succ_apply {s : ℕ} (c : Fin s → ℚ) (x : Fin (s + 1) → ℚ) (j : Fin s) :
    rows c j.succ x = x j.succ := rfl

private theorem rows_independent {s : ℕ} (c : Fin s → ℚ) : LinearIndependent ℚ (rows c) := by
  apply Fintype.linearIndependent_iff.mpr
  intro d hd i
  have h (x : Fin (s + 1) → ℚ) : d 0 * rows c 0 x + ∑ j : Fin s, d j.succ * x j.succ = 0 := by
    have h' := LinearMap.congr_fun hd x
    simpa only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply,
      Fin.sum_univ_succ, rows_succ_apply] using h'
  have h₀ : d 0 = 0 := by
    simpa [rows_zero_apply, Pi.single_apply] using h (Pi.single 0 1)
  refine Fin.cases h₀ (fun j => ?_) i
  simpa [h₀, Pi.single_apply, eq_comm] using h (Pi.single j.succ 1)

private theorem apply_eq_sum_coordinates {s : ℕ} (L : Form s) (x : Fin (s + 1) → ℚ) :
    L x = ∑ j, L (Pi.single j 1) * x j := by
  have hx : (∑ j : Fin (s + 1), x j • Pi.single j (1 : ℚ)) = x := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    L x = L (∑ j : Fin (s + 1), x j • Pi.single j (1 : ℚ)) := congrArg L hx.symm
    _ = _ := by simp [smul_eq_mul, mul_comm]

private def orbitVector {s : ℕ} (a b m : ℕ) (y : ℤ) (e : Fin s → ℕ) : Fin (s + 1) → ℤ :=
  Fin.cons ((b : ℤ) ^ m * y) (fun j => (a : ℤ) ^ e j * (b : ℤ) ^ (m - e j))

private noncomputable def primeRows {s : ℕ} (a : ℕ) (c : Fin s → ℚ) (p : ℕ) :
    Fin (s + 1) → Form s := rows (if p ∈ a.primeFactors then c else 0)

private theorem prime_union_is_prime {a b p : ℕ} (h : p ∈ a.primeFactors ∪ b.primeFactors) :
    p.Prime := by
  rcases mem_union.mp h with h | h <;> exact Nat.prime_of_mem_primeFactors h

private theorem primeFactors_disjoint {a b : ℕ} (hc : a.Coprime b) :
    Disjoint a.primeFactors b.primeFactors := by
  rw [Finset.disjoint_left]
  intro p hp hpb
  have ha := (Nat.mem_primeFactors.mp hp).2.1
  have hb := (Nat.mem_primeFactors.mp hpb).2.1
  have h := Nat.dvd_gcd ha hb
  rw [hc.gcd_eq_one] at h
  exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one h

private theorem product_first_coordinate {s : ℕ} {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : a.Coprime b) (m : ℕ) (y z : ℤ) (e : Fin s → ℕ) (c : Fin s → ℚ)
    (h : rows c 0 (fun i => (orbitVector a b m y e i : ℚ)) = (a : ℚ) ^ m * (z : ℚ)) :
    (∏ p ∈ a.primeFactors ∪ b.primeFactors,
      (padicNorm p (primeRows a c p 0 (fun i => (orbitVector a b m y e i : ℚ))) : ℝ)) ≤
      (a : ℝ)⁻¹ ^ m * (b : ℝ)⁻¹ ^ m := by
  rw [prod_union (primeFactors_disjoint hc), ← prod_padicNorm_nat_eq_inv a.primeFactors
    (fun _ hp => Nat.prime_of_mem_primeFactors hp) ha Subset.rfl,
    ← prod_padicNorm_nat_eq_inv b.primeFactors
      (fun _ hp => Nat.prime_of_mem_primeFactors hp) hb Subset.rfl, ← prod_pow, ← prod_pow]
  apply mul_le_mul
  · refine prod_le_prod (fun _ _ => Rat.cast_nonneg.mpr (padicNorm.nonneg _)) fun p hp => ?_
    let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    rw [primeRows, if_pos hp, h, padicNorm_mul_cast, padicNorm_pow_cast]
    exact mul_le_of_le_one_right (pow_nonneg (Rat.cast_nonneg.mpr (padicNorm.nonneg _)) _)
      (by exact_mod_cast padicNorm.of_int z)
  · refine prod_le_prod (fun _ _ => Rat.cast_nonneg.mpr (padicNorm.nonneg _)) fun p hp => ?_
    let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    have hpa := fun hpa => Finset.disjoint_left.mp (primeFactors_disjoint hc) hpa hp
    rw [primeRows, if_neg hpa, rows_zero_apply]
    simp only [Pi.zero_apply, zero_mul, sum_const_zero, add_zero]
    change (padicNorm p (((b : ℤ) ^ m * y : ℤ) : ℚ) : ℝ) ≤ _
    push_cast
    rw [padicNorm_mul_cast, padicNorm_pow_cast]
    exact mul_le_of_le_one_right (pow_nonneg (Rat.cast_nonneg.mpr (padicNorm.nonneg _)) _)
      (by exact_mod_cast padicNorm.of_int y)
  · exact prod_nonneg fun _ _ => Rat.cast_nonneg.mpr (padicNorm.nonneg _)
  · exact prod_nonneg fun _ _ => pow_nonneg (Rat.cast_nonneg.mpr (padicNorm.nonneg _)) _

private theorem product_orbitVector {s : ℕ} {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : a.Coprime b) (m : ℕ) (y z : ℤ) (e : Fin s → ℕ) (c : Fin s → ℚ)
    (h : rows c 0 (fun i => (orbitVector a b m y e i : ℚ)) = (a : ℚ) ^ m * (z : ℚ)) :
    subspacePlaceProduct (a.primeFactors ∪ b.primeFactors) (rows 0) (primeRows a c)
      (orbitVector a b m y e) ≤ |(y : ℝ)| * (a : ℝ)⁻¹ ^ m := by
  let P := a.primeFactors ∪ b.primeFactors
  let x := orbitVector a b m y e
  have horig : (∏ i, |(rows (0 : Fin s → ℚ) i (fun j => (x j : ℚ)) : ℝ)|) =
      |(x 0 : ℝ)| * ∏ j : Fin s, |(x j.succ : ℝ)| := by
    rw [Fin.prod_univ_succ, rows_zero_apply]
    simp [rows_succ_apply]
  have hpad : (∏ p ∈ P, ∏ i, (padicNorm p (primeRows a c p i (fun j => (x j : ℚ))) : ℝ)) =
      (∏ p ∈ P, (padicNorm p (primeRows a c p 0 (fun j => (x j : ℚ))) : ℝ)) *
        ∏ j : Fin s, ∏ p ∈ P, (padicNorm p (x j.succ : ℚ) : ℝ) := by
    simp only [Fin.prod_univ_succ, primeRows, rows_succ_apply, prod_mul_distrib]
    congr 1
    exact prod_comm
  unfold subspacePlaceProduct
  rw [horig, hpad, mul_mul_mul_comm, ← prod_mul_distrib]
  have htail (j : Fin s) :
      |(x j.succ : ℝ)| * ∏ p ∈ P, (padicNorm p (x j.succ : ℚ) : ℝ) = 1 := by
    change |(((a : ℤ) ^ e j * (b : ℤ) ^ (m - e j) : ℤ) : ℝ)| * _ = _
    have hxj : x j.succ = (a : ℤ) ^ e j * (b : ℤ) ^ (m - e j) := rfl
    simp only [hxj, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      abs_of_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) a) _)
        (pow_nonneg (Nat.cast_nonneg (α := ℝ) b) _))]
    exact monomial_place_product ha hb _ _
  simp_rw [htail]
  rw [prod_const_one, mul_one]
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb)
  have hx₀ : |(x 0 : ℝ)| = (b : ℝ) ^ m * |(y : ℝ)| := by
    change |(((b : ℤ) ^ m * y : ℤ) : ℝ)| = _
    simp [abs_mul, abs_of_pos (pow_pos hbR _)]
  rw [hx₀]
  calc
    _ ≤ ((b : ℝ) ^ m * |(y : ℝ)|) * ((a : ℝ)⁻¹ ^ m * (b : ℝ)⁻¹ ^ m) :=
      mul_le_mul_of_nonneg_left (product_first_coordinate ha hb hc m y z e c h)
        (mul_nonneg (pow_nonneg hbR.le _) (abs_nonneg _))
    _ = _ := by
      rw [inv_pow (b : ℝ)]
      have hcancel := mul_inv_cancel₀ (pow_ne_zero m hbR.ne')
      calc
        _ = ((b : ℝ) ^ m * ((b : ℝ) ^ m)⁻¹) * (|(y : ℝ)| * (a : ℝ)⁻¹ ^ m) := by ring
        _ = _ := by rw [hcancel, one_mul]

private theorem exp_height_bound {a b β C : ℝ} {d : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hβ : 0 < β) (hC : 1 ≤ C) (hd : Real.log β < d * Real.log a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (l : ℕ) (H : ℝ), 0 < H →
      H ≤ C * (b ^ (d + 1)) ^ l →
      C * β ^ l * a⁻¹ ^ (d * l) ≤ C * C ^ ε * H ^ (-ε) := by
  let D := b ^ (d + 1)
  have hD : 1 < D := one_lt_pow₀ hb (by omega)
  have hDlog := Real.log_pos hD
  let ε := (d * Real.log a - Real.log β) / Real.log D
  have hε : 0 < ε := div_pos (sub_pos.mpr hd) hDlog
  have he : Real.log D * ε = d * Real.log a - Real.log β := by
    dsimp [ε]
    field_simp
  refine ⟨ε, hε, fun l H hH hHl => ?_⟩
  have hp : β ^ l * a⁻¹ ^ (d * l) = (D ^ l) ^ (-ε) := by
    rw [← Real.rpow_natCast β, ← Real.rpow_natCast a⁻¹,
      Real.rpow_def_of_pos hβ, Real.rpow_def_of_pos (inv_pos.mpr (zero_lt_one.trans ha)),
      Real.rpow_def_of_pos (pow_pos (zero_lt_one.trans hD) _),
      ← Real.exp_add, Real.log_inv, Real.log_pow, Nat.cast_mul]
    congr 1
    linear_combination (l : ℝ) * he
  rw [mul_assoc C, hp]
  calc
    _ = C * C ^ ε * (C * D ^ l) ^ (-ε) := by
      have hCpos : 0 < C := zero_lt_one.trans_le hC
      rw [Real.mul_rpow hCpos.le (pow_nonneg (zero_lt_one.trans hD).le _)]
      have hcancel : C ^ ε * C ^ (-ε) = 1 := by
        rw [← Real.rpow_add hCpos, add_neg_cancel, Real.rpow_zero]
      calc
        _ = C * (1 : ℝ) * (D ^ l) ^ (-ε) := by rw [mul_one]
        _ = _ := by rw [← hcancel]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hH hHl (neg_nonpos.mpr hε.le))
      (mul_nonneg (zero_le_one.trans hC) (Real.rpow_nonneg (zero_le_one.trans hC) _))

private def vectorHeight {n : ℕ} (x : Fin n → ℤ) : ℝ :=
  ((univ.sup fun j => (x j).natAbs : ℕ) : ℝ)

private theorem le_vectorHeight {n : ℕ} (x : Fin n → ℤ) (j : Fin n) :
    |(x j : ℝ)| ≤ vectorHeight x := by
  unfold vectorHeight
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact Nat.cast_le.mpr (Finset.le_sup (f := fun i => (x i).natAbs) (mem_univ j))

private theorem factor_height_le {n : ℕ} {x z : Fin n → ℤ} {g : ℕ}
    (hg : 0 < g) (hx : ∀ j, x j = (g : ℤ) * z j) : vectorHeight z ≤ vectorHeight x := by
  unfold vectorHeight
  apply Nat.cast_le.mpr (Finset.sup_le_iff.mpr fun j _ => ?_)
  have h := Finset.le_sup (f := fun j => (x j).natAbs) (mem_univ j)
  rw [hx j, Int.natAbs_mul, Int.natAbs_natCast] at h
  exact (Nat.le_mul_of_pos_left _ hg).trans h

private theorem orbitVector_height_le {s : ℕ} {a b d l : ℕ} (ha : 0 < a) (hab : a < b)
    {C : ℝ} (hC : 1 ≤ C) (y : ℤ) (e : Fin s → ℕ) (he : ∀ j, e j ≤ d * l)
    (hy : |(y : ℝ)| ≤ C * ((b : ℝ) / a) ^ l) :
    vectorHeight (orbitVector a b (d * l) y e) ≤ C * ((b : ℝ) ^ (d + 1)) ^ l := by
  have hbR : 1 ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
  have haR : 0 ≤ (a : ℝ) := Nat.cast_nonneg _
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab.le
  have hr : (b : ℝ) / a ≤ b := div_le_self (zero_le_one.trans hbR) (by exact_mod_cast ha)
  have hmul : C * ((b : ℝ) ^ (d + 1)) ^ l = C * ((b : ℝ) ^ (d * l) * (b : ℝ) ^ l) := by
    rw [pow_succ, mul_pow, pow_mul]
  unfold vectorHeight
  -- Replace the finite supremum by pointwise bounds on integer absolute values.
  have hpt (j : Fin (s + 1)) : |(orbitVector a b (d * l) y e j : ℝ)| ≤
      C * ((b : ℝ) ^ (d + 1)) ^ l := by
    refine Fin.cases ?_ (fun j => ?_) j
    · change |(((b : ℤ) ^ (d * l) * y : ℤ) : ℝ)| ≤ _
      push_cast
      rw [abs_mul, abs_of_nonneg (pow_nonneg (zero_le_one.trans hbR) _), hmul]
      have h := hy.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg (zero_le_one.trans hbR) haR) hr _) (zero_le_one.trans hC))
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left h (pow_nonneg (zero_le_one.trans hbR) _)
    · change |(((a : ℤ) ^ e j * (b : ℤ) ^ (d * l - e j) : ℤ) : ℝ)| ≤ _
      push_cast
      rw [abs_of_nonneg (by positivity), hmul]
      calc
        _ ≤ (b : ℝ) ^ e j * (b : ℝ) ^ (d * l - e j) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ haR habR _) (by positivity)
        _ = (b : ℝ) ^ (d * l) := by rw [← pow_add, Nat.add_sub_of_le (he j)]
        _ ≤ _ := (le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans hbR) _)
          (one_le_pow₀ hbR)).trans (le_mul_of_one_le_left (by positivity) hC)
  have hn (j : Fin (s + 1)) : ((orbitVector a b (d * l) y e j).natAbs : ℝ) ≤
      C * ((b : ℝ) ^ (d + 1)) ^ l := by
    have h := hpt j
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at h
    exact h
  change ((univ.sup fun j => (orbitVector a b (d * l) y e j).natAbs : ℕ) : ℝ) ≤ _
  apply (Nat.le_floor_iff (by positivity)).mp
  exact Finset.sup_le_iff.mpr fun j _ => Nat.le_floor (hn j)

private theorem monomial_eq {a b m i : ℕ} (hb : b ≠ 0) (hi : i ≤ m) :
    (b : ℚ) ^ m * ((a : ℚ) / b) ^ i = (a : ℚ) ^ i * (b : ℚ) ^ (m - i) := by
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  rw [div_pow, show (b : ℚ) ^ m = (b : ℚ) ^ (m - i) * (b : ℚ) ^ i by
    rw [← pow_add, Nat.sub_add_cancel hi]]
  field_simp

/-- A nonempty sparse orbit identity with diverging gaps cannot hold on
an infinite sequence of proportional windows. -/
theorem sparse_orbit_subspace_contradiction (subspace : External.SchlickeweiSubspaceTheorem)
    {a b d : ℕ} (ha : 1 < a) (hab : a < b) (hc : a.Coprime b)
    (hd : Real.log ((b : ℝ) / a) < d * Real.log a)
    (I : Finset ℕ) (hI : I.Nonempty) (c : ℕ → ℚ) (e : ℕ → ℕ → ℕ)
    (l : ℕ → ℕ) (y z : ℕ → ℤ) {C : ℝ} (hC : 1 ≤ C)
    (hy : Tendsto (fun n => |(y n : ℝ)|) atTop atTop)
    (hyb : ∀ n, |(y n : ℝ)| ≤ C * ((b : ℝ) / a) ^ l n)
    (hmono : ∀ n, Monotone (e n))
    (hgap : ∀ i ∈ I, ∀ j ∈ I, i < j → Tendsto (fun n => e n j - e n i) atTop atTop)
    (he : ∀ n j, j ∈ I → e n j ≤ d * l n)
    (hrel : ∀ n, ((a : ℚ) / b) ^ (d * l n) * (z n : ℚ) =
      (y n : ℚ) + ∑ j ∈ I, c j * ((a : ℚ) / b) ^ e n j) : False := by
  classical
  have ha₀ : a ≠ 0 := by omega
  have hb₀ : b ≠ 0 := by omega
  have hbr : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₀
  let s := I.card
  have hs : 0 < s := card_pos.mpr hI
  let f := I.orderEmbOfFin (rfl : I.card = s)
  let cc (j : Fin s) := c (f j)
  let ee (n : ℕ) (j : Fin s) := e n (f j)
  let P := a.primeFactors ∪ b.primeFactors
  let x (n : ℕ) := orbitVector a b (d * l n) (y n) (ee n)
  have hf (j : Fin s) : f j ∈ I := orderEmbOfFin_mem _ _ _
  have hx₀ (n : ℕ) : rows cc 0 (fun j => (x n j : ℚ)) =
      (a : ℚ) ^ (d * l n) * (z n : ℚ) := by
    have hn := congrArg ((b : ℚ) ^ (d * l n) * ·) (hrel n)
    have hmon (i : ℕ) (hi : i ∈ I) : (b : ℚ) ^ (d * l n) *
        (c i * ((a : ℚ) / b) ^ e n i) =
        c i * ((a : ℚ) ^ e n i * (b : ℚ) ^ (d * l n - e n i)) := by
      rw [mul_left_comm, monomial_eq hb₀ (he n i hi)]
    rw [mul_add, mul_sum, sum_congr rfl hmon] at hn
    have hlhs : (b : ℚ) ^ (d * l n) * (((a : ℚ) / b) ^ (d * l n) * (z n : ℚ)) =
        (a : ℚ) ^ (d * l n) * (z n : ℚ) := by
      rw [← mul_assoc, monomial_eq hb₀ le_rfl, Nat.sub_self, pow_zero, mul_one]
    rw [hlhs] at hn
    rw [rows_zero_apply]
    change ((↑((b : ℤ) ^ (d * l n) * y n) : ℚ) +
      ∑ j : Fin s, c (f j) * ((↑((a : ℤ) ^ ee n j * (b : ℤ) ^ (d * l n - ee n j)) : ℚ))) = _
    push_cast
    rw [← map_orderEmbOfFin_univ I (rfl : I.card = s), sum_map] at hn
    exact hn.symm
  have hm (n : ℕ) (j : Fin s) : x n j.succ ≠ 0 := by
    change (a : ℤ) ^ ee n j * (b : ℤ) ^ (d * l n - ee n j) ≠ 0
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr ha₀))
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr hb₀))
  let j₀ : Fin s := ⟨0, hs⟩
  have hp (p : ℕ) (hp : p ∈ P) : p.Prime := prime_union_is_prime hp
  have hprimitive (n : ℕ) := exists_primitive_factor (x n) ⟨j₀.succ, hm n j₀⟩
  choose g v hg hprim hfactor using hprimitive
  have hgP (n : ℕ) : (g n).primeFactors ⊆ P := by
    have hnat : a ^ ee n j₀ * b ^ (d * l n - ee n j₀) =
        g n * (v n j₀.succ).natAbs := by
      simpa only [x, orbitVector, Fin.cons_succ, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
        using congrArg Int.natAbs (hfactor n j₀.succ)
    have hdiv : g n ∣ a ^ ee n j₀ * b ^ (d * l n - ee n j₀) := ⟨_, hnat⟩
    intro p hp'
    obtain ⟨hpp, hpg, _⟩ := Nat.mem_primeFactors.mp hp'
    rcases hpp.dvd_mul.mp (hpg.trans hdiv) with hh | hh
    · exact mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hpp, hpp.dvd_of_dvd_pow hh, ha₀⟩)
    · exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpp, hpp.dvd_of_dvd_pow hh, hb₀⟩)
  have hβ : (0 : ℝ) < (b : ℝ) / a := div_pos (by exact_mod_cast (show 0 < b by omega))
    (by exact_mod_cast (show 0 < a by omega))
  obtain ⟨ε, hε, hbound⟩ := exp_height_bound (by exact_mod_cast ha)
    (show (1 : ℝ) < b by exact_mod_cast ha.trans hab) hβ hC hd
  have hCε : 0 < C * C ^ ε :=
    mul_pos (zero_lt_one.trans_le hC) (Real.rpow_pos_of_pos (zero_lt_one.trans_le hC) _)
  obtain ⟨forms, hforms, hcover⟩ := subspace (s + 1) (by omega) P hp
    (rows 0) (primeRows a cc) (rows_independent 0) (fun _ _ => rows_independent _) _ ε hCε hε
  have hann (n : ℕ) : ∃ L ∈ forms, L (fun j => (x n j : ℚ)) = 0 := by
    have hvne : v n j₀.succ ≠ 0 := by
      intro h
      exact hm n j₀ (by rw [hfactor, h, mul_zero])
    have hpos : 0 < vectorHeight (v n) :=
      (abs_pos.mpr (Int.cast_ne_zero.mpr hvne)).trans_le (le_vectorHeight _ _)
    have hheight := (factor_height_le (hg n) (hfactor n)).trans
      (orbitVector_height_le (Nat.pos_of_ne_zero ha₀) hab (l := l n) (d := d) hC _
        (ee n) (fun j => he n _ (hf j)) (hyb n))
    have hle : subspacePlaceProduct P (rows 0) (primeRows a cc) (v n) ≤
        C * C ^ ε * vectorHeight (v n) ^ (-ε) := by
      rw [← subspacePlaceProduct_of_factor P hp (rows 0) (primeRows a cc) (hg n) (hgP n)
        (hfactor n)]
      apply (product_orbitVector ha₀ hb₀ hc _ _ _ _ _ (hx₀ n)).trans
      exact (mul_le_mul_of_nonneg_right (hyb n) (by positivity)).trans
        (hbound (l n) _ hpos hheight)
    obtain ⟨L, hL, hz⟩ := hcover (v n) (hprim n) hle
    change L (fun j => (v n j : ℚ)) = 0 at hz
    refine ⟨L, hL, ?_⟩
    have hxf : (fun j => (x n j : ℚ)) = (g n : ℚ) • (fun j => (v n j : ℚ)) := by
      ext j
      simp [hfactor, smul_eq_mul]
    rw [hxf, map_smul, hz, smul_zero]
  have hfreq : ∃ᶠ n : ℕ in atTop, ∃ L ∈ forms, L (fun j => (x n j : ℚ)) = 0 :=
    (Eventually.of_forall hann).frequently
  obtain ⟨L, hL, hzero⟩ := (frequently_exists_finset forms).mp hfreq
  obtain ⟨u, hu, hu'⟩ := extraction_of_frequently_atTop hzero
  let k (j : Fin (s + 1)) := L (Pi.single j 1)
  let kj (i : ℕ) : ℝ := if h : i ∈ I then (k ((I.orderIsoOfFin rfl).symm ⟨i, h⟩).succ : ℝ) else 0
  have hcoeff (j : Fin s) : kj (f j) = (k j.succ : ℝ) := by
    have h : (⟨f j, hf j⟩ : I) = I.orderIsoOfFin rfl j :=
      Subtype.ext (coe_orderIsoOfFin_apply _ _ _).symm
    simp only [kj, dif_pos (hf j), h, OrderIso.symm_apply_apply]
  have heq (n : ℕ) : (k 0 : ℝ) * (y (u n) : ℝ) +
      ∑ j ∈ I, kj j * ((a : ℝ) / b) ^ e (u n) j = 0 := by
    have hn := hu' n
    rw [apply_eq_sum_coordinates, Fin.sum_univ_succ] at hn
    have hn' : (b : ℚ) ^ (d * l (u n)) * (k 0 * (y (u n) : ℚ) +
        ∑ j : Fin s, k j.succ * ((a : ℚ) / b) ^ ee (u n) j) = 0 := by
      rw [mul_add, mul_sum]
      convert hn using 1
      · congr 1
        · change _ = k 0 * (((b : ℤ) ^ (d * l (u n)) * y (u n) : ℤ) : ℚ)
          push_cast
          ring
        · refine sum_congr rfl fun j _ => ?_
          rw [mul_left_comm, monomial_eq hb₀ (he _ _ (hf j))]
          change _ = k j.succ * (((a : ℤ) ^ ee (u n) j *
            (b : ℤ) ^ (d * l (u n) - ee (u n) j) : ℤ) : ℚ)
          push_cast
          rfl
    have hs' := (mul_eq_zero.mp hn').resolve_left (pow_ne_zero _ hbr)
    rw [← map_orderEmbOfFin_univ I (rfl : I.card = s), sum_map]
    change (k 0 : ℝ) * (y (u n) : ℝ) +
      ∑ j : Fin s, kj (f j) * ((a : ℝ) / b) ^ ee (u n) j = 0
    simp_rw [hcoeff]
    have hc := congrArg (fun r : ℚ => (r : ℝ)) hs'
    push_cast at hc
    exact hc
  have har : (0 : ℝ) < (a : ℝ) / b := div_pos (by exact_mod_cast (show 0 < a by omega))
    (by exact_mod_cast (show 0 < b by omega))
  have har' : (a : ℝ) / b < 1 := (div_lt_one (by exact_mod_cast (show 0 < b by omega))).mpr
    (by exact_mod_cast hab)
  obtain ⟨hzero₀, hzero'⟩ := sparse_orbit_relation_trivial har har' I (k 0 : ℝ) kj
    (fun n => (y (u n) : ℝ)) (e ∘ u) (hy.comp hu.tendsto_atTop) (fun n => hmono (u n))
    (fun i hi j hj hij => (hgap i hi j hj hij).comp hu.tendsto_atTop)
    (Eventually.of_forall heq)
  have hker (j : Fin (s + 1)) : k j = 0 := by
    refine Fin.cases (by exact_mod_cast hzero₀) (fun j => ?_) j
    specialize hzero' (f j) (hf j)
    rw [hcoeff] at hzero'
    exact_mod_cast hzero'
  apply hforms L hL
  apply LinearMap.ext
  intro w
  rw [LinearMap.zero_apply, apply_eq_sum_coordinates]
  change (∑ j, k j * w j) = 0
  simp [hker]

end RationalSelfSimilarMeasures.RoundedOrbit
