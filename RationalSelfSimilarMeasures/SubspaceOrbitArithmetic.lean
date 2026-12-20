import RationalSelfSimilarMeasures.ExternalResults
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-! Integer normalization and the product formula needed for §6.1. -/

open Finset

namespace RationalSelfSimilarMeasures.RoundedOrbit

/-- The finite-place product for a positive integer whose prime factors
are all in the specified finite set. -/
theorem prod_padicNorm_nat_eq_inv (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    {k : ℕ} (hk : k ≠ 0) (hsub : k.primeFactors ⊆ P) :
    (∏ p ∈ P, (padicNorm p (k : ℚ) : ℝ)) = (k : ℝ)⁻¹ := by
  have hprod : (∏ p ∈ k.primeFactors, (p : ℝ) ^ k.factorization p) = k := by
    exact_mod_cast Nat.prod_factorization_pow_eq_self hk
  have hone (p : ℕ) (hp : p ∈ P) (hpk : p ∉ k.primeFactors) : padicNorm p (k : ℚ) = 1 := by
    let : Fact (Nat.Prime p) := ⟨hP p hp⟩
    exact (padicNorm.nat_eq_one_iff k).mpr
      (fun hd => hpk (Nat.mem_primeFactors.mpr ⟨hP p hp, hd, hk⟩))
  rw [← Finset.prod_subset hsub (fun p hp hpk => by simp [hone p hp hpk])]
  calc
    _ = ∏ p ∈ k.primeFactors, ((p : ℝ) ^ k.factorization p)⁻¹ := by
      refine prod_congr rfl fun p hp => ?_
      rw [padicNorm.eq_zpow_of_nonzero (Nat.cast_ne_zero.mpr hk), Rat.cast_zpow,
        Rat.cast_natCast, padicValRat.of_nat, zpow_neg, zpow_natCast, Nat.factorization_def _
          (hP p (hsub hp))]
    _ = _ := by rw [prod_inv_distrib, hprod]

/-- Dividing all coordinates by the gcd gives a primitive integer vector. -/
theorem exists_primitive_factor {ι : Type*} [Fintype ι] (x : ι → ℤ) (hx : ∃ j, x j ≠ 0) :
    ∃ (g : ℕ) (z : ι → ℤ), 0 < g ∧
      (univ.gcd (fun j => (z j).natAbs) = 1) ∧ ∀ j, x j = (g : ℤ) * z j := by
  classical
  let g := univ.gcd (fun j => (x j).natAbs)
  have hgcd (j : ι) : g ∣ (x j).natAbs := gcd_dvd (mem_univ j)
  have hg : 0 < g := by
    obtain ⟨j, hj⟩ := hx
    apply Nat.pos_of_ne_zero
    intro h
    have hdiv := hgcd j
    rw [h, zero_dvd_iff, Int.natAbs_eq_zero] at hdiv
    exact hj hdiv
  have hdiv (j : ι) : (g : ℤ) ∣ x j := by
    rw [← Int.natAbs_dvd_natAbs]
    simpa only [Int.natAbs_natCast] using hgcd j
  choose z hz using hdiv
  have hg' : g = g * univ.gcd (fun j => (z j).natAbs) := by
    conv_lhs => unfold g
    simp_rw [hz, Int.natAbs_mul, Int.natAbs_natCast, Finset.gcd_mul_left, normalize_eq]
  refine ⟨g, z, hg, ?_, hz⟩
  exact Nat.eq_of_mul_eq_mul_left hg (hg'.symm.trans (mul_one g).symm)

theorem padicNorm_pow_cast {p : ℕ} [Fact p.Prime] (x : ℚ) (m : ℕ) :
    (padicNorm p (x ^ m) : ℝ) = (padicNorm p x : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m hm => simp [pow_succ, hm]

theorem padicNorm_mul_cast {p : ℕ} [Fact p.Prime] (x y : ℚ) :
    (padicNorm p (x * y) : ℝ) = (padicNorm p x : ℝ) * (padicNorm p y : ℝ) := by
  rw [padicNorm.mul, Rat.cast_mul]

/-- The archimedean and selected finite places of a monomial in the two
bases cancel exactly. -/
theorem monomial_place_product {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (i j : ℕ) :
    ((a : ℝ) ^ i * (b : ℝ) ^ j) *
      ∏ p ∈ a.primeFactors ∪ b.primeFactors,
        (padicNorm p ((a : ℚ) ^ i * (b : ℚ) ^ j) : ℝ) = 1 := by
  let P := a.primeFactors ∪ b.primeFactors
  have hP (p : ℕ) (hp : p ∈ P) : Nat.Prime p := by
    rcases mem_union.mp hp with hp | hp <;> exact Nat.prime_of_mem_primeFactors hp
  have he : (∏ p ∈ P, (padicNorm p ((a : ℚ) ^ i * (b : ℚ) ^ j) : ℝ)) =
      (∏ p ∈ P, (padicNorm p (a : ℚ) : ℝ)) ^ i *
        (∏ p ∈ P, (padicNorm p (b : ℚ) : ℝ)) ^ j := by
    rw [← prod_pow, ← prod_pow, ← prod_mul_distrib]
    exact prod_congr rfl fun p hp => by
      let : Fact p.Prime := ⟨hP p hp⟩
      rw [padicNorm_mul_cast, padicNorm_pow_cast, padicNorm_pow_cast]
  change ((a : ℝ) ^ i * (b : ℝ) ^ j) * _ = 1
  rw [he, prod_padicNorm_nat_eq_inv P hP ha subset_union_left,
    prod_padicNorm_nat_eq_inv P hP hb subset_union_right, inv_pow, inv_pow, ← mul_inv]
  exact mul_inv_cancel₀ (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr ha))
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr hb)))

/-- Product over the infinite place and the designated prime places. -/
noncomputable def subspacePlaceProduct {n : ℕ} (P : Finset ℕ)
    (A : Fin n → (Fin n → ℚ) →ₗ[ℚ] ℚ) (B : ℕ → Fin n → (Fin n → ℚ) →ₗ[ℚ] ℚ)
    (x : Fin n → ℤ) : ℝ :=
  (∏ j, |(A j (fun i => (x i : ℚ)) : ℝ)|) *
    ∏ p ∈ P, ∏ j, (padicNorm p (B p j (fun i => (x i : ℚ))) : ℝ)

/-- Scaling by an integer supported on the chosen primes preserves the
product of all the linear forms across the chosen places. -/
theorem subspacePlaceProduct_of_factor {n : ℕ} (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (A : Fin n → (Fin n → ℚ) →ₗ[ℚ] ℚ) (B : ℕ → Fin n → (Fin n → ℚ) →ₗ[ℚ] ℚ)
    {g : ℕ} (hg : 0 < g) (hsub : g.primeFactors ⊆ P) {x z : Fin n → ℤ}
    (hx : ∀ j, x j = (g : ℤ) * z j) :
    subspacePlaceProduct P A B x = subspacePlaceProduct P A B z := by
  have hxQ : (fun j => (x j : ℚ)) = (g : ℚ) • (fun j => (z j : ℚ)) := by
    ext j
    simp [hx, smul_eq_mul]
  unfold subspacePlaceProduct
  rw [hxQ]
  have hA : (∏ j, |(A j ((g : ℚ) • fun j => (z j : ℚ)) : ℝ)|) =
      (g : ℝ) ^ n * ∏ j, |(A j (fun j => (z j : ℚ)) : ℝ)| := by
    simp only [map_smul, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) g), prod_mul_distrib, prod_const, card_univ,
      Fintype.card_fin]
  have hB : (∏ p ∈ P, ∏ j, (padicNorm p (B p j ((g : ℚ) • fun j => (z j : ℚ))) : ℝ)) =
      (∏ p ∈ P, (padicNorm p (g : ℚ) : ℝ)) ^ n *
        ∏ p ∈ P, ∏ j, (padicNorm p (B p j (fun j => (z j : ℚ))) : ℝ) := by
    rw [← prod_pow, ← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    let : Fact p.Prime := ⟨hP p hp⟩
    simp only [map_smul, smul_eq_mul, padicNorm_mul_cast, prod_mul_distrib, prod_const,
      card_univ, Fintype.card_fin]
  rw [hA, hB]
  have hfactor : (g : ℝ) ^ n * (∏ p ∈ P, (padicNorm p (g : ℚ) : ℝ)) ^ n = 1 := by
    rw [← mul_pow, prod_padicNorm_nat_eq_inv P hP hg.ne' hsub,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hg.ne'), one_pow]
  rw [mul_mul_mul_comm, hfactor, one_mul]

end RationalSelfSimilarMeasures.RoundedOrbit
