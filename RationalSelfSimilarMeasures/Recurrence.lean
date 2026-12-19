import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The algebraic contradiction at the end of §3.5. -/

open Finset Polynomial

namespace RationalSelfSimilarMeasures

private theorem sum_shift_sub (v : ℕ → ℝ) (N i : ℕ) :
    (∑ j ∈ range N, (v (j + i) - v j)) = ∑ j ∈ range i, (v (j + N) - v j) := by
  simp only [sum_sub_distrib]
  have h := (sum_range_add v N i).symm.trans
    ((congrArg (fun k => ∑ j ∈ range k, v j) (Nat.add_comm N i)).trans
      (sum_range_add v i N))
  simp only [Nat.add_comm N, Nat.add_comm i] at h
  linarith

/-- A recurrence polynomial vanishes at the growth base if the sequence lies
between two positive multiples of a geometric sequence. This uses bounded
differences of shifted partial sums and does not require convergence of ratios. -/
theorem aeval_eq_zero_of_geometric_bounds (P : ℤ[X]) (N : ℕ → ℝ)
    {β c C : ℝ} (hb : 0 < β) (hc : 0 < c)
    (hlo : ∀ n, c * β ^ n ≤ N n) (hhi : ∀ n, N n ≤ C * β ^ n)
    (hrec : ∀ n, ∑ i ∈ range (P.natDegree + 1), (P.coeff i : ℝ) * N (n + i) = 0) :
    aeval β P = 0 := by
  let v (n : ℕ) := N n / β ^ n
  have hvlo (n : ℕ) : c ≤ v n := (le_div_iff₀ (pow_pos hb _)).2 (hlo n)
  have hvhi (n : ℕ) : v n ≤ C := (div_le_iff₀ (pow_pos hb _)).2 (hhi n)
  have hvabs (n : ℕ) : |v n| ≤ C := by
    rw [abs_of_pos (hc.trans_le (hvlo n))]
    exact hvhi n
  let a (i : ℕ) := (P.coeff i : ℝ) * β ^ i
  let J := range (P.natDegree + 1)
  have haeval : aeval β P = ∑ i ∈ J, a i := by
    simp only [aeval_eq_sum_range, zsmul_eq_mul, J, a]
  have hvrec (n : ℕ) : ∑ i ∈ J, a i * v (n + i) = 0 := by
    calc
      _ = (∑ i ∈ J, (P.coeff i : ℝ) * N (n + i)) / β ^ n := by
        rw [div_eq_mul_inv, sum_mul]
        refine sum_congr rfl fun i _ => ?_
        dsimp [a, v]
        rw [pow_add]
        field_simp [(pow_pos hb i).ne', (pow_pos hb n).ne']
      _ = 0 := by rw [hrec, zero_div]
  have hbound (m i : ℕ) : |∑ j ∈ range m, (v (j + i) - v j)| ≤ (i : ℝ) * (2 * C) := by
    rw [sum_shift_sub]
    calc
      _ ≤ ∑ j ∈ range i, |v (j + m) - v j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ range i, 2 * C :=
        sum_le_sum fun j _ => (abs_sub _ _).trans (by linarith [hvabs (j + m), hvabs j])
      _ = _ := by simp
  let B := ∑ i ∈ J, |a i| * ((i : ℝ) * (2 * C))
  have hcoef (m : ℕ) :
      -(∑ i ∈ J, a i) * (∑ j ∈ range m, v j) =
        ∑ i ∈ J, a i * ∑ j ∈ range m, (v (j + i) - v j) := by
    simp only [mul_sum, mul_sub, sum_sub_distrib]
    have hz :
        ∑ i ∈ J, ∑ j ∈ range m, a i * v (j + i) = 0 := by
      rw [sum_comm]
      simp_rw [hvrec, sum_const_zero]
    rw [hz, zero_sub, sum_comm (s := J) (t := range m)]
    simp only [neg_mul, sum_mul, sum_neg_distrib]
  by_contra hne
  rw [haeval] at hne
  let K := |∑ i ∈ J, a i| * c
  have hK : 0 < K := mul_pos (abs_pos.mpr hne) hc
  obtain ⟨m, hm⟩ := exists_nat_gt (B / K)
  have hupper : K * m ≤ B := by
    calc
      K * m = |∑ i ∈ J, a i| * ((m : ℝ) * c) := by dsimp [K]; ring
      _ ≤ |∑ i ∈ J, a i| * (∑ j ∈ range m, v j) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        simpa using (sum_le_sum (s := range m) (fun j _ => hvlo j))
      _ = |-(∑ i ∈ J, a i) * (∑ j ∈ range m, v j)| := by
        rw [abs_mul, abs_neg, abs_of_nonneg (sum_nonneg fun j _ => (hvlo j).trans' hc.le)]
      _ ≤ B := by
        rw [hcoef]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hbound m i) (abs_nonneg _)
  exact (not_lt_of_ge hupper) (by simpa [mul_comm] using (div_lt_iff₀ hK).mp hm)

/-- The geometric two-sided bound in (5) is impossible for a sequence satisfying
a monic integer recurrence when the reduced growth base `b/a` is noninteger. -/
theorem no_monic_recurrence_at_noninteger_base {a b : ℕ} (ha : 1 < a) (hb : a < b)
    (hab : a.Coprime b) (P : ℤ[X]) (hm : P.Monic) (N : ℕ → ℝ) {c C : ℝ} (hc : 0 < c)
    (hlo : ∀ n, c * ((b : ℝ) / a) ^ n ≤ N n)
    (hhi : ∀ n, N n ≤ C * ((b : ℝ) / a) ^ n)
    (hrec : ∀ n, ∑ i ∈ range (P.natDegree + 1), (P.coeff i : ℝ) * N (n + i) = 0) :
    False := by
  have ha0 : 0 < a := Nat.zero_lt_of_lt ha
  have hb0 : 0 < b := ha0.trans hb
  have hp := aeval_eq_zero_of_geometric_bounds P N
    (div_pos (Nat.cast_pos.mpr hb0) (Nat.cast_pos.mpr ha0)) hc hlo hhi hrec
  have hrat : aeval ((b : ℚ) / a) P = 0 := by
    rw [aeval_eq_sum_range] at hp ⊢
    simp only [zsmul_eq_mul] at hp ⊢
    have hcast : ((∑ i ∈ range (P.natDegree + 1),
        (P.coeff i : ℚ) * ((b : ℚ) / a) ^ i : ℚ) : ℝ) = 0 := by
      push_cast
      exact hp
    exact_mod_cast hcast
  obtain ⟨k, hk, _⟩ := exists_integer_of_is_root_of_monic hm hrat
  have hk' : (b : ℚ) / a = (k : ℚ) := hk
  have heq : (b : ℤ) = k * (a : ℤ) := by
    exact_mod_cast (div_eq_iff (Nat.cast_ne_zero.mpr ha0.ne')).mp hk'
  have had : (a : ℤ) ∣ (b : ℤ) := heq.symm ▸ dvd_mul_left _ _
  have haa : a ∣ b := Int.natCast_dvd_natCast.mp had
  have h1 : a = 1 := Nat.dvd_one.mp (hab ▸ Nat.dvd_gcd (dvd_refl a) haa)
  omega

/-- The contradiction applies to any integer linear functional of the powers
of an integer matrix, in particular the start-to-accept path count of a DFA. -/
theorem no_matrix_power_counts_at_noninteger_base {σ : Type*} [Fintype σ] [DecidableEq σ]
    {a b : ℕ} (ha : 1 < a) (hb : a < b) (hab : a.Coprime b)
    (M : Matrix σ σ ℤ) (count : Matrix σ σ ℤ →ₗ[ℤ] ℤ)
    {c C : ℝ} (hc : 0 < c)
    (hlo : ∀ n : ℕ, c * ((b : ℝ) / a) ^ n ≤ (count (M ^ n) : ℝ))
    (hhi : ∀ n : ℕ, (count (M ^ n) : ℝ) ≤ C * ((b : ℝ) / a) ^ n) :
    False := by
  refine no_monic_recurrence_at_noninteger_base ha hb hab M.charpoly M.charpoly_monic
    (fun n => (count (M ^ n) : ℝ)) hc hlo hhi fun n => ?_
  have hM := M.aeval_self_charpoly
  rw [aeval_eq_sum_range] at hM
  have hrec := congrArg (fun X : Matrix σ σ ℤ => count (M ^ n * X)) hM
  simp only [mul_sum, Matrix.mul_smul, map_sum, map_smul,
    ← pow_add, mul_zero, map_zero] at hrec
  simp only [zsmul_eq_mul] at hrec
  exact_mod_cast hrec

end RationalSelfSimilarMeasures
