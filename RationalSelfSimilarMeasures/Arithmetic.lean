import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Arithmetic used in Sections 3.1, 3.3, 8.1 and 15.2. -/

open scoped BigOperators

namespace RationalSelfSimilarMeasures

/-- Rationals with a denominator dividing some power of `b`. -/
def InversePowers (b : ℕ) (x : ℚ) : Prop :=
  ∃ (m : ℕ) (w : ℤ), x = (w : ℚ) / (b : ℚ) ^ m

/-- For coprime `a,b`, the intersection of the two localized integer lattices is integral. -/
theorem exists_int_of_inversePowers_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : a.Coprime b) {x : ℚ} (hax : InversePowers a x) (hbx : InversePowers b x) :
    ∃ k : ℤ, x = k := by
  obtain ⟨m, u, rfl⟩ := hax
  obtain ⟨n, v, huv⟩ := hbx
  have haQ : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have he : u * (b : ℤ) ^ n = v * (a : ℤ) ^ m := by
    have := (div_eq_div_iff (pow_ne_zero m haQ) (pow_ne_zero n hbQ)).mp huv
    exact_mod_cast this
  have hcop : IsCoprime ((a : ℤ) ^ m) ((b : ℤ) ^ n) := hc.isCoprime.pow
  have hd : (a : ℤ) ^ m ∣ u := hcop.dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_left _ _)
  obtain ⟨k, hk⟩ := hd
  refine ⟨k, ?_⟩
  rw [hk, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  field_simp

/-- The denominator of a sum of `n` integer digits at ratio `a/b` divides
`b^(n-1)`. The empty sum is included. -/
theorem exists_prefix_numerator {a b : ℕ} (hb : b ≠ 0) {n : ℕ} (d : Fin n → ℤ) :
    ∃ z : ℤ, (∑ j : Fin n, ((a : ℚ) / b) ^ j.val * (d j : ℚ)) =
      (z : ℚ) / (b : ℚ) ^ (n - 1) := by
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  refine ⟨∑ j : Fin n, (a : ℤ) ^ j.val * (b : ℤ) ^ (n - 1 - j.val) * d j, ?_⟩
  rw [eq_div_iff (pow_ne_zero _ hbQ), Finset.sum_mul, Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : j.val ≤ n - 1 := by have := j.isLt; omega
  have hpow : (b : ℚ) ^ (n - 1) = (b : ℚ) ^ (n - 1 - j.val) * (b : ℚ) ^ j.val := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  rw [div_pow, hpow]
  push_cast
  field_simp

/-- If a difference of two length-`n` block values is canceled by a later tail,
then that tail is an integer multiple of `b^(g+1)`. Here `g` is the gap length. -/
theorem tail_is_multiple_of_gap {a b n g : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : a.Coprime b) (hn : 0 < n) {z : ℤ} {tail : ℚ}
    (ht : InversePowers b tail)
    (he : (z : ℚ) / (b : ℚ) ^ (n - 1) = ((a : ℚ) / b) ^ (n + g) * tail) :
    ∃ k : ℤ, tail = (k : ℚ) * (b : ℚ) ^ (g + 1) := by
  have haQ : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have he' : tail = (z : ℚ) * (b : ℚ) ^ (g + 1) / (a : ℚ) ^ (n + g) := by
    rw [eq_div_iff (pow_ne_zero _ haQ)]
    have hbpow : (b : ℚ) ^ (n + g) = (b : ℚ) ^ (n - 1) * (b : ℚ) ^ (g + 1) := by
      rw [← pow_add]
      congr 1
      omega
    calc
      tail * (a : ℚ) ^ (n + g) =
          (((a : ℚ) / b) ^ (n + g) * tail) * (b : ℚ) ^ (n + g) := by
        rw [div_pow]
        field_simp
      _ = (z : ℚ) * (b : ℚ) ^ (g + 1) := by
        rw [← he, hbpow]
        field_simp
  have hta : InversePowers a tail := by
    refine ⟨n + g, z * (b : ℤ) ^ (g + 1), ?_⟩
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_natCast] using he'
  obtain ⟨t, ht'⟩ := exists_int_of_inversePowers_of_coprime ha hb hc hta ht
  have hint : z * (b : ℤ) ^ (g + 1) = t * (a : ℤ) ^ (n + g) := by
    rw [ht', eq_div_iff (pow_ne_zero _ haQ)] at he'
    exact_mod_cast he'.symm
  have hcop : IsCoprime ((a : ℤ) ^ (n + g)) ((b : ℤ) ^ (g + 1)) := hc.isCoprime.pow
  obtain ⟨k, hk⟩ := hcop.dvd_of_dvd_mul_right (hint.symm ▸ dvd_mul_left _ _)
  refine ⟨k, ?_⟩
  rw [he', hk]
  push_cast
  field_simp

/-- The gap prevents cancellation when the remaining tail is smaller than `b^(g+1)`.
This applies to differences of aggregated block values, independently of collisions
between the words inside a block. -/
theorem block_eq_of_tail_cancellation {a b n g : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : a.Coprime b) (hn : 0 < n) {z : ℤ} {tail : ℚ}
    (ht : InversePowers b tail) (hsize : |tail| < (b : ℚ) ^ (g + 1))
    (he : (z : ℚ) / (b : ℚ) ^ (n - 1) = ((a : ℚ) / b) ^ (n + g) * tail) :
    z = 0 := by
  have hbpos : 0 < (b : ℚ) ^ (g + 1) := pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb)) _
  obtain ⟨k, hk⟩ := tail_is_multiple_of_gap ha hb hc hn ht he
  have hk0 : k = 0 := by
    rw [hk, abs_mul, abs_of_pos hbpos, mul_lt_iff_lt_one_left hbpos] at hsize
    have hkabs : |k| < 1 := by exact_mod_cast hsize
    obtain ⟨hl, hr⟩ := abs_lt.mp hkabs
    omega
  rw [hk, hk0, Int.cast_zero, zero_mul, mul_zero] at he
  exact_mod_cast (div_eq_zero_iff.mp he).resolve_right
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr hb))

/-- Finite geometrically weighted sum of a list of rational values. -/
def blockSum (r : ℚ) : List ℚ → ℚ
  | [] => 0
  | x :: xs => x + r * blockSum r xs

private theorem inversePowers_add {b : ℕ} (hb : b ≠ 0) {x y : ℚ}
    (hx : InversePowers b x) (hy : InversePowers b y) : InversePowers b (x + y) := by
  obtain ⟨m, u, rfl⟩ := hx
  obtain ⟨n, v, rfl⟩ := hy
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  refine ⟨m + n, u * (b : ℤ) ^ n + v * (b : ℤ) ^ m, ?_⟩
  push_cast
  rw [pow_add]
  field_simp

private theorem inversePowers_mul {b : ℕ} {x y : ℚ}
    (hx : InversePowers b x) (hy : InversePowers b y) : InversePowers b (x * y) := by
  obtain ⟨m, u, rfl⟩ := hx
  obtain ⟨n, v, rfl⟩ := hy
  exact ⟨m + n, u * v, by rw [Int.cast_mul, pow_add, div_mul_div_comm]⟩

private theorem blockSum_inversePowers {a b : ℕ} (hb : b ≠ 0) (k : ℕ)
    (w : List ℚ) (hw : ∀ x ∈ w, InversePowers b x) :
    InversePowers b (blockSum (((a : ℚ) / b) ^ k) w) := by
  induction w with
  | nil => exact ⟨0, 0, by simp [blockSum]⟩
  | cons x w ih =>
    apply inversePowers_add hb (hw x (by simp))
    apply inversePowers_mul
    · exact ⟨k, (a : ℤ) ^ k, by rw [div_pow, Int.cast_pow, Int.cast_natCast]⟩
    · exact ih fun y hy => hw y (List.mem_cons_of_mem _ hy)

private theorem inversePowers_sub {b : ℕ} (hb : b ≠ 0) {x y : ℚ}
    (hx : InversePowers b x) (hy : InversePowers b y) : InversePowers b (x - y) := by
  obtain ⟨m, w, hw⟩ := hy
  rw [sub_eq_add_neg]
  exact inversePowers_add hb hx ⟨m, -w, by rw [hw, Int.cast_neg, neg_div]⟩

/-- Two equal full sums with an integral digit alphabet leave the same prefix
residue modulo the contraction to the power of the prefix length (Section 3.3).
The prefix numerator uses denominator `b^(n-1)`; each tail may have a different
length and may be any value in the localization at `b`. -/
theorem prefix_residue_of_equal_sums {a b n : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : a.Coprime b) {u v : ℤ} {x y : ℚ} (hx : InversePowers b x)
    (hy : InversePowers b y)
    (he : (u : ℚ) / (b : ℚ) ^ (n - 1) + ((a : ℚ) / b) ^ n * x =
      (v : ℚ) / (b : ℚ) ^ (n - 1) + ((a : ℚ) / b) ^ n * y) :
    ∃ k : ℤ, (u : ℚ) / (b : ℚ) ^ (n - 1) - (v : ℚ) / (b : ℚ) ^ (n - 1) =
      ((a : ℚ) / b) ^ n * (k : ℚ) := by
  cases n with
  | zero =>
    exact ⟨u - v, by simp⟩
  | succ n =>
    have he' : ((u - v : ℤ) : ℚ) / (b : ℚ) ^ (n + 1 - 1) =
        ((a : ℚ) / b) ^ (n + 1) * (y - x) := by
      rw [Int.cast_sub, sub_div, mul_sub]
      linear_combination he
    obtain ⟨k, hk⟩ := tail_is_multiple_of_gap (g := 0) ha hb hc (Nat.succ_pos n)
      (inversePowers_sub hb hy hx) (by simpa only [add_zero] using he')
    refine ⟨k * (b : ℤ), ?_⟩
    rw [← sub_div, ← Int.cast_sub, he', hk]
    push_cast
    simp

private theorem abs_blockSum_sub_le {r B : ℚ} (hr : 0 ≤ r)
    (hB : 0 ≤ B) (u v : List ℚ) (hn : u.length = v.length)
    (hd : ∀ x ∈ u, ∀ y ∈ v, |x - y| ≤ (1 - r) * B) :
    |blockSum r u - blockSum r v| ≤ B := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [blockSum]
  | cons x u ih =>
    cases v with
    | nil => simp at hn
    | cons y v =>
      have htail := ih v (by simpa using hn)
        (fun a ha b hb => hd a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      simp only [blockSum]
      rw [show x + r * blockSum r u - (y + r * blockSum r v) =
        (x - y) + r * (blockSum r u - blockSum r v) by ring]
      calc
        _ ≤ |x - y| + |r * (blockSum r u - blockSum r v)| := abs_add_le _ _
        _ ≤ (1 - r) * B + r * B := by
          rw [abs_mul, abs_of_nonneg hr]
          exact add_le_add (hd x (by simp) y (by simp)) (mul_le_mul_of_nonneg_left htail hr)
        _ = B := by ring

/-- After aggregation inside blocks, two different block-value lists of the
same length cannot coincide. `D` may contain the union of the two masks' supports.
The single-block diameter hypothesis gives the required bound for every tail. -/
theorem blockSum_injective_of_gap {a b n g : ℕ} (ha : a ≠ 0) (hb : a < b)
    (hc : a.Coprime b) (hn : 0 < n) (D : Set ℚ) {B : ℚ}
    (hB : 0 ≤ B) (hgap : B < (b : ℚ) ^ (g + 1))
    (hden : ∀ x ∈ D, ∃ z : ℤ, x = (z : ℚ) / (b : ℚ) ^ (n - 1))
    (hdiameter : ∀ x ∈ D, ∀ y ∈ D,
      |x - y| ≤ (1 - ((a : ℚ) / b) ^ (n + g)) * B)
    {u v : List ℚ} (hlen : u.length = v.length) (hu : ∀ x ∈ u, x ∈ D)
    (hv : ∀ y ∈ v, y ∈ D)
    (he : blockSum (((a : ℚ) / b) ^ (n + g)) u =
      blockSum (((a : ℚ) / b) ^ (n + g)) v) : u = v := by
  have hb0 : b ≠ 0 := (Nat.zero_lt_of_lt hb).ne'
  let r := ((a : ℚ) / b) ^ (n + g)
  have hr : 0 < r := pow_pos (div_pos (by exact_mod_cast Nat.pos_of_ne_zero ha)
    (by exact_mod_cast Nat.pos_of_ne_zero hb0)) _
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons x u ih =>
    cases v with
    | nil => simp at hlen
    | cons y v =>
      have hu' (d) (hd : d ∈ u) := hu d (List.mem_cons_of_mem _ hd)
      have hv' (d) (hd : d ∈ v) := hv d (List.mem_cons_of_mem _ hd)
      have hlen' : u.length = v.length := by simpa using hlen
      have htail := abs_blockSum_sub_le hr.le hB u v hlen'
        (fun d hd e he => hdiameter d (hu' d hd) e (hv' e he))
      have hinv (d) (hd : d ∈ D) : InversePowers b d := by
        obtain ⟨z, hz⟩ := hden d hd
        exact ⟨n - 1, z, hz⟩
      have ht := inversePowers_sub hb0
        (blockSum_inversePowers (a := a) hb0 (n + g) v (fun d hd => hinv d (hv' d hd)))
        (blockSum_inversePowers (a := a) hb0 (n + g) u (fun d hd => hinv d (hu' d hd)))
      obtain ⟨z, hz⟩ := hden x (hu x (by simp))
      obtain ⟨w, hw⟩ := hden y (hv y (by simp))
      have hfirst : (↑(z - w) : ℚ) / (b : ℚ) ^ (n - 1) =
          r * (blockSum r v - blockSum r u) := by
        change x + r * blockSum r u = y + r * blockSum r v at he
        rw [Int.cast_sub, sub_div, ← hz, ← hw, mul_sub]
        linear_combination he
      have hsize := htail.trans_lt hgap
      rw [abs_sub_comm] at hsize
      have hzw := block_eq_of_tail_cancellation ha hb0 hc hn ht hsize hfirst
      have hxy : x = y := by rw [hz, hw, sub_eq_zero.mp hzw]
      change x + r * blockSum r u = y + r * blockSum r v at he
      rw [hxy, add_right_inj, mul_right_inj' hr.ne'] at he
      rw [hxy, ih hlen' hu' hv' he]

private theorem blockSum_numerator {a b n g : ℕ} (hb : b ≠ 0) (D : Set ℚ)
    (hden : ∀ x ∈ D, ∃ z : ℤ, x = (z : ℚ) / (b : ℚ) ^ (n - 1))
    (w : List ℚ) (hw : ∀ x ∈ w, x ∈ D) :
    ∃ z : ℤ, blockSum (((a : ℚ) / b) ^ (n + g)) w =
      (z : ℚ) / (b : ℚ) ^ ((n + g) * w.length) := by
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  induction w with
  | nil => exact ⟨0, by simp [blockSum]⟩
  | cons x w ih =>
    obtain ⟨z, hz⟩ := hden x (hw x (by simp))
    obtain ⟨t, ht⟩ := ih (fun y hy => hw y (List.mem_cons_of_mem _ hy))
    let m := (n + g) * (w.length + 1)
    have hm : n - 1 ≤ m := by
      dsimp [m]
      rw [Nat.mul_succ]
      omega
    refine ⟨z * (b : ℤ) ^ (m - (n - 1)) + (a : ℤ) ^ (n + g) * t, ?_⟩
    change x + ((a : ℚ) / b) ^ (n + g) * blockSum (((a : ℚ) / b) ^ (n + g)) w =
      _ / (b : ℚ) ^ m
    rw [hz, ht, eq_div_iff (pow_ne_zero _ hbQ), add_mul]
    push_cast
    have he : (b : ℚ) ^ m = (b : ℚ) ^ (m - (n - 1)) * (b : ℚ) ^ (n - 1) := by
      rw [← pow_add, Nat.sub_add_cancel hm]
    have lhs : (z : ℚ) / (b : ℚ) ^ (n - 1) * (b : ℚ) ^ m =
        (z : ℚ) * (b : ℚ) ^ (m - (n - 1)) := by
      rw [he]
      field_simp
    rw [lhs, add_right_inj, div_pow]
    dsimp [m]
    rw [Nat.mul_succ, pow_add]
    field_simp
    rw [pow_add]
    ring

/-- Exponential separation for the aggregated block system, with the bound
`b^(-(n+g)k)` for two different block strings of length `k`. -/
theorem blockSum_exponential_separation {a b n g : ℕ} (ha : a ≠ 0) (hb : a < b)
    (hc : a.Coprime b) (hn : 0 < n) (D : Set ℚ) {B : ℚ}
    (hB : 0 ≤ B) (hgap : B < (b : ℚ) ^ (g + 1))
    (hden : ∀ x ∈ D, ∃ z : ℤ, x = (z : ℚ) / (b : ℚ) ^ (n - 1))
    (hdiameter : ∀ x ∈ D, ∀ y ∈ D,
      |x - y| ≤ (1 - ((a : ℚ) / b) ^ (n + g)) * B)
    {u v : List ℚ} (hlen : u.length = v.length) (hu : ∀ x ∈ u, x ∈ D)
    (hv : ∀ y ∈ v, y ∈ D) (hne : u ≠ v) :
    1 / (b : ℚ) ^ ((n + g) * u.length) ≤
      |blockSum (((a : ℚ) / b) ^ (n + g)) u - blockSum (((a : ℚ) / b) ^ (n + g)) v| := by
  have hb0 := Nat.zero_lt_of_lt hb
  have hsep := fun he => hne (blockSum_injective_of_gap ha hb hc hn D hB hgap hden hdiameter
    hlen hu hv he)
  obtain ⟨z, hz⟩ := blockSum_numerator (a := a) (g := g) hb0.ne' D hden u hu
  obtain ⟨w, hw⟩ := blockSum_numerator (a := a) (g := g) hb0.ne' D hden v hv
  have hzw : z ≠ w := by
    intro hz'
    apply hsep
    rw [hz, hw, hz', hlen]
  have hbP : 0 < (b : ℚ) ^ ((n + g) * u.length) := pow_pos (Nat.cast_pos.mpr hb0) _
  rw [hz, hw, ← hlen, ← sub_div, abs_div, abs_of_pos hbP]
  apply div_le_div_of_nonneg_right _ (pow_nonneg (Nat.cast_nonneg _) _)
  rw [← Int.cast_sub, ← Int.cast_abs]
  exact_mod_cast (show (1 : ℤ) ≤ |z - w| from by
    have hpos := abs_pos.mpr (sub_ne_zero.mpr hzw)
    omega)

end RationalSelfSimilarMeasures
