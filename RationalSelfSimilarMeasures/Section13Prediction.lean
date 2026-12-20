import RationalSelfSimilarMeasures.Section13SelfInfo

/-! Section 13.2: future-error prediction distribution (constructed solely from
the past and `α`), rounding-boundary counting on width-`β^(-R)` intervals,
exponential tail excess `U_{t,s}`, and equation (40). -/

open Finset MeasureTheory
open scoped Classical

namespace RationalSelfSimilarMeasures.RoundedOrbit

noncomputable section

/-- Slice of `m` consecutive errors starting at time `t`. -/
def errorSlice (a b : ℕ) (y : ℕ → ℤ) (t m : ℕ) : Fin m → ℤ :=
  fun j => error a b y (t + j.val)

/-- Probability mass of matching both the past at time `t` and the next `m` errors. -/
def sliceMass {Ω : Type*} (a b : ℕ) (I : Finset Ω) (p : Ω → ℝ) (y : Ω → ℕ → ℤ)
    (t m : ℕ) (w : Ω) : ℝ :=
  ∑ u ∈ I.filter (fun u => orbitPast a b (y u) t = orbitPast a b (y w) t ∧
      errorSlice a b (y u) t m = errorSlice a b (y w) t m), p u

theorem sliceMass_pos_of_pos {Ω : Type*} (a b : ℕ) (I : Finset Ω) (p : Ω → ℝ)
    (y : Ω → ℕ → ℤ) (hp : ∀ u ∈ I, 0 ≤ p u) (t m : ℕ) {w : Ω} (hw : w ∈ I) (hpw : 0 < p w) :
    0 < sliceMass a b I p y t m w := by
  unfold sliceMass
  exact hpw.trans_le (single_le_sum (fun u hu => hp u (mem_filter.mp hu).1)
    (mem_filter.mpr ⟨hw, rfl, rfl⟩))

theorem pastMass_pos_of_pos {Ω : Type*} (a b : ℕ) (I : Finset Ω) (p : Ω → ℝ)
    (y : Ω → ℕ → ℤ) (hp : ∀ u ∈ I, 0 ≤ p u) (t : ℕ) {w : Ω} (hw : w ∈ I) (hpw : 0 < p w) :
    0 < pastMass a b I p y t w := by
  unfold pastMass
  exact hpw.trans_le (single_le_sum (fun u hu => hp u (mem_filter.mp hu).1)
    (mem_filter.mpr ⟨hw, rfl⟩))

theorem sliceMass_antitone {Ω : Type*} (a b : ℕ) (I : Finset Ω) (p : Ω → ℝ)
    (y : Ω → ℕ → ℤ) (hp : ∀ u ∈ I, 0 ≤ p u) (t : ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (w : Ω) :
    sliceMass a b I p y t m₂ w ≤ sliceMass a b I p y t m₁ w := by
  unfold sliceMass
  refine sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) (fun u hu _ => hp u (mem_filter.mp hu).1)
  obtain ⟨huI, hpast, hslice⟩ := mem_filter.mp hu
  refine mem_filter.mpr ⟨huI, hpast, ?_⟩
  funext j
  exact congrFun hslice ⟨j.val, j.isLt.trans_le hm⟩

/-- Chain rule for conditional self-information over a window `[t, t + R)`. -/
theorem sum_selfInfo_range_eq {Ω : Type*} (a b : ℕ) (I : Finset Ω) (p : Ω → ℝ)
    (y : Ω → ℕ → ℤ) (hp : ∀ u ∈ I, 0 ≤ p u) (t R : ℕ) {w : Ω}
    (hpos : 0 < sliceMass a b I p y t R w) :
    (∑ j ∈ range R, selfInfo a b I p y (t + j) w) =
      -Real.log (sliceMass a b I p y t R w / pastMass a b I p y t w) := by
  have hpast_pos : 0 < pastMass a b I p y t w := by
    have hle := sliceMass_antitone a b I p y hp t (Nat.zero_le R) w
    have h0 : sliceMass a b I p y t 0 w = pastMass a b I p y t w := by
      unfold sliceMass pastMass
      refine sum_congr (filter_congr fun u _ => ?_) (fun _ _ => rfl)
      simp only [and_iff_left_iff_imp]
      intro _
      funext j
      exact j.elim0
    linarith
  induction R with
  | zero =>
    have h0 : sliceMass a b I p y t 0 w = pastMass a b I p y t w := by
      unfold sliceMass pastMass
      refine sum_congr (filter_congr fun u _ => ?_) (fun _ _ => rfl)
      simp only [and_iff_left_iff_imp]
      intro _
      funext j
      exact j.elim0
    rw [range_zero, sum_empty, h0, div_self hpast_pos.ne', Real.log_one, neg_zero]
  | succ k ih =>
    have hk_pos : 0 < sliceMass a b I p y t k w :=
      hpos.trans_le (sliceMass_antitone a b I p y hp t (Nat.le_succ k) w)
    have hpast_tk : pastMass a b I p y (t + k) w = sliceMass a b I p y t k w := by
      unfold pastMass sliceMass
      refine sum_congr (filter_congr fun u _ => ?_) (fun _ _ => rfl)
      simp only [orbitPast, Prod.mk.injEq]
      constructor
      · rintro ⟨hy0, hh⟩
        refine ⟨⟨hy0, ?_⟩, ?_⟩
        · funext j; exact congrFun hh ⟨j.val, j.isLt.trans_le (Nat.le_add_right t k)⟩
        · funext j; exact congrFun hh ⟨t + j.val, Nat.add_lt_add_left j.isLt t⟩
      · rintro ⟨⟨hy0, hh⟩, hs⟩
        refine ⟨hy0, ?_⟩
        funext j
        by_cases hj : j.val < t
        · exact congrFun hh ⟨j.val, hj⟩
        · have hj' : j.val - t < k := by omega
          have h := congrFun hs ⟨j.val - t, hj'⟩
          simpa [errorSlice, errorHistory, Nat.add_sub_of_le (Nat.le_of_not_lt hj)] using h
    have hstep_tk : stepMass a b I p y (t + k) w = sliceMass a b I p y t (k + 1) w := by
      unfold stepMass sliceMass
      refine sum_congr (filter_congr fun u _ => ?_) (fun _ _ => rfl)
      simp only [orbitPast, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hy0, hh⟩, he⟩
        refine ⟨⟨hy0, ?_⟩, ?_⟩
        · funext j; exact congrFun hh ⟨j.val, j.isLt.trans_le (Nat.le_add_right t k)⟩
        · funext j
          by_cases hj : j.val < k
          · exact congrFun hh ⟨t + j.val, Nat.add_lt_add_left hj t⟩
          · have hj' : j.val = k := by omega
            simpa [errorSlice, hj'] using he
      · rintro ⟨⟨hy0, hh⟩, hs⟩
        refine ⟨⟨hy0, ?_⟩, ?_⟩
        · funext j
          by_cases hj : j.val < t
          · exact congrFun hh ⟨j.val, hj⟩
          · have hj' : j.val - t < k + 1 := by omega
            have h := congrFun hs ⟨j.val - t, hj'⟩
            simpa [errorSlice, errorHistory, Nat.add_sub_of_le (Nat.le_of_not_lt hj)] using h
        · exact congrFun hs ⟨k, Nat.lt_succ_self k⟩
    rw [sum_range_succ, ih hk_pos]
    unfold selfInfo
    rw [hpast_tk, hstep_tk, if_pos ⟨hpos, hk_pos⟩]
    rw [Real.log_div hk_pos.ne' hpast_pos.ne', Real.log_div hpos.ne' hk_pos.ne',
      Real.log_div hpos.ne' hpast_pos.ne']
    ring

/-- Monotonicity: the sum of `l_j*` over `[t, t + R)` is at most the conditional
self-information of the longer slice `[t, t + m)`. -/
theorem sum_truncSelfInfo_le_neg_log_sliceMass {Ω : Type*} (a b n K : ℕ) (B : ℝ)
    (I : Finset Ω) (p : Ω → ℝ) (y : Ω → ℕ → ℤ) (hp : ∀ u ∈ I, 0 ≤ p u)
    (t : ℕ) {R m : ℕ} (hRm : R ≤ m) {w : Ω}
    (hpos : 0 < sliceMass a b I p y t m w) :
    (∑ j ∈ range R, truncSelfInfo a b n K B I p y (t + j) w) ≤
      -Real.log (sliceMass a b I p y t m w / pastMass a b I p y t w) := by
  have hR_pos : 0 < sliceMass a b I p y t R w :=
    hpos.trans_le (sliceMass_antitone a b I p y hp t hRm w)
  have hpast_pos : 0 < pastMass a b I p y t w := by
    have hle := sliceMass_antitone a b I p y hp t (Nat.zero_le R) w
    have h0 : sliceMass a b I p y t 0 w = pastMass a b I p y t w := by
      unfold sliceMass pastMass
      refine sum_congr (filter_congr fun u _ => ?_) (fun _ _ => rfl)
      simp only [and_iff_left_iff_imp]
      intro _
      funext j
      exact j.elim0
    linarith
  calc
    (∑ j ∈ range R, truncSelfInfo a b n K B I p y (t + j) w)
      ≤ ∑ j ∈ range R, selfInfo a b I p y (t + j) w :=
        sum_le_sum fun j _ => truncSelfInfo_le_selfInfo a b n K B I p y hp (t + j) w
    _ = -Real.log (sliceMass a b I p y t R w / pastMass a b I p y t w) :=
        sum_selfInfo_range_eq a b I p y hp t R hR_pos
    _ ≤ -Real.log (sliceMass a b I p y t m w / pastMass a b I p y t w) := by
        rw [neg_le_neg_iff]
        exact Real.log_le_log (div_pos hpos hpast_pos)
          (div_le_div_of_nonneg_right (sliceMass_antitone a b I p y hp t hRm w) hpast_pos.le)

/-! ### Prediction distribution for `[t, t + A * R)` from `(α, y_t)` -/

/-- Product prediction distribution on the tail error word `[t + R, t + A * R)`. -/
def tailPred (a b A s : ℕ) (e : Fin ((A - 1) * 2 ^ s) → ℤ) : ℝ :=
  let AR : ℝ := (A : ℝ) * (2 : ℝ) ^ s
  let J : ℝ := (((errorAlphabet (a + b)).erase 0).card : ℝ)
  ∏ j : Fin ((A - 1) * 2 ^ s),
    if e j = 0 then 1 - AR⁻¹ else AR⁻¹ / J

theorem tailPred_pos {a b A s : ℕ} (ha : 0 < a) (hA : 2 ≤ A) (hs : 1 ≤ s)
    (e : Fin ((A - 1) * 2 ^ s) → ℤ) : 0 < tailPred a b A s e := by
  have hB : 0 < a + b := by omega
  have hJ : 0 < (((errorAlphabet (a + b)).erase 0).card : ℝ) :=
    Nat.cast_pos.mpr (errorAlphabet_nonzero_card_pos hB)
  have hAR : (4 : ℝ) ≤ (A : ℝ) * (2 : ℝ) ^ s := by
    have hA' : (2 : ℝ) ≤ A := by exact_mod_cast hA
    have h2s : (2 : ℝ) ≤ (2 : ℝ) ^ s := by
      have : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
      exact_mod_cast this
    nlinarith
  have hinv_lt : ((A : ℝ) * (2 : ℝ) ^ s)⁻¹ < 1 := by
    rw [inv_lt_one₀ (by linarith)]
    linarith
  refine prod_pos fun j _ => ?_
  split_ifs
  · linarith
  · exact div_pos (inv_pos.mpr (by linarith)) hJ

theorem sum_tailPred {a b A s : ℕ} (ha : 0 < a) :
    ∑ e ∈ Fintype.piFinset (fun _ : Fin ((A - 1) * 2 ^ s) => errorAlphabet (a + b)),
      tailPred a b A s e = 1 := by
  have hB : 0 < a + b := by omega
  have hJ : (((errorAlphabet (a + b)).erase 0).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (errorAlphabet_nonzero_card_pos hB).ne'
  have h0 : (0 : ℤ) ∈ errorAlphabet (a + b) := mem_Icc.mpr ⟨by omega, by omega⟩
  unfold tailPred
  dsimp only
  let g : ℤ → ℝ := fun x =>
    if x = 0 then 1 - ((A : ℝ) * 2 ^ s)⁻¹
    else ((A : ℝ) * 2 ^ s)⁻¹ / (((errorAlphabet (a + b)).erase 0).card : ℝ)
  change ∑ e ∈ Fintype.piFinset (fun _ : Fin ((A - 1) * 2 ^ s) => errorAlphabet (a + b)),
      ∏ j, g (e j) = 1
  rw [Finset.sum_prod_piFinset (g := fun _ => g)]
  refine prod_eq_one fun j _ => ?_
  dsimp only [g]
  rw [← sum_erase_add _ _ h0]
  have herase : ∀ x ∈ (errorAlphabet (a + b)).erase 0,
      (if x = 0 then 1 - ((A : ℝ) * 2 ^ s)⁻¹
        else ((A : ℝ) * 2 ^ s)⁻¹ / (((errorAlphabet (a + b)).erase 0).card : ℝ)) =
      ((A : ℝ) * 2 ^ s)⁻¹ / (((errorAlphabet (a + b)).erase 0).card : ℝ) := fun x hx =>
    if_neg (mem_erase.mp hx).1
  rw [sum_congr rfl herase, sum_const, nsmul_eq_mul, if_pos rfl,
    mul_div_cancel₀ _ hJ]
  ring

/-- Negative log cost of `tailPred`: bounded by `2 + C_tail * s * (# nonzero entries)`. -/
theorem neg_log_tailPred_le {a b A s : ℕ} (ha : 0 < a) (hA : 2 ≤ A) (hs : 1 ≤ s)
    (e : Fin ((A - 1) * 2 ^ s) → ℤ) :
    let J := (((errorAlphabet (a + b)).erase 0).card : ℝ);
    -Real.log (tailPred a b A s e) ≤
      2 + (Real.log A + Real.log 2 + Real.log J) * (s : ℝ) *
        ((univ.filter (fun j : Fin ((A - 1) * 2 ^ s) => e j ≠ 0)).card : ℝ) := by
  dsimp only
  have hB : 0 < a + b := by omega
  have hJpos : 0 < (((errorAlphabet (a + b)).erase 0).card : ℝ) :=
    Nat.cast_pos.mpr (errorAlphabet_nonzero_card_pos hB)
  let AR : ℝ := (A : ℝ) * (2 : ℝ) ^ s
  have hAR4 : (4 : ℝ) ≤ AR := by
    dsimp [AR]
    have hA' : (2 : ℝ) ≤ A := by exact_mod_cast hA
    have h2s : (2 : ℝ) ≤ (2 : ℝ) ^ s := by
      have : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
      exact_mod_cast this
    nlinarith
  have hARpos : 0 < AR := by linarith
  have hinv_le : AR⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div, one_div_le_one_div hARpos (by norm_num)]
    linarith
  have hzero_cost : -Real.log (1 - AR⁻¹) ≤ 2 * AR⁻¹ := by
    have hp : 0 < 1 - AR⁻¹ := by linarith
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at h
    have heq : (1 - AR⁻¹)⁻¹ - 1 = AR⁻¹ / (1 - AR⁻¹) := by
      have h1 : AR - 1 ≠ 0 := by linarith
      field_simp [hp.ne', hARpos.ne', h1]
      ring
    rw [heq] at h
    refine h.trans ?_
    rw [div_le_iff₀ hp]
    nlinarith [inv_nonneg.mpr hARpos.le]
  have hnz_cost : -Real.log (AR⁻¹ / (((errorAlphabet (a + b)).erase 0).card : ℝ)) ≤
      (Real.log A + Real.log 2 + Real.log (((errorAlphabet (a + b)).erase 0).card : ℝ)) * (s : ℝ) := by
    rw [Real.log_div (inv_pos.mpr hARpos).ne' hJpos.ne', Real.log_inv]
    have hlogAR : Real.log AR = Real.log A + (s : ℝ) * Real.log 2 := by
      dsimp [AR]
      rw [Real.log_mul (by exact_mod_cast (show 0 < A by omega) : (0 : ℝ) < A).ne' (by positivity),
        Real.log_pow]
    rw [hlogAR]
    have hlogA : 0 ≤ Real.log (A : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ A by omega))
    have hlogJ : 0 ≤ Real.log (((errorAlphabet (a + b)).erase 0).card : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (errorAlphabet_nonzero_card_pos hB))
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    nlinarith
  unfold tailPred
  rw [Real.log_prod (fun j _ => by
    split_ifs
    · linarith
    · exact (div_pos (inv_pos.mpr hARpos) hJpos).ne'), ← sum_neg_distrib]
  calc
    (∑ j : Fin ((A - 1) * 2 ^ s), -Real.log (if e j = 0 then 1 - AR⁻¹
        else AR⁻¹ / (((errorAlphabet (a + b)).erase 0).card : ℝ)))
      ≤ ∑ j : Fin ((A - 1) * 2 ^ s),
          (2 * AR⁻¹ + if e j ≠ 0 then
            (Real.log A + Real.log 2 + Real.log (((errorAlphabet (a + b)).erase 0).card : ℝ)) * (s : ℝ)
          else 0) := by
        refine sum_le_sum fun j _ => ?_
        by_cases hj : e j = 0
        · rw [if_pos hj, if_neg (not_not.mpr hj), add_zero]
          exact hzero_cost
        · rw [if_neg hj, if_pos hj]
          exact hnz_cost.trans (le_add_of_nonneg_left (by positivity))
    _ = ((A - 1) * 2 ^ s : ℕ) * (2 * AR⁻¹) +
          (Real.log A + Real.log 2 + Real.log (((errorAlphabet (a + b)).erase 0).card : ℝ)) * (s : ℝ) *
            (((univ.filter fun j : Fin ((A - 1) * 2 ^ s) => e j ≠ 0).card : ℕ) : ℝ) := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← sum_filter, sum_const, nsmul_eq_mul]
        ring
    _ ≤ 2 + (Real.log A + Real.log 2 + Real.log (((errorAlphabet (a + b)).erase 0).card : ℝ)) * (s : ℝ) *
          (((univ.filter fun j : Fin ((A - 1) * 2 ^ s) => e j ≠ 0).card : ℕ) : ℝ) := by
        gcongr
        have hle : (((A - 1) * 2 ^ s : ℕ) : ℝ) ≤ AR := by
          dsimp [AR]
          push_cast
          have hA1 : ((A - 1 : ℕ) : ℝ) ≤ (A : ℝ) := Nat.cast_le.mpr (Nat.sub_le A 1)
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) s]
        calc
          (((A - 1) * 2 ^ s : ℕ) : ℝ) * (2 * AR⁻¹)
            ≤ AR * (2 * AR⁻¹) := mul_le_mul_of_nonneg_right hle (by positivity)
          _ = 2 := by field_simp [hARpos.ne']

/-- Feasible values of `y_{t+R}` determined by `y_t`, `α`, and the tail error word via Eq (9). -/
def midCand (a b A s : ℕ) (α : ℝ) (y_t : ℤ) (e_tail : Fin ((A - 1) * 2 ^ s) → ℤ) : Finset ℤ :=
  let β := (b : ℝ) / a
  let R := 2 ^ s
  let m := (A - 1) * R
  let S_tail : ℤ := ∑ i : Fin m, e_tail i * (a : ℤ) ^ i.val * (b : ℤ) ^ (m - 1 - i.val)
  (Icc ⌊β ^ R * ((y_t : ℝ) - α) + α⌋ ⌊β ^ R * ((y_t : ℝ) + 1 - α) + α⌋).filter
    fun z => (a : ℤ) ^ m ∣ ((b : ℤ) ^ m * z + S_tail)

theorem mem_midCand {a b A s : ℕ} (ha : 0 < a) (hab : a < b) (α x : ℝ) (t : ℕ) :
    let β := (b : ℝ) / a
    let y := rounded β α x
    let R := 2 ^ s
    y (t + R) ∈ midCand a b A s α (y t) (errorSlice a b y (t + R) ((A - 1) * R)) := by
  dsimp only
  let β := (b : ℝ) / a
  let y := rounded β α x
  let R := 2 ^ s
  let m := (A - 1) * R
  have hβ_pos : 0 < β := div_pos (Nat.cast_pos.mpr (ha.trans hab)) (Nat.cast_pos.mpr ha)
  unfold midCand
  dsimp only
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · apply Int.floor_mono
    have hlo := (residual_bounds β α x t).1
    unfold residual at hlo
    have hpow : β ^ (t + R) * x = β ^ R * (β ^ t * x) := by rw [pow_add]; ring
    rw [hpow]
    have hmul := mul_le_mul_of_nonneg_left (show (y t : ℝ) - α ≤ β ^ t * x by linarith)
      (pow_nonneg hβ_pos.le R)
    linarith
  · apply Int.floor_mono
    have hhi := (residual_bounds β α x t).2
    unfold residual at hhi
    have hpow : β ^ (t + R) * x = β ^ R * (β ^ t * x) := by rw [pow_add]; ring
    rw [hpow]
    have hmul := mul_le_mul_of_nonneg_left (show β ^ t * x ≤ (y t : ℝ) + 1 - α by linarith)
      (pow_nonneg hβ_pos.le R)
    linarith
  · have hid := error_sum_identity a b y (t + R) m
    rw [← Fin.sum_univ_eq_sum_range (fun i => error a b y (t + R + i) * (a : ℤ) ^ i * (b : ℤ) ^ (m - 1 - i)) m] at hid
    refine ⟨y (t + R + m), ?_⟩
    exact hid.symm

/-- When `(A - 1) log a > log β`, the congruence modulo `a^((A-1)R)` leaves at most
two feasible values for `y_{t+R}`. -/
theorem midCand_card_le_two {a b A s : ℕ} (ha : 1 < a) (hab : a < b) (hc : a.Coprime b)
    (hA : Real.log ((b : ℝ) / a) < ((A - 1 : ℕ) : ℝ) * Real.log (a : ℝ)) (hA2 : 2 ≤ A)
    (α : ℝ) (y_t : ℤ) (e_tail : Fin ((A - 1) * 2 ^ s) → ℤ) :
    (midCand a b A s α y_t e_tail).card ≤ 2 := by
  let β := (b : ℝ) / a
  let R := 2 ^ s
  let m := (A - 1) * R
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hβ_pos : 0 < β := div_pos (Nat.cast_pos.mpr (ha0.trans hab)) (Nat.cast_pos.mpr ha0)
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha0
  have hβ_lt_a : β < (a : ℝ) ^ (A - 1) := by
    have h1 : Real.log β < Real.log ((a : ℝ) ^ (A - 1)) := by
      rw [Real.log_pow]; exact hA
    exact (Real.log_lt_log_iff hβ_pos (pow_pos ha_pos _)).mp h1
  have hR_pos : 0 < R := pow_pos (by norm_num) s
  have hβR_lt : β ^ R < (a : ℝ) ^ m := by
    dsimp [m]
    rw [pow_mul]
    exact pow_lt_pow_left₀ hβ_lt_a hβ_pos.le hR_pos.ne'
  have ham_ge2 : (2 : ℤ) ≤ (a : ℤ) ^ m := by
    have hm1 : 1 ≤ m := Nat.mul_pos (by omega) hR_pos
    have h1 : 2 ^ 1 ≤ a ^ m := (Nat.pow_le_pow_left (by omega : 2 ≤ a) 1).trans
      (Nat.pow_le_pow_right (by omega : 1 ≤ a) hm1)
    exact_mod_cast h1
  have ham_pos : (0 : ℤ) < (a : ℤ) ^ m := by omega
  by_cases hne : (midCand a b A s α y_t e_tail).Nonempty
  · obtain ⟨z₀, hz₀, hmin⟩ := (midCand a b A s α y_t e_tail).exists_min_image id hne
    have hcard2 : (Icc (0 : ℤ) 1).card = 2 := by decide
    rw [← hcard2]
    refine card_le_card_of_injOn (fun z => (z - z₀) / (a : ℤ) ^ m) ?_ ?_
    · intro z hz
      have hge : z₀ ≤ z := hmin z hz
      have hz_icc := mem_Icc.mp (mem_filter.mp hz).1
      have hz₀_icc := mem_Icc.mp (mem_filter.mp hz₀).1
      have hdiff_R : ((z - z₀ : ℤ) : ℝ) < β ^ R + 1 := by
        have h1 : (z : ℝ) ≤ β ^ R * ((y_t : ℝ) + 1 - α) + α :=
          (Int.cast_le.mpr hz_icc.2).trans (Int.floor_le _)
        have h2 : β ^ R * ((y_t : ℝ) - α) + α - 1 < (z₀ : ℝ) := by
          have := Int.lt_floor_add_one (β ^ R * ((y_t : ℝ) - α) + α)
          have h3 : (⌊β ^ R * ((y_t : ℝ) - α) + α⌋ : ℝ) ≤ (z₀ : ℝ) := Int.cast_le.mpr hz₀_icc.1
          linarith
        push_cast
        linarith [show β ^ R * ((y_t : ℝ) + 1 - α) + α - (β ^ R * ((y_t : ℝ) - α) + α - 1) = β ^ R + 1 by ring]
      have hdiff_lt : z - z₀ < 2 * (a : ℤ) ^ m := by
        have hR : ((z - z₀ : ℤ) : ℝ) < ((2 * (a : ℤ) ^ m : ℤ) : ℝ) := by
          have ham_R : (2 : ℝ) ≤ (a : ℝ) ^ m := by exact_mod_cast ham_ge2
          push_cast at hdiff_R ⊢
          linarith
        exact_mod_cast hR
      refine mem_Icc.mpr ⟨Int.ediv_nonneg (by omega) ham_pos.le, ?_⟩
      have hlt2 : (z - z₀) / (a : ℤ) ^ m < 2 :=
        Int.ediv_lt_of_lt_mul ham_pos (by linarith)
      dsimp only
      omega
    · intro z₁ hz₁ z₂ hz₂ heq
      dsimp only at heq
      have hdvd (z) (hz : z ∈ midCand a b A s α y_t e_tail) : (a : ℤ) ^ m ∣ (z - z₀) := by
        have hd1 := (mem_filter.mp hz).2
        have hd0 := (mem_filter.mp hz₀).2
        have hsub : (a : ℤ) ^ m ∣ ((b : ℤ) ^ m * (z - z₀)) := by
          have h := dvd_sub hd1 hd0
          rwa [show ((b : ℤ) ^ m * z + ∑ i : Fin m, e_tail i * (a : ℤ) ^ i.val * (b : ℤ) ^ (m - 1 - i.val)) -
              ((b : ℤ) ^ m * z₀ + ∑ i : Fin m, e_tail i * (a : ℤ) ^ i.val * (b : ℤ) ^ (m - 1 - i.val)) =
              (b : ℤ) ^ m * (z - z₀) by ring] at h
        exact (hc.isCoprime.pow (m := m) (n := m)).dvd_of_dvd_mul_left hsub
      have hm1 := Int.mul_ediv_cancel' (hdvd z₁ hz₁)
      have hm2 := Int.mul_ediv_cancel' (hdvd z₂ hz₂)
      rw [heq] at hm1
      omega
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
    omega

/-- Feasible head error words `[t, t + R)` compatible with `y_{t+R} = z` and `α`,
defined using rational witnesses (equivalent to real witnesses by right-continuity of floor). -/
def headCand (a b s : ℕ) (α : ℝ) (z : ℤ) : Finset (Fin (2 ^ s) → ℤ) :=
  let β := (b : ℝ) / a
  let R := 2 ^ s
  let uLo : ℝ := ((z : ℝ) - α) / β ^ R
  let uHi : ℝ := ((z : ℝ) + 1 - α) / β ^ R
  (Fintype.piFinset (fun _ : Fin R => errorAlphabet (a + b))).filter fun eh =>
    ∃ q : ℚ, uLo ≤ (q : ℝ) ∧ (q : ℝ) < uHi ∧
      ∀ j : Fin R, error a b (rounded β α (q : ℝ)) j.val = eh j

/-- Count of times `j < 2^s` where `β^(t+j) x + α` lies within `β^(j - 2^s)` of an integer. -/
def boundaryNearCount (β : ℝ) (t s : ℕ) (α x : ℝ) : ℕ :=
  ((range (2 ^ s)).filter fun j =>
    distanceToInteger (β ^ (t + j) * x + α) ≤ β ^ ((j : ℤ) - (2 ^ s : ℤ))).card

theorem mem_headCand {a b s : ℕ} (ha : 0 < a) (hab : a < b) {α x : ℝ}
    (hα : α ∈ alphaInterval) (t : ℕ) :
    let β := (b : ℝ) / a
    let y := rounded β α x
    let R := 2 ^ s
    errorSlice a b y t R ∈ headCand a b s α (y (t + R)) := by
  dsimp only
  let β := (b : ℝ) / a
  let y := rounded β α x
  let R := 2 ^ s
  let z := y (t + R)
  have hβ_pos : 0 < β := div_pos (Nat.cast_pos.mpr (ha.trans hab)) (Nat.cast_pos.mpr ha)
  have hβR_pos : 0 < β ^ R := pow_pos hβ_pos R
  let u := β ^ t * x
  have hu_lo : ((z : ℝ) - α) / β ^ R ≤ u := by
    rw [div_le_iff₀ hβR_pos]
    have h := (residual_bounds β α x (t + R)).1
    unfold residual at h
    have hpow : β ^ (t + R) * x = u * β ^ R := by dsimp [u]; rw [pow_add]; ring
    linarith
  have hu_hi : u < ((z : ℝ) + 1 - α) / β ^ R := by
    rw [lt_div_iff₀ hβR_pos]
    have h := (residual_bounds β α x (t + R)).2
    unfold residual at h
    have hpow : β ^ (t + R) * x = u * β ^ R := by dsimp [u]; rw [pow_add]; ring
    linarith
  have hgap (j : Fin (R + 1)) : 0 < ((rounded β α u j.val : ℝ) + 1 - (β ^ j.val * u + α)) / β ^ j.val := by
    apply div_pos _ (pow_pos hβ_pos _)
    have h := Int.lt_floor_add_one (β ^ j.val * u + α)
    unfold rounded
    linarith
  let δ_min : ℝ := min (((z : ℝ) + 1 - α) / β ^ R - u)
    ((univ : Finset (Fin (R + 1))).inf' univ_nonempty
      (fun j => ((rounded β α u j.val : ℝ) + 1 - (β ^ j.val * u + α)) / β ^ j.val))
  have hδ_pos : 0 < δ_min := by
    apply lt_min (sub_pos.mpr hu_hi)
    rw [Finset.lt_inf'_iff]
    intro j _
    exact hgap j
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (lt_add_of_pos_right u hδ_pos)
  have hq_lo : ((z : ℝ) - α) / β ^ R ≤ (q : ℝ) := hu_lo.trans hq_gt.le
  have hq_hi : (q : ℝ) < ((z : ℝ) + 1 - α) / β ^ R := by
    have h1 : δ_min ≤ ((z : ℝ) + 1 - α) / β ^ R - u := min_le_left _ _
    linarith
  have hround_eq (j : Fin (R + 1)) : rounded β α (q : ℝ) j.val = rounded β α u j.val := by
    unfold rounded
    apply Int.floor_eq_iff.mpr
    constructor
    · have h1 : β ^ j.val * u + α ≤ β ^ j.val * (q : ℝ) + α := by
        have := mul_le_mul_of_nonneg_left hq_gt.le (pow_nonneg hβ_pos.le j.val)
        linarith
      exact (Int.floor_le _).trans h1
    · have hδj : δ_min ≤ ((rounded β α u j.val : ℝ) + 1 - (β ^ j.val * u + α)) / β ^ j.val :=
        (min_le_right _ _).trans (Finset.inf'_le _ (mem_univ j))
      have hqu : (q : ℝ) - u < ((rounded β α u j.val : ℝ) + 1 - (β ^ j.val * u + α)) / β ^ j.val :=
        by linarith
      have hmul := (lt_div_iff₀ (pow_pos hβ_pos j.val)).mp hqu
      unfold rounded at hmul
      linarith
  have hu_orb (j : ℕ) : rounded β α u j = y (t + j) := by
    unfold y rounded u
    rw [show β ^ j * (β ^ t * x) = β ^ (t + j) * x by rw [pow_add]; ring]
  unfold headCand
  dsimp only
  refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_, ⟨q, hq_lo, hq_hi, fun j => ?_⟩⟩
  · have h1 := abs_error_le (b := b) ha.ne' (x := x) hα (t + j.val)
    have h2 : |(error a b y (t + j.val) : ℝ)| ≤ (a : ℝ) + b :=
      h1.trans (mul_le_of_le_one_left (by positivity) (by norm_num))
    exact mem_Icc.mpr (abs_le.mp (by exact_mod_cast h2))
  · unfold errorSlice error
    rw [hround_eq ⟨j.val + 1, by omega⟩, hround_eq ⟨j.val, by omega⟩, hu_orb, hu_orb]
    simp only [Nat.add_assoc]
    rfl

/-- The number of feasible head error words compatible with `y_{t+R} = z` is at most
`1 + boundaryNearCount β t s α x` for any realized `x` with `y_{t+R}(x) = z`. -/
theorem headCand_card_le {a b s : ℕ} (ha : 0 < a) (hab : a < b) (α x : ℝ) (t : ℕ) :
    let β := (b : ℝ) / a
    let z := rounded β α x (t + 2 ^ s)
    (headCand a b s α z).card ≤ 1 + boundaryNearCount β t s α x := by
  dsimp only
  let β := (b : ℝ) / a
  let R := 2 ^ s
  let z := rounded β α x (t + R)
  have hβ_gt1 : 1 < β := (one_lt_div (Nat.cast_pos.mpr ha)).mpr (Nat.cast_lt.mpr hab)
  have hβ_pos : 0 < β := zero_lt_one.trans hβ_gt1
  have hβR_pos : 0 < β ^ R := pow_pos hβ_pos R
  let uLo : ℝ := ((z : ℝ) - α) / β ^ R
  let uHi : ℝ := ((z : ℝ) + 1 - α) / β ^ R
  let u₀ : ℝ := β ^ t * x
  have hu₀_lo : uLo ≤ u₀ := by
    dsimp [uLo, u₀]
    rw [div_le_iff₀ hβR_pos]
    have h := (residual_bounds β α x (t + R)).1
    unfold residual at h
    have hpow : β ^ (t + R) * x = β ^ t * x * β ^ R := by rw [pow_add]; ring
    linarith
  have hu₀_hi : u₀ < uHi := by
    dsimp [uHi, u₀]
    rw [lt_div_iff₀ hβR_pos]
    have h := (residual_bounds β α x (t + R)).2
    unfold residual at h
    have hpow : β ^ (t + R) * x = β ^ t * x * β ^ R := by rw [pow_add]; ring
    linarith
  have hR_eq (u : ℝ) (hlo : uLo ≤ u) (hhi : u < uHi) : rounded β α u R = z := by
    unfold rounded
    apply Int.floor_eq_iff.mpr
    have h1 := (div_le_iff₀ hβR_pos).mp hlo
    have h2 := (lt_div_iff₀ hβR_pos).mp hhi
    constructor <;> linarith [mul_comm u (β ^ R)]
  have hj_jump (j : Fin R) (u : ℝ) (hlo : uLo ≤ u) (hhi : u < uHi) :
      0 ≤ rounded β α u j.val - ⌊β ^ j.val * uLo + α⌋ ∧
      rounded β α u j.val - ⌊β ^ j.val * uLo + α⌋ ≤
        if distanceToInteger (β ^ (t + j.val) * x + α) ≤ β ^ ((j.val : ℤ) - (R : ℤ)) then 1 else 0 := by
    have hlen : β ^ j.val * uHi - β ^ j.val * uLo = β ^ ((j.val : ℤ) - (R : ℤ)) := by
      dsimp [uLo, uHi]
      rw [← mul_sub, ← sub_div, show ((z : ℝ) + 1 - α) - ((z : ℝ) - α) = 1 by ring,
        mul_one_div, zpow_sub₀ hβ_pos.ne', zpow_natCast, zpow_natCast]
    have hlen_lt1 : β ^ ((j.val : ℤ) - (R : ℤ)) < 1 := by
      have hneg : (j.val : ℤ) - (R : ℤ) < 0 := by have := j.isLt; omega
      exact (zpow_lt_one_iff_right₀ hβ_gt1).mpr hneg
    have hge : ⌊β ^ j.val * uLo + α⌋ ≤ rounded β α u j.val :=
      Int.floor_mono (by nlinarith [pow_nonneg hβ_pos.le j.val])
    have hle1 : rounded β α u j.val ≤ ⌊β ^ j.val * uLo + α⌋ + 1 := by
      rw [← Int.floor_add_one]
      apply Int.floor_mono
      have h1 : β ^ j.val * u < β ^ j.val * uHi :=
        mul_lt_mul_of_pos_left hhi (pow_pos hβ_pos j.val)
      linarith
    refine ⟨by omega, ?_⟩
    by_cases hdist : distanceToInteger (β ^ (t + j.val) * x + α) ≤ β ^ ((j.val : ℤ) - (R : ℤ))
    · rw [if_pos hdist]; omega
    · rw [if_neg hdist]
      by_contra hgt
      push Not at hgt
      let k : ℤ := rounded β α u j.val
      have hk_gt : β ^ j.val * uLo + α < (k : ℝ) := by
        have h1 : (⌊β ^ j.val * uLo + α⌋ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show ⌊β ^ j.val * uLo + α⌋ + 1 ≤ k by omega)
        linarith [Int.lt_floor_add_one (β ^ j.val * uLo + α)]
      have hk_le : (k : ℝ) ≤ β ^ j.val * uHi + α := by
        have h1 : (k : ℝ) ≤ β ^ j.val * u + α := Int.floor_le _
        have h2 : β ^ j.val * u < β ^ j.val * uHi := mul_lt_mul_of_pos_left hhi (pow_pos hβ_pos j.val)
        linarith
      have hu₀_in : β ^ j.val * uLo + α ≤ β ^ (t + j.val) * x + α ∧
          β ^ (t + j.val) * x + α ≤ β ^ j.val * uHi + α := by
        have hpow : β ^ (t + j.val) * x = β ^ j.val * u₀ := by dsimp [u₀]; rw [pow_add]; ring
        rw [hpow]
        constructor
        · linarith [mul_le_mul_of_nonneg_left hu₀_lo (pow_nonneg hβ_pos.le j.val)]
        · linarith [mul_le_mul_of_nonneg_left hu₀_hi.le (pow_nonneg hβ_pos.le j.val)]
      have habs_k : |(β ^ (t + j.val) * x + α) - (k : ℝ)| ≤ β ^ ((j.val : ℤ) - (R : ℤ)) :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hdist_le : distanceToInteger (β ^ (t + j.val) * x + α) ≤ |(β ^ (t + j.val) * x + α) - (k : ℝ)| := by
        unfold distanceToInteger
        let v := β ^ (t + j.val) * x + α
        let m := ⌊v + 1 / 2⌋
        have hm_lo : v - 1 / 2 < (m : ℝ) := by linarith [Int.lt_floor_add_one (v + 1 / 2)]
        have hm_hi : (m : ℝ) ≤ v + 1 / 2 := by linarith [Int.floor_le (v + 1 / 2)]
        have habs_m : |v - (m : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        rcases eq_or_ne k m with hk | hne
        · rw [hk]
        · have h1 : (1 : ℝ) ≤ |(k : ℝ) - (m : ℝ)| := by
            rw [← Int.cast_sub, ← Int.cast_abs]
            exact_mod_cast (Int.one_le_abs (sub_ne_zero.mpr hne))
          have htri : |(k : ℝ) - (m : ℝ)| ≤ |v - (k : ℝ)| + |v - (m : ℝ)| := by
            have := abs_sub_le (k : ℝ) v (m : ℝ)
            rwa [abs_sub_comm (k : ℝ) v] at this
          linarith
      exact hdist (hdist_le.trans habs_k)
  let Φ (u : ℝ) : ℤ := ∑ j : Fin R, (rounded β α u j.val - ⌊β ^ j.val * uLo + α⌋)
  let witness (eh : Fin R → ℤ) : ℝ :=
    if h : ∃ q : ℚ, uLo ≤ (q : ℝ) ∧ (q : ℝ) < uHi ∧
        ∀ j : Fin R, error a b (rounded β α (q : ℝ)) j.val = eh j
    then (h.choose : ℝ) else uLo
  have hwit (eh) (heh : eh ∈ headCand a b s α z) :
      uLo ≤ witness eh ∧ witness eh < uHi ∧
      ∀ j : Fin R, error a b (rounded β α (witness eh)) j.val = eh j := by
    have h := (mem_filter.mp heh).2
    unfold witness
    rw [dif_pos h]
    exact h.choose_spec
  have hcard_Icc : (Icc (0 : ℤ) (boundaryNearCount β t s α x : ℤ)).card =
      1 + boundaryNearCount β t s α x := by
    rw [Int.card_Icc]; omega
  rw [← hcard_Icc]
  refine card_le_card_of_injOn (fun eh => Φ (witness eh)) ?_ ?_
  · intro eh heh
    obtain ⟨hlo, hhi, _⟩ := hwit eh heh
    refine mem_Icc.mpr ⟨sum_nonneg fun j _ => (hj_jump j _ hlo hhi).1, ?_⟩
    calc
      Φ (witness eh) ≤ ∑ j : Fin R,
          (if distanceToInteger (β ^ (t + j.val) * x + α) ≤ β ^ ((j.val : ℤ) - (R : ℤ))
            then (1 : ℤ) else 0) := sum_le_sum fun j _ => (hj_jump j _ hlo hhi).2
      _ = (boundaryNearCount β t s α x : ℤ) := by
          unfold boundaryNearCount
          rw [Fin.sum_univ_eq_sum_range (fun j =>
            if distanceToInteger (β ^ (t + j) * x + α) ≤ β ^ ((j : ℤ) - (R : ℤ)) then (1 : ℤ) else 0),
            card_filter, Nat.cast_sum]
          refine sum_congr rfl fun j _ => by dsimp [R]; split_ifs <;> simp
  · intro eh₁ heh₁ eh₂ heh₂ hΦ
    obtain ⟨hlo₁, hhi₁, he₁⟩ := hwit eh₁ heh₁
    obtain ⟨hlo₂, hhi₂, he₂⟩ := hwit eh₂ heh₂
    have hround_all : ∀ j : Fin R, rounded β α (witness eh₁) j.val = rounded β α (witness eh₂) j.val := by
      rcases le_total (witness eh₁) (witness eh₂) with hle | hle
      · have hmono (j : Fin R) : rounded β α (witness eh₁) j.val ≤ rounded β α (witness eh₂) j.val :=
          Int.floor_mono (by nlinarith [pow_nonneg hβ_pos.le j.val])
        have hdiff0 : ∑ j : Fin R, (rounded β α (witness eh₂) j.val - rounded β α (witness eh₁) j.val) = 0 := by
          have hsub : Φ (witness eh₂) - Φ (witness eh₁) =
              ∑ j : Fin R, (rounded β α (witness eh₂) j.val - rounded β α (witness eh₁) j.val) := by
            dsimp [Φ]; rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
          linarith
        intro j
        have h0 := (sum_eq_zero_iff_of_nonneg (fun k _ => show 0 ≤ rounded β α (witness eh₂) k.val - rounded β α (witness eh₁) k.val by have := hmono k; omega)).mp hdiff0 j (mem_univ j)
        omega
      · have hmono (j : Fin R) : rounded β α (witness eh₂) j.val ≤ rounded β α (witness eh₁) j.val :=
          Int.floor_mono (by nlinarith [pow_nonneg hβ_pos.le j.val])
        have hdiff0 : ∑ j : Fin R, (rounded β α (witness eh₁) j.val - rounded β α (witness eh₂) j.val) = 0 := by
          have hsub : Φ (witness eh₁) - Φ (witness eh₂) =
              ∑ j : Fin R, (rounded β α (witness eh₁) j.val - rounded β α (witness eh₂) j.val) := by
            dsimp [Φ]; rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
          linarith
        intro j
        have h0 := (sum_eq_zero_iff_of_nonneg (fun k _ => show 0 ≤ rounded β α (witness eh₁) k.val - rounded β α (witness eh₂) k.val by have := hmono k; omega)).mp hdiff0 j (mem_univ j)
        omega
    funext j
    rw [← he₁ j, ← he₂ j]
    unfold error
    have hj1 : rounded β α (witness eh₁) (j.val + 1) = rounded β α (witness eh₂) (j.val + 1) := by
      by_cases hj : j.val + 1 < R
      · exact hround_all ⟨j.val + 1, hj⟩
      · have hR' : j.val + 1 = R := by have := j.isLt; omega
        rw [hR', hR_eq _ hlo₁ hhi₁, hR_eq _ hlo₂ hhi₂]
    rw [hj1, hround_all j]

/-- Splitting a length-`A * 2^s` error word into its head of length `2^s` and tail of length `(A-1) * 2^s`. -/
def headOfSlice {A s : ℕ} (hA : 1 ≤ A) (e : Fin (A * 2 ^ s) → ℤ) : Fin (2 ^ s) → ℤ :=
  fun j => e ⟨j.val, j.isLt.trans_le (Nat.le_mul_of_pos_left _ hA)⟩

def tailOfSlice {A s : ℕ} (hA : 1 ≤ A) (e : Fin (A * 2 ^ s) → ℤ) : Fin ((A - 1) * 2 ^ s) → ℤ :=
  fun j => e ⟨2 ^ s + j.val, by
    have hmul : 2 ^ s + (A - 1) * 2 ^ s = A * 2 ^ s := by
      calc 2 ^ s + (A - 1) * 2 ^ s = 1 * 2 ^ s + (A - 1) * 2 ^ s := by rw [one_mul]
        _ = (1 + (A - 1)) * 2 ^ s := (add_mul ..).symm
        _ = A * 2 ^ s := by rw [Nat.add_sub_cancel' hA]
    omega⟩

/-- Equivalence between `Fin (A * R) → ℤ` and `(Fin R → ℤ) × (Fin ((A-1)*R) → ℤ)`. -/
def splitSliceEquiv {A s : ℕ} (hA : 1 ≤ A) :
    (Fin (A * 2 ^ s) → ℤ) ≃ (Fin (2 ^ s) → ℤ) × (Fin ((A - 1) * 2 ^ s) → ℤ) where
  toFun e := (headOfSlice hA e, tailOfSlice hA e)
  invFun ht j :=
    if hj : j.val < 2 ^ s then ht.1 ⟨j.val, hj⟩
    else ht.2 ⟨j.val - 2 ^ s, by
      have hmul : 2 ^ s + (A - 1) * 2 ^ s = A * 2 ^ s := by
        calc 2 ^ s + (A - 1) * 2 ^ s = 1 * 2 ^ s + (A - 1) * 2 ^ s := by rw [one_mul]
          _ = (1 + (A - 1)) * 2 ^ s := (add_mul ..).symm
          _ = A * 2 ^ s := by rw [Nat.add_sub_cancel' hA]
      omega⟩
  left_inv e := by
    funext j
    dsimp [headOfSlice, tailOfSlice]
    split_ifs with hj
    · rfl
    · congr 1; apply Fin.ext; dsimp; omega
  right_inv ht := by
    apply Prod.ext
    · funext j; dsimp [headOfSlice]; rw [dif_pos j.isLt]
    · funext j; dsimp [tailOfSlice]; rw [dif_neg (by omega)]; exact congrArg ht.2 (Fin.ext (by dsimp; omega))

/-- Sub-probability prediction distribution on `Fin (A * 2^s) → ℤ`, constructed
purely from `(α, y_t)` (and thus determined by the past `(α, y_0, e_0, ..., e_{t-1})`). -/
def futurePred (a b A s : ℕ) (hA : 1 ≤ A) (α : ℝ) (y_t : ℤ)
    (e : Fin (A * 2 ^ s) → ℤ) : ℝ :=
  let eh := headOfSlice hA e
  let et := tailOfSlice hA e
  let M := midCand a b A s α y_t et
  tailPred a b A s et *
    ∑ z ∈ M, (M.card : ℝ)⁻¹ *
      if eh ∈ headCand a b s α z then ((headCand a b s α z).card : ℝ)⁻¹ else 0

theorem futurePred_nonneg {a b A s : ℕ} (ha : 0 < a) (hA2 : 2 ≤ A) (hs : 1 ≤ s)
    (α : ℝ) (y_t : ℤ) (e : Fin (A * 2 ^ s) → ℤ) :
    0 ≤ futurePred a b A s (by omega) α y_t e := by
  unfold futurePred
  apply mul_nonneg (tailPred_pos ha hA2 hs _).le
  refine sum_nonneg fun z _ => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
  split_ifs
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · exact le_rfl

/-- `futurePred` is a sub-probability distribution on `Fin (A * 2^s) → errorAlphabet (a + b)`. -/
theorem sum_futurePred_le_one {a b A s : ℕ} (ha : 0 < a) (hA2 : 2 ≤ A) (hs : 1 ≤ s)
    (α : ℝ) (y_t : ℤ) :
    ∑ e ∈ Fintype.piFinset (fun _ : Fin (A * 2 ^ s) => errorAlphabet (a + b)),
      futurePred a b A s (by omega) α y_t e ≤ 1 := by
  have hA1 : 1 ≤ A := by omega
  let A_full := Fintype.piFinset (fun _ : Fin (A * 2 ^ s) => errorAlphabet (a + b))
  let A_head := Fintype.piFinset (fun _ : Fin (2 ^ s) => errorAlphabet (a + b))
  let A_tail := Fintype.piFinset (fun _ : Fin ((A - 1) * 2 ^ s) => errorAlphabet (a + b))
  have himage : A_full.image (splitSliceEquiv hA1) = A_head ×ˢ A_tail := by
    ext ⟨eh, et⟩
    simp only [mem_image, mem_product, A_full, A_head, A_tail, Fintype.mem_piFinset]
    constructor
    · rintro ⟨e, he, hsp⟩
      have h1 : headOfSlice hA1 e = eh := congrArg Prod.fst hsp
      have h2 : tailOfSlice hA1 e = et := congrArg Prod.snd hsp
      rw [← h1, ← h2]
      exact ⟨fun j => he _, fun j => he _⟩
    · rintro ⟨hh, ht⟩
      refine ⟨(splitSliceEquiv hA1).symm (eh, et), fun j => ?_, (splitSliceEquiv hA1).apply_symm_apply _⟩
      dsimp [splitSliceEquiv]
      split_ifs
      · exact hh _
      · exact ht _
  have hsum_eq : (∑ e ∈ A_full, futurePred a b A s hA1 α y_t e) =
      ∑ et ∈ A_tail, ∑ eh ∈ A_head,
        tailPred a b A s et *
          ∑ z ∈ midCand a b A s α y_t et,
            ((midCand a b A s α y_t et).card : ℝ)⁻¹ *
              if eh ∈ headCand a b s α z then ((headCand a b s α z).card : ℝ)⁻¹ else 0 := by
    have hinj : ∀ e₁ ∈ A_full, ∀ e₂ ∈ A_full, splitSliceEquiv hA1 e₁ = splitSliceEquiv hA1 e₂ → e₁ = e₂ :=
      fun _ _ _ _ h => (splitSliceEquiv hA1).injective h
    rw [sum_comm, ← sum_product', ← himage, sum_image hinj]
    rfl
  rw [hsum_eq]
  calc
    _ = ∑ et ∈ A_tail, tailPred a b A s et *
          ∑ z ∈ midCand a b A s α y_t et,
            ((midCand a b A s α y_t et).card : ℝ)⁻¹ *
              ∑ eh ∈ A_head, if eh ∈ headCand a b s α z then ((headCand a b s α z).card : ℝ)⁻¹ else 0 := by
        refine sum_congr rfl fun et _ => ?_
        rw [← mul_sum]
        congr 1
        rw [sum_comm]
        refine sum_congr rfl fun z _ => ?_
        rw [← mul_sum]
    _ ≤ ∑ et ∈ A_tail, tailPred a b A s et := by
        refine sum_le_sum fun et _ => ?_
        apply mul_le_of_le_one_right (tailPred_pos ha hA2 hs et).le
        have hinner (z : ℤ) :
            (∑ eh ∈ A_head, if eh ∈ headCand a b s α z then ((headCand a b s α z).card : ℝ)⁻¹ else 0) ≤ 1 := by
          have hsub : headCand a b s α z ⊆ A_head := filter_subset _ _
          rw [← sum_filter, show A_head.filter (fun eh => eh ∈ headCand a b s α z) = headCand a b s α z by
            ext eh; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => hsub h]
          rw [sum_const, nsmul_eq_mul]
          by_cases hc : (headCand a b s α z).card = 0
          · simp [hc]
          · rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hc)]
        calc
          _ ≤ ∑ _z ∈ midCand a b A s α y_t et, ((midCand a b A s α y_t et).card : ℝ)⁻¹ * 1 :=
              sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hinner z) (inv_nonneg.mpr (Nat.cast_nonneg _))
          _ ≤ 1 := by
              rw [sum_const, nsmul_eq_mul, mul_one]
              by_cases hc : (midCand a b A s α y_t et).card = 0
              · simp [hc]
              · rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hc)]
    _ = 1 := sum_tailPred ha

/-- Lower bound on `futurePred` for a realized rounded orbit. -/
theorem futurePred_realized_ge {a b A s : ℕ} (ha : 1 < a) (hab : a < b) (hc : a.Coprime b)
    (hA : Real.log ((b : ℝ) / a) < ((A - 1 : ℕ) : ℝ) * Real.log (a : ℝ)) (hA2 : 2 ≤ A) (hs : 1 ≤ s)
    {α x : ℝ} (hα : α ∈ alphaInterval) (t : ℕ) :
    let β := (b : ℝ) / a
    let y := rounded β α x
    let R := 2 ^ s
    let e := errorSlice a b y t (A * R)
    tailPred a b A s (tailOfSlice (by omega) e) * (2 : ℝ)⁻¹ *
        ((1 + (boundaryNearCount β t s α x : ℝ))⁻¹) ≤
      futurePred a b A s (by omega) α (y t) e := by
  dsimp only
  let β := (b : ℝ) / a
  let y := rounded β α x
  let R := 2 ^ s
  let e := errorSlice a b y t (A * R)
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hA1 : 1 ≤ A := by omega
  have hhead : headOfSlice hA1 e = errorSlice a b y t R := rfl
  have htail : tailOfSlice hA1 e = errorSlice a b y (t + R) ((A - 1) * R) := by
    funext j; simp [tailOfSlice, errorSlice, e, R, Nat.add_assoc]
  let z := y (t + R)
  have hz_mem : z ∈ midCand a b A s α (y t) (tailOfSlice hA1 e) := by
    rw [htail]; exact mem_midCand ha0 hab α x t
  have heh_mem : headOfSlice hA1 e ∈ headCand a b s α z := by
    rw [hhead]; exact mem_headCand ha0 hab hα t
  have hM_le2 : (midCand a b A s α (y t) (tailOfSlice hA1 e)).card ≤ 2 :=
    midCand_card_le_two ha hab hc hA hA2 α (y t) _
  have hM_pos : 0 < (midCand a b A s α (y t) (tailOfSlice hA1 e)).card := card_pos.mpr ⟨z, hz_mem⟩
  have hH_le : (headCand a b s α z).card ≤ 1 + boundaryNearCount β t s α x :=
    headCand_card_le ha0 hab α x t
  have hH_pos : 0 < (headCand a b s α z).card := card_pos.mpr ⟨_, heh_mem⟩
  unfold futurePred
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (tailPred_pos ha0 hA2 hs _).le
  have hsingle := single_le_sum
    (f := fun z' => ((midCand a b A s α (y t) (tailOfSlice hA1 e)).card : ℝ)⁻¹ *
      if headOfSlice hA1 e ∈ headCand a b s α z' then ((headCand a b s α z').card : ℝ)⁻¹ else 0)
    (fun z' _ => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (by split_ifs <;> positivity)) hz_mem
  refine le_trans ?_ hsingle
  rw [if_pos heh_mem]
  refine mul_le_mul ?_ ?_ (by positivity) (inv_nonneg.mpr (Nat.cast_nonneg _))
  · exact inv_anti₀ (Nat.cast_pos.mpr hM_pos) (by exact_mod_cast hM_le2)
  · exact inv_anti₀ (Nat.cast_pos.mpr hH_pos) (by exact_mod_cast hH_le)

/-! ### Elementary bounds and measurability for the two excess terms `U¹` and `U²` -/

private theorem max_log_sub_le_mul_exp {r τ : ℝ} (hr : 0 < r) :
    max (Real.log r - τ) 0 ≤ r * Real.exp (-τ) := by
  have hu : 0 < r * Real.exp (-τ) := mul_pos hr (Real.exp_pos _)
  refine max_le ?_ hu.le
  have hlog := Real.log_le_sub_one_of_pos hu
  rw [Real.log_mul hr.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  linarith

private theorem sum_inv_cube_Ico_le (N : ℕ) :
    ∑ s ∈ Ico 1 (N + 1), (((s : ℝ) + 1) ^ 3)⁻¹ ≤ 1 := by
  have hterm (s : ℕ) (hs : s ∈ Ico 1 (N + 1)) :
      (((s : ℝ) + 1) ^ 3)⁻¹ ≤ (s : ℝ)⁻¹ - ((s : ℝ) + 1)⁻¹ := by
    have hs1 : 1 ≤ s := (mem_Ico.mp hs).1
    have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
    have hdiff : (s : ℝ)⁻¹ - ((s : ℝ) + 1)⁻¹ = ((s : ℝ) * ((s : ℝ) + 1))⁻¹ := by
      field_simp; ring
    rw [hdiff]
    exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg ((s : ℝ) + 1)])
  have htel : ∑ s ∈ Ico 1 (N + 1), ((s : ℝ)⁻¹ - ((s : ℝ) + 1)⁻¹) = 1 - ((N : ℝ) + 1)⁻¹ := by
    clear hterm
    induction N with
    | zero => simp
    | succ k ih =>
      rw [sum_Ico_succ_top (by omega : 1 ≤ k + 1), ih]
      push_cast; ring
  calc
    ∑ s ∈ Ico 1 (N + 1), (((s : ℝ) + 1) ^ 3)⁻¹
      ≤ ∑ s ∈ Ico 1 (N + 1), ((s : ℝ)⁻¹ - ((s : ℝ) + 1)⁻¹) := sum_le_sum hterm
    _ = 1 - ((N : ℝ) + 1)⁻¹ := htel
    _ ≤ 1 := sub_le_self _ (inv_nonneg.mpr (by positivity))

private theorem measurable_distanceToInteger_add (u : ℝ) :
    Measurable (fun α : ℝ => distanceToInteger (u + α)) := by
  unfold distanceToInteger
  have h1 : Measurable (fun α : ℝ => u + α) := measurable_const.add measurable_id
  have h2 : Measurable (fun α : ℝ => (⌊u + α + 1 / 2⌋ : ℝ)) :=
    (Measurable.of_discrete (f := fun z : ℤ => (z : ℝ))).comp
      ((Monotone.measurable (fun a b h => Int.floor_mono (by linarith : u + a + 1 / 2 ≤ u + b + 1 / 2))))
  exact continuous_abs.measurable.comp (h1.sub h2)

/-- Measurability of the indicator `α ↦ distanceToInteger (u + α) ≤ η` and its `alphaAvg` bound. -/
theorem alphaAvg_distanceToInteger_le (u : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    IntegrableOn (fun α => if distanceToInteger (u + α) ≤ η then (1 : ℝ) else 0) alphaInterval volume ∧
    alphaAvg (fun α => if distanceToInteger (u + α) ≤ η then (1 : ℝ) else 0) ≤ 12 * η := by
  let S : Set ℝ := {α | distanceToInteger (u + α) ≤ η}
  have hS_meas : MeasurableSet S :=
    measurableSet_le (measurable_distanceToInteger_add u) measurable_const
  have hfin : IsFiniteMeasure (volume.restrict alphaInterval) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_alphaInterval]; exact ENNReal.ofReal_lt_top⟩
  have hint : IntegrableOn (fun α => if distanceToInteger (u + α) ≤ η then (1 : ℝ) else 0) alphaInterval volume := by
    have hmeas : Measurable (fun α => if distanceToInteger (u + α) ≤ η then (1 : ℝ) else 0) :=
      Measurable.ite hS_meas measurable_const measurable_const
    refine Integrable.of_bound (μ := volume.restrict alphaInterval) hmeas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun α => ?_)
    split_ifs <;> norm_num
  refine ⟨hint, ?_⟩
  let k₀ : ℤ := ⌊u + 1 / 3 + 1 / 2⌋
  let B₁ : Set ℝ := Set.Icc ((k₀ : ℝ) - u - η) ((k₀ : ℝ) - u + η)
  let B₂ : Set ℝ := Set.Icc (((k₀ + 1 : ℤ) : ℝ) - u - η) (((k₀ + 1 : ℤ) : ℝ) - u + η)
  have hsub : alphaInterval ∩ S ⊆ B₁ ∪ B₂ := by
    intro α ⟨hα, hdist⟩
    let k : ℤ := ⌊u + α + 1 / 2⌋
    have hk_lo : k₀ ≤ k := Int.floor_mono (by linarith [hα.1])
    have hk_hi : k ≤ k₀ + 1 := by
      rw [← Int.floor_add_one]
      exact Int.floor_mono (by linarith [hα.2])
    have habs : |(u + α) - (k : ℝ)| ≤ η := hdist
    have hcases : k = k₀ ∨ k = k₀ + 1 := by omega
    rcases hcases with hk | hk
    · left
      rw [hk] at habs
      exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
    · right
      rw [hk] at habs
      exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
  have hvol_B1 : volume B₁ ≤ ENNReal.ofReal (2 * η) := by
    dsimp [B₁]; rw [Real.volume_Icc]; ring_nf; rfl
  have hvol_B2 : volume B₂ ≤ ENNReal.ofReal (2 * η) := by
    dsimp [B₂]; rw [Real.volume_Icc]; ring_nf; rfl
  have hvol : volume (alphaInterval ∩ S) ≤ ENNReal.ofReal (4 * η) := by
    calc
      volume (alphaInterval ∩ S) ≤ volume (B₁ ∪ B₂) := measure_mono hsub
      _ ≤ volume B₁ + volume B₂ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (2 * η) + ENNReal.ofReal (2 * η) := add_le_add hvol_B1 hvol_B2
      _ = ENNReal.ofReal (4 * η) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hind : (fun α => if distanceToInteger (u + α) ≤ η then (1 : ℝ) else 0) = S.indicator (1 : ℝ → ℝ) := by
    ext α; simp [S, Set.indicator]
  unfold alphaAvg
  rw [hind, integral_indicator_one hS_meas, Measure.real_def, Measure.restrict_apply hS_meas, Set.inter_comm]
  have htoReal : (volume (alphaInterval ∩ S)).toReal ≤ 4 * η := by
    have hne : volume (alphaInterval ∩ S) ≠ ⊤ :=
      (hvol.trans_lt ENNReal.ofReal_lt_top).ne
    exact ((ENNReal.toReal_le_toReal hne ENNReal.ofReal_ne_top).mpr hvol).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  linarith

/-- Uniform `α`-average bound for `boundaryNearCount`: `E_α[Z_{t,s}] ≤ 12 / (β - 1)`. -/
theorem alphaAvg_boundaryNearCount_le {β : ℝ} (hβ : 1 < β) (t s : ℕ) (x : ℝ) :
    IntegrableOn (fun α => (boundaryNearCount β t s α x : ℝ)) alphaInterval volume ∧
    alphaAvg (fun α => (boundaryNearCount β t s α x : ℝ)) ≤ 12 / (β - 1) := by
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  have hrew : (fun α => (boundaryNearCount β t s α x : ℝ)) =
      fun α => ∑ j ∈ range (2 ^ s),
        if distanceToInteger (β ^ (t + j) * x + α) ≤ β ^ ((j : ℤ) - (2 ^ s : ℤ)) then (1 : ℝ) else 0 := by
    ext α
    unfold boundaryNearCount
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun j _ => by split_ifs <;> simp
  rw [hrew]
  have hterm (j : ℕ) :
      IntegrableOn (fun α => if distanceToInteger (β ^ (t + j) * x + α) ≤ β ^ ((j : ℤ) - (2 ^ s : ℤ)) then (1 : ℝ) else 0)
        alphaInterval volume ∧
      alphaAvg (fun α => if distanceToInteger (β ^ (t + j) * x + α) ≤ β ^ ((j : ℤ) - (2 ^ s : ℤ)) then (1 : ℝ) else 0)
        ≤ 12 * β ^ ((j : ℤ) - (2 ^ s : ℤ)) :=
    alphaAvg_distanceToInteger_le (β ^ (t + j) * x) (zpow_nonneg hβ_pos.le _)
  refine ⟨integrable_finsetSum _ fun j _ => (hterm j).1, ?_⟩
  rw [alphaAvg_sum (range (2 ^ s)) _ fun j _ => (hterm j).1]
  calc
    _ ≤ ∑ j ∈ range (2 ^ s), 12 * β ^ ((j : ℤ) - (2 ^ s : ℤ)) :=
        sum_le_sum fun j _ => (hterm j).2
    _ = 12 * ∑ j ∈ range (2 ^ s), β ^ ((j : ℤ) - (2 ^ s : ℤ)) := (mul_sum ..).symm
    _ ≤ 12 * (1 / (β - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        have hgeom : ∑ j ∈ range (2 ^ s), β ^ ((j : ℤ) - (2 ^ s : ℤ)) ≤ 1 / (β - 1) := by
          have hrev : ∑ j ∈ range (2 ^ s), β ^ ((j : ℤ) - (2 ^ s : ℤ)) =
              ∑ d ∈ range (2 ^ s), β⁻¹ * (β⁻¹) ^ d := by
            rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
            rw [← Equiv.sum_comp (Fin.revPerm (n := 2 ^ s))]
            refine sum_congr rfl fun d _ => ?_
            simp only [Fin.revPerm_apply, Fin.val_rev]
            have hd : d.val < 2 ^ s := d.isLt
            have hsub : ((2 ^ s - (d.val + 1) : ℕ) : ℤ) - (2 ^ s : ℤ) = -((d.val + 1 : ℕ) : ℤ) := by
              zify [Nat.succ_le_of_lt hd]; ring
            rw [hsub, zpow_neg, zpow_natCast, pow_succ', mul_inv_rev, ← inv_pow, mul_comm]
          rw [hrev, ← mul_sum]
          have hinv_pos : 0 ≤ β⁻¹ := inv_nonneg.mpr hβ_pos.le
          have hinv_lt : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
          have hts := (summable_geometric_of_lt_one hinv_pos hinv_lt).sum_le_tsum
            (range (2 ^ s)) (fun _ _ => pow_nonneg hinv_pos _)
          rw [tsum_geometric_of_lt_one hinv_pos hinv_lt] at hts
          have heq : β⁻¹ * (1 - β⁻¹)⁻¹ = 1 / (β - 1) := by
            have h1 : β - 1 ≠ 0 := (sub_pos.mpr hβ).ne'
            field_simp [hβ_pos.ne', h1]
          calc
            β⁻¹ * ∑ d ∈ range (2 ^ s), (β⁻¹) ^ d ≤ β⁻¹ * (1 - β⁻¹)⁻¹ :=
              mul_le_mul_of_nonneg_left hts hinv_pos
            _ = 1 / (β - 1) := heq
        exact hgeom
    _ = 12 / (β - 1) := by ring

/-- Measurability of `α ↦ futurePred a b A s hA α y_t e` on `alphaInterval`. -/
private theorem measurable_futurePred_on_alpha {a b A s : ℕ} (ha : 0 < a) (hab : a < b) (hA : 1 ≤ A)
    (y_t : ℤ) (e : Fin (A * 2 ^ s) → ℤ) :
    ∃ f : ℝ → ℝ, Measurable f ∧ ∀ α ∈ alphaInterval,
      futurePred a b A s hA α y_t e = f α := by
  let β := (b : ℝ) / a
  let R := 2 ^ s
  let m := (A - 1) * R
  have hβ_pos : 0 < β := div_pos (Nat.cast_pos.mpr (ha.trans hab)) (Nat.cast_pos.mpr ha)
  have hβ_gt1 : 1 < β := (one_lt_div (Nat.cast_pos.mpr ha)).mpr (Nat.cast_lt.mpr hab)
  let eh := headOfSlice hA e
  let et := tailOfSlice hA e
  let A_head := Fintype.piFinset (fun _ : Fin R => errorAlphabet (a + b))
  -- Uniform finite superset `M_box` containing `midCand a b A s α y_t et` for all `α ∈ [1/3, 2/3]`.
  let zLo : ℤ := ⌊β ^ R * ((y_t : ℝ) - 2 / 3) + 1 / 3⌋
  let zHi : ℤ := ⌊β ^ R * ((y_t : ℝ) + 1 - 1 / 3) + 2 / 3⌋
  let M_box : Finset ℤ := Icc zLo zHi
  have hM_sub : ∀ α ∈ alphaInterval, midCand a b A s α y_t et ⊆ M_box := by
    intro α hα z hz
    have h1 := mem_Icc.mp (mem_filter.mp hz).1
    refine mem_Icc.mpr ⟨?_, ?_⟩
    · exact (Int.floor_mono (by
        have := mul_le_mul_of_nonneg_left (show (y_t : ℝ) - 2 / 3 ≤ (y_t : ℝ) - α by linarith [hα.2]) (pow_nonneg hβ_pos.le R)
        linarith [hα.1])).trans h1.1
    · exact h1.2.trans (Int.floor_mono (by
        have := mul_le_mul_of_nonneg_left (show (y_t : ℝ) + 1 - α ≤ (y_t : ℝ) + 1 - 1 / 3 by linarith [hα.1]) (pow_nonneg hβ_pos.le R)
        linarith [hα.2]))
  -- Measurability of `{α | z ∈ midCand a b A s α y_t et}`.
  have hmid_meas (z : ℤ) : MeasurableSet {α : ℝ | z ∈ midCand a b A s α y_t et} := by
    have hlo_meas : Measurable (fun α : ℝ => ⌊β ^ R * ((y_t : ℝ) - α) + α⌋) := by
      have hanti : Antitone (fun α : ℝ => ⌊β ^ R * ((y_t : ℝ) - α) + α⌋) := by
        intro α₁ α₂ hle
        apply Int.floor_mono
        have h1 : 1 ≤ β ^ R := one_le_pow₀ hβ_gt1.le
        nlinarith
      exact hanti.measurable
    have hhi_meas : Measurable (fun α : ℝ => ⌊β ^ R * ((y_t : ℝ) + 1 - α) + α⌋) := by
      have hanti : Antitone (fun α : ℝ => ⌊β ^ R * ((y_t : ℝ) + 1 - α) + α⌋) := by
        intro α₁ α₂ hle
        apply Int.floor_mono
        have h1 : 1 ≤ β ^ R := one_le_pow₀ hβ_gt1.le
        nlinarith
      exact hanti.measurable
    let S_tail : ℤ := ∑ i : Fin m, et i * (a : ℤ) ^ i.val * (b : ℤ) ^ (m - 1 - i.val)
    have hset : {α : ℝ | z ∈ midCand a b A s α y_t et} =
        ({α | ⌊β ^ R * ((y_t : ℝ) - α) + α⌋ ≤ z} ∩ {α | z ≤ ⌊β ^ R * ((y_t : ℝ) + 1 - α) + α⌋}) ∩
        {α | (a : ℤ) ^ m ∣ ((b : ℤ) ^ m * z + S_tail)} := by
      ext α; simp [midCand, S_tail, m, R, β]
    rw [hset]
    exact ((measurableSet_le hlo_meas measurable_const).inter
      (measurableSet_le measurable_const hhi_meas)).inter (MeasurableSet.const _)
  -- Measurability of `{α | eh' ∈ headCand a b s α z}` via countable union over `q : ℚ`.
  have hhead_meas (z : ℤ) (eh' : Fin R → ℤ) : MeasurableSet {α : ℝ | eh' ∈ headCand a b s α z} := by
    have hset : {α : ℝ | eh' ∈ headCand a b s α z} =
        {α : ℝ | eh' ∈ A_head} ∩ ⋃ q : ℚ,
          ({α : ℝ | ((z : ℝ) - α) / β ^ R ≤ (q : ℝ)} ∩
           {α : ℝ | (q : ℝ) < ((z : ℝ) + 1 - α) / β ^ R} ∩
           ⋂ j : Fin R, {α : ℝ | error a b (rounded β α (q : ℝ)) j.val = eh' j}) := by
      ext α
      simp [headCand, A_head, R, β, and_assoc]
    rw [hset]
    refine (MeasurableSet.const _).inter (MeasurableSet.iUnion fun q => ?_)
    refine ((measurableSet_le (by fun_prop) measurable_const).inter
      (measurableSet_lt measurable_const (by fun_prop))).inter
      (MeasurableSet.iInter fun j => ?_)
    have herr_meas : Measurable (fun α : ℝ => error a b (rounded β α (q : ℝ)) j.val) := by
      have hm (k : ℕ) : Measurable (fun α : ℝ => rounded β α (q : ℝ) k) :=
        Monotone.measurable fun α₁ α₂ h => Int.floor_mono (by linarith)
      exact (measurable_const.mul (hm (j.val + 1))).sub (measurable_const.mul (hm j.val))
    exact measurableSet_eq_fun herr_meas measurable_const
  let mCard (α : ℝ) : ℝ := ∑ z ∈ M_box, if z ∈ midCand a b A s α y_t et then (1 : ℝ) else 0
  let hCard (z : ℤ) (α : ℝ) : ℝ := ∑ eh' ∈ A_head, if eh' ∈ headCand a b s α z then (1 : ℝ) else 0
  let f (α : ℝ) : ℝ :=
    tailPred a b A s et *
      ∑ z ∈ M_box,
        if z ∈ midCand a b A s α y_t et then
          (mCard α)⁻¹ * (if eh ∈ headCand a b s α z then (hCard z α)⁻¹ else 0)
        else 0
  have hmCard_meas : Measurable mCard :=
    Finset.measurable_sum M_box fun z _ => Measurable.ite (hmid_meas z) measurable_const measurable_const
  have hhCard_meas (z : ℤ) : Measurable (hCard z) :=
    Finset.measurable_sum A_head fun eh' _ => Measurable.ite (hhead_meas z eh') measurable_const measurable_const
  have hf_meas : Measurable f := by
    refine measurable_const.mul (Finset.measurable_sum M_box fun z _ => ?_)
    refine Measurable.ite (hmid_meas z) ?_ measurable_const
    exact hmCard_meas.inv.mul (Measurable.ite (hhead_meas z eh) (hhCard_meas z).inv measurable_const)
  refine ⟨f, hf_meas, fun α hα => ?_⟩
  have hm_eq : mCard α = ((midCand a b A s α y_t et).card : ℝ) := by
    dsimp [mCard]
    rw [← sum_filter, show M_box.filter (fun z => z ∈ midCand a b A s α y_t et) = midCand a b A s α y_t et by
      ext z; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => hM_sub α hα h]
    simp
  have hh_eq (z : ℤ) : hCard z α = ((headCand a b s α z).card : ℝ) := by
    dsimp [hCard]
    have hsub : headCand a b s α z ⊆ A_head := filter_subset _ _
    rw [← sum_filter, show A_head.filter (fun eh' => eh' ∈ headCand a b s α z) = headCand a b s α z by
      ext eh'; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => hsub h]
    simp
  dsimp [f, futurePred]
  congr 1
  rw [← sum_filter, show M_box.filter (fun z => z ∈ midCand a b A s α y_t et) = midCand a b A s α y_t et by
    ext z; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => hM_sub α hα h]
  refine sum_congr rfl fun z _ => ?_
  rw [hm_eq, hh_eq z]

/-! ### Simultaneous excess variables `U¹`, `U²`, and `U = U¹ + U²` for Eq (40) -/

/-- Excess term `U¹_{t,s}` from comparing the true conditional law against `futurePred`. -/
def predExcess1 {Ω : Type*} (a b A n K : ℕ) (hA : 1 ≤ A) (B : ℝ)
    (I : Finset Ω) (p : Ω → ℝ) (y : Ω → ℕ → ℤ) (α : ℝ) (t s : ℕ) (w : Ω) : ℝ :=
  if candidateWidth a b (y w) n t ≤ K ∧ 1 ≤ s ∧ t + A * 2 ^ s ≤ n then
    if 0 < sliceMass a b I p y t (A * 2 ^ s) w ∧ 0 < pastMass a b I p y t w then
      max (Real.log (futurePred a b A s hA α (y w t) (errorSlice a b (y w) t (A * 2 ^ s)) /
          (sliceMass a b I p y t (A * 2 ^ s) w / pastMass a b I p y t w)) -
        3 * Real.log ((s : ℝ) + 1)) 0
    else
      ∑ j ∈ range (2 ^ s), truncSelfInfo a b n K B I p y (t + j) w
  else 0

/-- Excess term `U²_{t,s}` from the rounding-boundary count `boundaryNearCount`. -/
def predExcess2 {Ω : Type*} (a b A n K : ℕ)
    (x : Ω → ℝ) (y : Ω → ℕ → ℤ) (α : ℝ) (t s : ℕ) (w : Ω) : ℝ :=
  if candidateWidth a b (y w) n t ≤ K ∧ 1 ≤ s ∧ t + A * 2 ^ s ≤ n then
    max (Real.log (1 + (boundaryNearCount ((b : ℝ) / a) t s α (x w) : ℝ)) -
      3 * Real.log ((s : ℝ) + 1)) 0
  else 0

/-- Combined excess variable `U_{t,s} = U¹_{t,s} + U²_{t,s}` of equation (40),
defined simultaneously for all positions `t`, scales `s`, and sample points `(α, w)`. -/
def predExcess {Ω : Type*} (a b A n K : ℕ) (hA : 1 ≤ A) (B : ℝ)
    (I : Finset Ω) (p x : Ω → ℝ) (y : Ω → ℕ → ℤ) (α : ℝ) (t s : ℕ) (w : Ω) : ℝ :=
  predExcess1 a b A n K hA B I p y α t s w + predExcess2 a b A n K x y α t s w

theorem predExcess1_nonneg {Ω : Type*} (a b A n K : ℕ) (hA : 1 ≤ A) {B : ℝ} (hB : 0 ≤ B)
    (I : Finset Ω) (p : Ω → ℝ) (y : Ω → ℕ → ℤ) (hp : ∀ u ∈ I, 0 ≤ p u)
    (α : ℝ) (t s : ℕ) (w : Ω) :
    0 ≤ predExcess1 a b A n K hA B I p y α t s w := by
  unfold predExcess1
  split_ifs
  · exact le_max_right _ _
  · exact sum_nonneg fun j _ => truncSelfInfo_nonneg a b n K hB I p y hp (t + j) w
  · exact le_rfl

theorem predExcess2_nonneg {Ω : Type*} (a b A n K : ℕ)
    (x : Ω → ℝ) (y : Ω → ℕ → ℤ) (α : ℝ) (t s : ℕ) (w : Ω) :
    0 ≤ predExcess2 a b A n K x y α t s w := by
  unfold predExcess2
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

theorem predExcess_nonneg {Ω : Type*} (a b A n K : ℕ) (hA : 1 ≤ A) {B : ℝ} (hB : 0 ≤ B)
    (I : Finset Ω) (p x : Ω → ℝ) (y : Ω → ℕ → ℤ) (hp : ∀ u ∈ I, 0 ≤ p u)
    (α : ℝ) (t s : ℕ) (w : Ω) :
    0 ≤ predExcess a b A n K hA B I p x y α t s w :=
  add_nonneg (predExcess1_nonneg a b A n K hA hB I p y hp α t s w)
    (predExcess2_nonneg a b A n K x y α t s w)

theorem predExcess_eq_zero_of_not_candidate {Ω : Type*} (a b A n K : ℕ) (hA : 1 ≤ A) (B : ℝ)
    (I : Finset Ω) (p x : Ω → ℝ) (y : Ω → ℕ → ℤ) (α : ℝ) (t s : ℕ) (w : Ω)
    (hnc : K < candidateWidth a b (y w) n t) :
    predExcess a b A n K hA B I p x y α t s w = 0 := by
  have hn : ¬ (candidateWidth a b (y w) n t ≤ K ∧ 1 ≤ s ∧ t + A * 2 ^ s ≤ n) := by omega
  unfold predExcess predExcess1 predExcess2
  rw [if_neg hn, if_neg hn, add_zero]

/-- Pointwise inequality of Eq (40) for every candidate position `t`, scale `s ≥ 1`
with `t + A * 2^s ≤ n`, and every `(α, w)` with `α ∈ [1/3, 2/3]`. -/
theorem truncSelfInfo_window_pointwise_le {a b A : ℕ} (ha : 1 < a) (hab : a < b) (hc : a.Coprime b)
    (hA : Real.log ((b : ℝ) / a) < ((A - 1 : ℕ) : ℝ) * Real.log (a : ℝ)) (hA2 : 2 ≤ A)
    {n K t s : ℕ} {B : ℝ} (hs : 1 ≤ s) (htn : t + A * 2 ^ s ≤ n)
    {α : ℝ} (hα : α ∈ alphaInterval)
    {Ω : Type*} (I : Finset Ω) (p x : Ω → ℝ) (hp : ∀ u ∈ I, 0 ≤ p u)
    {w : Ω} (hcand : candidateWidth a b (rounded ((b : ℝ) / a) α (x w)) n t ≤ K) :
    let β := (b : ℝ) / a
    let y (u : Ω) := rounded β α (x u)
    let J := (((errorAlphabet (a + b)).erase 0).card : ℝ)
    let C : ℝ := max (Real.log A + Real.log 2 + Real.log J) (7 + 2 / Real.log 2)
    (∑ j ∈ range (2 ^ s), truncSelfInfo a b n K B I p y (t + j) w) ≤
      C * (s : ℝ) * (eventCount a b (y w) (t + 2 ^ s) ((A - 1) * 2 ^ s) : ℝ) +
        C * Real.log ((s : ℝ) + 1) +
        predExcess a b A n K (by omega) B I p x y α t s w := by
  dsimp only
  let β := (b : ℝ) / a
  let y (u : Ω) := rounded β α (x u)
  let R := 2 ^ s
  let J := (((errorAlphabet (a + b)).erase 0).card : ℝ)
  let C : ℝ := max (Real.log A + Real.log 2 + Real.log J) (7 + 2 / Real.log 2)
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hA1 : 1 ≤ A := by omega
  have hcond : candidateWidth a b (y w) n t ≤ K ∧ 1 ≤ s ∧ t + A * 2 ^ s ≤ n := ⟨hcand, hs, htn⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogs : Real.log 2 ≤ Real.log ((s : ℝ) + 1) := by
    have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    exact Real.log_le_log (by norm_num) (by linarith)
  have hC_pos : 0 ≤ C := le_trans (by positivity) (le_max_right _ _)
  by_cases hpos : 0 < sliceMass a b I p y t (A * R) w ∧ 0 < pastMass a b I p y t w
  · -- Main case: positive conditional slice probability.
    have hRm : R ≤ A * R := Nat.le_mul_of_pos_left R hA1
    have hchain := sum_truncSelfInfo_le_neg_log_sliceMass a b n K B I p y hp t hRm hpos.1
    let P_cond := sliceMass a b I p y t (A * R) w / pastMass a b I p y t w
    have hP_pos : 0 < P_cond := div_pos hpos.1 hpos.2
    let Q := futurePred a b A s hA1 α (y w t) (errorSlice a b (y w) t (A * R))
    have hQ_ge := futurePred_realized_ge ha hab hc hA hA2 hs hα t (x := x w)
    have hQ_pos : 0 < Q := lt_of_lt_of_le
      (mul_pos (mul_pos (tailPred_pos ha0 hA2 hs _) (by norm_num)) (by positivity)) hQ_ge
    -- Split `-log P_cond = -log Q + log (Q / P_cond)`.
    have hsplit : -Real.log P_cond = -Real.log Q + Real.log (Q / P_cond) := by
      rw [Real.log_div hQ_pos.ne' hP_pos.ne']; ring
    -- Bound `-log Q` using `hQ_ge` and `neg_log_tailPred_le`.
    have hneg_log_Q : -Real.log Q ≤
        -Real.log (tailPred a b A s (tailOfSlice hA1 (errorSlice a b (y w) t (A * R)))) +
          Real.log 2 + Real.log (1 + (boundaryNearCount β t s α (x w) : ℝ)) := by
      have h1 := Real.log_le_log
        (mul_pos (mul_pos (tailPred_pos ha0 hA2 hs _) (by norm_num)) (by positivity)) hQ_ge
      rw [Real.log_mul (mul_pos (tailPred_pos ha0 hA2 hs _) (by norm_num)).ne' (by positivity),
        Real.log_mul (tailPred_pos ha0 hA2 hs _).ne' (by norm_num),
        Real.log_inv, Real.log_inv] at h1
      linarith
    have htail_cost := neg_log_tailPred_le (a := a) (b := b) ha0 hA2 hs
      (tailOfSlice hA1 (errorSlice a b (y w) t (A * R)))
    have hcount_eq : (univ.filter fun j : Fin ((A - 1) * R) =>
        tailOfSlice hA1 (errorSlice a b (y w) t (A * R)) j ≠ 0).card =
        eventCount a b (y w) (t + R) ((A - 1) * R) := by
      unfold eventCount tailOfSlice errorSlice
      rw [card_filter, card_filter]
      dsimp only
      rw [Fin.sum_univ_eq_sum_range (fun j => if error a b (y w) (t + (2 ^ s + j)) ≠ 0 then 1 else 0)]
      refine sum_congr rfl fun j _ => ?_
      dsimp only [R]
      simp only [Nat.add_assoc]
    rw [hcount_eq] at htail_cost
    have hU1 : Real.log (Q / P_cond) ≤
        3 * Real.log ((s : ℝ) + 1) + predExcess1 a b A n K hA1 B I p y α t s w := by
      unfold predExcess1
      rw [if_pos hcond, if_pos hpos]
      have hmax := le_max_left (Real.log (Q / P_cond) - 3 * Real.log ((s : ℝ) + 1)) 0
      dsimp only [Q, P_cond, R] at hmax ⊢
      linarith
    have hU2 : Real.log (1 + (boundaryNearCount β t s α (x w) : ℝ)) ≤
        3 * Real.log ((s : ℝ) + 1) + predExcess2 a b A n K x y α t s w := by
      unfold predExcess2
      rw [if_pos hcond]
      have := le_max_left (Real.log (1 + (boundaryNearCount β t s α (x w) : ℝ)) - 3 * Real.log ((s : ℝ) + 1)) 0
      linarith
    have hconst_log : 2 + Real.log 2 + 6 * Real.log ((s : ℝ) + 1) ≤ C * Real.log ((s : ℝ) + 1) := by
      have h2_le : 2 ≤ (2 / Real.log 2) * Real.log ((s : ℝ) + 1) := by
        have h := mul_le_mul_of_nonneg_left hlogs (show 0 ≤ 2 / Real.log 2 by positivity)
        have hsimp : 2 / Real.log 2 * Real.log 2 = 2 := by field_simp [hlog2.ne']
        linarith
      have hC_ge : 7 + 2 / Real.log 2 ≤ C := le_max_right _ _
      nlinarith
    have htail_C : (Real.log A + Real.log 2 + Real.log J) * (s : ℝ) *
        (eventCount a b (y w) (t + R) ((A - 1) * R) : ℝ) ≤
        C * (s : ℝ) * (eventCount a b (y w) (t + R) ((A - 1) * R) : ℝ) := by
      have hC_ge : Real.log A + Real.log 2 + Real.log J ≤ C := le_max_left _ _
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC_ge (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    unfold predExcess
    linarith
  · -- Zero-mass corner case: `U¹` absorbs the sum directly.
    have hU1 : predExcess1 a b A n K hA1 B I p y α t s w =
        ∑ j ∈ range R, truncSelfInfo a b n K B I p y (t + j) w := by
      unfold predExcess1
      rw [if_pos hcond, if_neg hpos]
    unfold predExcess
    rw [hU1]
    have hnonneg1 : 0 ≤ C * (s : ℝ) * (eventCount a b (y w) (t + R) ((A - 1) * R) : ℝ) :=
      mul_nonneg (mul_nonneg hC_pos (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hnonneg2 : 0 ≤ C * Real.log ((s : ℝ) + 1) := mul_nonneg hC_pos (hlog2.le.trans hlogs)
    have hnonneg3 : 0 ≤ predExcess2 a b A n K x y α t s w :=
      predExcess2_nonneg a b A n K x y α t s w
    linarith

/-- Expectation of `U¹` for a fixed `α ∈ [1/3, 2/3]` is bounded by `2(K+1)(E[k] + 1)`. -/
theorem sum_predExcess1_le_of_alpha {a b A : ℕ} (ha : 1 < a) (_hab : a < b) (hc : a.Coprime b) (hA2 : 2 ≤ A)
    (n K : ℕ) (B : ℝ) {α : ℝ} (hα : α ∈ alphaInterval)
    {Ω : Type*} (I : Finset Ω) (p x : Ω → ℝ)
    (hp : ∀ w ∈ I, 0 ≤ p w) (hp₁ : ∑ w ∈ I, p w = 1) :
    let β := (b : ℝ) / a
    let y (w : Ω) := rounded β α (x w)
    (∑ w ∈ I, p w * ∑ t ∈ range n, ∑ s ∈ Ico 1 (n + 1),
        predExcess1 a b A n K (by omega) B I p y α t s w) ≤
      2 * ((K : ℝ) + 1) * ((∑ w ∈ I, p w * (eventCount a b (y w) 0 n : ℝ)) + 1) := by
  dsimp only
  let β := (b : ℝ) / a
  let y (w : Ω) := rounded β α (x w)
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hA1 : 1 ≤ A := by omega
  have hts (t : ℕ) (ht : t ∈ range n) (s : ℕ) (hs : s ∈ Ico 1 (n + 1)) :
      (∑ w ∈ I, p w * predExcess1 a b A n K hA1 B I p y α t s w) ≤
        (∑ w ∈ I, if candidateWidth a b (y w) n t ≤ K then p w else 0) * (((s : ℝ) + 1) ^ 3)⁻¹ := by
    have hs1 : 1 ≤ s := (mem_Ico.mp hs).1
    by_cases htn : t + A * 2 ^ s ≤ n
    · -- Partition `I` by `orbitPast t`.
      rw [← sum_fiberwise_of_maps_to (t := I.image (fun w => orbitPast a b (y w) t))
        (g := fun w => orbitPast a b (y w) t) (fun w hw => mem_image_of_mem _ hw)]
      rw [← sum_fiberwise_of_maps_to (t := I.image (fun w => orbitPast a b (y w) t))
        (g := fun w => orbitPast a b (y w) t) (fun w hw => mem_image_of_mem _ hw)
        (fun w => if candidateWidth a b (y w) n t ≤ K then p w else 0)]
      rw [sum_mul]
      refine sum_le_sum fun h hh => ?_
      obtain ⟨w₀, _, hw₀h⟩ := mem_image.mp hh
      let E := I.filter (fun u => orbitPast a b (y u) t = h)
      have hcw_eq (w : Ω) (hw : w ∈ E) : candidateWidth a b (y w) n t = candidateWidth a b (y w₀) n t := by
        have hpast := (mem_filter.mp hw).2.trans hw₀h.symm
        exact candidateWidth_eq_of_past_eq ha0 (congrArg Prod.fst hpast)
          (fun j hj => congrFun (congrArg Prod.snd hpast) ⟨j, hj⟩)
      have hyt_eq (w : Ω) (hw : w ∈ E) : y w t = y w₀ t := by
        have hpast := (mem_filter.mp hw).2.trans hw₀h.symm
        have h0 : y w 0 = y w₀ 0 := congrArg Prod.fst hpast
        have he (j : ℕ) (hj : j < t) : error a b (y w) j = error a b (y w₀) j :=
          congrFun (congrArg Prod.snd hpast) ⟨j, hj⟩
        have haZ : (a : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr ha0.ne'
        have hrec : ∀ k ≤ t, y w k = y w₀ k := by
          intro k hk
          induction k with
          | zero => exact h0
          | succ k ih =>
            have hk' := he k (by omega)
            unfold error at hk'
            rw [ih (by omega)] at hk'
            exact mul_left_cancel₀ haZ (sub_left_inj.mp hk')
        exact hrec t le_rfl
      by_cases hcw : candidateWidth a b (y w₀) n t ≤ K
      · have hcand_all : ∀ w ∈ E, (if candidateWidth a b (y w) n t ≤ K then p w else 0) = p w :=
          fun w hw => if_pos (by rwa [hcw_eq w hw])
        rw [sum_congr rfl hcand_all]
        let A_full := Fintype.piFinset (fun _ : Fin (A * 2 ^ s) => errorAlphabet (a + b))
        have hslice_mem (w : Ω) : errorSlice a b (y w) t (A * 2 ^ s) ∈ A_full := by
          rw [Fintype.mem_piFinset]
          intro j
          have h1 := abs_error_le (b := b) ha0.ne' (x := x w) hα (t + j.val)
          have h2 : |(error a b (y w) (t + j.val) : ℝ)| ≤ (a : ℝ) + b :=
            h1.trans (mul_le_of_le_one_left (by positivity) (by norm_num))
          exact mem_Icc.mpr (abs_le.mp (by exact_mod_cast h2))
        rw [← sum_fiberwise_of_maps_to (s := E) (t := A_full)
          (g := fun w => errorSlice a b (y w) t (A * 2 ^ s)) (fun w _ => hslice_mem w)]
        let W := ∑ u ∈ E, p u
        have hW_nonneg : 0 ≤ W := sum_nonneg fun u hu => hp u (mem_filter.mp hu).1
        calc
          _ ≤ ∑ e ∈ A_full, W * futurePred a b A s hA1 α (y w₀ t) e * (((s : ℝ) + 1) ^ 3)⁻¹ := by
              refine sum_le_sum fun e _ => ?_
              let Fe := E.filter (fun w => errorSlice a b (y w) t (A * 2 ^ s) = e)
              let m_e := ∑ w ∈ Fe, p w
              have hme_nonneg : 0 ≤ m_e := sum_nonneg fun w hw => hp w (mem_filter.mp (mem_filter.mp hw).1).1
              have hpm (w) (hw : w ∈ Fe) : pastMass a b I p y t w = W := by
                unfold pastMass
                dsimp [W, E]
                rw [(mem_filter.mp (mem_filter.mp hw).1).2]
              have hsm (w) (hw : w ∈ Fe) : sliceMass a b I p y t (A * 2 ^ s) w = m_e := by
                unfold sliceMass
                dsimp [m_e, Fe, E]
                refine sum_congr ?_ (fun _ _ => rfl)
                ext u
                simp only [mem_filter]
                have hwh := (mem_filter.mp (mem_filter.mp hw).1).2
                have hwe := (mem_filter.mp hw).2
                exact ⟨fun ⟨huI, hp1, he1⟩ => ⟨⟨huI, hp1.trans hwh⟩, he1.trans hwe⟩,
                  fun ⟨⟨huI, hp1⟩, he1⟩ => ⟨huI, hp1.trans hwh.symm, he1.trans hwe.symm⟩⟩
              by_cases hme0 : m_e = 0
              · have hpz (w) (hw : w ∈ Fe) : p w = 0 :=
                  le_antisymm ((single_le_sum (fun u hu => hp u (mem_filter.mp (mem_filter.mp hu).1).1) hw).trans_eq hme0)
                    (hp w (mem_filter.mp (mem_filter.mp hw).1).1)
                rw [sum_eq_zero fun w hw => by rw [hpz w hw, zero_mul]]
                exact mul_nonneg (mul_nonneg hW_nonneg (futurePred_nonneg ha0 hA2 hs1 α (y w₀ t) e)) (by positivity)
              · have hme_pos : 0 < m_e := lt_of_le_of_ne hme_nonneg (Ne.symm hme0)
                have hW_pos : 0 < W := hme_pos.trans_le
                  (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun u hu _ => hp u (mem_filter.mp hu).1))
                have hval (w) (hw : w ∈ Fe) :
                    predExcess1 a b A n K hA1 B I p y α t s w =
                      max (Real.log (futurePred a b A s hA1 α (y w₀ t) e / (m_e / W)) -
                        3 * Real.log ((s : ℝ) + 1)) 0 := by
                  have hwE := (mem_filter.mp hw).1
                  unfold predExcess1
                  rw [if_pos ⟨by rwa [hcw_eq w hwE], hs1, htn⟩,
                    if_pos ⟨by rwa [hsm w hw], by rwa [hpm w hw]⟩,
                    hyt_eq w hwE, (mem_filter.mp hw).2, hsm w hw, hpm w hw]
                rw [sum_congr rfl fun w hw => by rw [hval w hw], ← sum_mul]
                change m_e * max (Real.log (futurePred a b A s hA1 α (y w₀ t) e / (m_e / W)) -
                    3 * Real.log ((s : ℝ) + 1)) 0 ≤ _
                by_cases hq0 : futurePred a b A s hA1 α (y w₀ t) e = 0
                · rw [hq0, zero_div, Real.log_zero, zero_sub, max_eq_right
                    (neg_nonpos.mpr (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) s])))),
                    mul_zero, mul_zero, zero_mul]
                · have hq_pos : 0 < futurePred a b A s hA1 α (y w₀ t) e :=
                    lt_of_le_of_ne (futurePred_nonneg ha0 hA2 hs1 α (y w₀ t) e) (Ne.symm hq0)
                  have hmax := max_log_sub_le_mul_exp (div_pos hq_pos (div_pos hme_pos hW_pos))
                    (τ := 3 * Real.log ((s : ℝ) + 1))
                  have hexp : Real.exp (-(3 * Real.log ((s : ℝ) + 1))) = (((s : ℝ) + 1) ^ 3)⁻¹ := by
                    rw [Real.exp_neg, show 3 * Real.log ((s : ℝ) + 1) = Real.log (((s : ℝ) + 1) ^ 3) by
                      rw [Real.log_pow]; ring, Real.exp_log (by positivity)]
                  rw [hexp] at hmax
                  have hmul := mul_le_mul_of_nonneg_left hmax hme_pos.le
                  refine hmul.trans_eq ?_
                  field_simp [hme_pos.ne', hW_pos.ne']
          _ = W * (∑ e ∈ A_full, futurePred a b A s hA1 α (y w₀ t) e) * (((s : ℝ) + 1) ^ 3)⁻¹ := by
              rw [← sum_mul, ← mul_sum]
          _ ≤ W * (((s : ℝ) + 1) ^ 3)⁻¹ := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_of_le_one_right hW_nonneg (sum_futurePred_le_one ha0 hA2 hs1 α (y w₀ t))
      · have h0 : ∀ w ∈ E, p w * predExcess1 a b A n K hA1 B I p y α t s w = 0 := by
          intro w hw
          unfold predExcess1
          rw [if_neg (by rw [hcw_eq w hw]; exact fun h => hcw h.1), mul_zero]
        have h0' : ∀ w ∈ E, (if candidateWidth a b (y w) n t ≤ K then p w else 0) = 0 :=
          fun w hw => if_neg (by rw [hcw_eq w hw]; exact hcw)
        rw [sum_eq_zero h0, sum_eq_zero h0', zero_mul]
    · have h0 : ∀ w ∈ I, p w * predExcess1 a b A n K hA1 B I p y α t s w = 0 := by
        intro w _
        unfold predExcess1
        rw [if_neg (fun h => htn h.2.2), mul_zero]
      rw [sum_eq_zero h0]
      exact mul_nonneg (sum_nonneg fun w hw => by split_ifs; exact hp w hw; exact le_rfl) (by positivity)
  calc
    (∑ w ∈ I, p w * ∑ t ∈ range n, ∑ s ∈ Ico 1 (n + 1),
        predExcess1 a b A n K hA1 B I p y α t s w)
      = ∑ t ∈ range n, ∑ s ∈ Ico 1 (n + 1), ∑ w ∈ I,
          p w * predExcess1 a b A n K hA1 B I p y α t s w := by
        simp_rw [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun t _ => sum_comm
    _ ≤ ∑ t ∈ range n, ∑ s ∈ Ico 1 (n + 1),
          (∑ w ∈ I, if candidateWidth a b (y w) n t ≤ K then p w else 0) * (((s : ℝ) + 1) ^ 3)⁻¹ :=
        sum_le_sum fun t ht => sum_le_sum fun s hs => hts t ht s hs
    _ = (∑ t ∈ range n, ∑ w ∈ I, if candidateWidth a b (y w) n t ≤ K then p w else 0) *
          (∑ s ∈ Ico 1 (n + 1), (((s : ℝ) + 1) ^ 3)⁻¹) := by
        simp_rw [← mul_sum]; rw [← sum_mul]
    _ ≤ (∑ t ∈ range n, ∑ w ∈ I, if candidateWidth a b (y w) n t ≤ K then p w else 0) :=
        mul_le_of_le_one_right
          (sum_nonneg fun _ _ => sum_nonneg fun w hw => by split_ifs; exact hp w hw; exact le_rfl)
          (sum_inv_cube_Ico_le n)
    _ = ∑ w ∈ I, p w * (((range n).filter fun t => candidateWidth a b (y w) n t ≤ K).card : ℝ) := by
        rw [sum_comm]
        refine sum_congr rfl fun w _ => ?_
        rw [card_filter, Nat.cast_sum, mul_sum]
        refine sum_congr rfl fun t _ => by split_ifs <;> simp
    _ ≤ ∑ w ∈ I, p w * (2 * ((K : ℝ) + 1) * ((eventCount a b (y w) 0 n : ℝ) + 1)) := by
        refine sum_le_sum fun w hw => mul_le_mul_of_nonneg_left ?_ (hp w hw)
        exact_mod_cast candidate_card_le hc (y w) n K
    _ = 2 * ((K : ℝ) + 1) * ((∑ w ∈ I, p w * (eventCount a b (y w) 0 n : ℝ)) + 1) := by
        have hrew : ∀ w ∈ I, p w * (2 * ((K : ℝ) + 1) * ((eventCount a b (y w) 0 n : ℝ) + 1)) =
            2 * ((K : ℝ) + 1) * (p w * (eventCount a b (y w) 0 n : ℝ) + p w) := fun w _ => by ring
        rw [sum_congr rfl hrew, ← mul_sum, sum_add_distrib, hp₁]

/-- Integrability of `α ↦ ∑ w ∈ I, p w * ∑ t, ∑ s, predExcess1 ...` on `alphaInterval`. -/
theorem integrableOn_sum_predExcess1 {a b A : ℕ} (ha : 1 < a) (hab : a < b) (hc : a.Coprime b) (hA2 : 2 ≤ A)
    (n K : ℕ) {B : ℝ} (hB : 0 ≤ B)
    {Ω : Type*} (I : Finset Ω) (p x : Ω → ℝ)
    (hp : ∀ w ∈ I, 0 ≤ p w) (hp₁ : ∑ w ∈ I, p w = 1) :
    let β := (b : ℝ) / a
    IntegrableOn (fun α =>
      let y (w : Ω) := rounded β α (x w)
      ∑ w ∈ I, p w * ∑ t ∈ range n, ∑ s ∈ Ico 1 (n + 1),
        predExcess1 a b A n K (by omega) B I p y α t s w) alphaInterval volume := by
  dsimp only
  let β := (b : ℝ) / a
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hA1 : 1 ≤ A := by omega
  have hfin : IsFiniteMeasure (volume.restrict alphaInterval) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_alphaInterval]; exact ENNReal.ofReal_lt_top⟩
  -- Measurability: rewrite `predExcess1` by summing over the finite box of orbit profiles.
  let box : I → Fin (n + 1) → Finset ℤ := fun w j =>
    Icc ⌊β ^ j.val * x w.1 + 1 / 3⌋ ⌊β ^ j.val * x w.1 + 2 / 3⌋
  let P : Finset (I → Fin (n + 1) → ℤ) :=
    Fintype.piFinset fun w => Fintype.piFinset fun j => box w j
  let lift (prof : I → Fin (n + 1) → ℤ) (w : Ω) (j : ℕ) : ℤ :=
    if hw : w ∈ I then
      if hj : j ≤ n then prof ⟨w, hw⟩ ⟨j, Nat.lt_succ_of_le hj⟩ else 0
    else 0
  have hprof_mem (α : ℝ) (hα : α ∈ alphaInterval) : orbitProfile β n I x α ∈ P := by
    rw [Fintype.mem_piFinset]; intro w; rw [Fintype.mem_piFinset]; intro j
    exact mem_Icc.mpr ⟨Int.floor_mono (by linarith [hα.1]), Int.floor_mono (by linarith [hα.2])⟩
  have hterm_meas (w : Ω) (hw : w ∈ I) (t : ℕ) (ht : t ∈ range n) (s : ℕ) (hs : s ∈ Ico 1 (n + 1)) :
      ∃ g : ℝ → ℝ, Measurable g ∧ ∀ α ∈ alphaInterval,
        predExcess1 a b A n K hA1 B I p (fun u => rounded β α (x u)) α t s w = g α := by
    have ht_lt : t < n := mem_range.mp ht
    have hprof_meas (prof : I → Fin (n + 1) → ℤ) :
        ∃ g : ℝ → ℝ, Measurable g ∧ ∀ α ∈ alphaInterval,
          predExcess1 a b A n K hA1 B I p (lift prof) α t s w = g α := by
      unfold predExcess1
      split_ifs with hcond hpos
      · obtain ⟨f, hf_meas, hf_eq⟩ := measurable_futurePred_on_alpha ha0 hab hA1
          (lift prof w t) (errorSlice a b (lift prof w) t (A * 2 ^ s))
        refine ⟨fun α => max (Real.log (f α / (sliceMass a b I p (lift prof) t (A * 2 ^ s) w /
            pastMass a b I p (lift prof) t w)) - 3 * Real.log ((s : ℝ) + 1)) 0, ?_, fun α hα => ?_⟩
        · exact ((Real.measurable_log.comp (hf_meas.div_const _)).sub measurable_const).max measurable_const
        · rw [hf_eq α hα]
      · exact ⟨fun _ => ∑ j ∈ range (2 ^ s), truncSelfInfo a b n K B I p (lift prof) (t + j) w,
          measurable_const, fun _ _ => rfl⟩
      · exact ⟨fun _ => 0, measurable_const, fun _ _ => rfl⟩
    choose g hg_meas hg_eq using hprof_meas
    refine ⟨fun α => ∑ prof ∈ P, if orbitProfile β n I x α = prof then g prof α else 0, ?_, fun α hα => ?_⟩
    · refine Finset.measurable_sum P fun prof _ => ?_
      exact Measurable.ite (measurableSet_eq_fun (measurable_orbitProfile β n I x) measurable_const)
        (hg_meas prof) measurable_const
    · dsimp only
      rw [sum_ite_eq P (orbitProfile β n I x α) (fun prof => g prof α), if_pos (hprof_mem α hα),
        ← hg_eq (orbitProfile β n I x α) α hα]
      -- Show `predExcess1` with `rounded β α (x ·)` equals `predExcess1` with `lift (orbitProfile β n I x α)`.
      have horb : ∀ u ∈ I, ∀ j ≤ n, rounded β α (x u) j = lift (orbitProfile β n I x α) u j := by
        intro u hu j hj; simp [lift, hu, hj, orbitProfile]
      have hcw := candidateWidth_eq_of_orbit_eq (a := a) (b := b) (horb w hw) ht_lt.le
      unfold predExcess1
      rw [hcw]
      by_cases hcond : candidateWidth a b (lift (orbitProfile β n I x α) w) n t ≤ K ∧
          1 ≤ s ∧ t + A * 2 ^ s ≤ n
      · rw [if_pos hcond, if_pos hcond]
        have htn : t + A * 2 ^ s ≤ n := hcond.2.2
        have herr_eq (u) (hu : u ∈ I) (j : ℕ) (hj : j < n) :
            error a b (rounded β α (x u)) j = error a b (lift (orbitProfile β n I x α) u) j := by
          unfold error; rw [horb u hu (j + 1) hj, horb u hu j hj.le]
        have hpast_eq (u) (hu : u ∈ I) :
            orbitPast a b (rounded β α (x u)) t = orbitPast a b (lift (orbitProfile β n I x α) u) t := by
          apply Prod.ext
          · exact horb u hu 0 (Nat.zero_le n)
          · funext k; exact herr_eq u hu k.val (k.isLt.trans ht_lt)
        have hslice_eq (u) (hu : u ∈ I) :
            errorSlice a b (rounded β α (x u)) t (A * 2 ^ s) =
              errorSlice a b (lift (orbitProfile β n I x α) u) t (A * 2 ^ s) := by
          funext j; exact herr_eq u hu (t + j.val) (by have := j.isLt; omega)
        have hpm : pastMass a b I p (fun u => rounded β α (x u)) t w =
            pastMass a b I p (lift (orbitProfile β n I x α)) t w := by
          unfold pastMass
          exact sum_congr (filter_congr fun u hu => by rw [hpast_eq u hu, hpast_eq w hw]) (fun _ _ => rfl)
        have hsm : sliceMass a b I p (fun u => rounded β α (x u)) t (A * 2 ^ s) w =
            sliceMass a b I p (lift (orbitProfile β n I x α)) t (A * 2 ^ s) w := by
          unfold sliceMass
          exact sum_congr (filter_congr fun u hu => by
            rw [hpast_eq u hu, hpast_eq w hw, hslice_eq u hu, hslice_eq w hw]) (fun _ _ => rfl)
        have hyt : rounded β α (x w) t = lift (orbitProfile β n I x α) w t := horb w hw t ht_lt.le
        rw [hpm, hsm]
        by_cases hpos : 0 < sliceMass a b I p (lift (orbitProfile β n I x α)) t (A * 2 ^ s) w ∧
            0 < pastMass a b I p (lift (orbitProfile β n I x α)) t w
        · rw [if_pos hpos, if_pos hpos]
          dsimp only
          rw [hyt, hslice_eq w hw]
        · rw [if_neg hpos, if_neg hpos]
          refine sum_congr rfl fun j hj => ?_
          have htj : t + j < n := by
            have hj' := mem_range.mp hj
            have h1 : 2 ^ s ≤ A * 2 ^ s := Nat.le_mul_of_pos_left _ hA1
            omega
          unfold truncSelfInfo
          rw [selfInfo_eq_of_orbit_eq a b n I p horb htj hw,
            candidateWidth_eq_of_orbit_eq (a := a) (b := b) (horb w hw) htj.le]
      · rw [if_neg hcond, if_neg hcond]
  -- Combine measurability and uniform bound from `sum_predExcess1_le_of_alpha`.
  let M_bound : ℝ := 2 * ((K : ℝ) + 1) * (8 * ((a : ℝ) + b) ^ 2 * meanDistSqCost β n I p x + 2)
  have hmeas_sum : AEStronglyMeasurable (fun α =>
      ∑ w ∈ I, p w * ∑ t ∈ range n, ∑ s ∈ Ico 1 (n + 1),
        predExcess1 a b A n K hA1 B I p (fun u => rounded β α (x u)) α t s w)
      (volume.restrict alphaInterval) := by
    have h1 : ∀ w ∈ I, ∀ t ∈ range n, ∀ s ∈ Ico 1 (n + 1),
        AEStronglyMeasurable (fun α =>
          predExcess1 a b A n K hA1 B I p (fun u => rounded β α (x u)) α t s w)
        (volume.restrict alphaInterval) := by
      intro w hw t ht s hs
      obtain ⟨g, hg_meas, hg_eq⟩ := hterm_meas w hw t ht s hs
      refine hg_meas.aestronglyMeasurable.congr ?_
      exact (ae_restrict_iff' measurableSet_alphaInterval).mpr
        (Filter.Eventually.of_forall fun α hα => (hg_eq α hα).symm)
    exact Finset.aestronglyMeasurable_fun_sum I fun w hw =>
      (Finset.aestronglyMeasurable_fun_sum (range n) fun t ht =>
        Finset.aestronglyMeasurable_fun_sum (Ico 1 (n + 1)) fun s hs => h1 w hw t ht s hs).const_mul (p w)
  refine Integrable.of_bound (μ := volume.restrict alphaInterval) hmeas_sum M_bound ?_
  refine (ae_restrict_iff' measurableSet_alphaInterval).mpr (Filter.Eventually.of_forall fun α hα => ?_)
  have hnn : 0 ≤ ∑ w ∈ I, p w * ∑ t ∈ range n, ∑ s ∈ Ico 1 (n + 1),
      predExcess1 a b A n K hA1 B I p (fun u => rounded β α (x u)) α t s w :=
    sum_nonneg fun w hw => mul_nonneg (hp w hw)
      (sum_nonneg fun t _ => sum_nonneg fun s _ => predExcess1_nonneg a b A n K hA1 hB I p _ hp α t s w)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  refine (sum_predExcess1_le_of_alpha ha hab hc hA2 n K B hα I p x hp hp₁).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hk_le : (∑ w ∈ I, p w * (eventCount a b (rounded β α (x w)) 0 n : ℝ)) + 1 ≤
      8 * ((a : ℝ) + b) ^ 2 * meanDistSqCost β n I p x + 2 := by
    have hpt (w : Ω) (hw : w ∈ I) :
        p w * (eventCount a b (rounded β α (x w)) 0 n : ℝ) ≤
          p w * (8 * ((a : ℝ) + b) ^ 2 * distSqSum β n (x w) + 1) :=
      mul_le_mul_of_nonneg_left (eventCount_le_distSqSum_add_one (b := b) ha0 hα n) (hp w hw)
    have hsum := sum_le_sum hpt
    have hrew : ∑ w ∈ I, p w * (8 * ((a : ℝ) + b) ^ 2 * distSqSum β n (x w) + 1) =
        8 * ((a : ℝ) + b) ^ 2 * (∑ w ∈ I, p w * distSqSum β n (x w)) + 1 := by
      have h1 : ∀ w ∈ I, p w * (8 * ((a : ℝ) + b) ^ 2 * distSqSum β n (x w) + 1) =
          8 * ((a : ℝ) + b) ^ 2 * (p w * distSqSum β n (x w)) + p w := fun w _ => by ring
      rw [sum_congr rfl h1, sum_add_distrib, ← mul_sum, hp₁]
    rw [hrew] at hsum
    unfold meanDistSqCost
    simp only [mul_add, mul_one, sum_add_distrib, hp₁]
    have hpos_ab : (0 : ℝ) ≤ 8 * ((a : ℝ) + b) ^ 2 := by positivity
    linarith
  exact hk_le

/-- Integrability and `alphaAvg` expectation bound for `U²`. -/
theorem alphaAvg_sum_predExcess2_le {a b A : ℕ} (ha : 1 < a) (hab : a < b) (hc : a.Coprime b)
    (n K : ℕ) {Ω : Type*} (I : Finset Ω) (p x : Ω → ℝ)
    (hp : ∀ w ∈ I, 0 ≤ p w) :
    let β := (b : ℝ) / a
    IntegrableOn (fun α =>
      ∑ w ∈ I, p w * ∑ t ∈ range n, ∑ s ∈ Ico 1 (n + 1),
        predExcess2 a b A n K x (fun u => rounded β α (x u)) α t s w) alphaInterval volume ∧
    alphaAvg (fun α =>
      ∑ w ∈ I, p w * ∑ t ∈ range n, ∑ s ∈ Ico 1 (n + 1),
        predExcess2 a b A n K x (fun u => rounded β α (x u)) α t s w) ≤
      (1 + 12 / (β - 1)) * (24 * ((K : ℝ) + 1) * ((a : ℝ) + b) ^ 2) * meanDistSqCost β n I p x := by
  dsimp only
  let β := (b : ℝ) / a
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hβ : 1 < β := (one_lt_div (Nat.cast_pos.mpr ha0)).mpr (Nat.cast_lt.mpr hab)
  have hfin : IsFiniteMeasure (volume.restrict alphaInterval) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_alphaInterval]; exact ENNReal.ofReal_lt_top⟩
  have hbnc_meas (t s : ℕ) (w : Ω) : Measurable (fun α : ℝ => (boundaryNearCount β t s α (x w) : ℝ)) := by
    have hrew : (fun α => (boundaryNearCount β t s α (x w) : ℝ)) =
        fun α => ∑ j ∈ range (2 ^ s),
          if distanceToInteger (β ^ (t + j) * x w + α) ≤ β ^ ((j : ℤ) - (2 ^ s : ℤ)) then (1 : ℝ) else 0 := by
      ext α; unfold boundaryNearCount; rw [card_filter, Nat.cast_sum]
      exact sum_congr rfl fun _ _ => by split_ifs <;> simp
    rw [hrew]
    refine Finset.measurable_sum _ fun j _ => ?_
    exact Measurable.ite (measurableSet_le (measurable_distanceToInteger_add _) measurable_const)
      measurable_const measurable_const
  have hcw_meas (t : ℕ) (ht : t < n) (w : Ω) (hw : w ∈ I) :
      Measurable (fun α : ℝ => candidateWidth a b (rounded β α (x w)) n t) := by
    let lift (prof : I → Fin (n + 1) → ℤ) (j : ℕ) : ℤ :=
      if hj : j ≤ n then prof ⟨w, hw⟩ ⟨j, Nat.lt_succ_of_le hj⟩ else 0
    have heq : (fun α : ℝ => candidateWidth a b (rounded β α (x w)) n t) =
        (fun prof => candidateWidth a b (lift prof) n t) ∘ orbitProfile β n I x := by
      ext α
      exact candidateWidth_eq_of_orbit_eq (a := a) (b := b) (fun j hj => by simp [lift, hj, orbitProfile]) ht.le
    rw [heq]
    exact Measurable.of_discrete.comp (measurable_orbitProfile β n I x)
  have hint_term (w : Ω) (hw : w ∈ I) (t : ℕ) (ht : t ∈ range n) (s : ℕ) (hs : s ∈ Ico 1 (n + 1)) :
      IntegrableOn (fun α => predExcess2 a b A n K x (fun u => rounded β α (x u)) α t s w)
        alphaInterval volume := by
    have ht_lt : t < n := mem_range.mp ht
    have hmeas : Measurable (fun α => predExcess2 a b A n K x (fun u => rounded β α (x u)) α t s w) := by
      unfold predExcess2
      have hset : MeasurableSet {α : ℝ | candidateWidth a b (rounded β α (x w)) n t ≤ K ∧
          1 ≤ s ∧ t + A * 2 ^ s ≤ n} :=
        (measurableSet_le (hcw_meas t ht_lt w hw) measurable_const).inter (MeasurableSet.const _)
      exact Measurable.ite hset
        (((Real.measurable_log.comp (measurable_const.add (hbnc_meas t s w))).sub measurable_const).max measurable_const)
        measurable_const
    refine Integrable.of_bound (μ := volume.restrict alphaInterval) hmeas.aestronglyMeasurable
      (1 + (2 ^ s : ℝ)) (Filter.Eventually.of_forall fun α => ?_)
    have hnn := predExcess2_nonneg a b A n K x (fun u => rounded β α (x u)) α t s w
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    unfold predExcess2
    split_ifs
    · refine max_le ?_ (by positivity)
      have hle : (boundaryNearCount β t s α (x w) : ℝ) ≤ (2 ^ s : ℝ) := by
        unfold boundaryNearCount
        exact_mod_cast (card_filter_le (range (2 ^ s)) _).trans_eq (card_range _)
      have hlog : Real.log (1 + (boundaryNearCount β t s α (x w) : ℝ)) ≤ 1 + (2 ^ s : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (show 0 < 1 + (boundaryNearCount β t s α (x w) : ℝ) by positivity)
        linarith
      have h3 : 0 ≤ 3 * Real.log ((s : ℝ) + 1) :=
        mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) s]))
      linarith
    · positivity
  have hint_all : IntegrableOn (fun α =>
      ∑ w ∈ I, p w * ∑ t ∈ range n, ∑ s ∈ Ico 1 (n + 1),
        predExcess2 a b A n K x (fun u => rounded β α (x u)) α t s w) alphaInterval volume :=
    integrable_finsetSum I fun w hw =>
      (integrable_finsetSum (range n) fun t ht =>
        integrable_finsetSum (Ico 1 (n + 1)) fun s hs => hint_term w hw t ht s hs).const_mul (p w)
  refine ⟨hint_all, ?_⟩
  -- For each `w, t, s`, bound `alphaAvg (predExcess2 w t s)` using `allAlphaCandidates` and `alphaAvg_boundaryNearCount_le`.
  have hterm_avg (w : Ω) (hw : w ∈ I) (t : ℕ) (ht : t ∈ range n) (s : ℕ) (hs : s ∈ Ico 1 (n + 1)) :
      alphaAvg (fun α => predExcess2 a b A n K x (fun u => rounded β α (x u)) α t s w) ≤
        (if t ∈ allAlphaCandidates a b n K (x w) then (1 : ℝ) else 0) *
          (1 + 12 / (β - 1)) * (((s : ℝ) + 1) ^ 3)⁻¹ := by
    have ht_lt : t < n := mem_range.mp ht
    by_cases hmem : t ∈ allAlphaCandidates a b n K (x w)
    · rw [if_pos hmem, one_mul]
      have hdom (α : ℝ) (_ : α ∈ alphaInterval) :
          predExcess2 a b A n K x (fun u => rounded β α (x u)) α t s w ≤
            (1 + (boundaryNearCount β t s α (x w) : ℝ)) * (((s : ℝ) + 1) ^ 3)⁻¹ := by
        unfold predExcess2
        split_ifs
        · have hmax := max_log_sub_le_mul_exp
            (show 0 < 1 + (boundaryNearCount β t s α (x w) : ℝ) by positivity)
            (τ := 3 * Real.log ((s : ℝ) + 1))
          have hexp : Real.exp (-(3 * Real.log ((s : ℝ) + 1))) = (((s : ℝ) + 1) ^ 3)⁻¹ := by
            rw [Real.exp_neg, show 3 * Real.log ((s : ℝ) + 1) = Real.log (((s : ℝ) + 1) ^ 3) by
              rw [Real.log_pow]; ring, Real.exp_log (by positivity)]
          rwa [hexp] at hmax
        · positivity
      have hbnc := alphaAvg_boundaryNearCount_le hβ t s (x w)
      have hint_rhs : IntegrableOn (fun α => (1 + (boundaryNearCount β t s α (x w) : ℝ)) * (((s : ℝ) + 1) ^ 3)⁻¹)
          alphaInterval volume :=
        ((integrableOn_const (by rw [volume_alphaInterval]; exact ENNReal.ofReal_ne_top)).add hbnc.1).mul_const _
      refine (alphaAvg_mono (hint_term w hw t ht s hs) hint_rhs hdom).trans ?_
      have hmul : alphaAvg (fun α => (1 + (boundaryNearCount β t s α (x w) : ℝ)) * (((s : ℝ) + 1) ^ 3)⁻¹) =
          (1 + alphaAvg (fun α => (boundaryNearCount β t s α (x w) : ℝ))) * (((s : ℝ) + 1) ^ 3)⁻¹ := by
        have hcomm : (fun α => (1 + (boundaryNearCount β t s α (x w) : ℝ)) * (((s : ℝ) + 1) ^ 3)⁻¹) =
            fun α => (((s : ℝ) + 1) ^ 3)⁻¹ * (1 + (boundaryNearCount β t s α (x w) : ℝ)) := by
          ext α; ring
        rw [hcomm, alphaAvg_const_mul, alphaAvg_add
          (integrableOn_const (by rw [volume_alphaInterval]; exact ENNReal.ofReal_ne_top)) hbnc.1,
          alphaAvg_const, mul_comm]
      rw [hmul]
      exact mul_le_mul_of_nonneg_right (by linarith [hbnc.2]) (by positivity)
    · rw [if_neg hmem, zero_mul, zero_mul]
      have h0 : ∀ α ∈ alphaInterval, predExcess2 a b A n K x (fun u => rounded β α (x u)) α t s w = 0 := by
        intro α hα
        unfold predExcess2
        rw [if_neg fun h => hmem (mem_allAlphaCandidates ha0 hc hα ht_lt h.1)]
      have hint0 : IntegrableOn (fun _ : ℝ => (0 : ℝ)) alphaInterval volume :=
        integrableOn_const (by rw [volume_alphaInterval]; exact ENNReal.ofReal_ne_top)
      exact (alphaAvg_mono (hint_term w hw t ht s hs) hint0 (fun α hα => (h0 α hα).le)).trans_eq
        (alphaAvg_const 0)
  rw [alphaAvg_sum I _ (fun w hw =>
    (integrable_finsetSum (range n) fun t ht =>
      integrable_finsetSum (Ico 1 (n + 1)) fun s hs => hint_term w hw t ht s hs).const_mul (p w))]
  calc
    _ = ∑ w ∈ I, p w * ∑ t ∈ range n, ∑ s ∈ Ico 1 (n + 1),
          alphaAvg (fun α => predExcess2 a b A n K x (fun u => rounded β α (x u)) α t s w) := by
        refine sum_congr rfl fun w hw => ?_
        rw [alphaAvg_const_mul, alphaAvg_sum (range n) _ fun t ht =>
          integrable_finsetSum (Ico 1 (n + 1)) fun s hs => hint_term w hw t ht s hs]
        congr 1
        refine sum_congr rfl fun t ht => ?_
        exact alphaAvg_sum (Ico 1 (n + 1)) _ fun s hs => hint_term w hw t ht s hs
    _ ≤ ∑ w ∈ I, p w * ∑ t ∈ range n, ∑ s ∈ Ico 1 (n + 1),
          (if t ∈ allAlphaCandidates a b n K (x w) then (1 : ℝ) else 0) *
            (1 + 12 / (β - 1)) * (((s : ℝ) + 1) ^ 3)⁻¹ :=
        sum_le_sum fun w hw => mul_le_mul_of_nonneg_left
          (sum_le_sum fun t ht => sum_le_sum fun s hs => hterm_avg w hw t ht s hs) (hp w hw)
    _ ≤ ∑ w ∈ I, p w * ((1 + 12 / (β - 1)) * ((allAlphaCandidates a b n K (x w)).card : ℝ)) := by
        refine sum_le_sum fun w hw => mul_le_mul_of_nonneg_left ?_ (hp w hw)
        have hfact : (∑ t ∈ range n, ∑ s ∈ Ico 1 (n + 1),
              (if t ∈ allAlphaCandidates a b n K (x w) then (1 : ℝ) else 0) *
                (1 + 12 / (β - 1)) * (((s : ℝ) + 1) ^ 3)⁻¹) =
            (1 + 12 / (β - 1)) *
              (∑ t ∈ range n, if t ∈ allAlphaCandidates a b n K (x w) then (1 : ℝ) else 0) *
              (∑ s ∈ Ico 1 (n + 1), (((s : ℝ) + 1) ^ 3)⁻¹) := by
          simp_rw [← mul_sum, ← sum_mul, mul_comm _ (1 + 12 / (β - 1))]
        rw [hfact]
        have hsub : (∑ t ∈ range n, if t ∈ allAlphaCandidates a b n K (x w) then (1 : ℝ) else 0) ≤
            ((allAlphaCandidates a b n K (x w)).card : ℝ) := by
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
          have : (range n).filter (fun t => t ∈ allAlphaCandidates a b n K (x w)) ⊆
              allAlphaCandidates a b n K (x w) := fun t ht => (mem_filter.mp ht).2
          exact_mod_cast card_le_card this
        have hpos_c : 0 ≤ 1 + 12 / (β - 1) := by
          have : 0 < β - 1 := sub_pos.mpr hβ
          positivity
        calc
          _ ≤ (1 + 12 / (β - 1)) * (∑ t ∈ range n, if t ∈ allAlphaCandidates a b n K (x w) then (1 : ℝ) else 0) :=
              mul_le_of_le_one_right (mul_nonneg hpos_c (sum_nonneg fun _ _ => by split_ifs <;> norm_num))
                (sum_inv_cube_Ico_le n)
          _ ≤ _ := mul_le_mul_of_nonneg_left hsub hpos_c
    _ ≤ (1 + 12 / (β - 1)) * (24 * ((K : ℝ) + 1) * ((a : ℝ) + b) ^ 2) * meanDistSqCost β n I p x := by
        unfold meanDistSqCost
        rw [mul_sum]
        refine sum_le_sum fun w hw => ?_
        have hpos_c : 0 ≤ 1 + 12 / (β - 1) := by
          have : 0 < β - 1 := sub_pos.mpr hβ
          positivity
        have hc := allAlphaCandidates_card_le (b := b) ha0 n K (x w)
        calc
          p w * ((1 + 12 / (β - 1)) * ((allAlphaCandidates a b n K (x w)).card : ℝ))
            ≤ p w * ((1 + 12 / (β - 1)) *
                (24 * ((K : ℝ) + 1) * ((a : ℝ) + b) ^ 2 * (distSqSum β n (x w) + 1))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hpos_c) (hp w hw)
          _ = (1 + 12 / (β - 1)) * (24 * ((K : ℝ) + 1) * ((a : ℝ) + b) ^ 2) *
                (p w * (distSqSum β n (x w) + 1)) := by ring

/-- Equation (40): simultaneous future-error prediction bound on all candidate positions
and scales, together with the `O_K(K_n)` total expectation bound on the excess `U_{t,s}`. -/
theorem truncSelfInfo_window_le {a b A : ℕ} (ha : 1 < a) (hab : a < b) (hc : a.Coprime b)
    (hA : Real.log ((b : ℝ) / a) < ((A - 1 : ℕ) : ℝ) * Real.log (a : ℝ)) (hA2 : 2 ≤ A)
    (K : ℕ) :
    let β := (b : ℝ) / a
    let J := (((errorAlphabet (a + b)).erase 0).card : ℝ)
    let C : ℝ := max (Real.log A + Real.log 2 + Real.log J) (7 + 2 / Real.log 2)
    let C_K : ℝ := 2 * ((K : ℝ) + 1) * (8 * ((a : ℝ) + b) ^ 2 + 2) +
        (1 + 12 / (β - 1)) * (24 * ((K : ℝ) + 1) * ((a : ℝ) + b) ^ 2)
    0 < C ∧ 0 < C_K ∧
    ∀ (n : ℕ) {B : ℝ}, 0 ≤ B →
      ∀ {Ω : Type*} (I : Finset Ω) (p x : Ω → ℝ),
        (∀ w ∈ I, 0 ≤ p w) → (∑ w ∈ I, p w = 1) →
        (∀ α ∈ alphaInterval, ∀ w ∈ I, ∀ t s : ℕ,
          1 ≤ s → t + A * 2 ^ s ≤ n →
          candidateWidth a b (rounded β α (x w)) n t ≤ K →
          let y (u : Ω) := rounded β α (x u)
          (∑ j ∈ range (2 ^ s), truncSelfInfo a b n K B I p y (t + j) w) ≤
            C * (s : ℝ) * (eventCount a b (y w) (t + 2 ^ s) ((A - 1) * 2 ^ s) : ℝ) +
              C * Real.log ((s : ℝ) + 1) +
              predExcess a b A n K (by omega) B I p x y α t s w) ∧
        IntegrableOn (fun α =>
          ∑ w ∈ I, p w * ∑ t ∈ range n, ∑ s ∈ Ico 1 (n + 1),
            predExcess a b A n K (by omega) B I p x (fun u => rounded β α (x u)) α t s w)
          alphaInterval volume ∧
        alphaAvg (fun α =>
          ∑ w ∈ I, p w * ∑ t ∈ range n, ∑ s ∈ Ico 1 (n + 1),
            predExcess a b A n K (by omega) B I p x (fun u => rounded β α (x u)) α t s w) ≤
          C_K * meanDistSqCost β n I p x := by
  dsimp only
  let β := (b : ℝ) / a
  let J := (((errorAlphabet (a + b)).erase 0).card : ℝ)
  let C : ℝ := max (Real.log A + Real.log 2 + Real.log J) (7 + 2 / Real.log 2)
  let C_K : ℝ := 2 * ((K : ℝ) + 1) * (8 * ((a : ℝ) + b) ^ 2 + 2) +
      (1 + 12 / (β - 1)) * (24 * ((K : ℝ) + 1) * ((a : ℝ) + b) ^ 2)
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hA1 : 1 ≤ A := by omega
  have hβ : 1 < β := (one_lt_div (Nat.cast_pos.mpr ha0)).mpr (Nat.cast_lt.mpr hab)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hCK_pos : 0 < C_K := by
    have : 0 < β - 1 := sub_pos.mpr hβ
    dsimp [C_K]
    positivity
  refine ⟨hC_pos, hCK_pos, fun n {B} hB {Ω} I p x hp hp₁ => ?_⟩
  have hpt : ∀ α ∈ alphaInterval, ∀ w ∈ I, ∀ t s : ℕ,
      1 ≤ s → t + A * 2 ^ s ≤ n →
      candidateWidth a b (rounded β α (x w)) n t ≤ K →
      (∑ j ∈ range (2 ^ s), truncSelfInfo a b n K B I p (fun u => rounded β α (x u)) (t + j) w) ≤
        C * (s : ℝ) * (eventCount a b (rounded β α (x w)) (t + 2 ^ s) ((A - 1) * 2 ^ s) : ℝ) +
          C * Real.log ((s : ℝ) + 1) +
          predExcess a b A n K hA1 B I p x (fun u => rounded β α (x u)) α t s w :=
    fun α hα w _ t s hs htn hcand =>
      truncSelfInfo_window_pointwise_le ha hab hc hA hA2 hs htn hα I p x hp hcand
  have hint1 := integrableOn_sum_predExcess1 ha hab hc hA2 n K hB I p x hp hp₁
  have ⟨hint2, havg2⟩ := alphaAvg_sum_predExcess2_le (A := A) ha hab hc n K I p x hp
  have hsplit_fn : (fun α => ∑ w ∈ I, p w * ∑ t ∈ range n, ∑ s ∈ Ico 1 (n + 1),
        predExcess a b A n K hA1 B I p x (fun u => rounded β α (x u)) α t s w) =
      fun α =>
        (∑ w ∈ I, p w * ∑ t ∈ range n, ∑ s ∈ Ico 1 (n + 1),
          predExcess1 a b A n K hA1 B I p (fun u => rounded β α (x u)) α t s w) +
        (∑ w ∈ I, p w * ∑ t ∈ range n, ∑ s ∈ Ico 1 (n + 1),
          predExcess2 a b A n K x (fun u => rounded β α (x u)) α t s w) := by
    ext α
    simp only [predExcess, sum_add_distrib, mul_add]
  have hint_tot : IntegrableOn (fun α => ∑ w ∈ I, p w * ∑ t ∈ range n, ∑ s ∈ Ico 1 (n + 1),
      predExcess a b A n K hA1 B I p x (fun u => rounded β α (x u)) α t s w) alphaInterval volume := by
    rw [hsplit_fn]
    exact hint1.add hint2
  have havg1 : alphaAvg (fun α => ∑ w ∈ I, p w * ∑ t ∈ range n, ∑ s ∈ Ico 1 (n + 1),
        predExcess1 a b A n K hA1 B I p (fun u => rounded β α (x u)) α t s w) ≤
      2 * ((K : ℝ) + 1) * (8 * ((a : ℝ) + b) ^ 2 + 2) * meanDistSqCost β n I p x := by
    have hint_c : IntegrableOn (fun _ : ℝ =>
        2 * ((K : ℝ) + 1) * (8 * ((a : ℝ) + b) ^ 2 + 2) * meanDistSqCost β n I p x)
        alphaInterval volume :=
      integrableOn_const (by rw [volume_alphaInterval]; exact ENNReal.ofReal_ne_top)
    rw [← alphaAvg_const (2 * ((K : ℝ) + 1) * (8 * ((a : ℝ) + b) ^ 2 + 2) * meanDistSqCost β n I p x)]
    refine alphaAvg_mono hint1 hint_c fun α hα => ?_
    refine (sum_predExcess1_le_of_alpha ha hab hc hA2 n K B hα I p x hp hp₁).trans ?_
    rw [show 2 * ((K : ℝ) + 1) * (8 * ((a : ℝ) + b) ^ 2 + 2) * meanDistSqCost β n I p x =
        2 * ((K : ℝ) + 1) * ((8 * ((a : ℝ) + b) ^ 2 + 2) * meanDistSqCost β n I p x) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hpt_k (w : Ω) (hw : w ∈ I) :
        p w * ((eventCount a b (rounded β α (x w)) 0 n : ℝ) + 1) ≤
          (8 * ((a : ℝ) + b) ^ 2 + 2) * (p w * (distSqSum β n (x w) + 1)) := by
      have hev := eventCount_le_distSqSum_add_one (b := b) ha0 hα n (x := x w)
      have h1 : (eventCount a b (rounded β α (x w)) 0 n : ℝ) + 1 ≤
          (8 * ((a : ℝ) + b) ^ 2 + 2) * (distSqSum β n (x w) + 1) := by
        nlinarith [distSqSum_nonneg β n (x w)]
      calc
        p w * ((eventCount a b (rounded β α (x w)) 0 n : ℝ) + 1)
          ≤ p w * ((8 * ((a : ℝ) + b) ^ 2 + 2) * (distSqSum β n (x w) + 1)) :=
            mul_le_mul_of_nonneg_left h1 (hp w hw)
        _ = (8 * ((a : ℝ) + b) ^ 2 + 2) * (p w * (distSqSum β n (x w) + 1)) := by ring
    have hsum := sum_le_sum hpt_k
    unfold meanDistSqCost
    simp only [mul_add, mul_one, sum_add_distrib, hp₁, ← mul_sum] at hsum ⊢
    linarith
  refine ⟨hpt, hint_tot, ?_⟩
  rw [hsplit_fn, alphaAvg_add hint1 hint2]
  dsimp [C_K]
  linarith

end
end RationalSelfSimilarMeasures.RoundedOrbit
