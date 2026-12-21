import RationalSelfSimilarMeasures.ExternalResults
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Topology.Metrizable.Basic

/-! Fixed-ratio Markov coding and the finite-menu full-shift transition. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace RationalSelfSimilarMeasures

/-- The fixed-ratio, finite-branching case of a one-dimensional Markov
self-similar model. Compact metrizability is required at applications. -/
structure FixedRatioMarkovModel (X : Type*) [MeasurableSpace X] where
  transition : Kernel X X
  probability : IsMarkovKernel transition
  finiteBranching : ∀ x, ∃ s : Finset X, transition x s = 1
  digit : X → ℝ
  measurable_digit : Measurable digit
  bounded_digit : ∃ M : ℝ, ∀ x, |digit x| ≤ M
  ratio : ℝ
  ratio_pos : 0 < ratio
  ratio_lt_one : ratio < 1

namespace FixedRatioMarkovModel

noncomputable section

variable {X : Type*} [MeasurableSpace X]

/-- At time `n` query the transition kernel at the last state of the
history. -/
def historyKernel (M : FixedRatioMarkovModel X) (n : ℕ) :
    Kernel ((i : Finset.Iic n) → X) X :=
  M.transition.comap (fun history => history ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
    (measurable_pi_apply _)

instance (M : FixedRatioMarkovModel X) (n : ℕ) : IsMarkovKernel (M.historyKernel n) := by
  let _ := M.probability
  unfold historyKernel
  infer_instance

/-- Markov orbit law initialized at a deterministic state at time zero. -/
def orbitKernel (M : FixedRatioMarkovModel X) : Kernel X (ℕ → X) :=
  (Kernel.traj M.historyKernel 0).comap (fun x _ => x)
    (measurable_pi_lambda _ (fun _ => measurable_id))

instance (M : FixedRatioMarkovModel X) : IsMarkovKernel M.orbitKernel := by
  unfold orbitKernel
  infer_instance

/-- The stationary-ratio coding of an orbit, including its initial digit. -/
def orbitCode (M : FixedRatioMarkovModel X) (z : ℕ → X) : ℝ :=
  ∑' n : ℕ, M.ratio ^ n * M.digit (z n)

theorem measurable_orbitCode (M : FixedRatioMarkovModel X) : Measurable M.orbitCode := by
  unfold orbitCode
  exact Measurable.tsum fun n => measurable_const.mul (M.measurable_digit.comp (measurable_pi_apply n))

/-- The measure at a state is the image of its Markov orbit law. -/
def lawKernel (M : FixedRatioMarkovModel X) : Kernel X ℝ := M.orbitKernel.map M.orbitCode

/-- The orbit coding series converges absolutely, uniformly dominated by
a geometric series depending only on the bound for the digits. -/
theorem summable_norm_orbitCode (M : FixedRatioMarkovModel X) (z : ℕ → X) :
    Summable (fun n => ‖M.ratio ^ n * M.digit (z n)‖) := by
  obtain ⟨C, hC⟩ := M.bounded_digit
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((summable_geometric_of_lt_one M.ratio_pos.le M.ratio_lt_one).mul_right C)
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg M.ratio_pos.le _), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hC _) (pow_nonneg M.ratio_pos.le _)

private theorem ratio_pow_lt_dyadic_iff (M : FixedRatioMarkovModel X) (m n : ℕ) :
    M.ratio ^ n < (1 / 2 : ℝ) ^ m ↔
      (m : ℝ) * Real.log 2 / Real.log (1 / M.ratio) < (n : ℝ) := by
  have hl : 0 < Real.log (1 / M.ratio) :=
    Real.log_pos ((one_lt_div M.ratio_pos).mpr M.ratio_lt_one)
  rw [← Real.log_lt_log_iff (pow_pos M.ratio_pos _) (pow_pos (by norm_num) _),
    Real.log_pow, Real.log_pow, Real.log_div (by norm_num) (by norm_num : (2 : ℝ) ≠ 0),
    Real.log_one, zero_sub, div_lt_iff₀ hl, Real.log_div one_ne_zero M.ratio_pos.ne',
    Real.log_one, zero_sub]
  constructor <;> intro h <;> linarith

/-- The stopping time uses strict crossing at the dyadic scale, including
when the contraction lands exactly on that scale at an earlier time. -/
def stop (M : FixedRatioMarkovModel X) (m : ℕ) : ℕ :=
  ⌊(m : ℝ) * Real.log 2 / Real.log (1 / M.ratio)⌋₊ + 1

theorem stop_le_iff (M : FixedRatioMarkovModel X) (m n : ℕ) :
    M.stop m ≤ n ↔ M.ratio ^ n < (1 / 2 : ℝ) ^ m := by
  have hnonneg : 0 ≤ (m : ℝ) * Real.log 2 / Real.log (1 / M.ratio) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
      (Real.log_nonneg ((one_lt_div M.ratio_pos).mpr M.ratio_lt_one).le)
  rw [ratio_pow_lt_dyadic_iff, stop, Nat.succ_le_iff, Nat.floor_lt hnonneg]

/-- The first strict crossing exists and is the floor-plus-one index. -/
theorem stop_isLeast (M : FixedRatioMarkovModel X) (m : ℕ) :
    IsLeast {n : ℕ | 0 < n ∧ M.ratio ^ n < (1 / 2 : ℝ) ^ m} (M.stop m) :=
  ⟨⟨Nat.succ_pos _, (M.stop_le_iff m _).mp le_rfl⟩,
    fun _ hn => (M.stop_le_iff m _).mpr hn.2⟩

/-- Finite orbit law with all coordinates from time zero through time
`n`, including the starting state. -/
def prefixKernel (M : FixedRatioMarkovModel X) (n : ℕ) :
    Kernel X ((i : Finset.Iic n) → X) :=
  (Kernel.partialTraj (X := fun _ => X) M.historyKernel 0 n).comap (fun x _ => x)
    (measurable_pi_lambda _ (fun _ => measurable_id))

instance (M : FixedRatioMarkovModel X) (n : ℕ) : IsMarkovKernel (M.prefixKernel n) := by
  unfold prefixKernel
  infer_instance

theorem orbitKernel_map_prefix (M : FixedRatioMarkovModel X) (n : ℕ) (x : X) :
    (M.orbitKernel x).map (Preorder.frestrictLe n) = M.prefixKernel n x :=
  by
    unfold orbitKernel prefixKernel
    rw [Kernel.comap_apply, Kernel.comap_apply]
    exact Kernel.traj_map_frestrictLe_apply (X := fun _ => X) (κ := M.historyKernel) 0 n (fun _ => x)

/-- For a constant contraction the stopped law is the fixed-time prefix
law at the first strict crossing of the scale. -/
def stoppedKernel (M : FixedRatioMarkovModel X) (m : ℕ) :
    Kernel X ((i : Finset.Iic (M.stop m)) → X) :=
  M.prefixKernel (M.stop m)

end
end FixedRatioMarkovModel

namespace FullShiftMarkov

noncomputable section

/-- The full shift on menu labels, with a digit label for the current state.
Finite indices give the discrete topology used on each coordinate. -/
abbrev State {D : Finset ℚ} (menu : Finset (PMF D)) :=
  (ℕ → Fin menu.card) × Fin D.card

variable {D : Finset ℚ} (menu : Finset (PMF D))

instance : CompactSpace (State menu) := by unfold State; infer_instance

instance : TopologicalSpace.MetrizableSpace (State menu) := by unfold State; infer_instance

instance : BorelSpace (State menu) := by unfold State; infer_instance

private def shift (z : ℕ → Fin menu.card) : ℕ → Fin menu.card := fun j => z (j+1)

private theorem measurable_shift : Measurable (shift menu) :=
  measurable_pi_lambda _ (fun j => measurable_pi_apply (j+1))

private def finLabels {α : Type*} (s : Finset α) : s ≃ Fin s.card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe s)

private def digitLaw (i : Fin menu.card) : PMF (Fin D.card) :=
  ((finLabels menu).symm i).val.map (finLabels D)

private def next (x : State menu) (d : Fin D.card) : State menu := (shift menu x.1, d)

private theorem measurable_next (d : Fin D.card) : Measurable (fun x => next menu x d) :=
  ((measurable_shift menu).comp measurable_fst).prodMk measurable_const

private theorem measurable_next_from (x : State menu) : Measurable (next menu x) :=
  measurable_prodMk_left

/-- Shift the menu sequence left and sample the new digit from its
previous zeroth entry. -/
def transition : Kernel (State menu) (State menu) where
  toFun x := ((digitLaw menu (x.1 0)).toMeasure).map (next menu x)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    have heval (x : State menu) :
        (((digitLaw menu (x.1 0)).toMeasure).map (next menu x)) s =
          ∑' d : Fin D.card, s.indicator (fun _ => digitLaw menu (x.1 0) d) (next menu x d) := by
      rw [Measure.map_apply (measurable_next_from menu x) hs, PMF.toMeasure_apply_eq_tsum]
      apply tsum_congr
      intro d
      by_cases hd : next menu x d ∈ s <;> simp [Set.indicator, hd]
    simp_rw [heval]
    apply Measurable.tsum
    intro d
    have hweight : Measurable (fun i : Fin menu.card => digitLaw menu i d) :=
      measurable_of_countable _
    exact (hweight.comp ((measurable_pi_apply 0).comp measurable_fst)).indicator
      (hs.preimage (measurable_next menu d))

instance : IsMarkovKernel (transition menu) := by
  constructor
  intro x
  exact Measure.isProbabilityMeasure_map ((measurable_next_from menu x).aemeasurable)

/-- The full-shift transition is supported on the finitely many possible
new digits. -/
theorem transition_finite (x : State menu) :
    ∃ s : Finset (State menu), transition menu x s = 1 := by
  classical
  refine ⟨Finset.univ.image (next menu x), ?_⟩
  change (((digitLaw menu (x.1 0)).toMeasure).map (next menu x)) _ = 1
  rw [Measure.map_apply (measurable_next_from menu x) (Finset.measurableSet _)]
  have he : (next menu x) ⁻¹' (↑(Finset.univ.image (next menu x)) : Set (State menu)) = univ :=
    eq_univ_of_forall fun d => Finset.mem_image_of_mem _ (Finset.mem_univ d)
  rw [he, measure_univ]

/-- Real value of the digit in a state. -/
def digit (x : State menu) : ℝ := (((finLabels D).symm x.2 : D) : ℚ)

/-- The fixed-ratio Markov model for a finite menu of digit laws. -/
def model (r : ℝ) (hr : 0 < r) (hr' : r < 1) : FixedRatioMarkovModel (State menu) where
  transition := transition menu
  probability := inferInstance
  finiteBranching := transition_finite menu
  digit := digit menu
  measurable_digit := (measurable_of_countable (fun d : Fin D.card =>
    (((finLabels D).symm d : D) : ℚ).cast (K := ℝ))).comp measurable_snd
  bounded_digit := by
    refine ⟨∑ d : Fin D.card, |(((finLabels D).symm d : D) : ℚ).cast (K := ℝ)|, fun x => ?_⟩
    exact Finset.single_le_sum (f := fun d : Fin D.card =>
      |(((finLabels D).symm d : D) : ℚ).cast (K := ℝ)|)
      (fun d _ => abs_nonneg _) (Finset.mem_univ x.2)
  ratio := r
  ratio_pos := hr
  ratio_lt_one := hr'

end
end FullShiftMarkov
end RationalSelfSimilarMeasures
