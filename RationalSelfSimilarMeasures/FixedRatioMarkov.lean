import RationalSelfSimilarMeasures.ExternalResults
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Topology.Metrizable.Basic

/-! Fixed-ratio Markov coding and the finite-menu full-shift transition. -/

open MeasureTheory ProbabilityTheory Set Filter Finset Preorder
open scoped ENNReal Classical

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

/-- A single geometric bound contains every orbit code, uniformly in
the initial state and in the orbit. -/
theorem exists_bound_orbitCode (M : FixedRatioMarkovModel X) :
    ∃ B : ℝ, ∀ z, |M.orbitCode z| ≤ B := by
  obtain ⟨C, hC⟩ := M.bounded_digit
  refine ⟨C / (1 - M.ratio), fun z => ?_⟩
  have hg := (summable_geometric_of_lt_one M.ratio_pos.le M.ratio_lt_one).mul_right C
  calc
    |M.orbitCode z| ≤ ∑' n, ‖M.ratio ^ n * M.digit (z n)‖ := by
      simpa only [Real.norm_eq_abs, orbitCode] using
        norm_tsum_le_tsum_norm (M.summable_norm_orbitCode z)
    _ ≤ ∑' n, M.ratio ^ n * C := (M.summable_norm_orbitCode z).tsum_le_tsum
      (fun n => by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg M.ratio_pos.le _), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hC _) (pow_nonneg M.ratio_pos.le _)) hg
    _ = C / (1 - M.ratio) := by
      rw [tsum_mul_right, tsum_geometric_of_lt_one M.ratio_pos.le M.ratio_lt_one]
      ring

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

/-- A measure on sequences is determined by the finite prefix marginals
of the initialized orbit law. -/
theorem orbitKernel_eq_of_map_prefix (M : FixedRatioMarkovModel X) (x : X)
    (ν : Measure (ℕ → X))
    (hν : ∀ n, ν.map (Preorder.frestrictLe n) = M.prefixKernel n x) :
    M.orbitKernel x = ν := by
  let P (I : Finset ℕ) : Measure (I → X) := (M.orbitKernel x).map I.restrict
  have hP : ∀ I, IsFiniteMeasure (P I) := fun _ => Measure.isFiniteMeasure_map _ _
  have horbit : IsProjectiveLimit (M.orbitKernel x) P := fun I => rfl
  have hother : IsProjectiveLimit ν P := by
    intro I
    let n := I.sup id
    have hI : I ⊆ Finset.Iic n := I.subset_Iic_sup_id
    change ν.map I.restrict = (M.orbitKernel x).map I.restrict
    rw [← Finset.restrict₂_comp_restrict (π := fun _ => X) hI,
      ← Measure.map_map (Finset.measurable_restrict₂ hI) (Finset.measurable_restrict _),
      ← Measure.map_map (Finset.measurable_restrict₂ hI) (Finset.measurable_restrict _)]
    change (ν.map (Preorder.frestrictLe n)).map _ =
      ((M.orbitKernel x).map (Preorder.frestrictLe n)).map _
    rw [hν n, M.orbitKernel_map_prefix]
  exact horbit.unique hother

/-- For a constant contraction the stopped law is the fixed-time prefix
law at the first strict crossing of the scale. -/
def stoppedKernel (M : FixedRatioMarkovModel X) (m : ℕ) :
    Kernel X ((i : Finset.Iic (M.stop m)) → X) :=
  M.prefixKernel (M.stop m)

/-- The atomic support of the stopped trajectory law. -/
def stoppedSupport (M : FixedRatioMarkovModel X) (m : ℕ) (x : X) :
    Set ((i : Finset.Iic (M.stop m)) → X) :=
  {z | 0 < M.stoppedKernel m x {z}}

/-- The q-energy of the stopped trajectory law, before projecting to scores. -/
def stoppedEnergy (M : FixedRatioMarkovModel X) (q : ℝ) (m : ℕ) (x : X) : ℝ :=
  ∑' z, (M.stoppedKernel m x {z}).toReal ^ q

/-- All endpoint pairs have the same contraction in a fixed-ratio model. -/
def endpoints (M : FixedRatioMarkovModel X) (m : ℕ) (x : X) : Set (ℝ × X) :=
  (fun z : Finset.Iic (M.stop m) → X =>
    (M.ratio ^ (M.stop m), z ⟨M.stop m, Finset.mem_Iic.mpr le_rfl⟩)) '' M.stoppedSupport m x

/-- Finite path coding includes the score of the initial state. -/
def prefixCode (M : FixedRatioMarkovModel X) {n : ℕ} (z : Finset.Iic n → X) : ℝ :=
  ∑ j : Finset.Iic n, M.ratio ^ j.val * M.digit (z j)

/-- On a singleton prefix, extending by a state multiplies the prefix
probability by the transition probability from its last state. -/
theorem prefixKernel_singleton_succ [MeasurableSingletonClass X]
    (M : FixedRatioMarkovModel X) (n : ℕ) (x : X)
    (z : (i : Finset.Iic (n+1)) → X) :
    (M.prefixKernel (n+1) x) {z} =
      (M.prefixKernel n x) {Preorder.frestrictLe₂ (π := fun _ => X) (Nat.le_succ n) z} *
        (M.transition (z ⟨n, Finset.mem_Iic.mpr (Nat.le_succ n)⟩))
          {z ⟨n+1, Finset.mem_Iic.mpr le_rfl⟩} := by
  let z₀ := frestrictLe₂ (π := fun _ => X) (Nat.le_succ n) z
  let z₁ := z ⟨n+1, Finset.mem_Iic.mpr le_rfl⟩
  let z' : Finset.Ioc n (n+1) → X := Finset.restrict₂ (π := fun _ : ℕ => X) Ioc_subset_Iic_self z
  let hist : (i : Finset.Iic 0) → X := fun _ => x
  let κ := M.historyKernel
  let glue := MeasurableEquiv.IicProdIoc (X := fun _ => X) (Nat.le_succ n)
  let last := MeasurableEquiv.piSingleton (X := fun _ => X) n
  have hglue : glue ⁻¹' {z} = {z₀} ×ˢ {z'} := by
    rw [singleton_prod_singleton]
    ext w
    change glue.toEquiv w = z ↔ w = glue.toEquiv.symm z
    exact glue.toEquiv.eq_symm_apply.symm
  have hlast : last ⁻¹' {z'} = {z₁} := by
    ext w
    change last.toEquiv w = z' ↔ w = last.toEquiv.symm z'
    exact last.toEquiv.eq_symm_apply.symm
  change (Kernel.partialTraj (X := fun _ => X) κ 0 (n+1) hist) {z} =
    (Kernel.partialTraj (X := fun _ => X) κ 0 n hist) {z₀} *
      (M.transition (z₀ ⟨n, Finset.mem_Iic.mpr le_rfl⟩)) {z₁}
  rw [Kernel.partialTraj_succ_of_le (Nat.zero_le n), ← MeasurableEquiv.coe_IicProdIoc (Nat.le_succ n),
    Kernel.map_apply' _ glue.measurable _ (MeasurableSet.singleton _), hglue,
    Kernel.comp_apply' _ _ _ (MeasurableSet.prod (MeasurableSet.singleton _) (MeasurableSet.singleton _))]
  have hη (w : (i : Finset.Iic n) → X) :
      ((Kernel.id ×ₖ ((κ n).map last)) w) ({z₀} ×ˢ {z'}) =
        ({z₀} : Set _).indicator
          (fun _ => (M.transition (z₀ ⟨n, Finset.mem_Iic.mpr le_rfl⟩)) {z₁}) w := by
    rw [Kernel.prod_apply_prod, Kernel.map_apply' _ last.measurable _ (MeasurableSet.singleton _), hlast]
    by_cases hw : w = z₀
    · subst w
      simp [κ, historyKernel, Kernel.id_apply]
    · simp [hw, Kernel.id_apply, Measure.dirac_apply' _ (MeasurableSet.singleton _)]
  change (∫⁻ w, ((Kernel.id ×ₖ ((κ n).map last)) w) ({z₀} ×ˢ {z'})
    ∂(Kernel.partialTraj (X := fun _ => X) κ 0 n hist)) = _
  simp_rw [hη]
  rw [lintegral_indicator_const (MeasurableSet.singleton _), mul_comm]

/-- The mass of a specified finite trajectory is the product of its
successive transition probabilities, provided it starts at the chosen state. -/
theorem prefixKernel_singleton [MeasurableSingletonClass X]
    (M : FixedRatioMarkovModel X) (x : X) (z : ℕ → X) (n : ℕ) :
    (M.prefixKernel n x) {frestrictLe (π := fun _ => X) n z} =
      Set.indicator ({x} : Set X) (fun _ => (1 : ℝ≥0∞)) (z 0) *
        ∏ j ∈ Finset.range n, M.transition (z j) {z (j+1)} := by
  classical
  induction n with
  | zero =>
    unfold prefixKernel
    rw [Kernel.comap_apply, Kernel.partialTraj_self, Kernel.id_apply,
      Measure.dirac_apply' _ (MeasurableSet.singleton _)]
    have hinit : (fun _ : Finset.Iic 0 => x) = frestrictLe (π := fun _ => X) 0 z ↔ z 0 = x := by
      constructor
      · intro h
        exact (congrFun h ⟨0, Finset.mem_Iic.mpr le_rfl⟩).symm
      · intro h
        funext t
        have ht : (t : ℕ) = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp t.property)
        exact (by change x = z t; rw [ht, h])
    simp only [Set.indicator, Set.mem_singleton_iff, hinit, Pi.one_apply, Finset.range_zero, Finset.prod_empty, mul_one]
  | succ n ih =>
    rw [prefixKernel_singleton_succ, Finset.prod_range_succ, ← mul_assoc]
    exact congrArg (fun v => v * M.transition (z n) {z (n+1)}) ih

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

/-- A transition between prescribed states is zero unless the menu
coordinate shifts, and otherwise is exactly the next digit's mass. -/
theorem transition_singleton (x y : State menu) :
    transition menu x {y} =
      if y.1 = shift menu x.1 then digitLaw menu (x.1 0) y.2 else 0 := by
  classical
  change (((digitLaw menu (x.1 0)).toMeasure).map (next menu x)) {y} = _
  rw [Measure.map_apply (measurable_next_from menu x) (MeasurableSet.singleton _)]
  split_ifs with h
  · have he : next menu x ⁻¹' ({y} : Set (State menu)) = {y.2} := by
      ext d
      change (shift menu x.1, d) = (y.1, y.2) ↔ d = y.2
      simp [h]
    rw [he, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
  · have he : next menu x ⁻¹' ({y} : Set (State menu)) = ∅ := by
      ext d
      change (shift menu x.1, d) = (y.1, y.2) ↔ False
      exact ⟨fun he => h (congrArg Prod.fst he).symm, False.elim⟩
    rw [he, measure_empty]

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

/-- The deterministic menu sequence at time `n`. -/
def shiftBy (ω : ℕ → Fin menu.card) (n : ℕ) : ℕ → Fin menu.card :=
  fun i => ω (n + i)

private theorem shift_shiftBy (ω : ℕ → Fin menu.card) (n : ℕ) :
    shift menu (shiftBy menu ω n) = shiftBy menu ω (n+1) := by
  funext i
  dsimp [shift, shiftBy]
  congr 1
  omega

/-- A sequence of new digits gives a trajectory with the original
starting state at coordinate zero. -/
def path (x : State menu) (w : ℕ → Fin D.card) : ℕ → State menu
  | 0 => x
  | n+1 => (shiftBy menu x.1 (n+1), w n)

private theorem path_first (x : State menu) (w : ℕ → Fin D.card) (n : ℕ) :
    (path menu x w n).1 = shiftBy menu x.1 n := by
  cases n with
  | zero => funext i; simp [path, shiftBy]
  | succ n => rfl

/-- The product uses the new digit at each transition, keeping the
deterministic initial state separate. -/
theorem prefixKernel_path_probability {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (x : State menu) (w : ℕ → Fin D.card) (n : ℕ) :
    ((model menu r hr hr').prefixKernel n x)
      {frestrictLe (π := fun _ => State menu) n (path menu x w)} =
      ∏ j ∈ Finset.range n, digitLaw menu (x.1 j) (w j) := by
  rw [FixedRatioMarkovModel.prefixKernel_singleton]
  simp only [path, indicator_of_mem (mem_singleton x), one_mul]
  refine Finset.prod_congr rfl fun j _ => ?_
  change transition menu (path menu x w j) {(shiftBy menu x.1 (j+1), w j)} = _
  rw [transition_singleton]
  simp only [path_first, shift_shiftBy, shiftBy, Nat.add_zero, if_true]

/-- If a finite trajectory has positive mass, its menu coordinate at
every time is the corresponding deterministic shift of the initial menu. -/
theorem prefixKernel_positive_menu {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (x : State menu) (z : ℕ → State menu) {n : ℕ}
    (hz : 0 < ((model menu r hr hr').prefixKernel n x)
      {frestrictLe (π := fun _ => State menu) n z}) :
    ∀ j ≤ n, (z j).1 = shiftBy menu x.1 j := by
  classical
  rw [FixedRatioMarkovModel.prefixKernel_singleton] at hz
  have hstart : z 0 = x := by
    by_contra hn
    simp only [Set.indicator, Set.mem_singleton_iff, if_neg hn, zero_mul, lt_self_iff_false] at hz
  have hshift (j : ℕ) (hj : j < n) : (z (j+1)).1 = shift menu (z j).1 := by
    by_contra hn
    have hzero : (model menu r hr hr').transition (z j) {z (j+1)} = 0 := by
      exact (transition_singleton menu (z j) (z (j+1))).trans (if_neg hn)
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr hj) hzero, mul_zero] at hz
    exact (lt_irrefl _ hz)
  intro j
  induction j with
  | zero =>
    intro _
    rw [hstart]
    funext i; simp [shiftBy]
  | succ j ih =>
    intro hj
    rw [hshift j hj, ih (Nat.le_of_lt hj), shift_shiftBy]

private def filledWord (x : State menu) {n : ℕ} (w : Fin n → Fin D.card) (j : ℕ) :
    Fin D.card := if h : j < n then w ⟨j,h⟩ else x.2

private def wordPrefix (x : State menu) {n : ℕ} (w : Fin n → Fin D.card) :
    (i : Finset.Iic n) → State menu :=
  frestrictLe (π := fun _ => State menu) n (path menu x (filledWord menu x w))

private theorem measurable_path (x : State menu) : Measurable (path menu x) := by
  apply measurable_pi_lambda
  intro j
  cases j with
  | zero => exact measurable_const
  | succ j => exact measurable_const.prodMk (measurable_pi_apply j)

private theorem preimage_wordPrefix (x : State menu) {n : ℕ} (w : Fin n → Fin D.card) :
    (fun a => frestrictLe (π := fun _ => State menu) n (path menu x a)) ⁻¹' {wordPrefix menu x w} =
      Set.pi (↑(Finset.range n) : Set ℕ) (fun j => {filledWord menu x w j}) := by
  ext a
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
  constructor
  · intro h j hj
    exact congrArg Prod.snd (congrFun h ⟨j+1, Finset.mem_Iic.mpr hj⟩)
  · intro h
    funext j
    rcases j with ⟨j, hj⟩
    cases j with
    | zero => rfl
    | succ j =>
      have hj' : j < n := Finset.mem_Iic.mp hj
      exact congrArg (fun d => (shiftBy menu x.1 (j+1), d)) (h j hj')

/-- The infinite product law for successive new digits. -/
def independentDigits (x : State menu) : Measure (ℕ → Fin D.card) :=
  Measure.infinitePi (fun i => (digitLaw menu (x.1 i)).toMeasure)

private theorem independent_prefix_same_mass (x : State menu) {n : ℕ}
    (w : Fin n → Fin D.card) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ((independentDigits menu x).map
      (fun a => frestrictLe (π := fun _ => State menu) n (path menu x a))) {wordPrefix menu x w} =
        ((model menu r hr hr').prefixKernel n x) {wordPrefix menu x w} := by
  have hm : Measurable (fun a => frestrictLe (π := fun _ => State menu) n (path menu x a)) :=
    (measurable_frestrictLe n).comp (measurable_path menu x)
  rw [Measure.map_apply hm (MeasurableSet.singleton _), preimage_wordPrefix, independentDigits, Measure.infinitePi_pi,
    wordPrefix, prefixKernel_path_probability]
  · refine Finset.prod_congr rfl fun j _ => ?_
    exact PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)
  · intro j _
    exact MeasurableSet.singleton _

/-- The prescribed product law and the Markov law give the same finite
prefix marginal. Equality on singletons in the supported finite image
suffices because both sides are probability measures. -/
theorem prefixKernel_eq_independent (x : State menu) (n : ℕ) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    (model menu r hr hr').prefixKernel n x =
      (independentDigits menu x).map
        (fun a => frestrictLe (π := fun _ => State menu) n (path menu x a)) := by
  classical
  let Y := (i : Finset.Iic n) → State menu
  let P := (model menu r hr hr').prefixKernel n x
  let F (a : ℕ → Fin D.card) : Y := frestrictLe (π := fun _ => State menu) n (path menu x a)
  let Q := (independentDigits menu x).map F
  let A : Finset Y := Finset.univ.image (wordPrefix menu x (n := n))
  have hF : Measurable F := (measurable_frestrictLe n).comp (measurable_path menu x)
  have hA (a : ℕ → Fin D.card) : F a ∈ A := by
    refine Finset.mem_image.mpr ⟨fun j => a j, Finset.mem_univ _, ?_⟩
    have hw : F a ∈ ({wordPrefix menu x (fun j : Fin n => a j)} : Set Y) := by
      change a ∈ F ⁻¹' {wordPrefix menu x (fun j : Fin n => a j)}
      rw [preimage_wordPrefix]
      intro j hj
      simp [filledWord, Finset.mem_range.mp hj]
    exact hw.symm
  have : IsProbabilityMeasure (independentDigits menu x) := by unfold independentDigits; infer_instance
  have hQ₁ : Q (A : Set Y) = 1 := by
    change ((independentDigits menu x).map F) (A : Set Y) = 1
    rw [Measure.map_apply hF (Finset.measurableSet _),
      show F ⁻¹' (↑A : Set Y) = univ from eq_univ_of_forall hA]
    exact measure_univ
  have hAtom (z : Y) (hz : z ∈ A) : Q {z} = P {z} := by
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hz
    exact independent_prefix_same_mass menu x w hr hr'
  have : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map hF.aemeasurable
  have hQa : (A : Set Y) =ᵐ[Q] (univ : Set Y) :=
    (ae_eq_univ_iff_measure_eq (Finset.measurableSet A).nullMeasurableSet).mpr (hQ₁.trans measure_univ.symm)
  change P = Q
  symm
  apply Measure.eq_of_le_of_measure_univ_eq _ (by simp)
  refine Measure.le_iff.mpr fun B hB => ?_
  let A' := A.filter fun z => z ∈ B
  have hA' : (A' : Set Y) = (A : Set Y) ∩ B := by ext z; simp [A']
  calc
    Q B = Q (A' : Set Y) := by
      rw [hA']
      simpa only [Set.univ_inter] using
        (measure_congr (hQa.inter (Filter.EventuallyEq.rfl : B =ᵐ[Q] B))).symm
    _ = P (A' : Set Y) := by
      rw [← sum_measure_singleton, ← sum_measure_singleton]
      exact Finset.sum_congr rfl fun z hz => hAtom z (Finset.mem_filter.mp hz).1
    _ ≤ P B := measure_mono (by rw [hA']; exact inter_subset_right)

/-- The full Markov orbit law is the independent digit law mapped to
state sequences starting from the prescribed initial state. -/
theorem orbitKernel_eq_independent (x : State menu) {r : ℝ}
    (hr : 0 < r) (hr' : r < 1) :
    (model menu r hr hr').orbitKernel x = (independentDigits menu x).map (path menu x) := by
  apply (model menu r hr hr').orbitKernel_eq_of_map_prefix
  intro n
  rw [Measure.map_map (measurable_frestrictLe n) (measurable_path menu x)]
  exact (prefixKernel_eq_independent menu x n hr hr').symm

/-- The sequence of score laws read from a full-shift state. -/
def environment (x : State menu) (j : ℕ) : PMF D := ((finLabels menu).symm (x.1 j)).val

theorem environment_mem (x : State menu) : environment menu x ∈ External.fullShift menu :=
  fun j => ((finLabels menu).symm (x.1 j)).property

theorem environment_surj (p : ℕ → PMF D) (hp : p ∈ External.fullShift menu) :
    ∃ x : State menu, environment menu x = p := by
  let d : D := (p 0).support_nonempty.some
  exact ⟨(fun j => finLabels menu ⟨p j, hp j⟩, finLabels D d), by
    funext j
    simp [environment]
  ⟩

private theorem independentDigits_decode (x : State menu) :
    (independentDigits menu x).map (fun a j => (finLabels D).symm (a j)) =
      Measure.infinitePi (fun j => (environment menu x j).toMeasure) := by
  unfold independentDigits
  have hdec : Measurable ((finLabels D).symm : Fin D.card → D) := measurable_of_finite _
  rw [Measure.infinitePi_map_pi _ (fun _ => hdec)]
  congr 1
  funext j
  rw [PMF.toMeasure_map _ _ hdec]
  unfold digitLaw environment
  rw [PMF.map_comp]
  simpa using PMF.map_id (((finLabels menu).symm (x.1 j)).val)

/-- The time-zero digit translates the series, and the next digit enters
with coefficient `r`. -/
theorem orbitCode_path (x : State menu) (a : ℕ → Fin D.card) {r : ℝ}
    (hr : 0 < r) (hr' : r < 1) :
    (model menu r hr hr').orbitCode (path menu x a) =
      digit menu x + r * ∑' j : ℕ, r ^ j * (((finLabels D).symm (a j) : D) : ℚ) := by
  let M := model menu r hr hr'
  have h := (M.summable_norm_orbitCode (path menu x a)).of_norm.tsum_eq_zero_add
  change M.orbitCode _ = _
  rw [FixedRatioMarkovModel.orbitCode, h, ← tsum_mul_left]
  congr 1
  · simp [M, model, path]
  · congr 1
    funext j
    change r ^ (j+1) * (((finLabels D).symm (a j) : D) : ℚ) = _
    rw [pow_succ]
    ring

/-- Under full-shift transitions the measure at a state is the independent
series law translated by the starting digit and contracted by `r`. -/
theorem lawKernel_eq_seriesLaw (x : State menu) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    (model menu r hr hr').lawKernel x =
      (External.seriesLaw D r (environment menu x)).map (fun y => digit menu x + r * y) := by
  let M := model menu r hr hr'
  let dec (a : ℕ → Fin D.card) (j : ℕ) : D := (finLabels D).symm (a j)
  let code (a : ℕ → D) : ℝ := ∑' j : ℕ, r ^ j * ((a j : ℚ) : ℝ)
  have hdec : Measurable dec := by
    exact measurable_pi_lambda _ (fun j => (measurable_of_finite _).comp (measurable_pi_apply j))
  have hcode : Measurable code :=
    Measurable.tsum fun j => measurable_const.mul ((measurable_of_finite (fun d : D => ((d : ℚ) : ℝ))).comp (measurable_pi_apply j))
  have haff : Measurable (fun y : ℝ => digit menu x + r * y) :=
    measurable_const.add (measurable_const.mul measurable_id)
  change (M.orbitKernel.map M.orbitCode) x = _
  rw [Kernel.map_apply _ M.measurable_orbitCode, orbitKernel_eq_independent menu x hr hr',
    Measure.map_map M.measurable_orbitCode (measurable_path menu x)]
  change _ = (((Measure.infinitePi (fun j => (environment menu x j).toMeasure)).map code).map _)
  rw [← independentDigits_decode menu x, Measure.map_map haff hcode,
    Measure.map_map (haff.comp hcode) hdec]
  congr 1
  funext a
  exact orbitCode_path menu x a hr hr'

/-- Encode a score word as a finite path starting at the chosen state. -/
def prefixOfWord (x : State menu) {n : ℕ} (w : Fin n → D) : Finset.Iic n → State menu :=
  wordPrefix menu x (fun j => finLabels D (w j))

theorem prefixOfWord_injective (x : State menu) (n : ℕ) :
    Function.Injective (prefixOfWord menu x (n := n)) := by
  intro u v h
  funext j
  apply (finLabels D).injective
  simpa [prefixOfWord, wordPrefix, frestrictLe_apply, path, filledWord, j.isLt] using
    congrArg Prod.snd (congrFun h ⟨j.val+1, Finset.mem_Iic.mpr j.isLt⟩)

/-- The initial state contributes a common translation to all word codes. -/
theorem prefixCode_prefixOfWord (x : State menu) {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    {n : ℕ} (w : Fin n → D) :
    (model menu r hr hr').prefixCode (prefixOfWord menu x w) =
      digit menu x + r * External.sumAt D r n w := by
  let e : Fin (n + 1) ≃ Finset.Iic n :=
    ⟨fun j => ⟨j.val, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp j.isLt)⟩,
      fun j => ⟨j.val, Nat.lt_succ_iff.mpr (Finset.mem_Iic.mp j.property)⟩, fun _ => rfl, fun _ => rfl⟩
  unfold FixedRatioMarkovModel.prefixCode
  rw [← e.sum_comp, Fin.sum_univ_succ, External.sumAt, Finset.mul_sum]
  congr 1
  · change r ^ (0 : ℕ) * digit menu x = digit menu x
    simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    change r ^ (j.val + 1) * digit menu
      (shiftBy menu x.1 (j.val + 1), filledWord menu x (fun i => finLabels D (w i)) j.val) = _
    simp [digit, filledWord, j.isLt, pow_succ]
    ring

private theorem prefixKernel_apply_prefixOfWord (x : State menu) {n : ℕ}
    (w : Fin n → D) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    (model menu r hr hr').prefixKernel n x {prefixOfWord menu x w} =
      ∏ j : Fin n, environment menu x j (w j) := by
  rw [prefixOfWord, wordPrefix, prefixKernel_path_probability,
    ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [filledWord, j.isLt, digitLaw, environment, PMF.map_apply]

private theorem prefixKernel_singleton_zero (x : State menu) {n : ℕ}
    (z : Finset.Iic n → State menu) {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hz : z ∉ Set.range (prefixOfWord menu x (n := n))) :
    (model menu r hr hr').prefixKernel n x {z} = 0 := by
  have hF : Measurable (fun a => frestrictLe (π := fun _ => State menu) n (path menu x a)) :=
    (measurable_frestrictLe n).comp (measurable_path menu x)
  rw [prefixKernel_eq_independent, Measure.map_apply hF (MeasurableSet.singleton _)]
  suffices h : (fun a => frestrictLe (π := fun _ => State menu) n (path menu x a)) ⁻¹' {z} = ∅ by
    rw [h, measure_empty]
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro a ha
  apply hz
  refine ⟨fun j => (finLabels D).symm (a j), ?_⟩
  change frestrictLe (π := fun _ => State menu) n (path menu x a) = z at ha
  rw [← ha]
  funext j
  rcases j with ⟨j, hj⟩
  cases j with
  | zero => rfl
  | succ j =>
    have hj' : j < n := Finset.mem_Iic.mp hj
    simp [prefixOfWord, wordPrefix, frestrictLe_apply, path, filledWord, hj']

/-- Positive stopped paths are precisely the images of positive words. -/
theorem mem_stoppedSupport_iff (x : State menu) {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (m : ℕ) (z : Finset.Iic (External.stoppingLength r m) → State menu) :
    z ∈ (model menu r hr hr').stoppedSupport m x ↔
      ∃ w : Fin (External.stoppingLength r m) → D,
        prefixOfWord menu x w = z ∧ 0 < External.pathMass D (environment menu x) _ w := by
  have hmass (w : Fin (External.stoppingLength r m) → D) :
      ((model menu r hr hr').prefixKernel (External.stoppingLength r m) x
        {prefixOfWord menu x w}).toReal = External.pathMass D (environment menu x) _ w := by
    rw [prefixKernel_apply_prefixOfWord menu x w hr hr', ENNReal.toReal_prod]
    rfl
  constructor
  · intro hz
    have hh : z ∈ Set.range (prefixOfWord menu x (n := External.stoppingLength r m)) := by
      by_contra hn
      exact (ne_of_gt hz) (prefixKernel_singleton_zero menu x z hr hr' hn)
    obtain ⟨w, rfl⟩ := hh
    refine ⟨w, rfl, ?_⟩
    rw [← hmass]
    exact ENNReal.toReal_pos (ne_of_gt hz) (measure_ne_top _ _)
  · rintro ⟨w, rfl, hw⟩
    rw [← hmass] at hw
    exact (ENNReal.toReal_pos_iff.mp hw).1.bot_lt

/-- A stopped trajectory has a unique positive-weight word. Its energy
therefore agrees with the word energy, including zero-probability scores. -/
theorem stoppedEnergy_eq (x : State menu) {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (q : ℝ) (hq : 0 < q) (m : ℕ) :
    (model menu r hr hr').stoppedEnergy q m x =
      External.stoppedEnergy D r q m (environment menu x) := by
  let M := model menu r hr hr'
  let n := M.stop m
  let f := prefixOfWord menu x (n := n)
  have hf : Function.Injective f := prefixOfWord_injective menu x n
  change (∑' z, (M.prefixKernel n x {z}).toReal ^ q) =
    ∑ w : Fin n → D, (External.pathMass D (environment menu x) n w) ^ q
  rw [tsum_eq_sum (s := Finset.univ.image f)]
  · rw [Finset.sum_image hf.injOn]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [prefixKernel_apply_prefixOfWord menu x w hr hr', ENNReal.toReal_prod]
    rfl
  · intro z hz
    have hz' : z ∉ Set.range f := by simpa using hz
    rw [prefixKernel_singleton_zero menu x z hr hr' hz', ENNReal.toReal_zero, Real.zero_rpow hq.ne']

/-- From a fixed state the stopped menu coordinate is deterministic, and
all possible endpoint pairs are indexed by the last digit. -/
theorem endpoints_subset (x : State menu) {r : ℝ} (hr : 0 < r) (hr' : r < 1) (m : ℕ) :
    (model menu r hr hr').endpoints m x ⊆
      Set.range (fun d : Fin D.card =>
        (r ^ (model menu r hr hr').stop m, (shiftBy menu x.1 ((model menu r hr hr').stop m), d))) := by
  let M := model menu r hr hr'
  let n := M.stop m
  rintro _ ⟨z, hz, rfl⟩
  have h : z ∈ Set.range (prefixOfWord menu x (n := n)) := by
    by_contra hn
    exact (ne_of_gt hz) (prefixKernel_singleton_zero menu x z hr hr' hn)
  obtain ⟨w, rfl⟩ := h
  refine ⟨(prefixOfWord menu x w ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2, ?_⟩
  have hh (i : Finset.Iic n) (hi : 0 < i.val) :
      (prefixOfWord menu x w i).1 = shiftBy menu x.1 i.val := by
    obtain ⟨i, hi'⟩ := i
    cases i with
    | zero => exact False.elim (Nat.not_lt_zero _ hi)
    | succ j => rfl
  change (r ^ n, shiftBy menu x.1 n, _) =
    (r ^ n, prefixOfWord menu x w ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
  rw [← hh ⟨n, Finset.mem_Iic.mpr le_rfl⟩ (M.stop_isLeast m).1.1]

end
end FullShiftMarkov
end RationalSelfSimilarMeasures
