import RationalSelfSimilarMeasures.ConditionalEntropy

/-! Entropy, conditioning, and coding for finite weighted laws. -/

open Finset
open scoped Classical

namespace RationalSelfSimilarMeasures.FiniteInformation

noncomputable section

local instance (priority := high) classicalEq (T : Type*) : DecidableEq T := Classical.decEq T

variable {Ω A B C : Type*}

/-- Mass of an output value under a finite weighted law. -/
def outputMass (I : Finset Ω) (p : Ω → ℝ) (f : Ω → A) (a : A) : ℝ := by
  exact ∑ w ∈ I.filter (fun w => f w = a), p w

/-- The weighted entropy of the distribution of a finite-valued observation. -/
def entropy (I : Finset Ω) (p : Ω → ℝ) (f : Ω → A) : ℝ := by
  exact massEntropy (I.image f) (outputMass I p f)

/-- Weighted conditional entropy, calculated on the fibers of the observation
being conditioned on. Fibers of mass zero contribute zero. -/
def condEntropy (I : Finset Ω) (p : Ω → ℝ) (f : Ω → A) (g : Ω → B) : ℝ := by
  exact ∑ v ∈ I.image g, entropy (I.filter (fun w => g w = v)) p f

theorem outputMass_nonneg (I : Finset Ω) (p : Ω → ℝ) (f : Ω → A)
    (hp : ∀ w ∈ I, 0 ≤ p w) (v : A) : 0 ≤ outputMass I p f v := by
  exact sum_nonneg fun w hw => hp w (mem_filter.mp hw).1

theorem outputMass_eq_zero (I : Finset Ω) (p : Ω → ℝ) (f : Ω → A)
    {v : A} (hv : v ∉ I.image f) : outputMass I p f v = 0 := by
  exact sum_eq_zero fun w hw => (hv (mem_image.mpr ⟨w, (mem_filter.mp hw).1,
    (mem_filter.mp hw).2⟩)).elim

theorem sum_outputMass (I : Finset Ω) (p : Ω → ℝ) (f : Ω → A)
    (J : Finset A) (hf : ∀ w ∈ I, f w ∈ J) :
    ∑ v ∈ J, outputMass I p f v = ∑ w ∈ I, p w := by
  exact sum_fiberwise_of_maps_to hf p

theorem entropy_eq_alphabet (I : Finset Ω) (p : Ω → ℝ) (f : Ω → A)
    (J : Finset A) (hf : ∀ w ∈ I, f w ∈ J) :
    entropy I p f = massEntropy J (outputMass I p f) := by
  exact massEntropy_subset_of_zero _ _ _ (image_subset_iff.mpr hf)
    (fun _ _ hj => outputMass_eq_zero I p f hj)

theorem entropy_nonneg (I : Finset Ω) (p : Ω → ℝ) (f : Ω → A)
    (hp : ∀ w ∈ I, 0 ≤ p w) : 0 ≤ entropy I p f := by
  exact massEntropy_nonneg _ _ (fun v _ => outputMass_nonneg I p f hp v)

theorem condEntropy_nonneg (I : Finset Ω) (p : Ω → ℝ) (f : Ω → A) (g : Ω → B)
    (hp : ∀ w ∈ I, 0 ≤ p w) : 0 ≤ condEntropy I p f g := by
  exact sum_nonneg fun _ _ => entropy_nonneg _ p f (fun w hw => hp w (mem_filter.mp hw).1)

/-- Pushing forward through a composite is the same as pushing forward twice. -/
theorem outputMass_comp (I : Finset Ω) (p : Ω → ℝ) (f : Ω → A) (g : A → B) (v : B) :
    outputMass (I.image f) (outputMass I p f) g v = outputMass I p (g ∘ f) v := by
  let J := (I.image f).filter fun a => g a = v
  let E := I.filter fun w => g (f w) = v
  change (∑ a ∈ J, ∑ w ∈ I.filter (fun w => f w = a), p w) = ∑ w ∈ E, p w
  rw [← sum_fiberwise_of_maps_to (t := J) (g := f)
    (fun w hw => mem_filter.mpr ⟨mem_image_of_mem f (mem_filter.mp hw).1,
      (mem_filter.mp hw).2⟩)]
  refine sum_congr rfl fun a ha => ?_
  congr 1
  ext w
  have ha' := (mem_filter.mp ha).2
  simp only [mem_filter]
  exact ⟨fun ⟨hw, he⟩ => ⟨⟨hw, he ▸ ha'⟩, he⟩, fun ⟨⟨hw, _⟩, he⟩ => ⟨hw, he⟩⟩

theorem entropy_comp (I : Finset Ω) (p : Ω → ℝ) (f : Ω → A) (g : A → B) :
    entropy (I.image f) (outputMass I p f) g = entropy I p (g ∘ f) := by
  unfold entropy
  rw [image_image, show outputMass (I.image f) (outputMass I p f) g =
    outputMass I p (g ∘ f) from funext (outputMass_comp I p f g)]

theorem entropy_eq_of_eq_on (I : Finset Ω) (p : Ω → ℝ) {f g : Ω → A}
    (h : ∀ w ∈ I, f w = g w) : entropy I p f = entropy I p g := by
  unfold entropy
  rw [image_congr h]
  congr 1
  funext v
  unfold outputMass
  congr 1
  exact filter_congr fun w hw => by rw [h w hw]

theorem entropy_comp_le (I : Finset Ω) (p : Ω → ℝ) (f : Ω → A) (g : A → B)
    (hp : ∀ w ∈ I, 0 ≤ p w) :
    entropy I p (g ∘ f) ≤ entropy I p f := by
  rw [← entropy_comp]
  have he := massEntropy_fibers (I.image f) ((I.image f).image g) g (outputMass I p f)
    (fun a ha => mem_image_of_mem g ha) (fun a _ => outputMass_nonneg I p f hp a)
  unfold entropy
  rw [he]
  exact le_add_of_nonneg_right (sum_nonneg fun v _ => massEntropy_nonneg _ _ fun a _ =>
    outputMass_nonneg I p f hp a)

theorem entropy_le_of_determines (I : Finset Ω) (p : Ω → ℝ) (f : Ω → A) (g : Ω → B)
    (hp : ∀ w ∈ I, 0 ≤ p w) (h : ∀ w ∈ I, ∀ z ∈ I, g w = g z → f w = f z) :
    entropy I p f ≤ entropy I p g := by
  by_cases hI : I.Nonempty
  · obtain ⟨w₀, hw₀⟩ := hI
    let w (v : B) : Ω :=
      if hv : v ∈ I.image g then Classical.choose (mem_image.mp hv) else w₀
    have hw (z : Ω) (hz : z ∈ I) : f z = (f ∘ w ∘ g) z := by
      have hm := mem_image_of_mem g hz
      obtain ⟨ha, he⟩ := Classical.choose_spec (mem_image.mp hm)
      change f z = f (w (g z))
      rw [show w (g z) = Classical.choose (mem_image.mp hm) by dsimp only [w]; rw [dif_pos hm]]
      exact h z hz _ ha he.symm
    exact (entropy_eq_of_eq_on I p hw).le.trans (entropy_comp_le I p g (f ∘ w) hp)
  · simp [not_nonempty_iff_eq_empty.mp hI, entropy, massEntropy]

theorem entropy_eq_of_same_information (I : Finset Ω) (p : Ω → ℝ)
    (f : Ω → A) (g : Ω → B) (hp : ∀ w ∈ I, 0 ≤ p w)
    (h : ∀ w ∈ I, ∀ z ∈ I, f w = f z ↔ g w = g z) :
    entropy I p f = entropy I p g :=
  le_antisymm (entropy_le_of_determines I p f g hp (fun w hw z hz => (h w hw z hz).mpr))
    (entropy_le_of_determines I p g f hp (fun w hw z hz => (h w hw z hz).mp))

private theorem fiber_image_pair (I : Finset Ω) (f : Ω → A) (g : Ω → B) (v : B) :
    ((I.image (fun w => (g w, f w))).filter (fun b => b.1 = v)) =
      (I.filter (fun w => g w = v)).image (fun w => (g w, f w)) := by
  ext b
  simp only [mem_filter, mem_image]
  exact ⟨fun ⟨⟨w, hw, he⟩, hb⟩ => ⟨w, ⟨hw, congrArg Prod.fst he |>.trans hb⟩, he⟩,
    fun ⟨w, ⟨hw,hv⟩, he⟩ => ⟨⟨w, hw, he⟩, (congrArg Prod.fst he).symm.trans hv⟩⟩

/-- Chain rule for a finite weighted law. -/
theorem entropy_joint (I : Finset Ω) (p : Ω → ℝ) (f : Ω → A) (g : Ω → B)
    (hp : ∀ w ∈ I, 0 ≤ p w) :
    entropy I p (fun w => (g w, f w)) = entropy I p g + condEntropy I p f g := by
  let h (w : Ω) := (g w, f w)
  let J := I.image h
  have hmap (v : B × A) (hv : v ∈ J) : v.1 ∈ I.image g := by
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    exact mem_image_of_mem g hw
  unfold entropy condEntropy
  change massEntropy J (outputMass I p h) =
    massEntropy (I.image g) (outputMass I p g) + ∑ v ∈ I.image g, entropy (I.filter fun w => g w = v) p f
  rw [massEntropy_fibers J (I.image g) Prod.fst _ hmap
    (fun _ _ => outputMass_nonneg I p h hp _)]
  congr 1
  · congr 1
    funext v
    exact outputMass_comp I p h Prod.fst v
  · refine sum_congr rfl fun v hv => ?_
    let E := I.filter (fun w => g w = v)
    have hE : (J.filter fun b => b.1 = v) = E.image h := fiber_image_pair I f g v
    rw [hE]
    have hmass (b : B × A) (hb : b ∈ E.image h) : outputMass I p h b = outputMass E p h b := by
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hb
      have hvz := (mem_filter.mp hz).2
      unfold outputMass
      congr 1
      ext w
      simp only [E, mem_filter]
      exact ⟨fun ⟨hw, he⟩ => ⟨⟨hw, (congrArg Prod.fst he).trans hvz⟩, he⟩,
        fun ⟨⟨hw, _⟩, he⟩ => ⟨hw, he⟩⟩
    have heq : massEntropy (E.image h) (outputMass I p h) =
        massEntropy (E.image h) (outputMass E p h) := by
      unfold massEntropy
      rw [sum_congr rfl hmass]
      exact sum_congr rfl fun b hb => by rw [hmass b hb]
    rw [heq]
    exact entropy_eq_of_same_information E p h f (fun w hw => hp w (mem_filter.mp hw).1)
      (fun w hw z hz => by
        change (g w, f w) = (g z, f z) ↔ f w = f z
        rw [Prod.mk.injEq, (mem_filter.mp hw).2, (mem_filter.mp hz).2]
        simp)

/-- Conditioning can only decrease entropy. -/
theorem condEntropy_le_entropy (I : Finset Ω) (p : Ω → ℝ) (f : Ω → A) (g : Ω → B)
    (hp : ∀ w ∈ I, 0 ≤ p w) : condEntropy I p f g ≤ entropy I p f := by
  let E (v : B) := I.filter (fun w => g w = v)
  let J := I.image f
  have hf (v : B) (w : Ω) (hw : w ∈ E v) : f w ∈ J :=
    mem_image_of_mem f (mem_filter.mp hw).1
  change (∑ v ∈ I.image g, entropy (E v) p f) ≤ _
  have hEnt (v : B) : entropy (E v) p f = massEntropy J (outputMass (E v) p f) :=
    entropy_eq_alphabet (E v) p f J (hf v)
  simp_rw [hEnt]
  have h := sum_massEntropy_le (I.image g) J (fun v a => outputMass (E v) p f a)
    (fun v _ a _ => outputMass_nonneg _ p f (fun w hw => hp w (mem_filter.mp hw).1) a)
  apply h.trans_eq
  unfold entropy
  congr 1
  funext a
  have hg : ∀ w ∈ I.filter (fun w => f w = a), g w ∈ I.image g :=
    fun w hw => mem_image_of_mem g (mem_filter.mp hw).1
  unfold outputMass
  rw [← sum_fiberwise_of_maps_to hg]
  exact sum_congr rfl fun v _ => by
    simp only [E, filter_filter, and_comm]

/-- Conditioning on a finer observation decreases the conditional entropy. -/
theorem condEntropy_comp_le (I : Finset Ω) (p : Ω → ℝ) (f : Ω → A) (g : Ω → B)
    (h : B → C) (hp : ∀ w ∈ I, 0 ≤ p w) :
    condEntropy I p f g ≤ condEntropy I p f (h ∘ g) := by
  unfold condEntropy
  rw [← sum_fiberwise_of_maps_to
    (g := h) (t := I.image (h ∘ g)) (fun v hv => by
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
      exact mem_image_of_mem _ hw)]
  refine sum_le_sum fun t ht => ?_
  let E := I.filter (fun w => (h ∘ g) w = t)
  have heq : (I.image g).filter (fun b => h b = t) = E.image g := by
    ext v
    simp only [E, mem_image, mem_filter, Function.comp_apply]
    exact ⟨fun ⟨⟨w, hw, he⟩, ht⟩ => ⟨w, ⟨hw, by rwa [he]⟩, he⟩,
      fun ⟨w, ⟨hw, hh⟩, he⟩ => ⟨⟨w, hw, he⟩, he ▸ hh⟩⟩
  rw [heq]
  have hEq (v : B) (hv : v ∈ E.image g) :
      I.filter (fun w => g w = v) = E.filter (fun w => g w = v) := by
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    ext z
    simp only [E, mem_filter, Function.comp_apply]
    exact ⟨fun ⟨hz, he⟩ => ⟨⟨hz, he ▸ (mem_filter.mp hw).2⟩, he⟩,
      fun ⟨⟨hz, _⟩, he⟩ => ⟨hz, he⟩⟩
  refine (sum_congr rfl (fun v hv => by rw [hEq v hv])).le.trans ?_
  exact condEntropy_le_entropy E p f g (fun w hw => hp w (mem_filter.mp hw).1)

/-- Ordinary subadditivity, allowing zero masses and weighted laws. -/
theorem entropy_joint_le (I : Finset Ω) (p : Ω → ℝ) (f : Ω → A) (g : Ω → B)
    (hp : ∀ w ∈ I, 0 ≤ p w) :
    entropy I p (fun w => (g w, f w)) ≤ entropy I p g + entropy I p f := by
  rw [entropy_joint I p f g hp]
  exact add_le_add_right (condEntropy_le_entropy I p f g hp) _

/-- A code with positive probabilities on a finite output alphabet gives an
entropy upper bound. -/
theorem entropy_le_crossEntropy (I : Finset Ω) (p : Ω → ℝ) (f : Ω → A)
    (J : Finset A) (q : A → ℝ) (hf : ∀ w ∈ I, f w ∈ J) (hp : ∀ w ∈ I, 0 ≤ p w)
    (hq : ∀ v ∈ J, 0 < q v) (hq₁ : ∑ v ∈ J, q v = 1) :
    entropy I p f ≤ ∑ w ∈ I, p w * (-Real.log (q (f w))) := by
  rw [entropy_eq_alphabet I p f J hf, ← sum_fiberwise_of_maps_to hf]
  apply (massEntropy_le_weighted_crossEntropy J (outputMass I p f) q
    (fun v _ => outputMass_nonneg I p f hp v) hq hq₁).trans_eq
  refine sum_congr rfl fun v _ => ?_
  rw [outputMass, sum_mul]
  exact sum_congr rfl fun w hw => by rw [(mem_filter.mp hw).2]

theorem entropy_le_log_card (I : Finset Ω) (p : Ω → ℝ) (f : Ω → A) (J : Finset A)
    (hf : ∀ w ∈ I, f w ∈ J) (hp : ∀ w ∈ I, 0 ≤ p w) :
    entropy I p f ≤ (∑ w ∈ I, p w) * Real.log (J.card : ℝ) := by
  by_cases hJ : J.Nonempty
  · have hcard : 0 < (J.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hJ)
    let q : A → ℝ := fun _ => (J.card : ℝ)⁻¹
    have hq : ∑ v ∈ J, q v = 1 := by simp [q, nsmul_eq_mul, hcard.ne']
    have h := entropy_le_crossEntropy I p f J q hf hp (fun _ _ => inv_pos.mpr hcard) hq
    simpa only [q, Real.log_inv, neg_neg, sum_mul] using h
  · have hI : I = ∅ := not_nonempty_iff_eq_empty.mp (fun ⟨w, hw⟩ => hJ ⟨f w, hf w hw⟩)
    simp [hI, entropy, massEntropy]

/-- The finite Gibbs bound for positive, possibly unnormalized weights. -/
theorem entropy_le_gibbs_weight (I : Finset Ω) (p : Ω → ℝ) (f : Ω → A) (J : Finset A)
    (q : A → ℝ) (hf : ∀ w ∈ I, f w ∈ J) (hp : ∀ w ∈ I, 0 ≤ p w)
    (hq : ∀ v ∈ J, 0 < q v) (hJ : J.Nonempty) :
    entropy I p f ≤
      (∑ w ∈ I, p w) * Real.log (∑ v ∈ J, q v) + ∑ w ∈ I, p w * (-Real.log (q (f w))) := by
  let Z := ∑ v ∈ J, q v
  have hZ : 0 < Z := sum_pos hq hJ
  let r (v : A) := q v / Z
  have hr₁ : ∑ v ∈ J, r v = 1 := by
    simp only [r, div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ hZ.ne'
  apply (entropy_le_crossEntropy I p f J r hf hp
    (fun v hv => div_pos (hq v hv) hZ) hr₁).trans_eq
  rw [sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun w hw => ?_
  rw [show r (f w) = q (f w) / Z from rfl, Real.log_div (hq _ (hf w hw)).ne' hZ.ne']
  ring

/-- A constant observation carries zero entropy, including for an empty
support or vanishing total mass. -/
theorem entropy_constant (I : Finset Ω) (p : Ω → ℝ) (a : A) :
    entropy I p (fun _ => a) = 0 := by
  rw [entropy_eq_alphabet _ _ _ {a} (fun _ _ => mem_singleton_self _)]
  by_cases h : outputMass I p (fun _ => a) a = 0
  · simp [massEntropy, h]
  · simp [massEntropy, div_self h]

/-- The entropy of a prefix is the sum of the successive conditional
entropies, calculated with the original mass function. -/
theorem entropy_prefix (I : Finset Ω) (p : Ω → ℝ) (e : Ω → ℕ → A)
    (hp : ∀ w ∈ I, 0 ≤ p w) (m : ℕ) :
    entropy I p (fun w (j : Fin m) => e w j) =
      ∑ j ∈ range m, condEntropy I p (fun w => e w j) (fun w (k : Fin j) => e w k) := by
  induction m with
  | zero =>
    rw [range_zero, sum_empty]
    refine (entropy_eq_of_eq_on I p (g := fun _ (j : Fin 0) => j.elim0) ?_).trans
      (entropy_constant I p _)
    intro w hw
    funext j
    exact j.elim0
  | succ n ih =>
    rw [sum_range_succ, ← ih, ← entropy_joint _ _ _ _ hp]
    apply entropy_eq_of_same_information _ _ _ _ hp
    intro w _ w' _
    constructor
    · intro h
      apply Prod.ext
      · funext i
        exact congrFun h i.castSucc
      · exact congrFun h (Fin.last n)
    · intro h
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · exact congrArg Prod.snd h
      · exact congrFun (congrArg Prod.fst h) i

/-- Re-encoding the past and the next letter by bijective observations on
the support preserves conditional entropy. -/
theorem condEntropy_eq_of_same_information (I : Finset Ω) (p : Ω → ℝ)
    (f : Ω → A) (g : Ω → B) (f' : Ω → C) {D : Type*} (g' : Ω → D)
    (hp : ∀ w ∈ I, 0 ≤ p w)
    (hf : ∀ w ∈ I, ∀ z ∈ I, f w = f z ↔ f' w = f' z)
    (hg : ∀ w ∈ I, ∀ z ∈ I, g w = g z ↔ g' w = g' z) :
    condEntropy I p f g = condEntropy I p f' g' := by
  have h₁ := entropy_joint I p f g hp
  have h₂ := entropy_joint I p f' g' hp
  have he := entropy_eq_of_same_information I p g g' hp hg
  have hj := entropy_eq_of_same_information I p (fun w => (g w, f w)) (fun w => (g' w, f' w)) hp
    (fun w hw z hz => by simp only [Prod.mk.injEq, hf w hw z hz, hg w hw z hz])
  linarith only [h₁, h₂, he, hj]

end
end RationalSelfSimilarMeasures.FiniteInformation
