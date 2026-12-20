import RationalSelfSimilarMeasures.OrbitLocalEntropy

/-! Conditioning the local entropy bound on the observations before a window. -/

open Finset
open scoped Classical

namespace RationalSelfSimilarMeasures.RoundedOrbit

open FiniteInformation

noncomputable section

local instance (priority := high) orbitPastEq (l : ℕ) : DecidableEq (ℤ × (Fin l → ℤ)) :=
  FiniteInformation.classicalEq _

/-- The full-history conditional entropy at time `j`, including the
initial rounded value in the conditioning. -/
def orbitEntropyIncrement {Ω : Type*} (a b : ℕ) (F : Finset Ω) (p : Ω → ℝ)
    (y : Ω → ℕ → ℤ) (j : ℕ) : ℝ :=
  condEntropy F p (fun w => error a b (y w) j)
    (fun w => (y w 0, errorHistory a b (y w) j))

/-- The local estimate applies to each window after conditioning on its
past. The truncated terms are the original full-history increments. -/
theorem window_error_entropy_le (subspace : External.SchlickeweiSubspaceTheorem)
    {a b : ℕ} (ha : 1 < a) (hab : a < b) (hc : a.Coprime b)
    {G : ℝ → ℝ} (hG : Potential G) (growth : SinglePotentialGrowth ((b : ℝ) / a) G)
    {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) :
    let β := (b : ℝ) / a
    ∃ ν₀ : ℝ, 1 ≤ ν₀ ∧ ∀ ν ≥ ν₀, ∃ A : ℝ, 0 ≤ A ∧
      ∀ (l m : ℕ) {Ω : Type} (F : Finset Ω) (p x : Ω → ℝ) {α : ℝ},
        (1 / 3 ≤ α ∧ α ≤ 2 / 3) →
        (∀ w ∈ F, 0 ≤ p w) → (∑ w ∈ F, p w = 1) →
        let y (w : Ω) := rounded β α (x w)
        let x' (w : Ω) := β ^ l * x w
        (∑ j ∈ range m, orbitEntropyIncrement a b F p y (l + j)) ≤
          (∑ w ∈ F, p w * potentialSum β G m (x' w)) +
          ε * ((∑ w ∈ F, p w * (eventCount a b (y w) l m : ℝ)) + 1) +
          ν * (∑ w ∈ F, p w * (boundaryCount β α (ν ^ 2)⁻¹ (x' w) m : ℝ)) + A +
          ∑ j ∈ Finset.Ico (m - ⌊τ * (m : ℝ)⌋₊) m, orbitEntropyIncrement a b F p y (l + j) := by
  dsimp only
  let β := (b : ℝ) / a
  obtain ⟨ν₀, hν₀, hlocal⟩ := local_error_entropy_le subspace ha hab hc hG growth hε hτ hτ₁
  refine ⟨ν₀, hν₀, fun ν hν => ?_⟩
  obtain ⟨A, hA, hloc⟩ := hlocal ν hν
  refine ⟨A, hA, fun l m {Ω} F p x {α} hα hp hp₁ => ?_⟩
  let η := (ν ^ 2)⁻¹
  let x' (w : Ω) := β ^ l * x w
  let y (w : Ω) := rounded β α (x w)
  let e (w : Ω) := error a b (y w)
  let g (w : Ω) := y w 0
  let past (w : Ω) := (g w, fun k : Fin l => e w k)
  let fw (w : Ω) (j : Fin m) := e w (l + j)
  let S := Finset.Ico (m - ⌊τ * (m : ℝ)⌋₊) m
  let d (j : ℕ) (w : Ω) := e w (l + j)
  let h (j : ℕ) (w : Ω) (k : Fin j) := e w (l + k)
  let cost (w : Ω) :=
    potentialSum β G m (x' w) + ε * (eventCount a b (y w) l m : ℝ) +
      ν * (boundaryCount β α η (x' w) m : ℝ)
  have hry (w : Ω) (j : ℕ) : rounded β α (x' w) j = y w (l + j) := by
    change ⌊β ^ j * (β ^ l * x w) + α⌋ = ⌊β ^ (l + j) * x w + α⌋
    rw [pow_add]
    congr 2
    ring
  have hre (w : Ω) (j : ℕ) : error a b (rounded β α (x' w)) j = e w (l + j) := by
    unfold e error
    rw [hry, hry, Nat.add_assoc]
  have hrk (w : Ω) : eventCount a b (rounded β α (x' w)) 0 m = eventCount a b (y w) l m := by
    unfold eventCount
    simp only [Nat.zero_add, hre, e]
  have hfib (v : ℤ × (Fin l → ℤ)) (hv : v ∈ F.image past) (q : Ω → ℝ)
      (hq : ∀ w ∈ F.filter (fun w => past w = v), 0 ≤ q w)
      (hq₁ : ∑ w ∈ F.filter (fun w => past w = v), q w = 1) :
      let I := F.filter (fun w => past w = v)
      entropy I q fw ≤ (∑ w ∈ I, q w * cost w) + (A + ε) +
        ∑ j ∈ S, condEntropy I q (d j) (h j) := by
    dsimp only
    let I := F.filter (fun w => past w = v)
    obtain ⟨w₀, _, hw₀⟩ := mem_image.mp hv
    have hround (w : Ω) (hw : w ∈ I) : rounded β α (x' w) 0 = y w₀ l := by
      have he : past w = past w₀ := (mem_filter.mp hw).2.trans hw₀.symm
      have hh₀ : y w 0 = y w₀ 0 := congrArg Prod.fst he
      have hh (j : ℕ) (hj : j < l) : e w j = e w₀ j := congrFun (congrArg Prod.snd he) ⟨j, hj⟩
      rw [hry, Nat.add_zero]
      exact intOrbit_eq_of_errors (a := a) (b := b) (zero_lt_one.trans ha) hh₀ hh l le_rfl
    have hb := hloc m I q x' hα hq hq₁ hround
    dsimp only at hb
    dsimp only [β] at hre hrk
    simp only [entropyIncrement, hre, hrk] at hb
    have hs : (∑ w ∈ I, q w * cost w) =
      (∑ w ∈ I, q w * potentialSum β G m (x' w)) +
        ε * (∑ w ∈ I, q w * (eventCount a b (y w) l m : ℝ)) +
          ν * (∑ w ∈ I, q w * (boundaryCount β α η (x' w) m : ℝ)) := by
      simp only [cost, mul_add, sum_add_distrib, mul_left_comm (q _), ← mul_sum]
    rw [hs]
    change entropy I q fw ≤ _
    change entropy I q fw ≤ _ at hb
    change _ ≤ _ + _ + _ + A + ∑ j ∈ S, condEntropy I q (d j) (h j) at hb
    linarith only [hb]
  have hb := condEntropy_le_of_normalized_fibers F p fw past cost S d h (A + ε) hp hfib
  have hleft : condEntropy F p fw past = ∑ j ∈ range m, orbitEntropyIncrement a b F p y (l + j) :=
    condEntropy_window F p e g hp l m
  have hright (j : ℕ) : condEntropy F p (d j) (fun w => (past w, h j w)) =
      orbitEntropyIncrement a b F p y (l + j) := by
    rw [← condEntropy_fibers]
    exact condEntropy_window_fibers F p e g hp l j
  rw [hleft, hp₁, one_mul] at hb
  simp_rw [hright] at hb
  have hs : (∑ w ∈ F, p w * cost w) =
      (∑ w ∈ F, p w * potentialSum β G m (x' w)) +
        ε * (∑ w ∈ F, p w * (eventCount a b (y w) l m : ℝ)) +
        ν * (∑ w ∈ F, p w * (boundaryCount β α η (x' w) m : ℝ)) := by
    simp only [cost, mul_add, sum_add_distrib, mul_left_comm (p _), ← mul_sum]
  rw [hs] at hb
  change _ ≤ _ + _ + _ + A + ∑ j ∈ S, orbitEntropyIncrement a b F p y (l + j)
  linarith only [hb]

end
end RationalSelfSimilarMeasures.RoundedOrbit
