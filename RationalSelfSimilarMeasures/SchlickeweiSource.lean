import RationalSelfSimilarMeasures.ExternalResults
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The rational-coefficient, square case of Evertse's Theorem 1.1. -/

open scoped BigOperators

namespace RationalSelfSimilarMeasures

namespace External

/-- Schlickewei's subspace theorem with rational coefficients and as many
forms as variables. The conclusion uses the proper rational subspaces of
Evertse (May 2011), Theorem 1.1. -/
def SchlickeweiSource : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (primes : Finset ℕ), (∀ p ∈ primes, Nat.Prime p) →
    ∀ (arch : Fin n → ((Fin n → ℚ) →ₗ[ℚ] ℚ))
      (padic : ℕ → Fin n → ((Fin n → ℚ) →ₗ[ℚ] ℚ)),
    LinearIndependent ℚ arch → (∀ p ∈ primes, LinearIndependent ℚ (padic p)) →
    ∀ (C ε : ℝ), 0 < C → 0 < ε →
    ∃ spaces : Finset (Submodule ℚ (Fin n → ℚ)), (∀ V ∈ spaces, V ≠ ⊤) ∧
      ∀ x : Fin n → ℤ, Finset.univ.gcd (fun i => (x i).natAbs) = 1 →
        ((∏ i, |(arch i (fun j => (x j : ℚ)) : ℝ)|) *
            ∏ p ∈ primes, ∏ i, (padicNorm p (padic p i (fun j => (x j : ℚ))) : ℝ)) ≤
          C * ((Finset.univ.sup (fun i => (x i).natAbs) : ℕ) : ℝ) ^ (-ε) →
        ∃ V ∈ spaces, (fun j => (x j : ℚ)) ∈ V

end External

/-- Replace each proper subspace in the source cover by the kernel of a
nonzero rational linear form. The arithmetic hypotheses are identical. -/
theorem schlickeweiSubspaceTheorem_of_source
    (source : External.SchlickeweiSource) : External.SchlickeweiSubspaceTheorem := by
  classical
  intro n hn primes hprimes arch padic ha hp C ε hC hε
  obtain ⟨spaces, hproper, hcover⟩ := source n hn primes hprimes arch padic ha hp C ε hC hε
  have hform (V : {V // V ∈ spaces}) :
      ∃ L : (Fin n → ℚ) →ₗ[ℚ] ℚ, L ≠ 0 ∧ ∀ z ∈ (V : Submodule ℚ (Fin n → ℚ)), L z = 0 := by
    have hne : (V : Submodule ℚ (Fin n → ℚ)).dualAnnihilator ≠ ⊥ :=
      fun h => hproper V V.property (Submodule.dualAnnihilator_eq_bot_iff.mp h)
    obtain ⟨L, hL, hnz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨L, hnz, (Submodule.mem_dualAnnihilator _).mp hL⟩
  choose L hL hzero using hform
  refine ⟨spaces.attach.image L, ?_, ?_⟩
  · intro l hl
    obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp hl
    exact hL V
  · intro x hprim hx
    obtain ⟨V, hV, hxV⟩ := hcover x hprim hx
    exact ⟨L ⟨V, hV⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _),
      hzero ⟨V, hV⟩ _ hxV⟩

end RationalSelfSimilarMeasures
