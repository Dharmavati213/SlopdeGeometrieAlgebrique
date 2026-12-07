/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.GradedTorsorFree

/-!
# SGA 3, Exposé VIII, 4.6, 4.7 and §5: free actions of diagonalizable groups

Over an affine base `Spec R`, an affine scheme `P` with an action of `D(ι)` is an `R`-algebra
`A = ⨁ Aₘ` graded by `ι` (I.4.7.3). Here `ι` is written additively. The statements are about this
graded algebra. "The action is free" is the statement that `D(ι)(T)` acts freely on `P(T)` for every
`R`-algebra `T` (`GradedTorsor.IsFreeAction`).

Missing: a base which is not affine; 5.6–5.8.
-/

universe w v u

namespace SGA.SGA3.ExposeVIII

variable {R : Type w} {A : Type u} {ι : Type v} [CommRing R] [CommRing A] [Algebra R A]
  [DecidableEq ι] [AddCommGroup ι] {𝒜 : ι → Submodule R A} [GradedAlgebra 𝒜]

/-- VIII.4.6, over an affine base: if `R → A₀` is bijective and `1 ∈ Aₘ A₋ₘ` for `m` in a system of
generators of `ι`, then the modules `Aₘ` are invertible and the products `Aₘ ⊗ Aₙ → Aₘ₊ₙ` are
isomorphisms. -/
theorem invertible_of_generators {s : Set ι} (hs : AddSubgroup.closure s = ⊤)
    (h₁ : Function.Injective (algebraMap R A))
    (h₂ : ∀ z ∈ 𝒜 0, ∃ r : R, algebraMap R A r = z)
    (h₃ : ∀ m ∈ s, (1 : A) ∈ 𝒜 m * 𝒜 (-m)) :
    (∀ m, Module.Invertible R (𝒜 m)) ∧
      ∀ m n, Function.Bijective (GradedTorsor.mulMap 𝒜 m n) :=
  GradedTorsor.isUnitGraded_iff.mp (GradedTorsor.isUnitGraded_of_closure 𝒜 hs h₁ h₂ h₃)

/-- VIII.4.7: let `A` be a `ℤ`-graded ring with `1 ∈ A₁ A₋₁` (SGA: `A₁ A₋₁ = A₀`; this is the same,
since `A₁ A₋₁` is an ideal of `A₀`). Then the modules `Aₙ` are invertible over `A₀`, and the
products `Aₙ ⊗ Aₙ' → Aₙ₊ₙ'` over `A₀` are isomorphisms. -/
theorem invertible_of_int {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
    (h : (1 : A) ∈ 𝒜 1 * 𝒜 (-1)) :
    (∀ n, Module.Invertible (SetLike.GradeZero.subalgebra 𝒜) (GradedTorsor.zeroGrading 𝒜 n)) ∧
      ∀ n n', Function.Bijective (GradedTorsor.mulMap (GradedTorsor.zeroGrading 𝒜) n n') :=
  GradedTorsor.invertible_and_bijective_mulMap_of_int h

/-- VIII.5.1, over an affine base: if `D(ι)` acts freely on the spectrum `P` of `A`, then `P` is a
torsor under `D(ι)` over the spectrum of `A₀`: `A` is faithfully flat over `A₀`, and
`P × D(ι) ⟶ P × P` is an isomorphism, the second product being over the spectrum of `A₀`. -/
theorem torsor_of_isFreeAction (h : GradedTorsor.IsFreeAction 𝒜) :
    Module.FaithfullyFlat (SetLike.GradeZero.subalgebra 𝒜) A ∧
      Function.Bijective (GradedTorsor.torsorMap (GradedTorsor.zeroGrading 𝒜)) :=
  ⟨h.faithfullyFlat, h.bijective_torsorMap_zeroGrading⟩

/-- VIII.5.1, formula (x): the action of `D(ι)` is free iff `1 ∈ Aₘ A₋ₘ` for every `m`. -/
theorem isFreeAction_iff : GradedTorsor.IsFreeAction 𝒜 ↔ ∀ m, (1 : A) ∈ 𝒜 m * 𝒜 (-m) :=
  GradedTorsor.isFreeAction_iff

/-- VIII.5.5, over an affine base: if `D(ι)` acts freely on `P`, then `P × D(ι) ⟶ P × P` is a closed
immersion. -/
theorem surjective_torsorMap (h : GradedTorsor.IsFreeAction 𝒜) :
    Function.Surjective (GradedTorsor.torsorMap 𝒜) :=
  h.surjective_torsorMap

end SGA.SGA3.ExposeVIII
