/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.GradedTorsor
import SGA.SGA1.ExposeXI.PicardComparison

/-!
# SGA 3, Exposé VIII, §4: torsors under a diagonalizable group

Over an affine base `Spec R`, an affine scheme with an action of `D(ι)` is an `R`-algebra
`A = ⨁ Aₘ` graded by `ι` (I.4.7.3). Here the group `ι` is written additively. The statements
4.1, 4.2 and 4.6 are about this graded algebra.

Being a torsor is stated as in SGA's proof: `A` is faithfully flat over `R`, and the map
`A ⊗ A → A ⊗ R[ι]` which corresponds to `(x, g) ↦ (x, x g)` is bijective.

Missing: the case of a base which is not affine; the equivalence of categories in 4.3.
-/

universe u

open AlgebraicGeometry CategoryTheory

namespace SGA.SGA3.ExposeVIII

section Affine

variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] [DecidableEq ι] [AddCommGroup ι]
  {𝒜 : ι → Submodule R A} [GradedAlgebra 𝒜]

/-- VIII.4.1, over an affine base: the spectrum of a graded algebra `A` is a torsor under `D(ι)` iff
the modules `Aₘ` are invertible and the products `Aₘ ⊗ Aₙ → Aₘ₊ₙ` are isomorphisms. -/
theorem torsor_iff : (Module.FaithfullyFlat R A ∧
      Function.Bijective (GradedTorsor.torsorMap 𝒜)) ↔
    (∀ m, Module.Invertible R (𝒜 m)) ∧
      ∀ m n, Function.Bijective (GradedTorsor.mulMap 𝒜 m n) :=
  GradedTorsor.isUnitGraded_iff_torsor.symm.trans GradedTorsor.isUnitGraded_iff

/-- VIII.4.2, over an affine base: for a torsor, `R → A₀` is an isomorphism. -/
noncomputable def equivZeroOfTorsor [Module.FaithfullyFlat R A]
    (h : Function.Bijective (GradedTorsor.torsorMap 𝒜)) : R ≃ₗ[R] 𝒜 0 :=
  (GradedTorsor.isUnitGraded_of_torsor h).equivZero

/-- VIII.4.6, over an affine base: the conditions a) and b) of VIII.4.1 are equivalent to
"`R → A₀` is bijective, and `1` is in `Aₘ A₋ₘ` for every `m`". (SGA says `Aₘ A₋ₘ = A₀`. This is the
same, since `Aₘ A₋ₘ` is an ideal of `A₀`. SGA adds that it is enough to check this for generators of
the group: `invertible_of_generators` in `FreeActions`.) -/
theorem isUnitGraded_iff : GradedTorsor.IsUnitGraded 𝒜 ↔
    (∀ m, Module.Invertible R (𝒜 m)) ∧
      ∀ m n, Function.Bijective (GradedTorsor.mulMap 𝒜 m n) :=
  GradedTorsor.isUnitGraded_iff

end Affine

/-- VIII.4.4: the group of classes of torsors under `𝔾_{m,S}` is isomorphic to `Pic(S)`. -/
noncomputable alias torsorClassesEquivPic := SGA.SGA1.ExposeXI.h1GmMulEquivPic

/-- VIII.4.5: every torsor under `𝔾_{m,S}` is locally trivial for the Zariski topology. -/
alias isLocallyTrivial_Gm := SGA.SGA1.ExposeXI.isLocallyTrivial_Gm

end SGA.SGA3.ExposeVIII
