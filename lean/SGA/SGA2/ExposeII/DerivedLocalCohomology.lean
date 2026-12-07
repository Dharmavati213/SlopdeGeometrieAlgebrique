/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.Properties.ExtendFiniteType.LocalCohomologyTildeSectionsWithSupport
import StacksFrontier.RingTheory.LocalCohomology.CechFormula.Basic

/-!
# SGA 2, Exposé II, 4 and 5, over any ring

`A` is a ring, `X = Spec(A)`, `I` is an ideal of `A` with finitely many generators, and `Y = V(I)`. The functors
`K ↦ RΓ_Y(X, K~)` and `K ↦ Rℋ_Y(K~)` are defined on the derived category `D(A)`. SGA takes one module `M`, in degree `0`.

* `derivedSectionsWithSupportTilde`: the functor `K ↦ RΓ_Y(X, K~)`, with values in `D(A)`;
* `nonempty_tildeDerivedSectionsWithSupportIso`: the formula (4.1) of II.4, `Rℋ_Y(K~) = RΓ_Y(X, K~)~`;
* `cechIsoDerivedSectionsWithSupport`: II.5, `C(f) ⊗ K = RΓ_Y(X, K~)`, where `C(f)` is the complex
  `A → ∏ A_{f_i} → ∏ A_{f_i f_j} → ⋯`. It is the limit of the Koszul complexes of SGA (not proved here).

Both are isomorphisms of functors on `D(A)`, so they are compatible with the long exact sequences.
-/

universe u

open CategoryTheory AlgebraicGeometry
open Stacks.Cohomology.SectionsWithSupport Stacks.Cohomology.SupportedComplexes
open Stacks.LocalCohomologyTilde Stacks.Perfect.SupportedQuasicoherent

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace SGA.SGA2.ExposeII

variable {A : CommRingCat.{u}} {I : Ideal A} (hI : I.FG)

variable (A I) in
/-- The functor `K ↦ RΓ_Y(X, K~)` from `D(A)` to `D(A)`, where `X = Spec(A)` and `Y = V(I)`. -/
def derivedSectionsWithSupportTilde :
    DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} A) :=
  (tildeSheafFunctor A).mapDerivedCategory ⋙
    canonicalDerivedSectionsWithSupport (Spec A).toRingedSpace (vanishingSet A I)
      (isClosed_vanishingSet A I) ⋙ (globalToBase A).mapDerivedCategory

/-- The functor `K ↦ RΓ_Y(X, K~)`, as the global sections of `Rℋ_Y(K~)`. -/
def derivedSupportedTildeIsoSections : derivedSupportedTilde hI ≅ derivedSectionsWithSupportTilde A I :=
  (localCohomologyDerivedSupportedTildeIso hI).symm ≪≫ localCohomologyIsoDerivedSectionsWithSupport hI

include hI in
/-- II.4, the formula (4.1): `Rℋ_Y(K~)` is the complex of sheaves associated with `RΓ_Y(X, K~)`, functorially in
`K ∈ D(A)`, for any ring `A`, if `Y = V(I)` and `I` has finitely many generators (so that the complement of `Y` is
quasi-compact).

Compared with SGA: SGA takes the cohomology in degree `i`, for a module `K = M`. Here `Rℋ_Y` is derived on the category of
modules (`derivedSupportedPushforward`); SGA derives it on abelian sheaves. -/
theorem nonempty_tildeDerivedSectionsWithSupportIso :
    Nonempty (derivedSectionsWithSupportTilde A I ⋙ (tildeSheafFunctor A).mapDerivedCategory ≅
      (tildeSheafFunctor A).mapDerivedCategory ⋙
        derivedSupportedPushforward (Spec A).toRingedSpace (vanishingSet A I) (isClosed_vanishingSet A I)) := by
  have := tildeAdj_counit_isIso A
  have e₁ : derivedSupportedTilde hI ⋙ derivedTilde A ≅ derivedTilde A ⋙ supportComonad hI :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (derivedTilde A)
      (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (supportComonad hI) (asIso (tildeAdj A).counit) ≪≫
        Functor.rightUnitor _)
  exact ⟨Functor.isoWhiskerRight (derivedSupportedTildeIsoSections hI).symm _ ≪≫
    Functor.isoWhiskerLeft (derivedSupportedTilde hI) (derivedTildeCompι A).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e₁ (derivedQCoh A).ι ≪≫
    Functor.associator _ _ _ ≪≫
    (Functor.associator (derivedTilde A) (derivedQCoh A).ι
      (derivedSupportedPushforward (Spec A).toRingedSpace (vanishingSet A I)
        (isClosed_vanishingSet A I))).symm ≪≫
    Functor.isoWhiskerRight (derivedTildeCompι A) _⟩

/-- II.5: for any ring `A` and elements `f_1, …, f_r` of `A`, with `Y = V(f_1, …, f_r)`, the cohomology of `K~` with
support in `Y` is computed by the complex `C(f) ⊗ K`, functorially in `K ∈ D(A)`. Here `C(f)` is the complex
`A → ∏ A_{f_i} → ∏ A_{f_i f_j} → ⋯`.

Compared with SGA: SGA takes the cohomology in degree `i`, for a module `K = M`; it writes `H^i((f), M)` for the direct
limit of the Koszul cohomology of `M` with respect to the powers of the `f_i`, which is the cohomology of `C(f) ⊗ M`. -/
def cechIsoDerivedSectionsWithSupport {r : ℕ} (f : Fin r → A) (hf : Ideal.span (Set.range f) = I) :
    (CochainComplex.DerivedTensor.canonicalDerivedTensorProductFunctor A).obj (Stacks.LocalCohomology.CechFormula.cechRegularObject.{u, u} f) ≅
      derivedSectionsWithSupportTilde A I :=
  (Stacks.LocalCohomology.CechFormula.localCohomologyCechIso A I hI f hf).symm ≪≫
    localCohomologyIsoDerivedSectionsWithSupport hI

end SGA.SGA2.ExposeII
