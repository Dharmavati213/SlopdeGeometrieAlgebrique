/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.AbelianSheaves
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleCoefficientLift
import StacksFrontier.CategoryTheory.Abelian.RightDerivedPostcompose

/-!
# The coefficient universe of abelian étale sheaves

Let `X : Scheme.{u}`. SGA 4 works with abelian sheaves with values in a universe `𝒰`; here they are
the sheaves `Sheaf X.smallEtaleTopology AddCommGrpCat.{u}`. The abelian étale theory of this
repository (and of the Stacks Project library) is stated for sheaves with values in
`AddCommGrpCat.{u + 1}` (`SGA.Foundations.Etale.AbelianSheaves`). Lifting the universe of the
values,

`Scheme.etaleSheafAbULift X : Sheaf X.smallEtaleTopology AddCommGrpCat.{u} ⥤
  Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}`,

is fully faithful and exact and preserves injective objects. This file shows that it commutes
with the operations of the theory, so that a statement at `AddCommGrpCat.{u + 1}` specialises
to the corresponding statement for SGA's sheaves:

* cohomology: `AlgebraicGeometry.smallEtaleSheafHUliftAddEquiv` (Stacks library),
  `H^q(X, F) ≃+ H^q(X, ULift F)`;
* direct image, on the nose: `Scheme.etalePushforwardAbULiftIso`;
* higher direct images: `Scheme.etaleHigherDirectImageULiftIso`,
  `R^q f_* (ULift F) ≅ ULift (R^q f_* F)`, which is new.

For sheaves of sets the corresponding comparison (`Type u` against `Type (u + 1)`, with inverse
images and base change maps) is `SGA.Foundations.Etale.UniverseLift`.

## Main definitions

* `Scheme.etaleSheafAbULift`: the universe lift of abelian étale sheaves.
* `Scheme.etalePushforwardAbSmall`: the direct image of `AddCommGrpCat.{u}`-valued sheaves.

## References

* [SGA 4, Exposé I, appendix (universes)].
* [Stacks Project, Tag 03P2] (the comparison of the two coefficient universes in cohomology).
-/

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}}

section

variable (X)

/-- Sheafification of `AddCommGrpCat.{u}`-valued presheaves on the small étale site. -/
instance hasSheafify_smallEtaleTopology_addCommGrpCat :
    HasSheafify X.smallEtaleTopology AddCommGrpCat.{u} :=
  etaleSheaves_hasSheafify_of_univLE.{u, u} X

/-- Lifting the universe of the values of abelian sheaves is compatible with sheafification on the
small étale site. -/
instance preservesSheafification_uliftFunctor_smallEtaleTopology :
    X.smallEtaleTopology.PreservesSheafification AddCommGrpCat.uliftFunctor.{u + 1, u} :=
  (etaleUlift_properties.{u, u, u + 1} X).1

/-- The universe lift `F ↦ F ⋙ ULift` from `AddCommGrpCat.{u}`-valued to
`AddCommGrpCat.{u + 1}`-valued abelian sheaves on the small étale site of `X`. -/
noncomputable abbrev etaleSheafAbULift :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u} ⥤
      Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  sheafCompose X.smallEtaleTopology AddCommGrpCat.uliftFunctor.{u + 1, u}

instance : PreservesFiniteLimits (etaleSheafAbULift X) :=
  Stacks.Cohomology.CoefficientLift.uliftSheafCompose_preservesFiniteLimits.{u, u + 1}
    X.smallEtaleTopology

instance : PreservesFiniteColimits (etaleSheafAbULift X) :=
  Stacks.Cohomology.CoefficientLift.uliftSheafCompose_preservesFiniteColimits.{u, u + 1}
    X.smallEtaleTopology

instance : (etaleSheafAbULift X).Additive where
  map_add := by intros; rfl

instance : (etaleSheafAbULift X).PreservesHomology where

instance : (etaleSheafAbULift X).PreservesInjectiveObjects :=
  (etaleUlift_properties.{u, u, u + 1} X).2

end

/-! ### Direct images -/

section DirectImage

variable (f : X ⟶ Y)

/-- The direct image `f_*` of `AddCommGrpCat.{u}`-valued abelian sheaves on the small étale
sites. -/
noncomputable abbrev etalePushforwardAbSmall :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u} ⥤ Sheaf Y.smallEtaleTopology AddCommGrpCat.{u} :=
  (Stacks.EtaleCohomology.smallEtaleBaseChange f).sheafPushforwardContinuous AddCommGrpCat.{u}
    Y.smallEtaleTopology X.smallEtaleTopology

instance (priority := high) : (etalePushforwardAbSmall f).Additive where
  map_add := by intros; rfl

/-- Lifting the universe of the values commutes with direct images, on the nose: both are
precomposition with base change of the small étale sites. -/
noncomputable def etalePushforwardAbULiftIso :
    etaleSheafAbULift X ⋙ etalePushforwardAb f ≅ etalePushforwardAbSmall f ⋙ etaleSheafAbULift Y :=
  Iso.refl _

/-- **Higher direct images commute with lifting the universe of the values.** For an abelian
sheaf `F` with values in `AddCommGrpCat.{u}`, `R^q f_* (ULift F) ≅ ULift (R^q f_* F)`.

The universe lift is exact, so it passes through `R^q f_*` from the outside; it preserves
injective objects, so the right derived functors of `ULift ∘ f_* = f_* ∘ ULift` are computed on
the lift of an injective resolution. -/
noncomputable def etaleHigherDirectImageULiftIso (q : ℕ)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleHigherDirectImage f q).obj ((etaleSheafAbULift X).obj F) ≅
      (etaleSheafAbULift Y).obj (((etalePushforwardAbSmall f).rightDerived q).obj F) :=
  (Functor.rightDerivedCompIsoOfPreservesInjectiveObjects (etaleSheafAbULift X)
      (etalePushforwardAb f) F q).symm ≪≫
    (Functor.rightDerivedIsoOfNatIso (etalePushforwardAbULiftIso f) q).app F ≪≫
    (Functor.rightDerivedCompIso (etalePushforwardAbSmall f) (etaleSheafAbULift Y) q).app F

/-- `R^q f_*` of an `AddCommGrpCat.{u}`-valued sheaf vanishes if and only if `R^q f_*` of its
universe lift does. -/
lemma isZero_etaleHigherDirectImage_ulift_iff (q : ℕ)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    IsZero ((etaleHigherDirectImage f q).obj ((etaleSheafAbULift X).obj F)) ↔
      IsZero (((etalePushforwardAbSmall f).rightDerived q).obj F) := by
  rw [(etaleHigherDirectImageULiftIso f q F).isZero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ (etaleSheafAbULift Y).map_isZero h⟩
  rw [IsZero.iff_id_eq_zero] at h ⊢
  apply (etaleSheafAbULift Y).map_injective
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero, h]

end DirectImage

end AlgebraicGeometry.Scheme
