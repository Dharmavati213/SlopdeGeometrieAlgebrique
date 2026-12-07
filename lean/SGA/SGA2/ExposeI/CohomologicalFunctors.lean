/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeI.LocallyClosedExcision
import SGA.SGA2.ExposeI.LocallyClosedSupportInternalHom
import SGA.SGA2.ExposeI.OpenDerivedSupportedSheaves
import StacksFrontier.CategoryTheory.Abelian.DeltaFunctor.Precomp
import StacksFrontier.CategoryTheory.Sites.GlobalSections.ModuleCohomologyComparison
import StacksFrontier.Homology.DerivedIndexing.Basic

/-!
# SGA 2, Exposé I, §2: isomorphisms of cohomological functors

SGA says in 2.2, 2.3, 2.3 bis and 2.5 that certain families of functors are isomorphic as cohomological functors. So
the isomorphisms must commute with the connecting maps of short exact sequences. This file proves it. A
cohomological functor is a `DeltaFunctor` of Stacks.

* `derivedDeltaFunctor F`: the derived functors of `F`, with their connecting maps;
* `excisionDeltaIso`: 2.2; `openSupportDeltaIso`: (20); `supportExtDeltaIso`: (21);
  `supportSheafExtDeltaIso`: (21 bis); `openSupportSheafDeltaIso`: (22).

In degree `0` these are the isomorphisms of the files `LocallyClosedExcision`, `LocallyClosedCohomology`,
`LocallyClosedSupportInternalHom` and `OpenDerivedSupportedSheaves`. Such an isomorphism is unique.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace TopCat Topology Abelian
open CategoryTheory.Functor

set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA2.ExposeI

section General

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [EnoughInjectives A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B]
  {A' : Type u₃} [Category.{v₃} A'] [Abelian A'] [EnoughInjectives A']

/-- The derived functors of `F`, with the connecting maps of short exact sequences. -/
def derivedDeltaFunctor (F : A ⥤ B) [F.Additive] : DeltaFunctor A B :=
  letI := HasDerivedCategory.standard A
  letI := HasDerivedCategory.standard B
  Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives F

/-- The functors are the derived functors. -/
theorem derivedDeltaFunctor_functor (F : A ⥤ B) [F.Additive] (n : ℕ) :
    (derivedDeltaFunctor F).functor n = F.rightDerived n :=
  rfl

instance isUniversal_derivedDeltaFunctor (F : A ⥤ B) [F.Additive] :
    (derivedDeltaFunctor F).IsUniversal :=
  DeltaFunctor.isUniversal_of_isZero_injective _ fun n I _ =>
    (derivedDeltaFunctor_functor F (n + 1)).symm ▸ F.isZero_rightDerived_obj_injective_succ n I

/-- The derived functors of `F` after an exact functor that preserves injective objects are again
universal. -/
instance isUniversal_precomp_derivedDeltaFunctor (F : A ⥤ B) [F.Additive] (G : A' ⥤ A) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] [G.PreservesInjectiveObjects] :
    ((derivedDeltaFunctor F).precomp G).IsUniversal :=
  DeltaFunctor.isUniversal_of_isZero_injective _ fun n I _ =>
    F.isZero_rightDerived_obj_injective_succ n (G.obj I)

/-- Isomorphic functors have isomorphic derived functors, connecting maps included. -/
def derivedDeltaFunctorIso {F F' : A ⥤ B} [F.Additive] [F'.Additive] (e : F ≅ F') :
    derivedDeltaFunctor F ≅ derivedDeltaFunctor F' :=
  DeltaFunctor.IsUniversal.isoOfIso (rightDerivedFunctorIso e 0)

/-- The derived functors of `G ⋙ F` are those of `F` after `G`, connecting maps included, if `G` is exact and
preserves injective objects. -/
def derivedDeltaFunctorPrecompIso (F : A ⥤ B) [F.Additive] (G : A' ⥤ A) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] [G.PreservesInjectiveObjects] :
    haveI : G.PreservesHomology := inferInstance
    derivedDeltaFunctor (G ⋙ F) ≅ (derivedDeltaFunctor F).precomp G :=
  haveI : G.PreservesHomology := inferInstance
  DeltaFunctor.IsUniversal.isoOfIso (rightDerivedPrecomposeIso G F 0)

end General

variable {X : TopCat.{u}}

instance preservesFiniteLimits_iShriek_open (V : Opens X) : PreservesFiniteLimits (iShriek_open V) :=
  haveI := (openExtensionByZeroAdjunction V).isRightAdjoint
  inferInstance

/-- I.2.2: excision, as an isomorphism of cohomological functors. The open set `V` contains the locally closed
set `Z`; on the right is `F ↦ H^n_Z(V, F|V)`. -/
def excisionDeltaIso (W : LocallyClosedIn X) (V : Opens X) (hV : W.asSet ⊆ V) :
    derivedDeltaFunctor (gammaLocallyClosedFunctor W) ≅
      (derivedDeltaFunctor (gammaLocallyClosedFunctor (W.trace V))).precomp (iShriek_open V) :=
  derivedDeltaFunctorIso (gammaExcisionIso W V hV) ≪≫
    derivedDeltaFunctorPrecompIso (gammaLocallyClosedFunctor (W.trace V)) (iShriek_open V)

/-- I.2.3, (20): if `Z` is open, then `H^n_Z(X, F) = H^n(Z, F|Z)`, as cohomological functors. Here `H^n(Z, -)` is
written as the derived functor of the sections over `Z`. -/
def openSupportDeltaIso (U : Opens X) :
    derivedDeltaFunctor (gammaLocallyClosedFunctor (LocallyClosedIn.ofOpen U)) ≅
      (derivedDeltaFunctor (gammaZSectionsFunctor (X := (Opens.toTopCat X).obj U) ⊤ ⊤)).precomp
        (iShriek_open U) :=
  derivedDeltaFunctorPrecompIso (gammaZSectionsFunctor (X := (Opens.toTopCat X).obj U) ⊤ ⊤)
    (iShriek_open U)

/-- The groups `Ext^n(ℤ_{Z,X}, F)`, with their connecting maps. -/
abbrev supportExtDeltaFunctor (W : LocallyClosedIn X) :
    DeltaFunctor (Sheaf AddCommGrpCat.{u} X) AddCommGrpCat.{u} :=
  ModuleSheafCohomology.extDeltaFunctor (𝟭 _) (zZX_locallyClosed W)

instance isUniversal_supportExtDeltaFunctor (W : LocallyClosedIn X) :
    (supportExtDeltaFunctor W).IsUniversal :=
  DeltaFunctor.isUniversal_of_isZero_injective _ fun n I _ =>
    AddCommGrpCat.isZero_iff_subsingleton.mpr
      (Ext.subsingleton_of_injective (zZX_locallyClosed W) I n)

/-- I.2.3 bis, (21): `H^n_Z(X, F) = Ext^n(ℤ_{Z,X}, F)`, as cohomological functors. -/
def supportExtDeltaIso (W : LocallyClosedIn X) :
    derivedDeltaFunctor (gammaLocallyClosedFunctor W) ≅ supportExtDeltaFunctor W :=
  DeltaFunctor.IsUniversal.isoOfIso (derivedGammaLocallyClosedIsoExt W 0 ≪≫ (Functor.leftUnitor _).symm)

/-- I.2.3 bis, (21 bis): `ℋ^n_Z(F) = ℰxt^n(ℤ_{Z,X}, F)`, as cohomological functors. Here `ℰxt^n(G, -)` is the
derived functor of `ℋom(G, -)`. -/
def supportSheafExtDeltaIso (W : LocallyClosedIn X) :
    letI : (abelianSheafHomFunctor (Opens.grothendieckTopology X) (zZX_locallyClosed W)).Additive :=
      abelianSheafHomFunctor_additive _ _
    derivedDeltaFunctor (underlineGammaLocallyClosedFunctor W) ≅
      derivedDeltaFunctor
        (abelianSheafHomFunctor (Opens.grothendieckTopology X) (zZX_locallyClosed W)) :=
  letI : (abelianSheafHomFunctor (Opens.grothendieckTopology X) (zZX_locallyClosed W)).Additive :=
    abelianSheafHomFunctor_additive _ _
  derivedDeltaFunctorIso (locallyClosedSupportInternalHomFunctorIso W).symm

/-- I.2.5, (22): if `Z` is open, with inclusion `i`, then `ℋ^n_Z(F) = Rⁿi_*(i^*F)`, as cohomological functors. -/
def openSupportSheafDeltaIso (U : Opens X) :
    derivedDeltaFunctor (underlineGammaLocallyClosedFunctor (LocallyClosedIn.ofOpen U)) ≅
      (derivedDeltaFunctor (Sheaf.pushforward AddCommGrpCat.{u} U.inclusion')).precomp (iShriek_open U) :=
  derivedDeltaFunctorIso (underlineGammaLocallyClosedOfOpenIso U) ≪≫
    derivedDeltaFunctorPrecompIso (Sheaf.pushforward AddCommGrpCat.{u} U.inclusion') (iShriek_open U)

/-- The isomorphisms above are determined by their part in degree `0`. -/
theorem derivedDeltaFunctor_iso_unique (W : LocallyClosedIn X)
    {D : DeltaFunctor (Sheaf AddCommGrpCat.{u} X) AddCommGrpCat.{u}}
    (e e' : derivedDeltaFunctor (gammaLocallyClosedFunctor W) ≅ D) (h : e.hom.app 0 = e'.hom.app 0) :
    e = e' :=
  DeltaFunctor.IsUniversal.iso_ext h

end SGA.SGA2.ExposeI
