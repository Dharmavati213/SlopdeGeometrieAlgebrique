/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InternalHomRestriction
import StacksFrontier.CategoryTheory.Abelian.RightDerivedPrecompose
import StacksFrontier.CategoryTheory.Sites.Cohomology.Localization.RestrictionPreservesInjectives
import StacksFrontier.CategoryTheory.Sites.Cohomology.Slice.QuasiIsomorphismLocality
import SGA.SGA4.ExposeV.LocalExt

/-!
# SGA 4 V 6.1 (1): `ℰxt` and restriction to an object of the site

`X` is a small ringed site with a sheaf of commutative rings, and `U` is an object of `X`. The site
`X/U` carries the restricted sheaf of rings.

* `restrictModule U`: the functor `M ↦ M|_U`.
* `sheafHomRestrictionIso`: `ℋom(M, N)|_U = ℋom(M|_U, N|_U)`, naturally in `N`.
* `localExtRestrictionIso`: `ℰxt^q(M, N)|_U = ℰxt^q(M|_U, N|_U)`, naturally in `N`.

SGA takes any object of the topos in place of `U`.
-/

universe w

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeV

variable {X : AlgebraicGeometry.RingedSite.{w, w, w}} (U : X.C)

/-- The ringed site `X/U`. -/
abbrev slicedSite (X : AlgebraicGeometry.RingedSite.{w, w, w}) (U : X.C) :
    AlgebraicGeometry.RingedSite.{w, w, w} where
  C := Over U
  J := X.J.over U
  O := X.O.over U

/-- The restriction of modules to `X/U`. -/
noncomputable abbrev restrictModule : SiteModules X ⥤ SiteModules (slicedSite X U) :=
  SheafOfModules.overFunctor.{w} (Stacks.SheafOfModules.Tensor.ringSheaf X.O) U

instance : (restrictModule U).Additive :=
  inferInstanceAs (SheafOfModules.overFunctor.{w}
    (Stacks.SheafOfModules.Tensor.ringSheaf X.O) U).Additive

instance : (restrictModule U).PreservesHomology :=
  Stacks.SheafOfModules.preservesHomology_overFunctor
    (R := Stacks.SheafOfModules.Tensor.ringSheaf X.O) U

instance : (restrictModule U).PreservesInjectiveObjects :=
  Stacks.Cohomology.Localization.preservesInjectiveObjects_overFunctor X.J
    (Stacks.SheafOfModules.Tensor.ringSheaf X.O) U

/-- `ℋom(M, N)|_U = ℋom(M|_U, N|_U)`, naturally in `N` (Stacks 0E8H). -/
noncomputable def sheafHomRestrictionIso (M : SiteModules X) :
    sheafHomFrom M ⋙ restrictModule U ≅
      restrictModule U ⋙ sheafHomFrom ((restrictModule U).obj M) :=
  NatIso.ofComponents (fun N ↦ (SheafOfModules.fullyFaithfulForget _).preimageIso
    (Stacks.SheafOfModules.InternalHom.internalHomOverIso X U M N)) fun {N N'} f ↦ by
    refine (SheafOfModules.fullyFaithfulForget _).map_injective ?_
    refine PresheafOfModules.hom_ext fun V ↦ ModuleCat.hom_ext (LinearMap.ext fun α ↦ ?_)
    rfl

instance (M : SiteModules X) : (sheafHomFrom ((restrictModule U).obj M)).Additive :=
  have : PreservesFiniteLimits (sheafHomFrom (X := slicedSite X U) ((restrictModule U).obj M)) :=
    ⟨fun _ _ _ ↦ (tensorHomAdjunction (X := slicedSite X U)
      ((restrictModule U).obj M)).rightAdjoint_preservesLimits.preservesLimitsOfShape⟩
  have : PreservesBinaryBiproducts
      (sheafHomFrom (X := slicedSite X U) ((restrictModule U).obj M)) :=
    preservesBinaryBiproducts_of_preservesBinaryProducts _
  Functor.additive_of_preservesBinaryBiproducts _

/-- V.6.1 (1): `ℰxt^q(M, N)|_U = ℰxt^q(M|_U, N|_U)`, naturally in `N`. -/
noncomputable def localExtRestrictionIso (M : SiteModules X) (q : ℕ) :
    localExt M q ⋙ restrictModule U ≅
      restrictModule U ⋙ localExt ((restrictModule U).obj M) q :=
  (Functor.rightDerivedCompIso (sheafHomFrom M) (restrictModule U) q).symm ≪≫
    Functor.rightDerivedIsoOfNatIso (sheafHomRestrictionIso U M) q ≪≫
    Functor.rightDerivedCompNatIsoOfPreservesInjectiveObjects (restrictModule U)
      (sheafHomFrom ((restrictModule U).obj M)) q

end SGA.SGA4.ExposeV
