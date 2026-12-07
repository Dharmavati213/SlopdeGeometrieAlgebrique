/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.RestrictionComposition
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleAbelianDerivedFunctors
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedEtale
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionSheavesCurves.FinitePointsCohomology
import StacksFrontier.CategoryTheory.Sites.GlobalSections.DerivedGlobalSectionsCohomology
import StacksFrontier.CategoryTheory.Sites.Cohomology.UnboundedDerivedFunctor.SingleObject
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleDerivedGlobalSectionsExistence
import StacksFrontier.Homology.DerivedIndexing.Basic

/-!
# Abelian sheaves on the small étale site

This file fixes the vocabulary in which the abelian étale cohomology of SGA 4 (Exposés V–XIX)
is stated in this repository. It is the vocabulary of the Stacks Project library on mathlib's
small étale site `X.smallEtaleTopology`, in which proper base change (Stacks 095T), smooth base
change (0EYU), Artin vanishing (0F0V, 0F0X) and the other main theorems are proved. For a scheme
`X : Scheme.{u}` the site `X.Etale` has objects in `Type (u + 1)` and morphisms in `Type u`;
abelian sheaves take values in `AddCommGrpCat.{u + 1}`, the universe in which stalks at
geometric points exist. The sheaves of SGA (values in a universe `𝒰`) are those with values in
`AddCommGrpCat.{u}`, which embed fully faithfully by lifting the universe, without changing
cohomology (`SGA.Foundations.Etale.CoefficientUniverse`).

| SGA 4 | here |
| --- | --- |
| `F` abelian sheaf on `X_ét` | `F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}` |
| `H^q(X, F)` | `Sheaf.H F q` (`Ext^q(ℤ, F)`) |
| `H^0(X, F) = Γ(X, F)` | `Scheme.etaleSheafHZeroAddEquiv` |
| `H^q = R^q Γ` (V 2.1.1) | `Scheme.etaleSheafHIsoRightDerivedΓ` |
| `H^q(X, F) = H^q(RΓ(X, F))` | `Scheme.homologyDerivedGlobalSectionsSingleIso` |
| `f_*`, `f^*` | `Scheme.etalePushforwardAb f`, `Scheme.etalePullbackAb f` |
| `f^* ⊣ f_*` | `Scheme.etaleAdjunctionAb f` |
| `R^q f_*` | `Scheme.etaleHigherDirectImage f q` |
| `R^q f_*` as `H^q` of `Rf_* : D⁺ ⥤ D⁺` | `Scheme.etaleHigherDirectImageIsoRightDerivedPlus` |
| `F_ξ`, `ξ` a geometric point | `Scheme.etaleStalkAb ξ`, `ξ : GeometricPoint X` |
| `H^q(Y, f_* F) = H^q(X, F)`, `f` integral | `Scheme.etaleSheafHPushforwardAbAddEquiv` |
| `H^q(X, F)` for `F` on the bounded site of Stacks 021B | `SGA.Foundations.Etale.BoundedSite` |
| `cd_ℓ X` (X 1) | `Scheme.etaleCohomologicalDimensionAt ℓ X` (`…Etale.CohomologicalDimension`) |
| `Rf_!` (XVII 5.1) | `Scheme.Hom.etaleDerivedLowerShriek f Λ` (`…Etale.CompactSupport`) |

`Scheme.etalePushforwardAb` and `Scheme.etalePullbackAb` are Stacks'
`Stacks.EtaleCohomology.etaleAbelianDirectImage` and `etaleAbelianInverseImage` with the
coefficient universe fixed to `u + 1`; the Stacks declarations are indexed by `max (u + 1) v`,
and instance search and unification cannot solve `max (u + 1) ?v = u + 1` on their own. For the
same reason this file registers the instances `IsGrothendieckAbelian.{u + 1}` and
`HasExt.{u + 1}` for `Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}` (and the same at
`AddCommGrpCat.{u}`) with high priority, so that `Sheaf.H F q` elaborates without local
instances; writing `Sheaf.H.{u + 1} F q` is still the safe spelling. Stacks also writes inverse
image as `Stacks.EtaleCohomology.smallEtalePullbackAb` (mathlib's `Functor.sheafPullback`) and
direct image as `Stacks.EtaleCohomology.smallEtalePushforwardAb`; the comparisons are
`Scheme.etalePullbackAbIsoSmallEtalePullbackAb` and `Scheme.smallEtalePushforwardAb_eq`.

The derived category of `X_ét` is Stacks' `Stacks.EtaleCohomology.smallEtaleDerivedCategory X`,
with `HasDerivedCategory.standard` as a local instance (as in Stacks); total derived direct
image is `Stacks.EtaleCohomology.etaleAbelianDerivedDirectImage`. Sheaves of `Λ`-modules are
`Stacks.EtaleCohomology.EtaleModules Λ X`. Sheaves of sets keep the repository's `Type u`
setting of `SGA.Foundations.Etale.Functoriality`.

## References

* [SGA 4, Exposé V §1–2, Exposé VII §1], [Stacks Project, Tags 03P1, 03PV, 03Q5].
-/

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme

variable {X Y Z : Scheme.{u}}

/-! ### Instances

The Stacks library registers `IsGrothendieckAbelian` and `HasExt` for abelian étale sheaves with
values in `AddCommGrpCat.{max (u + 1) v}`. When instance search meets such an instance while
looking for one at `AddCommGrpCat.{u + 1}` or `AddCommGrpCat.{u}`, it fails on the universe
constraint `u + 1 = max (u + 1) ?v` instead of backtracking. The instances below, at the two
universes used in this repository, are registered with high priority so that they are found
first. -/

/-- Abelian sheaves on the small étale site of `X : Scheme.{u}` with values in
`AddCommGrpCat.{u + 1}` form a Grothendieck abelian category relative to `u + 1`. -/
instance (priority := high) isGrothendieckAbelian_sheaf_smallEtaleTopology_succ
    (X : Scheme.{u}) :
    IsGrothendieckAbelian.{u + 1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
  Stacks.EtaleCohomology.isGrothendieckAbelian_sheaf_smallEtale_objectUniverse X

/-- The `Ext` groups of abelian sheaves on the small étale site of `X : Scheme.{u}` with values in
`AddCommGrpCat.{u + 1}` live in `Type (u + 1)`. -/
instance (priority := high) hasExt_sheaf_smallEtaleTopology_succ (X : Scheme.{u}) :
    HasExt.{u + 1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
  IsGrothendieckAbelian.hasExt _

/-- Abelian sheaves on the small étale site of `X : Scheme.{u}` with values in
`AddCommGrpCat.{u}` form a Grothendieck abelian category relative to `u` (mathlib's instance,
registered again with high priority). -/
instance (priority := high) isGrothendieckAbelian_sheaf_smallEtaleTopology_addCommGrpCat
    (X : Scheme.{u}) :
    IsGrothendieckAbelian.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology X AddCommGrpCat.{u}

/-- Abelian sheaves on the small étale site with values in `AddCommGrpCat.{u}` have enough
injectives. -/
instance (priority := high) enoughInjectives_sheaf_smallEtaleTopology_addCommGrpCat
    (X : Scheme.{u}) :
    EnoughInjectives (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  IsGrothendieckAbelian.enoughInjectives

/-! ### Direct and inverse image -/

section Functoriality

variable (f : X ⟶ Y)

/-- The direct image `f_*` of abelian sheaves on the small étale sites: `(f_* F)(V) = F(X ×_Y V)`.
This is `Stacks.EtaleCohomology.etaleAbelianDirectImage` at coefficients
`AddCommGrpCat.{u + 1}`. -/
noncomputable abbrev etalePushforwardAb :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1} ⥤
      Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  Stacks.EtaleCohomology.etaleAbelianDirectImage.{u, 0} f

/-- The inverse image `f^*` of abelian sheaves on the small étale sites (left Kan extension along
base change, then sheafification). This is `Stacks.EtaleCohomology.etaleAbelianInverseImage` at
coefficients `AddCommGrpCat.{u + 1}`; it is exact. -/
noncomputable abbrev etalePullbackAb :
    Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1} ⥤
      Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  Stacks.EtaleCohomology.etaleAbelianInverseImage.{u, 0} f

/-- The adjunction `f^* ⊣ f_*` for abelian sheaves on the small étale sites. -/
noncomputable def etaleAdjunctionAb : etalePullbackAb f ⊣ etalePushforwardAb f :=
  Stacks.EtaleCohomology.etaleAbelianInverseImageDirectImageAdj.{u, 0} f

lemma etalePushforwardAb_obj_obj (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (V : Y.Etale) :
    ((etalePushforwardAb f).obj F).obj.obj (op V) =
      F.obj.obj (op ((Stacks.EtaleCohomology.smallEtaleBaseChange f).obj V)) :=
  rfl

instance : (etalePullbackAb f).IsLeftAdjoint := (etaleAdjunctionAb f).isLeftAdjoint

instance : (etalePushforwardAb f).IsRightAdjoint := (etaleAdjunctionAb f).isRightAdjoint

instance : PreservesFiniteLimits (etalePullbackAb f) :=
  Stacks.EtaleCohomology.etaleAbelianInverseImage_preservesFiniteLimits.{u, 0} f

/-- Stacks' second spelling of the direct image, `Stacks.EtaleCohomology.smallEtalePushforwardAb`,
is the same functor. -/
lemma smallEtalePushforwardAb_eq :
    Stacks.EtaleCohomology.smallEtalePushforwardAb f = etalePushforwardAb f :=
  rfl

/-- Stacks' second spelling of the inverse image, `Stacks.EtaleCohomology.smallEtalePullbackAb`
(mathlib's `Functor.sheafPullback`), is isomorphic to `Scheme.etalePullbackAb`: both are left
adjoint to the direct image. -/
noncomputable def etalePullbackAbIsoSmallEtalePullbackAb :
    etalePullbackAb f ≅ Stacks.EtaleCohomology.smallEtalePullbackAb f :=
  (etaleAdjunctionAb f).leftAdjointUniq (Stacks.EtaleCohomology.smallEtaleAdjunctionAb f)

/-- Direct images compose: `f_* ⋙ g_* ≅ (f ≫ g)_*`. -/
noncomputable def etalePushforwardAbComp (g : Y ⟶ Z) :
    etalePushforwardAb f ⋙ etalePushforwardAb g ≅ etalePushforwardAb (f ≫ g) :=
  Stacks.EtaleCohomology.etaleAbelianDirectImageCompIso.{u, 0} f g

/-- Inverse images compose: `(f ≫ g)^* ≅ g^* ⋙ f^*`, as left adjoints of the composite of the
direct images. -/
noncomputable def etalePullbackAbComp (g : Y ⟶ Z) :
    etalePullbackAb (f ≫ g) ≅ etalePullbackAb g ⋙ etalePullbackAb f :=
  (etaleAdjunctionAb (f ≫ g)).leftAdjointUniq
    (((etaleAdjunctionAb g).comp (etaleAdjunctionAb f)).ofNatIsoRight
      (etalePushforwardAbComp f g))

end Functoriality

/-! ### Cohomology -/

section Cohomology

variable (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})

/-- `H^0(X, F) = Γ(X, F)`, the sections of `F` over the final object `X` of `X_ét`
(SGA 4 V 2.1). -/
noncomputable def etaleSheafHZeroAddEquiv : Sheaf.H F 0 ≃+ F.obj.obj (op (⊤_ X.Etale)) :=
  Sheaf.H.equiv₀ F terminalIsTerminal

variable (X) in
/-- The cohomology functors `H^q(X, -) = Ext^q(ℤ, -)` of the small étale site are the right
derived functors of global sections `Γ(X, -)` (SGA 4 V 2.1.1). -/
noncomputable def etaleSheafHIsoRightDerivedΓ (q : ℕ) :
    Sheaf.functorH X.smallEtaleTopology q ≅
      (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u + 1}).rightDerived q :=
  (Stacks.Cohomology.GlobalSections.rightDerivedΓIsoFunctorH.{0} X.smallEtaleTopology q).symm

attribute [local instance] HasDerivedCategory.standard in
/-- `H^q(X, F)` is the `q`-th cohomology of the (unbounded) derived global sections `RΓ(X, F)` of
`F` placed in degree `0`, Stacks' `Stacks.EtaleCohomology.smallEtaleDerivedGlobalSections`. -/
noncomputable def homologyDerivedGlobalSectionsSingleIso (q : ℕ) :
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} (q : ℤ)).obj
        ((Stacks.EtaleCohomology.smallEtaleDerivedGlobalSections X).obj
          ((DerivedCategory.singleFunctor _ 0).obj F)) ≅
      AddCommGrpCat.of (Sheaf.H.{u + 1} F q) :=
  Stacks.DerivedFunctor.homologyTotalRightDerivedSingleIso
      (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u + 1})
      (Stacks.EtaleCohomology.smallEtaleDerivedGlobalSections X)
      (Stacks.EtaleCohomology.smallEtaleDerivedGlobalSectionsUnit X)
      (fun K ↦ by
        obtain ⟨I, f, hI, hf⟩ := Stacks.DerivedFunctor.exists_quasiIso_isKInjective K
        exact ⟨I, f, hI, hf⟩) F q ≪≫
    (etaleSheafHIsoRightDerivedΓ X q).symm.app F

/-- `H^q(X, F)` vanishes if and only if `(R^q Γ)(F)` does. -/
lemma subsingleton_sheafH_iff_isZero_rightDerivedΓ (q : ℕ) :
    Subsingleton (Sheaf.H F q) ↔
      IsZero (((Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u + 1}).rightDerived q).obj F) :=
  Stacks.Cohomology.GlobalSections.subsingleton_sheafH_iff_isZero_rightDerivedΓ.{0}
    X.smallEtaleTopology F q

/-- Global sections of a direct image: `H^0(Y, f_* F) = H^0(X, F)`, for every morphism `f`. -/
noncomputable def etaleSheafHZeroPushforwardAbAddEquiv (f : X ⟶ Y) :
    Sheaf.H ((etalePushforwardAb f).obj F) 0 ≃+ Sheaf.H F 0 :=
  (Sheaf.H.equiv₀ _ terminalIsTerminal).trans (Sheaf.H.equiv₀ F
    (Stacks.EtaleCohomology.isTerminalSmallEtaleBaseChangeObj f terminalIsTerminal)).symm

/-- For `f` integral (for instance finite, or a closed immersion), `H^q(Y, f_* F) = H^q(X, F)` in
every degree, because `f_*` is exact and preserves injectives (Stacks 03QP, 03YU;
SGA 4 VIII 5.6). -/
noncomputable def etaleSheafHPushforwardAbAddEquiv (f : X ⟶ Y) [IsIntegralHom f] (q : ℕ) :
    Sheaf.H ((etalePushforwardAb f).obj F) q ≃+ Sheaf.H F q :=
  (Stacks.EtaleCohomology.sheafHEtaleAbelianDirectImageAddEquiv.{u, 0, u + 1} f F q).symm

end Cohomology

/-! ### Higher direct images -/

section HigherDirectImage

variable (f : X ⟶ Y)

/-- The higher direct images `R^q f_*` of abelian sheaves on the small étale sites: the right
derived functors of `f_*`. -/
noncomputable abbrev etaleHigherDirectImage (q : ℕ) :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1} ⥤
      Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  (etalePushforwardAb f).rightDerived q

/-- `R^0 f_* = f_*`: direct image is left exact. -/
noncomputable def etaleHigherDirectImageZeroIso :
    etaleHigherDirectImage f 0 ≅ etalePushforwardAb f :=
  (etalePushforwardAb f).rightDerivedZeroIsoSelf

attribute [local instance] HasDerivedCategory.standard in
/-- `R^q f_*` is the `q`-th cohomology sheaf of the derived direct image `Rf_*` on the bounded
below derived category, applied to `F` placed in degree `0`. This is the form in which the Stacks
library states most results about higher direct images. -/
noncomputable def etaleHigherDirectImageIsoRightDerivedPlus (q : ℕ) :
    etaleHigherDirectImage f q ≅ (etalePushforwardAb f).rightDerivedPlus (q : ℤ) :=
  Stacks.DerivedIndexing.rightDerivedIso (etalePushforwardAb f) q

end HigherDirectImage

/-! ### Stalks at geometric points -/

section Stalk

/-- The stalk `F_ξ` of an abelian sheaf at a geometric point `ξ : Spec Ω ⟶ X` (`Ω` algebraically
closed, Stacks' `GeometricPoint`): the colimit of the sections of `F` over the étale
neighbourhoods of `ξ`. A geometric point `s : Spec (.of Ω) ⟶ X` in the sense of
`SGA.Foundations.Etale.Points` (`Ω` algebraically closed) is the Stacks geometric point
`⟨Ω, s⟩`. -/
noncomputable abbrev etaleStalkAb (ξ : GeometricPoint X) :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1} ⥤ AddCommGrpCat.{u + 1} :=
  Stacks.EtaleCohomology.smallEtaleStalkAb ξ.hom

/-- The stalk of an abelian sheaf, as a set, is the stalk of its underlying sheaf of sets: taking
stalks commutes with the forgetful functor, which preserves filtered colimits (SGA 4 VIII 3). -/
noncomputable def etaleStalkAbForgetIso (ξ : GeometricPoint X)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    (CategoryTheory.forget AddCommGrpCat.{u + 1}).obj ((etaleStalkAb ξ).obj F) ≅
      (pointSmallEtale ξ.hom).sheafFiber.obj
        ((sheafCompose X.smallEtaleTopology
          (CategoryTheory.forget AddCommGrpCat.{u + 1})).obj F) :=
  ((pointSmallEtale ξ.hom).sheafFiberCompIso
    (CategoryTheory.forget AddCommGrpCat.{u + 1})).symm.app F

end Stalk

end AlgebraicGeometry.Scheme
