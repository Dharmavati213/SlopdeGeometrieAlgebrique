/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVI.SheafExtRestriction
import SGA.SGA2.ExposeVI.ModuleSupportedSheafInjective
import SGA.SGA2.ExposeVII.HomDetection
import SGA.Foundations.Cohomology.CompositeFirstDegree

/-!
# SGA 2, VI and VII.1.2: the first nonzero supported sheaf Ext

* `moduleClosedSheafHomIso`: `Γ_Z ℋom(F, -) ≅ ℋom(F, Γ_Z -)` as functors to module sheaves
  (VI.1.4.3 with its module structure).
* `schemeClosedExt_isZero_of_lt`, `schemeClosedExtIsoHom`: if `ℋⁱ_Z(G) = 0` for `i < n`, then
  `ℰxtⁱ_Z(F, G) = 0` for `i < n` and `ℰxtⁿ_Z(F, G) ≅ ℋom(F, ℋⁿ_Z(G))`, for every module `F`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace TopCat AlgebraicGeometry

namespace SGA.SGA2.ExposeVI

set_option backward.isDefEq.respectTransparency false

section Ringed

variable {X : TopCat.{u}} (S : Sheaf CommRingCat.{u} X)

local notation "R" => commRingSheafToRing (Opens.grothendieckTopology X) S

/-- The map `Γ_Z ℋom(F, G) ⟶ ℋom(F, Γ_Z G)` of module sheaves. -/
def moduleClosedSheafHomToHom (F G : SheafOfModules.{u} R) (Z : Closeds X) :
    (moduleClosedSheafHomFunctor S F Z).obj G ⟶
      (moduleSheafHomFunctor (Opens.grothendieckTopology X) F).obj (moduleGammaZSheaf R Z G) :=
  ⟨PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom (moduleSupportedLocalHomEquiv R F G Z U.unop).toAddMonoidHom
      naturality {U V} i := by
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro φ
        exact moduleSupportedLocalHomEquiv_restrict R F G Z i.unop φ }
    (by
      intro U r φ
      apply moduleLocalHom_ext
      intro V x
      exact Subtype.ext rfl)⟩

/-- The map `ℋom(F, Γ_Z G) ⟶ Γ_Z ℋom(F, G)` of module sheaves. -/
def moduleHomToClosedSheafHom (F G : SheafOfModules.{u} R) (Z : Closeds X) :
    (moduleSheafHomFunctor (Opens.grothendieckTopology X) F).obj (moduleGammaZSheaf R Z G) ⟶
      (moduleClosedSheafHomFunctor S F Z).obj G :=
  ⟨PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom (moduleSupportedLocalHomEquiv R F G Z U.unop).symm.toAddMonoidHom
      naturality {U V} i := by
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro φ
        apply Subtype.ext
        apply moduleLocalHom_ext
        intro W x
        rfl }
    (by
      intro U r φ
      apply Subtype.ext
      apply moduleLocalHom_ext
      intro V x
      rfl)⟩

/-- **VI.1.4.3 for module sheaves**: `Γ_Z ℋom(F, -) ≅ ℋom(F, Γ_Z -)`, for closed `Z`. -/
def moduleClosedSheafHomIso (F : SheafOfModules.{u} R) (Z : Closeds X) :
    moduleClosedSheafHomFunctor S F Z ≅
      moduleGammaZSheafFunctor R Z ⋙ moduleSheafHomFunctor (Opens.grothendieckTopology X) F :=
  NatIso.ofComponents
    (fun G =>
      { hom := moduleClosedSheafHomToHom S F G Z
        inv := moduleHomToClosedSheafHom S F G Z
        hom_inv_id := by
          ext U φ
          exact (moduleSupportedLocalHomEquiv R F G Z U.unop).symm_apply_apply φ
        inv_hom_id := by
          ext U φ
          exact (moduleSupportedLocalHomEquiv R F G Z U.unop).apply_symm_apply φ })
    (fun a => by
      ext U φ
      exact moduleSupportedLocalHomEquiv_naturality R F a Z U.unop φ)

end Ringed

variable {X : Scheme.{u}}

/-- On a scheme, `Γ_Z ℋom(F, -) ≅ ℋom(F, Γ_Z -)`. -/
def schemeClosedHomIso (F : X.Modules) (Z : Closeds X) :
    schemeClosedHomFunctor F Z ≅ schemeGammaZFunctor Z ⋙ schemeHomFunctor F :=
  moduleClosedSheafHomIso X.sheaf F Z

instance (Z : Closeds X) : (schemeGammaZFunctor Z).PreservesInjectiveObjects :=
  inferInstanceAs (moduleGammaZSheafFunctor X.ringCatSheaf Z).PreservesInjectiveObjects

instance (Z : Closeds X) : PreservesFiniteLimits (schemeGammaZFunctor Z) :=
  inferInstanceAs (PreservesFiniteLimits (moduleGammaZSheafFunctor X.ringCatSheaf Z))

instance (F : X.Modules) : PreservesFiniteLimits (schemeHomFunctor F) :=
  moduleSheafHomFunctor_preservesFiniteLimits X.sheaf F

/-- If `ℋⁱ_Z(G) = 0` for `i < n`, then `ℰxtⁱ_Z(F, G) = 0` for `i < n`, for every module `F`. -/
theorem schemeClosedExt_isZero_of_lt (F G : X.Modules) (Z : Closeds X) (n : ℕ)
    (h : ∀ i < n, IsZero ((schemeLocalCohomology Z i).obj G)) (i : ℕ) (hi : i < n) :
    IsZero ((schemeClosedExt F Z i).obj G) :=
  (isZero_rightDerived_comp_of_lt (schemeGammaZFunctor Z) (schemeHomFunctor F) G n h i hi).of_iso
    ((ExposeI.rightDerivedFunctorIso (schemeClosedHomIso F Z) i).app G)

/-- If `ℋⁱ_Z(G) = 0` for `i < n`, then `ℰxtⁿ_Z(F, G) ≅ ℋom(F, ℋⁿ_Z(G))`, for every module `F`. -/
def schemeClosedExtIsoHom (F G : X.Modules) (Z : Closeds X) (n : ℕ)
    (h : ∀ i < n, IsZero ((schemeLocalCohomology Z i).obj G)) :
    (schemeClosedExt F Z n).obj G ≅
      (schemeHomFunctor F).obj ((schemeLocalCohomology Z n).obj G) :=
  (ExposeI.rightDerivedFunctorIso (schemeClosedHomIso F Z) n).app G ≪≫
    rightDerivedCompIsoOfIsZero (schemeGammaZFunctor Z) (schemeHomFunctor F) G n h

end SGA.SGA2.ExposeVI
