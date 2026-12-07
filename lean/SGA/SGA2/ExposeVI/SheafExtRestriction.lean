/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVI.ModuleSheafExtLinear
import SGA.SGA2.ExposeVI.SchemeInternalHomRestriction
import SGA.SGA2.ExposeVI.QuasiCoherentSupportedModulesRestriction
import SGA.SGA2.ExposeVI.SchemeInternalHom
import SGA.SGA2.ExposeI.RightDerivedPrecomposition
import SGA.SGA2.ExposeI.RightDerivedPostcomposition
import StacksFrontier.AlgebraicGeometry.Perfect.SupportClosedSubset.LocalCohomologyExcision

/-!
# SGA 2, VI: `ℰxt_Z` and `ℋ_Z` commute with restriction to opens

For an open immersion `f : Y ⟶ X` of schemes and a closed subset `Z` of `X`, restriction of modules
along `f` is exact and keeps injectives (Stacks 01E1), and it commutes with `ℋom` and with `Γ_Z`.
Hence `ℰxtⁿ_Z(F, G)|_Y ≅ ℰxtⁿ_{f⁻¹Z}(F|_Y, G|_Y)`, naturally in `G`
(`schemeClosedExtRestrictIso`), and `ℋⁿ_Z(G)|_Y ≅ ℋⁿ_{f⁻¹Z}(G|_Y)`
(`schemeLocalCohomologyRestrictIso`). On a scheme these functors are typed on `X.Modules`
(`schemeClosedExt`, `schemeLocalCohomology`).
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

namespace SGA.SGA2.ExposeVI

set_option backward.isDefEq.respectTransparency false

/-- `Γ_Z`, as a functor on the modules of a scheme. -/
def schemeGammaZFunctor {X : Scheme.{u}} (Z : Closeds X) : X.Modules ⥤ X.Modules :=
  moduleGammaZSheafFunctor X.ringCatSheaf Z

instance {X : Scheme.{u}} (Z : Closeds X) : (schemeGammaZFunctor Z).Additive where
  map_add {_ _ f g} := (moduleGammaZSheafFunctor X.ringCatSheaf Z).map_add (f := f) (g := g)

/-- `G ↦ ℋom(F, G)`, as a functor on the modules of a scheme. -/
def schemeHomFunctor {X : Scheme.{u}} (F : X.Modules) : X.Modules ⥤ X.Modules :=
  moduleSheafHomFunctor (Opens.grothendieckTopology X) (S := X.sheaf) F

instance {X : Scheme.{u}} (F : X.Modules) : (schemeHomFunctor F).Additive where
  map_add {_ _ f g} := (moduleSheafHomFunctor (Opens.grothendieckTopology X) (S := X.sheaf)
    F).map_add (f := f) (g := g)

/-- `G ↦ Γ_Z ℋom(F, G)`, as a functor on the modules of a scheme. -/
def schemeClosedHomFunctor {X : Scheme.{u}} (F : X.Modules) (Z : Closeds X) :
    X.Modules ⥤ X.Modules :=
  schemeHomFunctor F ⋙ schemeGammaZFunctor Z

instance {X : Scheme.{u}} (F : X.Modules) (Z : Closeds X) :
    (schemeClosedHomFunctor F Z).Additive := by
  dsimp only [schemeClosedHomFunctor]; infer_instance

/-- `ℋⁿ_Z(G)` (SGA 2 I.2) as a module on a scheme: the right derived functors of `Γ_Z` on
modules. -/
def schemeLocalCohomology {X : Scheme.{u}} (Z : Closeds X) (n : ℕ) : X.Modules ⥤ X.Modules :=
  (schemeGammaZFunctor Z).rightDerived n

/-- `ℰxtⁿ_Z(F, G)` (SGA 2 VI.1.1) as a module on a scheme: the right derived functors of
`G ↦ Γ_Z ℋom(F, G)` on modules. It is `moduleClosedSheafExtFunctor` of the structure sheaf
(`schemeClosedExt_eq`). -/
def schemeClosedExt {X : Scheme.{u}} (F : X.Modules) (Z : Closeds X) (n : ℕ) :
    X.Modules ⥤ X.Modules :=
  (schemeClosedHomFunctor F Z).rightDerived n

theorem schemeClosedExt_eq {X : Scheme.{u}} (F : X.Modules) (Z : Closeds X) (n : ℕ) :
    schemeClosedExt F Z n = moduleClosedSheafExtFunctor X.sheaf F Z n := rfl

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]

/-- Restriction of modules along an open immersion is an additive functor. -/
instance schemeModulesRestrict_additive : (Scheme.Modules.restrictFunctor f).Additive where
  map_add := rfl

/-- Restriction of modules along an open immersion keeps injective modules (Stacks 01E1). -/
theorem schemeModulesRestrict_preservesInjectiveObjects :
    (Scheme.Modules.restrictFunctor f).PreservesInjectiveObjects := by
  have h1 : (Scheme.Modules.restrictFunctor f.opensRange.ι).PreservesInjectiveObjects :=
    inferInstance
  let e : Scheme.Modules.restrictFunctor f ≅ Scheme.Modules.restrictFunctor f.opensRange.ι ⋙
      Scheme.Modules.restrictFunctor f.isoOpensRange.hom :=
    Scheme.Modules.restrictFunctorCongr (by simp) ≪≫
      Scheme.Modules.restrictFunctorComp f.isoOpensRange.hom f.opensRange.ι
  have h2 : (schemeModulesRestrictEquivalence f.isoOpensRange).functor.PreservesInjectiveObjects :=
    inferInstance
  refine ⟨fun {I} hI => ?_⟩
  have h3 : Injective ((Scheme.Modules.restrictFunctor f.opensRange.ι).obj I) :=
    h1.injective_obj hI
  have h4 : Injective ((Scheme.Modules.restrictFunctor f.isoOpensRange.hom).obj
      ((Scheme.Modules.restrictFunctor f.opensRange.ι).obj I)) := h2.injective_obj h3
  exact Injective.of_iso (e.symm.app I) h4

/-- Restriction of `ℋom(F, -)` to an open is `ℋom(F|_Y, -)` of the restriction, naturally. -/
def schemeHomRestrictNatIso (F : X.Modules) :
    schemeHomFunctor F ⋙ Scheme.Modules.restrictFunctor f ≅
      Scheme.Modules.restrictFunctor f ⋙ schemeHomFunctor (F.restrict f) :=
  NatIso.ofComponents (fun G => schemeModuleInternalHomRestrictIso f F G) (fun {G H} a => by
    ext U φ
    apply moduleLocalHom_ext
    intro V x
    rfl)

/-- Restriction of `Γ_Z` to an open. -/
def schemeGammaZRestrictNatIso (Z : Closeds X) :
    schemeGammaZFunctor Z ⋙ Scheme.Modules.restrictFunctor f ≅
      Scheme.Modules.restrictFunctor f ⋙
        schemeGammaZFunctor (schemeClosedSupportPreimage f Z) :=
  schemeModuleGammaZRestrictionFunctorIso f Z

/-- Restriction of `Γ_Z ℋom(F, -)` to an open. -/
def schemeClosedHomRestrictNatIso (F : X.Modules) (Z : Closeds X) :
    schemeClosedHomFunctor F Z ⋙ Scheme.Modules.restrictFunctor f ≅
      Scheme.Modules.restrictFunctor f ⋙
        schemeClosedHomFunctor (F.restrict f) (schemeClosedSupportPreimage f Z) :=
  Functor.isoWhiskerLeft (schemeHomFunctor F) (schemeGammaZRestrictNatIso f Z) ≪≫
    Functor.isoWhiskerRight (schemeHomRestrictNatIso f F)
      (schemeGammaZFunctor (schemeClosedSupportPreimage f Z))

/-- **`ℰxtⁿ_Z` commutes with restriction to opens**: for an open immersion `f : Y ⟶ X`,
`ℰxtⁿ_Z(F, G)|_Y ≅ ℰxtⁿ_{f⁻¹Z}(F|_Y, G|_Y)`, naturally in `G`. -/
def schemeClosedExtRestrictIso (F : X.Modules) (Z : Closeds X) (n : ℕ) :
    schemeClosedExt F Z n ⋙ Scheme.Modules.restrictFunctor f ≅
      Scheme.Modules.restrictFunctor f ⋙
        schemeClosedExt (F.restrict f) (schemeClosedSupportPreimage f Z) n := by
  have : (Scheme.Modules.restrictFunctor f).PreservesHomology :=
    Functor.preservesHomologyOfExact _
  have := schemeModulesRestrict_preservesInjectiveObjects f
  exact (ExposeI.rightDerivedPostcomposeIso (schemeClosedHomFunctor F Z)
      (Scheme.Modules.restrictFunctor f) n).symm ≪≫
    ExposeI.rightDerivedFunctorIso (schemeClosedHomRestrictNatIso f F Z) n ≪≫
    ExposeI.rightDerivedPrecomposeIso (Scheme.Modules.restrictFunctor f)
      (schemeClosedHomFunctor (F.restrict f) (schemeClosedSupportPreimage f Z)) n

/-- **`ℋⁿ_Z` commutes with restriction to opens**, as modules. -/
def schemeLocalCohomologyRestrictIso (Z : Closeds X) (n : ℕ) :
    schemeLocalCohomology Z n ⋙ Scheme.Modules.restrictFunctor f ≅
      Scheme.Modules.restrictFunctor f ⋙
        schemeLocalCohomology (schemeClosedSupportPreimage f Z) n := by
  have : (Scheme.Modules.restrictFunctor f).PreservesHomology :=
    Functor.preservesHomologyOfExact _
  have := schemeModulesRestrict_preservesInjectiveObjects f
  exact (ExposeI.rightDerivedPostcomposeIso (schemeGammaZFunctor Z)
      (Scheme.Modules.restrictFunctor f) n).symm ≪≫
    ExposeI.rightDerivedFunctorIso (schemeGammaZRestrictNatIso f Z) n ≪≫
    ExposeI.rightDerivedPrecomposeIso (Scheme.Modules.restrictFunctor f)
      (schemeGammaZFunctor (schemeClosedSupportPreimage f Z)) n

end SGA.SGA2.ExposeVI
