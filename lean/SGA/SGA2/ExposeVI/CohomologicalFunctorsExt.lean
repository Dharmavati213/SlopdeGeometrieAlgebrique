/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeI.CohomologicalFunctors
import SGA.SGA2.ExposeVI.LocallyClosedTensorSupportHom
import SGA.SGA2.ExposeVI.ModuleOpenRestrictionLocallyClosed

/-!
# SGA 2, VI.1.3 and VI.1.4: the isomorphisms commute with the connecting maps

* `extExcisionDeltaIso`: VI.1.3, excision, as an isomorphism of cohomological functors;
* `extTensorDeltaIso`: VI.1.4, the isomorphism `θ`, as an isomorphism of cohomological functors in `G`.

In degree `0` these are the isomorphisms of `ModuleOpenRestrictionLocallyClosed` and `LocallyClosedTensorSupportHom`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace TopCat Abelian

namespace SGA.SGA2.ExposeVI

set_option backward.isDefEq.respectTransparency false

variable {X : TopCat.{u}}

/-- VI.1.3: excision, as an isomorphism of cohomological functors in `G`. The open set `U` contains the locally closed
set `Z`. -/
def extExcisionDeltaIso (R : Sheaf RingCat.{u} X) (U : Opens X) (W : ExposeI.LocallyClosedIn X)
    (hWU : W.asSet ⊆ (U : Set X)) (F : SheafOfModules.{u} R) :
    ExposeI.derivedDeltaFunctor (moduleLocallyClosedSupportedHomFunctor R F W) ≅
      (ExposeI.derivedDeltaFunctor (moduleLocallySupportedHomOnOpenFunctor R U W (F.over U))).precomp
        (moduleOpenRestriction R U) :=
  ExposeI.derivedDeltaFunctorIso (moduleLocallySupportedHomExcisionIso R U W hWU F) ≪≫
    ExposeI.derivedDeltaFunctorPrecompIso (moduleLocallySupportedHomOnOpenFunctor R U W (F.over U))
      (moduleOpenRestriction R U)

variable (S : Sheaf CommRingCat.{u} X)
  (F : SheafOfModules.{u} (commRingSheafToRing (Opens.grothendieckTopology X) S))
  (W : ExposeI.LocallyClosedIn X)

/-- The module `𝒪_{X,Z} ⊗ F`. -/
abbrev supportTensor : SheafOfModules.{u} (commRingSheafToRing (Opens.grothendieckTopology X) S) :=
  moduleSheafTensor (Opens.grothendieckTopology X) S
    (moduleLocallyClosedSupport (commRingSheafToRing (Opens.grothendieckTopology X) S) W) F

/-- The groups `Extⁱ(𝒪_{X,Z} ⊗ F, G)`, with their connecting maps. -/
abbrev tensorExtDeltaFunctor :
    DeltaFunctor (SheafOfModules.{u} (commRingSheafToRing (Opens.grothendieckTopology X) S))
      AddCommGrpCat.{u} :=
  ModuleSheafCohomology.extDeltaFunctor (𝟭 _) (supportTensor S F W)

instance isUniversal_tensorExtDeltaFunctor : (tensorExtDeltaFunctor S F W).IsUniversal :=
  DeltaFunctor.isUniversal_of_isZero_injective _ fun n I _ =>
    AddCommGrpCat.isZero_iff_subsingleton.mpr (Ext.subsingleton_of_injective (supportTensor S F W) I n)

/-- VI.1.4: the isomorphism `θ`, `Extⁱ(𝒪_{X,Z} ⊗ F, G) ≅ Extⁱ_Z(X; F, G)`, as an isomorphism of cohomological functors
in `G`. -/
def extTensorDeltaIso :
    ExposeI.derivedDeltaFunctor (moduleLocallyClosedSupportedHomFunctor _ F W) ≅ tensorExtDeltaFunctor S F W :=
  DeltaFunctor.IsUniversal.isoOfIso
    (moduleLocallyClosedSupportedExtTensorIso S F W 0 ≪≫ (Functor.leftUnitor _).symm)

end SGA.SGA2.ExposeVI
