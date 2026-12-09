/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIII.ExtensionTangentSheaf
import SGA.SGA1.ExposeIII.ExtensionTorsorOnClosedFibre
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorDualSheafHom
import StacksFrontier.Topology.Sheaves.Cohomology.StrictlyPerfect.LocallyStrictlyPerfectGradedDual
import StacksFrontier.AlgebraicGeometry.Reflexive.DualMap

/-!
# SGA 1, Exposé III, 5.2, 5.3 and 6.1: the sheaf `𝒢` is `𝒥 ⊗ g₀^* 𝔤`

SGA writes the sheaf `𝒢 = ℋom(g₀^* Ω_{X₀/S₀}, gr^{n+1}(𝒪_Y))` of III.5.3 as
`g₀^* 𝔤_{X₀/S₀} ⊗ gr^{n+1}(𝒪_Y)`, for `X₀` smooth over `S₀`. `ExtensionTangentSheaf` has this for
global sections; here it is an isomorphism of sheaves of modules, so it is compatible with
restriction to open subsets.

* `sheafHomModulesIsoTensorDual`: `ℋom(P, F) ≅ F ⊗ P^∨` for `P` finite locally free (Stacks'
  `tensorDualToSheafHom` is an isomorphism, `isIso_tensorDualToSheafHom_of_localSummand`);
* `sheafHomDifferentialsIsoTensorTangent`: `ℋom(g₀^* Ω_{X₀/S₀}, F) ≅ F ⊗ g₀^* 𝔤_{X₀/S₀}`;
* `reducedExtensionGroupIsoTensorTangent`: III.5.2, 5.3, the sheaf `𝒢` on `Y₀`;
* `reducedExtensionGroupIsoTensorTangentId`: III.6.1, the sheaf on `X₀` of the endomorphisms of
  `Xₙ₊₁` that are the identity on `Xₙ` is `gr^{n+1}(𝒪) ⊗ 𝔤_{X₀/S₀}`.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.AlgebraicGeometry.InternalHomModules (sheafHomModules)

namespace SGA.SGA1.ExposeIII

/-- `ℋom(P, F) ≅ F ⊗ P^∨` for `P` finite locally free, as modules. -/
noncomputable def sheafHomModulesIsoTensorDual {T : Scheme.{u}} (P F : T.Modules)
    [hP : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} P] :
    sheafHomModules P F ≅
      ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨T.toRingedSpace.presheaf, T.toRingedSpace.IsSheaf⟩).obj F).obj
        (Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf P) :=
  haveI : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
    (R := structureSheafRing T.toRingedSpace) P := hP
  haveI := Stacks.SheafOfModules.isIso_tensorDualToSheafHom_of_localSummand T.sheaf.obj
    (Stacks.SheafOfModules.Strict.isSheaf_ringSheaf T.sheaf) P F
    (Stacks.SheafOfModules.OnSpace.isLocallyDirectSummandOfFiniteFree_of_isLocallyFiniteFreeSummand
      T.toRingedSpace P
      (Stacks.SheafOfModules.OnSpace.isLocallyFiniteFreeSummand_of_isFiniteLocallyFree
        T.toRingedSpace P))
  (asIso (Stacks.SheafOfModules.tensorDualToSheafHom T.sheaf.obj
    (Stacks.SheafOfModules.Strict.isSheaf_ringSheaf T.sheaf) P F)).symm

/-- III.5.2 and 6.1, as sheaves: for `X₀` smooth over `S₀`, `g₀ : Y₀ ⟶ X₀` and a module `F` on
`Y₀`, the sheaf `ℋom(g₀^* Ω_{X₀/S₀}, F)` is `F ⊗ g₀^* 𝔤_{X₀/S₀}`. -/
noncomputable def sheafHomDifferentialsIsoTensorTangent {S₀ X₀ Y₀ : Scheme.{u}} (p₀ : X₀ ⟶ S₀)
    [Smooth p₀] (g₀ : Y₀ ⟶ X₀) (F : Y₀.Modules) :
    sheafHomModules ((Scheme.Modules.pullback g₀).obj (Scheme.Hom.relativeDifferentials p₀))
      F ≅
      ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨Y₀.toRingedSpace.presheaf, Y₀.toRingedSpace.IsSheaf⟩).obj F).obj
        ((Scheme.Modules.pullback g₀).obj (tangentModule p₀)) :=
  haveI : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback g₀).obj (Scheme.Hom.relativeDifferentials p₀)) :=
    VectorBundleKZero.isFiniteLocallyFree_pullback g₀ _
      (Scheme.Hom.isFiniteLocallyFree_relativeDifferentials p₀)
  sheafHomModulesIsoTensorDual _ F ≪≫
    ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨Y₀.toRingedSpace.presheaf, Y₀.toRingedSpace.IsSheaf⟩).obj F).mapIso
      (Stacks.AlgebraicGeometry.ReflexiveModules.dualSheafIsoOfIso
          ((Scheme.Modules.pullback g₀).mapIso (Scheme.Hom.cotangentSheafIso p₀).symm) ≪≫
        dualPullbackCotangentSheafIso p₀ g₀)

variable {S₀ X₀ Y₀ Y Y' : Scheme.{u}} (p₀ : X₀ ⟶ S₀) [Smooth p₀] (u : Y ⟶ Y') [IsClosedImmersion u]
  (w : Y₀ ⟶ Y)

/-- III.5.2 and 5.3, as sheaves: for `X₀` smooth over `S₀`, the sheaf
`𝒢 = ℋom(g₀^* Ω_{X₀/S₀}, gr^{n+1}(𝒪_Y))` on `Y₀` is `gr^{n+1}(𝒪_Y) ⊗ g₀^* 𝔤_{X₀/S₀}`. -/
noncomputable def reducedExtensionGroupIsoTensorTangent (g₀ : Y₀ ⟶ X₀) :
    reducedExtensionGroup p₀ u w g₀ ≅
      ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨Y₀.toRingedSpace.presheaf, Y₀.toRingedSpace.IsSheaf⟩).obj
            (conormalOnReduction u w)).obj
        ((Scheme.Modules.pullback g₀).obj (tangentModule p₀)) :=
  sheafHomDifferentialsIsoTensorTangent p₀ g₀ _

/-- III.6.1, as sheaves: for `X₀` smooth over `S₀`, the sheaf `ℋom(Ω_{X₀/S₀}, gr^{n+1}(𝒪))` on
`X₀`, whose sections are the endomorphisms of `Xₙ₊₁` which are the identity on `Xₙ`
(`exists_bijective_endomorphisms_reduced`), is `gr^{n+1}(𝒪) ⊗ 𝔤_{X₀/S₀}`. -/
noncomputable def reducedExtensionGroupIsoTensorTangentId (u : Y ⟶ Y') [IsClosedImmersion u]
    (w : X₀ ⟶ Y) :
    reducedExtensionGroup p₀ u w (𝟙 X₀) ≅
      ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨X₀.toRingedSpace.presheaf, X₀.toRingedSpace.IsSheaf⟩).obj
            (conormalOnReduction u w)).obj
        (tangentModule p₀) :=
  reducedExtensionGroupIsoTensorTangent p₀ u w (𝟙 X₀) ≪≫
    ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨X₀.toRingedSpace.presheaf, X₀.toRingedSpace.IsSheaf⟩).obj
            (conormalOnReduction u w)).mapIso
      ((Scheme.Modules.pullbackId X₀).app _)

end SGA.SGA1.ExposeIII
