/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVI.SupportedExtQuasicoherent

/-!
# SGA 2, VI.2: `ℰxtⁿ_Z` on a noetherian affine scheme

Let `R` be a noetherian ring, `M` a finite `R`-module, `I` an ideal and `Z = V(I)`. Put
`L(N) = Hom_R(M, Γ_I N)`, where `Γ_I N` is the submodule of elements killed by a power of `I`
(`supportedHomFunctor`). Then `ℰxtⁿ_Z(M~, N~)` is the sheaf associated with the module `RⁿL(N)`
(`schemeClosedExtTildeIso`). SGA writes `RⁿL(N)` as `colim_k Extⁿ(M / IᵏM, N)`; that description is
not used here.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

namespace SGA.SGA2.ExposeVI

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {R : CommRingCat.{u}}

instance (I : Ideal R) : (ExposeII.powerTorsionFunctor I).Additive where
  map_add {_ _ f g} := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact Subtype.ext rfl

/-- The functor `N ↦ Hom_R(M, Γ_I N)`. -/
def supportedHomFunctor (I : Ideal R) (M : ModuleCat.{u} R) : ModuleCat.{u} R ⥤ ModuleCat.{u} R :=
  ExposeII.powerTorsionFunctor I ⋙ affineModuleHomFunctor M

instance (I : Ideal R) (M : ModuleCat.{u} R) : (supportedHomFunctor I M).Additive := by
  dsimp only [supportedHomFunctor]; infer_instance

instance : PreservesFiniteLimits (tilde.functor R) :=
  AlgebraicGeometry.tilde.preservesFiniteLimits R

instance : PreservesFiniteColimits (tilde.functor R) := inferInstance

instance : (tilde.functor R).PreservesHomology := Functor.preservesHomologyOfExact _

variable [IsNoetherianRing R] (I : Ideal R) (M : ModuleCat.{u} R) [Module.Finite R M]

/-- `Γ_Z ℋom(M~, N~)` is the sheaf of `Hom_R(M, Γ_I N)`, naturally in `N`, for `Z = V(I)`. -/
def schemeClosedHomTildeIso :
    tilde.functor R ⋙ schemeClosedHomFunctor (tilde M) (ExposeII.affineSupportClosed I) ≅
      supportedHomFunctor I M ⋙ tilde.functor R :=
  have : Module.FinitePresentation R M := Module.finitePresentation_of_finite _ _
  let e₁ : tilde.functor R ⋙ schemeGammaZFunctor (ExposeII.affineSupportClosed I) ≅
      ExposeII.powerTorsionFunctor I ⋙ tilde.functor R :=
    (affineSupportedModuleSheafFunctorIsoTorsion I (IsNoetherian.noetherian I)).symm
  let e₂ : tilde.functor R ⋙ schemeHomFunctor (tilde M) ≅
      affineModuleHomFunctor M ⋙ tilde.functor R :=
    (affineInternalHomFunctorIso M).symm
  Functor.isoWhiskerLeft (tilde.functor R)
      (schemeClosedHomIso (tilde M) (ExposeII.affineSupportClosed I)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight e₁ (schemeHomFunctor (tilde M)) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (ExposeII.powerTorsionFunctor I) e₂ ≪≫
    (Functor.associator _ _ _).symm

/-- **The affine formula for `ℰxtⁿ_Z`**: for `R` noetherian, `M` finite and `Z = V(I)`, the module
`ℰxtⁿ_Z(M~, N~)` is the sheaf associated with the `n`-th derived functor of `N ↦ Hom_R(M, Γ_I N)`.
-/
def schemeClosedExtTildeIso (n : ℕ) (N : ModuleCat.{u} R) :
    (schemeClosedExt (tilde M) (ExposeII.affineSupportClosed I) n).obj (tilde N) ≅
      tilde (((supportedHomFunctor I M).rightDerived n).obj N) :=
  (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso (tilde.functor R)
      (schemeClosedHomFunctor (tilde M) (ExposeII.affineSupportClosed I))
      (fun E hE => by
        have := hE
        rw [Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived]
        intro p hp
        obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
        exact isZero_schemeClosedExt_tilde_of_injective _ E M m) N
      ((Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived _ N).mpr
        fun p hp => by
          obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
          exact isZero_rightDerived_succ_of_preservesHomology (tilde.functor R) m N) n).symm ≪≫
    (ExposeI.rightDerivedFunctorIso (schemeClosedHomTildeIso I M) n).app N ≪≫
    (ExposeI.rightDerivedPostcomposeIso (supportedHomFunctor I M) (tilde.functor R) n).app N

end SGA.SGA2.ExposeVI
