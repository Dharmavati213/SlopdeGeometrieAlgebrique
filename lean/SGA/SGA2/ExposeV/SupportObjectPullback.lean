/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeI.CohomologicalFunctors
import SGA.SGA2.ExposeV.RingedModuleCompositeDerived
import SGA.SGA2.ExposeVI.ModuleClosedSupportObject
import StacksFrontier.AlgebraicGeometry.ClosedImmersion.DerivedPushforwardComparison

/-!
# SGA 2, V.3.2: the formulas (16), (17) and (18)

Let `f : X → Y` be a morphism of ringed spaces, `Z` a closed subset of `Y`, and `X' = f⁻¹(Z)`.

* `supportObjectPushforwardHomEquiv`: (16) and (17) together, `Hom(𝒪_{Y,Z}, f_*F) = Hom(𝒪_{X,X'}, F)`;
* `supportObjectPullbackIso`: (17), `f^*𝒪_{Y,Z} = 𝒪_{X,X'}`, and `schemeSupportObjectPullbackIso` for schemes;
* `supportedPushforwardDeltaIso`: (18), `Hⁿ_Z(Y, f_*F) = Hⁿ_{X'}(X, F)`, if `f_*` is exact;
* `closedImmersionSupportedCohomologyIso`: the same for a closed immersion of schemes, so for `Spec A → Spec B` with
  `B → A` surjective, as in SGA.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace TopCat Topology Abelian

set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA2.ExposeV

section RingedSpaces

variable {X Y : TopCat.{u}} (f : X ⟶ Y)
  {R : Sheaf RingCat.{u} X} {S : Sheaf RingCat.{u} Y}
  (φ : S ⟶ (Sheaf.pushforward RingCat f).obj R)

/-- V.3.2, (16) and (17): `Hom(𝒪_{Y,Z}, f_*F) = Hom(𝒪_{X,X'}, F)` with `X' = f⁻¹(Z)`. Both groups are the group of
sections of `F` with support in `X'`. -/
def supportObjectPushforwardHomEquiv (Z : Closeds Y) (F : SheafOfModules.{u} R) :
    (ExposeVI.moduleClosedSupport S Z ⟶ (ringedModulePushforward f φ).obj F) ≃+
      (ExposeVI.moduleClosedSupport R (Z.preimage f.hom.continuous) ⟶ F) :=
  (ExposeVI.moduleClosedSupportHomEquiv S Z ((ringedModulePushforward f φ).obj F)).trans
    (ExposeVI.moduleClosedSupportHomEquiv R (Z.preimage f.hom.continuous) F).symm

/-- (16) is natural in `F`. -/
theorem supportObjectPushforwardHomEquiv_naturality (Z : Closeds Y) {F G : SheafOfModules.{u} R}
    (a : F ⟶ G) (x : ExposeVI.moduleClosedSupport S Z ⟶ (ringedModulePushforward f φ).obj F) :
    supportObjectPushforwardHomEquiv f φ Z G (x ≫ (ringedModulePushforward f φ).map a) =
      supportObjectPushforwardHomEquiv f φ Z F x ≫ a := by
  apply (ExposeVI.moduleClosedSupportHomEquiv R (Z.preimage f.hom.continuous) G).injective
  rw [ExposeVI.moduleClosedSupportHomEquiv_naturality]
  refine (AddEquiv.apply_symm_apply _ _).trans ?_
  refine (ExposeVI.moduleClosedSupportHomEquiv_naturality S Z
    ((ringedModulePushforward f φ).map a) x).trans ?_
  exact congrArg (ExposeI.gammaZSectionsMap ((SheafOfModules.toSheaf R).map a)
    (Z.preimage f.hom.continuous) ⊤) (AddEquiv.apply_symm_apply
      (ExposeVI.moduleClosedSupportHomEquiv R (Z.preimage f.hom.continuous) F) _).symm

/-- V.3.2, (17): `f^*𝒪_{Y,Z} = 𝒪_{X,f⁻¹(Z)}`. Here `f^*` is any left adjoint of `f_*`. -/
def supportObjectPullbackIso {L : SheafOfModules.{u} S ⥤ SheafOfModules.{u} R}
    (adj : L ⊣ ringedModulePushforward f φ) (Z : Closeds Y) :
    L.obj (ExposeVI.moduleClosedSupport S Z) ≅
      ExposeVI.moduleClosedSupport R (Z.preimage f.hom.continuous) :=
  Coyoneda.ext _ _
    (fun {F} x => supportObjectPushforwardHomEquiv f φ Z F (adj.homEquiv _ F x))
    (fun {F} y => (adj.homEquiv _ F).symm ((supportObjectPushforwardHomEquiv f φ Z F).symm y))
    (fun x => by simp) (fun y => by simp)
    (fun {F G} y a => by
      rw [← adj.homEquiv_naturality_right_symm]
      congr 1
      apply (supportObjectPushforwardHomEquiv f φ Z G).injective
      rw [AddEquiv.apply_symm_apply, supportObjectPushforwardHomEquiv_naturality,
        AddEquiv.apply_symm_apply])

/-- The groups `Hⁿ_Z(Y, f_*F)` form a universal cohomological functor in `F`, if `f_*` is exact. -/
theorem isUniversal_supportedPushforward [PreservesFiniteColimits (ringedModulePushforward f φ)]
    (Z : Closeds Y) :
    ((ExposeI.derivedDeltaFunctor (moduleGammaZSectionsFunctor S Z ⊤)).precomp
      (ringedModulePushforward f φ)).IsUniversal :=
  DeltaFunctor.isUniversal_of_isZero_injective _ fun n I _ =>
    derivedModuleGammaZSections_isZero_pushforward_injective R f φ Z ⊤ I n

/-- V.3.2, (18): if `f_*` is exact, then `Hⁿ_Z(Y, f_*F) = Hⁿ_{f⁻¹(Z)}(X, F)` as modules over the global ring of `Y`. This is
an isomorphism of cohomological functors in `F`: it commutes with the connecting maps. -/
def supportedPushforwardDeltaIso [PreservesFiniteColimits (ringedModulePushforward f φ)]
    (Z : Closeds Y) :
    (ExposeI.derivedDeltaFunctor (moduleGammaZSectionsFunctor S Z ⊤)).precomp
        (ringedModulePushforward f φ) ≅
      ExposeI.derivedDeltaFunctor
        (moduleGammaZSectionsFunctor R (Z.preimage f.hom.continuous) ⊤ ⋙
          ModuleCat.restrictScalars (ringedGlobalRingHom f φ)) :=
  haveI := isUniversal_supportedPushforward f φ Z
  haveI : PreservesFiniteLimits
      (moduleGammaZSectionsFunctor R (Z.preimage f.hom.continuous) ⊤ ⋙
        ModuleCat.restrictScalars (ringedGlobalRingHom f φ)) :=
    preservesFiniteLimits_of_natIso (ringedModulePushforwardSupportedGlobalIso f φ Z)
  DeltaFunctor.IsUniversal.isoOfIso
    (Functor.isoWhiskerLeft (ringedModulePushforward f φ)
        (moduleGammaZSectionsFunctor S Z ⊤).rightDerivedZeroIsoSelf ≪≫
      ringedModulePushforwardSupportedGlobalIso f φ Z ≪≫
      (moduleGammaZSectionsFunctor R (Z.preimage f.hom.continuous) ⊤ ⋙
        ModuleCat.restrictScalars (ringedGlobalRingHom f φ)).rightDerivedZeroIsoSelf.symm)

/-- V.3.2, (18), in one degree. -/
def supportedPushforwardIso [PreservesFiniteColimits (ringedModulePushforward f φ)]
    (Z : Closeds Y) (n : ℕ) :
    ringedModulePushforward f φ ⋙ derivedModuleGammaZSections S Z ⊤ n ≅
      derivedModuleGammaZSections R (Z.preimage f.hom.continuous) ⊤ n ⋙
        ModuleCat.restrictScalars (ringedGlobalRingHom f φ) :=
  { hom := (supportedPushforwardDeltaIso f φ Z).hom.app n
    inv := (supportedPushforwardDeltaIso f φ Z).inv.app n
    hom_inv_id := by rw [← DeltaFunctor.comp_app, Iso.hom_inv_id, DeltaFunctor.id_app]; rfl
    inv_hom_id := by rw [← DeltaFunctor.comp_app, Iso.inv_hom_id, DeltaFunctor.id_app] } ≪≫
    ExposeI.rightDerivedPostcomposeIso
      (moduleGammaZSectionsFunctor R (Z.preimage f.hom.continuous) ⊤)
      (ModuleCat.restrictScalars (ringedGlobalRingHom f φ)) n

end RingedSpaces

section Schemes

open AlgebraicGeometry

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- V.3.2, (17), for schemes: `f^*𝒪_{Y,Z} = 𝒪_{X,f⁻¹(Z)}`. -/
def schemeSupportObjectPullbackIso (Z : Closeds Y) :
    (Scheme.Modules.pullback f).obj (ExposeVI.moduleClosedSupport Y.ringCatSheaf Z) ≅
      ExposeVI.moduleClosedSupport X.ringCatSheaf (Z.preimage f.continuous) :=
  supportObjectPullbackIso f.base f.toRingCatSheafHom (Scheme.Modules.pullbackPushforwardAdjunction f) Z

/-- V.3.2, (18), for a closed immersion `f : X → Y` of schemes: `Hⁿ_Z(Y, f_*F) = Hⁿ_{f⁻¹(Z)}(X, F)`, as modules over the
global ring of `Y`, for all modules `F` on `X`. In SGA, `f` is `Spec A → Spec B` for a surjective local homomorphism
`B → A`, `Z` is the closed point, and `F = M~`. -/
def closedImmersionSupportedCohomologyIso [IsClosedImmersion f] (Z : Closeds Y) (n : ℕ) :
    Scheme.Modules.pushforward f ⋙ derivedModuleGammaZSections Y.ringCatSheaf Z ⊤ n ≅
      derivedModuleGammaZSections X.ringCatSheaf (Z.preimage f.continuous) ⊤ n ⋙
        ModuleCat.restrictScalars (ringedGlobalRingHom f.base f.toRingCatSheafHom) :=
  haveI : PreservesFiniteColimits (ringedModulePushforward f.base f.toRingCatSheafHom) :=
    inferInstanceAs (PreservesFiniteColimits (Scheme.Modules.pushforward f))
  supportedPushforwardIso f.base f.toRingCatSheafHom Z n

end Schemes

end SGA.SGA2.ExposeV
