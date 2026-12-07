/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVI.SupportedExtColimit
import SGA.SGA2.ExposeVI.AffineLocalCohomologySheaf
import SGA.SGA2.ExposeVI.ModuleSupportedExt
import SGA.SGA2.ExposeVI.SupportedHomFlasque

/-!
# SGA 2, VI.2.3 b) on a noetherian affine scheme

Let `R` be a noetherian ring, `M` a module of finite type, `N` any module, `I` an ideal and `Y = V(I)`. The
group `Extⁿ_Y(X; M~, N~)`, with `X = Spec R`, is the limit of the groups `Extⁿ(M / IᵏM, N)`.

* `isZero_torsionCohomology_hom`: `Hⁿ_I(Hom(M, E)) = 0` for `n > 0`, if `E` is injective;
* `isZero_moduleSupportedExt_tilde_of_injective`: `Extⁿ_Y(X; M~, E~) = 0` for `n > 0`, if `E` is injective;
* `moduleSupportedExtTildeIso`: `Extⁿ_Y(X; M~, N~)` is the `n`-th derived functor of `N ↦ Hom(M, Γ_I N)`;
* `moduleSupportedExtTildeIsoExtColimit`: VI.2.3 b) on an affine scheme.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

namespace SGA.SGA2.ExposeVI

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section Scheme

variable {X : Scheme.{u}} (F J : X.Modules) (Z : Closeds X)

/-- The sheaf `ℋom(F, J)` is flasque, if `J` is injective. -/
theorem schemeHom_isFlasque_of_injective [Injective J] :
    TopCat.Sheaf.IsFlasque ((schemeForget X).obj ((schemeHomFunctor F).obj J)) :=
  moduleSheafHomAb_isFlasque_of_injective X.ringCatSheaf F J

/-- `G ↦ Hom_Z(X; F, G)` as a functor on the modules of a scheme. -/
def schemeSupportedHomAb : X.Modules ⥤ AddCommGrpCat.{u} :=
  moduleSupportedHomFunctor X.ringCatSheaf F Z

/-- `Hom_Z(X; F, G)` is the group of sections of `ℋom(F, G)` with support in `Z`. -/
def schemeSupportedHomAbIso : schemeSupportedHomAb F Z ≅
    (schemeHomFunctor F ⋙ schemeForget X) ⋙ ExposeI.gammaZSectionsFunctor Z ⊤ :=
  Iso.refl _

instance : (schemeSupportedHomAb F Z).Additive where
  map_add {_ _ f g} := (moduleSupportedHomFunctor X.ringCatSheaf F Z).map_add (f := f) (g := g)

instance : PreservesFiniteLimits (schemeSupportedHomAb F Z) :=
  moduleSupportedHomFunctor_preservesFiniteLimits X.ringCatSheaf F Z

/-- `Extⁿ_Z(X; F, G)` as a functor on the modules of a scheme. -/
theorem schemeSupportedHomAb_rightDerived (n : ℕ) :
    (schemeSupportedHomAb F Z).rightDerived n = moduleSupportedExtFunctor X.ringCatSheaf F Z n :=
  rfl

end Scheme

variable {R : CommRingCat.{u}} [IsNoetherianRing R] (I : Ideal R) (M : ModuleCat.{u} R)
  [Module.Finite R M]

/-- `ℋom(M~, E~)` is acyclic for `Γ_Z`, if `E` is injective. -/
theorem isZero_schemeLocalCohomology_hom (E : ModuleCat.{u} R) [Injective E] (n : ℕ) :
    IsZero ((schemeLocalCohomology (ExposeII.affineSupportClosed I) (n + 1)).obj
      ((schemeHomFunctor (tilde M)).obj (tilde E))) := by
  have hinj : ∀ J : (Spec R).Modules, Injective J →
      (schemeGammaZFunctor (ExposeII.affineSupportClosed I)).rightAcyclic
        ((schemeHomFunctor (tilde M)).obj J) := by
    intro J hJ
    have hfl := schemeHom_isFlasque_of_injective (tilde M) J
    rw [Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived]
    intro p hp
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    exact isZero_schemeLocalCohomology_succ_of_isFlasque _ m _ hfl
  have hE : (schemeHomFunctor (tilde M)).rightAcyclic (tilde E) := by
    rw [Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived]
    intro p hp
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    exact isZero_schemeExt_tilde_of_injective E m M
  exact (isZero_schemeClosedExt_tilde_of_injective (ExposeII.affineSupportClosed I) E M n).of_iso
    (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso (schemeHomFunctor (tilde M))
      (schemeGammaZFunctor (ExposeII.affineSupportClosed I)) hinj (tilde E) hE (n + 1)).symm

/-- `Hⁿ_I(Hom(M, E)) = 0` for `n > 0`, if `M` is of finite type and `E` injective. -/
theorem isZero_torsionCohomology_hom (E : ModuleCat.{u} R) [Injective E] (n : ℕ) :
    IsZero ((torsionCohomology I (n + 1)).obj ((affineModuleHomFunctor M).obj E)) := by
  have : Module.FinitePresentation R M := Module.finitePresentation_of_finite _ _
  have h := isZero_schemeLocalCohomology_hom I M E n
  have h' : IsZero (tilde ((torsionCohomology I (n + 1)).obj ((affineModuleHomFunctor M).obj E))) :=
    (h.of_iso ((schemeLocalCohomology (ExposeII.affineSupportClosed I) (n + 1)).mapIso
      (affineInternalHomIso M E))).of_iso (schemeLocalCohomologyTildeIso I (n + 1) _).symm
  rw [IsZero.iff_id_eq_zero] at h' ⊢
  exact (tilde.functor R).map_injective (((tilde.functor R).map_id _).trans
    (h'.trans ((tilde.functor R).map_zero _ _).symm))

/-- `Extⁿ_Y(X; M~, E~) = 0` for `n > 0`, if `M` is of finite type and `E` injective. -/
theorem isZero_moduleSupportedExt_tilde_of_injective (E : ModuleCat.{u} R) [Injective E] (n : ℕ) :
    IsZero (((schemeSupportedHomAb (tilde M) (ExposeII.affineSupportClosed I)).rightDerived
      (n + 1)).obj (tilde E)) := by
  have : Module.FinitePresentation R M := Module.finitePresentation_of_finite _ _
  let Z := ExposeII.affineSupportClosed I
  let H : (Spec R).Modules ⥤ TopCat.Sheaf AddCommGrpCat.{u} (Spec R) :=
    schemeHomFunctor (tilde M) ⋙ schemeForget (Spec R)
  have hinj : ∀ J : (Spec R).Modules, Injective J →
      (ExposeI.gammaZSectionsFunctor Z ⊤).rightAcyclic (H.obj J) := by
    intro J hJ
    have hfl : TopCat.Sheaf.IsFlasque (H.obj J) := schemeHom_isFlasque_of_injective (tilde M) J
    rw [Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived]
    intro p hp
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    exact ExposeI.derivedGammaZSections_isZero_of_isFlasque Z ⊤ _ m
  have hE : H.rightAcyclic (tilde E) := by
    rw [Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived]
    intro p hp
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    exact ((schemeForget (Spec R)).map_isZero (isZero_schemeExt_tilde_of_injective E m M)).of_iso
      ((ExposeI.rightDerivedPostcomposeIso (schemeHomFunctor (tilde M))
        (schemeForget (Spec R)) (m + 1)).app (tilde E))
  have h₀ : IsZero ((ExposeI.derivedGammaZSections Z ⊤ (n + 1)).obj (H.obj (tilde E))) :=
    (((forget₂ (ModuleCat R) AddCommGrpCat).map_isZero
      (isZero_torsionCohomology_hom I M E n)).of_iso
        (torsionCohomologyIsoDerivedGammaZ I (n + 1) _).symm).of_iso
      ((ExposeI.derivedGammaZSections Z ⊤ (n + 1)).mapIso
        ((schemeForget (Spec R)).mapIso (affineInternalHomIso M E)).symm)
  exact h₀.of_iso
    ((ExposeI.rightDerivedFunctorIso (schemeSupportedHomAbIso (tilde M) Z) (n + 1)).app (tilde E) ≪≫
      Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso H
        (ExposeI.gammaZSectionsFunctor Z ⊤) hinj (tilde E) hE (n + 1))

/-- `Hom(M~, N~) = Hom(M, N)`, as groups, naturally in `N`. -/
def tildeHomAbIso : tilde.functor R ⋙ preadditiveCoyoneda.obj (op (tilde M)) ≅
    affineModuleHomFunctor M ⋙ forget₂ (ModuleCat R) AddCommGrpCat :=
  NatIso.ofComponents
    (fun N => AddEquiv.toAddCommGrpIso
      (((ModuleCat.homLinearEquiv (S := R) (M := M) (N := N)).symm.toAddEquiv.trans
        (AddEquiv.ofBijective ((tilde.functor R).mapAddHom (X := M) (Y := N))
          ⟨(tilde.functor R).map_injective, (tilde.functor R).map_surjective⟩)).symm :
            (tilde M ⟶ tilde N) ≃+ (M →ₗ[R] N)))
    (fun {N N'} a => by
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro (φ : tilde M ⟶ tilde N)
      obtain ⟨ψ, rfl⟩ := (tilde.functor R).map_surjective φ
      let e : ∀ X : ModuleCat.{u} R, (M →ₗ[R] X) ≃+ (tilde M ⟶ tilde X) := fun X =>
        (ModuleCat.homLinearEquiv (S := R) (M := M) (N := X)).symm.toAddEquiv.trans
          (AddEquiv.ofBijective ((tilde.functor R).mapAddHom (X := M) (Y := X))
            ⟨(tilde.functor R).map_injective, (tilde.functor R).map_surjective⟩)
      change (e N').symm ((tilde.functor R).map ψ ≫ (tilde.functor R).map a) =
        a.hom.comp ((e N).symm ((tilde.functor R).map ψ))
      have h₁ : (e N).symm ((tilde.functor R).map ψ) = ψ.hom :=
        (e N).symm_apply_eq.mpr rfl
      have h₂ : (e N').symm ((tilde.functor R).map ψ ≫ (tilde.functor R).map a) = (ψ ≫ a).hom :=
        (e N').symm_apply_eq.mpr ((tilde.functor R).map_comp ψ a).symm
      rw [h₁, h₂]
      rfl)

/-- `Hom_Y(X; M~, N~) = Hom(M, Γ_I N)`, naturally in `N`. -/
def moduleSupportedHomTildeIso :
    tilde.functor R ⋙ schemeSupportedHomAb (tilde M) (ExposeII.affineSupportClosed I) ≅
      supportedHomFunctor I M ⋙ forget₂ (ModuleCat R) AddCommGrpCat :=
  Functor.isoWhiskerLeft (tilde.functor R)
      (moduleSupportedHomFunctorIso (Spec R).ringCatSheaf (tilde M)
        (ExposeII.affineSupportClosed I)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (affineSupportedModuleSheafFunctorIsoTorsion I (IsNoetherian.noetherian I)).symm
      (preadditiveCoyoneda.obj (op (tilde M))) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (ExposeII.powerTorsionFunctor I) (tildeHomAbIso M) ≪≫
    (Functor.associator _ _ _).symm

/-- `Extⁿ_Y(X; M~, N~)`, for `X = Spec R` and `Y = V(I)`, is the group under the `n`-th derived functor of
`N ↦ Hom(M, Γ_I N)`. -/
def moduleSupportedExtTildeIso (n : ℕ) (N : ModuleCat.{u} R) :
    (moduleSupportedExtFunctor (Spec R).ringCatSheaf (tilde M)
        (ExposeII.affineSupportClosed I) n).obj (tilde N) ≅
      (forget₂ (ModuleCat R) AddCommGrpCat).obj (((supportedHomFunctor I M).rightDerived n).obj N) :=
  (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso (tilde.functor R)
      (schemeSupportedHomAb (tilde M) (ExposeII.affineSupportClosed I))
      (fun E hE => by
        have := hE
        rw [Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived]
        intro p hp
        obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
        exact isZero_moduleSupportedExt_tilde_of_injective I M E m) N
      ((Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived _ N).mpr
        fun p hp => by
          obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
          exact isZero_rightDerived_succ_of_preservesHomology (tilde.functor R) m N) n).symm ≪≫
    (ExposeI.rightDerivedFunctorIso (moduleSupportedHomTildeIso I M) n).app N ≪≫
    (ExposeI.rightDerivedPostcomposeIso (supportedHomFunctor I M)
      (forget₂ (ModuleCat R) AddCommGrpCat) n).app N

/-- VI.2.3 b) on an affine scheme `X = Spec R`, `R` noetherian, with `Y = V(I)`, for a module `M` of finite
type and any module `N`: the group `Extⁿ_Y(X; M~, N~)` is the limit of the groups `Extⁿ(M / IᵏM, N)`.

Compared with SGA: `X` is affine, and the isomorphism is not compared with the map `φ` of SGA, except for
`n = 0`. -/
def moduleSupportedExtTildeIsoExtColimit (n : ℕ) (N : ModuleCat.{u} R) :
    (moduleSupportedExtFunctor (Spec R).ringCatSheaf (tilde M)
        (ExposeII.affineSupportClosed I) n).obj (tilde N) ≅
      (forget₂ (ModuleCat R) AddCommGrpCat).obj
        ((ExposeII.extColimitFunctor (ExposeIV.adicQuotientDiagram I M) n).obj N) :=
  moduleSupportedExtTildeIso I M n N ≪≫
    (forget₂ (ModuleCat R) AddCommGrpCat).mapIso ((extColimitIsoRightDerived I M n).app N).symm

end SGA.SGA2.ExposeVI
