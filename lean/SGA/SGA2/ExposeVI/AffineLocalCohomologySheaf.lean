/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVI.AffineSupportedExt
import SGA.SGA2.ExposeI.SupportedCohomologyComparison

/-!
# SGA 2, II.4 (4.1): `ℋⁿ_Y(F)` on a noetherian affine scheme

Let `R` be noetherian, `I` an ideal, `Y = V(I)` and `N` an `R`-module. Let `Hⁿ_I(N)` be the `n`-th
derived functor of `N ↦ Γ_I N`, the elements killed by a power of `I` (`torsionCohomology`). Then

* `schemeLocalCohomologyTildeIso`: the module `ℋⁿ_Y(N~)` is the sheaf associated with `Hⁿ_I(N)`;
* `torsionCohomologyIsoDerivedGammaZ`, `torsionCohomologyIsoH_Z`: the abelian group under `Hⁿ_I(N)`
  is `Hⁿ_Y(Spec R, N~)`, in both models of Exposé I.

Together these are II.4 (4.1), `ℋⁿ_Y(F) ≅ (Hⁿ_Y(X, F))~`. SGA takes any ring and `X - Y`
quasi-compact, and an isomorphism of cohomological functors in `F`; here `R` is noetherian and the
isomorphisms are given for each `N` separately.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

namespace SGA.SGA2.ExposeVI

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {R : CommRingCat.{u}} [IsNoetherianRing R] (I : Ideal R)

/-- `Hⁿ_I(N)`: the derived functors of `N ↦ Γ_I N`. -/
def torsionCohomology (I : Ideal R) (n : ℕ) : ModuleCat.{u} R ⥤ ModuleCat.{u} R :=
  (ExposeII.powerTorsionFunctor I).rightDerived n

/-- The sheaf of an injective module is acyclic for `Γ_Z`. -/
theorem rightAcyclic_schemeGammaZ_tilde (Z : Closeds (Spec R)) (E : ModuleCat.{u} R)
    [Injective E] : (schemeGammaZFunctor Z).rightAcyclic ((tilde.functor R).obj E) := by
  have hfl : TopCat.Sheaf.IsFlasque ((schemeForget (Spec R)).obj (tilde E)) :=
    ExposeII.affineTildeAbSheaf_isFlasque_of_injective E
  rw [Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived]
  intro p hp
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  exact isZero_schemeLocalCohomology_succ_of_isFlasque Z m _ hfl

/-- **II.4 (4.1), sheaf form**: for `R` noetherian and `Y = V(I)`, the module `ℋⁿ_Y(N~)` is the
sheaf associated with `Hⁿ_I(N)`. -/
def schemeLocalCohomologyTildeIso (n : ℕ) (N : ModuleCat.{u} R) :
    (schemeLocalCohomology (ExposeII.affineSupportClosed I) n).obj (tilde N) ≅
      tilde ((torsionCohomology I n).obj N) :=
  let e : tilde.functor R ⋙ schemeGammaZFunctor (ExposeII.affineSupportClosed I) ≅
      ExposeII.powerTorsionFunctor I ⋙ tilde.functor R :=
    (affineSupportedModuleSheafFunctorIsoTorsion I (IsNoetherian.noetherian I)).symm
  (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso (tilde.functor R)
      (schemeGammaZFunctor (ExposeII.affineSupportClosed I))
      (fun E hE => have := hE; rightAcyclic_schemeGammaZ_tilde _ E) N
      ((Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived _ N).mpr
        fun p hp => by
          obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
          exact isZero_rightDerived_succ_of_preservesHomology (tilde.functor R) m N) n).symm ≪≫
    (ExposeI.rightDerivedFunctorIso e n).app N ≪≫
    (ExposeI.rightDerivedPostcomposeIso (ExposeII.powerTorsionFunctor I) (tilde.functor R) n).app N

instance : (ExposeII.affineTildeAbFunctor (R := R)).Additive :=
  inferInstanceAs (tilde.functor R ⋙ schemeForget (Spec R)).Additive

instance : PreservesFiniteLimits (ExposeII.affineTildeAbFunctor (R := R)) :=
  inferInstanceAs (PreservesFiniteLimits (tilde.functor R ⋙ schemeForget (Spec R)))

instance : PreservesFiniteColimits (ExposeII.affineTildeAbFunctor (R := R)) :=
  inferInstanceAs (PreservesFiniteColimits (tilde.functor R ⋙ schemeForget (Spec R)))

instance : (ExposeII.affineTildeAbFunctor (R := R)).PreservesHomology :=
  Functor.preservesHomologyOfExact _

/-- Global sections of `N~` supported in `V(I)` are the elements killed by a power of `I`,
naturally in `N`. -/
def powerTorsionGammaZNatIso :
    ExposeII.powerTorsionFunctor I ⋙ forget₂ (ModuleCat R) AddCommGrpCat ≅
      ExposeII.affineTildeAbFunctor ⋙
        ExposeI.gammaZSectionsFunctor (ExposeII.affineSupportClosed I) ⊤ :=
  NatIso.ofComponents
    (fun N => (ExposeII.powerTorsionEquivGammaZ N I (IsNoetherian.noetherian I)).toAddCommGrpIso)
    (fun {N N'} f => by
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro x
      apply Subtype.ext
      exact (ConcreteCategory.congr_hom (tilde.toOpen_map_app f ⊤) x.val).symm)

/-- **II.4 (4.1), group form**: the abelian group under `Hⁿ_I(N)` is the derived functor `Hⁿ_Y` of
supported sections (Exposé I) of `N~`. -/
def torsionCohomologyIsoDerivedGammaZ (n : ℕ) (N : ModuleCat.{u} R) :
    (forget₂ (ModuleCat R) AddCommGrpCat).obj ((torsionCohomology I n).obj N) ≅
      (ExposeI.derivedGammaZSections (ExposeII.affineSupportClosed I) ⊤ n).obj
        (ExposeII.affineTildeAbSheaf N) :=
  ((ExposeI.rightDerivedPostcomposeIso (ExposeII.powerTorsionFunctor I)
      (forget₂ (ModuleCat R) AddCommGrpCat) n).app N).symm ≪≫
    (ExposeI.rightDerivedFunctorIso (powerTorsionGammaZNatIso I) n).app N ≪≫
    Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso ExposeII.affineTildeAbFunctor
      (ExposeI.gammaZSectionsFunctor (ExposeII.affineSupportClosed I) ⊤)
      (fun E hE => by
        have := hE
        have : TopCat.Sheaf.IsFlasque (ExposeII.affineTildeAbFunctor.obj E) :=
          ExposeII.affineTildeAbSheaf_isFlasque_of_injective E
        rw [Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived]
        intro p hp
        obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
        exact ExposeI.derivedGammaZSections_isZero_of_isFlasque _ ⊤ _ m) N
      ((Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived _ N).mpr
        fun p hp => by
          obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
          exact isZero_rightDerived_succ_of_preservesHomology ExposeII.affineTildeAbFunctor m N) n

/-- **II.4 (4.1), group form, `Ext` model**: the abelian group under `Hⁿ_I(N)` is
`Hⁿ_Y(Spec R, N~)`, with `H_Z` the `Ext` model of I.2.3 bis. -/
def torsionCohomologyIsoH_Z (n : ℕ) (N : ModuleCat.{u} R) :
    (forget₂ (ModuleCat R) AddCommGrpCat).obj ((torsionCohomology I n).obj N) ≅
      (Abelian.extFunctorObj
        (ExposeI.zZX_closed (ExposeII.affineSupportClosed I)) n).obj
          (ExposeII.affineTildeAbSheaf N) :=
  torsionCohomologyIsoDerivedGammaZ I n N ≪≫
    (ExposeI.derivedGammaZSectionsIsoH_Z (ExposeII.affineSupportClosed I) n).app _

end SGA.SGA2.ExposeVI
