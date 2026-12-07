/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXII.ExtFlatBaseChange
import SGA.SGA2.ExposeVI.AffineSupportedExt
import SGA.SGA2.ExposeVII.CoherentExt
import StacksFrontier.AlgebraicGeometry.AssociatedPointPrime.Basic
import StacksFrontier.AlgebraicGeometry.QuasiCoherent.Coherator.GabberSubmodule

/-!
# SGA 2, Exposé XII, proof of 1.3: the stalks of `ℰxtⁿ(F, G)`

Let `X` be locally noetherian and let `F` and `G` be coherent.

* `schemeExtTildeIso`: on `Spec R`, `ℰxtⁿ(M~, N~)` is the sheaf of `Extⁿ_R(M, N)`.
* `subsingleton_stalk_schemeExt_iff`: the stalk of `ℰxtⁿ(F, G)` at `x` vanishes if and only if
  `Extⁿ(F_x, G_x) = 0` over `𝒪_{X,x}`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry TensorProduct

namespace SGA.SGA2.ExposeXII

open SGA.SGA2.ExposeVI
open Stacks.ModuleStalkSpecialization (sectionsStalkModule germₗ isLocalizedModule_germₗ
  isScalarTower_sectionsStalk)

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard

/-- Vanishing of `Extⁿ` is invariant under isomorphisms. -/
theorem subsingleton_ext_of_iso {C : Type*} [Category C] [Abelian C] [HasExt.{u} C] {M M' N N' : C}
    (e : M ≅ M') (e' : N ≅ N') (n : ℕ) (h : Subsingleton (Abelian.Ext.{u} M N n)) :
    Subsingleton (Abelian.Ext.{u} M' N' n) := by
  refine subsingleton_of_forall_eq 0 fun α ↦ ?_
  have h₁ : (Abelian.Ext.mk₀ e.hom).comp (α.comp (Abelian.Ext.mk₀ e'.inv) (add_zero n))
    (zero_add n) = 0 := Subsingleton.elim _ _
  have h₂ := congrArg (fun β ↦ (Abelian.Ext.mk₀ e.inv).comp
    (β.comp (Abelian.Ext.mk₀ e'.hom) (add_zero n)) (zero_add n)) h₁
  simpa [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀_assoc,
    Abelian.Ext.comp_assoc_of_second_deg_zero] using h₂

theorem subsingleton_ext_iff_of_iso {C : Type*} [Category C] [Abelian C] [HasExt.{u} C]
    {M M' N N' : C} (e : M ≅ M') (e' : N ≅ N') (n : ℕ) :
    Subsingleton (Abelian.Ext.{u} M N n) ↔ Subsingleton (Abelian.Ext.{u} M' N' n) :=
  ⟨subsingleton_ext_of_iso e e' n, subsingleton_ext_of_iso e.symm e'.symm n⟩

section Affine

variable {R : CommRingCat.{u}} [IsNoetherianRing R] (M : ModuleCat.{u} R) [Module.Finite R M]

/-- On the spectrum of a noetherian ring, for `M` finite, `ℰxtⁿ(M~, N~)` is the sheaf associated
with the module `Extⁿ_R(M, N)`. -/
def schemeExtTildeIso (n : ℕ) (N : ModuleCat.{u} R) :
    (schemeExt (tilde M) n).obj (tilde N) ≅ tilde (ModuleCat.of R (Abelian.Ext.{u} M N n)) :=
  have : Module.FinitePresentation R M := Module.finitePresentation_of_finite _ _
  let H := affineModuleHomFunctor M
  let e₀ : H ≅ (linearCoyoneda R (ModuleCat.{u} R)).obj (op M) :=
    NatIso.ofComponents
      (fun N ↦ (ModuleCat.homLinearEquiv (S := R) (M := M) (N := N)).symm.toModuleIso)
      (fun _ ↦ rfl)
  let e₁ : tilde.functor R ⋙ schemeHomFunctor (tilde M) ≅ H ⋙ tilde.functor R :=
    (affineInternalHomFunctorIso M).symm
  (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso (tilde.functor R)
      (schemeHomFunctor (tilde M))
      (fun E hE => by
        have := hE
        rw [Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived]
        intro p hp
        obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
        exact isZero_schemeExt_tilde_of_injective E m M) N
      ((Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived _ N).mpr
        fun p hp => by
          obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
          exact isZero_rightDerived_succ_of_preservesHomology (tilde.functor R) m N) n).symm ≪≫
    (ExposeI.rightDerivedFunctorIso e₁ n).app N ≪≫
    (ExposeI.rightDerivedPostcomposeIso H (tilde.functor R) n).app N ≪≫
    (tilde.functor R).mapIso ((ExposeI.rightDerivedFunctorIso e₀ n).app N ≪≫
      (Abelian.Ext.linearCoyonedaRightDerivedEquiv (R := R) M N n).toModuleIso)

end Affine

section Global

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- The module of sections of `F` over the spectrum of an affine open set. -/
abbrev chartModule (F : X.Modules) {U : X.Opens} (hU : IsAffineOpen U) : ModuleCat.{u} Γ(X, U) :=
  (moduleSpecΓFunctor (R := Γ(X, U))).obj (F.restrict hU.fromSpec)

/-- The stalk of a quasi-coherent module is the localization of its module of sections over an
affine open set. -/
def chartStalkEquiv (F : X.Modules) [F.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) {x : X}
    (hx : x ∈ U) :
    letI : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hx).hom.toAlgebra
    X.presheaf.stalk x ⊗[Γ(X, U)] chartModule F hU ≃ₗ[X.presheaf.stalk x] F.presheaf.stalk x :=
  letI := sectionsStalkModule F hx
  letI : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hx).hom.toAlgebra
  haveI := isScalarTower_sectionsStalk F hx
  haveI : IsLocalization.AtPrime (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hx⟩).asIdeal :=
    hU.isLocalization_stalk ⟨x, hx⟩
  haveI : IsLocalizedModule.AtPrime (hU.primeIdealOf ⟨x, hx⟩).asIdeal (germₗ F hx) :=
    isLocalizedModule_germₗ F hU hx
  haveI := IsLocalizedModule.of_linearEquiv_right (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
    (germₗ F hx) (Stacks.AlgebraicGeometry.Coherator.specSectionsEquiv F hU)
  ((isLocalizedModule_iff_isBaseChange (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
    (X.presheaf.stalk x) ((germₗ F hx).comp
      (Stacks.AlgebraicGeometry.Coherator.specSectionsEquiv F hU).toLinearMap)).mp this).equiv

/-- For an affine open `U` of a locally noetherian scheme and `F`, `G` coherent, the sections of
`ℰxtⁿ(F, G)` over `U` are `Extⁿ(F(U), G(U))`. -/
theorem nonempty_chartModule_schemeExt_equiv (F G : X.Modules) [hF : SheafOfModules.IsCoherent F]
    [hG : SheafOfModules.IsCoherent G] (n : ℕ) {U : X.Opens} (hU : IsAffineOpen U) :
    Nonempty (chartModule ((schemeExt F n).obj G) hU ≅
      ModuleCat.of Γ(X, U) (Abelian.Ext.{u} (chartModule F hU) (chartModule G hU) n)) := by
  have hR : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let j := hU.fromSpec
  have hF' := Stacks.AlgebraicGeometry.ReflexiveModules.isCoherent_restrict_of_isOpenImmersion j F hF
  have hG' := Stacks.AlgebraicGeometry.ReflexiveModules.isCoherent_restrict_of_isOpenImmersion j G hG
  have : (F.restrict j).IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent _).1
  have : (G.restrict j).IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent _).1
  have : Module.Finite Γ(X, U) (chartModule F hU) := ExposeVII.finite_coefficients_of_isCoherent _ hF'
  let eF : tilde (chartModule F hU) ≅ F.restrict j := asIso (F.restrict j).fromTildeΓ
  let eG : tilde (chartModule G hU) ≅ G.restrict j := asIso (G.restrict j).fromTildeΓ
  let e : ((schemeExt F n).obj G).restrict j ≅
      tilde (ModuleCat.of Γ(X, U) (Abelian.Ext.{u} (chartModule F hU) (chartModule G hU) n)) :=
    (Scheme.Modules.restrictFunctor j).mapIso ((ExposeVII.schemeClosedExtTopIso F n).app G).symm ≪≫
      (schemeClosedExtRestrictIso j F ⊤ n).app G ≪≫
      (ExposeVII.schemeClosedExtTopIso (F.restrict j) n).app (G.restrict j) ≪≫
      (schemeExtIsoOfIso eF.symm n).app (G.restrict j) ≪≫ (schemeExt _ n).mapIso eG.symm ≪≫
      schemeExtTildeIso (chartModule F hU) n (chartModule G hU)
  exact ⟨(moduleSpecΓFunctor (R := Γ(X, U))).mapIso e ≪≫ (tilde.toTildeΓNatIso.app _).symm⟩

/-- The stalk of `ℰxtⁿ(F, G)` at `x` vanishes if and only if `Extⁿ(F_x, G_x) = 0` over `𝒪_{X,x}`,
for `F` and `G` coherent on a locally noetherian scheme. -/
theorem subsingleton_stalk_schemeExt_iff (F G : X.Modules) [hF : SheafOfModules.IsCoherent F]
    [hG : SheafOfModules.IsCoherent G] (n : ℕ) (x : X) :
    Subsingleton (((schemeExt F n).obj G).presheaf.stalk x) ↔
      Subsingleton (Abelian.Ext.{u} (ModuleCat.of (X.presheaf.stalk x) (F.presheaf.stalk x))
        (ModuleCat.of (X.presheaf.stalk x) (G.presheaf.stalk x)) n) := by
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  have hR : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have hE : SheafOfModules.IsCoherent ((schemeExt F n).obj G) :=
    ExposeVII.schemeExt_isCoherent F G hF hG n
  have : F.IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent _).1
  have : G.IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent _).1
  have : ((schemeExt F n).obj G).IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent _).1
  have hF' := Stacks.AlgebraicGeometry.ReflexiveModules.isCoherent_restrict_of_isOpenImmersion
    hU.fromSpec F hF
  have : (F.restrict hU.fromSpec).IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent _).1
  have : Module.Finite Γ(X, U) (chartModule F hU) := ExposeVII.finite_coefficients_of_isCoherent _ hF'
  let A := X.presheaf.stalk x
  let : Algebra Γ(X, U) A := (X.presheaf.germ U x hx).hom.toAlgebra
  have : IsLocalization.AtPrime A (hU.primeIdealOf ⟨x, hx⟩).asIdeal :=
    hU.isLocalization_stalk ⟨x, hx⟩
  have : Module.Flat Γ(X, U) A := IsLocalization.flat A (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
  obtain ⟨e⟩ := nonempty_chartModule_schemeExt_equiv F G n hU
  let eE := chartStalkEquiv ((schemeExt F n).obj G) hU hx
  let eF := chartStalkEquiv F hU hx
  let eG := chartStalkEquiv G hU hx
  let e' := ModuleCat.extBaseChangeEquiv A (chartModule F hU) (chartModule G hU) n
  rw [← eE.toEquiv.subsingleton_congr,
    (LinearEquiv.baseChange _ A _ _ e.toLinearEquiv).toEquiv.subsingleton_congr,
    e'.toEquiv.subsingleton_congr]
  exact subsingleton_ext_iff_of_iso eF.toModuleIso eG.toModuleIso n

end Global

end SGA.SGA2.ExposeXII
