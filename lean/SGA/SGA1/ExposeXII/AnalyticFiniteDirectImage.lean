/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.AnalyticFiniteFiber
import SGA.SGA1.ExposeXII.FiniteAnalyticHomExt
import SGA.SGA1.ExposeXII.GAGACoveringStalk
import SGA.SGA1.ExposeXII.GAGAValues
import SGA.Foundations.Analytic.FiberPushoutOpenImmersion
import SGA.Foundations.Analytic.ModulesDirectImageComparison
import StacksFrontier.AlgebraicGeometry.AffinePushforward.Basic
import StacksFrontier.AlgebraicGeometry.AffineQcohPushforward.Basic

/-!
# SGA 1, Exposé XII, 4.6: `(f_* 𝒪_{X'})^an ≅ (f^an)_* 𝒪_{X'^an}` for `f` finite

Let `f : X' → X` be a finite `ℂ`-morphism of separated `ℂ`-schemes locally of finite type, and
`φ : X^an → X`, `φ' : X'^an → X'` the comparison morphisms. The *direct image comparison*
`θ_f : (f_* 𝒪_{X'})^an = φ^* f_* 𝒪_{X'} ⟶ (f^an)_* 𝒪_{X'^an}` is the adjoint of
`f_* (φ'^♯) : f_* 𝒪_{X'} → f_* φ'_* 𝒪_{X'^an} = φ_* (f^an)_* 𝒪_{X'^an}`
(`LocallyRingedSpace.Modules.directImageComparison (analyticMap_toScheme f)`); it is an isomorphism
(`AnalyticGluing.isIso_directImageComparison_analyticMap`). This is the comparison used in SGA's
proof of XII.4.6 (finite case).

The proof is stalkwise (`LocallyRingedSpace.Modules.isIso_directImageComparison`). At
`x ∈ φ⁻¹(U)`, `U = Spec A` an affine open of `X`, `B = Γ(f⁻¹ U, 𝒪_{X'})`:
* the source stalk is `𝒪_{X^an,x} ⊗_A B` (quasi-coherence of `f_* 𝒪_{X'}`, Stacks 02KG, and the
  stalks of an inverse image; `AnalyticGluing.isBaseChangePullbackUnitGerm_toScheme`, for every
  quasi-coherent `𝒪_X`-module);
* the target stalk is `∏_{f^an(y) = x} 𝒪_{X'^an,y}` (`f^an` is finite, `X'^an` Hausdorff);
* `𝒪_{X^an,x} ⊗_A B ≅ ∏_{f^an(y) = x} 𝒪_{X'^an,y}`
  (`AnalyticGluing.isPushout_fiberSectionGerms_analyticMap`): the affine case
  `AffineAnalytification.isFiberPushout_affineAnalytificationMap` (Weierstrass division) moved to
  `X^an` through the charts `U^an ⊆ X^an`, `(f⁻¹ U)^an ⊆ X'^an`
  (`LocallyRingedSpace.isPushout_fiberStalkMap_of_isOpenImmersion`); on the charts the sections
  `A → Γ(U^an, 𝒪)` are the analytic functions defined by `A`
  (`AnalyticGluing.stalkMap_ι_germ_toScheme`).
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry AnalyticGeometry

namespace SGA.SGA1.ExposeXII

namespace AffineAnalytification

variable {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FinitePresentation ℂ A]

variable (A) in
/-- On global sections, `φ : Spec(A)^an → Spec A` sends `a ∈ A` to the analytic function
`affineSections ℂ A a` it defines. -/
lemma affineToSpec_c_app_top_ΓSpecIso_inv (a : A) :
    (affineToSpec ℂ A).c.app (op ⊤) ((Scheme.ΓSpecIso (.of A)).inv a) =
      affineSections ℂ A a := by
  have h := congrArg (fun f ↦ f.hom a)
    (Spec_Γ_naturality (CommRingCat.ofHom (presentationEquiv ℂ A).symm.toRingHom))
  change (toSpec (presentationPolys ℂ A)).c.app (op ⊤)
    ((Spec.locallyRingedSpaceMap (CommRingCat.ofHom (presentationEquiv ℂ A).symm.toRingHom)).c.app
      (op ⊤) ((Scheme.ΓSpecIso (.of A)).inv a)) = _
  erw [← h]
  exact toSpec_c_app_top_ΓSpecIso_inv _ _

end AffineAnalytification

namespace AnalyticGluing

open AffineAnalytification SchemePoints LocallyRingedSpace.Modules

attribute [local instance] sectionsAlgebra finitePresentation_sections

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))]

/-- On the chart `U^an ⊆ X^an` of an affine open `U`, the germ of `φ^♯ a` (`a ∈ Γ(X, U)`) is the
germ of the analytic function `affineSections ℂ Γ(X, U) a` defined by `a`. -/
lemma stalkMap_ι_germ_toScheme (U : X.affineOpens) (z : chart X U)
    (hz : (ι U).base z ∈ analyticOpen (U : X.Opens)) (a : Γ(X, U)) :
    (ι U).stalkMap z ((analyticSpace X).presheaf.germ (analyticOpen (U : X.Opens)) ((ι U).base z)
      hz ((toScheme X).c.app (op (U : X.Opens)) a)) =
      (chart X U).presheaf.germ ⊤ z trivial (affineSections ℂ Γ(X, U) a) := by
  rw [← LocallyRingedSpace.stalkMap_germ_apply (toScheme X) (U : X.Opens) _ hz a,
    ← CommRingCat.comp_apply, ← LocallyRingedSpace.stalkMap_comp]
  have key : ∀ (k₁ k₂ : chart X U ⟶ X.toLocallyRingedSpace) (_ : k₁ = k₂)
      (h₁ : k₁.base z ∈ (U : X.Opens)) (h₂ : k₂.base z ∈ (U : X.Opens)),
      k₁.stalkMap z (X.presheaf.germ (U : X.Opens) _ h₁ a) =
        k₂.stalkMap z (X.presheaf.germ (U : X.Opens) _ h₂ a) := by
    rintro k _ rfl _ _
    rfl
  have hz' : (chartToScheme U).base z ∈ (U : X.Opens) := by
    rw [← ι_toScheme]
    exact hz
  refine (key _ _ (ι_toScheme U) hz hz').trans ?_
  have hp : (fromSpecLRS U).base ((affineToSpec ℂ Γ(X, U)).base z) ∈ (U : X.Opens) := hz'
  refine (congrArg (fun φ ↦ φ.hom (X.presheaf.germ (U : X.Opens) _ hp a))
    (LocallyRingedSpace.stalkMap_comp (affineToSpec ℂ Γ(X, U)) (fromSpecLRS U) z)).trans ?_
  change (affineToSpec ℂ Γ(X, U)).stalkMap z ((fromSpecLRS U).stalkMap
    ((affineToSpec ℂ Γ(X, U)).base z) (X.presheaf.germ (U : X.Opens) _ hp a)) = _
  rw [LocallyRingedSpace.stalkMap_germ_apply (fromSpecLRS U) (U : X.Opens) _ hp a]
  change (affineToSpec ℂ Γ(X, U)).stalkMap z ((Spec (.of Γ(X, U))).presheaf.germ _ _ _
    ((isAffineOpen U).fromSpec.app (U : X.Opens) a)) = _
  rw [IsAffineOpen.fromSpec_app_self_apply]
  erw [TopCat.Presheaf.germ_res_apply]
  refine (LocallyRingedSpace.stalkMap_germ_apply (affineToSpec ℂ Γ(X, U)) ⊤ z trivial _).trans ?_
  exact congrArg _ (affineToSpec_c_app_top_ΓSpecIso_inv Γ(X, U) a)

-- The `𝒪_{X,y}`-module structure of `(F^an)_x` used by `pullbackStalkLinearEquiv` is only found
-- by instance search with this option (as in `GAGACoveringStalk.lean`).
set_option backward.isDefEq.respectTransparency false in
/-- For a quasi-coherent `F`, an affine open `U = Spec A` of `X` and `x ∈ φ⁻¹(U)`, the map
`Γ(U, F) → (F^an)_x`, `s ↦ (φ^* s)_x`, is a base change along `A → 𝒪_{X^an,x}`:
`(F^an)_x = 𝒪_{X^an,x} ⊗_{𝒪_{X,φ x}} F_{φ x}` and `F_{φ x} = 𝒪_{X,φ x} ⊗_A Γ(U, F)`. -/
theorem isBaseChangePullbackUnitGerm_toScheme (F : X.Modules) [F.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) {x : analyticSpace X} (hx : x ∈ analyticOpen U) :
    IsBaseChangePullbackUnitGerm (toScheme X) F x U hx := by
  let B := (analyticSpace X).presheaf.stalk x
  let := stalkAlgebra U x hx
  let y := (toScheme X).base x
  have hy : y ∈ U := hx
  let : Algebra Γ(X, U) (X.presheaf.stalk y) := (X.presheaf.germ U y hy).hom.toAlgebra
  let : Algebra (X.presheaf.stalk y) B := ((toScheme X).stalkMap x).hom.toAlgebra
  have : IsScalarTower Γ(X, U) (X.presheaf.stalk y) B := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom (toScheme_c_app_comp_germ U x hx))
  let := Stacks.ModuleStalkSpecialization.stalkModule F y
  let := Stacks.ModuleStalkSpecialization.sectionsStalkModule F hy
  have := Stacks.ModuleStalkSpecialization.isScalarTower_sectionsStalk F hy
  have : IsLocalization.AtPrime (X.presheaf.stalk y) (hU.primeIdealOf ⟨y, hy⟩).asIdeal :=
    hU.isLocalization_stalk ⟨y, hy⟩
  have hbc₁ : IsBaseChange (X.presheaf.stalk y) (Stacks.ModuleStalkSpecialization.germₗ F hy) :=
    (isLocalizedModule_iff_isBaseChange (hU.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl _ _).mp
      (Stacks.ModuleStalkSpecialization.isLocalizedModule_germₗ F hU hy)
  let P := ((pullback (toScheme X)).obj F).presheaf.stalk x
  let : Module (X.presheaf.stalk y) P := Module.compHom P ((toScheme X).stalkMap x).hom
  let : Module Γ(X, U) P := Module.compHom P (algebraMap Γ(X, U) B)
  have : IsScalarTower (X.presheaf.stalk y) B P := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower Γ(X, U) B P := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower Γ(X, U) (X.presheaf.stalk y) P := IsScalarTower.to₁₂₄ _ _ B _
  let e := pullbackStalkLinearEquiv x (toScheme X) F
  let g : F.presheaf.stalk y →ₗ[X.presheaf.stalk y] P :=
    (e.symm.toLinearMap.restrictScalars (X.presheaf.stalk y)) ∘ₗ
      (TensorProduct.mk (X.presheaf.stalk y) B (F.presheaf.stalk y) 1)
  have hbc₂ : IsBaseChange B g := IsBaseChange.of_equiv e.symm fun _ ↦ rfl
  have hbc := hbc₁.comp hbc₂
  have heq : (g.restrictScalars Γ(X, U)) ∘ₗ Stacks.ModuleStalkSpecialization.germₗ F hy =
      pullbackUnitGerm (toScheme X) F x U hx := by
    refine LinearMap.ext fun s ↦ ?_
    change e.symm (1 ⊗ₜ F.presheaf.germ U y hy s) = _
    rw [LinearEquiv.symm_apply_eq]
    exact (pullbackStalkLinearEquiv_germ_unit (toScheme X) F x U hy s).symm
  unfold IsBaseChangePullbackUnitGerm
  rw [← heq]
  exact hbc

variable {X' : Scheme.{0}} [X'.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X' ↘ Spec (.of ℂ))]
  [IsSeparated (X' ↘ Spec (.of ℂ))] (f : X' ⟶ X) [f.IsOver (Spec (.of ℂ))]

/-- The points of `X'^an` over the chart `U^an` of an affine open `U ⊆ X` lie in the chart
`(f⁻¹ U)^an`, for `f` affine. -/
lemma mem_range_ι_preimage [IsAffineHom f] {U : X.Opens} (hU : IsAffineOpen U)
    (y : analyticSpace X') (hy : (analyticMap f).base y ∈ Set.range (ι ⟨U, hU⟩).base) :
    y ∈ Set.range (ι ⟨f ⁻¹ᵁ U, hU.preimage f⟩).base := by
  obtain ⟨z, hz⟩ := hy
  have h₁ : f.base ((toScheme X').base y) = (toScheme X).base ((analyticMap f).base y) :=
    (congrArg (fun k : analyticSpace X' ⟶ X.toLocallyRingedSpace ↦ k.base y)
      (analyticMap_toScheme f)).symm
  have h₂ : (toScheme X).base ((ι ⟨U, hU⟩).base z) = (chartToScheme ⟨U, hU⟩).base z := by
    rw [← ι_toScheme]
    rfl
  have hp : (toScheme X').base y ∈ closedPoints X' ∩ ((f ⁻¹ᵁ U : X'.Opens) : Set X') := by
    refine ⟨?_, ?_⟩
    · rw [← range_toScheme_base]
      exact ⟨y, rfl⟩
    · change f.base ((toScheme X').base y) ∈ U
      rw [h₁, ← hz, h₂]
      exact chartToScheme_base_mem _ z
  obtain ⟨w, hw⟩ := closedPoints_inter_subset_range_chartToScheme_base ⟨f ⁻¹ᵁ U, hU.preimage f⟩ hp
  refine ⟨w, injective_toScheme_base ?_⟩
  have h₃ : (toScheme X').base ((ι ⟨f ⁻¹ᵁ U, hU.preimage f⟩).base w) =
      (chartToScheme ⟨f ⁻¹ᵁ U, hU.preimage f⟩).base w := by
    rw [← ι_toScheme]
    rfl
  rw [h₃, hw]

/-- **XII.4.6, finite case, the stalks of `(f^an)_* 𝒪_{X'^an}`**: for `f : X' → X` finite, an
affine open `U = Spec A` of `X`, `B = Γ(f⁻¹ U, 𝒪_{X'})` and `x ∈ φ⁻¹(U) ⊆ X^an`, the square
`A → B → ∏_{f^an(y) = x} 𝒪_{X'^an,y}`, `A → 𝒪_{X^an,x} → ∏_{f^an(y) = x} 𝒪_{X'^an,y}` (maps
`φ^♯`, `φ'^♯` followed by germs, and the stalk maps of `f^an`) is a pushout:
`𝒪_{X^an,x} ⊗_A B ≅ ∏_{f^an(y) = x} 𝒪_{X'^an,y}`. -/
theorem isPushout_fiberSectionGerms_analyticMap [IsFinite f] {U : X.Opens} (hU : IsAffineOpen U)
    {x : analyticSpace X} (hx : x ∈ analyticOpen U) :
    IsPushout (f.toLRSHom.c.app (op U))
      ((toScheme X).c.app (op U) ≫ (analyticSpace X).presheaf.germ (analyticOpen U) x hx)
      (fiberSectionGerms (analyticMap_toScheme f) x U hx)
      (LocallyRingedSpace.fiberStalkMap (analyticMap f) x) := by
  let Ua : X.affineOpens := ⟨U, hU⟩
  let U'a : X'.affineOpens := ⟨f ⁻¹ᵁ U, hU.preimage f⟩
  have e : (U'a : X'.Opens) ≤ f ⁻¹ᵁ (Ua : X.Opens) := le_rfl
  obtain ⟨z, rfl⟩ := exists_ι_base_eq Ua x hx
  have hfin : (appLEAlgHom (K := ℂ) f e).Finite := by
    change (f.appLE U (f ⁻¹ᵁ U) e).hom.Finite
    rw [← Scheme.Hom.app_eq_appLE]
    exact f.finite_app U hU
  have : Algebra.FinitePresentation ℂ Γ(X, U) := finitePresentation_sections X Ua
  have : Algebra.FinitePresentation ℂ Γ(X', f ⁻¹ᵁ U) := finitePresentation_sections X' U'a
  have h := isFiberPushout_affineAnalytificationMap (appLEAlgHom (K := ℂ) f e) hfin z
  have hβ : CommRingCat.ofHom (appLEAlgHom (K := ℂ) f e).toRingHom = f.toLRSHom.c.app (op U) := by
    refine CommRingCat.hom_ext (RingHom.ext fun a ↦ ?_)
    change f.appLE U (f ⁻¹ᵁ U) e a = f.app U a
    rw [Scheme.Hom.app_eq_appLE]
  rw [hβ] at h
  refine LocallyRingedSpace.isPushout_fiberStalkMap_of_isOpenImmersion (c := chartHom f e)
    (ι_analyticMap f e) (fun y hy ↦ mem_range_ι_preimage f hU y hy) h _ _ (fun r ↦ ?_)
    (fun w hw s ↦ ?_)
  · exact stalkMap_ι_germ_toScheme Ua z hx r
  · exact stalkMap_ι_germ_toScheme U'a w _ s

/-- **XII.4.6, finite case: `(f_* 𝒪_{X'})^an ≅ (f^an)_* 𝒪_{X'^an}`.** For a finite `ℂ`-morphism
`f : X' → X` of separated `ℂ`-schemes locally of finite type, the direct image comparison
`θ_f : φ^* (f_* 𝒪_{X'}) ⟶ (f^an)_* 𝒪_{X'^an}` (the adjoint of `f_* (φ'^♯)`) is an isomorphism. -/
theorem isIso_directImageComparison_analyticMap [IsFinite f] :
    IsIso (directImageComparison (analyticMap_toScheme f)) := by
  have : T2Space (analyticSpace X').toPresheafedSpace := t2Space_analyticSpace
  refine isIso_directImageComparison _ (isFiniteMap_analyticMap f).1.isClosedMap
    (isFiniteMap_analyticMap f).2 fun x ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ ((toScheme X).base x)) isOpen_univ
  have hx : x ∈ analyticOpen U := hxU
  refine ⟨U, hx, ?_, isPushout_fiberSectionGerms_analyticMap f hU hx⟩
  have : ((Scheme.Modules.pushforward f).obj
      (SheafOfModules.unit X'.ringCatSheaf)).IsQuasicoherent :=
    have : (SheafOfModules.unit X'.ringCatSheaf).IsQuasicoherent :=
      Stacks.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit X'
    Stacks.AlgebraicGeometry.AffinePushforward.pushforward_isQuasicoherent_of_isAffineHom f _
  exact isBaseChangePullbackUnitGerm_toScheme
    ((Scheme.Modules.pushforward f).obj (SheafOfModules.unit X'.ringCatSheaf)) hU hx

end AnalyticGluing

end SGA.SGA1.ExposeXII
