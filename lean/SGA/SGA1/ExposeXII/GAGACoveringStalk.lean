/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.CoveringAlgebra
import SGA.SGA1.ExposeXII.MorphismComparison
import SGA.Foundations.Analytic.CoveringModuleFinite
import SGA.Foundations.Analytic.ModulesBaseChangeStalk
import SGA.Foundations.CommAlg.FiniteEtaleOfSplitting
import StacksFrontier.AlgebraicGeometry.Scheme.Points.ModuleStalkSpecialization

/-!
# SGA 1, Exposé XII, 4.6: the local splitting of the algebra of a finite covering

Let `X` be a separated `ℂ`-scheme locally of finite type, `E → X(ℂ)` a finite covering with algebra
`𝒜 = p_* p⁻¹ 𝒪_{X^an}`, `F` a quasi-coherent `𝒪_X`-module and `θ : F^an ≅ 𝒜`. For an affine open
`U = Spec A` of `X` and `x ∈ φ⁻¹(U)`, with `B = 𝒪_{X^an,x}`:
`B ⊗_A Γ(U, F) ≅ B ⊗_{𝒪_{X,φ(x)}} F_{φ(x)} ≅ (F^an)_x ≅ 𝒜_x ≅ B^{p⁻¹(x)}`, the composite being
`b ⊗ s ↦ (b · θ(φ^* s)(t))_{t ∈ p⁻¹(x)}` (`isBaseChange_coveringGermAt`; packaged as
`coveringLocalSplitting`, a `LinearMap.LocalSplitting` of `coveringSectionMap θ U` at the prime
of `φ(x)`). The steps:
quasi-coherence on the affine `U` (Stacks, `isLocalizedModule_germₗ`), the stalks of an inverse
image (`pullbackStalkLinearEquiv`), and the stalks of `𝒜` (`exists_coveringStalkEquiv`). `B` is flat
over `A` (`IsComparisonHom.flat`, XII.2.1) and local over `𝒪_{X,φ(x)}`.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry TensorProduct

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

open LocallyRingedSpace LocallyRingedSpace.Modules

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))] {E : TopCat.FiniteCovering (TopCat.of (SchemePoints ℂ X))}

/-- The structure map `Γ(X, U) → 𝒪_{X^an,x}` of `stalkAlgebra` factors as
`Γ(X, U) → 𝒪_{X,φ(x)} → 𝒪_{X^an,x}` (germ, then the stalk map of `φ`). -/
lemma toScheme_c_app_comp_germ (U : X.Opens) (x : analyticSpace X) (hx : x ∈ analyticOpen U) :
    (toScheme X).c.app (op U) ≫ (analyticSpace X).presheaf.germ (analyticOpen U) x hx =
      X.presheaf.germ U ((toScheme X).base x) hx ≫ (toScheme X).stalkMap x :=
  (LocallyRingedSpace.stalkMap_germ (toScheme X) U x hx).symm

/-- For an affine open `U = Spec A` and `x ∈ φ⁻¹(U)`, `𝒪_{X^an,x}` is flat over `A`:
`A → 𝒪_{X,φ(x)}` is a localization and `𝒪_{X,φ(x)} → 𝒪_{X^an,x}` is flat (XII.2.1,
`isComparison_toScheme`). -/
lemma flat_stalkAlgebra {U : X.Opens} (hU : IsAffineOpen U) {x : analyticSpace X}
    (hx : x ∈ analyticOpen U) :
    letI := stalkAlgebra U x hx
    Module.Flat Γ(X, U) ((analyticSpace X).presheaf.stalk x) := by
  let y := (toScheme X).base x
  let : Algebra Γ(X, U) (X.presheaf.stalk y) := (X.presheaf.germ U y hx).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk y) (hU.primeIdealOf ⟨y, hx⟩).asIdeal :=
    hU.isLocalization_stalk _
  have h₁ : (X.presheaf.germ U y hx).hom.Flat :=
    IsLocalization.flat (X.presheaf.stalk y) (hU.primeIdealOf ⟨y, hx⟩).asIdeal.primeCompl
  have h := h₁.comp (isComparison_toScheme.isComparisonHom x).flat
  rw [← CommRingCat.hom_comp, ← toScheme_c_app_comp_germ] at h
  exact h

/-- For an affine open `U = Spec A` and `x ∈ φ⁻¹(U)`, the elements of the prime of `φ(x)` in `A`
go to the maximal ideal of `𝒪_{X^an,x}` (`𝒪_{X,φ(x)} = A_𝔭` and `φ` is a local morphism). -/
lemma algebraMap_mem_maximalIdeal {U : X.Opens} (hU : IsAffineOpen U) {x : analyticSpace X}
    (hx : x ∈ analyticOpen U) (a : Γ(X, U))
    (ha : a ∈ (hU.primeIdealOf ⟨(toScheme X).base x, hx⟩).asIdeal) :
    letI := stalkAlgebra U x hx
    algebraMap Γ(X, U) ((analyticSpace X).presheaf.stalk x) a ∈
      IsLocalRing.maximalIdeal ((analyticSpace X).presheaf.stalk x) := by
  let y := (toScheme X).base x
  let : Algebra Γ(X, U) (X.presheaf.stalk y) := (X.presheaf.germ U y hx).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk y) (hU.primeIdealOf ⟨y, hx⟩).asIdeal :=
    hU.isLocalization_stalk _
  have hy : X.presheaf.germ U y hx a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk y) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ _ a).mpr ha
  change ((toScheme X).c.app (op U) ≫ (analyticSpace X).presheaf.germ (analyticOpen U) x hx) a ∈ _
  rw [toScheme_c_app_comp_germ, CommRingCat.comp_apply]
  exact map_nonunit ((toScheme X).stalkMap x).hom _ hy

-- The `𝒪_{X,y}`-module structure of `(F^an)_x` used by `pullbackStalkLinearEquiv` is only found
-- by instance search with this option (as in `ModulesStalk.lean`).
set_option backward.isDefEq.respectTransparency false in
/-- XII.4.6, XII.5.1: for a quasi-coherent `F`, `θ : F^an ≅ 𝒜`, an affine open `U = Spec A` and
`x ∈ φ⁻¹(U)`, the map `Γ(U, F) → 𝒪_{X^an,x}^{p⁻¹(x)}`, `s ↦ (θ(φ^* s)(t))_t`, is a base change
along `A → B = 𝒪_{X^an,x}`: the composite of `Γ(U, F) → F_{φ(x)}` (a localization, `F`
quasi-coherent: Stacks `isLocalizedModule_germₗ`), `F_{φ(x)} → B ⊗ F_{φ(x)} ≅ (F^an)_x`
(`pullbackStalkLinearEquiv`), the stalk of `θ` at `x` and `𝒜_x ≅ B^{p⁻¹(x)}`
(`exists_coveringStalkEquiv`). -/
theorem isBaseChange_coveringGermAt (F : X.Modules) [F.IsQuasicoherent]
    (θ : (analytification X).obj F ≅ coveringAlgebra E) {U : X.Opens} (hU : IsAffineOpen U)
    {x : analyticSpace X} (hx : x ∈ analyticOpen U) :
    letI := stalkAlgebra U x hx
    IsBaseChange ((analyticSpace X).presheaf.stalk x)
      (LinearMap.pi fun t ↦ (coveringGermAt E U hx t).toLinearMap ∘ₗ
        coveringSectionMap θ.hom U) := by
  let B := (analyticSpace X).presheaf.stalk x
  let := stalkAlgebra U x hx
  let y := (toScheme X).base x
  have hy : y ∈ U := hx
  -- `Γ(U, F) → F_y` is the base change along the localization `A → 𝒪_{X,y}`.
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
  -- `F_y → (F^an)_x = B ⊗ F_y` is the base change along `𝒪_{X,y} → B`.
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
  -- `(F^an)_x ≅ 𝒜_x ≅ B^{p⁻¹(x)}`.
  obtain ⟨L, hL⟩ := exists_coveringStalkEquiv (coveringMap E) (isCoveringMap_coveringMap E)
    (finite_coveringMap_preimage E) x
  let Θ : P ≃ₗ[B] (coveringAlgebra E).presheaf.stalk x :=
    ((Modules.stalkFunctor x).mapIso θ).toLinearEquiv
  refine (IsBaseChange.iff_of_equiv_comm (LinearEquiv.refl _ _) (Θ ≪≫ₗ L) ?_).mp
    (hbc₁.comp hbc₂)
  refine LinearMap.ext fun s ↦ ?_
  have h : e.symm (1 ⊗ₜ F.presheaf.germ U y hy s) =
      ((pullback (toScheme X)).obj F).presheaf.germ (analyticOpen U) x hx
        (((pullbackPushforwardAdjunction (toScheme X)).unit.app F).val.app (op U) s) := by
    rw [LinearEquiv.symm_apply_eq]
    exact (pullbackStalkLinearEquiv_germ_unit (toScheme X) F x U hy s).symm
  change _ = L (Θ (e.symm (1 ⊗ₜ F.presheaf.germ U y hy s)))
  rw [h]
  exact ((congrArg L (Modules.stalkMap_germ θ.hom x (analyticOpen U) hx _)).trans
    (hL (analyticOpen U) hx _)).symm

/-- XII.4.6, XII.5.1: for `θ : F^an ≅ 𝒜`, an affine open `U = Spec A` and `x ∈ φ⁻¹(U)`, the map
`Γ(U, F) → 𝒜(φ⁻¹(U))` splits at the prime of `φ(x)` over `B = 𝒪_{X^an,x}`:
`B ⊗_A Γ(U, F) → B^{p⁻¹(x)}`, `b ⊗ s ↦ (b · θ(φ^* s)(t))_t`, is bijective. -/
def coveringLocalSplitting (F : X.Modules) [F.IsQuasicoherent]
    (θ : (analytification X).obj F ≅ coveringAlgebra E) {U : X.Opens} (hU : IsAffineOpen U)
    {x : analyticSpace X} (hx : x ∈ analyticOpen U) :
    LinearMap.LocalSplitting (coveringSectionMap θ.hom U)
      (hU.primeIdealOf ⟨(toScheme X).base x, hx⟩).asIdeal where
  B := (analyticSpace X).presheaf.stalk x
  algebra := stalkAlgebra U x hx
  flat := flat_stalkAlgebra hU hx
  algebraMap_mem := algebraMap_mem_maximalIdeal hU hx
  T := coveringMap E ⁻¹' {x}
  fintype := (finite_coveringMap_preimage E x).fintype
  γ := coveringGermAt E U hx
  bijective := isBaseChange_coveringGermAt F θ hU hx

end AnalyticGluing

end SGA.SGA1.ExposeXII
