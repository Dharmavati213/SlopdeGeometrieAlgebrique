/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXI.FormalPicard
import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.CohomologyBridge
import StacksFrontier.AlgebraicGeometry.AmpleSectionConnected.NegativeTwist
import StacksFrontier.AlgebraicGeometry.ClosedImmersionCohomology.GlobalSheafCohomology
import StacksFrontier.AlgebraicGeometry.ClosedImmersionCohomology.OverField
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeExactSequenceTwist
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemePower
import StacksFrontier.AlgebraicGeometry.FormalGeometry.SectionRingChartTower
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.ThickeningAffineFirstOrder
import StacksFrontier.AlgebraicGeometry.Thickenings.IdealSheafCohomologyTransfer
import SGA.SGA2.ExposeXI.FormalPicardComparison

/-!
# The cohomology of the layers `ℐⁿ⁺¹/ℐⁿ⁺²`

Let `Y` be a closed subscheme of `X` with ideal `ℐ`, and `Y_n = V(ℐⁿ⁺¹)`. The condition
`LayerCohomologyVanishes Y n i` of SGA 2 XI says that the `i`-th cohomology of the ideal of `Y_n` in
`Y_{n+1}` vanishes. This file restates it in terms of modules:

* `nonempty_layerKernel_iso`: the kernel of `𝒪_{Y_{n+1}} → 𝒪_{Y_n}` (on `X`) is the direct image of
  the restriction to `Y` of the ideal `ℐⁿ⁺¹`;
* `layerCohomologyVanishes_iff`: over a field, `LayerCohomologyVanishes Y n i` iff the restriction
  of `ℐⁿ⁺¹` to `Y` has vanishing `Hⁱ`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace SGA.SGA2.ExposeXII

open SGA.SGA2.ExposeXI
open Stacks.Coherent (idealPowerStageSucc idealPowerStageSucc_subschemeι)

attribute [local instance] HasDerivedCategory.standard
attribute [local implicit_reducible] TopCat.Sheaf

variable {X : Scheme.{u}} (Y : X.IdealSheafData)

/-- The cohomology of the ideal of a first-order thickening `j : Z ⟶ Z'`, taken on `Z` as an
abelian sheaf, vanishes iff its cohomology as a module on `Z'` does. -/
theorem subsingleton_sheafH_idealAddSheafOnSub_iff (k : Type u) [Field k] {Z Z' : Scheme.{u}}
    (j : Z ⟶ Z') (hj : Stacks.Thickenings.IsFirstOrderThickening j) (f : Z' ⟶ Spec (.of k))
    (i : ℕ) :
    Subsingleton (letI := hasExtAbelianSheaf Z.toTopCat;
      Sheaf.H (Stacks.Thickenings.idealAddSheafOnSub j) i) ↔
    IsZero (cohomologyOverField k f (Stacks.Thickenings.idealModuleSheaf j) i) := by
  refine Iff.trans (Stacks.Thickenings.cohomologyIdealAddSheafOnSubEquivOfIso j hj
    (Iso.refl _) i).toEquiv.subsingleton_congr ?_
  refine Iff.trans
    (Stacks.Cohomology.ModuleComparison.isZero_schemeHgroupTop_iff_subsingleton_sheafH Z' i
      (Stacks.Thickenings.idealModuleSheaf j)).symm ?_
  refine Iff.trans AddCommGrpCat.isZero_iff_subsingleton ?_
  refine Iff.trans (cohomologyOverFieldAddEquivHgroup k f
    (Stacks.Thickenings.idealModuleSheaf j) i).toEquiv.symm.subsingleton_congr ?_
  exact ModuleCat.isZero_iff_subsingleton.symm

section Affine

/-- Two morphisms of modules on a scheme are equal if they agree on affine opens. -/
theorem modules_hom_ext_affine {M N : X.Modules} (f g : M ⟶ N)
    (h : ∀ (U : X.affineOpens) (s : Γ(M, U.1)), f.app U.1 s = g.app U.1 s) : f = g :=
  Stacks.BasisRestriction.moduleSheafHom_ext_onBasis _ _ (fun V : X.affineOpens ↦ V.1)
    (by rw [Subtype.range_coe]; exact X.isBasis_affineOpens) _ _ fun V ↦
      ModuleCat.hom_ext (LinearMap.ext fun s ↦ h V s)

/-- A morphism of modules surjective on affine opens is an epimorphism. -/
theorem modules_epi_of_surjective_affine {M N : X.Modules} (f : M ⟶ N)
    (h : ∀ U : X.affineOpens, Function.Surjective (f.app U.1)) : Epi f := by
  refine ⟨fun g g' e ↦ modules_hom_ext_affine g g' fun U t ↦ ?_⟩
  obtain ⟨s, rfl⟩ := h U t
  exact congrArg (fun φ : M ⟶ _ ↦ φ.app U.1 s) e

/-- Two epimorphisms out of `A` with the same kernel on affine opens have isomorphic targets. -/
theorem modules_nonempty_iso_of_ker_eq {A B C : X.Modules} (p : A ⟶ B) (q : A ⟶ C) [Epi p] [Epi q]
    (h : ∀ (U : X.affineOpens) (s : Γ(A, U.1)), p.app U.1 s = 0 ↔ q.app U.1 s = 0) :
    Nonempty (B ≅ C) := by
  have key {B C : X.Modules} (p : A ⟶ B) (q : A ⟶ C)
      (h : ∀ (U : X.affineOpens) (s : Γ(A, U.1)), p.app U.1 s = 0 → q.app U.1 s = 0) :
      kernel.ι p ≫ q = 0 := by
    refine modules_hom_ext_affine _ _ fun U s ↦ h U _ ?_
    exact congrArg (fun φ : kernel p ⟶ _ ↦ φ.app U.1 s) (kernel.condition p)
  have h1 := key p q fun U s ↦ (h U s).1
  have h2 := key q p fun U s ↦ (h U s).2
  refine ⟨⟨Abelian.epiDesc p q h1, Abelian.epiDesc q p h2, ?_, ?_⟩⟩
  · rw [← cancel_epi p, ← Category.assoc, Abelian.comp_epiDesc, Abelian.comp_epiDesc,
      Category.comp_id]
  · rw [← cancel_epi q, ← Category.assoc, Abelian.comp_epiDesc, Abelian.comp_epiDesc,
      Category.comp_id]

end Affine

section Layer

/-- The structure map `𝒪_X ⟶ i_* 𝒪_Z`. -/
noncomputable abbrev unitMap {Z X : Scheme.{u}} (i : Z ⟶ X) :
    Stacks.Ample.unitModule X ⟶
      (Scheme.Modules.pushforward i).obj (Stacks.Ample.unitModule Z) :=
  SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom

theorem unitMap_app {Z X : Scheme.{u}} (i : Z ⟶ X) (U : X.Opens) (a : Γ(X, U)) :
    (unitMap i).app U a = (i.app U).hom a := rfl

/-- The ideal sheaf of `V(Y^m)`, as a module on `X`. -/
noncomputable abbrev idealModulePow (Y : X.IdealSheafData) (m : ℕ) : X.Modules :=
  kernel (unitMap (Y ^ m).subschemeι)

/-- Over an affine open `U`, a section `a` of `𝒪_X` vanishes on `V(Y^m)` iff `a ∈ ℐ(U)^m`. -/
theorem unitMap_app_eq_zero_iff (m : ℕ) (U : X.affineOpens) (a : Γ(X, U.1)) :
    ((Y ^ m).subschemeι.app U.1).hom a = 0 ↔ a ∈ Y.ideal U ^ m := by
  have h := Scheme.Hom.ker_apply (Y ^ m).subschemeι U
  rw [Scheme.IdealSheafData.ker_subschemeι] at h
  have h' : (Y ^ m).ideal U = Y.ideal U ^ m := rfl
  rw [← h', h]
  rfl

/-- The sections of the ideal of `V(Y^m)` over an affine open. -/
theorem exists_kernelι_app_eq_iff (m : ℕ) (U : X.affineOpens) (a : Γ(X, U.1)) :
    (∃ s : Γ(idealModulePow Y m, U.1), (kernel.ι (unitMap (Y ^ m).subschemeι)).app U.1 s = a) ↔
      a ∈ Y.ideal U ^ m := by
  rw [← unitMap_app_eq_zero_iff]
  exact ((Stacks.Thickenings.exact_app_idealSheafModule (Y ^ m).subschemeι U.1) a).symm

/-- The sections of the ideal of `V(Y^m)` over an affine open. -/
theorem kernelι_app_mem (m : ℕ) (U : X.affineOpens) (s : Γ(idealModulePow Y m, U.1)) :
    (kernel.ι (unitMap (Y ^ m).subschemeι)).app U.1 s ∈ Y.ideal U ^ m :=
  (exists_kernelι_app_eq_iff Y m U _).mp ⟨s, rfl⟩

/-- `𝒪_X → i_* 𝒪_{Y_n}` factors through `𝒪_{Y_{n+1}}`. -/
theorem unitMap_comp_map_unitMap (n : ℕ) :
    kernel.ι (unitMap (Y ^ (n + 1)).subschemeι) ≫ unitMap (Y ^ (n + 1 + 1)).subschemeι ≫
      (Scheme.Modules.pushforward (Y ^ (n + 1 + 1)).subschemeι).map
        (unitMap (idealPowerStageSucc Y n)) = 0 := by
  refine modules_hom_ext_affine _ _ fun U s ↦ ?_
  have h0 : ((Y ^ (n + 1)).subschemeι.app U.1).hom
      ((kernel.ι (unitMap (Y ^ (n + 1)).subschemeι)).app U.1 s) = 0 :=
    (unitMap_app_eq_zero_iff Y (n + 1) U _).mpr (kernelι_app_mem Y (n + 1) U s)
  generalize ha : (kernel.ι (unitMap (Y ^ (n + 1)).subschemeι)).app U.1 s = a at h0
  have h1 : ((idealPowerStageSucc Y n ≫ (Y ^ (n + 1 + 1)).subschemeι).app U.1).hom a = 0 := by
    have key : ∀ g : (Y ^ (n + 1)).subscheme ⟶ X, g = (Y ^ (n + 1)).subschemeι →
        (g.app U.1).hom a = 0 := by
      rintro _ rfl
      exact h0
    exact key _ (idealPowerStageSucc_subschemeι Y n)
  rw [Scheme.Hom.comp_app] at h1
  subst ha
  exact h1

/-- `ℐⁿ⁺¹/ℐⁿ⁺²` on `X`: the kernel of `i_* 𝒪_{Y_{n+1}} → i_* 𝒪_{Y_n}`. -/
noncomputable abbrev layerKernel (n : ℕ) : X.Modules :=
  kernel ((Scheme.Modules.pushforward (Y ^ (n + 1 + 1)).subschemeι).map
    (unitMap (idealPowerStageSucc Y n)))

/-- The projection `ℐⁿ⁺¹ → ℐⁿ⁺¹/ℐⁿ⁺²`. -/
noncomputable def toLayerKernel (n : ℕ) : idealModulePow Y (n + 1) ⟶ layerKernel Y n :=
  kernel.lift _ (kernel.ι (unitMap (Y ^ (n + 1)).subschemeι) ≫
    unitMap (Y ^ (n + 1 + 1)).subschemeι) (by
      rw [Category.assoc]; exact unitMap_comp_map_unitMap Y n)

/-- The inclusion of the kernel `ℐⁿ⁺¹/ℐⁿ⁺²` is injective on sections. -/
theorem injective_layerKernelι_app (n : ℕ) (U : X.Opens) :
    Function.Injective ((kernel.ι ((Scheme.Modules.pushforward (Y ^ (n + 1 + 1)).subschemeι).map
      (unitMap (idealPowerStageSucc Y n)))).app U) :=
  Stacks.AlgebraicGeometry.CardinalGeneration.injective_app_of_mono _ U

/-- The value of the projection `ℐⁿ⁺¹ → ℐⁿ⁺¹/ℐⁿ⁺²`, read in `𝒪_{Y_{n+1}}`. -/
theorem layerKernelι_app_toLayerKernel (n : ℕ) (U : X.Opens)
    (s : Γ(idealModulePow Y (n + 1), U)) :
    (kernel.ι ((Scheme.Modules.pushforward (Y ^ (n + 1 + 1)).subschemeι).map
      (unitMap (idealPowerStageSucc Y n)))).app U ((toLayerKernel Y n).app U s) =
    (unitMap (Y ^ (n + 1 + 1)).subschemeι).app U
      ((kernel.ι (unitMap (Y ^ (n + 1)).subschemeι)).app U s) :=
  congrArg (fun φ : idealModulePow Y (n + 1) ⟶ _ ↦ φ.app U s)
    (kernel.lift_ι _ (kernel.ι (unitMap (Y ^ (n + 1)).subschemeι) ≫
      unitMap (Y ^ (n + 1 + 1)).subschemeι) _)

/-- The kernel of `ℐⁿ⁺¹ → ℐⁿ⁺¹/ℐⁿ⁺²` on an affine open is `ℐ(U)ⁿ⁺²`. -/
theorem toLayerKernel_app_eq_zero_iff (n : ℕ) (U : X.affineOpens)
    (s : Γ(idealModulePow Y (n + 1), U.1)) :
    (toLayerKernel Y n).app U.1 s = 0 ↔
      (kernel.ι (unitMap (Y ^ (n + 1)).subschemeι)).app U.1 s ∈ Y.ideal U ^ (n + 1 + 1) := by
  refine Iff.trans ?_ (unitMap_app_eq_zero_iff Y (n + 1 + 1) U _)
  have h := layerKernelι_app_toLayerKernel Y n U.1 s
  constructor
  · intro h0
    rw [h0, map_zero] at h
    exact h.symm
  · intro h0
    refine injective_layerKernelι_app Y n U.1 ?_
    rw [h, map_zero]
    exact h0

/-- The map `i_* 𝒪_{Y_{n+1}} → i_* 𝒪_{Y_n}` on sections. -/
theorem map_unitMap_app (n : ℕ) (U : X.Opens)
    (z : Γ((Y ^ (n + 1 + 1)).subscheme, (Y ^ (n + 1 + 1)).subschemeι ⁻¹ᵁ U)) :
    ((Scheme.Modules.pushforward (Y ^ (n + 1 + 1)).subschemeι).map
      (unitMap (idealPowerStageSucc Y n))).app U z =
    ((idealPowerStageSucc Y n).app ((Y ^ (n + 1 + 1)).subschemeι ⁻¹ᵁ U)).hom z := rfl

/-- A function on `Y_{n+1}` vanishing on `Y_n` is, over an affine open `U` of `X`, the restriction
of an element of `ℐ(U)ⁿ⁺¹`. -/
theorem exists_mem_ideal_pow_app_eq (n : ℕ) (U : X.affineOpens)
    (z : Γ((Y ^ (n + 1 + 1)).subscheme, (Y ^ (n + 1 + 1)).subschemeι ⁻¹ᵁ U.1))
    (hz : ((idealPowerStageSucc Y n).app ((Y ^ (n + 1 + 1)).subschemeι ⁻¹ᵁ U.1)).hom z = 0) :
    ∃ a ∈ Y.ideal U ^ (n + 1), ((Y ^ (n + 1 + 1)).subschemeι.app U.1).hom a = z := by
  obtain ⟨a, rfl⟩ := Scheme.Hom.app_surjective (Y ^ (n + 1 + 1)).subschemeι U U.2 z
  refine ⟨a, (unitMap_app_eq_zero_iff Y (n + 1) U a).mp ?_, rfl⟩
  have key : ∀ g : (Y ^ (n + 1)).subscheme ⟶ X,
      g = idealPowerStageSucc Y n ≫ (Y ^ (n + 1 + 1)).subschemeι → (g.app U.1).hom a = 0 := by
    rintro _ rfl
    rw [Scheme.Hom.comp_app]
    exact hz
  exact key _ (idealPowerStageSucc_subschemeι Y n).symm

/-- Sections of `ℐⁿ⁺¹/ℐⁿ⁺²`, read in `𝒪_{Y_{n+1}}`, vanish on `Y_n`. -/
theorem app_layerKernelι_app (n : ℕ) (U : X.Opens) (z : Γ(layerKernel Y n, U)) :
    ((Scheme.Modules.pushforward (Y ^ (n + 1 + 1)).subschemeι).map
      (unitMap (idealPowerStageSucc Y n))).app U
      ((kernel.ι ((Scheme.Modules.pushforward (Y ^ (n + 1 + 1)).subschemeι).map
        (unitMap (idealPowerStageSucc Y n)))).app U z) = 0 :=
  congrArg (fun φ : layerKernel Y n ⟶ _ ↦ φ.app U z) (kernel.condition _)

/-- `ℐⁿ⁺¹ → ℐⁿ⁺¹/ℐⁿ⁺²` is surjective on affine opens. -/
theorem toLayerKernel_app_surjective (n : ℕ) (U : X.affineOpens) :
    Function.Surjective ((toLayerKernel Y n).app U.1) := by
  intro z
  obtain ⟨a, ha, haz⟩ := exists_mem_ideal_pow_app_eq Y n U _
    ((map_unitMap_app Y n U.1 _).symm.trans (app_layerKernelι_app Y n U.1 z))
  obtain ⟨s, hs⟩ := (exists_kernelι_app_eq_iff Y (n + 1) U a).mpr ha
  refine ⟨s, injective_layerKernelι_app Y n U.1 ?_⟩
  refine (layerKernelι_app_toLayerKernel Y n U.1 s).trans ?_
  refine (congrArg _ hs).trans ?_
  exact (unitMap_app (Y ^ (n + 1 + 1)).subschemeι U.1 a).trans haz

instance epi_toLayerKernel (n : ℕ) : Epi (toLayerKernel Y n) :=
  modules_epi_of_surjective_affine _ (toLayerKernel_app_surjective Y n)

instance isQuasicoherent_idealModulePow (m : ℕ) : (idealModulePow Y m).IsQuasicoherent :=
  Stacks.AlgebraicGeometry.ClosedImmersionTFAE.isQuasicoherent_idealSheaf (Y ^ m).subschemeι

/-- `ℐⁿ⁺¹/ℐⁿ⁺²` is the restriction of `ℐⁿ⁺¹` to `Y`. -/
theorem nonempty_layerKernel_iso (n : ℕ) :
    Nonempty (layerKernel Y n ≅ (Scheme.Modules.pushforward (Y ^ 1).subschemeι).obj
      ((Scheme.Modules.pullback (Y ^ 1).subschemeι).obj (idealModulePow Y (n + 1)))) := by
  let q := (Scheme.Modules.pullbackPushforwardAdjunction (Y ^ 1).subschemeι).unit.app
    (idealModulePow Y (n + 1))
  have : Epi q := Stacks.ClosedImmersion.epi_unit_app (Y ^ 1).subschemeι _
  refine modules_nonempty_iso_of_ker_eq (toLayerKernel Y n) q fun U s ↦ ?_
  rw [toLayerKernel_app_eq_zero_iff]
  refine Iff.trans ?_ (Stacks.SectionRingChartTower.mem_ker_unit_app_iff Y 1
    (idealModulePow Y (n + 1)) U s).symm
  rw [pow_one]
  -- the inclusion `ℐⁿ⁺¹(U) ⊆ 𝒪(U)` as a linear map
  let κ : Γ(idealModulePow Y (n + 1), U.1) →ₗ[Γ(X, U.1)] Γ(X, U.1) :=
    ((kernel.ι (unitMap (Y ^ (n + 1)).subschemeι)).val.app (op U.1)).hom
  have hκ : Function.Injective κ :=
    Stacks.Thickenings.injective_app_idealSheafModule (Y ^ (n + 1)).subschemeι U.1
  have hrange : LinearMap.range κ = (Y.ideal U ^ (n + 1) : Ideal Γ(X, U.1)) := by
    ext a
    exact exists_kernelι_app_eq_iff Y (n + 1) U a
  have hmap : Submodule.map κ (Y.ideal U • ⊤) = (Y.ideal U ^ (n + 1 + 1) : Ideal Γ(X, U.1)) := by
    rw [Submodule.map_smul'', Submodule.map_top, hrange, pow_succ' _ (n + 1)]
    rfl
  constructor
  · intro h
    rw [← hmap] at h
    obtain ⟨s', hs', he⟩ := h
    rwa [← hκ he]
  · intro h
    rw [← hmap]
    exact ⟨s, h, rfl⟩

/-- `ℐⁿ⁺¹/ℐⁿ⁺²` is the direct image of the ideal of `Y_n` in `Y_{n+1}`. -/
noncomputable def pushforwardIdealIso (n : ℕ) :
    (Scheme.Modules.pushforward (Y ^ (n + 1 + 1)).subschemeι).obj
      (kernel (unitMap (idealPowerStageSucc Y n))) ≅ layerKernel Y n :=
  haveI : (Scheme.Modules.pushforward (Y ^ (n + 1 + 1)).subschemeι).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction _).isRightAdjoint
  PreservesKernel.iso (Scheme.Modules.pushforward (Y ^ (n + 1 + 1)).subschemeι)
    (unitMap (idealPowerStageSucc Y n))

/-- `H^i(Y, ℐⁿ⁺¹/ℐⁿ⁺²) = 0` iff the cohomology of `ι^*(ℐⁿ⁺¹)` on `Y` vanishes in degree `i`,
`ι : Y ⟶ X` (with `Y = V(ℐ)` written `V(ℐ¹)`). -/
theorem layerCohomologyVanishes_iff (k : Type u) [Field k] (f : X ⟶ Spec (.of k)) (n i : ℕ) :
    LayerCohomologyVanishes Y n i ↔
      IsZero (cohomologyOverField k ((Y ^ 1).subschemeι ≫ f)
        ((Scheme.Modules.pullback (Y ^ 1).subschemeι).obj (idealModulePow Y (n + 1))) i) := by
  obtain ⟨e⟩ := nonempty_layerKernel_iso Y n
  refine (subsingleton_sheafH_idealAddSheafOnSub_iff k (idealPowerStageSucc Y n)
    (Stacks.Thickenings.isFirstOrderThickening_inclusion_pow Y n _)
    ((Y ^ (n + 1 + 1)).subschemeι ≫ f) i).trans ?_
  refine (cohomologyOverFieldPushforwardIsoOfIsClosedImmersion k _ f _ i).isZero_iff.trans ?_
  refine (cohomologyOverFieldIso k f (pushforwardIdealIso Y n) i).isZero_iff.trans ?_
  refine (cohomologyOverFieldIso k f e i).isZero_iff.trans ?_
  exact (cohomologyOverFieldPushforwardIsoOfIsClosedImmersion k _ f _ i).isZero_iff.symm

end Layer

end SGA.SGA2.ExposeXII
