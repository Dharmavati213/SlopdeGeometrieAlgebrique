/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.ModulesExactness
import SGA.SGA1.ExposeXII.AnalyticUniversalComparison
import SGA.SGA1.ExposeXII.GAGAModules
import SGA.SGA1.ExposeXII.RelativeComparisonGeneral

/-!
# SGA 1, XII.1.3.1 for every scheme locally of finite type over `ℂ`

Let `X` be a scheme locally of finite type over `ℂ`, separated or not, as in SGA. The functor
`F ↦ F^an` from `𝒪_X`-modules to modules on `X^an` is exact, faithful and conservative:

* `exact_analytification`, `preservesFiniteLimits_pullback_toScheme`: exact;
* `isZero_of_isZero_analytification`: if `F^an = 0`, then `F = 0`;
* `reflectsIsomorphisms_analytification`: conservative;
* `faithful_analytification`: faithful.

`GAGAModules` proves this for separated `X`. The proof is the same.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry

namespace SGA.SGA1.ExposeXII.AnalyticOf

open LocallyRingedSpace.Modules

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]

variable (X) in
/-- XII.1.3: the functor `F ↦ F^an`. -/
def analytification : X.Modules ⥤ (space X).Modules :=
  LocallyRingedSpace.Modules.pullback (toScheme X)

instance : (analytification X).IsLeftAdjoint :=
  (pullbackPushforwardAdjunction (toScheme X)).isLeftAdjoint

instance : (analytification X).Additive := additive_pullback (toScheme X)

/-- XII.1.3: the functor `F ↦ F^an` commutes with all colimits. -/
instance preservesColimits_analytification :
    PreservesColimitsOfSize.{0, 0} (analytification X) :=
  (Adjunction.ofIsLeftAdjoint (analytification X)).leftAdjoint_preservesColimits

/-- **XII.1.3.1**: `F ↦ F^an` maps exact sequences to exact sequences. -/
theorem exact_analytification (C : ShortComplex X.Modules) (hC : C.Exact) :
    (C.map (analytification X)).Exact :=
  exact_pullback_of_flat_stalkMap (toScheme X) (flat_stalkMap_toScheme X) C hC

instance preservesFiniteLimits_analytification : PreservesFiniteLimits (analytification X) :=
  preservesFiniteLimits_pullback_of_flat_stalkMap (toScheme X) (flat_stalkMap_toScheme X)

/-- **XII.1.3.1**: if `F^an = 0`, then `F = 0`. -/
theorem isZero_of_isZero_analytification (F : X.Modules)
    (hF : IsZero ((analytification X).obj F)) : IsZero F := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of ℂ))
  have : JacobsonSpace X.toLocallyRingedSpace := ‹JacobsonSpace X›
  refine isZero_of_forall_closedPoints (X := X.toLocallyRingedSpace) F fun y hy ↦ ?_
  have hy' : y ∈ closedPoints X := hy
  rw [← range_toScheme_base] at hy'
  obtain ⟨x, rfl⟩ := hy'
  have h0 := ((isZero_iff_stalkFunctor_obj_isZero _).mp hF x).of_iso
    ((pullbackStalkIso x (toScheme X)).app F).symm
  rw [ModuleCat.isZero_iff_subsingleton] at h0 ⊢
  have hff : Module.FaithfullyFlat (X.presheaf.stalk ((toScheme X).base x))
      ((ModuleCat.restrictScalars ((toScheme X).stalkMap x).hom).obj
        (ModuleCat.of _ ((space X).presheaf.stalk x))) :=
    ((isComparison_toScheme X).isComparisonHom x).faithfullyFlat
  exact (Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right _
    ((ModuleCat.restrictScalars ((toScheme X).stalkMap x).hom).obj
      (ModuleCat.of _ ((space X).presheaf.stalk x)))).mp h0

/-- **XII.1.3.1**: `F ↦ F^an` is conservative. -/
instance reflectsIsomorphisms_analytification : (analytification X).ReflectsIsomorphisms := by
  refine ⟨fun {F G} f hf ↦ ?_⟩
  have hmono : Mono f := by
    refine Preadditive.mono_of_isZero_kernel' _ (kernelIsKernel f) ?_
    refine isZero_of_isZero_analytification _ ?_
    exact IsZero.of_iso (isZero_kernel_of_mono ((analytification X).map f))
      (PreservesKernel.iso (analytification X) f)
  have hepi : Epi f := by
    refine Preadditive.epi_of_isZero_cokernel' _ (cokernelIsCokernel f) ?_
    refine isZero_of_isZero_analytification _ ?_
    exact IsZero.of_iso (isZero_cokernel_of_epi ((analytification X).map f))
      (PreservesCokernel.iso (analytification X) f)
  exact isIso_of_mono_of_epi f

/-- **XII.1.3.1**: `F ↦ F^an` is faithful. -/
instance faithful_analytification : (analytification X).Faithful := by
  refine ⟨fun {F G} f g hfg ↦ ?_⟩
  rw [← sub_eq_zero]
  have h0 : (analytification X).map (f - g) = 0 := by
    rw [Functor.map_sub, hfg, sub_self]
  have : IsIso (kernel.ι ((analytification X).map (f - g))) := kernel.ι_of_zero h0
  have : IsIso ((analytification X).map (kernel.ι (f - g))) := by
    rw [← kernelComparison_comp_ι]
    infer_instance
  have : IsIso (kernel.ι (f - g)) := isIso_of_reflects_iso _ (analytification X)
  rw [← cancel_epi (kernel.ι (f - g)), kernel.condition, comp_zero]

end SGA.SGA1.ExposeXII.AnalyticOf
