/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXVIII.ArrowSiteCoefficients
import StacksFrontier.Algebra.Homology.DerivedCategory.BaseChangeBoundedBelow
import StacksFrontier.Topology.Sheaves.Cohomology.HigherDirectImage.SheafifiedCohomologyPresheaf
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

/-!
# SGA 4, Exposé XVIII, 3.1.20.3: `RK^! ≅ f^*`

Take `K(U, V, φ) = 𝒜_V` in degree 0 (3.1.20.1). By 3.1.20.2 (`nonempty_arrowUpperShriekIso`), `K^! ≅ f^*`.
The inverse image `f^*` is exact, so `K^!` is exact, and its right derived functor on `D⁺` is `f^*` applied to
complexes (3.1.20.3).

* `arrowUpperShriek`: SGA's `K^!` for this `K`, read on `C` through the equivalence 3.1.15.1.
* `nonempty_rightDerivedFunctorPlus_arrowUpperShriek_iso` (3.1.20.3): `RK^! ≅ f^*` on `D⁺`.

Differences from SGA. The ring is constant: the sheaves are sheaves of modules over a fixed ring `Λ`, not modules over
a sheaf of rings `𝒜`. As in `ArrowSite`, the sites are small, `D` has finite limits and `F` keeps them. Here `f^*` is
mathlib's `Functor.sheafPullback` (any left adjoint of the direct image is isomorphic to it), and the derived
categories are mathlib's `DerivedCategory.Plus`, with `HasDerivedCategory.standard`.
-/

universe w

open CategoryTheory Limits

namespace SGA.SGA4.ExposeXVIII

variable {C D : Type w} [SmallCategory C] [SmallCategory D] (F : D ⥤ C) [HasFiniteLimits D]
  [PreservesFiniteLimits F] {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  (Λ : Type w) [CommRing Λ]

/-- SGA's `K^!` for `K(U, V, φ) = 𝒜_V` in degree 0 (3.1.20.1), with values in `Λ`-modules: the sheaf on `Γ(f)`
associated to `(U, V, φ) ↦ 𝓕(V)`, read on `C` through the equivalence 3.1.15.1. -/
noncomputable abbrev arrowUpperShriek : Sheaf K (ModuleCat.{w} Λ) ⥤ Sheaf J (ModuleCat.{w} Λ) :=
  arrowInverseImageSheafAny F (ModuleCat.{w} Λ) (J := J) (K := K) ⋙
    (arrowSheafEquivAny F J (ModuleCat.{w} Λ)).inverse

/-- Sheaves of `Λ`-modules on a small site form a Grothendieck abelian category, so they have enough injectives. -/
theorem isGrothendieckAbelian_sheaf_moduleCat_small {E : Type w} [SmallCategory E] (L : GrothendieckTopology E) :
    IsGrothendieckAbelian.{w} (Sheaf L (ModuleCat.{w} Λ)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _

omit [HasFiniteLimits D] [PreservesFiniteLimits F] in
/-- The inverse image of sheaves of `Λ`-modules is additive, being a left adjoint. -/
theorem sheafPullback_moduleCat_additive [F.IsContinuous K J] :
    (F.sheafPullback (ModuleCat.{w} Λ) K J).Additive := by
  have adj := F.sheafAdjunctionContinuous (ModuleCat.{w} Λ) K J
  have := adj.leftAdjoint_preservesColimits
  have : (F.sheafPullback (ModuleCat.{w} Λ) K J).IsLeftAdjoint := ⟨_, ⟨adj⟩⟩
  have := Functor.preservesZeroMorphisms_of_isLeftAdjoint (F.sheafPullback (ModuleCat.{w} Λ) K J)
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (F.sheafPullback (ModuleCat.{w} Λ) K J)
  exact Functor.additive_of_preservesBinaryBiproducts _

omit [HasFiniteLimits D] [PreservesFiniteLimits F] in
/-- The inverse image of sheaves of `Λ`-modules keeps finite colimits, being a left adjoint. -/
theorem sheafPullback_moduleCat_preservesFiniteColimits [F.IsContinuous K J] :
    PreservesFiniteColimits (F.sheafPullback (ModuleCat.{w} Λ) K J) := by
  have : PreservesColimitsOfSize.{0, 0} (F.sheafPullback (ModuleCat.{w} Λ) K J) :=
    (F.sheafAdjunctionContinuous (ModuleCat.{w} Λ) K J).leftAdjoint_preservesColimits
  infer_instance

/-- The inverse image of sheaves of `Λ`-modules keeps finite limits, because `F` keeps them (so `F` is flat). -/
theorem sheafPullback_moduleCat_preservesFiniteLimits [F.IsContinuous K J] :
    PreservesFiniteLimits (F.sheafPullback (ModuleCat.{w} Λ) K J) :=
  have : RepresentablyFlat F := flat_of_preservesFiniteLimits F
  Functor.SmallCategories.instPreservesFiniteLimitsSheafSheafPullbackOfRepresentablyFlat F _ K J

attribute [local instance] HasDerivedCategory.standard isGrothendieckAbelian_sheaf_moduleCat_small
  sheafPullback_moduleCat_additive sheafPullback_moduleCat_preservesFiniteColimits
  sheafPullback_moduleCat_preservesFiniteLimits

set_option synthInstance.maxHeartbeats 400000 in
/-- XVIII.3.1.20.3: for `K(U, V, φ) = 𝒜_V` in degree 0 (3.1.20.1), the right derived functor `RK^!` of `K^!` on
`D⁺` is isomorphic to `f^*`, the functor that the exact functor `f^*` induces on `D⁺`. Differences from SGA: the
ring `Λ` is constant (SGA: a sheaf of rings `𝒜` on `S`); `K^!` is read on `C` through 3.1.15.1; `f^*` is mathlib's
`Functor.sheafPullback`. -/
theorem nonempty_rightDerivedFunctorPlus_arrowUpperShriek_iso (hF : CoverPreserving K J F)
    [F.IsContinuous K J] :
    letI : (arrowUpperShriek F Λ (J := J) (K := K)).Additive := Functor.additive_of_iso
      (nonempty_arrowUpperShriekIso F _ hF (F.sheafAdjunctionContinuous (ModuleCat.{w} Λ) K J)).some.symm
    Nonempty ((arrowUpperShriek F Λ (J := J) (K := K)).rightDerivedFunctorPlus ≅
      (F.sheafPullback (ModuleCat.{w} Λ) K J).mapDerivedCategoryPlus) := by
  let adj := F.sheafAdjunctionContinuous (ModuleCat.{w} Λ) K J
  -- `K^! ≅ f^*` (3.1.20.2), so `K^!` is exact too
  let e := (nonempty_arrowUpperShriekIso F (ModuleCat.{w} Λ) hF adj).some
  have : (arrowUpperShriek F Λ (J := J) (K := K)).Additive := Functor.additive_of_iso e.symm
  have : PreservesFiniteLimits (arrowUpperShriek F Λ (J := J) (K := K)) := preservesFiniteLimits_of_natIso e.symm
  have : PreservesFiniteColimits (arrowUpperShriek F Λ (J := J) (K := K)) :=
    preservesFiniteColimits_of_natIso e.symm
  exact ⟨(arrowUpperShriek F Λ).rightDerivedFunctorPlusIsoMapDerivedCategoryPlus ≪≫
    Localization.liftNatIso DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso _)
      (_ ⋙ DerivedCategory.Plus.Qh) (_ ⋙ DerivedCategory.Plus.Qh) _ _
      (Functor.isoWhiskerRight (Stacks.Cohomology.HigherDirectImagePresheaf.mapHomotopyCategoryPlusIsoOfIso e) _)⟩

end SGA.SGA4.ExposeXVIII
