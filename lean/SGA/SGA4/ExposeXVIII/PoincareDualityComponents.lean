/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXVIII.PoincareDualityTorsion
import SGA.SGA1.ExposeV.MultiGalois
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportClopen
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.CoverTriangleModules
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ClopenDecompositionCohomology

/-!
# SGA 4, Exposé XVIII, 3.2.5: Poincaré duality for a scheme with several components

Let `k` be algebraically closed, `N` invertible in `k`, and `f : W → Spec k` smooth of relative dimension
`d`, with `W` noetherian. Then `Rf^!(ℤ/N) ≅ ℤ/N[2d]`.

The connected components `U` of `W` are open, irreducible, and finite in number. On each `U` the claim is
proved in `PoincareDualityTorsion`, since `Rf^!` respects the restriction to `U`. A complex on `W` is the
direct sum of the extensions by zero of its restrictions to the components, so these local isomorphisms
give one on `W`.
-/

universe u r

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology
open Stacks.EtaleCohomology.ExtensionTorsor

namespace SGA.SGA4.ExposeXVIII

section Abstract

variable {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C] {ι : Type} [Finite ι]
  {D : ι → Type*} [∀ i, Category* (D i)] {l : ∀ i, D i ⥤ C} {r : ∀ i, C ⥤ D i}
  [∀ i, Preadditive (D i)] [∀ i, (r i).Additive]
  (adj : ∀ i, l i ⊣ r i) (hunit : ∀ i, IsIso (adj i).unit)
  (hzero : ∀ i m, i ≠ m → ∀ X, IsZero ((r m).obj ((l i).obj X)))
  (hr : ∀ {X Y : C} (f : X ⟶ Y), (∀ i, IsIso ((r i).map f)) → IsIso f)

include hunit hzero hr in
/-- The category `C` is cut into pieces `D i`, with restrictions `r i` and extensions by zero `l i`. Every
object of `C` is the direct sum of the extensions by zero of its restrictions. -/
theorem isIso_biproduct_desc_counit (K : C) :
    IsIso (biproduct.desc (f := fun i => (l i).obj ((r i).obj K)) fun i => (adj i).counit.app K) := by
  classical
  have := Fintype.ofFinite ι
  refine hr _ fun m => ?_
  let P := fun i => (l i).obj ((r i).obj K)
  have h2 : IsIso ((r m).map ((adj m).counit.app K)) := by
    have := hunit m
    have h := (adj m).right_triangle_components K
    have h3 : IsIso ((adj m).unit.app ((r m).obj K)) := inferInstance
    exact IsIso.of_isIso_fac_left (h := 𝟙 _) h
  have h1 : IsIso ((r m).map (biproduct.ι P m)) := by
    refine ⟨(r m).map (biproduct.π P m), ?_, ?_⟩
    · rw [← Functor.map_comp, biproduct.ι_π_self, CategoryTheory.Functor.map_id]
    · rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
      refine Eq.trans ?_ (congrArg (r m).map (biproduct.total (f := P)))
      rw [Functor.map_sum, Finset.sum_eq_single m]
      · intro i _ him
        rw [Functor.map_comp, (hzero i m him ((r i).obj K)).eq_of_tgt ((r m).map (biproduct.π P i)) 0,
          zero_comp]
      · intro h
        exact absurd (Finset.mem_univ m) h
  have h3 : (r m).map (biproduct.ι P m) ≫ (r m).map (biproduct.desc fun i => (adj i).counit.app K) =
      (r m).map ((adj m).counit.app K) := by
    rw [← Functor.map_comp, biproduct.ι_desc]
  exact IsIso.of_isIso_fac_left h3

include hunit hzero hr in
/-- Two objects of `C` with isomorphic restrictions to all pieces are isomorphic. -/
theorem nonempty_iso_of_restrictions {K K' : C} (h : ∀ i, Nonempty ((r i).obj K ≅ (r i).obj K')) :
    Nonempty (K ≅ K') := by
  have h1 := isIso_biproduct_desc_counit adj hunit hzero hr K
  have h2 := isIso_biproduct_desc_counit adj hunit hzero hr K'
  exact ⟨(@asIso _ _ _ _ _ h1).symm ≪≫ biproduct.mapIso (fun i => (l i).mapIso (h i).some) ≪≫
    @asIso _ _ _ _ _ h2⟩

end Abstract

attribute [local instance] HasDerivedCategory.standard

/-- A complex on a scheme that is cut into finitely many disjoint open pieces is determined by its
restrictions to the pieces, up to isomorphism. -/
theorem nonempty_iso_of_disjoint_opens (Λ : Type r) [Ring Λ] {X : Scheme.{u}} {ι : Type u} [Finite ι]
    {U : ι → Scheme.{u}} (j : ∀ i, U i ⟶ X) [∀ i, IsOpenImmersion (j i)]
    (hdisj : Pairwise fun a b => Disjoint (Set.range (j a).base) (Set.range (j b).base))
    (hcov : ⋃ i, Set.range (j i).base = Set.univ) {K K' : DerivedCategory (EtaleModules.{u, r} Λ X)}
    (h : ∀ i, Nonempty ((etaleModuleDerivedInverseImageGeneral.{u, r} Λ (j i)).obj K ≅
      (etaleModuleDerivedInverseImageGeneral.{u, r} Λ (j i)).obj K')) : Nonempty (K ≅ K') := by
  have : HasFiniteBiproducts (DerivedCategory (EtaleModules.{u, r} Λ X)) :=
    HasFiniteBiproducts.of_hasFiniteProducts
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine nonempty_iso_of_restrictions (ι := Fin n)
    (fun i => etaleModuleDerivedExtensionByZeroUnboundedAdj.{u, r} Λ (j (e.symm i)))
    (fun i => inferInstance) (fun i m him M => ?_) (fun {M N} f hf => ?_) (fun i => h _)
  · have him' : e.symm m ≠ e.symm i := fun h => him (e.symm.injective h).symm
    refine IsZero.of_iso ?_ ((etaleModuleDerivedInverseImageGeneral.{u, r} Λ (j (e.symm m))).mapIso
      ((etaleModuleDerivedExtensionByZeroUnboundedIso.{u, r} Λ (j (e.symm i))).app M))
    rw [DerivedCategory.isZero_iff_forall_isZero_homology]
    intro n
    refine IsZero.of_iso ?_ (((etaleModuleInverseImage.{u, r} Λ (j (e.symm m))).mapDerivedCategoryHomologyIso
      n).app _)
    refine IsZero.of_iso ?_ ((etaleModuleInverseImage.{u, r} Λ (j (e.symm m))).mapIso
      (((etaleModuleExtensionByZero.{u, r} Λ (j (e.symm i))).mapDerivedCategoryHomologyIso n).app M))
    exact isZero_etaleModuleInverseImage_extensionByZero_of_disjoint Λ _ _ (hdisj him') _
  · rw [DerivedCategory.isIso_iff]
    intro n
    refine isIso_of_isIso_etaleModuleInverseImage_family Λ j hcov _ fun i => ?_
    have h1 := hf (e i)
    rw [Equiv.symm_apply_apply] at h1
    exact ((etaleModuleInverseImage.{u, r} Λ (j i)).isIso_mapDerivedCategory_map_iff f).1 h1 n

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- XVIII.3.2.5 for the sheaf `ℤ/N` on `Spec k`, `k` algebraically closed, `N` invertible in `k`: if
`f : W → Spec k` is smooth of relative dimension `d`, and `W` is noetherian, then `R(ℤ/N) ≅ ℤ/N[2d]` for
every right adjoint `R` of `Rf_!`, computed with any compactification of `f`.

SGA: any base, and any sheaf or complex killed by `N`. There is no twist: over `k` it does nothing, once
a root of unity is chosen. -/
theorem nonempty_iso_upperShriek_unitSheaf_of_smooth (N : ℕ) (hN : IsUnit (N : k)) (d : ℕ)
    {W : Scheme.{u}} (f : W ⟶ Spec (.of k)) [SmoothOfRelativeDimension d f]
    [TopologicalSpace.NoetherianSpace W] (jc : CompactificationOf (Over.mk f))
    {R : DerivedCategory (EtaleModules.{u, 0} (ZMod N) (Spec (.of k))) ⥤
      DerivedCategory (EtaleModules.{u, 0} (ZMod N) W)}
    (adj : derivedLowerShriekUnbounded.{u, 0} f jc (ZMod N) ⊣ R) :
    Nonempty ((singleShift _ ((2 * d : ℕ) : ℤ)).obj (unitSheaf (X := W) N) ≅ R.obj (pointUnit N k)) := by
  have hsm : Smooth f := SmoothOfRelativeDimension.smooth d f
  have hfin : Finite (_root_.ConnectedComponents W) :=
    SGA.SGA1.ExposeV.finite_connectedComponents_of_noetherianSpace W
  let U := SGA.SGA1.ExposeV.connectedComponentOpens W
  refine nonempty_iso_of_disjoint_opens (ZMod N) (fun i => (U i).ι) ?_ ?_ fun i => ?_
  · intro a b hab
    have h := SGA.SGA1.ExposeV.pairwise_disjoint_connectedComponentOpens W hab
    rw [Function.onFun, disjoint_iff] at h
    rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι, Set.disjoint_iff_inter_eq_empty]
    exact congrArg (fun V : W.Opens => (V : Set W)) h
  · have h := SGA.SGA1.ExposeV.iSup_connectedComponentOpens W
    have h2 := congrArg (fun V : W.Opens => (V : Set W)) h
    simp only [TopologicalSpace.Opens.coe_iSup] at h2
    simp only [Scheme.Opens.range_ι]
    exact h2
  · have h1 : ConnectedSpace (U i : Scheme) := inferInstanceAs (ConnectedSpace (U i))
    have hsm' : SmoothOfRelativeDimension d ((U i).ι ≫ f) := by
      have h : SmoothOfRelativeDimension (0 + d) ((U i).ι ≫ f) := inferInstance
      rwa [zero_add] at h
    have hsm2 : Smooth ((U i).ι ≫ f) := SmoothOfRelativeDimension.smooth d _
    have := Stacks.Chow.isIntegral_of_connectedSpace_of_smooth ((U i).ι ≫ f)
    have h3 : TopologicalSpace.NoetherianSpace (U i : Scheme) :=
      (U i).ι.isOpenEmbedding.isInducing.noetherianSpace
    obtain ⟨e⟩ := nonempty_iso_upperShriek_unitSheaf_level N hN d ((U i).ι ≫ f) (jc.restrictOpen (U i).ι)
      (((etaleModuleDerivedExtensionByZeroUnboundedAdj.{u, 0} (ZMod N) (U i).ι).comp adj).ofNatIsoLeft
        (derivedLowerShriekUnboundedRestrictOpenIso.{u, 0} (ZMod N) jc (U i).ι).symm)
    exact ⟨(mapSingleShiftIso (etaleModuleInverseImage.{u, 0} (ZMod N) (U i).ι) (unitSheaf (X := W) N)
      ((2 * d : ℕ) : ℤ)).symm ≪≫ (singleShift _ ((2 * d : ℕ) : ℤ)).mapIso
        ((etaleModuleInverseImageConstantIso.{u, 0} (ZMod N) (U i).ι).app
          (ModuleCat.of (ZMod N) (ULift.{u + 1} (ZMod N)))) ≪≫ e⟩

end SGA.SGA4.ExposeXVIII
