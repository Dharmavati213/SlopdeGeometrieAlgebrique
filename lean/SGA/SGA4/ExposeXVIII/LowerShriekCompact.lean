/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXVIII.LowerShriekExtVanishing
import StacksFrontier.Homology.Perfect.Saturation
import StacksFrontier.Homology.Perfect.LargeUniverse
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.TorsionCoefficients
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ProperBaseChangeTheoremUnconditional
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.Bounded

/-!
# `Rf_!(v_! ℤ/N)` is a compact object over a separably closed field

Let `k` be separably closed, `f : W → Spec k` separated of finite type, and `v : V → W` étale with `V` affine.
Then `P = Rf_!(v_! ℤ/N)` is a perfect complex: it is given by a bounded complex of finite projective
modules (`isPerfect_globalSections_lowerShriekUnit`). So `Hom(P, -)` commutes with direct sums
(`isCompactObject_lowerShriekUnit`).

The cohomology of `P` is finite and bounded, and lives in degrees `≥ 0`. By `lowerShriek_hom_eq_zero`,
`Ext^1(P, M) = 0` for every `M`. These two facts together make `P` perfect.

Also: the sheaf `ℤ/N` on `Spec k` is compact, and it generates the derived category of `Spec k`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite Pretriangulated Stacks.EtaleCohomology
open Stacks.EtaleCohomology.ExtensionTorsor

namespace SGA.SGA4.ExposeXVIII

attribute [local instance] HasDerivedCategory.standard

section Constructible

variable (N : ℕ) [NeZero N] {X : Scheme.{u}}

/-- For `v : V → X` étale with `V` affine, `v_!` of a constructible sheaf of `ℤ/N`-modules is constructible. -/
theorem isConstructibleEtaleModule_extensionByZero_of_etale [CompactSpace X] [QuasiSeparatedSpace X]
    {V : Scheme.{u}} (v : V ⟶ X) [Etale v] [IsAffine V] (F : EtaleModules.{u, 0} (ZMod N) V)
    (hF : IsConstructibleEtaleModule (ZMod N) F) :
    IsConstructibleEtaleModule (ZMod N) ((etaleModuleExtensionByZero.{u, 0} (ZMod N) v).obj F) := by
  rw [← isConstructibleEtaleModule_shrink_iff]
  exact (IsConstructibleEtaleModule (Shrink.{u + 1} (ZMod N))).prop_of_iso
    ((etaleModuleExtensionByZeroShrinkIso (ZMod N) v).app F).symm
    (isConstructibleEtaleModule_etaleModuleExtensionByZero_of_etale _ v _
      ((isConstructibleEtaleModule_shrink_iff (ZMod N) V F).2 hF))

/-- The cohomology sheaves of `F[0]` are constructible, if `F` is. -/
theorem isConstructibleEtaleModule_homology_single (F : EtaleModules.{u, 0} (ZMod N) X)
    (hF : IsConstructibleEtaleModule (ZMod N) F) (i : ℤ) :
    IsConstructibleEtaleModule (ZMod N) ((DerivedCategory.homologyFunctor _ i).obj
      ((DerivedCategory.singleFunctor _ 0).obj F)) := by
  let B := BigEtaleSite.containing X
  have hX : B.Contains X := BigEtaleSite.contains_containing X
  let P := IsBigSiteConstructibleEtaleModule B (B.obj X hX) (ZMod N)
  have hw : P.IsWeakSerreClass := isWeakSerreClass_isBigSiteConstructibleEtaleModule B (B.obj X hX) (ZMod N)
  rw [isConstructibleEtaleModule_iff_isConstructibleModuleSheaf.{u, 0} (ZMod N) B hX]
  by_cases hi : i = 0
  · subst hi
    exact P.prop_of_iso ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app F).symm
      ((isConstructibleEtaleModule_iff_isConstructibleModuleSheaf.{u, 0} (ZMod N) B hX _).1 hF)
  · refine P.prop_of_isZero ?_
    rcases lt_or_gt_of_ne hi with h | h
    · exact DerivedCategory.isZero_of_isGE ((DerivedCategory.singleFunctor _ 0).obj F) 0 i h
    · exact DerivedCategory.isZero_of_isLE ((DerivedCategory.singleFunctor _ 0).obj F) 0 i h

end Constructible

variable {k : Type u} [Field k] [IsSepClosed k] {N : ℕ} [NeZero N] {W V : Scheme.{u}}
  {f : W ⟶ Spec (.of k)} (j : CompactificationOf (Over.mk f)) (v : V ⟶ W) [Etale v]

/-- The global sections of a constructible sheaf of `ℤ/N`-modules on `Spec k` form a finite module. -/
theorem module_finite_globalSections (F : EtaleModules.{u, 0} (ZMod N) (Spec (.of k)))
    (hF : IsConstructibleEtaleModule (ZMod N) F) :
    Module.Finite (ZMod N) ((etaleModuleGlobalSections.{u, 0} (ZMod N) (Spec (.of k))).obj F) := by
  have hFt : IsTorsionEtaleModule (ZMod N) (Spec (.of k)) F := fun V x =>
    ⟨⊤, (Spec (.of k)).smallEtaleTopology.top_mem V, fun W g _ => ⟨N, Nat.pos_of_ne_zero (NeZero.ne N), by
      rw [← Nat.cast_smul_eq_nsmul (ZMod N), ZMod.natCast_self, zero_smul]⟩⟩
  have h := ExposeXIV.module_finite_rightDerived_etaleModuleGlobalSections_of_isProper
    (𝟙 (Spec (.of k))) (ZMod N) F hF hFt 0
  exact Module.Finite.equiv ((etaleModuleGlobalSections.{u, 0} (ZMod N)
    (Spec (.of k))).rightDerivedZeroIsoSelf.app F).toLinearEquiv

/-- The complex `Rf_!(v_! ℤ/N)` is perfect. -/
theorem isPerfect_globalSections_lowerShriekUnit [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    [CompactSpace W] [QuasiSeparatedSpace W] [IsAffine V] :
    StacksDraft.Perfect.IsPerfect ((etaleModuleGlobalSections.{u, 0} (ZMod N)
      (Spec (.of k))).mapDerivedCategory.obj (lowerShriekUnit j v N)) := by
  have hN := exists_natCast_zmod_eq_zero N (NeZero.ne N)
  have hΓ := isEquivalence_etaleModuleGlobalSections_of_isSepClosed (ZMod N) k
  let Γ := etaleModuleGlobalSections.{u, 0} (ZMod N) (Spec (.of k))
  let P := lowerShriekUnit j v N
  let E := (etaleModuleDerivedExtensionByZeroUnbounded.{u, 0} (ZMod N) v).obj
      ((DerivedCategory.singleFunctor _ 0).obj (unitSheaf (X := V) N))
  -- `E` is a sheaf
  let F := (etaleModuleExtensionByZero.{u, 0} (ZMod N) v).obj (unitSheaf (X := V) N)
  let eE : E ≅ (DerivedCategory.singleFunctor _ 0).obj F :=
    (etaleModuleDerivedExtensionByZeroUnboundedIso.{u, 0} (ZMod N) v).app _ ≪≫
      ((etaleModuleExtensionByZero.{u, 0} (ZMod N) v).mapDerivedCategorySingleFunctor 0).app _
  have hF : IsConstructibleEtaleModule (ZMod N) F := isConstructibleEtaleModule_extensionByZero_of_etale N v _
    (isConstructibleEtaleModule_constantSheaf (ZMod N) V _)
  -- the bounds
  have hGE : P.IsGE 0 := by
    have : E.IsGE 0 := DerivedCategory.TStructure.t.isGE_of_iso eE.symm 0
    exact isGE_derivedLowerShriekUnbounded_obj (ZMod N) j E 0
  obtain ⟨b, hLE⟩ : ∃ b : ℤ, P.IsLE b := by
    have : IsProper j.toBase := j.property.2
    obtain ⟨m, hm⟩ := exists_topologicalKrullDim_fiber_le j.toBase
    have : E.IsLE 0 := DerivedCategory.TStructure.t.isLE_of_iso eE.symm 0
    exact ⟨_, isLE_derivedLowerShriekUnbounded_obj_of_isAddTorsion (ZMod N) j
      (fun _ _ p _ N hN F hF q hq => isZero_rightDerived_etaleAbelianDirectImage_of_isProper p N hN F hF q hq)
      (fun a => isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, Nat.pos_of_ne_zero (NeZero.ne N), by
        rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩) m hm E 0⟩
  -- finiteness
  have hcons : ∀ i : ℤ, IsConstructibleEtaleModule (ZMod N) ((DerivedCategory.homologyFunctor _ i).obj P) := by
    intro i
    have h1 := isConstructibleEtaleModule_homology_single N F hF
    let B := BigEtaleSite.ofSet ({W, Spec (.of k)} : Set Scheme.{u})
    have hX : B.Contains W := BigEtaleSite.contains_ofSet _ (by simp)
    have hY : B.Contains (Spec (.of k)) := BigEtaleSite.contains_ofSet _ (by simp)
    have : CompactSpace (B.obj _ hY).obj := inferInstanceAs (CompactSpace (Spec (.of k)))
    have : QuasiSeparatedSpace (B.obj _ hY).obj := inferInstanceAs (QuasiSeparatedSpace (Spec (.of k)))
    have : LocallyOfFinitePresentation f := inferInstance
    rw [isConstructibleEtaleModule_iff_isConstructibleModuleSheaf.{u, 0} (ZMod N) B hY]
    have h2 := (isConstructibleEtaleModule_homology_derivedLowerShriek_of_isConstructible B
      (X := B.obj W hX) (Y := B.obj _ hY) f j (ZMod N)).2 hN ((DerivedCategory.singleFunctor _ 0).obj F)
      (fun q ↦ (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf.{u, 0} (ZMod N) B hX _).1 (h1 q)) i
    have hw : (IsBigSiteConstructibleEtaleModule B (B.obj _ hY) (ZMod N)).IsWeakSerreClass :=
      isWeakSerreClass_isBigSiteConstructibleEtaleModule B (B.obj _ hY) (ZMod N)
    exact (IsBigSiteConstructibleEtaleModule B (B.obj _ hY) (ZMod N)).prop_of_iso
      ((DerivedCategory.homologyFunctor _ i).mapIso
        ((derivedLowerShriekUnbounded.{u, 0} f j (ZMod N)).mapIso eE.symm)) h2
  let Q := Γ.mapDerivedCategory.obj P
  have hQ : ∀ i : ℤ, (DerivedCategory.homologyFunctor _ i).obj Q ≅
      Γ.obj ((DerivedCategory.homologyFunctor _ i).obj P) :=
    fun i => (Γ.mapDerivedCategoryHomologyIso i).app P
  have hpc : StacksDraft.PseudoCoherence.IsPseudoCoherent Q := by
    refine (StacksDraft.PseudoCoherence.pseudoCoherent_iff_boundedAbove_finite_homology Q 0
      PUnit.{u + 2}).2.1.2 ⟨⟨b, fun i hi => ?_⟩, fun i => ?_⟩
    · exact (Functor.map_isZero Γ (DerivedCategory.isZero_of_isLE P b i hi)).of_iso (hQ i)
    · have := module_finite_globalSections _ (hcons i)
      exact Module.Finite.equiv (hQ i).toLinearEquiv.symm
  refine StacksDraft.Perfect.isPerfect_of_pseudoCoherent_of_ext_endpoint_vanishing Q 0 hpc ?_ ?_
  · rw [DerivedCategory.isGE_iff]
    intro i hi
    exact (Functor.map_isZero Γ (DerivedCategory.isZero_of_isGE P 0 i hi)).of_iso (hQ i)
  · intro M
    have : Γ.mapDerivedCategory.IsEquivalence := Stacks.Injectives.mapDerivedCategory_isEquivalence _
    let M' := Γ.objPreimage M
    let i : Γ.mapDerivedCategory.obj ((singleShift _ 1).obj M') ≅
        (singleShift (ModuleCat.{u + 1} (ZMod N)) 1).obj M :=
      (mapSingleShiftIso Γ M' 1).symm ≪≫ (singleShift _ 1).mapIso (Γ.objObjPreimageIso M)
    have key : ∀ g : Q ⟶ (singleShift (ModuleCat.{u + 1} (ZMod N)) 1).obj M, g = 0 := by
      intro g
      obtain ⟨g', hg'⟩ := Γ.mapDerivedCategory.map_surjective (g ≫ i.inv)
      rw [lowerShriek_hom_eq_zero j v M' g', Functor.map_zero] at hg'
      rw [← cancel_mono i.inv, ← hg', zero_comp]
    exact ⟨fun x y => (key x).trans (key y).symm⟩

/-- The complex `Rf_!(v_! ℤ/N)` is a compact object: maps out of it commute with direct sums. -/
theorem isCompactObject_lowerShriekUnit [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    [CompactSpace W] [QuasiSeparatedSpace W] [IsAffine V] :
    IsCompactObject.{u + 1} (lowerShriekUnit j v N) := by
  have hΓ := isEquivalence_etaleModuleGlobalSections_of_isSepClosed (ZMod N) k
  let Γ := etaleModuleGlobalSections.{u, 0} (ZMod N) (Spec (.of k))
  have : Γ.mapDerivedCategory.IsEquivalence := Stacks.Injectives.mapDerivedCategory_isEquivalence _
  exact (isCompactObject_iff_isCompactObject_obj Γ.mapDerivedCategory _).2
    ((StacksDraft.Perfect.isPerfect_iff_isCompactObject_max.{0, u + 1} _).1
      (isPerfect_globalSections_lowerShriekUnit j v))

variable (k N) in
omit [NeZero N] in
/-- The sheaf `ℤ/N` on `Spec k` is a compact object of the derived category. -/
theorem isCompactObject_pointUnit : IsCompactObject.{u + 1} (pointUnit N k) := by
  have hΓ := isEquivalence_etaleModuleGlobalSections_of_isSepClosed (ZMod N) k
  let Γ := etaleModuleGlobalSections.{u, 0} (ZMod N) (Spec (.of k))
  have : Γ.mapDerivedCategory.IsEquivalence := Stacks.Injectives.mapDerivedCategory_isEquivalence _
  let M : ModuleCat.{u + 1} (ZMod N) := ModuleCat.of (ZMod N) (ULift.{u + 1} (ZMod N))
  refine (isCompactObject_iff_isCompactObject_obj Γ.mapDerivedCategory _).2
    ((StacksDraft.Perfect.isPerfect_iff_isCompactObject_max.{0, u + 1} _).1 ?_)
  refine StacksDraft.Perfect.isPerfect_of_iso ((Γ.mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso (globalSectionsUnitSheafIso k N)) ?_
  let C : CochainComplex (ModuleCat.{u + 1} (ZMod N)) ℤ :=
    (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M
  have hC : ∀ i, i ≠ 0 → Subsingleton (C.X i) := fun i hi =>
    ModuleCat.subsingleton_of_isZero (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M i hi)
  let e : C.X 0 ≃ₗ[ZMod N] ULift.{u + 1} (ZMod N) :=
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).toLinearEquiv
  refine ⟨C, 0, 0, inferInstance, inferInstance, fun i => ?_, fun i => ?_,
    ⟨(DerivedCategory.singleFunctorIsoCompQ _ 0).app M⟩⟩
  · by_cases hi : i = 0
    · subst hi
      exact Module.Finite.equiv e.symm
    · have := hC i hi
      infer_instance
  · by_cases hi : i = 0
    · subst hi
      exact Module.Projective.of_equiv e.symm
    · have h1 := hC i hi
      have h2 : Module.Free (ZMod N) (C.X i) := Module.Free.of_subsingleton _ _
      exact Module.Projective.of_free

omit [NeZero N] in
/-- A complex on `Spec k` is zero if it has no maps from the shifts of `ℤ/N`. -/
theorem isZero_of_hom_pointUnit (Y : DerivedCategory (EtaleModules.{u, 0} (ZMod N) (Spec (.of k))))
    (hY : ∀ (n : ℤ) (g : (pointUnit N k)⟦n⟧ ⟶ Y), g = 0) : IsZero Y := by
  have hΓ := isEquivalence_etaleModuleGlobalSections_of_isSepClosed (ZMod N) k
  let Γ := etaleModuleGlobalSections.{u, 0} (ZMod N) (Spec (.of k))
  have hP := projective_unitSheaf_of_isSepClosed k N
  let O := unitSheaf (X := Spec (.of k)) N
  -- no maps from `ℤ/N` to a cohomology sheaf
  have h1 : ∀ (i : ℤ) (g : O ⟶ (DerivedCategory.homologyFunctor _ i).obj Y), g = 0 := by
    intro i g
    obtain ⟨g', rfl⟩ := (DerivedCategory.homologyFromSingleAddEquiv O Y i).surjective g
    have h2 : g' = 0 := by
      let e : (pointUnit N k)⟦-i⟧ ≅ (DerivedCategory.singleFunctor _ i).obj O :=
        ((DerivedCategory.singleFunctors _).shiftIso (-i) i 0 (by omega)).app O
      rw [← cancel_epi e.hom, hY (-i) (e.hom ≫ g'), comp_zero]
    rw [h2, map_zero]
  have h2 : ∀ i : ℤ, IsZero ((DerivedCategory.homologyFunctor _ i).obj Y) := by
    intro i
    let H := (DerivedCategory.homologyFunctor _ i).obj Y
    have hep : ∀ (A : ModuleCat.{u + 1} (ZMod N)), (∀ g : Γ.obj O ⟶ A, g = 0) → IsZero A := by
      intro A hA
      refine ModuleCat.isZero_of_iff_subsingleton.2 ⟨fun x y => ?_⟩
      have key : ∀ x : A, x = 0 := by
        intro x
        let l : ULift.{u + 1} (ZMod N) →ₗ[ZMod N] A :=
          (LinearMap.toSpanSingleton (ZMod N) A x).comp ULift.moduleEquiv.toLinearMap
        have h3 := hA ((globalSectionsUnitSheafIso k N).hom ≫ ModuleCat.ofHom l)
        have h4 : ModuleCat.ofHom l = 0 := by
          rw [← cancel_epi (globalSectionsUnitSheafIso k N).hom, h3, comp_zero]
        have h5 := congrArg (fun g : ModuleCat.of (ZMod N) (ULift.{u + 1} (ZMod N)) ⟶ A =>
          g.hom (ULift.up 1)) h4
        simpa [l] using h5
      rw [key x, key y]
    have h3 : IsZero (Γ.obj H) := by
      refine hep _ fun g => ?_
      obtain ⟨g', rfl⟩ := Γ.map_surjective g
      rw [h1 i g', Functor.map_zero]
    rw [IsZero.iff_id_eq_zero]
    apply Γ.map_injective
    rw [Functor.map_zero, ← (IsZero.iff_id_eq_zero _).1 h3, CategoryTheory.Functor.map_id]
  have h3 : Y.IsLE (-1) := (DerivedCategory.isLE_iff _ _).2 (fun i _ => h2 i)
  have h4 : Y.IsGE 0 := (DerivedCategory.isGE_iff _ _).2 (fun i _ => h2 i)
  exact DerivedCategory.TStructure.t.isZero Y (-1) 0 (by omega)

end SGA.SGA4.ExposeXVIII
