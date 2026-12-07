/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeIX.ConstructibleSetsFunctoriality
import SGA.SGA4.ExposeIX.Stratification
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.FiniteLocallyConstantIsConstructible
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.NoetherianStratification
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.StalkLocus
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.CoverTriangleModules
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.GeometricFibreSections

/-!
# SGA 4, Exposé IX, 2.4 (iv) for sheaves of sets, and 2.4 (v)

* 2.4 (v): let `X` be locally noetherian. Then `F` is constructible if and only if each point `x` lies in a subscheme `T` of `X`, contained in the
  closure of `x`, such that `F` is locally constant on `T`, with finite values (for modules: with values of finite type). So `T` is an open subset
  of the closure of `x`. For sheaves of sets: `isConstructible_iff_forall_point`; for sheaves of modules over a noetherian commutative ring:
  `isConstructibleEtaleModule_iff_forall_point`.
* 2.4 (iv), for a sheaf of sets on a quasi-compact and quasi-separated scheme, on the bounded étale site of Stacks: the set of points where the
  stalk is not empty is constructible (`isConstructible_setOf_nonempty_stalk`).
-/

universe u r

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology TopologicalSpace

namespace SGA.SGA4.ExposeIX

section Geometry

variable {X T : Scheme.{u}}

/-- A point `x` of a subscheme `T` lies in a closed subscheme of `T` contained in the closure of `x`. -/
theorem exists_isClosedImmersion_range_subset_closure (j : T ⟶ X) (t : T) :
    ∃ (T' : Scheme.{u}) (q : T' ⟶ T), IsClosedImmersion q ∧ j t ∈ Set.range (q ≫ j) ∧ Set.range (q ≫ j) ⊆ closure {j t} := by
  let I := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure {t})
  have hr : Set.range I.subschemeι = closure {t} := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hrange : Set.range (I.subschemeι ≫ j) = j '' closure {t} := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
    exact congrArg (j '' ·) hr
  refine ⟨I.subscheme, I.subschemeι, inferInstance, ?_, ?_⟩
  · rw [hrange]
    exact ⟨t, subset_closure rfl, rfl⟩
  · rw [hrange]
    refine (image_closure_subset_closure_image j.continuous).trans ?_
    rw [Set.image_singleton]

/-- The range of an immersion into a noetherian scheme is constructible. -/
theorem isConstructible_range_of_isImmersion [NoetherianSpace X] (j : T ⟶ X) [IsImmersion j] : Topology.IsConstructible (Set.range j) :=
  isConstructible_of_isLocallyClosed j.isLocallyClosed_range

end Geometry

section Sets

attribute [local instance 10000] CategoryTheory.hasSheafify_type_succ

variable {X : Scheme.{u}} (F : Sheaf X.smallEtaleTopology (Type (u + 1)))

/-- The inverse image of a locally constant sheaf with finite values is locally constant with finite values. -/
theorem isFiniteLocallyConstant_etaleInverseImage {T : Scheme.{u}} (q : T ⟶ X)
    (hF : Stacks.ConstantSheaf.IsFiniteLocallyConstant X.smallEtaleTopology F) :
    Stacks.ConstantSheaf.IsFiniteLocallyConstant T.smallEtaleTopology ((smallEtaleInverseImage.{u, 0} q).obj F) := by
  obtain ⟨B, hB⟩ := BigEtaleSite.exists_contains_of_small ({X, T} : Set Scheme.{u})
  have hX : B.Contains X := hB X (by simp)
  have hT : B.Contains T := hB T (by simp)
  refine (isFiniteLocallyConstant_sheafPullback_sheafEquiv_set_iff B (X := B.obj X hX) (T := B.obj T hT) (ObjectProperty.homMk q) F).1 ?_
  have h := (SmallEtale.isFiniteLocallyConstant_iff_toEtaleSite B X hX F).1 hF
  exact isFiniteLocallyConstant_smallEtaleSheafPullback' B (Type (u + 1)) _ _ (hH := h)

/-- A locally constant sheaf of sets with finite values is constructible. -/
theorem isConstructibleEtaleSetSheaf_of_isFiniteLocallyConstant
    (hF : Stacks.ConstantSheaf.IsFiniteLocallyConstant X.smallEtaleTopology F) : IsConstructibleEtaleSetSheaf F := by
  have hX := BigEtaleSite.contains_containing X
  rw [isConstructibleEtaleSetSheaf_iff_of_contains _ hX]
  have h := (SmallEtale.isFiniteLocallyConstant_iff_toEtaleSite _ X hX F).1 hF
  exact isConstructibleFiniteSheaf_of_isFiniteLocallyConstant (BigEtaleSite.containing X) ((BigEtaleSite.containing X).obj X hX) _ (hF := h)

/-- If `X` is noetherian, a sheaf of sets is constructible if each point lies in a subscheme on which it is constructible. -/
theorem isConstructible_of_forall_point_of_isNoetherian [IsNoetherian X]
    (h : ∀ x : X, ∃ (T : Scheme.{u}) (j : T ⟶ X), IsImmersion j ∧ x ∈ Set.range j ∧
      IsConstructibleEtaleSetSheaf ((smallEtaleInverseImage.{u, 0} j).obj F)) : IsConstructibleEtaleSetSheaf F := by
  let B := BigEtaleSite.containing X
  have hX : B.Contains X := BigEtaleSite.contains_containing X
  choose T j hj hx hF using h
  have hT (x : X) : B.Contains (T x) := Scheme.size_lt_of_mono_of_isStrongPrelimit B.cutoff_isStrongPrelimit (j x) hX
  let j' (x : X) : B.obj (T x) (hT x) ⟶ B.obj X hX := ObjectProperty.homMk (j x)
  have : CompactSpace (B.obj X hX).obj := inferInstanceAs (CompactSpace X)
  have : QuasiSeparatedSpace (B.obj X hX).obj := inferInstanceAs (QuasiSeparatedSpace X)
  rw [isConstructibleEtaleSetSheaf_iff_of_contains B hX]
  refine isConstructibleFiniteSheaf_of_constructible_immersion_cover B (B.obj X hX) _ _ j' hj
    (fun x ↦ isConstructible_range_of_isImmersion (j x)) (Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ⟨x, hx x⟩).symm
    fun x ↦ (isConstructibleSetSheaf_sheafPullback_iff B (j' x) F).2 (hF x)

/-- IX.2.4 (v), for sheaves of sets. -/
theorem isConstructible_iff_forall_point [IsLocallyNoetherian X] : IsConstructibleEtaleSetSheaf F ↔
    ∀ x : X, ∃ (T : Scheme.{u}) (j : T ⟶ X), IsImmersion j ∧ x ∈ Set.range j ∧ Set.range j ⊆ closure {x} ∧
      Stacks.ConstantSheaf.IsFiniteLocallyConstant T.smallEtaleTopology ((smallEtaleInverseImage.{u, 0} j).obj F) := by
  have hloc := isConstructible_iff_forall_openCover X.affineCover F
  have hnoeth (i : X.affineCover.I₀) : IsNoetherian (X.affineCover.X i) :=
    have : IsLocallyNoetherian (X.affineCover.X i) := isLocallyNoetherian_of_isOpenImmersion (X.affineCover.f i)
    { }
  refine ⟨fun hF x ↦ ?_, fun h ↦ hloc.2 fun i ↦ isConstructible_of_forall_point_of_isNoetherian _ fun y ↦ ?_⟩
  · obtain ⟨i, y, rfl⟩ := X.affineCover.exists_eq x
    obtain ⟨n, T, j, hj, -, -, hcov, hT⟩ := (isConstructible_iff_exists_stratification _).1 (hloc.1 hF i)
    obtain ⟨m, t, rfl⟩ := Set.mem_iUnion.1 (hcov.ge (Set.mem_univ y))
    obtain ⟨T', q, hq, ht, hr⟩ := exists_isClosedImmersion_range_subset_closure (j m ≫ X.affineCover.f i) t
    have := hj m
    refine ⟨T', q ≫ j m ≫ X.affineCover.f i, inferInstance, ht, hr, ?_⟩
    have h₁ := isFiniteLocallyConstant_etaleInverseImage _ q (hT m)
    have e : (smallEtaleInverseImage.{u, 0} q).obj ((smallEtaleInverseImage.{u, 0} (j m)).obj ((smallEtaleInverseImage.{u, 0} (X.affineCover.f i)).obj F)) ≅
        (smallEtaleInverseImage.{u, 0} (q ≫ j m ≫ X.affineCover.f i)).obj F :=
      (smallEtaleInverseImage.{u, 0} q).mapIso ((smallEtaleInverseImageComp.{u, 0} (j m) (X.affineCover.f i)).app F) ≪≫
        (smallEtaleInverseImageComp.{u, 0} q (j m ≫ X.affineCover.f i)).app F
    exact Stacks.ConstantSheaf.isFiniteLocallyConstant_congr _ e (hF := h₁)
  · obtain ⟨T, j, hj, ⟨t, ht⟩, -, hT⟩ := h (X.affineCover.f i y)
    let q := pullback.fst j (X.affineCover.f i)
    let p := pullback.snd j (X.affineCover.f i)
    refine ⟨pullback j (X.affineCover.f i), p, inferInstance, ?_, ?_⟩
    · obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := j) (g := X.affineCover.f i) t y ht
      exact ⟨z, hz⟩
    have h₁ := isConstructibleEtaleSetSheaf_of_isFiniteLocallyConstant _ (isFiniteLocallyConstant_etaleInverseImage _ q hT)
    have hw : q ≫ j = p ≫ X.affineCover.f i := pullback.condition
    have e : (smallEtaleInverseImage.{u, 0} q).obj ((smallEtaleInverseImage.{u, 0} j).obj F) ≅
        (smallEtaleInverseImage.{u, 0} p).obj ((smallEtaleInverseImage.{u, 0} (X.affineCover.f i)).obj F) :=
      (smallEtaleInverseImageComp.{u, 0} q j).app F ≪≫ eqToIso (by rw [hw]) ≪≫ ((smallEtaleInverseImageComp.{u, 0} p (X.affineCover.f i)).app F).symm
    exact isConstructibleSetSheaf_congr _ _ ((SmallEtale.sheafEquiv _ _ (BigEtaleSite.contains_containing _) (Type (u + 1))).inverse.mapIso e) h₁

end Sets

section Modules

variable (Λ : Type r) [CommRing Λ] [IsNoetherianRing Λ] {X : Scheme.{u}} (F : EtaleModules.{u, r} Λ X)

/-- If `X` is noetherian, a sheaf of modules is constructible if each point lies in a subscheme on which it is constructible. -/
theorem isConstructibleEtaleModule_of_forall_point_of_isNoetherian [IsNoetherian X]
    (h : ∀ x : X, ∃ (T : Scheme.{u}) (j : T ⟶ X), IsImmersion j ∧ x ∈ Set.range j ∧
      IsConstructibleEtaleModule Λ ((etaleModuleInverseImage.{u, r} Λ j).obj F)) : IsConstructibleEtaleModule Λ F := by
  choose T j hj hx hF using h
  exact isConstructibleEtaleModule_of_constructible_immersion_cover Λ F T j (fun x ↦ isConstructible_range_of_isImmersion (j x))
    (Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ⟨x, hx x⟩) hF

/-- IX.2.4 (v), for sheaves of modules over a commutative noetherian ring. -/
theorem isConstructibleEtaleModule_iff_forall_point [IsLocallyNoetherian X] : IsConstructibleEtaleModule Λ F ↔
    ∀ x : X, ∃ (T : Scheme.{u}) (j : T ⟶ X), IsImmersion j ∧ x ∈ Set.range j ∧ Set.range j ⊆ closure {x} ∧
      Stacks.ConstantSheaf.IsFiniteTypeLocallyConstantModuleSheaf.{u, u + 1, r} T.smallEtaleTopology Λ
        ((etaleModuleInverseImage.{u, r} Λ j).obj F) := by
  have hnoeth (i : X.affineCover.I₀) : IsNoetherian (X.affineCover.X i) :=
    have : IsLocallyNoetherian (X.affineCover.X i) := isLocallyNoetherian_of_isOpenImmersion (X.affineCover.f i)
    { }
  have hiso {Y : Scheme.{u}} {G G' : EtaleModules.{u, r} Λ Y} (e : G ≅ G') (hG : IsConstructibleEtaleModule Λ G) : IsConstructibleEtaleModule Λ G' :=
    (isWeakSerreClass_isConstructibleEtaleModule.{u, r} Λ Y).toIsClosedUnderIsomorphisms.of_iso e hG
  let comp {X₁ X₂ X₃ : Scheme.{u}} (q : X₁ ⟶ X₂) (j : X₂ ⟶ X₃) (G : EtaleModules.{u, r} Λ X₃) :
      (etaleModuleInverseImage.{u, r} Λ q).obj ((etaleModuleInverseImage.{u, r} Λ j).obj G) ≅ (etaleModuleInverseImage.{u, r} Λ (q ≫ j)).obj G :=
    ((etaleModuleInverseImageCompIso.{u, r} Λ q j).app G).symm
  refine ⟨fun hF x ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨i, y, rfl⟩ := X.affineCover.exists_eq x
    obtain ⟨n, T, j, hj, -, -, hcov, hT⟩ := exists_stratification_of_isConstructibleEtaleModule Λ _
      (isConstructibleEtaleModule_inverseImage Λ (X.affineCover.f i) F hF)
    obtain ⟨m, t, rfl⟩ := Set.mem_iUnion.1 (hcov.ge (Set.mem_univ y))
    obtain ⟨T', q, hq, ht, hr⟩ := exists_isClosedImmersion_range_subset_closure (j m ≫ X.affineCover.f i) t
    have := hj m
    refine ⟨T', q ≫ j m ≫ X.affineCover.f i, inferInstance, ht, hr, ?_⟩
    have h₁ := isFiniteTypeLocallyConstantModuleSheaf_etaleModuleInverseImage Λ q _ (hT m)
    exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso
      (P := Stacks.ConstantSheaf.IsFiniteTypeLocallyConstantModuleSheaf.{u, u + 1, r} T'.smallEtaleTopology Λ)
      ((etaleModuleInverseImage.{u, r} Λ q).mapIso (comp (j m) (X.affineCover.f i) F) ≪≫ comp q (j m ≫ X.affineCover.f i) F) h₁
  · rw [isConstructibleEtaleModule_iff_forall_etaleModuleRestriction Λ F (fun i ↦ X.affineCover.X i) (fun i ↦ X.affineCover.f i)
      (Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 (X.affineCover.exists_eq x))]
    refine fun i ↦ hiso ((etaleModuleInverseImageRestrictionIso.{u, r} Λ (X.affineCover.f i)).app F)
      (isConstructibleEtaleModule_of_forall_point_of_isNoetherian Λ _ fun y ↦ ?_)
    obtain ⟨T, j, hj, ⟨t, ht⟩, -, hT⟩ := h (X.affineCover.f i y)
    let q := pullback.fst j (X.affineCover.f i)
    let p := pullback.snd j (X.affineCover.f i)
    refine ⟨pullback j (X.affineCover.f i), p, inferInstance, ?_, ?_⟩
    · obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := j) (g := X.affineCover.f i) t y ht
      exact ⟨z, hz⟩
    have h₁ := Scheme.isConstructibleEtaleModule_of_isLocallyConstant Λ _
      (isFiniteTypeLocallyConstantModuleSheaf_etaleModuleInverseImage Λ q _ hT)
    have hw : q ≫ j = p ≫ X.affineCover.f i := pullback.condition
    exact hiso (comp q j F ≪≫ eqToIso (by rw [hw]) ≪≫ (comp p (X.affineCover.f i) F).symm) h₁

end Modules

section Loci

/-- IX.2.4 (iv), for sheaves of sets on a quasi-compact and quasi-separated scheme of a big étale site (Stacks' bounded étale site): the set of points where
the stalk of a constructible sheaf is not empty is constructible. (On any scheme, use this on quasi-compact open subsets.) -/
theorem isConstructible_setOf_nonempty_stalk (B : BigEtaleSite.{u}) (X : B.Scheme) [CompactSpace X.obj] [QuasiSeparatedSpace X.obj]
    (F : Sheaf (SmallEtale.topology B X.obj X.property) (Type (u + 1))) (hF : IsConstructibleSetSheaf B X F) :
    Topology.IsConstructible {x : X.obj | ∃ t : GeometricPoint X.obj, t.LiesOver x ∧
      Nonempty ((etaleStalkPresheafFunctor B X.obj X.property t (Type (u + 1))).obj F.obj)} :=
  isConstructible_setOf_exists_geometricPoint_property_etaleStalk_map B X (𝟙 F) hF hF (fun A _ _ ↦ Nonempty A)
    fun _ _ _ _ _ _ a _ _ ↦ ⟨fun ⟨x⟩ ↦ ⟨a x⟩, fun ⟨x⟩ ↦ ⟨a.symm x⟩⟩

end Loci

end SGA.SGA4.ExposeIX
