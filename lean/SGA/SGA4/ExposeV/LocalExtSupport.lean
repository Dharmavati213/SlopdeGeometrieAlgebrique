/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeV.LocalExt

/-!
# SGA 4 V 6.7–6.10: `ℰxt` with support in a closed part

`X` is a small ringed site with a sheaf of commutative rings `A`. An open of the topos is given by a
presheaf of sets `U` with at most one section over each object. Its closed complement is `Z`.

* `closedModule U`: the module `A_Z = A/A_U`. It is flat (`isFlat_closedModule`, 1.3.3).
* `supportModule U = ℋom(A_Z, -)`: the functor `ℋ⁰_Z`, sections with support in `Z`.
* `supportSheafHomIso`: 6.7.
* `localExtSupport`, `localExtSupportIso`: 6.8.1–6.8.3.
* `exists_localExtSupportSpectralSequence₁`, `₂`: 6.9.1.
* `exists_extSupportSpectralSequence₁`, `₂`, `₃`: 6.9.2.
* `localExtSupportSheafIso`: 6.9 (3).
* `exists_localExtSupport_longExact`, `exists_localExtSupport_open_longExact`: 6.10.
-/

universe w

open CategoryTheory Limits Opposite Abelian Stacks.Cohomology

namespace SGA.SGA4.ExposeV

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {X : AlgebraicGeometry.RingedSite.{w, w, w}}

/-! ### Two tensor products in a row -/

section Tensor

open MonoidalCategory

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor

/-- `(P ⊗ B) ⊗ M = P ⊗ (B ⊗ M)`, naturally in `P`. -/
noncomputable def tensorWithAssoc (B M : SiteModules X) :
    tensorWith B ⋙ tensorWith M ≅ tensorWith ((tensorWith M).obj B) :=
  (tensorRightTensor B M).symm

/-- `A ⊗ M = M`. -/
noncomputable def unitTensorIso (M : SiteModules X) :
    (tensorWith M).obj (SheafOfModules.unit (Stacks.SheafOfModules.Tensor.ringSheaf X.O)) ≅ M :=
  λ_ M

end Tensor

/-- `B ⊗ M = M ⊗ B`. -/
noncomputable def tensorComm (B M : SiteModules X) : (tensorWith B).obj M ≅ (tensorWith M).obj B :=
  (tensorLeftIso M).app B

/-- `ℋom(B, ℋom(M, N)) = ℋom(B ⊗ M, N)`, naturally in `N`. -/
noncomputable def sheafHomSheafHomIso (B M : SiteModules X) :
    sheafHomFrom M ⋙ sheafHomFrom B ≅ sheafHomFrom ((tensorWith M).obj B) :=
  (((tensorHomAdjunction B).comp (tensorHomAdjunction M)).ofNatIsoLeft
    (tensorWithAssoc B M)).rightAdjointUniq (tensorHomAdjunction _)

/-- Isomorphic modules have the same functor `ℋom`. -/
noncomputable def sheafHomFromIso {M M' : SiteModules X} (e : M ≅ M') :
    sheafHomFrom M ≅ sheafHomFrom M' where
  hom := sheafHomRestrict e.inv
  inv := sheafHomRestrict e.hom
  hom_inv_id := by
    refine NatTrans.ext (funext fun N ↦ ?_)
    have h := (sheafHomTo N).map_comp e.hom e.inv
    rw [e.hom_inv_id, (sheafHomTo N).map_id] at h
    exact (congrArg Quiver.Hom.unop h).symm
  inv_hom_id := by
    refine NatTrans.ext (funext fun N ↦ ?_)
    have h := (sheafHomTo N).map_comp e.inv e.hom
    rw [e.inv_hom_id, (sheafHomTo N).map_id] at h
    exact (congrArg Quiver.Hom.unop h).symm

/-! ### The module `A_Z` -/

section Closed

variable (U : X.Cᵒᵖ ⥤ Type w)

/-- The presheaf of rings of the site. -/
abbrev presheafOfRings (X : AlgebraicGeometry.RingedSite.{w, w, w}) : X.Cᵒᵖ ⥤ RingCat.{w} :=
  (Stacks.SheafOfModules.Tensor.ringSheaf X.O).obj

/-- The map from `U` to the presheaf with one section. -/
def toPoint : U ⟶ (Functor.const X.Cᵒᵖ).obj PUnit.{w + 1} where
  app _ := ↾fun _ ↦ PUnit.unit

/-- The presheaf sequence `A[U] → A[*] → A[*]/A[U]`. -/
noncomputable abbrev closedPresheafSequence :
    ShortComplex (PresheafOfModules.{w} (presheafOfRings X)) :=
  ShortComplex.mk ((PresheafOfModules.free (presheafOfRings X)).map (toPoint U))
    (cokernel.π _) (cokernel.condition _)

theorem mono_closedPresheafSequence_f [∀ V, Subsingleton (U.obj V)] :
    Mono (closedPresheafSequence U).f := by
  refine PresheafOfModules.mono_of_injective fun {V} ↦ ?_
  exact Finsupp.mapDomain_injective fun _ _ _ ↦ Subsingleton.elim _ _

theorem shortExact_closedPresheafSequence [∀ V, Subsingleton (U.obj V)] :
    (closedPresheafSequence U).ShortExact where
  exact := ShortComplex.exact_cokernel _
  mono_f := mono_closedPresheafSequence_f U

/-- The sections of `A[*]/A[U]` over `V` are zero if `U` has a section over `V`, and they are `A(V)`
if not. In both cases they form a flat module. -/
theorem flat_closedPresheafSequence [∀ V, Subsingleton (U.obj V)] (V : X.Cᵒᵖ) :
    Module.Flat (X.O.obj.obj V) ((closedPresheafSequence U).X₃.obj V) := by
  have hS := (shortExact_closedPresheafSequence U).map_of_exact
    (PresheafOfModules.evaluation.{w} (presheafOfRings X) V)
  have hsurj := hS.moduleCat_surjective_g
  have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hS.exact
  let π : (PUnit.{w + 1} →₀ X.O.obj.obj V) →ₗ[X.O.obj.obj V]
      ((closedPresheafSequence U).X₃.obj V) := ((closedPresheafSequence U).g.app V).hom
  obtain hV | hV := isEmpty_or_nonempty (U.obj V)
  · -- the first term is zero, so the third term is isomorphic to the second one
    have hinj : Function.Injective π := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨y, rfl⟩ := (hex x).1 hx
      have : Subsingleton (U.obj V →₀ X.O.obj.obj V) := inferInstance
      have hy : y = 0 := Subsingleton.elim (α := (U.obj V →₀ X.O.obj.obj V)) y 0
      rw [hy]
      exact map_zero _
    exact Module.Flat.of_linearEquiv (LinearEquiv.ofBijective π ⟨hinj, hsurj⟩).symm
  · -- the first map is surjective, so the third term is zero
    have hzero : Subsingleton ((closedPresheafSequence U).X₃.obj V) := by
      refine subsingleton_of_forall_eq 0 fun z ↦ ?_
      obtain ⟨x, rfl⟩ := hsurj z
      refine (hex x).2 ?_
      refine Finsupp.mapDomain_surjective (f := fun _ : U.obj V ↦ PUnit.unit.{w + 1}) ?_ x
      exact fun _ ↦ ⟨hV.some, rfl⟩
    infer_instance

/-- The sheaf associated with a presheaf of modules. -/
noncomputable abbrev moduleSheafify (X : AlgebraicGeometry.RingedSite.{w, w, w}) :
    PresheafOfModules.{w} (presheafOfRings X) ⥤ SiteModules X :=
  PresheafOfModules.sheafification.{w} (𝟙 (presheafOfRings X))

/-- The sequence `A_U → A → A_Z` of sheaves of modules. The middle term is `A[*]`, which is `A`
(`freeModulePointIso`). -/
noncomputable abbrev closedSequence : ShortComplex (SiteModules X) :=
  (closedPresheafSequence U).map (moduleSheafify X)

/-- The module `A_Z = A/A_U` of the closed part. -/
noncomputable abbrev closedModule : SiteModules X :=
  (moduleSheafify X).obj (closedPresheafSequence U).X₃

theorem shortExact_closedSequence [∀ V, Subsingleton (U.obj V)] :
    (closedSequence U).ShortExact :=
  (shortExact_closedPresheafSequence U).map_of_exact (moduleSheafify X)

/-- V.1.3.3: the module `A_Z` is flat. -/
theorem isFlat_closedModule [∀ V, Subsingleton (U.obj V)] : IsFlatModule (closedModule U) :=
  Stacks.SheafOfModules.FlatSheafification.isFlat_sheafification X.J
    (O := X.O.obj) (Osharp := X.O) (Stacks.ringSheafCompare X.O) _
    (AlgebraicGeometry.SheafOfModules.PresheafOfModules.isFlat_of_objectwise_flat _
      fun V ↦ flat_closedPresheafSequence U V)

/-- The map `A[*] → A` of presheaves of modules. -/
noncomputable def freePointHom : PresheafOfModules.freeObj (R := presheafOfRings X)
    ((Functor.const X.Cᵒᵖ).obj PUnit.{w + 1}) ⟶ PresheafOfModules.unit (presheafOfRings X) :=
  PresheafOfModules.freeObjDesc
    { app := fun V ↦ ↾fun _ ↦ (1 : (presheafOfRings X).obj V)
      naturality := fun V W f ↦ by
        ext x
        exact (map_one ((presheafOfRings X).map f).hom).symm }

theorem freePointHom_single (V : X.Cᵒᵖ) (r : X.O.obj.obj V) :
    (freePointHom (X := X)).app V (Finsupp.single PUnit.unit r : PUnit.{w + 1} →₀ X.O.obj.obj V) =
      r := by
  have h := ModuleCat.freeDesc_apply (R := (presheafOfRings X).obj V)
    (M := (PresheafOfModules.unit (presheafOfRings X)).obj V)
    (↾fun _ : PUnit.{w + 1} ↦ (1 : (presheafOfRings X).obj V)) PUnit.unit
  have hr : (Finsupp.single PUnit.unit r : PUnit.{w + 1} →₀ X.O.obj.obj V) =
      r • Finsupp.single PUnit.unit 1 := by simp
  rw [hr]
  refine (map_smul ((freePointHom (X := X)).app V).hom r _).trans ?_
  refine (congrArg (r • ·) h).trans ?_
  exact mul_one r

instance : IsIso (freePointHom (X := X)) := by
  have h₁ : Mono (freePointHom (X := X)) := by
    refine PresheafOfModules.mono_of_injective fun {V} x y hxy ↦ ?_
    have key (z : PUnit.{w + 1} →₀ X.O.obj.obj V) : ∃ r, Finsupp.single PUnit.unit r = z :=
      ⟨z PUnit.unit, (Finsupp.unique_single z).symm⟩
    obtain ⟨r, rfl⟩ := key x
    obtain ⟨t, rfl⟩ := key y
    have e : r = t :=
      (freePointHom_single V r).symm.trans (hxy.trans (freePointHom_single V t))
    rw [e]
  have h₂ : Epi (freePointHom (X := X)) :=
    PresheafOfModules.epi_of_surjective fun {V} r ↦ ⟨_, freePointHom_single V r⟩
  exact isIso_of_mono_of_epi _

/-- `A[*] = A`. -/
noncomputable def freeModulePointIso :
    freeModule (X := X) ((Functor.const X.Cᵒᵖ).obj PUnit.{w + 1}) ≅
      SheafOfModules.unit (Stacks.SheafOfModules.Tensor.ringSheaf X.O) :=
  (moduleSheafify X).mapIso (asIso freePointHom) ≪≫
    SheafOfModules.counitIso X.O (SheafOfModules.unit _)

end Closed

/-! ### 6.7, 6.8: `ℋom` and `ℰxt` with support in `Z` -/

section Support

variable (U : X.Cᵒᵖ ⥤ Type w)

/-- The functor `ℋ⁰_Z`, as `ℋom(A_Z, -)`. Its sections over `V` are the sections over `V` that
vanish on `U`, by the exact sequence `A_U → A → A_Z → 0`. -/
noncomputable abbrev supportModule : SiteModules X ⥤ SiteModules X :=
  sheafHomFrom (closedModule U)

/-- The module `M_Z = A_Z ⊗ M`. -/
noncomputable abbrev closedTensor (M : SiteModules X) : SiteModules X :=
  (tensorWith M).obj (closedModule U)

/-- V.6.8.1: the functor `N ↦ ℋom_Z(M, N) = ℋ⁰_Z(ℋom(M, N))`. -/
noncomputable abbrev supportSheafHom (M : SiteModules X) : SiteModules X ⥤ SiteModules X :=
  sheafHomFrom M ⋙ supportModule U

/-- V.6.7: `ℋ⁰_Z(ℋom(M, N)) = ℋom(M ⊗ A_Z, N)`, naturally in `N`. -/
noncomputable def supportSheafHomIso (M : SiteModules X) :
    supportSheafHom U M ≅ sheafHomFrom (closedTensor U M) :=
  sheafHomSheafHomIso (closedModule U) M

/-- V.6.7: `ℋom(M, ℋ⁰_Z(N)) = ℋom(M ⊗ A_Z, N)`, naturally in `N`. -/
noncomputable def sheafHomSupportIso (M : SiteModules X) :
    supportModule U ⋙ sheafHomFrom M ≅ sheafHomFrom (closedTensor U M) :=
  sheafHomSheafHomIso M (closedModule U) ≪≫ sheafHomFromIso (tensorComm (closedModule U) M)

/-- V.6.8: the sheaves `ℰxt^q_Z(M, N)`, derived functors of `N ↦ ℋom_Z(M, N)`. -/
noncomputable abbrev localExtSupport (M : SiteModules X) (q : ℕ) : SiteModules X ⥤ SiteModules X :=
  (supportSheafHom U M).rightDerived q

/-- V.6.8.2: `ℰxt^0_Z(M, N) = ℋom_Z(M, N)`. -/
noncomputable def localExtSupportZeroIso (M : SiteModules X) :
    localExtSupport U M 0 ≅ supportSheafHom U M :=
  (supportSheafHom U M).rightDerivedZeroIsoSelf

/-- V.6.8.3: `ℰxt^q_Z(M, N) = ℰxt^q(M_Z, N)`, naturally in `N`. -/
noncomputable def localExtSupportIso (M : SiteModules X) (q : ℕ) :
    localExtSupport U M q ≅ localExt (closedTensor U M) q :=
  Functor.rightDerivedIsoOfNatIso (supportSheafHomIso U M) q

/-- V.6.9 (3): the abelian sheaf of `ℰxt^q_Z(M, N)` is associated with the presheaf of the groups
`Ext^q(V; M_Z, N)`, which are `Ext^q_Z(V; M, N)` by 6.8.7. -/
noncomputable def localExtSupportSheafIso (M : SiteModules X) (q : ℕ) :
    localExtSupport U M q ⋙ abelianSheaf X ≅
      extPresheaf (closedTensor U M) q ⋙ presheafToSheaf X.J AddCommGrpCat.{w} :=
  Functor.isoWhiskerRight (localExtSupportIso U M q) _ ≪≫ localExtSheafIso (closedTensor U M) q

/-- V.6.8.6, 6.8.7: the sections of `ℋom_Z(M, N)` over `K` are the maps `A[K] ⊗ M_Z → N`. So the
derived functors `Ext^n_Z(K; M, N)` are `Ext^n(K; M_Z, N)`. -/
noncomputable def homSupportIso (K : X.Cᵒᵖ ⥤ Type w) (M : SiteModules X) :
    supportSheafHom U M ⋙ preadditiveCoyoneda.obj (op (freeModule K)) ≅
      preadditiveCoyoneda.obj (op (freeTensor K (closedTensor U M))) :=
  Functor.isoWhiskerRight (supportSheafHomIso U M) _ ≪≫ homLocalExtZeroIso K (closedTensor U M)

variable [∀ V, Subsingleton (U.obj V)]

/-- The tensor product of two flat modules is flat. -/
theorem isFlat_tensorWith (P Q : SiteModules X) (hP : IsFlatModule P) (hQ : IsFlatModule Q) :
    IsFlatModule ((tensorWith Q).obj P) := by
  obtain ⟨h₁, h₂⟩ := (exactFunctor_iff _).1 hP
  obtain ⟨h₃, h₄⟩ := (exactFunctor_iff _).1 hQ
  have : PreservesFiniteLimits (tensorWith P ⋙ tensorWith Q) := comp_preservesFiniteLimits _ _
  have : PreservesFiniteColimits (tensorWith P ⋙ tensorWith Q) :=
    comp_preservesFiniteColimits _ _
  exact (exactFunctor_iff _).2 ⟨preservesFiniteLimits_of_natIso (tensorWithAssoc P Q),
    preservesFiniteColimits_of_natIso (tensorWithAssoc P Q)⟩

/-- `ℰxt^q(P, ℋom(M, I)) = 0` for `q ≥ 1`, if `P` is flat and `I` is injective. -/
theorem isZero_localExt_sheafHom (P : SiteModules X) (hP : IsFlatModule P) (M I : SiteModules X)
    [Injective I] (q : ℕ) : IsZero ((localExt P (q + 1)).obj ((sheafHomFrom M).obj I)) := by
  have hzero : IsZero ((extPresheaf P (q + 1)).obj ((sheafHomFrom M).obj I)) := by
    rw [Functor.isZero_iff]
    intro V
    obtain ⟨e⟩ := nonempty_extPresheaf_iso P (q + 1) V.unop
    have := subsingleton_ext_sheafHom M I (freeTensor (yoneda.obj V.unop) P)
      (isFlat_tensorWith _ _ (isFlat_freeModule _) hP) q
    exact (AddCommGrpCat.isZero_iff_subsingleton.2 this).of_iso (e.app _)
  have h : IsZero ((abelianSheaf X).obj ((localExt P (q + 1)).obj ((sheafHomFrom M).obj I))) :=
    ((presheafToSheaf X.J AddCommGrpCat.{w}).map_isZero hzero).of_iso
      ((localExtSheafIso P (q + 1)).app _)
  rw [IsZero.iff_id_eq_zero] at h ⊢
  refine (abelianSheaf X).map_injective ?_
  rw [(abelianSheaf X).map_id, (abelianSheaf X).map_zero]
  exact h

/-- `ℋ⁰_Z` and the functors "sections over `K` with support in `Z`" see `ℋom(M, I)`, `I` injective,
as an acyclic module. This is V.6.6 (1) for the flasque module `ℋom(M, I)`. -/
theorem rightAcyclic_supportModule (M I : SiteModules X) [Injective I] :
    (supportModule U).rightAcyclic ((sheafHomFrom M).obj I) := by
  rw [Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived]
  intro p hp
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hp
  exact isZero_localExt_sheafHom _ (isFlat_closedModule U) M I p

theorem rightAcyclic_flat (P : SiteModules X) (hP : IsFlatModule P) (M I : SiteModules X)
    [Injective I] : (preadditiveCoyoneda.obj (op P)).rightAcyclic ((sheafHomFrom M).obj I) := by
  have : HasExt.{w} (SiteModules X) := inferInstance
  rw [Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived]
  intro p hp
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hp
  obtain ⟨e⟩ := ModuleSheafCohomology.nonempty_extFunctorObj_iso_rightDerived
    (preadditiveCoyoneda.obj (op P)) P (Iso.refl _) (p + 1)
  have := subsingleton_ext_sheafHom M I P hP p
  exact (AddCommGrpCat.isZero_iff_subsingleton.2 this).of_iso (e.app _).symm

/-- V.4.11 (2): if `I` is injective, so is `ℋ⁰_Z(I)`. -/
instance : (supportModule U).PreservesInjectiveObjects :=
  have : PreservesFiniteLimits (tensorWith (closedModule U)) :=
    ((exactFunctor_iff _).1 (isFlat_closedModule U)).1
  ⟨fun {I} hI ↦ (tensorHomAdjunction (closedModule U)).map_injective I hI⟩

/-! ### 6.9: spectral sequences -/

/-- V.6.9.1, first spectral sequence, existence:
`ℋ^p_Z(ℰxt^q(M, N)) ⇒ ℰxt^{p+q}_Z(M, N)`. -/
theorem exists_localExtSupportSpectralSequence₁ (M N : SiteModules X) :
    ∃ E : CohomologicalSpectralSequence (SiteModules X) 0,
      (∀ p q : ℤ, Nonempty ((E.page 2 zero_le_two).X (p, q) ≅
        ((supportModule U).rightDerivedPlus p).obj (((sheafHomFrom M).rightDerivedPlus q).obj N))) ∧
      SpectralSequence.AbutsTo E (fun n ↦ ((supportSheafHom U M).rightDerivedPlus n).obj N) := by
  obtain ⟨L, hrest⟩ := Functor.exists_abutsTo_homology_rightDerivedFunctorPlus_comp
    (sheafHomFrom M) (supportModule U) (fun I _ ↦ rightAcyclic_supportModule U M I)
    ((DerivedCategory.Plus.singleFunctor (SiteModules X) 0).obj N)
  obtain ⟨E, -, hE, habuts⟩ :=
    hrest _ (fun _ _ ↦ rfl) _ (fun _ _ _ ↦ rfl) _ (fun _ _ _ ↦ rfl)
  exact ⟨E, hE, habuts⟩

/-- V.6.9.1, second spectral sequence, existence:
`ℰxt^p(M, ℋ^q_Z(N)) ⇒ ℰxt^{p+q}_Z(M, N)`. -/
theorem exists_localExtSupportSpectralSequence₂ (M N : SiteModules X) :
    ∃ E : CohomologicalSpectralSequence (SiteModules X) 0,
      (∀ p q : ℤ, Nonempty ((E.page 2 zero_le_two).X (p, q) ≅
        ((sheafHomFrom M).rightDerivedPlus p).obj (((supportModule U).rightDerivedPlus q).obj N))) ∧
      SpectralSequence.AbutsTo E (fun n ↦ ((supportSheafHom U M).rightDerivedPlus n).obj N) := by
  obtain ⟨E, h₁, h₂⟩ := exists_compositeSpectralSequence (supportModule U) (sheafHomFrom M) N
  exact ⟨E, h₁, h₂.of_iso fun n ↦
    (Stacks.Cohomology.HigherDirectImagePresheaf.rightDerivedPlusNatIsoOfIso
      (sheafHomSupportIso U M ≪≫ (supportSheafHomIso U M).symm) n).app N⟩

/-- The sections over `K` with support in `Z` of `ℋom(M, N)` are the maps `A[K] ⊗ M_Z → N`. -/
noncomputable def homSupportIso' (K : X.Cᵒᵖ ⥤ Type w) (M : SiteModules X) :
    sheafHomFrom M ⋙ preadditiveCoyoneda.obj (op (freeTensor K (closedModule U))) ≅
      preadditiveCoyoneda.obj (op (freeTensor K (closedTensor U M))) :=
  homCompIso (tensorHomAdjunction M) (freeTensor K (closedModule U)) ≪≫
    preadditiveCoyoneda.mapIso ((tensorWithAssoc (closedModule U) M).app (freeModule K)).symm.op

/-- V.6.9.2, first spectral sequence, existence:
`H^p_Z(K, ℰxt^q(M, N)) ⇒ Ext^{p+q}_Z(K; M, N)`. Here `H^p_Z(K, -)` is the `p`-th derived functor of
`Hom(A[K] ⊗ A_Z, -)`, and `Ext^n_Z(K; M, -)` is that of `Hom(A[K] ⊗ M_Z, -)` (6.8.7). -/
theorem exists_extSupportSpectralSequence₁ (K : X.Cᵒᵖ ⥤ Type w) (M N : SiteModules X) :
    ∃ E : CohomologicalSpectralSequence AddCommGrpCat.{w} 0,
      (∀ p q : ℤ, Nonempty ((E.page 2 zero_le_two).X (p, q) ≅
        ((preadditiveCoyoneda.obj (op (freeTensor K (closedModule U)))).rightDerivedPlus p).obj
          (((sheafHomFrom M).rightDerivedPlus q).obj N))) ∧
      SpectralSequence.AbutsTo E (fun n ↦
        ((preadditiveCoyoneda.obj (op (freeTensor K (closedTensor U M)))).rightDerivedPlus n).obj
          N) := by
  obtain ⟨L, hrest⟩ := Functor.exists_abutsTo_homology_rightDerivedFunctorPlus_comp
    (sheafHomFrom M) (preadditiveCoyoneda.obj (op (freeTensor K (closedModule U))))
    (fun I _ ↦ rightAcyclic_flat _
      (isFlat_tensorWith _ _ (isFlat_freeModule K) (isFlat_closedModule U)) M I)
    ((DerivedCategory.Plus.singleFunctor (SiteModules X) 0).obj N)
  obtain ⟨E, -, hE, habuts⟩ :=
    hrest _ (fun _ _ ↦ rfl) _ (fun _ _ _ ↦ rfl) _ (fun _ _ _ ↦ rfl)
  exact ⟨E, hE, habuts.of_iso fun n ↦
    (Stacks.Cohomology.HigherDirectImagePresheaf.rightDerivedPlusNatIsoOfIso
      (homSupportIso' U K M) n).app N⟩

omit [∀ V, Subsingleton (U.obj V)] in
/-- V.6.9.2, second spectral sequence, existence:
`H^p(K, ℰxt^q_Z(M, N)) ⇒ Ext^{p+q}_Z(K; M, N)`. The sheaves `ℰxt^q_Z(M, N)` are written as
`ℰxt^q(M_Z, N)` (6.8.3). -/
theorem exists_extSupportSpectralSequence₂ (K : X.Cᵒᵖ ⥤ Type w) (M N : SiteModules X) :
    ∃ E : CohomologicalSpectralSequence AddCommGrpCat.{w} 0,
      (∀ p q : ℤ, Nonempty ((E.page 2 zero_le_two).X (p, q) ≅
        ((preadditiveCoyoneda.obj (op (freeModule K))).rightDerivedPlus p).obj
          (((sheafHomFrom (closedTensor U M)).rightDerivedPlus q).obj N))) ∧
      SpectralSequence.AbutsTo E (fun n ↦
        ((preadditiveCoyoneda.obj (op (freeTensor K (closedTensor U M)))).rightDerivedPlus n).obj
          N) :=
  exists_localExtSpectralSequence K (closedTensor U M) N

/-- V.6.9.2, third spectral sequence, existence:
`Ext^p(K; M, ℋ^q_Z(N)) ⇒ Ext^{p+q}_Z(K; M, N)`. -/
theorem exists_extSupportSpectralSequence₃ (K : X.Cᵒᵖ ⥤ Type w) (M N : SiteModules X) :
    ∃ E : CohomologicalSpectralSequence AddCommGrpCat.{w} 0,
      (∀ p q : ℤ, Nonempty ((E.page 2 zero_le_two).X (p, q) ≅
        ((preadditiveCoyoneda.obj (op (freeTensor K M))).rightDerivedPlus p).obj
          (((supportModule U).rightDerivedPlus q).obj N))) ∧
      SpectralSequence.AbutsTo E (fun n ↦
        ((preadditiveCoyoneda.obj (op (freeTensor K (closedTensor U M)))).rightDerivedPlus n).obj
          N) := by
  obtain ⟨E, h₁, h₂⟩ := exists_compositeSpectralSequence (supportModule U)
    (preadditiveCoyoneda.obj (op (freeTensor K M))) N
  let e : supportModule U ⋙ preadditiveCoyoneda.obj (op (freeTensor K M)) ≅
      preadditiveCoyoneda.obj (op (freeTensor K (closedTensor U M))) :=
    Functor.isoWhiskerLeft (supportModule U) (homLocalExtZeroIso K M).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (sheafHomSupportIso U M) _ ≪≫
      homLocalExtZeroIso K (closedTensor U M)
  exact ⟨E, h₁, h₂.of_iso fun n ↦
    (Stacks.Cohomology.HigherDirectImagePresheaf.rightDerivedPlusNatIsoOfIso e n).app N⟩

/-! ### 6.10: long exact sequences -/

/-- V.6.10: `ℰxt^q_Z(M, N)` is a δ-functor in `N`. -/
noncomputable def localExtSupportDeltaFunctor (M : SiteModules X) :
    DeltaFunctor (SiteModules X) (SiteModules X) :=
  Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives (supportSheafHom U M)

omit [∀ V, Subsingleton (U.obj V)] in
/-- The functor `M ↦ M_Z`. -/
noncomputable def closedTensorFunctor : SiteModules X ⥤ SiteModules X :=
  (Stacks.SheafOfModules.Tensor.sheafTensor X.O).obj (closedModule U)

theorem preservesFiniteLimits_closedTensorFunctor :
    PreservesFiniteLimits (closedTensorFunctor U) :=
  have : PreservesFiniteLimits (tensorWith (closedModule U)) :=
    ((exactFunctor_iff _).1 (isFlat_closedModule U)).1
  preservesFiniteLimits_of_natIso (tensorLeftIso (closedModule U)).symm

theorem preservesFiniteColimits_closedTensorFunctor :
    PreservesFiniteColimits (closedTensorFunctor U) :=
  have : PreservesFiniteColimits (tensorWith (closedModule U)) :=
    ((exactFunctor_iff _).1 (isFlat_closedModule U)).2
  preservesFiniteColimits_of_natIso (tensorLeftIso (closedModule U)).symm

omit [∀ V, Subsingleton (U.obj V)] in
instance : (closedTensorFunctor U).Additive :=
  Functor.additive_of_iso (tensorLeftIso (closedModule U)).symm

/-- The functor `M ↦ M_Z` is exact. -/
theorem shortExact_closedTensorFunctor (S : ShortComplex (SiteModules X)) (hS : S.ShortExact) :
    (S.map (closedTensorFunctor U)).ShortExact :=
  have := preservesFiniteLimits_closedTensorFunctor U
  have := preservesFiniteColimits_closedTensorFunctor U
  hS.map_of_exact (closedTensorFunctor U)

omit [∀ V, Subsingleton (U.obj V)] in
theorem closedTensorFunctor_obj (M : SiteModules X) :
    (closedTensorFunctor U).obj M = closedTensor U M := rfl

omit [∀ V, Subsingleton (U.obj V)] in
/-- The long exact sequence of `ℰxt^q(-, N)` for a short exact sequence of three modules, with the
maps named. -/
theorem exists_localExt_longExact_mk {M₁ M₂ M₃ : SiteModules X} (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃)
    (h : f ≫ g = 0) (hS : (ShortComplex.mk f g h).ShortExact) :
    ∃ δ : ∀ q : ℕ, localExt M₁ q ⟶ localExt M₃ (q + 1),
      (∀ N : SiteModules X, Mono ((localExtRestrict g 0).app N)) ∧
        ∀ (q : ℕ) (N : SiteModules X), (ComposableArrows.mk₅
          ((localExtRestrict g q).app N) ((localExtRestrict f q).app N) ((δ q).app N)
          ((localExtRestrict g (q + 1)).app N) ((localExtRestrict f (q + 1)).app N)).Exact := by
  refine longExact_rightDerived_of_shortExact_on_injectives (sheafHomRestrict g)
    (sheafHomRestrict f) ?_ fun N hN ↦ ?_
  · refine NatTrans.ext (funext fun N ↦ ?_)
    have hz : (sheafHomTo N).map f ≫ (sheafHomTo N).map g = 0 := by
      have : (sheafHomTo N).PreservesZeroMorphisms := inferInstance
      rw [← CategoryTheory.Functor.map_comp, h, CategoryTheory.Functor.map_zero]
    exact congrArg Quiver.Hom.unop hz
  · obtain ⟨h, hh⟩ := shortExact_sheafHom N _ hS
    exact hh.unop

/-- V.6.10: the long exact sequence of the sheaves `ℰxt^q_Z(-, N)`, for a short exact sequence
`0 → M' → M → M'' → 0`. The sheaves are written `ℰxt^q(M_Z, N)` (6.8.3), with
`M_Z = closedTensorFunctor U M`. -/
theorem exists_localExtSupport_longExact (S : ShortComplex (SiteModules X)) (hS : S.ShortExact) :
    ∃ δ : ∀ q : ℕ, localExt ((closedTensorFunctor U).obj S.X₁) q ⟶
        localExt ((closedTensorFunctor U).obj S.X₃) (q + 1),
      (∀ N : SiteModules X,
        Mono ((localExtRestrict ((closedTensorFunctor U).map S.g) 0).app N)) ∧
      ∀ (q : ℕ) (N : SiteModules X), (ComposableArrows.mk₅
        ((localExtRestrict ((closedTensorFunctor U).map S.g) q).app N)
        ((localExtRestrict ((closedTensorFunctor U).map S.f) q).app N) ((δ q).app N)
        ((localExtRestrict ((closedTensorFunctor U).map S.g) (q + 1)).app N)
        ((localExtRestrict ((closedTensorFunctor U).map S.f) (q + 1)).app N)).Exact :=
  exists_localExt_longExact_mk ((closedTensorFunctor U).map S.f) ((closedTensorFunctor U).map S.g)
    _ (shortExact_closedTensorFunctor U S hS)

/-- The sequence `M_U → M → M_Z` is short exact. The middle term is `A[*] ⊗ M`, which is `M`
(`tensorPointIso`). -/
theorem shortExact_closedSequence_tensor (M : SiteModules X) :
    ((closedSequence U).map (tensorWith M)).ShortExact := by
  obtain ⟨h, hh⟩ := Stacks.sheafTensorRight_shortExact_of_flat.{w, w, w, w} X.O (closedSequence U) M
    (shortExact_closedSequence U) (isFlat_closedModule U)
  exact hh

/-- `A[*] ⊗ M = M`. -/
noncomputable def tensorPointIso (M : SiteModules X) :
    (tensorWith M).obj (freeModule ((Functor.const X.Cᵒᵖ).obj PUnit.{w + 1})) ≅ M :=
  (tensorWith M).mapIso freeModulePointIso ≪≫ unitTensorIso M

/-- V.6.10.1: the long exact sequence of `ℰxt^q_Z(M, N) → ℰxt^q(M, N) → ℰxt^q(M_U, N)`. The sheaves
`ℰxt^q_Z(M, N)` are written `ℰxt^q(M_Z, N)` (6.8.3). The terms of `closedSequence U` are `A_U`, `A`
(written `A[*]`, see `tensorPointIso`) and `A_Z`. -/
theorem exists_localExtSupport_open_longExact (M : SiteModules X) :
    ∃ δ : ∀ q : ℕ, localExt ((tensorWith M).obj (closedSequence U).X₁) q ⟶
        localExt ((tensorWith M).obj (closedSequence U).X₃) (q + 1),
      (∀ N : SiteModules X,
        Mono ((localExtRestrict ((tensorWith M).map (closedSequence U).g) 0).app N)) ∧
      ∀ (q : ℕ) (N : SiteModules X), (ComposableArrows.mk₅
        ((localExtRestrict ((tensorWith M).map (closedSequence U).g) q).app N)
        ((localExtRestrict ((tensorWith M).map (closedSequence U).f) q).app N) ((δ q).app N)
        ((localExtRestrict ((tensorWith M).map (closedSequence U).g) (q + 1)).app N)
        ((localExtRestrict ((tensorWith M).map (closedSequence U).f) (q + 1)).app N)).Exact :=
  exists_localExt_longExact_mk ((tensorWith M).map (closedSequence U).f)
    ((tensorWith M).map (closedSequence U).g) _ (shortExact_closedSequence_tensor U M)

end Support

end SGA.SGA4.ExposeV
