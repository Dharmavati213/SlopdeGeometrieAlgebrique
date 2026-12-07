/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.Algebra.Homology.DerivedFunctorLongExact
import StacksFrontier.AlgebraicGeometry.Properties.ExtendFiniteType.LerayDegreewise
import StacksFrontier.Homology.DerivedIndexing.Basic
import SGA.SGA4.ExposeV.SheafHomInjective
import SGA.SGA4.ExposeV.SpectralSequences
import SGA.SGA4.ExposeV.SupportAssociatedSheaf

/-!
# SGA 4 V 6.0–6.2: the sheaves `ℰxt`

`X` is a small ringed site with a sheaf of commutative rings `A`, and `M`, `N` are modules. For a
presheaf of sets `K`, the group `Ext^n_A(K; M, N)` of SGA is `Ext^n(A[K] ⊗ M, N)`.

* `localExt M q`: the functor `N ↦ ℰxt^q(M, N)` (6.0.1).
* `localExtZeroIso`: `ℰxt^0 = ℋom` (6.0.2).
* `homLocalExtZeroIso`: `Hom(A[K], ℋom(M, N)) = Hom(A[K] ⊗ M, N)` (6.0.3, 6.0.4).
* `exists_localExtSpectralSequence`: `H^p(K, ℰxt^q(M, N)) ⇒ Ext^{p+q}(K; M, N)` (6.1 (3)).
* `localExtDeltaFunctor`: the long exact sequence in `N` (6.2.1).
* `exists_localExt_longExact`: the long exact sequence in `M` (6.2.2).
-/

universe w

open CategoryTheory Limits Opposite Abelian Stacks.Cohomology

namespace SGA.SGA4.ExposeV

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {X : AlgebraicGeometry.RingedSite.{w, w, w}}

instance (M : SiteModules X) : (sheafHomFrom M).IsRightAdjoint :=
  (tensorHomAdjunction M).isRightAdjoint

instance (M : SiteModules X) : PreservesFiniteLimits (sheafHomFrom M) :=
  ⟨fun _ _ _ ↦ (tensorHomAdjunction M).rightAdjoint_preservesLimits.preservesLimitsOfShape⟩

instance (M : SiteModules X) : (sheafHomFrom M).Additive :=
  have : PreservesBinaryBiproducts (sheafHomFrom M) :=
    preservesBinaryBiproducts_of_preservesBinaryProducts _
  Functor.additive_of_preservesBinaryBiproducts _

/-- V.6.0.1: the functor `N ↦ ℰxt^q(M, N)`, the `q`-th derived functor of `N ↦ ℋom(M, N)`. -/
noncomputable abbrev localExt (M : SiteModules X) (q : ℕ) : SiteModules X ⥤ SiteModules X :=
  (sheafHomFrom M).rightDerived q

/-- V.6.0.2: `ℰxt^0(M, N) = ℋom(M, N)`. -/
noncomputable def localExtZeroIso (M : SiteModules X) : localExt M 0 ≅ sheafHomFrom M :=
  (sheafHomFrom M).rightDerivedZeroIsoSelf

instance (M : SiteModules X) : (tensorWith M).IsLeftAdjoint :=
  (tensorHomAdjunction M).isLeftAdjoint

instance (M : SiteModules X) : (tensorWith M).Additive :=
  have : PreservesBinaryBiproducts (tensorWith M) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  Functor.additive_of_preservesBinaryBiproducts _

/-- The free module `A[K]` on a presheaf of sets `K`. -/
noncomputable abbrev freeModule (K : X.Cᵒᵖ ⥤ Type w) : SiteModules X :=
  PresheafCoefficients.freeModuleSheafOnPresheaf X K

/-- The module `A[K] ⊗ M`. The group `Ext^n_A(K; M, N)` of SGA is `Ext^n(A[K] ⊗ M, N)`. -/
noncomputable abbrev freeTensor (K : X.Cᵒᵖ ⥤ Type w) (M : SiteModules X) : SiteModules X :=
  (tensorWith M).obj (freeModule K)

/-- V.6.0.3, 6.0.4: the sections of `ℋom(M, N)` over `K` are the maps `A[K] ⊗ M → N`. -/
noncomputable def homLocalExtZeroIso (K : X.Cᵒᵖ ⥤ Type w) (M : SiteModules X) :
    sheafHomFrom M ⋙ preadditiveCoyoneda.obj (op (freeModule K)) ≅
      preadditiveCoyoneda.obj (op (freeTensor K M)) :=
  homCompIso (tensorHomAdjunction M) (freeModule K)

/-- V.4.10: for `G` injective, `ℋom(F, G)` is acyclic for the functors "sections over `K`". -/
theorem rightAcyclic_sheafHom (F G : SiteModules X) [Injective G] (K : X.Cᵒᵖ ⥤ Type w) :
    (preadditiveCoyoneda.obj (op (freeModule K))).rightAcyclic ((sheafHomFrom F).obj G) := by
  have : HasExt.{w} (SiteModules X) := inferInstance
  rw [Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived]
  intro p hp
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hp
  obtain ⟨e⟩ := ModuleSheafCohomology.nonempty_extFunctorObj_iso_rightDerived
    (preadditiveCoyoneda.obj (op (freeModule K))) (freeModule K) (Iso.refl _) (p + 1)
  have := subsingleton_ext_sheafHom F G _ (isFlat_freeModule K) p
  exact (AddCommGrpCat.isZero_iff_subsingleton.2 this).of_iso (e.app _).symm

/-- V.6.1 (3), existence: the spectral sequence `H^p(K, ℰxt^q(M, N)) ⇒ Ext^{p+q}(K; M, N)`, for a
presheaf of sets `K`. It is written with derived functors: `H^p(K, -)` is the `p`-th derived functor
of `Hom(A[K], -)`, and `Ext^n(K; M, -)` is the `n`-th derived functor of `Hom(A[K] ⊗ M, -)`. For the
final presheaf this is 6.1.2. SGA's sequence is functorial in `K`, `M` and `N`. -/
theorem exists_localExtSpectralSequence (K : X.Cᵒᵖ ⥤ Type w) (M N : SiteModules X) :
    ∃ E : CohomologicalSpectralSequence AddCommGrpCat.{w} 0,
      (∀ p q : ℤ, Nonempty ((E.page 2 zero_le_two).X (p, q) ≅
        ((preadditiveCoyoneda.obj (op (freeModule K))).rightDerivedPlus p).obj
          (((sheafHomFrom M).rightDerivedPlus q).obj N))) ∧
      SpectralSequence.AbutsTo E (fun n ↦
        ((preadditiveCoyoneda.obj (op (freeTensor K M))).rightDerivedPlus n).obj N) := by
  obtain ⟨L, hrest⟩ := Functor.exists_abutsTo_homology_rightDerivedFunctorPlus_comp
    (sheafHomFrom M) (preadditiveCoyoneda.obj (op (freeModule K)))
    (fun I _ ↦ rightAcyclic_sheafHom M I K)
    ((DerivedCategory.Plus.singleFunctor (SiteModules X) 0).obj N)
  obtain ⟨E, -, hE, habuts⟩ :=
    hrest _ (fun _ _ ↦ rfl) _ (fun _ _ _ ↦ rfl) _ (fun _ _ _ ↦ rfl)
  exact ⟨E, hE, habuts.of_iso fun n ↦
    (Stacks.Cohomology.HigherDirectImagePresheaf.rightDerivedPlusNatIsoOfIso
      (homLocalExtZeroIso K M) n).app N⟩

/-- V.6.2.1: the functors `N ↦ ℰxt^q(M, N)` form a δ-functor: there is a long exact sequence for
each short exact sequence in `N`, with natural connecting maps. -/
noncomputable def localExtDeltaFunctor (M : SiteModules X) :
    DeltaFunctor (SiteModules X) (SiteModules X) :=
  Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives (sheafHomFrom M)

theorem localExtDeltaFunctor_functor (M : SiteModules X) (q : ℕ) :
    (localExtDeltaFunctor M).functor q = localExt M q := rfl

/-- A map `k : M' → M` gives maps `ℋom(M, N) → ℋom(M', N)`, natural in `N`. -/
noncomputable def sheafHomRestrict {M' M : SiteModules X} (k : M' ⟶ M) :
    sheafHomFrom M ⟶ sheafHomFrom M' where
  app N := Stacks.SheafOfModules.InternalHom.sheafInternalHomMapLeft X.J X.O (G := N) k
  naturality N N' f := by
    ext
    rfl

/-- V.6.2, variable `M`: the maps `ℰxt^q(M, N) → ℰxt^q(M', N)` of a map `M' → M`. -/
noncomputable abbrev localExtRestrict {M' M : SiteModules X} (k : M' ⟶ M) (q : ℕ) :
    localExt M q ⟶ localExt M' q :=
  NatTrans.rightDerived (sheafHomRestrict k) q

/-- V.6.2.2: the long exact sequence of the sheaves `ℰxt^q(-, N)`, for a short exact sequence
`0 → M' → M → M'' → 0`. The connecting maps are natural in `N`. -/
theorem exists_localExt_longExact (S : ShortComplex (SiteModules X)) (hS : S.ShortExact) :
    ∃ δ : ∀ q : ℕ, localExt S.X₁ q ⟶ localExt S.X₃ (q + 1),
      (∀ N : SiteModules X, Mono ((localExtRestrict S.g 0).app N)) ∧
        ∀ (q : ℕ) (N : SiteModules X), (ComposableArrows.mk₅
          ((localExtRestrict S.g q).app N) ((localExtRestrict S.f q).app N) ((δ q).app N)
          ((localExtRestrict S.g (q + 1)).app N) ((localExtRestrict S.f (q + 1)).app N)).Exact := by
  refine longExact_rightDerived_of_shortExact_on_injectives (sheafHomRestrict S.g)
    (sheafHomRestrict S.f) ?_ fun N hN ↦ ?_
  · refine NatTrans.ext (funext fun N ↦ ?_)
    have hz : (sheafHomTo N).map S.f ≫ (sheafHomTo N).map S.g = 0 := by
      have : (sheafHomTo N).PreservesZeroMorphisms := inferInstance
      rw [← Functor.map_comp, S.zero, Functor.map_zero]
    exact congrArg Quiver.Hom.unop hz
  · obtain ⟨h, hh⟩ := shortExact_sheafHom N S hS
    exact hh.unop

/-! ### 6.1 (2): `ℰxt` as an associated sheaf -/

/-- The abelian sheaf of a module. -/
noncomputable abbrev abelianSheaf (X : AlgebraicGeometry.RingedSite.{w, w, w}) :
    SiteModules X ⥤ Sheaf X.J AddCommGrpCat.{w} :=
  SheafOfModules.toSheaf (Stacks.SheafOfModules.Tensor.ringSheaf X.O)

/-- The sections of a module over an object `U` of the site are the maps `A[U] → N`. -/
noncomputable def moduleSectionsIso (U : X.C) :
    abelianSheaf X ⋙ sectionsOver X.J U ≅
      preadditiveCoyoneda.obj (op (freeModule (yoneda.obj U))) :=
  Functor.isoWhiskerLeft (abelianSheaf X) (ModuleSheafCohomology.evaluationRepresentation X.J U) ≪≫
    Functor.isoWhiskerLeft (abelianSheaf X) (ModuleSheafCohomology.extZeroIsoCoyoneda _).symm ≪≫
    (PresheafCoefficients.modulePresheafCohomologyFunctorIso X (yoneda.obj U) 0).symm ≪≫
    ModuleSheafCohomology.extZeroIsoCoyoneda _

/-- The functor that sends `N` to the presheaf `U ↦ Hom(M|_U, N|_U)`. -/
noncomputable abbrev sheafHomSections (M : SiteModules X) :
    SiteModules X ⥤ (X.Cᵒᵖ ⥤ AddCommGrpCat.{w}) :=
  (sheafHomFrom M ⋙ abelianSheaf X) ⋙ sheafToPresheaf X.J AddCommGrpCat.{w}

instance (M : SiteModules X) : PreservesFiniteLimits (sheafHomFrom M ⋙ abelianSheaf X) :=
  comp_preservesFiniteLimits _ _

instance (M : SiteModules X) : PreservesFiniteLimits (sheafHomSections M) :=
  comp_preservesFiniteLimits _ _

instance (M : SiteModules X) : (sheafHomSections M).Additive :=
  have : PreservesBinaryBiproducts (sheafHomSections M) :=
    preservesBinaryBiproducts_of_preservesBinaryProducts _
  Functor.additive_of_preservesBinaryBiproducts _

/-- V.6.1 (2): the presheaf `U ↦ Ext^q(U; M, N)`, as a derived functor. Its value at `U` is
described by `nonempty_extPresheaf_iso`. -/
noncomputable abbrev extPresheaf (M : SiteModules X) (q : ℕ) :
    SiteModules X ⥤ (X.Cᵒᵖ ⥤ AddCommGrpCat.{w}) :=
  (sheafHomSections M).rightDerived q

/-- The value at `U` of the presheaf is `Ext^q(U; M, N) = Ext^q(A[U] ⊗ M, N)`, naturally in `N`.
(Only that an isomorphism exists; nothing is said about maps in `U`.) -/
theorem nonempty_extPresheaf_iso (M : SiteModules X) (q : ℕ) (U : X.C) :
    Nonempty (extPresheaf M q ⋙ (evaluation X.Cᵒᵖ AddCommGrpCat.{w}).obj (op U) ≅
      extFunctorObj.{w} (freeTensor (yoneda.obj U) M) q) := by
  let G : SiteModules X ⥤ AddCommGrpCat.{w} :=
    sheafHomSections M ⋙ (evaluation X.Cᵒᵖ AddCommGrpCat.{w}).obj (op U)
  have : PreservesFiniteLimits G := comp_preservesFiniteLimits _ _
  have : G.Additive :=
    have : PreservesBinaryBiproducts G := preservesBinaryBiproducts_of_preservesBinaryProducts _
    Functor.additive_of_preservesBinaryBiproducts _
  let α : G ≅ preadditiveCoyoneda.obj (op (freeTensor (yoneda.obj U) M)) :=
    Functor.isoWhiskerLeft (sheafHomFrom M) (moduleSectionsIso U) ≪≫
      homLocalExtZeroIso (yoneda.obj U) M
  obtain ⟨e⟩ := ModuleSheafCohomology.nonempty_extFunctorObj_iso_rightDerived G _ α q
  have : ((evaluation X.Cᵒᵖ AddCommGrpCat.{w}).obj (op U)).PreservesHomology :=
    Functor.preservesHomologyOfExact _
  exact ⟨(Functor.rightDerivedCompIso (sheafHomSections M)
    ((evaluation X.Cᵒᵖ AddCommGrpCat.{w}).obj (op U)) q).symm ≪≫ e.symm⟩

/-- V.6.1 (2): the abelian sheaf of `ℰxt^q(M, N)` is the sheaf associated with the presheaf
`U ↦ Ext^q(U; M, N)`. -/
noncomputable def localExtSheafIso (M : SiteModules X) (q : ℕ) :
    localExt M q ⋙ abelianSheaf X ≅
      extPresheaf M q ⋙ presheafToSheaf X.J AddCommGrpCat.{w} :=
  have : (abelianSheaf X).PreservesHomology := Functor.preservesHomologyOfExact _
  have : (presheafToSheaf X.J AddCommGrpCat.{w}).PreservesHomology :=
    Functor.preservesHomologyOfExact _
  let e : sheafHomSections M ⋙ presheafToSheaf X.J AddCommGrpCat.{w} ≅
      sheafHomFrom M ⋙ abelianSheaf X :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (sheafHomFrom M ⋙ abelianSheaf X)
        (sheafificationNatIso X.J AddCommGrpCat.{w}).symm ≪≫
      (sheafHomFrom M ⋙ abelianSheaf X).rightUnitor
  (Functor.rightDerivedCompIso (sheafHomFrom M) (abelianSheaf X) q).symm ≪≫
    (Functor.rightDerivedIsoOfNatIso e q).symm ≪≫
    Functor.rightDerivedCompIso (sheafHomSections M) (presheafToSheaf X.J AddCommGrpCat.{w}) q

end SGA.SGA4.ExposeV
