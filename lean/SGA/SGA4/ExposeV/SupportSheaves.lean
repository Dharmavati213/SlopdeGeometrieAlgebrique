/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.CategoryTheory.Sites.QuasiCompact.CoveringSetGlobalSections
import SGA.SGA4.ExposeIV.Gluing
import SGA.SGA4.ExposeV.ClosedSupports
import SGA.SGA4.ExposeV.FlasqueCech
import SGA.SGA4.ExposeV.FlasqueLocalization
import SGA.SGA4.ExposeV.SpectralSequences

/-!
# SGA 4 V 4.11 (2), 6.3–6.6: sheaves of sections with support in a closed part

`(C, J)` is a small site, and `E` is the topos of sheaves of sets on it. `U` is an object of `E`;
the
main case is an open (a subobject of the final object). `Z` is the closed complement of `U`. It is
the topos of sheaves for the topology `complementTopology U`. Coefficients are abelian sheaves.

* `closedPush` is `i_*`, `closedPull` is `i^*`, `closedShriek` is `i^!` (IV 14.4).
* `supportFunctor` is `ℋ⁰_Z = i_* i^!`. It is right adjoint to the exact functor `i_* i^*`.
* `closedRestrictionIso`: `i_* i^* ℤ[X]` is `ℤ[X]/ℤ[X × U]`.
* `isTotallyAcyclic_supportFunctor`, `injective_supportFunctor`: 4.11 (2).
* `isZero_rightDerived_supportFunctor`: 6.6 (1) for `ℋ⁰_Z`.
* `exists_supportSpectralSequence`: 6.4.3.
-/

universe w w₁ w₂

open CategoryTheory Limits Opposite Abelian Stacks.Cohomology
open SGA.SGA4.ExposeIV

namespace SGA.SGA4.ExposeV

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C} (U : Sheaf J (Type w))

/-! ### The functors `i_*` and `i^*` -/

/-- The direct image `i_*` from the closed complement of `U`: a sheaf for the topology of the
complement is a sheaf for `J`. -/
noncomputable abbrev closedPush :
    Sheaf (complementTopology U) AddCommGrpCat.{w} ⥤ Sheaf J AddCommGrpCat.{w} :=
  ObjectProperty.ιOfLE fun _ hF ↦ hF.of_le (le_complementTopology U)

/-- The inverse image `i^*`: sheafification for the topology of the complement. -/
noncomputable abbrev closedPull :
    Sheaf J AddCommGrpCat.{w} ⥤ Sheaf (complementTopology U) AddCommGrpCat.{w} :=
  sheafToPresheaf J AddCommGrpCat.{w} ⋙ presheafToSheaf (complementTopology U) AddCommGrpCat.{w}

/-- `i^*` is left adjoint to `i_*`. -/
noncomputable def closedAdj : closedPull U ⊣ closedPush U :=
  Adjunction.restrictFullyFaithful (sheafificationAdjunction (complementTopology U) _)
    (fullyFaithfulSheafToPresheaf J AddCommGrpCat.{w}) (Functor.FullyFaithful.id _)
    (Iso.refl _) (Iso.refl _)

instance : PreservesFiniteLimits (closedPull U) :=
  comp_preservesFiniteLimits _ _

instance : PreservesFiniteColimits (closedPull U) :=
  have := (closedAdj U).leftAdjoint_preservesColimits
  ⟨fun _ _ _ ↦ inferInstance⟩

instance : PreservesLimitsOfSize.{0, 0} (closedPush U) :=
  (closedAdj U).rightAdjoint_preservesLimits

/-- If `U` has a section on `V`, the sheaves on the complement have only the section `0` on `V`. -/
theorem subsingleton_of_nonempty (A : Sheaf (complementTopology U) AddCommGrpCat.{w}) (V : C)
    (hV : Nonempty (U.obj.obj (op V))) : Subsingleton (A.obj.obj (op V)) := by
  have hbot : (⊥ : Sieve V) ∈ complementTopology U V :=
    J.superset_covering (fun X f _ ↦ Or.inr ⟨U.obj.map f.op hV.some⟩) (J.top_mem V)
  have h := (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat.{w})).1 A.property
  rw [isSheaf_iff_isSheaf_of_type] at h
  obtain ⟨y, -, hy⟩ := h _ hbot (fun _ _ hf ↦ hf.elim) (fun _ _ _ _ _ _ _ hf ↦ hf.elim)
  exact ⟨fun a b ↦ (hy a fun _ _ hf ↦ hf.elim).trans (hy b fun _ _ hf ↦ hf.elim).symm⟩

/-! ### Sections with support in the closed part -/

variable (F : Sheaf J AddCommGrpCat.{w})

/-- The sections of `F` over `V` that vanish on every `W → V` such that `U` has a section on `W`. -/
def supportedSections (V : Cᵒᵖ) : AddSubgroup (F.obj.obj V) where
  carrier := {s | ∀ ⦃W : C⦄ (g : W ⟶ V.unop), Nonempty (U.obj.obj (op W)) → F.obj.map g.op s = 0}
  zero_mem' W g _ := map_zero _
  add_mem' hs ht W g hW := by rw [map_add, hs g hW, ht g hW, add_zero]
  neg_mem' hs W g hW := by rw [map_neg, hs g hW, neg_zero]

theorem supportedSections_map {V W : Cᵒᵖ} (f : V ⟶ W) {s : F.obj.obj V}
    (hs : s ∈ supportedSections U F V) : F.obj.map f s ∈ supportedSections U F W := by
  intro T g hT
  have := hs (g ≫ f.unop) hT
  rwa [op_comp, Functor.map_comp, ConcreteCategory.comp_apply] at this

/-- The presheaf of the sections with support in the closed part. -/
noncomputable def supportPresheaf : Cᵒᵖ ⥤ AddCommGrpCat.{w} where
  obj V := AddCommGrpCat.of (supportedSections U F V)
  map {V W} f := AddCommGrpCat.ofHom
    (((F.obj.map f).hom.comp (supportedSections U F V).subtype).codRestrict _
      fun s ↦ supportedSections_map U F f s.2)
  map_id V := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
    exact Subtype.ext (ConcreteCategory.congr_hom (F.obj.map_id V) s.1)
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
    exact Subtype.ext (ConcreteCategory.congr_hom (F.obj.map_comp f g) s.1)

/-- The sections with support in the closed part form a sheaf for the topology of the complement. -/
theorem isSheaf_supportPresheaf : Presheaf.IsSheaf (complementTopology U) (supportPresheaf U F) :=
    by
  classical
  rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat.{w}),
    isSheaf_iff_isSheaf_of_type]
  have hF := (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat.{w})).1 F.property
  rw [isSheaf_iff_isSheaf_of_type] at hF
  intro V S hS x hx
  rw [Presieve.compatible_iff_sieveCompatible] at hx
  let T : Sieve V := S ⊔ supportSieve U V
  -- extend the family by `0`
  let y : Presieve.FamilyOfElements (F.obj ⋙ forget AddCommGrpCat.{w}) T.arrows := fun W g _ ↦
    if h : S g then (x g h).1 else (0 : F.obj.obj (op W))
  have hy : y.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro W W' g f hg
    by_cases h : S g
    · have h' : S (f ≫ g) := S.downward_closed h f
      have e := congrArg Subtype.val (hx g f h)
      change (if h : S (f ≫ g) then (x (f ≫ g) h).1 else (0 : F.obj.obj (op W'))) =
        F.obj.map f.op (if h : S g then (x g h).1 else (0 : F.obj.obj (op W)))
      rw [dite_eq_left h', dite_eq_left h]
      exact e
    · have hW : Nonempty (U.obj.obj (op W)) := hg.resolve_left h
      have hW' : Nonempty (U.obj.obj (op W')) := ⟨U.obj.map f.op hW.some⟩
      change (if h : S (f ≫ g) then (x (f ≫ g) h).1 else (0 : F.obj.obj (op W'))) =
        F.obj.map f.op (if h : S g then (x g h).1 else (0 : F.obj.obj (op W)))
      rw [dite_eq_right h, map_zero]
      split_ifs with h'
      · have e := (x (f ≫ g) h').2 (𝟙 W') hW'
        rwa [op_id, F.obj.map_id] at e
      · rfl
  obtain ⟨t, ht, htu⟩ := hF T hS y hy
  have htS {W : C} (g : W ⟶ V) (h : S g) : F.obj.map g.op t = (x g h).1 := by
    have e := ht g (Or.inl h)
    change F.obj.map g.op t = if h : S g then (x g h).1 else (0 : F.obj.obj (op W)) at e
    rwa [dite_eq_left h] at e
  have htU : t ∈ supportedSections U F (op V) := by
    intro W g hW
    have e := ht g (Or.inr hW)
    change F.obj.map g.op t = if h : S g then (x g h).1 else (0 : F.obj.obj (op W)) at e
    rw [e]
    split_ifs with h
    · have e' := (x g h).2 (𝟙 W) hW
      rwa [op_id, F.obj.map_id] at e'
    · rfl
  refine ⟨⟨t, htU⟩, fun W g h ↦ Subtype.ext (htS g h), fun t' ht' ↦ Subtype.ext (htu t'.1 ?_)⟩
  intro W g hg
  change F.obj.map g.op t'.1 = if h : S g then (x g h).1 else (0 : F.obj.obj (op W))
  split_ifs with h
  · exact congrArg Subtype.val (ht' g h)
  · exact t'.2 g (hg.resolve_left h)

variable {F} in
/-- A map of sheaves keeps the sections with support in the closed part. -/
noncomputable def supportPresheafMap {G : Sheaf J AddCommGrpCat.{w}} (f : F ⟶ G) :
    supportPresheaf U F ⟶ supportPresheaf U G where
  app V := AddCommGrpCat.ofHom
    (((f.hom.app V).hom.comp (supportedSections U F V).subtype).codRestrict _
      fun s W g hW ↦ by
        have e := ConcreteCategory.congr_hom (f.hom.naturality g.op) s.1
        refine (Eq.symm e).trans ?_
        exact (congrArg (f.hom.app (op W)) (s.2 g hW)).trans (map_zero _))
  naturality V W g := by
    ext s
    exact Subtype.ext (ConcreteCategory.congr_hom (f.hom.naturality g) s.1)

/-- The functor `i^!` from sheaves to sheaves on the closed part (IV 14.4). -/
noncomputable def closedShriek :
    Sheaf J AddCommGrpCat.{w} ⥤ Sheaf (complementTopology U) AddCommGrpCat.{w} where
  obj F := ⟨supportPresheaf U F, isSheaf_supportPresheaf U F⟩
  map f := ⟨supportPresheafMap U f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The inclusion of `i_* i^! F` in `F`. -/
noncomputable def supportInclusion : (closedPush U).obj ((closedShriek U).obj F) ⟶ F :=
  ⟨{ app V := AddCommGrpCat.ofHom (supportedSections U F V).subtype
     naturality _ _ _ := rfl }⟩

theorem supportInclusion_naturality {G : Sheaf J AddCommGrpCat.{w}} (f : F ⟶ G) :
    (closedPush U).map ((closedShriek U).map f) ≫ supportInclusion U G =
      supportInclusion U F ≫ f := rfl

instance : Mono (supportInclusion U F) := by
  refine ⟨fun {T} a b h ↦ ?_⟩
  ext V x
  exact Subtype.ext (ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg (sheafToPresheaf J _).map h) V) x)

variable {F} in
/-- A map into `F` whose values are sections with support in the closed part. -/
noncomputable def supportLift {G : Sheaf J AddCommGrpCat.{w}} (f : G ⟶ F)
    (hf : ∀ V s, f.hom.app V s ∈ supportedSections U F V) :
    G ⟶ (closedPush U).obj ((closedShriek U).obj F) :=
  ⟨{ app V := AddCommGrpCat.ofHom ((f.hom.app V).hom.codRestrict _ (hf V))
     naturality V W g := by
       ext s
       exact Subtype.ext (ConcreteCategory.congr_hom (f.hom.naturality g) s) }⟩

/-- `i_*` is left adjoint to `i^!`. -/
noncomputable def closedShriekAdj : closedPush U ⊣ closedShriek U :=
  Adjunction.mkOfHomEquiv
    { homEquiv A F :=
        { toFun f := ⟨(supportLift U f fun V s W g hW ↦ by
            have e := ConcreteCategory.congr_hom (f.hom.naturality g.op) s
            refine (Eq.symm e).trans ?_
            have := subsingleton_of_nonempty U A W hW
            exact (congrArg (f.hom.app (op W)) (this.elim _ 0)).trans (map_zero _)).hom⟩
          invFun f := (closedPush U).map f ≫ supportInclusion U F
          left_inv _ := rfl
          right_inv _ := rfl }
      homEquiv_naturality_left_symm _ _ := rfl
      homEquiv_naturality_right _ _ := rfl }

/-- The functor `ℋ⁰_Z = i_* i^!` (6.3): sections with support in the closed part. -/
noncomputable abbrev supportFunctor : Sheaf J AddCommGrpCat.{w} ⥤ Sheaf J AddCommGrpCat.{w} :=
  closedShriek U ⋙ closedPush U

/-- The functor `i_* i^*`. -/
noncomputable abbrev closedRestriction : Sheaf J AddCommGrpCat.{w} ⥤ Sheaf J AddCommGrpCat.{w} :=
  closedPull U ⋙ closedPush U

/-- `i_* i^*` is left adjoint to `ℋ⁰_Z`. -/
noncomputable def supportAdj : closedRestriction U ⊣ supportFunctor U :=
  (closedAdj U).comp (closedShriekAdj U)

instance : PreservesFiniteColimits (closedPush U) :=
  have := (closedShriekAdj U).leftAdjoint_preservesColimits
  ⟨fun _ _ _ ↦ inferInstance⟩

instance : PreservesFiniteLimits (closedRestriction U) :=
  have : PreservesFiniteLimits (closedPush U) := ⟨fun _ _ _ ↦ inferInstance⟩
  comp_preservesFiniteLimits _ _

instance : PreservesFiniteColimits (closedRestriction U) :=
  comp_preservesFiniteColimits _ _

instance : (closedRestriction U).Additive :=
  have : PreservesBinaryBiproducts (closedRestriction U) :=
    preservesBinaryBiproducts_of_preservesBinaryProducts _
  Functor.additive_of_preservesBinaryBiproducts _

instance : (supportFunctor U).Additive := (supportAdj U).right_adjoint_additive

/-! ### `i_* i^* ℤ[X]` is `ℤ[X]/ℤ[X × U]` -/

section Free

/-- The functor that forgets the group structure of a sheaf. -/
abbrev underlyingSets (J : GrothendieckTopology C) : Sheaf J AddCommGrpCat.{w} ⥤ Sheaf J (Type w) :=
  sheafCompose J (forget AddCommGrpCat.{w})

variable {X : Sheaf J (Type w)} {F}

variable (X F) in
/-- The map of sheaves of sets `X → F` with value `0`. -/
def zeroSetMap : X ⟶ (underlyingSets J).obj F :=
  ⟨{ app V := ↾fun _ ↦ (0 : F.obj.obj V)
     naturality V W g := by
       ext x
       exact (map_zero (F.obj.map g).hom).symm }⟩

theorem homEquiv_freeSheafAdj_zero : (freeSheafAdj J).homEquiv X F 0 = zeroSetMap F X := by
  rw [Adjunction.homEquiv_unit]
  rfl

/-- The values of `s : X → F` have support in the closed part if and only if `s` is zero on `X × U`.
-/
theorem supported_iff_closedPart (s : X ⟶ (underlyingSets J).obj F) :
    closedPart X U ≫ s = zeroSetMap F (X ⨯ U) ↔
      ∀ (V : Cᵒᵖ) (x : X.obj.obj V), s.hom.app V x ∈ supportedSections U F V := by
  constructor
  · intro h V x W g hW
    obtain ⟨z, hz, -⟩ := Sheaf.exists_section_of_prod X U (op W) (X.obj.map g.op x) hW.some
    have h₂ : s.hom.app (op W) ((closedPart X U).hom.app (op W) z) = (0 : F.obj.obj (op W)) :=
      congrArg (fun k : (X ⨯ U) ⟶ (underlyingSets J).obj F ↦ k.hom.app (op W) z) h
    have h₄ := ConcreteCategory.congr_hom (s.hom.naturality g.op) x
    exact h₄.symm.trans ((congrArg (s.hom.app (op W)) hz).symm.trans h₂)
  · intro h
    ext V z
    have hU : Nonempty (U.obj.obj V) := ⟨(prod.snd : X ⨯ U ⟶ U).hom.app V z⟩
    have hz := h V ((closedPart X U).hom.app V z) (𝟙 _) hU
    rw [op_id, F.obj.map_id] at hz
    exact hz

/-- A map `X → F` whose values have support in the closed part, as a map to `ℋ⁰_Z(F)`. -/
noncomputable def supportSetLift (s : X ⟶ (underlyingSets J).obj F)
    (hs : ∀ (V : Cᵒᵖ) (x : X.obj.obj V), s.hom.app V x ∈ supportedSections U F V) :
    X ⟶ (underlyingSets J).obj ((supportFunctor U).obj F) :=
  ⟨{ app V := ↾fun x ↦ (⟨s.hom.app V x, hs V x⟩ : supportedSections U F V)
     naturality V W g := by
       refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
       have e : s.hom.app W (X.obj.map g x) =
           ((underlyingSets J).obj F).obj.map g (s.hom.app V x) :=
         ConcreteCategory.congr_hom (s.hom.naturality g) x
       exact Subtype.ext e }⟩

/-- A map `ℤ[X] → F` has values in `ℋ⁰_Z(F)` if and only if it is zero on `ℤ[X × U]`. -/
theorem freeSheaf_supported_iff (s : (freeSheaf J).obj X ⟶ F) :
    (freeSheaf J).map (closedPart X U) ≫ s = 0 ↔
      ∃ t : (freeSheaf J).obj X ⟶ (supportFunctor U).obj F, t ≫ supportInclusion U F = s := by
  have hs' : (freeSheaf J).map (closedPart X U) ≫ s = 0 ↔
      closedPart X U ≫ (freeSheafAdj J).homEquiv X F s = zeroSetMap F (X ⨯ U) := by
    rw [← homEquiv_freeSheafAdj_zero, ← Adjunction.homEquiv_naturality_left,
      Equiv.apply_eq_iff_eq]
  rw [hs', supported_iff_closedPart]
  constructor
  · intro h
    refine ⟨((freeSheafAdj J).homEquiv _ _).symm (supportSetLift U _ h), ?_⟩
    rw [← Adjunction.homEquiv_naturality_right_symm, Equiv.symm_apply_eq]
    rfl
  · rintro ⟨t, rfl⟩ V x
    rw [Adjunction.homEquiv_naturality_right]
    exact (((freeSheafAdj J).homEquiv _ _ t).hom.app V x : supportedSections U F V).2

variable (X)

/-- The map `N → i_* i^* N`. -/
noncomputable def closedUnit (N : Sheaf J AddCommGrpCat.{w}) : N ⟶ (closedRestriction U).obj N :=
  (supportAdj U).unit.app N ≫ supportInclusion U _

theorem closedUnit_comp {N : Sheaf J AddCommGrpCat.{w}} (t : (closedRestriction U).obj N ⟶ F) :
    closedUnit U N ≫ t = (supportAdj U).homEquiv _ _ t ≫ supportInclusion U F := by
  rw [closedUnit, Category.assoc, ← supportInclusion_naturality, Adjunction.homEquiv_unit,
    Category.assoc]
  rfl

instance (N : Sheaf J AddCommGrpCat.{w}) : Epi (closedUnit U N) := by
  refine ⟨fun {T} a b h ↦ ((supportAdj U).homEquiv _ _).injective ?_⟩
  rw [← cancel_mono (supportInclusion U T), ← closedUnit_comp, ← closedUnit_comp, h]

theorem map_closedPart_closedUnit :
    (freeSheaf J).map (closedPart X U) ≫ closedUnit U ((freeSheaf J).obj X) = 0 :=
  (freeSheaf_supported_iff U _).2 ⟨_, rfl⟩

/-- `i_* i^* ℤ[X]` is the cokernel of `ℤ[X × U] → ℤ[X]`. -/
noncomputable def isColimitClosedUnit :
    IsColimit (CokernelCofork.ofπ (closedUnit U ((freeSheaf J).obj X))
      (map_closedPart_closedUnit U X)) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun {_} g hg ↦ ((supportAdj U).homEquiv _ _).symm ((freeSheaf_supported_iff U g).1 hg).choose)
    (fun {_} g hg ↦ by
      rw [closedUnit_comp, Equiv.apply_symm_apply]
      exact ((freeSheaf_supported_iff U g).1 hg).choose_spec)
    (fun {_} g hg m hm ↦ by
      rw [Equiv.eq_symm_apply, ← cancel_mono (supportInclusion U _), ← closedUnit_comp, hm]
      exact ((freeSheaf_supported_iff U g).1 hg).choose_spec.symm)

/-- `ℤ[X]/ℤ[X × U] = i_* i^* ℤ[X]`. So `H^q_Z(X, F) = Ext^q(i_* i^* ℤ[X], F)` (6.3.7). -/
noncomputable def closedRestrictionIso :
    freeSheafQuotient (closedPart X U) ≅ (closedRestriction U).obj ((freeSheaf J).obj X) :=
  (cokernelIsCokernel _).coconePointUniqueUpToIso (isColimitClosedUnit U X)

end Free

/-! ### Flasque and injective sheaves -/

section Flasque

variable {U} [Mono (terminal.from U)] {F}

/-- The class of the sheaves `ℤ[X]`. -/
noncomputable abbrev freeSheaves (J : GrothendieckTopology C) :
    ObjectProperty (Sheaf J AddCommGrpCat.{w}) :=
  (⊤ : ObjectProperty (Sheaf J (Type w))).map (freeSheaf J)

omit U in
theorem freeSheaves_isSeparating : (freeSheaves J).IsSeparating :=
  freeSheaf_isSeparating J fun X Y a b hab ↦ by simpa using hab X trivial (𝟙 X)

variable [HasExt.{w₂} (Sheaf J AddCommGrpCat.{w})]

/-- V.6.6 (1): a flasque sheaf is acyclic for the functors `H⁰_Z(X, -)`. -/
theorem isAcyclicFor_closedRestriction (hF : IsTotallyAcyclic.{w₂} J F) :
    Adjunction.IsAcyclicFor.{w₂} (closedRestriction U) (freeSheaves J) F := by
  rintro G ⟨X, -, ⟨e⟩⟩ q hq
  have := subsingleton_cohomologySupported (closedPart X U) hF q hq
  exact subsingleton_ext_of_iso
    (((closedRestriction U).mapIso e).symm ≪≫ (closedRestrictionIso U X).symm) q this

/-- V.4.11 (2), flasque case: if `F` is flasque, then the sheaf of the sections of `F` with support
in the closed complement of an open `U` is flasque. Abelian sheaves on a small site. -/
theorem isTotallyAcyclic_supportFunctor (hF : IsTotallyAcyclic.{w₂} J F) :
    IsTotallyAcyclic.{w₂} J ((supportFunctor U).obj F) := fun K q hq ↦ by
  have hK : freeSheaves J ((freeSheaf J).obj K) := ObjectProperty.prop_map_obj _ _ trivial
  have hb := (supportAdj U).extMap_bijective freeSheaves_isSeparating
    (isAcyclicFor_closedRestriction (U := U) hF) ((freeSheaf J).obj K) q
  have := isAcyclicFor_closedRestriction (U := U) hF hK q hq
  exact hb.1.subsingleton

omit [Mono (terminal.from U)] [HasExt.{w₂} (Sheaf J AddCommGrpCat.{w})] in
variable (U F) in
/-- V.4.11 (2), injective case: if `F` is injective, then the sheaf of the sections of `F` with
support in the closed complement of `U` is injective. Abelian sheaves on a small site. -/
theorem injective_supportFunctor [Injective F] : Injective ((supportFunctor U).obj F) :=
  (supportAdj U).map_injective F inferInstance

/-- V.6.6 (1): a flasque sheaf is acyclic for the functor `ℋ⁰_Z`: the sheaves `ℋ^q_Z(F)`, `q ≥ 1`,
are zero. -/
theorem isZero_rightDerived_supportFunctor (hF : IsTotallyAcyclic.{w₂} J F) (q : ℕ) :
    IsZero (((supportFunctor U).rightDerived (q + 1)).obj F) :=
  (supportAdj U).isZero_rightDerived freeSheaves_isSeparating
    (isAcyclicFor_closedRestriction (U := U) hF) q

end Flasque

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- V.6.4.3, existence: the spectral sequence `H^p(X, ℋ^q_Z(F)) ⇒ H^{p+q}_Z(X, F)`. The abutment is
written with `i_* i^* ℤ[X]`, which is `ℤ[X]/ℤ[X × U]` (`closedRestrictionIso`). Abelian sheaves on a
small site; nothing is said about functoriality. -/
theorem exists_supportSpectralSequence (X : Sheaf J (Type w)) :
    ∃ E : CohomologicalSpectralSequence AddCommGrpCat.{w} 0,
      (∀ p q : ℤ, Nonempty ((E.page 2 zero_le_two).X (p, q) ≅
        ((preadditiveCoyoneda.obj (op ((freeSheaf J).obj X))).rightDerivedPlus p).obj
          (((supportFunctor U).rightDerivedPlus q).obj F))) ∧
      SpectralSequence.AbutsTo E (fun n ↦ ((preadditiveCoyoneda.obj
        (op ((closedRestriction U).obj ((freeSheaf J).obj X)))).rightDerivedPlus n).obj F) :=
  exists_adjunctionSpectralSequence (supportAdj U) ((freeSheaf J).obj X) F

end SGA.SGA4.ExposeV
