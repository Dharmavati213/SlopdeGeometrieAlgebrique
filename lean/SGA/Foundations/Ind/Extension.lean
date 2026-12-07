/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Limits.Indization.Category
import Mathlib.CategoryTheory.Idempotents.Basic
import StacksFrontier.CategoryTheory.KanExtension.Extend

/-!
# Extending functors to ind-objects

Let `C` be a category. A functor `f : C ⥤ E` into a category with filtered colimits extends to
`Ind.extend f : Ind C ⥤ E`, and the extension commutes with filtered colimits. This is the universal
property of `Ind C`. For `f : C ⥤ C'` it gives `Ind.map f : Ind C ⥤ Ind C'`.

## Main results

* `Ind.isFinitelyPresentable_yoneda_obj`: an object of `C` is finitely presentable in `Ind C`.
* `Ind.extend`, `Ind.extendIso`: the extension, and that it extends `f`.
* `Ind.natTransEquiv`: maps out of a functor that commutes with filtered colimits are determined
  on `C`.
* `Ind.extendEquivalence`: functors `C ⥤ E` are the same as functors `Ind C ⥤ E` that commute with
  filtered colimits.
* `Ind.map`, `Ind.mapId`, `Ind.mapComp`, `Ind.mapNatTrans`: the functor `Ind(f)`.
* `Ind.adjunction`: if `C` has filtered colimits, then `“colim” X_i ↦ colim X_i` is left adjoint to
  `C ⥤ Ind C`.
-/

universe w v u v' u' v'' u''

namespace CategoryTheory

open Limits Opposite

namespace Ind

variable {C : Type u} [Category.{v} C]

/-! ### Objects of `C` are finitely presentable in `Ind C` -/

/-- Maps from an object of `C` to an ind-object are the elements of the presheaf. -/
noncomputable def coyonedaIso (X : C) :
    CategoryTheory.coyoneda.obj (op (Ind.yoneda.obj X)) ≅
      Ind.inclusion C ⋙ (evaluation Cᵒᵖ (Type v)).obj (op X) :=
  NatIso.ofComponents (fun Y ↦
    (((Ind.inclusion.fullyFaithful (C := C)).homEquiv (X := Ind.yoneda.obj X) (Y := Y)).trans
      (((yonedaCompInclusion (C := C)).app X).homCongr (Iso.refl _) |>.trans
        CategoryTheory.yonedaEquiv)).toIso) (fun {Y Z} f ↦ by
    ext a
    simp [Functor.FullyFaithful.homEquiv, CategoryTheory.yonedaEquiv])

instance isFinitelyPresentable_yoneda_obj (X : C) :
    IsFinitelyPresentable.{v} (Ind.yoneda.obj X) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  have : PreservesFilteredColimitsOfSize.{v, v}
      (Ind.inclusion C ⋙ (evaluation Cᵒᵖ (Type v)).obj (op X)) :=
    ⟨fun _ _ _ ↦ inferInstance⟩
  exact ⟨fun J _ _ ↦ preservesColimitsOfShape_of_natIso (coyonedaIso X).symm⟩

/-- Every ind-object is the colimit in `Ind C` of a small filtered diagram of objects of `C`. -/
theorem exists_isColimit (X : Ind C) :
    ∃ (J : Type v) (_ : SmallCategory J) (_ : IsFiltered J) (K : J ⥤ C)
      (ι : K ⋙ Ind.yoneda ⟶ (Functor.const J).obj X), Nonempty (IsColimit (Cocone.mk X ι)) := by
  refine ⟨X.presentation.I, inferInstance, inferInstance, X.presentation.F,
    (Cocone.extend (colimit.cocone (X.presentation.F ⋙ Ind.yoneda))
      (colimitPresentationCompYoneda X).hom).ι, ⟨?_⟩⟩
  exact IsColimit.extendIso _ (colimit.isColimit _)

theorem le_isFinitelyPresentable :
    (Ind.yoneda (C := C)).essImage ≤ ObjectProperty.isFinitelyPresentable.{v} (Ind C) := by
  rintro X ⟨Y, ⟨e⟩⟩
  rw [ObjectProperty.isFinitelyPresentable,
    isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  exact ⟨fun J _ _ ↦ preservesColimitsOfShape_of_natIso (CategoryTheory.coyoneda.mapIso e.op.symm)⟩

theorem essImage_ind (X : Ind C) : (Ind.yoneda (C := C)).essImage.ind.{v} X := by
  obtain ⟨J, _, _, K, ι, ⟨h⟩⟩ := exists_isColimit X
  exact ⟨J, inferInstance, inferInstance,
    ⟨⟨K ⋙ Ind.yoneda, ι, h⟩, fun j ↦ Functor.obj_mem_essImage _ _⟩⟩

instance : LocallySmall.{v} (Ind.yoneda (C := C)).essImage.FullSubcategory := inferInstance

/-! ### The extension of a functor -/

section Extend

variable {E : Type u'} [Category.{v'} E]

/-- Two functors out of `Ind C` that commute with filtered colimits (only the first one has to) are
compared on `C`. -/
theorem existsUnique_whiskerLeft_yoneda (F₁ F₂ : Ind C ⥤ E)
    [PreservesFilteredColimitsOfSize.{v, v} F₁] (β : Ind.yoneda ⋙ F₁ ⟶ Ind.yoneda ⋙ F₂) :
    ∃! φ : F₁ ⟶ F₂, Functor.whiskerLeft Ind.yoneda φ = β := by
  let P := (Ind.yoneda (C := C)).essImage
  let e := (Ind.yoneda (C := C)).toEssImage
  let γ : P.ι ⋙ F₁ ⟶ P.ι ⋙ F₂ :=
    ((Functor.whiskeringLeft C _ E).obj e).preimage (X := P.ι ⋙ F₁) (Y := P.ι ⋙ F₂) β
  have hγ : Functor.whiskerLeft e γ = β :=
    ((Functor.whiskeringLeft C _ E).obj e).map_preimage (X := P.ι ⋙ F₁) (Y := P.ι ⋙ F₂) β
  obtain ⟨φ, hφ, hu⟩ := ObjectProperty.existsUnique_natTrans_of_preservesFilteredColimits P
    le_isFinitelyPresentable essImage_ind F₁ F₂ γ
  refine ⟨φ, ?_, fun ψ hψ ↦ hu ψ ?_⟩
  · rw [← hγ, ← hφ]; rfl
  · apply ((Functor.whiskeringLeft C _ E).obj e).map_injective
    exact hψ.trans hγ.symm

/-- Maps out of a functor on `Ind C` that commutes with filtered colimits are the same as maps
between the restrictions to `C`. -/
noncomputable def natTransEquiv (F₁ F₂ : Ind C ⥤ E) [PreservesFilteredColimitsOfSize.{v, v} F₁] :
    (F₁ ⟶ F₂) ≃ (Ind.yoneda ⋙ F₁ ⟶ Ind.yoneda ⋙ F₂) :=
  Equiv.ofBijective (fun φ ↦ Functor.whiskerLeft Ind.yoneda φ)
    ⟨fun _ ψ h ↦ (existsUnique_whiskerLeft_yoneda F₁ F₂ _).unique h
      (rfl : _ = Functor.whiskerLeft _ ψ),
      fun β ↦ (existsUnique_whiskerLeft_yoneda F₁ F₂ β).exists⟩

@[simp]
theorem natTransEquiv_apply (F₁ F₂ : Ind C ⥤ E) [PreservesFilteredColimitsOfSize.{v, v} F₁]
    (φ : F₁ ⟶ F₂) : natTransEquiv F₁ F₂ φ = Functor.whiskerLeft Ind.yoneda φ :=
  rfl

theorem whiskerLeft_natTransEquiv_symm (F₁ F₂ : Ind C ⥤ E)
    [PreservesFilteredColimitsOfSize.{v, v} F₁] (β : Ind.yoneda ⋙ F₁ ⟶ Ind.yoneda ⋙ F₂) :
    Functor.whiskerLeft Ind.yoneda ((natTransEquiv F₁ F₂).symm β) = β :=
  (natTransEquiv F₁ F₂).apply_symm_apply β

@[simp]
theorem natTransEquiv_symm_app_yoneda (F₁ F₂ : Ind C ⥤ E)
    [PreservesFilteredColimitsOfSize.{v, v} F₁] (β : Ind.yoneda ⋙ F₁ ⟶ Ind.yoneda ⋙ F₂) (X : C) :
    ((natTransEquiv F₁ F₂).symm β).app (Ind.yoneda.obj X) = β.app X :=
  congr_app (whiskerLeft_natTransEquiv_symm F₁ F₂ β) X

/-- Two functors that commute with filtered colimits and agree on `C` are isomorphic. -/
noncomputable def natIsoOfYoneda (F₁ F₂ : Ind C ⥤ E) [PreservesFilteredColimitsOfSize.{v, v} F₁]
    [PreservesFilteredColimitsOfSize.{v, v} F₂] (e : Ind.yoneda ⋙ F₁ ≅ Ind.yoneda ⋙ F₂) :
    F₁ ≅ F₂ where
  hom := (natTransEquiv F₁ F₂).symm e.hom
  inv := (natTransEquiv F₂ F₁).symm e.inv
  hom_inv_id := (natTransEquiv F₁ F₁).injective <| by
    simp only [natTransEquiv_apply, Functor.whiskerLeft_comp, whiskerLeft_natTransEquiv_symm,
      Iso.hom_inv_id]
    rfl
  inv_hom_id := (natTransEquiv F₂ F₂).injective <| by
    simp only [natTransEquiv_apply, Functor.whiskerLeft_comp, whiskerLeft_natTransEquiv_symm,
      Iso.inv_hom_id]
    rfl

@[simp]
theorem natIsoOfYoneda_hom_app_yoneda (F₁ F₂ : Ind C ⥤ E)
    [PreservesFilteredColimitsOfSize.{v, v} F₁] [PreservesFilteredColimitsOfSize.{v, v} F₂]
    (e : Ind.yoneda ⋙ F₁ ≅ Ind.yoneda ⋙ F₂) (X : C) :
    (natIsoOfYoneda F₁ F₂ e).hom.app (Ind.yoneda.obj X) = e.hom.app X :=
  natTransEquiv_symm_app_yoneda F₁ F₂ e.hom X

/-- A map between functors that commute with filtered colimits is an isomorphism if it is one
on `C`. -/
theorem isIso_of_isIso_whiskerLeft {F₁ F₂ : Ind C ⥤ E} [PreservesFilteredColimitsOfSize.{v, v} F₁]
    [PreservesFilteredColimitsOfSize.{v, v} F₂] (φ : F₁ ⟶ F₂)
    [IsIso (Functor.whiskerLeft Ind.yoneda φ)] : IsIso φ := by
  have : φ = (natIsoOfYoneda F₁ F₂ (asIso (Functor.whiskerLeft Ind.yoneda φ))).hom :=
    (natTransEquiv F₁ F₂).injective (whiskerLeft_natTransEquiv_symm F₁ F₂ _).symm
  rw [this]
  infer_instance

variable [HasFilteredColimitsOfSize.{v, v} E]

theorem exists_extension (f : C ⥤ E) : ∃ F : Ind C ⥤ E,
    PreservesFilteredColimitsOfSize.{v, v} F ∧ Nonempty (Ind.yoneda ⋙ F ≅ f) := by
  let P := (Ind.yoneda (C := C)).essImage
  let e := (Ind.yoneda (C := C)).toEssImage
  have hpt := ObjectProperty.hasPointwiseLeftKanExtension_ι P le_isFinitelyPresentable essImage_ind
    (e.asEquivalence.inverse ⋙ f)
  have hEx := Functor.pointwiseLeftKanExtensionIsPointwiseLeftKanExtension P.ι
    (e.asEquivalence.inverse ⋙ f)
  refine ⟨P.ι.pointwiseLeftKanExtension _,
    ObjectProperty.preservesFilteredColimitsOfSize_right P le_isFinitelyPresentable
      (Functor.LeftExtension.mk _ (Functor.pointwiseLeftKanExtensionUnit P.ι _)) hEx, ⟨?_⟩⟩
  have : IsIso (Functor.pointwiseLeftKanExtensionUnit P.ι (e.asEquivalence.inverse ⋙ f)) :=
    hEx.isIso_hom
  exact Functor.isoWhiskerLeft e
    (asIso (Functor.pointwiseLeftKanExtensionUnit P.ι (e.asEquivalence.inverse ⋙ f))).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight e.asEquivalence.unitIso.symm f ≪≫ f.leftUnitor

/-- The extension of a functor `f : C ⥤ E` to ind-objects, `“colim” X_i ↦ colim f(X_i)`. -/
noncomputable def extend (f : C ⥤ E) : Ind C ⥤ E :=
  (exists_extension f).choose

instance (f : C ⥤ E) : PreservesFilteredColimitsOfSize.{v, v} (extend f) :=
  (exists_extension f).choose_spec.1

/-- `Ind.extend f` extends `f`. -/
noncomputable def extendIso (f : C ⥤ E) : Ind.yoneda ⋙ extend f ≅ f :=
  (exists_extension f).choose_spec.2.some

/-- A functor that commutes with filtered colimits is the extension of its restriction to `C`. -/
noncomputable def isoExtend (F : Ind C ⥤ E) [PreservesFilteredColimitsOfSize.{v, v} F] :
    F ≅ extend (Ind.yoneda ⋙ F) :=
  natIsoOfYoneda _ _ (extendIso (Ind.yoneda ⋙ F)).symm

variable (C E) in
/-- The functors `Ind C ⥤ E` that commute with small filtered colimits. -/
def preservesFilteredColimitsProp : ObjectProperty (Ind C ⥤ E) :=
  fun F ↦ PreservesFilteredColimitsOfSize.{v, v} F

omit [HasFilteredColimitsOfSize.{v, v} E] in
variable (C E) in
/-- Restriction to `C` of functors that commute with filtered colimits. -/
noncomputable abbrev restriction : (preservesFilteredColimitsProp C E).FullSubcategory ⥤ C ⥤ E :=
  (preservesFilteredColimitsProp C E).ι ⋙ (Functor.whiskeringLeft C (Ind C) E).obj Ind.yoneda

omit [HasFilteredColimitsOfSize.{v, v} E] in
theorem restriction_fullyFaithful : (restriction C E).Full ∧ (restriction C E).Faithful := by
  constructor
  · refine ⟨fun {F G} β ↦ ?_⟩
    have := F.property
    change PreservesFilteredColimitsOfSize.{v, v} F.obj at this
    exact ⟨ObjectProperty.homMk ((natTransEquiv F.obj G.obj).symm β),
      whiskerLeft_natTransEquiv_symm F.obj G.obj β⟩
  · refine ⟨fun {F G} φ ψ h ↦ ?_⟩
    have := F.property
    change PreservesFilteredColimitsOfSize.{v, v} F.obj at this
    exact ObjectProperty.hom_ext _ ((natTransEquiv F.obj G.obj).injective h)

instance : (restriction C E).Full := restriction_fullyFaithful.1
instance : (restriction C E).Faithful := restriction_fullyFaithful.2

instance : (restriction C E).EssSurj :=
  ⟨fun f ↦ ⟨⟨extend f, inferInstanceAs (PreservesFilteredColimitsOfSize.{v, v} (extend f))⟩,
    ⟨extendIso f⟩⟩⟩

instance : (restriction C E).IsEquivalence where

variable (C E) in
/-- The universal property of `Ind C`: functors `Ind C ⥤ E` that commute with small filtered
colimits are the same as functors `C ⥤ E`. -/
noncomputable def extendEquivalence :
    (preservesFilteredColimitsProp C E).FullSubcategory ≌ (C ⥤ E) :=
  (restriction C E).asEquivalence

/-- `Ind.extend` on natural transformations. -/
noncomputable def extendMap {f g : C ⥤ E} (α : f ⟶ g) : extend f ⟶ extend g :=
  (natTransEquiv _ _).symm ((extendIso f).hom ≫ α ≫ (extendIso g).inv)

@[reassoc (attr := simp)]
theorem extendMap_app_yoneda {f g : C ⥤ E} (α : f ⟶ g) (X : C) :
    (extendMap α).app (Ind.yoneda.obj X) =
      (extendIso f).hom.app X ≫ α.app X ≫ (extendIso g).inv.app X :=
  natTransEquiv_symm_app_yoneda _ _ _ _

@[simp]
theorem extendMap_id (f : C ⥤ E) : extendMap (𝟙 f) = 𝟙 (extend f) :=
  (natTransEquiv _ _).injective (by ext X; simp)

@[reassoc]
theorem extendMap_comp {f g h : C ⥤ E} (α : f ⟶ g) (β : g ⟶ h) :
    extendMap (α ≫ β) = extendMap α ≫ extendMap β :=
  (natTransEquiv _ _).injective (by ext X; simp)

/-- The extension of the composite of `f` with a functor that commutes with filtered colimits. -/
noncomputable def extendComp {E' : Type u''} [Category.{v''} E']
    [HasFilteredColimitsOfSize.{v, v} E'] (f : C ⥤ E) (g : E ⥤ E')
    [PreservesFilteredColimitsOfSize.{v, v} g] : extend f ⋙ g ≅ extend (f ⋙ g) :=
  have : PreservesFilteredColimitsOfSize.{v, v} (extend f ⋙ g) := ⟨fun _ _ _ ↦ inferInstance⟩
  natIsoOfYoneda _ _ ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (extendIso f) g ≪≫
    (extendIso (f ⋙ g)).symm)

end Extend

/-! ### The functor `Ind(f)` -/

section Map

variable {D : Type u'} [Category.{v} D] {D' : Type u''} [Category.{v} D']

/-- The functor `Ind(f) : Ind C ⥤ Ind D`, `“colim” X_i ↦ “colim” f(X_i)`. -/
noncomputable def map (f : C ⥤ D) : Ind C ⥤ Ind D :=
  extend (f ⋙ Ind.yoneda)

instance (f : C ⥤ D) : PreservesFilteredColimitsOfSize.{v, v} (map f) :=
  inferInstanceAs (PreservesFilteredColimitsOfSize.{v, v} (extend (f ⋙ Ind.yoneda)))

/-- `Ind(f)` extends `f`. -/
noncomputable def mapIso (f : C ⥤ D) : Ind.yoneda ⋙ map f ≅ f ⋙ Ind.yoneda :=
  extendIso _

/-- `Ind(f)` on natural transformations. -/
noncomputable def mapNatTrans {f g : C ⥤ D} (α : f ⟶ g) : map f ⟶ map g :=
  extendMap (Functor.whiskerRight α Ind.yoneda)

@[simp]
theorem mapNatTrans_id (f : C ⥤ D) : mapNatTrans (𝟙 f) = 𝟙 (map f) := by
  rw [mapNatTrans, show Functor.whiskerRight (𝟙 f) (Ind.yoneda (C := D)) = 𝟙 _ by ext; simp]
  exact extendMap_id (f ⋙ Ind.yoneda)

@[reassoc]
theorem mapNatTrans_comp {f g h : C ⥤ D} (α : f ⟶ g) (β : g ⟶ h) :
    mapNatTrans (α ≫ β) = mapNatTrans α ≫ mapNatTrans β := by
  rw [mapNatTrans, Functor.whiskerRight_comp, extendMap_comp]
  rfl

variable (C D) in
/-- The functor `f ↦ Ind(f)` on categories of functors. -/
@[simps]
noncomputable def mapFunctor : (C ⥤ D) ⥤ (Ind C ⥤ Ind D) where
  obj := map
  map := mapNatTrans
  map_comp α β := mapNatTrans_comp α β

/-- `Ind(id) = id`. -/
noncomputable def mapId : map (𝟭 C) ≅ 𝟭 (Ind C) :=
  have : PreservesFilteredColimitsOfSize.{v, v} (𝟭 (Ind C)) := ⟨fun _ _ _ ↦ inferInstance⟩
  natIsoOfYoneda _ _ (mapIso (𝟭 C))

/-- `Ind(g ∘ f) = Ind(g) ∘ Ind(f)`. -/
noncomputable def mapComp (f : C ⥤ D) (g : D ⥤ D') : map (f ⋙ g) ≅ map f ⋙ map g :=
  have : PreservesFilteredColimitsOfSize.{v, v} (map f ⋙ map g) := ⟨fun _ _ _ ↦ inferInstance⟩
  natIsoOfYoneda _ _ (mapIso (f ⋙ g) ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft f (mapIso g).symm ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (mapIso f).symm (map g) ≪≫ Functor.associator _ _ _)

/-- The extension of `f : C ⥤ E` is `Ind(f)` followed by the colimit. -/
noncomputable def mapCompExtend {E : Type u''} [Category.{v''} E]
    [HasFilteredColimitsOfSize.{v, v} E] (f : C ⥤ D) (g : D ⥤ E) :
    map f ⋙ extend g ≅ extend (f ⋙ g) :=
  have : PreservesFilteredColimitsOfSize.{v, v} (map f ⋙ extend g) := ⟨fun _ _ _ ↦ inferInstance⟩
  natIsoOfYoneda _ _ ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (mapIso f) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft f (extendIso g) ≪≫ (extendIso _).symm)

/-- `Ind` of an equivalence. -/
noncomputable def mapEquivalence (e : C ≌ D) : Ind C ≌ Ind D :=
  CategoryTheory.Equivalence.mk (map e.functor) (map e.inverse)
    (mapId.symm ≪≫ (mapFunctor C C).mapIso e.unitIso ≪≫ mapComp _ _)
    ((mapComp _ _).symm ≪≫ (mapFunctor D D).mapIso e.counitIso ≪≫ mapId)

end Map

/-! ### The colimit of an ind-object -/

section Colim

variable [HasFilteredColimitsOfSize.{v, v} C]

variable (C) in
/-- The functor `“colim” X_i ↦ colim X_i`, for a category with filtered colimits. -/
noncomputable def colimFunctor : Ind C ⥤ C :=
  extend (𝟭 C)

instance : PreservesFilteredColimitsOfSize.{v, v} (colimFunctor C) :=
  inferInstanceAs (PreservesFilteredColimitsOfSize.{v, v} (extend (𝟭 C)))

variable (C) in
/-- The colimit of a constant ind-object. -/
noncomputable def yonedaCompColimFunctor : Ind.yoneda ⋙ colimFunctor C ≅ 𝟭 C :=
  extendIso _

variable (C) in
/-- The functor `“colim” X_i ↦ colim X_i` is left adjoint to the inclusion `C ⥤ Ind C`. -/
noncomputable def adjunction : colimFunctor C ⊣ Ind.yoneda :=
  have : PreservesFilteredColimitsOfSize.{v, v} (𝟭 (Ind C)) := ⟨fun _ _ _ ↦ inferInstance⟩
  Adjunction.mkOfUnitCounit
    { unit := (natTransEquiv _ _).symm
        (Functor.whiskerRight (yonedaCompColimFunctor C).inv Ind.yoneda)
      counit := (yonedaCompColimFunctor C).hom
      left_triangle := (natTransEquiv _ _).injective (by
        ext X
        have := (yonedaCompColimFunctor C).hom.naturality ((yonedaCompColimFunctor C).inv.app X)
        simp at this ⊢
        simp [← this])
      right_triangle := by
        ext X
        simp [← Functor.map_comp] }

end Colim

end Ind

end CategoryTheory
