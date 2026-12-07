/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Presentable.Retracts
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Algebra.Group.WithOne.Basic
import SGA.Foundations.Ind.Extension

/-!
# Faithful and fully faithful functors on ind-objects

* `Ind.extend_fullyFaithful_iff`, `Ind.extend_isEquivalence_iff`: when the extension of
  `f : C ⥤ E` to `Ind C` is fully faithful, or an equivalence.
* `Ind.map_faithful_iff`, `Ind.map_fullyFaithful_iff`, `Ind.map_isEquivalence_iff`: the same for
  `Ind(f)`.
* `Ind.isIdempotentComplete`: idempotents split in a category with filtered colimits, so in `Ind C`.
* `Ind.exists_retract_of_isFinitelyPresentable`: the finitely presentable objects of `Ind C` are the
  retracts of the objects of `C`.
-/

universe w v u v' u' v'' u''

namespace CategoryTheory

open Limits Opposite

/-! ### Idempotents split in a category with filtered colimits -/

/-- The filtered category with one object and one arrow `π` besides the identity, with
`π ≫ π = π`. -/
abbrev WalkingIdempotent : Type := SingleObj (WithOne PUnit.{v + 1})

theorem WalkingIdempotent.coe_mul (x : WithOne PUnit.{v + 1}) :
    ((PUnit.unit : PUnit.{v + 1}) : WithOne PUnit.{v + 1}) * x =
      ((PUnit.unit : PUnit.{v + 1}) : WithOne PUnit.{v + 1}) := by
  induction x with
  | one => exact mul_one _
  | coe y => rw [← WithOne.coe_mul]

instance WalkingIdempotent.isFiltered : IsFiltered WalkingIdempotent.{v} where
  cocone_objs _ _ := ⟨SingleObj.star _, 𝟙 _, 𝟙 _, trivial⟩
  cocone_maps _ _ f g := ⟨SingleObj.star _, ((PUnit.unit : PUnit) : WithOne PUnit.{v + 1}), by
    change ((PUnit.unit : PUnit.{v + 1}) : WithOne PUnit.{v + 1}) * f =
      ((PUnit.unit : PUnit.{v + 1}) : WithOne PUnit.{v + 1}) * g
    rw [coe_mul f, coe_mul g]⟩
  nonempty := ⟨SingleObj.star _⟩

/-- A category with small filtered colimits is idempotent complete: the image of `p` is the colimit
of `X → X → X → ⋯`. -/
theorem isIdempotentComplete_of_hasFilteredColimitsOfSize (E : Type u) [Category.{v'} E]
    [HasFilteredColimitsOfSize.{v, v} E] : IsIdempotentComplete E where
  idempotents_split X p hp := by
    have : IsFiltered (AsSmall.{v} WalkingIdempotent.{v}) :=
      IsFiltered.of_equivalence AsSmall.equiv
    have : HasColimitsOfShape WalkingIdempotent.{v} E :=
      hasColimitsOfShape_of_equivalence (AsSmall.equiv (C := WalkingIdempotent.{v})).symm
    let φ : WithOne PUnit.{v + 1} →* End X := WithOne.lift
      { toFun := fun _ ↦ p
        map_mul' := fun _ _ ↦ hp.symm }
    let K : WalkingIdempotent.{v} ⥤ E := SingleObj.functor φ
    let π : SingleObj.star (WithOne PUnit.{v + 1}) ⟶ SingleObj.star (WithOne PUnit.{v + 1}) :=
      ((PUnit.unit : PUnit) : WithOne PUnit.{v + 1})
    have hφπ : φ ((PUnit.unit : PUnit.{v + 1}) : WithOne PUnit.{v + 1}) = p := WithOne.lift_coe _ _
    have hπ : K.map π = p := hφπ
    have hw : p ≫ colimit.ι K (SingleObj.star _) = colimit.ι K (SingleObj.star _) := by
      rw [← hπ]
      exact colimit.w K π
    have hφ : φ (1 : WithOne PUnit.{v + 1}) = 𝟙 X := MonoidHom.map_one φ
    let s : Cocone K :=
      { pt := X
        ι :=
          { app := fun _ ↦ p
            naturality := fun _ _ f ↦ by
              have key : ∀ x : WithOne PUnit.{v + 1}, (show X ⟶ X from φ x) ≫ p = p := by
                intro x
                induction x with
                | one => rw [hφ, Category.id_comp]
                | coe y => exact hp
              exact (key f).trans (Category.comp_id p).symm } }
    refine ⟨colimit K, colimit.desc K s, colimit.ι K (SingleObj.star _), ?_, ?_⟩
    · apply colimit.hom_ext
      intro j
      have : colimit.ι K j ≫ colimit.desc K s = p := colimit.ι_desc s j
      rw [Category.comp_id]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ colimit.ι K (SingleObj.star _)) this).trans hw)
    · exact colimit.ι_desc s _

namespace Ind

variable {C : Type u} [Category.{v} C]

/-- Idempotents split in `Ind C`. -/
instance isIdempotentComplete : IsIdempotentComplete (Ind C) :=
  isIdempotentComplete_of_hasFilteredColimitsOfSize.{v} (Ind C)

/-- A finitely presentable object of `Ind C` is a retract of an object of `C`. -/
theorem exists_retract_of_isFinitelyPresentable (X : Ind C) [IsFinitelyPresentable.{v} X] :
    ∃ Y : C, Nonempty (Retract X (Ind.yoneda.obj Y)) := by
  obtain ⟨J, _, _, K, ι, ⟨h⟩⟩ := exists_isColimit X
  obtain ⟨j, p, hp⟩ := IsFinitelyPresentable.exists_hom_of_isColimit h (𝟙 X)
  exact ⟨K.obj j, ⟨⟨p, ι.app j, hp⟩⟩⟩

/-- A retract of a finitely presentable object is finitely presentable. -/
theorem isFinitelyPresentable_of_retract {E : Type u'} [Category.{v'} E] {X Y : E}
    (r : Retract X Y) [IsFinitelyPresentable.{w} Y] : IsFinitelyPresentable.{w} X :=
  have := Cardinal.fact_isRegular_aleph0.{w}
  (isCardinalPresentable.{w} E Cardinal.aleph0.{w}).prop_of_retract r inferInstance

section Extend

variable {E : Type u'} [Category.{v'} E]

/-- SGA's condition (PF) for an object `X` with respect to `f : C ⥤ E`: `Hom(X, -)` commutes with
the colimits in `E` of the small filtered systems of objects of `C`. -/
class IsCompactRelativeTo (f : C ⥤ E) (X : E) : Prop where
  preservesColimit (J : Type v) [SmallCategory J] [IsFiltered J] (K : J ⥤ C) :
    PreservesColimit (K ⋙ f) (CategoryTheory.coyoneda.obj (op X))

instance (f : C ⥤ E) (X : E) [IsFinitelyPresentable.{v} X] : IsCompactRelativeTo f X :=
  ⟨fun _ _ _ _ ↦ inferInstance⟩

theorem IsCompactRelativeTo.of_iso {f g : C ⥤ E} (e : f ≅ g) {X Y : E} (e' : X ≅ Y)
    [IsCompactRelativeTo f X] : IsCompactRelativeTo g Y where
  preservesColimit J _ _ K := by
    have := IsCompactRelativeTo.preservesColimit (f := f) (X := X) J K
    have : PreservesColimit (K ⋙ g) (CategoryTheory.coyoneda.obj (op X)) :=
      preservesColimit_of_iso_diagram _ (Functor.isoWhiskerLeft K e)
    exact preservesColimit_of_natIso _ (CategoryTheory.coyoneda.mapIso e'.op.symm)

theorem IsCompactRelativeTo.exists_hom (f : C ⥤ E) {X : E} [IsCompactRelativeTo f X] {J : Type v}
    [SmallCategory J] [IsFiltered J] {K : J ⥤ C} {c : Cocone (K ⋙ f)} (hc : IsColimit c)
    (a : X ⟶ c.pt) : ∃ (j : J) (p : X ⟶ f.obj (K.obj j)), p ≫ c.ι.app j = a :=
  have := IsCompactRelativeTo.preservesColimit (f := f) (X := X) J K
  Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (CategoryTheory.coyoneda.obj (op X)) hc) a

theorem IsCompactRelativeTo.exists_eq (f : C ⥤ E) {X : E} [IsCompactRelativeTo f X] {J : Type v}
    [SmallCategory J] [IsFiltered J] {K : J ⥤ C} {c : Cocone (K ⋙ f)} (hc : IsColimit c) {i j : J}
    (a : X ⟶ f.obj (K.obj i)) (b : X ⟶ f.obj (K.obj j)) (h : a ≫ c.ι.app i = b ≫ c.ι.app j) :
    ∃ (k : J) (s : i ⟶ k) (t : j ⟶ k), a ≫ f.map (K.map s) = b ≫ f.map (K.map t) :=
  have := IsCompactRelativeTo.preservesColimit (f := f) (X := X) J K
  (Types.FilteredColimit.isColimit_eq_iff _
    (isColimitOfPreserves (CategoryTheory.coyoneda.obj (op X)) hc)).mp h

variable (G : Ind C ⥤ E)

theorem faithful_of_injective
    (h : ∀ (X : C) (Y : Ind C) (a b : Ind.yoneda.obj X ⟶ Y), G.map a = G.map b → a = b) :
    G.Faithful where
  map_injective {X Y} a b hab := by
    obtain ⟨J, _, _, K, ι, ⟨hc⟩⟩ := exists_isColimit X
    exact hc.hom_ext fun j ↦ h _ _ _ _ (by
      rw [G.map_comp, G.map_comp, hab])

variable [PreservesFilteredColimitsOfSize.{v, v} G]

theorem full_of_bijective
    (h : ∀ (X : C) (Y : Ind C), Function.Bijective
      (G.map : (Ind.yoneda.obj X ⟶ Y) → (G.obj (Ind.yoneda.obj X) ⟶ G.obj Y))) :
    G.Full where
  map_surjective {X Y} a := by
    obtain ⟨J, _, _, K, ι, ⟨hc⟩⟩ := exists_isColimit X
    choose b hb using fun j : J ↦ (h (K.obj j) Y).2 (G.map (ι.app j) ≫ a)
    let s : Cocone (K ⋙ Ind.yoneda) :=
      { pt := Y
        ι :=
          { app := b
            naturality := fun i j t ↦ (h (K.obj i) Y).1 (by
              have hw : (K ⋙ Ind.yoneda).map t ≫ ι.app j = ι.app i := by
                simpa using ι.naturality t
              have : G.map ((K ⋙ Ind.yoneda).map t) ≫ G.map (ι.app j) = G.map (ι.app i) := by
                rw [← G.map_comp, hw]
              change G.map ((K ⋙ Ind.yoneda).map t ≫ b j) = G.map (b i ≫ 𝟙 Y)
              rw [G.map_comp, Category.comp_id, hb, hb, ← Category.assoc, this]) } }
    refine ⟨hc.desc s, (isColimitOfPreserves G hc).hom_ext fun j ↦ ?_⟩
    have : ι.app j ≫ hc.desc s = b j := hc.fac s j
    change G.map (ι.app j) ≫ G.map (hc.desc s) = G.map (ι.app j) ≫ a
    rw [← G.map_comp, this, hb]

theorem injective_of_isCompactRelativeTo (X : C) (Y : Ind C) [(Ind.yoneda ⋙ G).Faithful]
    [IsCompactRelativeTo (Ind.yoneda ⋙ G) (G.obj (Ind.yoneda.obj X))] :
    Function.Injective (G.map : (Ind.yoneda.obj X ⟶ Y) → _) := by
  intro a b hab
  obtain ⟨J, _, _, K, ι, ⟨hc⟩⟩ := exists_isColimit Y
  obtain ⟨i, a', ha⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc a
  obtain ⟨j, b', hb⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc b
  obtain ⟨k, s, t, hst⟩ := IsCompactRelativeTo.exists_eq (Ind.yoneda ⋙ G) (K := K)
    (isColimitOfPreserves G hc) (X := G.obj (Ind.yoneda.obj X)) (i := i) (j := j)
    (G.map a') (G.map b') (by
      change G.map a' ≫ G.map (ι.app i) = G.map b' ≫ G.map (ι.app j)
      rw [← G.map_comp, ← G.map_comp]
      exact (congrArg G.map ha).trans (hab.trans (congrArg G.map hb).symm))
  obtain ⟨a'', rfl⟩ := (Ind.yoneda (C := C)).map_surjective a'
  obtain ⟨b'', rfl⟩ := (Ind.yoneda (C := C)).map_surjective b'
  have key : a'' ≫ K.map s = b'' ≫ K.map t := (Ind.yoneda ⋙ G).map_injective (by
    rw [Functor.map_comp, Functor.map_comp]; exact hst)
  have hs : (K ⋙ Ind.yoneda).map s ≫ ι.app k = ι.app i := by simpa using ι.naturality s
  have ht : (K ⋙ Ind.yoneda).map t ≫ ι.app k = ι.app j := by simpa using ι.naturality t
  rw [← ha, ← hb]
  change Ind.yoneda.map a'' ≫ ι.app i = Ind.yoneda.map b'' ≫ ι.app j
  rw [← hs, ← ht]
  change Ind.yoneda.map a'' ≫ Ind.yoneda.map (K.map s) ≫ _ =
    Ind.yoneda.map b'' ≫ Ind.yoneda.map (K.map t) ≫ _
  rw [← Functor.map_comp_assoc, key, Functor.map_comp_assoc]

theorem bijective_of_isCompactRelativeTo (X : C) (Y : Ind C) [(Ind.yoneda ⋙ G).Faithful]
    [(Ind.yoneda ⋙ G).Full]
    [IsCompactRelativeTo (Ind.yoneda ⋙ G) (G.obj (Ind.yoneda.obj X))] :
    Function.Bijective (G.map : (Ind.yoneda.obj X ⟶ Y) → _) := by
  refine ⟨injective_of_isCompactRelativeTo G X Y, fun a ↦ ?_⟩
  obtain ⟨J, _, _, K, ι, ⟨hc⟩⟩ := exists_isColimit Y
  obtain ⟨j, p, hp⟩ := IsCompactRelativeTo.exists_hom (Ind.yoneda ⋙ G) (K := K)
    (isColimitOfPreserves G hc) a
  obtain ⟨q, rfl⟩ := (Ind.yoneda ⋙ G).map_surjective p
  refine ⟨Ind.yoneda.map q ≫ ι.app j, ?_⟩
  rw [G.map_comp]
  exact hp

/-- A functor `G` on `Ind C` that commutes with filtered colimits is faithful if it is faithful
on `C` and the images of the objects of `C` satisfy (PF). -/
theorem faithful_of_isCompactRelativeTo [(Ind.yoneda ⋙ G).Faithful]
    [∀ X : C, IsCompactRelativeTo (Ind.yoneda ⋙ G) (G.obj (Ind.yoneda.obj X))] : G.Faithful :=
  faithful_of_injective G fun X Y _ _ h ↦ injective_of_isCompactRelativeTo G X Y h

/-- A functor `G` on `Ind C` that commutes with filtered colimits is full if it is fully faithful
on `C` and the images of the objects of `C` satisfy (PF). -/
theorem full_of_isCompactRelativeTo [(Ind.yoneda ⋙ G).Faithful] [(Ind.yoneda ⋙ G).Full]
    [∀ X : C, IsCompactRelativeTo (Ind.yoneda ⋙ G) (G.obj (Ind.yoneda.obj X))] : G.Full :=
  full_of_bijective G fun X Y ↦ bijective_of_isCompactRelativeTo G X Y

/-- If `G` is fully faithful and commutes with filtered colimits, then the images of the objects of
`C` satisfy (PF). -/
theorem isCompactRelativeTo_of_full [G.Full] [G.Faithful] (X : C) :
    IsCompactRelativeTo (Ind.yoneda ⋙ G) (G.obj (Ind.yoneda.obj X)) where
  preservesColimit J _ _ K := by
    let c := colimit.cocone (K ⋙ Ind.yoneda)
    have hc : IsColimit c := colimit.isColimit (K ⋙ Ind.yoneda)
    refine preservesColimit_of_preserves_colimit_cocone (isColimitOfPreserves G hc) ?_
    refine Types.FilteredColimit.isColimitOf _ _ (fun a ↦ ?_) (fun i j a b h ↦ ?_)
    · obtain ⟨a', rfl⟩ := G.map_surjective (X := Ind.yoneda.obj X) (Y := c.pt) a
      obtain ⟨j, p, hp⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc a'
      refine ⟨j, G.map p, ?_⟩
      change G.map a' = G.map p ≫ G.map (c.ι.app j)
      rw [← G.map_comp, hp]
    · obtain ⟨a', rfl⟩ := G.map_surjective (X := Ind.yoneda.obj X) (Y := Ind.yoneda.obj (K.obj i)) a
      obtain ⟨b', rfl⟩ := G.map_surjective (X := Ind.yoneda.obj X) (Y := Ind.yoneda.obj (K.obj j)) b
      obtain ⟨k, s, t, hst⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hc (i := i) (j := j)
        a' b' (G.map_injective (by
          rw [G.map_comp, G.map_comp]
          exact h))
      refine ⟨k, s, t, ?_⟩
      change G.map a' ≫ G.map (Ind.yoneda.map (K.map s)) =
        G.map b' ≫ G.map (Ind.yoneda.map (K.map t))
      rw [← G.map_comp, ← G.map_comp]
      exact congrArg G.map hst

variable {G}

/-- A functor `G` on `Ind C` that commutes with filtered colimits is fully faithful if and only if
its restriction to `C` is fully faithful and the images of the objects of `C` satisfy (PF). -/
theorem full_and_faithful_iff : (G.Full ∧ G.Faithful) ↔
    ((Ind.yoneda ⋙ G).Full ∧ (Ind.yoneda ⋙ G).Faithful ∧
      ∀ X : C, IsCompactRelativeTo (Ind.yoneda ⋙ G) (G.obj (Ind.yoneda.obj X))) := by
  constructor
  · rintro ⟨_, _⟩
    exact ⟨inferInstance, inferInstance, isCompactRelativeTo_of_full G⟩
  · rintro ⟨_, _, _⟩
    exact ⟨full_of_isCompactRelativeTo G, faithful_of_isCompactRelativeTo G⟩

/-- A fully faithful functor `G` on `Ind C` that commutes with filtered colimits is an equivalence
if every object of the target is a small filtered colimit of images of objects of `C`. -/
theorem isEquivalence_of_exists_isColimit [G.Full] [G.Faithful]
    (h : ∀ Y : E, ∃ (J : Type v) (_ : SmallCategory J) (_ : IsFiltered J) (K : J ⥤ C)
      (c : Cocone (K ⋙ Ind.yoneda ⋙ G)), Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ Y)) :
    G.IsEquivalence where
  essSurj := ⟨fun Y ↦ by
    obtain ⟨J, _, _, K, c, ⟨hc⟩, ⟨e⟩⟩ := h Y
    exact ⟨colimit (K ⋙ Ind.yoneda), ⟨(isColimitOfPreserves G
      (colimit.isColimit (K ⋙ Ind.yoneda))).coconePointUniqueUpToIso hc ≪≫ e⟩⟩⟩

section

variable [HasFilteredColimitsOfSize.{v, v} E] (f : C ⥤ E)

/-- The extension of `f : C ⥤ E` to `Ind C` is fully faithful if and only if `f` is fully faithful
and the images of the objects of `C` satisfy (PF). -/
theorem extend_full_and_faithful_iff : ((extend f).Full ∧ (extend f).Faithful) ↔
    (f.Full ∧ f.Faithful ∧ ∀ X : C, IsCompactRelativeTo f (f.obj X)) := by
  rw [full_and_faithful_iff]
  constructor
  · rintro ⟨_, _, h⟩
    refine ⟨.of_iso (extendIso f), .of_iso (extendIso f), fun X ↦ ?_⟩
    have := h X
    exact IsCompactRelativeTo.of_iso (X := (extend f).obj (Ind.yoneda.obj X)) (extendIso f)
      ((extendIso f).app X)
  · rintro ⟨_, _, h⟩
    refine ⟨.of_iso (extendIso f).symm, .of_iso (extendIso f).symm, fun X ↦ ?_⟩
    have := h X
    exact IsCompactRelativeTo.of_iso (Y := (extend f).obj (Ind.yoneda.obj X)) (extendIso f).symm
      ((extendIso f).symm.app X)

omit [HasFilteredColimitsOfSize.{v, v} E] in
/-- If `G` is fully faithful on `Ind C`, then the category of objects of `C` over an object `G(X)`
is filtered and cofinally small. -/
theorem costructuredArrow_of_full_of_faithful (G : Ind C ⥤ E) [G.Full] [G.Faithful] (X : Ind C) :
    IsFiltered (CostructuredArrow (Ind.yoneda ⋙ G) (G.obj X)) ∧
      FinallySmall.{v} (CostructuredArrow (Ind.yoneda ⋙ G) (G.obj X)) := by
  let e₁ : CostructuredArrow (Ind.yoneda (C := C)) X ≌
      CostructuredArrow (Ind.yoneda ⋙ G) (G.obj X) :=
    (CostructuredArrow.post Ind.yoneda G X).asEquivalence
  let e₂ : CostructuredArrow (Ind.yoneda (C := C)) X ≌
      CostructuredArrow CategoryTheory.yoneda ((Ind.inclusion C).obj X) :=
    (CostructuredArrow.post Ind.yoneda (Ind.inclusion C) X).asEquivalence.trans
      (CostructuredArrow.mapNatIso Ind.yonedaCompInclusion)
  have h := (isIndObject_iff _).1 (isIndObject_inclusion_obj X)
  have := h.1
  have := h.2
  exact ⟨IsFiltered.of_equivalence (e₂.symm.trans e₁),
    FinallySmall.mk' (fromFinalModel.{v} _ ⋙ (e₂.symm.trans e₁).functor)⟩

omit [HasFilteredColimitsOfSize.{v, v} E] in
/-- `C` is dense in `Ind C`. -/
instance isDense_yoneda : (Ind.yoneda (C := C)).IsDense := by
  have := ObjectProperty.isDense_ι _ (le_isFinitelyPresentable (C := C)) essImage_ind
  exact Functor.IsDense.of_iso (Ind.yoneda (C := C)).toEssImageCompι

/-- The extension of `f : C ⥤ E` to `Ind C` is an equivalence if and only if `f` is fully faithful,
the images of the objects of `C` satisfy (PF), `f` is dense and the categories `C/Y` are filtered
and cofinally small. -/
theorem extend_isEquivalence_iff [LocallySmall.{v} E] : (extend f).IsEquivalence ↔
    (f.Full ∧ f.Faithful ∧ (∀ X : C, IsCompactRelativeTo f (f.obj X)) ∧ f.IsDense ∧
      ∀ Y : E, IsFiltered (CostructuredArrow f Y) ∧ FinallySmall.{v} (CostructuredArrow f Y)) := by
  constructor
  · intro h
    obtain ⟨h₁, h₂, h₃⟩ := (extend_full_and_faithful_iff f).1 ⟨inferInstance, inferInstance⟩
    refine ⟨h₁, h₂, h₃, Functor.IsDense.of_iso (extendIso f), fun Y ↦ ?_⟩
    have h := costructuredArrow_of_full_of_faithful (extend f) ((extend f).objPreimage Y)
    let e : CostructuredArrow (Ind.yoneda ⋙ extend f) ((extend f).obj ((extend f).objPreimage Y)) ≌
        CostructuredArrow f Y :=
      (CostructuredArrow.mapNatIso (extendIso f)).trans
        (CostructuredArrow.mapIso ((extend f).objObjPreimageIso Y))
    have := h.1
    have := h.2
    exact ⟨IsFiltered.of_equivalence e, FinallySmall.mk' (fromFinalModel.{v} _ ⋙ e.functor)⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    obtain ⟨_, _⟩ := (extend_full_and_faithful_iff f).2 ⟨h₁, h₂, h₃⟩
    refine isEquivalence_of_exists_isColimit fun Y ↦ ?_
    obtain ⟨_, _⟩ := h₅ Y
    have : LocallySmall.{v} (CostructuredArrow f Y) :=
      locallySmall_of_faithful.{v} (CostructuredArrow.proj f Y ⋙ f)
    let u := FinallySmall.fromFilteredFinalModel.{v} (CostructuredArrow f Y)
    let c := Cocone.whisker u
      ((Functor.LeftExtension.mk _ f.rightUnitor.inv).coconeAt Y)
    have hc : IsColimit c := (Functor.Final.isColimitWhiskerEquiv u _).symm (f.denseAt Y)
    let α : u ⋙ CostructuredArrow.proj f Y ⋙ Ind.yoneda ⋙ extend f ≅
        u ⋙ CostructuredArrow.proj f Y ⋙ f :=
      Functor.isoWhiskerLeft u (Functor.isoWhiskerLeft _ (extendIso f))
    exact ⟨_, inferInstance, inferInstance, u ⋙ CostructuredArrow.proj f Y,
      (Cocone.precompose α.hom).obj c, ⟨(IsColimit.precomposeHomEquiv α c).symm hc⟩, ⟨Iso.refl _⟩⟩

end

end Extend

section Map

variable {D : Type u'} [Category.{v} D] (f : C ⥤ D)

instance (X : C) : IsFinitelyPresentable.{v} ((map f).obj (Ind.yoneda.obj X)) :=
  isFinitelyPresentable_of_retract.{v} (Y := Ind.yoneda.obj (f.obj X))
    (Retract.ofIso ((mapIso f).app X))

/-- `Ind(f)` is faithful if and only if `f` is. -/
theorem map_faithful_iff : (map f).Faithful ↔ f.Faithful := by
  constructor
  · intro _
    have : (f ⋙ Ind.yoneda).Faithful := .of_iso (mapIso f)
    exact Functor.Faithful.of_comp f Ind.yoneda
  · intro _
    have : (Ind.yoneda ⋙ map f).Faithful := .of_iso (mapIso f).symm
    exact faithful_of_isCompactRelativeTo (map f)

/-- `Ind(f)` is fully faithful if and only if `f` is. -/
theorem map_full_and_faithful_iff : ((map f).Full ∧ (map f).Faithful) ↔ (f.Full ∧ f.Faithful) := by
  constructor
  · rintro ⟨_, _⟩
    have : (f ⋙ Ind.yoneda).Faithful := .of_iso (mapIso f)
    have : (f ⋙ Ind.yoneda).Full := .of_iso (mapIso f)
    exact ⟨Functor.Full.of_comp_faithful f Ind.yoneda, Functor.Faithful.of_comp f Ind.yoneda⟩
  · rintro ⟨_, _⟩
    have : (Ind.yoneda ⋙ map f).Faithful := .of_iso (mapIso f).symm
    have : (Ind.yoneda ⋙ map f).Full := .of_iso (mapIso f).symm
    exact ⟨full_of_isCompactRelativeTo (map f), faithful_of_isCompactRelativeTo (map f)⟩

instance [f.Faithful] : (map f).Faithful := (map_faithful_iff f).2 inferInstance

instance [f.Full] [f.Faithful] : (map f).Full :=
  ((map_full_and_faithful_iff f).2 ⟨inferInstance, inferInstance⟩).1

/-- The essential image of a fully faithful functor from an idempotent complete category is closed
under retracts. -/
theorem mem_essImage_of_retract {A : Type*} [Category* A] {B : Type*} [Category* B] (G : A ⥤ B)
    [G.Full] [G.Faithful] [IsIdempotentComplete A] {X : B} {Y : A} (r : Retract X (G.obj Y)) :
    G.essImage X := by
  obtain ⟨p, hp⟩ := G.map_surjective (r.r ≫ r.i)
  obtain ⟨Z, i, e, h₁, h₂⟩ := IsIdempotentComplete.idempotents_split Y p (G.map_injective (by
    rw [G.map_comp, hp, Category.assoc, r.retract_assoc]))
  refine ⟨Z, ⟨⟨G.map i ≫ r.r, r.i ≫ G.map e, ?_, ?_⟩⟩⟩
  · rw [Category.assoc, ← Category.assoc r.r, ← hp, ← G.map_comp, ← G.map_comp, ← G.map_id, ← h₂]
    simp [h₁]
  · have : G.map e ≫ G.map i = r.r ≫ r.i := by rw [← G.map_comp, h₂, hp]
    rw [Category.assoc, reassoc_of% this, r.retract, Category.comp_id, r.retract]

/-- `Ind(f)` is an equivalence if and only if `f` is fully faithful and every object of `D` is a
retract of an object in the image of `f`. -/
theorem map_isEquivalence_iff : (map f).IsEquivalence ↔
    (f.Full ∧ f.Faithful ∧ ∀ Y : D, ∃ X : C, Nonempty (Retract Y (f.obj X))) := by
  constructor
  · intro _
    obtain ⟨h₁, h₂⟩ := (map_full_and_faithful_iff f).1 ⟨inferInstance, inferInstance⟩
    refine ⟨h₁, h₂, fun Y ↦ ?_⟩
    obtain ⟨J, _, _, K, ι, ⟨hc⟩⟩ := exists_isColimit ((map f).objPreimage (Ind.yoneda.obj Y))
    obtain ⟨j, p, hp⟩ := IsFinitelyPresentable.exists_hom_of_isColimit
      (isColimitOfPreserves (map f) hc) ((map f).objObjPreimageIso (Ind.yoneda.obj Y)).inv
    refine ⟨K.obj j, ⟨Ind.yoneda.preimage (p ≫ (mapIso f).hom.app (K.obj j)),
      Ind.yoneda.preimage ((mapIso f).inv.app (K.obj j) ≫ (map f).map (ι.app j) ≫
        ((map f).objObjPreimageIso (Ind.yoneda.obj Y)).hom), Ind.yoneda.map_injective ?_⟩⟩
    have hp' : p ≫ (map f).map (ι.app j) = _ := hp
    rw [Functor.map_comp, Functor.map_preimage, Functor.map_preimage, Category.assoc,
      Iso.hom_inv_id_app_assoc, ← Category.assoc, hp', Iso.inv_hom_id, Functor.map_id]
  · rintro ⟨_, _, h⟩
    have hY (Y : D) : (map f).essImage (Ind.yoneda.obj Y) := by
      obtain ⟨X, ⟨r⟩⟩ := h Y
      exact mem_essImage_of_retract (map f) (X := Ind.yoneda.obj Y) (Y := Ind.yoneda.obj X)
        ((r.map Ind.yoneda).trans (Retract.ofIso ((mapIso f).symm.app X)))
    refine { essSurj := ⟨fun Y ↦ ?_⟩ }
    obtain ⟨J, _, _, K, ι, ⟨hc⟩⟩ := exists_isColimit Y
    let L : J ⥤ Ind C := Functor.essImage.liftFunctor (K ⋙ Ind.yoneda) (map f) (fun j ↦ hY _)
    let e : L ⋙ map f ≅ K ⋙ Ind.yoneda :=
      Functor.essImage.liftFunctorCompIso (K ⋙ Ind.yoneda) (map f) (fun j ↦ hY _)
    exact ⟨colimit L, ⟨(isColimitOfPreserves (map f) (colimit.isColimit L)).coconePointsIsoOfNatIso
      hc e⟩⟩

end Map

end Ind

end CategoryTheory
