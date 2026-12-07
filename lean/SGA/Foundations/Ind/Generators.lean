/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Presentable.Limits
import SGA.Foundations.Ind.FullyFaithful
import SGA.Foundations.Ind.Indexed

/-!
# Recognizing categories of ind-objects

Let `E` be a category with filtered colimits, `P` a property of objects of `E` and `f̄ : Ind(P) ⥤ E`
the functor `“colim” X_i ↦ colim X_i`.

* `Ind.mem_essImage_extend_iff`: the essential image of a fully faithful extension.
* `Ind.extend_isEquivalence_iff_retract`: if `E` has finite colimits and `P` is essentially small,
  then `f̄` is an equivalence if and only if `P` is dense, consists of finitely presentable objects,
  and every finitely presentable object is a retract of an object of `P`.
* `Ind.extend_isEquivalence_iff_eq`: if `P` is closed under retracts, this means that `P` is dense
  and equal to the property of being finitely presentable.
* `Ind.extend_isEquivalence_iff_closedUnderFiniteColimits`: or that `P` is dense, consists of
  finitely presentable objects and is closed under finite colimits.
-/

universe w v u v' u'

namespace CategoryTheory

open Limits Opposite

namespace Ind

section

variable {C : Type u} [Category.{v} C] {E : Type u'} [Category.{v'} E]
  [HasFilteredColimitsOfSize.{v, v} E] (f : C ⥤ E)

/-- The category of objects of `C` over an ind-object is filtered and cofinally small. -/
theorem costructuredArrow_yoneda (X : Ind C) :
    IsFiltered (CostructuredArrow (Ind.yoneda (C := C)) X) ∧
      FinallySmall.{v} (CostructuredArrow (Ind.yoneda (C := C)) X) := by
  let e : CostructuredArrow (Ind.yoneda (C := C)) X ≌
      CostructuredArrow CategoryTheory.yoneda ((Ind.inclusion C).obj X) :=
    (CostructuredArrow.post Ind.yoneda (Ind.inclusion C) X).asEquivalence.trans
      (CostructuredArrow.mapNatIso Ind.yonedaCompInclusion)
  obtain ⟨_, _⟩ := (isIndObject_iff _).1 (isIndObject_inclusion_obj X)
  exact ⟨IsFiltered.of_equivalence e.symm, FinallySmall.mk' (fromFinalModel.{v} _ ⋙ e.inverse)⟩

instance (X : Ind C) : IsFiltered (CostructuredArrow (Ind.yoneda (C := C)) X) :=
  (costructuredArrow_yoneda X).1

instance (X : Ind C) : FinallySmall.{v} (CostructuredArrow (Ind.yoneda (C := C)) X) :=
  (costructuredArrow_yoneda X).2

/-- The essential image of a fully faithful extension `f̄ : Ind C ⥤ E`: the objects `Y` for which
`C/Y` is filtered and cofinally small and `Y` is the colimit of `C/Y → E`. -/
theorem mem_essImage_extend_iff [LocallySmall.{v} E] [(extend f).Full] [(extend f).Faithful]
    [f.Faithful] (Y : E) : (extend f).essImage Y ↔
      (IsFiltered (CostructuredArrow f Y) ∧ FinallySmall.{v} (CostructuredArrow f Y) ∧
        f.isDenseAt Y) := by
  constructor
  · rintro ⟨X, ⟨e₀⟩⟩
    obtain ⟨_, _⟩ := costructuredArrow_of_full_of_faithful (extend f) X
    let e : CostructuredArrow (Ind.yoneda ⋙ extend f) ((extend f).obj X) ≌ CostructuredArrow f Y :=
      (CostructuredArrow.mapNatIso (extendIso f)).trans (CostructuredArrow.mapIso e₀)
    refine ⟨IsFiltered.of_equivalence e,
      FinallySmall.mk' (fromFinalModel.{v} _ ⋙ e.functor), ?_⟩
    have : LocallySmall.{v} (CostructuredArrow (Ind.yoneda (C := C)) X) :=
      locallySmall_of_faithful.{v} (CostructuredArrow.proj (Ind.yoneda (C := C)) X)
    have : PreservesColimitsOfShape (CostructuredArrow (Ind.yoneda (C := C)) X) (extend f) :=
      FinallySmall.preservesColimitsOfShape_of_isFiltered.{v} _ _
    have h : (Ind.yoneda ⋙ extend f).DenseAt ((extend f).obj X) :=
      IsColimit.ofWhiskerEquivalence (CostructuredArrow.post Ind.yoneda (extend f) X).asEquivalence
        (IsColimit.ofIsoColimit ((isColimitOfPreserves (extend f) (Ind.yoneda.denseAt X)))
          (Cocone.ext (Iso.refl _)))
    exact ⟨(h.ofNatIso (extendIso f)).ofIso e₀⟩
  · rintro ⟨_, _, ⟨h⟩⟩
    have : LocallySmall.{v} (CostructuredArrow f Y) :=
      locallySmall_of_faithful.{v} (CostructuredArrow.proj f Y ⋙ f)
    let u := FinallySmall.fromFilteredFinalModel.{v} (CostructuredArrow f Y)
    have hc : IsColimit (Cocone.whisker u
      ((Functor.LeftExtension.mk _ f.rightUnitor.inv).coconeAt Y)) :=
      (Functor.Final.isColimitWhiskerEquiv u _).symm h
    let α : (u ⋙ CostructuredArrow.proj f Y ⋙ Ind.yoneda) ⋙ extend f ≅
        u ⋙ CostructuredArrow.proj f Y ⋙ f :=
      Functor.isoWhiskerLeft u (Functor.isoWhiskerLeft _ (extendIso f))
    exact ⟨colimit (u ⋙ CostructuredArrow.proj f Y ⋙ Ind.yoneda),
      ⟨(isColimitOfPreserves (extend f) (colimit.isColimit _)).coconePointsIsoOfNatIso hc α⟩⟩

/-- The extension of a right exact functor commutes with all small colimits. -/
theorem preservesColimits_extend {E : Type u'} [Category.{v} E] (f : C ⥤ E)
    [HasFilteredColimitsOfSize.{v, v} E] [HasFiniteColimits C] [PreservesFiniteColimits f] :
    PreservesColimitsOfSize.{v, v} (extend f) := by
  have : PreservesColimitsOfSize.{v, v} (colimFunctor E) :=
    (adjunction E).leftAdjoint_preservesColimits
  have : PreservesColimitsOfSize.{v, v} (map f ⋙ colimFunctor E) := inferInstance
  exact preservesColimits_of_natIso (F := map f ⋙ colimFunctor E) (mapCompExtend f (𝟭 E))

end

section

variable {E : Type u'} [Category.{v} E] [HasFilteredColimitsOfSize.{v, v} E] (P : ObjectProperty E)

/-- If `P` consists of finitely presentable objects, `Ind(P) ⥤ E` is fully faithful. -/
theorem extend_ι_full_and_faithful (hP : P ≤ ObjectProperty.isFinitelyPresentable.{v} E) :
    (extend P.ι).Full ∧ (extend P.ι).Faithful :=
  (extend_full_and_faithful_iff P.ι).2 ⟨inferInstance, inferInstance, fun X ↦
    have : IsFinitelyPresentable.{v} (P.ι.obj X) := hP _ X.2
    inferInstance⟩

/-- If `Ind(P) ⥤ E` is fully faithful and contains (up to isomorphism) all the objects of `E`, then
`P` consists of finitely presentable objects. -/
theorem le_isFinitelyPresentable_of_isEquivalence [(extend P.ι).IsEquivalence] :
    P ≤ ObjectProperty.isFinitelyPresentable.{v} E := by
  intro X hX
  have := Cardinal.fact_isRegular_aleph0.{v}
  have h : IsFinitelyPresentable.{v} ((extend P.ι).obj (Ind.yoneda.obj ⟨X, hX⟩)) :=
    (isCardinalPresentable_iff_of_isEquivalence _ _ _).2
      (isFinitelyPresentable_yoneda_obj (⟨X, hX⟩ : P.FullSubcategory))
  exact isFinitelyPresentable_of_retract.{v} (X := X)
    (Y := (extend P.ι).obj (Ind.yoneda.obj ⟨X, hX⟩))
    (Retract.ofIso ((extendIso P.ι).symm.app ⟨X, hX⟩))

variable [HasFiniteColimits E]

omit [HasFiniteColimits E] [HasFilteredColimitsOfSize.{v, v} E] in
/-- Finitely presentable objects are closed under finite colimits. -/
instance isClosedUnderColimitsOfShape_isFinitelyPresentable (J : Type) [SmallCategory J]
    [FinCategory J] :
    (ObjectProperty.isFinitelyPresentable.{v} E).IsClosedUnderColimitsOfShape J :=
  have := Cardinal.fact_isRegular_aleph0.{v}
  isClosedUnderColimitsOfShape_isCardinalPresentable.{v} E
    ((hasCardinalLT_aleph0_iff _).2 inferInstance)

omit [HasFilteredColimitsOfSize.{v, v} E] in
theorem hasFiniteColimits_fullSubcategory
    (h : ∀ (J : Type) [SmallCategory J] [FinCategory J], P.IsClosedUnderColimitsOfShape J) :
    HasFiniteColimits P.FullSubcategory :=
  ⟨fun J _ _ ↦ have := h J; inferInstance⟩

omit [HasFilteredColimitsOfSize.{v, v} E] in
theorem preservesFiniteColimits_ι
    (h : ∀ (J : Type) [SmallCategory J] [FinCategory J], P.IsClosedUnderColimitsOfShape J) :
    PreservesFiniteColimits P.ι :=
  ⟨fun J _ _ ↦ have := h J; inferInstance⟩

/-- Let `Q` be closed under finite colimits and consist of finitely presentable objects. If `Q`
contains a small dense subcategory, then `Ind(Q) ⥤ E` is an equivalence. -/
theorem extend_isEquivalence_of_le (Q : ObjectProperty E)
    (h : ∀ (J : Type) [SmallCategory J] [FinCategory J], Q.IsClosedUnderColimitsOfShape J)
    (hQ : Q ≤ ObjectProperty.isFinitelyPresentable.{v} E) (hPQ : P ≤ Q)
    [EssentiallySmall.{v} P.FullSubcategory] [P.ι.IsDense] : (extend Q.ι).IsEquivalence := by
  obtain ⟨_, _⟩ := extend_ι_full_and_faithful Q hQ
  have := hasFiniteColimits_fullSubcategory Q h
  have := preservesFiniteColimits_ι Q h
  have := preservesColimits_extend Q.ι
  refine { essSurj := ⟨fun Y ↦ ?_⟩ }
  have hmem (g : CostructuredArrow P.ι Y) :
      (extend Q.ι).essImage ((CostructuredArrow.proj P.ι Y ⋙ P.ι).obj g) :=
    ⟨Ind.yoneda.obj ⟨g.left.1, hPQ _ g.left.2⟩, ⟨(extendIso Q.ι).app ⟨g.left.1, hPQ _ g.left.2⟩⟩⟩
  let L := Functor.essImage.liftFunctor (CostructuredArrow.proj P.ι Y ⋙ P.ι) (extend Q.ι) hmem
  let e : L ⋙ extend Q.ι ≅ CostructuredArrow.proj P.ι Y ⋙ P.ι :=
    Functor.essImage.liftFunctorCompIso _ _ hmem
  have : EssentiallySmall.{v} (CostructuredArrow P.ι Y) := inferInstance
  let s := equivSmallModel.{v} (CostructuredArrow P.ι Y)
  have : HasColimitsOfShape (CostructuredArrow P.ι Y) (Ind Q.FullSubcategory) :=
    hasColimitsOfShape_of_equivalence s.symm
  have : PreservesColimitsOfShape (CostructuredArrow P.ι Y) (extend Q.ι) :=
    preservesColimitsOfShape_of_equiv s.symm _
  exact ⟨colimit L, ⟨(isColimitOfPreserves (extend Q.ι)
    (colimit.isColimit L)).coconePointsIsoOfNatIso (P.ι.denseAt Y) e⟩⟩

variable [EssentiallySmall.{v} P.FullSubcategory]

/-- If `E` has finite colimits and `P` is essentially small, then `Ind(P) ⥤ E` is an equivalence if
and only if `P` is dense, consists of finitely presentable objects and every finitely presentable
object is a retract of an object of `P`. -/
theorem extend_isEquivalence_iff_retract : (extend P.ι).IsEquivalence ↔
    (P.ι.IsDense ∧ P ≤ ObjectProperty.isFinitelyPresentable.{v} E ∧
      ∀ Y : E, IsFinitelyPresentable.{v} Y → ∃ X : E, P X ∧ Nonempty (Retract Y X)) := by
  constructor
  · intro h
    refine ⟨((extend_isEquivalence_iff P.ι).1 h).2.2.2.1,
      le_isFinitelyPresentable_of_isEquivalence P, fun Y hY ↦ ?_⟩
    have := Cardinal.fact_isRegular_aleph0.{v}
    let e := (extend P.ι).objObjPreimageIso Y
    have h₁ : IsFinitelyPresentable.{v} ((extend P.ι).obj ((extend P.ι).objPreimage Y)) :=
      isFinitelyPresentable_of_retract.{v} (Retract.ofIso e)
    have h₂ : IsFinitelyPresentable.{v} ((extend P.ι).objPreimage Y) :=
      (isCardinalPresentable_iff_of_isEquivalence _ _ (extend P.ι)).1 h₁
    obtain ⟨X, ⟨r⟩⟩ := exists_retract_of_isFinitelyPresentable ((extend P.ι).objPreimage Y)
    exact ⟨X.1, X.2, ⟨(Retract.ofIso e.symm).trans
      ((r.map (extend P.ι)).trans (Retract.ofIso ((extendIso P.ι).app X)))⟩⟩
  · rintro ⟨_, hP, hr⟩
    have h₁ := extend_isEquivalence_of_le P (ObjectProperty.isFinitelyPresentable.{v} E)
      (fun J _ _ ↦ inferInstance) le_rfl hP
    have h₂ : (map (ObjectProperty.ιOfLE hP)).IsEquivalence := by
      refine (map_isEquivalence_iff _).2 ⟨inferInstance, inferInstance, fun Y ↦ ?_⟩
      obtain ⟨X, hX, ⟨r⟩⟩ := hr Y.1 Y.2
      exact ⟨⟨X, hX⟩, ⟨⟨ObjectProperty.homMk r.i, ObjectProperty.homMk r.r, by
        ext; exact r.retract⟩⟩⟩
    have h₃ : (map (ObjectProperty.ιOfLE hP) ⋙
      extend (ObjectProperty.isFinitelyPresentable.{v} E).ι).IsEquivalence := inferInstance
    exact Functor.isEquivalence_of_iso (G := extend P.ι)
      (mapCompExtend (ObjectProperty.ιOfLE hP) (ObjectProperty.isFinitelyPresentable.{v} E).ι)

/-- If `P` is closed under retracts, then `Ind(P) ⥤ E` is an equivalence if and only if `P` is dense
and equal to the property of being finitely presentable. -/
theorem extend_isEquivalence_iff_eq [P.IsStableUnderRetracts] : (extend P.ι).IsEquivalence ↔
    (P.ι.IsDense ∧ P = ObjectProperty.isFinitelyPresentable.{v} E) := by
  rw [extend_isEquivalence_iff_retract]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨h₁, le_antisymm h₂ fun Y hY ↦ ?_⟩
    obtain ⟨X, hX, ⟨r⟩⟩ := h₃ Y hY
    exact P.prop_of_retract r hX
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁, h₂.le, fun Y hY ↦ ⟨Y, by rw [h₂]; exact hY, ⟨Retract.refl Y⟩⟩⟩

/-- If `P` is closed under retracts, then `Ind(P) ⥤ E` is an equivalence if and only if `P` is
dense, consists of finitely presentable objects and is closed under finite colimits in `E`. -/
theorem extend_isEquivalence_iff_closedUnderFiniteColimits [P.IsStableUnderRetracts] :
    (extend P.ι).IsEquivalence ↔
      (P.ι.IsDense ∧ P ≤ ObjectProperty.isFinitelyPresentable.{v} E ∧
        ∀ (J : Type) [SmallCategory J] [FinCategory J], P.IsClosedUnderColimitsOfShape J) := by
  constructor
  · intro h
    obtain ⟨h₁, rfl⟩ := (extend_isEquivalence_iff_eq P).1 h
    exact ⟨h₁, le_rfl, fun J _ _ ↦ inferInstance⟩
  · rintro ⟨_, h₂, h₃⟩
    exact extend_isEquivalence_of_le P P h₃ h₂ le_rfl

end

end Ind

end CategoryTheory
