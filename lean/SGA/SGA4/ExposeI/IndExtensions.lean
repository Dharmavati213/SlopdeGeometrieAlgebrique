/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeI.IndFunctors
import SGA.SGA4.ExposeI.StrictIndObjects

/-!
# SGA 4, Exposé I, 8.7.5, 8.7.6 (last sentences) and 8.12.6

* 8.7.5: the condition (iii) holds if `C` is small and has finite colimits, and `f` commutes with
  them.
* 8.7.6: the image of `Ind(E_PF) → E`, if `E` has finite colimits and `E_PF` is small.
* 8.12.6: if the objects of `C` have no infinite chains of strict quotients, then every left exact
  presheaf is strictly ind-representable. SGA's condition is about the strict quotients of one
  object. Its proof uses that a strict quotient of a strict quotient is a strict quotient. This is
  not true in every category, so the condition here is about chains.
-/

universe v u u'

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeI

section Extensions

variable {C : Type u} [Category.{v} C] {E : Type u'} [Category.{v} E]

/-- I.8.7.5, last sentence: suppose that `C` is equivalent to a small category and has finite
colimits, and that `f : C → E` commutes with them. Then, for every `X` in `E`, the category of
objects of `C` over `X` is filtered and essentially small. -/
theorem isFiltered_and_finallySmall_costructuredArrow [EssentiallySmall.{v} C] [HasFiniteColimits C]
    (f : C ⥤ E) [PreservesFiniteColimits f] (X : E) :
    IsFiltered (CostructuredArrow f X) ∧ FinallySmall.{v} (CostructuredArrow f X) := by
  have : RepresentablyCoflat f := coflat_of_preservesFiniteColimits f
  have : EssentiallySmall.{v} (CostructuredArrow f X) := inferInstance
  exact ⟨inferInstance, finallySmall_of_essentiallySmall _⟩

variable [HasFilteredColimitsOfSize.{v, v} E] [HasFiniteColimits E]
  [EssentiallySmall.{v} (ObjectProperty.isFinitelyPresentable.{v} E).FullSubcategory]

/-- I.8.7.6: suppose that `E` has finite colimits, and that `E_PF` is equivalent to a small
category. Then the image of `Ind(E_PF) → E` consists of the objects `X` which are the colimit of the
objects of `E_PF` over `X`. (mathlib says: the inclusion of `E_PF` is dense at `X`.) -/
theorem indExtend_isFinitelyPresentable_essImage_iff (X : E) :
    (Ind.extend (ObjectProperty.isFinitelyPresentable.{v} E).ι).essImage X ↔
      (ObjectProperty.isFinitelyPresentable.{v} E).ι.isDenseAt X := by
  let P := ObjectProperty.isFinitelyPresentable.{v} E
  obtain ⟨_, _⟩ := indExtend_isFinitelyPresentable_fullyFaithful (E := E)
  have : HasFiniteColimits P.FullSubcategory := ⟨fun J _ _ => inferInstance⟩
  have : PreservesFiniteColimits P.ι := ⟨fun J _ _ => inferInstance⟩
  rw [indExtend_essImage_iff]
  obtain ⟨h₁, h₂⟩ := isFiltered_and_finallySmall_costructuredArrow P.ι X
  exact ⟨fun h => h.2.2, fun h => ⟨h₁, h₂, h⟩⟩

end Extensions

section Artinian

variable {C : Type u} [Category.{v} C] {F : Cᵒᵖ ⥤ Type v}

/-- The relation "`Y` is a strict quotient of `X`, and not `X` itself". -/
def ProperStrictQuotient (Y X : C) : Prop := ∃ p : X ⟶ Y, EffectiveEpi p ∧ ¬ IsIso p

/-- I.8.12.6: if there are no infinite chains of proper strict quotients, then every map `X → F`
factors through a minimal one. -/
theorem hasEnoughMinimalPairs_of_wellFounded (h : WellFounded (ProperStrictQuotient (C := C))) :
    HasEnoughMinimalPairs F := by
  intro X
  induction X using h.induction with
  | _ X ih =>
    intro u
    by_cases hu : IsMinimalPair u
    · exact ⟨X, 𝟙 X, u, hu, by rw [yoneda.map_id, Category.id_comp]⟩
    · simp only [IsMinimalPair, not_forall] at hu
      obtain ⟨X', p, u', hp, rfl, hp'⟩ := hu
      obtain ⟨X'', f, u'', hu'', rfl⟩ := ih X' ⟨p, hp, hp'⟩ u'
      exact ⟨X'', p ≫ f, u'', hu'', by rw [yoneda.map_comp, Category.assoc]⟩

/-- I.8.12.6: suppose that `C` has finite colimits and a small subcategory that generates by strict
epimorphisms, and that there are no infinite chains of proper strict quotients in `C`. Then these
are equivalent for a presheaf `F`: it is left exact; it is ind-representable; it is strictly
ind-representable. -/
theorem leftExact_tfae_of_wellFounded [HasFiniteColimits C] {P : ObjectProperty C}
    [ObjectProperty.Small.{v} P] (hP : GeneratesByStrictEpi P)
    (h : WellFounded (ProperStrictQuotient (C := C))) :
    List.TFAE [PreservesFiniteLimits F, IsIndObject F, IsStrictlyIndRepresentable F] := by
  tfae_have 1 → 3 := fun _ =>
    isStrictlyIndRepresentable_of_hasEnoughMinimalPairs hP (hasEnoughMinimalPairs_of_wellFounded h)
  tfae_have 3 → 2 := fun ⟨I, _, _, K, ι, _, ⟨hι⟩⟩ =>
    ⟨⟨{ I := I, F := K, ι := ι, isColimit := hι }⟩⟩
  tfae_have 2 → 1 := preservesFiniteLimits_of_isIndObject
  tfae_finish

end Artinian

end SGA.SGA4.ExposeI
