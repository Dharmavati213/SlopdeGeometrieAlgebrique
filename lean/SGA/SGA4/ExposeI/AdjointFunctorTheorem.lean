/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Adjunction.Opposites
import Mathlib.CategoryTheory.Adjunction.Reflective
import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.CategoryTheory.Functor.KanExtension.Dense
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Limits.Presheaf
import SGA.SGA4.ExposeI.GeneratingFamilies

/-!
# SGA 4 I 8.12.7, 8.12.8: the adjoint functor theorem

Let `C` be a category with small limits and a small subcategory that cogenerates by strict
monomorphisms. A functor out of `C` has a left adjoint if and only if it commutes with small limits.

We prove the dual. Let `D` have small colimits and a small dense subcategory `A`. Then `D` is a
reflective subcategory of the presheaves on `A`. For presheaves on `A` the theorem is easy, and it
passes to `D`.

SGA's proof goes through minimal pairs (8.12.4). It treats a strict quotient of a strict quotient as
a strict quotient, which is not true in every category. The proof here does not need this.
-/

universe w v u v' u'

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeI

section

variable {A : Type w} [SmallCategory A] {D : Type u} [Category.{w} D]
  [HasColimitsOfSize.{w, w} D] (i : A ⥤ D) [i.IsDense] {E : Type u'} [Category.{w} E]

include i

/-- A functor that keeps small colimits has a right adjoint, if its source has small colimits and a
small dense subcategory. -/
theorem isLeftAdjoint_of_isDense (f : D ⥤ E) [PreservesColimitsOfSize.{w, w} f] :
    f.IsLeftAdjoint := by
  let N : D ⥤ Aᵒᵖ ⥤ Type w := Presheaf.restrictedULiftYoneda.{w} i
  let L : (Aᵒᵖ ⥤ Type w) ⥤ D := (uliftYoneda.{w} : A ⥤ Aᵒᵖ ⥤ Type w).leftKanExtension i
  let adj : L ⊣ N := Presheaf.uliftYonedaAdjunction.{w} _
    ((uliftYoneda.{w} : A ⥤ Aᵒᵖ ⥤ Type w).leftKanExtensionUnit i)
  have : N.Full := inferInstanceAs (Presheaf.restrictedULiftYoneda.{w} i).Full
  have : N.Faithful := inferInstanceAs (Presheaf.restrictedULiftYoneda.{w} i).Faithful
  have : PreservesColimitsOfSize.{w, w} L := adj.leftAdjoint_preservesColimits
  have : (uliftYoneda.{w} : A ⥤ Aᵒᵖ ⥤ Type w).HasPointwiseLeftKanExtension
      (uliftYoneda.{w} ⋙ L ⋙ f) := fun P =>
    ⟨⟨⟨_, isColimitOfPreserves (L ⋙ f) (Presheaf.isColimitTautologicalCocone'.{w} P)⟩⟩⟩
  have : (L ⋙ f).IsLeftAdjoint := ⟨_, ⟨Presheaf.uliftYonedaAdjunction.{w} (L ⋙ f) (𝟙 _)⟩⟩
  let adj' := Adjunction.ofIsLeftAdjoint (L ⋙ f)
  let : Reflective N := { L := L, adj := adj }
  -- the right adjoint takes its values in `D`
  have hs (Y : E) : N.essImage ((L ⋙ f).rightAdjoint.obj Y) := by
    let P := (L ⋙ f).rightAdjoint.obj Y
    have : IsIso (L.map (adj.unit.app P)) := inferInstance
    have : IsIso ((L ⋙ f).map (adj.unit.app P)) :=
      inferInstanceAs (IsIso (f.map (L.map (adj.unit.app P))))
    let r : N.obj (L.obj P) ⟶ P := adj'.homEquiv _ _
      (inv ((L ⋙ f).map (adj.unit.app P)) ≫ (adj'.homEquiv _ _).symm (𝟙 P))
    have hr : adj.unit.app P ≫ r = 𝟙 P := by
      refine (adj'.homEquiv_naturality_left (adj.unit.app P) _).symm.trans ?_
      refine (congrArg (adj'.homEquiv _ _) (IsIso.hom_inv_id_assoc _ _)).trans ?_
      exact Equiv.apply_symm_apply _ _
    have : IsSplitMono ((reflectorAdjunction N).unit.app P) := ⟨⟨⟨r, hr⟩⟩⟩
    exact mem_essImage_of_unit_isSplitMono (i := N) (A := P)
  let R : E ⥤ D := N.essImage.lift _ hs ⋙ N.toEssImage.inv
  have e : R ⋙ N ≅ 𝟭 E ⋙ (L ⋙ f).rightAdjoint :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ N.toEssImageCompι.symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight N.toEssImage.asEquivalence.counitIso _ ≪≫
        Functor.leftUnitor _) ≪≫ N.essImage.liftCompιIso _ hs ≪≫ (Functor.leftUnitor _).symm
  exact ⟨R, ⟨adj'.restrictFullyFaithful (Functor.FullyFaithful.ofFullyFaithful N)
    (Functor.FullyFaithful.id _)
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (asIso adj.counit) f ≪≫
      Functor.leftUnitor _ ≪≫ (Functor.rightUnitor _).symm) e.symm⟩⟩

end

/-- The dual of I.8.12.8, for a category `D` with small colimits and a small subcategory `P` that
generates by strict epimorphisms: a functor `D → E` has a right adjoint if and only if it commutes
with small colimits. -/
theorem isLeftAdjoint_iff_of_generatesByStrictEpi {D : Type u} [Category.{w} D]
    [HasColimitsOfSize.{w, w} D] {P : ObjectProperty D} [ObjectProperty.Small.{w} P]
    (hP : GeneratesByStrictEpi P) {E : Type u'} [Category.{w} E] (f : D ⥤ E) :
    f.IsLeftAdjoint ↔ PreservesColimitsOfSize.{w, w} f := by
  refine ⟨fun h ↦ (Adjunction.ofIsLeftAdjoint f).leftAdjoint_preservesColimits, fun h ↦ ?_⟩
  have : P.ι.IsDense := generatesByStrictEpi_iff_isDense.1 hP
  have : EssentiallySmall.{w} P.FullSubcategory := inferInstance
  have : ((equivSmallModel.{w} P.FullSubcategory).inverse ⋙ P.ι).IsDense := inferInstance
  exact isLeftAdjoint_of_isDense ((equivSmallModel.{w} P.FullSubcategory).inverse ⋙ P.ι) f

variable {C : Type u} [Category.{w} C] [HasLimitsOfSize.{w, w} C] {P : ObjectProperty Cᵒᵖ}
  [ObjectProperty.Small.{w} P] (hP : GeneratesByStrictEpi P)

include hP

/-- I.8.12.8: let `C` be a category with small limits and a small subcategory (here the opposite of
`P`) that cogenerates by strict monomorphisms. A functor `C → C'` has a left adjoint if and only if
it commutes with small limits. (SGA says "cogenerating"; in I.7.1.2 it says that the first and
strongest of the notions of I.7.1 may be read there. This is the one used here.) -/
theorem isRightAdjoint_iff_preservesLimits {C' : Type u'} [Category.{w} C'] (f : C ⥤ C') :
    f.IsRightAdjoint ↔ PreservesLimitsOfSize.{w, w} f := by
  refine ⟨fun h ↦ (Adjunction.ofIsRightAdjoint f).rightAdjoint_preservesLimits, fun h ↦ ?_⟩
  have : PreservesColimitsOfSize.{w, w} f.op := preservesColimitsOfSize_op f
  have : f.op.IsLeftAdjoint := (isLeftAdjoint_iff_of_generatesByStrictEpi hP f.op).2 inferInstance
  let adj := Adjunction.ofIsLeftAdjoint f.op
  exact ⟨_, ⟨adj.unop⟩⟩

/-- I.8.12.7: a functor `C → Set` is representable if and only if it commutes with small limits.
Here `C` is as in `isRightAdjoint_iff_preservesLimits`. -/
theorem isCorepresentable_iff_preservesLimits (F : C ⥤ Type w) :
    F.IsCorepresentable ↔ PreservesLimitsOfSize.{w, w} F := by
  refine ⟨fun h ↦ preservesLimits_of_natIso F.coreprW, fun h ↦ ?_⟩
  have := (isRightAdjoint_iff_preservesLimits hP F).2 h
  have e : F ⋙ coyoneda.obj (op PUnit) ≅ F :=
    Functor.isoWhiskerLeft F Coyoneda.punitIso ≪≫ F.rightUnitor
  exact (((Adjunction.ofIsRightAdjoint F).corepresentableBy PUnit).ofIso e).isCorepresentable

end SGA.SGA4.ExposeI
