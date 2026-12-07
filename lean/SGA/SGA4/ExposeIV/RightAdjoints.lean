/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Adjunction.Restrict
import SGA.SGA4.ExposeII.Sheaves
import SGA.SGA4.ExposeIV.Topoi
import SGA.Foundations.Topos.LeftExactLocalization

/-!
# SGA 4, Exposé IV, 1.4–1.7: functors out of a topos

* 1.4, for sheaves of sets: a presheaf of sets on a topos that turns colimits into limits is
  representable.
* 1.5: a functor from a topos has a right adjoint if and only if it keeps small colimits.
* 1.6, (i) ⇔ (ii): the same between two topoi.
* 1.7, with "keeps small colimits": when a functor is the inverse image of a morphism of topoi.
-/

universe w v u v' u'

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeIV

/-- A functor from the presheaves of sets on a small category that keeps small colimits has a right
adjoint. Its target need not have colimits. -/
theorem isLeftAdjoint_of_preservesColimits_presheaf {C : Type w} [SmallCategory C]
    {E : Type u} [Category.{w} E] (L : (Cᵒᵖ ⥤ Type w) ⥤ E) [PreservesColimitsOfSize.{w, w} L] :
    L.IsLeftAdjoint := by
  have : (uliftYoneda.{w} : C ⥤ Cᵒᵖ ⥤ Type w).HasPointwiseLeftKanExtension
      (uliftYoneda.{w} ⋙ L) := fun P =>
    ⟨⟨⟨_, isColimitOfPreserves L (Presheaf.isColimitTautologicalCocone'.{w} P)⟩⟩⟩
  exact ⟨_, ⟨Presheaf.uliftYonedaAdjunction.{w} L (𝟙 _)⟩⟩

/-- IV.1.5 for the sheaves on a small site: a functor that keeps small colimits has a right
adjoint. -/
theorem isLeftAdjoint_of_preservesColimits_sheaf {C : Type w} [SmallCategory C]
    (J : GrothendieckTopology C) {E : Type u} [Category.{w} E] (f : Sheaf J (Type w) ⥤ E)
    [PreservesColimitsOfSize.{w, w} f] : f.IsLeftAdjoint := by
  let a := presheafToSheaf J (Type w)
  let adj := sheafificationAdjunction J (Type w)
  have : PreservesColimitsOfSize.{w, w} a := adj.leftAdjoint_preservesColimits
  have : (a ⋙ f).IsLeftAdjoint := isLeftAdjoint_of_preservesColimits_presheaf (a ⋙ f)
  let adj' := Adjunction.ofIsLeftAdjoint (a ⋙ f)
  -- the right adjoint takes its values in sheaves
  have hs (Y : E) : Presheaf.IsSheaf J ((a ⋙ f).rightAdjoint.obj Y) := by
    rw [isSheaf_iff_isSheaf_of_type]
    intro X S hS
    have h : IsIso (a.map S.functorInclusion) :=
      (ExposeII.mem_iff_isIso_sheafify_functorInclusion J X S).1 hS
    have : IsIso ((a ⋙ f).map S.functorInclusion) :=
      inferInstanceAs (IsIso (f.map (a.map S.functorInclusion)))
    exact LeftExactLocalization.isSheafFor_of_isIso adj' S ((a ⋙ f).rightAdjoint.obj_mem_essImage Y)
  let R : E ⥤ Sheaf J (Type w) := ObjectProperty.lift _ (a ⋙ f).rightAdjoint hs
  refine ⟨R, ⟨adj'.restrictFullyFaithful (fullyFaithfulSheafToPresheaf J (Type w))
    (Functor.FullyFaithful.id _) ?_ (Iso.refl _)⟩⟩
  exact (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (asIso adj.counit) f

/-- IV.1.5: a functor from a topos to a category with small sets of arrows has a right adjoint if
and only if it keeps small colimits. -/
theorem isLeftAdjoint_iff_preservesColimits {E : Type u} [Category.{v} E]
    (hE : IsGrothendieckTopos.{w} E) {E' : Type u'} [Category.{w} E'] (f : E ⥤ E') :
    f.IsLeftAdjoint ↔ PreservesColimitsOfSize.{w, w} f := by
  refine ⟨fun h => (Adjunction.ofIsLeftAdjoint f).leftAdjoint_preservesColimits, fun h => ?_⟩
  obtain ⟨C, _, J, ⟨e⟩⟩ := hE
  have : PreservesColimitsOfSize.{w, w} e.inverse := inferInstance
  have : (e.inverse ⋙ f).IsLeftAdjoint := isLeftAdjoint_of_preservesColimits_sheaf J _
  have : (e.functor ⋙ e.inverse ⋙ f).IsLeftAdjoint := inferInstance
  exact Functor.isLeftAdjoint_of_iso (F := e.functor ⋙ e.inverse ⋙ f)
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.unitIso.symm f ≪≫
      f.leftUnitor)

/-- IV.1.6, (i) ⇔ (ii): the same for a functor between two topoi. -/
theorem isLeftAdjoint_iff_preservesColimits_topos {E : Type u} [Category.{w} E]
    (hE : IsGrothendieckTopos.{w} E) {E' : Type u'} [Category.{w} E']
    (_ : IsGrothendieckTopos.{w} E') (f : E ⥤ E') :
    PreservesColimitsOfSize.{w, w} f ↔ f.IsLeftAdjoint :=
  (isLeftAdjoint_iff_preservesColimits hE f).symm

/-- IV.1.4, for sets, one direction: a presheaf `F` of sets on a topos that turns small colimits
into limits is representable. "Turns colimits into limits" is said on `F.rightOp`, the functor `F`
from `E` to the opposite of the category of sets. (SGA says that these presheaves are the sheaves
for the canonical topology.) -/
theorem isRepresentable_of_preservesColimits_rightOp {E : Type u} [Category.{w} E]
    (hE : IsGrothendieckTopos.{w} E) (F : Eᵒᵖ ⥤ Type w)
    [PreservesColimitsOfSize.{w, w} F.rightOp] : F.IsRepresentable := by
  have : F.rightOp.IsLeftAdjoint :=
    (isLeftAdjoint_iff_preservesColimits hE F.rightOp).2 inferInstance
  let adj := Adjunction.ofIsLeftAdjoint F.rightOp
  let Y : E := F.rightOp.rightAdjoint.obj (op PUnit)
  -- `F(X)` is the set of maps from the point to `F(X)`
  let e {X : E} : (X ⟶ Y) ≃ F.obj (op X) :=
    { toFun := fun t => ((adj.homEquiv X (op PUnit)).symm t).unop PUnit.unit
      invFun := fun x => adj.homEquiv X (op PUnit) (Quiver.Hom.op (↾fun _ => x))
      left_inv := fun t => by
        rw [← Equiv.eq_symm_apply]
        rfl
      right_inv := fun x => by
        change ((adj.homEquiv X (op PUnit)).symm (adj.homEquiv X (op PUnit) _)).unop _ = x
        rw [Equiv.symm_apply_apply]
        rfl }
  refine ⟨Y, ⟨⟨e, fun {X X'} f g => ?_⟩⟩⟩
  change ((adj.homEquiv X (op PUnit)).symm (f ≫ g)).unop PUnit.unit = _
  rw [adj.homEquiv_naturality_left_symm]
  rfl

/-- IV.1.7, with "keeps small colimits" in place of SGA's "sends epimorphic families to epimorphic
families": a functor between two topoi is the inverse image of a morphism of topoi if and only if it
keeps finite limits and small colimits. -/
theorem exists_morphismOfTopoi_iff {E : Type u} [Category.{w} E] (hE : IsGrothendieckTopos.{w} E)
    {E' : Type u} [Category.{w} E'] (f : E ⥤ E') :
    (∃ g : MorphismOfTopoi E' E, g.inverseImage = f) ↔
      PreservesFiniteLimits f ∧ PreservesColimitsOfSize.{w, w} f := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g.preservesFiniteLimits, g.adj.leftAdjoint_preservesColimits⟩
  · rintro ⟨h₁, h₂⟩
    have := (isLeftAdjoint_iff_preservesColimits hE f).2 h₂
    exact ⟨⟨f.rightAdjoint, f, Adjunction.ofIsLeftAdjoint f, h₁⟩, rfl⟩

end SGA.SGA4.ExposeIV
