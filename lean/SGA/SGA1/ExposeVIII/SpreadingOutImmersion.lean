/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.Immersion
import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.QuasiFinite
import SGA.SGA1.ExposeVIII.SpreadingOutProperties

/-!
# SGA 1, VIII.6.5: the cases "immersion" and "quasi-finite"

VIII.6.5 says: `X` is finite (resp. quasi-affine, resp. …) over a neighbourhood of `y` if and only if
`X ×_Y Spec 𝒪_{Y,y}` is finite (resp. quasi-affine, resp. …) over `Spec 𝒪_{Y,y}`. Here are the cases
"immersion" and "quasi-finite". Other cases are in `SpreadingOutProperties` and
`SpreadingOutRadicial`.

As there, we ask that `f` is of finite presentation and quasi-separated. This follows from SGA's
hypotheses (`Y` locally noetherian, `X` of finite type).
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SGA.SGA1.ExposeVIII

/-- Let `P` be a property of morphisms which is stable under base change. Suppose that for every
limit of schemes, and every morphism of finite type over a stage whose base change to the limit has
`P`, the base change to some other stage has `P`. Here this is asked for morphisms to the
stage itself, seen as objects over it. Then `P` descends to a finite stage
(`Scheme.LimitDescendsStatement`). -/
theorem limitDescends_of_over {P : MorphismProperty Scheme.{u}} [P.RespectsIso]
    (hP : ∀ ⦃I : Type u⦄ [Category.{u} I] [IsCofiltered I] (E : I ⥤ Scheme.{u})
      [∀ {i j} (f : i ⟶ j), IsAffineHom (E.map f)] [∀ i, CompactSpace (E.obj i)]
      [∀ i, QuasiSeparatedSpace (E.obj i)] (c : Cone E) (_ : IsLimit c) ⦃j : I⦄
      (Xj Yj : Over (E.obj j)) (f : Xj ⟶ Yj) [LocallyOfFinitePresentation f.left]
      [CompactSpace Xj.left] [QuasiSeparatedSpace Xj.left] [CompactSpace Yj.left]
      [QuasiSeparatedSpace Yj.left], P ((Over.pullback (c.π.app j)).map f).left →
        ∃ (k : I) (g : k ⟶ j), P ((Over.pullback (E.map g)).map f).left) :
    Scheme.LimitDescendsStatement.{u} P := by
  intro I _ _ E _ _ _ c hc j X Xj qj _ _ _ e q h hq
  let X₀ : Over (E.obj j) := Over.mk qj
  let Y₀ : Over (E.obj j) := Over.mk (𝟙 _)
  let f₀ : X₀ ⟶ Y₀ := Over.homMk qj (Category.comp_id _)
  have key {T : Scheme.{u}} (t : T ⟶ E.obj j) :
      P ((Over.pullback t).map f₀).left ↔ P (pullback.snd qj t) := by
    have hw : ((Over.pullback t).map f₀).left ≫ pullback.snd (𝟙 (E.obj j)) t =
        pullback.snd qj t := Over.w ((Over.pullback t).map f₀)
    rw [← hw]
    exact (P.cancel_right_of_respectsIso _ _).symm
  have : CompactSpace X₀.left :=
    have : CompactSpace (E.obj j) := inferInstance
    QuasiCompact.compactSpace_of_compactSpace qj
  have : QuasiSeparatedSpace X₀.left := quasiSeparatedSpace_of_quasiSeparated qj
  have : CompactSpace Y₀.left := inferInstanceAs (CompactSpace (E.obj j))
  have : QuasiSeparatedSpace Y₀.left := inferInstanceAs (QuasiSeparatedSpace (E.obj j))
  have : LocallyOfFinitePresentation f₀.left := ‹LocallyOfFinitePresentation qj›
  obtain ⟨k, g, hk⟩ := hP E c hc X₀ Y₀ f₀ ((key _).mpr (by
    have he : h.isoPullback.hom ≫ pullback.snd qj (c.π.app j) = q := h.isoPullback_hom_snd
    rw [← he] at hq
    exact (P.cancel_left_of_respectsIso _ _).mp hq))
  exact ⟨k, g, (key _).mp hk⟩

/-- Immersions descend to a finite stage along limits of schemes. -/
theorem limitDescends_isImmersion : Scheme.LimitDescendsStatement.{u} @IsImmersion := by
  have : MorphismProperty.RespectsIso @IsImmersion :=
    MorphismProperty.RespectsIso.mk @IsImmersion
      (fun _ f hf ↦ by have : IsImmersion f := hf; infer_instance)
      (fun _ f hf ↦ by have : IsImmersion f := hf; infer_instance)
  refine limitDescends_of_over fun I _ _ E _ _ _ c hc j Xj Yj f _ _ _ _ _ hf ↦ ?_
  have : IsImmersion ((Over.pullback (c.π.app j)).map f).left := hf
  exact exists_isImmersion_baseChange_of_isLimit E c hc j Xj Yj f

/-- Quasi-finite morphisms descend to a finite stage along limits of schemes. -/
theorem limitDescends_locallyQuasiFinite :
    Scheme.LimitDescendsStatement.{u} @LocallyQuasiFinite := by
  have : MorphismProperty.IsStableUnderBaseChange @LocallyQuasiFinite := inferInstance
  have : MorphismProperty.RespectsIso @LocallyQuasiFinite :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  refine limitDescends_of_over fun I _ _ E _ _ _ c hc j Xj Yj f _ _ _ _ _ hf ↦ ?_
  have : LocallyQuasiFinite ((Over.pullback (c.π.app j)).map f).left := hf
  have hsq : IsPullback (pullback.fst Xj.hom (c.π.app j)) ((Over.pullback (c.π.app j)).map f).left
      f.left (pullback.fst Yj.hom (c.π.app j)) := by
    refine IsPullback.of_bot (v₂₁ := pullback.snd Yj.hom (c.π.app j)) (v₂₂ := Yj.hom) ?_ ?_
      (IsPullback.of_hasPullback _ _)
    · have hw : ((Over.pullback (c.π.app j)).map f).left ≫ pullback.snd Yj.hom (c.π.app j) =
          pullback.snd Xj.hom (c.π.app j) := Over.w ((Over.pullback (c.π.app j)).map f)
      rw [hw, Over.w f]
      exact IsPullback.of_hasPullback _ _
    · exact (pullback.lift_fst _ _ _).symm
  have : LocallyOfFiniteType ((Over.pullback (c.π.app j)).map f).left :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) hsq inferInstance
  have hqc : QuasiCompact f.left := inferInstance
  have : QuasiCompact ((Over.pullback (c.π.app j)).map f).left :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) hsq hqc
  obtain ⟨k, g, -, hk⟩ :=
    exists_quasiFinite_baseChange_of_quasiFinite_limitBaseChange E c hc j Xj Yj f
  exact ⟨k, g, hk⟩

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFinitePresentation f] [QuasiCompact f]
  [QuasiSeparated f] (y : Y)

/-- VIII.6.5 for "immersion". -/
theorem exists_isImmersion_morphismRestrict_iff :
    (∃ U : Y.Opens, y ∈ U ∧ IsImmersion (f ∣_ U)) ↔
      IsImmersion (pullback.snd f (Y.fromSpecStalk y)) :=
  exists_morphismRestrict_iff_of_limitDescends limitDescends_isImmersion f y

/-- VIII.6.5 for "quasi-finite". Quasi-finite morphisms are the morphisms of finite type which are
locally quasi-finite. -/
theorem exists_locallyQuasiFinite_morphismRestrict_iff :
    (∃ U : Y.Opens, y ∈ U ∧ LocallyQuasiFinite (f ∣_ U)) ↔
      LocallyQuasiFinite (pullback.snd f (Y.fromSpecStalk y)) :=
  exists_morphismRestrict_iff_of_limitDescends limitDescends_locallyQuasiFinite f y

end SGA.SGA1.ExposeVIII
