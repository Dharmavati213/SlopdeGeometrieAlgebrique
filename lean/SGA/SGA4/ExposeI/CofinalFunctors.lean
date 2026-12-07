/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.ConnectedComponents
import Mathlib.CategoryTheory.Filtered.FinallySmall
import Mathlib.CategoryTheory.Limits.Final.Type
import Mathlib.SetTheory.Ordinal.Family
import SGA.SGA4.ExposeI.IndObjects

/-!
# SGA 4, Exposé I, 8.1 and 8.2.3: cofinal functors

SGA's "cofinal" is mathlib's `Functor.Final`.

* 8.1.2: the definition of SGA agrees with mathlib's (`final_iff_bijective_sections`).
* 8.1.2.2: the composite of two cofinal functors is cofinal.
* 8.1.3: the tests F 1) and F 2) (`final_iff_of_isFiltered`, `final_iff_of_fullyFaithful`).
* 8.2.3: change of index category for ind-objects. SGA says: if `u : I' → I` is cofinal, then an
  ind-object indexed by `I` is essentially small if and only if the one indexed by `I'` is. Only
  "if" is true (`finallySmall_of_final`, `exists_final_not_finallySmall`).
* 8.2.4.6: an ind-object indexed by an essentially small category is isomorphic to one indexed by a
  small category (`isIndObject_of_finallySmall`).
-/

universe w v v' u u'

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeI

section Cofinal

variable {I : Type u} [Category.{v} I] {I' : Type u'} [Category.{v'} I'] (φ : I ⥤ I')

/-- The presheaf `i' ↦ colim_i Hom(i', φ(i))` on `I'`. -/
def componentsPresheaf : I'ᵒᵖ ⥤ Type (max u v') where
  obj i' := ConnectedComponents (StructuredArrow i'.unop φ)
  map f := ↾(StructuredArrow.map f.unop).mapConnectedComponents
  map_id i' := by
    ext x
    obtain ⟨a, rfl⟩ := Quotient.exists_rep x
    exact congrArg (Quotient.mk _) (StructuredArrow.map_id (f := a))
  map_comp f g := by
    ext x
    obtain ⟨a, rfl⟩ := Quotient.exists_rep x
    exact congrArg (Quotient.mk _) (StructuredArrow.map_comp (h := a))

/-- I.8.1.2: a functor `φ : I → I'` is cofinal if and only if, for every presheaf of sets `v` on
`I'`, the map from the limit of `v` to the limit of `v ∘ φ` is bijective. (The limits are sets of
compatible families. The sets `v(i')` are in a universe for which `I` is small and `I'` has small
sets of arrows. This implies the same for larger universes, since a cofinal functor has this
property in every universe.) -/
theorem final_iff_bijective_sections : φ.Final ↔
    ∀ v : I'ᵒᵖ ⥤ Type (max u v'), Function.Bijective (φ.op.sectionsPrecomp (P := v)) := by
  refine ⟨fun _ v => φ.op.bijective_sectionsPrecomp v, fun h => ⟨fun d => ?_⟩⟩
  let t : (φ.op ⋙ componentsPresheaf φ).sections :=
    ⟨fun i => Quotient.mk _ (StructuredArrow.mk (𝟙 (φ.obj i.unop))), fun {i j} f => by
      refine Quotient.sound (Relation.ReflTransGen.single (Or.inr ⟨?_⟩))
      exact StructuredArrow.homMk f.unop ((Category.id_comp _).trans (Category.comp_id _).symm)⟩
  obtain ⟨s, hs⟩ := (h (componentsPresheaf φ)).2 t
  have key (d : I') (a : StructuredArrow d φ) :
      (Quotient.mk _ a : ConnectedComponents (StructuredArrow d φ)) = s.1 (op d) := by
    have h₁ := s.2 a.hom.op
    have h₂ : s.1 (op (φ.obj a.right)) = Quotient.mk _ (StructuredArrow.mk (𝟙 _)) :=
      congrFun (congrArg Subtype.val hs) (op a.right)
    rw [← h₁, h₂]
    refine congrArg (Quotient.mk _) ?_
    refine (StructuredArrow.eq_mk a).trans ?_
    exact congrArg StructuredArrow.mk (Category.comp_id a.hom).symm
  have hne : Nonempty (StructuredArrow d φ) := by
    obtain ⟨a, -⟩ := Quotient.exists_rep (s.1 (op d))
    exact ⟨a⟩
  exact zigzag_isConnected fun a b => Quotient.exact ((key d a).trans (key d b).symm)

/-- I.8.1.2.2: the composite of two cofinal functors is cofinal. -/
theorem final_comp {I'' : Type*} [Category* I''] (ψ : I' ⥤ I'') [φ.Final] [ψ.Final] :
    (φ ⋙ ψ).Final := inferInstance

/-- I.8.1.3 a): a cofinal functor satisfies F 1): every object `i'` of `I'` has an arrow to some
`φ(i)`. -/
theorem exists_hom_of_final [φ.Final] (i' : I') : ∃ i, Nonempty (i' ⟶ φ.obj i) :=
  ⟨Functor.Final.lift φ i', ⟨Functor.Final.homToLift φ i'⟩⟩

/-- I.8.1.3 b): suppose that `I` is filtered. Then `φ` is cofinal if and only if it satisfies F 1)
and F 2). -/
theorem final_iff_of_isFiltered [IsFiltered I] : φ.Final ↔
    (∀ i', ∃ i, Nonempty (i' ⟶ φ.obj i)) ∧
      ∀ {i' : I'} {i : I} (f g : i' ⟶ φ.obj i), ∃ (j : I) (h : i ⟶ j),
        f ≫ φ.map h = g ≫ φ.map h :=
  Functor.final_iff_of_isFiltered φ

/-- I.8.1.3 b), last sentence: if `I` is filtered and `φ` is cofinal, then `I'` is filtered. -/
theorem isFiltered_of_final [IsFiltered I] [φ.Final] : IsFiltered I' :=
  IsFiltered.of_final φ

/-- I.8.1.3 c): suppose that `I'` is filtered and that `φ` is fully faithful. Then `φ` is cofinal
if and only if it satisfies F 1). -/
theorem final_iff_of_fullyFaithful [IsFiltered I'] [φ.Full] [φ.Faithful] : φ.Final ↔
    ∀ i', ∃ i, Nonempty (i' ⟶ φ.obj i) :=
  ⟨fun _ => exists_hom_of_final φ, fun h =>
    Functor.final_of_exists_of_isFiltered_of_fullyFaithful φ h⟩

/-- I.8.1.3 c), last sentence: then `I` is filtered. -/
theorem isFiltered_of_fullyFaithful [IsFiltered I'] [φ.Full] [φ.Faithful]
    (h : ∀ i', ∃ i, Nonempty (i' ⟶ φ.obj i)) : IsFiltered I :=
  IsFiltered.of_exists_of_isFiltered_of_fullyFaithful φ h

end Cofinal

section ChangeOfIndex

variable {I : Type u} [Category.{v} I] {I' : Type u'} [Category.{v'} I'] (φ : I' ⥤ I)

/-- I.8.2.3, the part which is true: if `φ : I' → I` is cofinal and `I'` has a small cofinal part,
then so has `I`. -/
theorem finallySmall_of_final [φ.Final] [FinallySmall.{w} I'] : FinallySmall.{w} I :=
  FinallySmall.mk' (fromFinalModel.{w} I' ⋙ φ)

/-- The ordinals of a universe do not have a small cofinal part. -/
theorem not_finallySmall_ordinal : ¬ FinallySmall.{w} Ordinal.{w} := by
  intro h
  let F := fromFinalModel.{w} Ordinal.{w}
  have hb : BddAbove (Set.range F.obj) := Ordinal.bddAbove_of_small
  obtain ⟨b, hb⟩ := hb
  obtain ⟨i, ⟨f⟩⟩ := exists_hom_of_final F (Order.succ b)
  have h₁ : Order.succ b ≤ F.obj i := leOfHom f
  have h₂ : F.obj i ≤ b := hb ⟨i, rfl⟩
  exact absurd (h₁.trans h₂) (Order.lt_succ b).not_ge

/-- I.8.2.3, the other part is false: a cofinal functor between filtered categories, such that the
target is small and the source has no small cofinal part. It is the functor from the ordinals of the
universe to a point. -/
theorem exists_final_not_finallySmall : ∃ φ : Ordinal.{w} ⥤ Discrete PUnit.{w + 1},
    IsFiltered Ordinal.{w} ∧ φ.Final ∧ ¬ FinallySmall.{w} Ordinal.{w} := by
  refine ⟨(Functor.const _).obj (Discrete.mk PUnit.unit), inferInstance, ?_,
    not_finallySmall_ordinal⟩
  rw [final_iff_of_isFiltered]
  exact ⟨fun _ => ⟨0, ⟨eqToHom (Subsingleton.elim _ _)⟩⟩,
    fun {_ i} f g => ⟨i, 𝟙 i, Subsingleton.elim _ _⟩⟩

variable {C : Type u} [Category.{v} C]

/-- I.8.2.3: if `φ : I' → I` is cofinal, then an ind-object indexed by `I` and the one indexed by
`I'` which comes from it ind-represent the same presheaf. -/
theorem nonempty_isColimit_whisker {I : Type*} [Category* I] {I' : Type*} [Category* I']
    (φ : I' ⥤ I) [φ.Final] (X : I ⥤ C) (c : Cocone (X ⋙ yoneda)) :
    Nonempty (IsColimit (c.whisker φ)) ↔ Nonempty (IsColimit c) :=
  ⟨fun ⟨h⟩ => ⟨(Functor.Final.isColimitWhiskerEquiv φ c).toFun h⟩,
    fun ⟨h⟩ => ⟨(Functor.Final.isColimitWhiskerEquiv φ c).invFun h⟩⟩

/-- I.8.2.2, 8.2.4.6: a presheaf that is ind-represented by an essentially small ind-object (the
index category is filtered, with small sets of arrows and a small cofinal part) is ind-represented
by an ind-object indexed by a small filtered category. -/
theorem isIndObject_of_finallySmall {I : Type u'} [Category.{v'} I] [IsFiltered I]
    [LocallySmall.{v} I] [FinallySmall.{v} I] (X : I ⥤ C) {c : Cocone (X ⋙ yoneda)}
    (hc : IsColimit c) : IsIndObject c.pt :=
  ⟨⟨IndObjectPresentation.ofCocone (F := FinallySmall.fromFilteredFinalModel.{v} I ⋙ X)
    (c.whisker (FinallySmall.fromFilteredFinalModel.{v} I))
    ((Functor.Final.isColimitWhiskerEquiv (FinallySmall.fromFilteredFinalModel.{v} I)
      c).invFun hc)⟩⟩

end ChangeOfIndex

end SGA.SGA4.ExposeI
