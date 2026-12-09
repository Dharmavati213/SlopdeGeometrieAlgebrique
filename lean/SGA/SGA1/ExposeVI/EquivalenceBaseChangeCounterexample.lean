/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeVI.BaseChange
import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# SGA 1, Exposé VI, the remark after 4.1: equivalences do not survive change of base

VI.4.1 says that full faithfulness is stable under change of base `E' ⟶ E`, and the remark after
it that the same statement for equivalences of categories is false, already for `𝒢 = E`
(`exists_isEquivalence_not_isEquivalence_changeOfBaseMap`). VI.4.2 gives the right notion: an
equivalence over `E` (`BasedEquivalences`).
-/

namespace SGA.SGA1.ExposeVI

open CategoryTheory

/-- **VI.4.1**, the remark after it: the analogue of 4.1 for equivalences is false, already for
`Y = E`. With `E` the codiscrete category on two objects `0, 1`, the inclusion of the object `0`
(as a category over `E`) into `E` is an equivalence of categories, but its change of base along
the inclusion of `1` goes from the empty category to a point. -/
theorem exists_isEquivalence_not_isEquivalence_changeOfBaseMap :
    ∃ (E : Type) (_ : Category.{0} E) (X Y : BasedCategory.{0, 0} E) (F : BasedFunctor X Y)
      (D : Type) (_ : Category.{0} D) (L : D ⥤ E),
      F.toFunctor.IsEquivalence ∧ ¬ (changeOfBaseMap F L).toFunctor.IsEquivalence := by
  let E := Codiscrete Bool
  let X : BasedCategory.{0, 0} E :=
    { obj := Codiscrete Unit, p := Codiscrete.functorOfFun fun _ ↦ false }
  let Y : BasedCategory.{0, 0} E := { obj := E, p := 𝟭 E }
  let F : BasedFunctor X Y :=
    { toFunctor := Codiscrete.functorOfFun fun _ ↦ false
      w := rfl }
  let L : Codiscrete Unit ⥤ E := Codiscrete.functorOfFun fun _ ↦ true
  refine ⟨E, inferInstance, X, Y, F, Codiscrete Unit, inferInstance, L, ?_, ?_⟩
  · have : F.toFunctor.Full := ⟨fun _ ↦ ⟨(), rfl⟩⟩
    have : F.toFunctor.Faithful := ⟨fun _ ↦ rfl⟩
    have : F.toFunctor.EssSurj := ⟨fun y ↦ ⟨⟨()⟩, ⟨Codiscrete.iso _ _⟩⟩⟩
    exact { }
  · intro h
    -- the target has an object, the source has none
    let y : BaseChange Y.p L := ⟨(⟨true⟩, ⟨()⟩), rfl⟩
    have := h.essSurj
    obtain ⟨x, -⟩ := Functor.EssSurj.mem_essImage (F := (changeOfBaseMap F L).toFunctor) y
    exact Bool.false_ne_true (congrArg Codiscrete.as x.property)

end SGA.SGA1.ExposeVI
