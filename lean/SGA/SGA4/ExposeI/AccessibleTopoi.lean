/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeI.AccessibleFunctors
import SGA.Foundations.Topos.LocallyPresentable
import Mathlib.CategoryTheory.Presentable.LocallyPresentable

/-!
# SGA 4 I 9.11.3 for topoi, through mathlib's presentable objects

SGA's accessibility (9.2, 9.3) uses ordered sets large compared to a cardinal `π`; mathlib's uses
`κ`-filtered categories for a regular cardinal `κ`. An ordered set large compared to `π` is
`κ`-filtered for `κ ≤ π` (`IsLargeComparedTo.isCardinalFiltered`), so mathlib's `κ`-accessible
functors and `κ`-presentable objects are `π`-accessible in SGA's sense for `π ≥ κ`
(`isAccessibleFor_of_isCardinalAccessible`, `isAccessibleObject_of_isCardinalPresentable`).

* 9.11.3, for the topos of sheaves of sets on a small site: every object is accessible
  (`exists_isAccessibleObject_sheaf`), since that topos is locally presentable
  (`exists_isCardinalLocallyPresentable_sheaf`).
-/

open CategoryTheory Limits Cardinal

universe w u u'

namespace SGA.SGA4.ExposeI

/-- An ordered set large compared to `π` is `κ`-filtered in mathlib's sense for every regular
`κ ≤ π`. -/
lemma IsLargeComparedTo.isCardinalFiltered {I : Type w} [PartialOrder I] {π κ : Cardinal.{w}}
    [Fact κ.IsRegular] (h : IsLargeComparedTo I π) (hκ : κ ≤ π) : IsCardinalFiltered I κ where
  nonempty_cocone {A} _ F hA := by
    have hA' : HasCardinalLT A κ :=
      hA.of_injective (fun a : A ↦ Arrow.mk (𝟙 a)) fun a b hab ↦ by
        simpa using congrArg Comma.left hab
    have hs : #(Set.range F.obj) ≤ π := by
      refine Cardinal.mk_range_le.trans ?_
      exact ((hasCardinalLT_iff_cardinal_mk_lt A κ).mp hA').le.trans hκ
    obtain ⟨m, hm⟩ := h.2 _ hs
    exact ⟨⟨m, { app a := homOfLE (hm ⟨a, rfl⟩), naturality _ _ _ := Subsingleton.elim _ _ }⟩⟩

/-- A functor that is `κ`-accessible in mathlib's sense (`κ` regular) is `π`-accessible in SGA's
sense for every `π ≥ κ`, if its source satisfies `L_π`. -/
theorem isAccessibleFor_of_isCardinalAccessible {E : Type u} [Category.{w} E]
    {D : Type u'} [Category.{w} D] (f : E ⥤ D) {π κ : Cardinal.{w}} [Fact κ.IsRegular]
    [f.IsCardinalAccessible κ] (hE : SatisfiesL E π) (hκ : κ ≤ π) : IsAccessibleFor f π :=
  ⟨hE, fun I _ hI ↦ by
    have := hI.isCardinalFiltered hκ
    exact f.preservesColimitsOfShape_of_isCardinalAccessible κ I⟩

/-- A `κ`-presentable object (mathlib) is `π`-accessible in SGA's sense for every `π ≥ κ`. -/
theorem isAccessibleObject_of_isCardinalPresentable {E : Type u} [Category.{w} E] (X : E)
    {π κ : Cardinal.{w}} [Fact κ.IsRegular] [IsCardinalPresentable X κ] (hE : SatisfiesL E π)
    (hκ : κ ≤ π) : IsAccessibleObject X π :=
  isAccessibleFor_of_isCardinalAccessible _ hE hκ

/-- **I.9.11.3** for the topos of sheaves of sets on a small site: every object is accessible. -/
theorem exists_isAccessibleObject_sheaf {C : Type w} [SmallCategory C] (J : GrothendieckTopology C)
    (X : Sheaf J (Type w)) : ∃ π : Cardinal.{w}, IsAccessibleObject X π := by
  obtain ⟨κ₀, h⟩ := exists_isCardinalLocallyPresentable_sheaf J
  let κ : Cardinal.{w} := Order.succ (max κ₀ ℵ₀)
  have : Fact κ.IsRegular := ⟨Cardinal.isRegular_succ (le_max_right _ _)⟩
  have := h κ ((le_max_left _ _).trans (Order.le_succ _))
  have : IsLocallyPresentable.{w} (Sheaf J (Type w)) := ⟨κ, inferInstance, this⟩
  obtain ⟨κ', _, hX⟩ := Functor.IsAccessible.exists_cardinal (coyoneda.obj (Opposite.op X))
  exact ⟨κ', isAccessibleObject_of_isCardinalPresentable (κ := κ') X (fun _ _ _ ↦ inferInstance)
    le_rfl⟩

end SGA.SGA4.ExposeI
