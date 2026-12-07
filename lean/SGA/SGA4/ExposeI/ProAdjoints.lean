/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Ind.ProAccessible

/-!
# SGA 4 I 8.10, 8.11.5, 8.13: pro-representable functors and pro-adjoints

`Pro C` is `(Ind Cᵒᵖ)ᵒᵖ` (8.10.3). "Pro-representable" is `Functor.IsProRepresentable`, and "`f`
admits a pro-adjoint" is `Functor.HasProAdjoint f`.

SGA states 8.13.2–8.13.4 with its own theory of accessible categories (I §9). Here the hypothesis is
mathlib's "locally presentable" or "accessible". Every topos is locally presentable
(`IsGrothendieckTopos.exists_isCardinalLocallyPresentable`), and this is what IV 9.5–9.6 need.
-/

universe w v u u'

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeI

variable {C : Type u} [Category.{v} C]

/-- I.8.10.10, 8.10.14: a functor `F : C → Set` is pro-representable if and only if it is
ind-representable as a presheaf on `Cᵒᵖ`. -/
theorem isProRepresentable_iff_isIndObject (F : C ⥤ Type v) :
    F.IsProRepresentable ↔ IsIndObject (C := Cᵒᵖ) (unopUnop C ⋙ F) :=
  Functor.isProRepresentable_iff_isIndObject

/-- I.8.10.14: a functor `F : C → Set` is pro-representable if and only if the category of pairs
`(X, u)`, `u ∈ F(X)`, is cofiltered and has a small initial part. (The category is written as a
comma category of `Cᵒᵖ`.) -/
theorem isProRepresentable_iff_isFiltered (F : C ⥤ Type v) : F.IsProRepresentable ↔
    IsFiltered (CostructuredArrow (yoneda (C := Cᵒᵖ)) (unopUnop C ⋙ F)) ∧
      FinallySmall.{v} (CostructuredArrow (yoneda (C := Cᵒᵖ)) (unopUnop C ⋙ F)) :=
  Functor.isProRepresentable_iff_isIndObject.trans (Limits.isIndObject_iff _)

section

variable {D : Type u'} [Category.{v} D] (f : C ⥤ D)

/-- I.8.11.5: `f` admits a pro-adjoint if and only if `f°` admits an ind-adjoint. -/
theorem hasProAdjoint_iff_op : f.HasProAdjoint ↔ f.op.HasIndAdjoint :=
  f.hasProAdjoint_iff_op

/-- I.8.11.5: `f` admits a pro-adjoint if and only if `Pro(f) = Ind(f°)°` has a left adjoint. -/
theorem hasProAdjoint_iff_isRightAdjoint :
    f.HasProAdjoint ↔ (Ind.map f.op).op.IsRightAdjoint := by
  rw [f.hasProAdjoint_iff_op, ← Ind.map_isLeftAdjoint_iff]
  constructor
  · intro _
    infer_instance
  · intro h
    exact ((Adjunction.ofIsRightAdjoint (Ind.map f.op).op).unop).isLeftAdjoint

/-- I.8.11.5: a functor that admits a pro-adjoint is left exact. -/
theorem HasProAdjoint.preservesFiniteLimits {f : C ⥤ D} (h : f.HasProAdjoint) :
    PreservesFiniteLimits f :=
  Functor.HasProAdjoint.preservesFiniteLimits h

/-- I.8.11.5: for `C` essentially small with finite limits, `f` admits a pro-adjoint if and only if
it is left exact. -/
theorem hasProAdjoint_iff_preservesFiniteLimits [EssentiallySmall.{v} C] [HasFiniteLimits C] :
    f.HasProAdjoint ↔ PreservesFiniteLimits f := by
  refine ⟨fun h ↦ Functor.HasProAdjoint.preservesFiniteLimits h, fun _ Y ↦ ?_⟩
  have := comp_preservesFiniteLimits f (coyoneda.obj (op Y))
  exact Functor.isProRepresentable_of_preservesFiniteLimits _

end

/-- I.8.13.2 a): if every object of `C` is accessible (mathlib: presentable), a pro-representable
functor is accessible and left exact. -/
theorem IsProRepresentable.isAccessible_and_leftExact [∀ X : C, IsPresentable.{v} X]
    {F : C ⥤ Type v}
    (h : F.IsProRepresentable) : F.IsAccessible.{v} ∧ PreservesFiniteLimits F :=
  ⟨h.isAccessible, h.preservesFiniteLimits⟩

/-- I.8.13.2 b): on a `κ`-accessible category with finite limits, a left exact `κ`-accessible
functor is pro-representable. SGA asks for a "cardinal filtration" (9.12) instead of a set of
`κ`-presentable objects whose `κ`-filtered colimits are all objects. -/
theorem isProRepresentable_of_isCardinalAccessible [HasFiniteLimits C] (κ : Cardinal.{v})
    [Fact κ.IsRegular] [HasCardinalFilteredGenerator C κ] (F : C ⥤ Type v) [PreservesFiniteLimits F]
    [F.IsCardinalAccessible κ] : F.IsProRepresentable :=
  Functor.isProRepresentable_of_isCardinalAccessible κ F

/-- I.8.13.3: on a locally presentable category, a functor to sets is pro-representable if and only
if it is left exact and accessible. (SGA's conditions a)–e) are replaced by "locally `κ`-presentable
for all large `κ`".) -/
theorem isProRepresentable_iff_leftExact_accessible
    (hC : ∃ κ₀ : Cardinal.{v}, ∀ (κ : Cardinal.{v}) [Fact κ.IsRegular], κ₀ ≤ κ →
      IsCardinalLocallyPresentable C κ) [HasFiniteLimits C] (F : C ⥤ Type v) :
    F.IsProRepresentable ↔ PreservesFiniteLimits F ∧ F.IsAccessible.{v} :=
  Functor.isProRepresentable_iff_of_isLocallyPresentable hC F

/-- I.8.13.4: a functor between locally presentable categories admits a pro-adjoint if and only if
it is left exact and accessible. -/
theorem hasProAdjoint_iff_leftExact_accessible {D : Type u'} [Category.{v} D] {f : C ⥤ D}
    (hC : ∃ κ₀ : Cardinal.{v}, ∀ (κ : Cardinal.{v}) [Fact κ.IsRegular], κ₀ ≤ κ →
      IsCardinalLocallyPresentable C κ)
    (hD : ∃ κ₀ : Cardinal.{v}, ∀ (κ : Cardinal.{v}) [Fact κ.IsRegular], κ₀ ≤ κ →
      IsCardinalLocallyPresentable D κ) [HasFiniteLimits C] [HasFiniteLimits D] :
    f.HasProAdjoint ↔ PreservesFiniteLimits f ∧ f.IsAccessible.{v} :=
  Functor.hasProAdjoint_iff hC hD

end SGA.SGA4.ExposeI
