/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Presentable.OrthogonalReflection
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type
import SGA.Foundations.Topos.Basic

/-!
# A topos is locally presentable

The sheaves of sets on a small site `C` are the presheaves that are orthogonal to the inclusions of
the covering sieves. There is only a small set of these inclusions. So mathlib's theorem on
orthogonal subcategories says that the category of sheaves is locally presentable.

* `exists_isCardinalLocallyPresentable_sheaf`: the sheaves on a small site.
* `IsGrothendieckTopos.exists_isCardinalLocallyPresentable`: any topos.
-/

universe w v u

open CategoryTheory Limits Opposite

namespace CategoryTheory

section

variable {C : Type w} [SmallCategory C] (J : GrothendieckTopology C)

/-- The inclusions of the covering sieves, as maps of presheaves. -/
inductive coveringSieveInclusions : MorphismProperty (Cᵒᵖ ⥤ Type w)
  | mk (X : C) (S : J X) :
    coveringSieveInclusions (S.1.functorInclusion : S.1.functor ⟶ yoneda.obj X)

instance : MorphismProperty.IsSmall.{w} (coveringSieveInclusions J) := by
  have : coveringSieveInclusions J = MorphismProperty.ofHoms
      (fun i : Σ X, J X => (i.2.1.functorInclusion : i.2.1.functor ⟶ yoneda.obj i.1)) := by
    ext F G f
    constructor
    · rintro ⟨X, S⟩
      exact MorphismProperty.ofHoms.mk (f := fun i : Σ X, J X =>
        (i.2.1.functorInclusion : i.2.1.functor ⟶ yoneda.obj i.1)) ⟨X, S⟩
    · rintro ⟨⟨X, S⟩⟩
      exact .mk X S
  rw [this]
  infer_instance

/-- The sheaves are the presheaves that are orthogonal to the inclusions of the covering sieves. -/
theorem isLocal_coveringSieveInclusions_iff (F : Cᵒᵖ ⥤ Type w) :
    (coveringSieveInclusions J).isLocal F ↔ Presheaf.IsSheaf J F := by
  rw [isSheaf_iff_isSheaf_of_type]
  constructor
  · intro h X S hS
    rw [Presieve.isSheafFor_iff_yonedaSheafCondition]
    intro f
    obtain ⟨g, hg, hu⟩ := (h _ (.mk X ⟨S, hS⟩)).existsUnique f
    exact ⟨g, hg, hu⟩
  · rintro h _ _ _ ⟨X, S⟩
    have h' := (Presieve.isSheafFor_iff_yonedaSheafCondition).1 (h S.1 S.2)
    exact Function.bijective_iff_existsUnique _ |>.2 fun f => h' f

/-- The category of sheaves of sets on a small site is locally presentable, for all large enough
regular cardinals. -/
theorem exists_isCardinalLocallyPresentable_sheaf : ∃ κ₀ : Cardinal.{w},
    ∀ (κ : Cardinal.{w}) [Fact κ.IsRegular], κ₀ ≤ κ →
      IsCardinalLocallyPresentable (Sheaf J (Type w)) κ := by
  -- the sources and targets of the inclusions
  let O : ObjectProperty (Cᵒᵖ ⥤ Type w) := ObjectProperty.ofObj
    (Sum.elim (fun i : Σ X, J X => i.2.1.functor) fun X : C => yoneda.obj X)
  obtain ⟨κ₁, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} (Cᵒᵖ ⥤ Type w)
  obtain ⟨κ₂, _, h₂⟩ := O.le_isCardinalPresentable
  refine ⟨max κ₁ κ₂, fun κ _ hκ => ?_⟩
  have : IsCardinalLocallyPresentable (Cᵒᵖ ⥤ Type w) κ :=
    IsCardinalLocallyPresentable.of_le _ ((le_max_left _ _).trans hκ)
  have hO (X : Cᵒᵖ ⥤ Type w) (hX : O X) : IsCardinalPresentable X κ :=
    have := (isCardinalPresentable_iff _ _).1 (h₂ X hX)
    isCardinalPresentable_of_le X ((le_max_right _ _).trans hκ)
  have hloc := MorphismProperty.isLocallyPresentable_isLocal (coveringSieveInclusions J) κ (by
    rintro _ _ _ ⟨X, S⟩
    exact ⟨hO _ (ObjectProperty.ofObj_apply (Sum.elim (fun i : Σ X, J X => i.2.1.functor)
      fun X : C => yoneda.obj X) (Sum.inl ⟨X, S⟩)), hO _ (ObjectProperty.ofObj_apply (Sum.elim
      (fun i : Σ X, J X => i.2.1.functor) fun X : C => yoneda.obj X) (Sum.inr X))⟩)
  have e : (coveringSieveInclusions J).isLocal = Presheaf.IsSheaf J :=
    funext fun F => propext (isLocal_coveringSieveInclusions_iff J F)
  rw [e] at hloc
  exact hloc

end

/-- A topos is locally presentable, for all large enough regular cardinals. -/
theorem IsGrothendieckTopos.exists_isCardinalLocallyPresentable {E : Type u} [Category.{w} E]
    (hE : IsGrothendieckTopos.{w} E) : ∃ κ₀ : Cardinal.{w},
      ∀ (κ : Cardinal.{w}) [Fact κ.IsRegular], κ₀ ≤ κ → IsCardinalLocallyPresentable E κ := by
  obtain ⟨C, _, J, ⟨e⟩⟩ := hE
  obtain ⟨κ₀, h⟩ := exists_isCardinalLocallyPresentable_sheaf J
  exact ⟨κ₀, fun κ _ hκ => have := h κ hκ; e.symm.isCardinalLocallyPresentable κ⟩

end CategoryTheory
