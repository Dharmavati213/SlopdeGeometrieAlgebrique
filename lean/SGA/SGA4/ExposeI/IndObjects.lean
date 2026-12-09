/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Limits.Indization.Category
import Mathlib.CategoryTheory.Limits.Indization.IndObject
import Mathlib.CategoryTheory.Limits.Indization.LocallySmall
import Mathlib.CategoryTheory.Abelian.Indization
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Indization
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Presentable.Directed
import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
import SGA.Foundations.Pro.Representable

/-!
# SGA 4 I §8: ind-objects and pro-objects (core)

The core of SGA 4 I §8 is in mathlib: SGA's "cofinal" functors are mathlib's `Functor.Final`,
ind-objects are `Limits.IsIndObject` and the category `Ind C`; pro-objects are the repository's
`CategoryTheory.Pro` (`SGA.Foundations.Pro`, used for SGA 1 V).

* I 8.1.3, 8.1.6: cofinality criterion for filtered categories; every small filtered category
  has a cofinal directed set.
* I 8.1.8 (essentially small filtered categories), 8.3.1, 8.3.3: recognition of ind-objects.
* I 8.3.4: for `C` small with finite colimits, `Ind C` is the category of left exact presheaves.
* I 8.4, 8.5.1, 8.9.1, 8.9.5: `C → Ind C` is fully faithful and right exact; `Ind C` has
  filtered colimits and finite (or all) limits; `Ind` of an abelian category is abelian
  (Grothendieck abelian for `C` small).
* I 8.10 and the dual of 8.3.4: pro-representable functors are the left exact ones.
* I 8.12.8, special case: the special adjoint functor theorem (mathlib adds `WellPowered`).

Functoriality `Ind(f)` and the extensions of 8.4–8.9, 8.11 are in `IndFunctors`, indexed
representations (8.8) in `IndexedDiagrams`, strict ind-representability (8.12) in
`StrictIndObjects`, pro-adjoints (8.10, 8.11.5, 8.13) in `ProAdjoints`, parts of §9 in
`AccessibleFunctors`, `CardinalFiltrations` and the other `Accessible*` files. What is still open
is in `notes/topics/sga4-open-items.md`.
-/

universe w v u v' u'

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeI

variable {C : Type u} [Category.{v} C]

/-- I.8.1.3: a functor `φ : I → J` from a filtered category is cofinal (mathlib `Final`) as soon
as every object of `J` maps to some `φ(i)` and any two arrows `j ⇉ φ(i)` become equal after
composing with some `φ(i → i')`. -/
theorem final_of_isFiltered {I : Type u'} [Category.{v'} I] [IsFilteredOrEmpty I] (φ : I ⥤ C)
    (h₁ : ∀ j : C, ∃ i, Nonempty (j ⟶ φ.obj i))
    (h₂ : ∀ {j : C} {i : I} (s s' : j ⟶ φ.obj i), ∃ (i' : I) (t : i ⟶ i'),
      s ≫ φ.map t = s' ≫ φ.map t) : φ.Final :=
  Functor.final_of_exists_of_isFiltered φ h₁ h₂

/-- I.8.1.6: every small filtered category has a cofinal functor from a directed (nonempty)
ordered set. -/
theorem exists_directed_final (I : Type w) [SmallCategory I] [IsFiltered I] :
    ∃ (α : Type w) (_ : PartialOrder α) (_ : IsDirected α (· ≤ ·)) (_ : Nonempty α)
      (φ : α ⥤ I), φ.Final :=
  IsFiltered.exists_directed I

/-- I.8.1.8: a filtered category is cofinally small if and only if it has a small set of objects
to which every object maps. -/
theorem finallySmall_iff_exists_small_weakly_terminal_set (I : Type u) [Category.{v} I]
    [IsFilteredOrEmpty I] :
    FinallySmall.{v} I ↔ ∃ (s : Set I) (_ : Small.{v} s), ∀ i, ∃ j ∈ s, Nonempty (i ⟶ j) :=
  CategoryTheory.finallySmall_iff_exists_small_weakly_terminal_set I

/-- I.8.3.3: a presheaf `F` on `C` is ind-representable if and only if the category `C/F` is
filtered and cofinally small. -/
theorem isIndObject_iff (F : Cᵒᵖ ⥤ Type v) :
    IsIndObject F ↔
      IsFiltered (CostructuredArrow yoneda F) ∧ FinallySmall.{v} (CostructuredArrow yoneda F) :=
  Limits.isIndObject_iff F

/-- I.8.3.4, for `C` small with finite colimits: a presheaf is ind-representable if and only if it
is left exact. -/
theorem isIndObject_iff_preservesFiniteLimits {C : Type v} [SmallCategory C] [HasFiniteColimits C]
    (F : Cᵒᵖ ⥤ Type v) : IsIndObject F ↔ PreservesFiniteLimits F :=
  Limits.isIndObject_iff_preservesFiniteLimits F

/-- I.8.3.4: for `C` small with finite colimits, `Ind C` is equivalent to the category of left
exact presheaves on `C`. -/
theorem nonempty_ind_equiv_leftExact (C : Type v) [SmallCategory C] [HasFiniteColimits C] :
    Nonempty (Ind C ≌ (Cᵒᵖ ⥤ₗ Type v)) :=
  ⟨Ind.leftExactFunctorEquivalence C⟩

/-- I.8.4: the canonical functor `C → Ind C` is fully faithful. -/
theorem ind_yoneda_full_faithful :
    (Ind.yoneda : C ⥤ Ind C).Full ∧ (Ind.yoneda : C ⥤ Ind C).Faithful :=
  ⟨inferInstance, inferInstance⟩

/-- I.8.5.1: `Ind C` has small filtered colimits. -/
theorem ind_hasFilteredColimits : HasFilteredColimits.{v} (Ind C) :=
  inferInstance

/-- I.8.9.1: if `C` has finite limits, so does `Ind C`; if `C` has small limits, so does `Ind C`,
and `C → Ind C` commutes with them. -/
theorem ind_hasFiniteLimits [HasFiniteLimits C] : HasFiniteLimits (Ind C) :=
  inferInstance

/-- I.8.9.1, small limits. -/
theorem ind_hasLimits [HasLimits C] : HasLimits (Ind C) ∧ PreservesLimits (Ind.yoneda (C := C)) :=
  ⟨inferInstance, inferInstance⟩

/-- I.8.9.1 (dual part): `C → Ind C` commutes with finite colimits, and `Ind C` has small
colimits when `C` has finite colimits. -/
theorem ind_preservesFiniteColimits_hasColimits [HasFiniteColimits C] :
    PreservesFiniteColimits (Ind.yoneda (C := C)) ∧ HasColimits (Ind C) :=
  ⟨inferInstance, inferInstance⟩

/-- I.8.9.5: the ind-objects of a small abelian category form an abelian category, even a
Grothendieck abelian one (AB5 with a generator). -/
theorem ind_abelian (C : Type v) [SmallCategory C] [Abelian C] :
    Nonempty (Abelian (Ind C)) ∧ IsGrothendieckAbelian.{v} (Ind C) :=
  ⟨⟨inferInstance⟩, isGrothendieckAbelian_ind⟩

/-- I.8.10 with the dual of I.8.3.4: for `C` essentially small with finite limits, a functor
`C → Set` is pro-representable if and only if it is left exact. -/
theorem isProRepresentable_iff_preservesFiniteLimits [HasFiniteLimits C] [EssentiallySmall.{v} C]
    (G : C ⥤ Type v) : G.IsProRepresentable ↔ PreservesFiniteLimits G :=
  Functor.isProRepresentable_iff_preservesFiniteLimits

/-- I.8.12.8, special case (SAFT): a functor `G : D → C` that commutes with small limits, from a
complete, locally small and well-powered category `D` with a small cogenerating family, has a
left adjoint. Mathlib's statement adds the hypothesis `WellPowered D`, which SGA does not need. -/
theorem isRightAdjoint_of_preservesLimits {D : Type u'} [Category.{v'} D]
    [HasLimitsOfSize.{w, w} D] [LocallySmall.{w} C] [LocallySmall.{w} D] [WellPowered.{w} D]
    {P : ObjectProperty D} [ObjectProperty.Small.{w} P] (hP : P.IsCoseparating) (G : D ⥤ C)
    [PreservesLimitsOfSize.{w, w} G] : G.IsRightAdjoint :=
  isRightAdjoint_of_preservesLimits_of_isCoseparating hP G

end SGA.SGA4.ExposeI
