/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.EquivalenceRelation
import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.Action

/-!
# SGA 3, Exposé IV, §§1–3: effective epimorphisms and equivalence relations

Mathlib's notions under SGA's numbers, in any category.

* 1.3 effective epimorphisms, 1.12, 1.14.
* 3.1.1, 3.3.1 equivalence relations and the relation defined by a morphism; 3.2.1 free actions;
  3.3.2 effective relations.

Missing: §1 on composites and base change of universal effective epimorphisms, §2 on descent
morphisms, and (M)-effectivity (3.4, 3.5).
-/

universe v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace SGA.SGA3.ExposeIV

variable {C : Type u} [Category.{v} C]

/-- IV.1.3: if `T ×_S T` exists, an effective epimorphism `u : T ⟶ S` is the cokernel of
`T ×_S T ⇉ T`. (Mathlib's `EffectiveEpi` does not require the fibre square to exist.) -/
noncomputable def isColimitOfEffectiveEpi {T S : C} (u : T ⟶ S) [EffectiveEpi u] [HasPullback u u] :
    IsColimit (Cofork.ofπ u (pullback.condition (f := u) (g := u))) :=
  isColimitCoforkOfEffectiveEpi u _ (pullback.isLimit u u)

/-- IV.1.12: a split epimorphism is an effective epimorphism. -/
theorem effectiveEpi_of_isSplitEpi {T S : C} (u : T ⟶ S) [IsSplitEpi u] : EffectiveEpi u :=
  inferInstance

/-- IV.1.14: a monomorphism which is an effective epimorphism is an isomorphism. -/
theorem isIso_of_mono_of_effectiveEpi {T S : C} (u : T ⟶ S) [Mono u] [EffectiveEpi u] : IsIso u :=
  isIso_of_mono_of_strongEpi u

/-- IV.3.1.1: `C`-equivalence relations, as jointly monic pairs of morphisms. -/
alias EquivalenceRelation := CategoryTheory.EquivalenceRelation

/-- IV.3.2.1: an action of a `C`-group is free iff `(g, x) ↦ (g • x, x)` is a monomorphism. -/
theorem isFreeAction_iff_mono [CartesianMonoidalCategory C] (G X : C) [GrpObj G] [ModObj G X] :
    AlgebraicGeometry.IsFreeAction G X ↔ Mono (ModObj.leftSMul G X) :=
  AlgebraicGeometry.isFreeAction_iff_mono_leftSMul G X

/-- IV.3.3.1: the equivalence relation defined by a morphism. -/
noncomputable alias relationOfKernelPair := CategoryTheory.IsKernelPair.equivalenceRelation

/-- IV.3.3.2: effective equivalence relations. -/
alias EffectiveEquivalenceRelation := CategoryTheory.EffectiveEquivalenceRelation

/-- IV.3.3.3: universal effective equivalence relations. -/
alias IsUniversallyEffectiveEquivalenceRelation :=
  CategoryTheory.IsUniversallyEffectiveEquivalenceRelation

end SGA.SGA3.ExposeIV
