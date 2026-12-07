/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorUnitSections
import StacksFrontier.AlgebraicGeometry.Duality.LocallyFreeTwist
import StacksFrontier.CategoryTheory.Sites.GlobalSections.CohomologyOverAnObject
import StacksFrontier.Topology.Sheaves.Cohomology.Extensions.ExtFromStructureSheaf

/-!
# `Ext` out of a finite locally free sheaf is cohomology

Let `E` be a finite locally free sheaf on a scheme `X`, with dual `E^∨`, and `K` an `𝒪_X`-module.

* `Scheme.extTensorRightAddEquiv`: `Ext^n(A ⊗ E, K) ≅ Ext^n(A, K ⊗ E^∨)`;
* `Scheme.extAddEquivCohomologyOfLocallyFree`: `Ext^n(E, K) ≅ H^n(X, K ⊗ E^∨)`.

The functor `- ⊗ E` is exact and has the exact right adjoint `- ⊗ E^∨`.

## References

* Hartshorne, *Algebraic geometry*, III.6.7; Stacks Project, Tag 0FNV.
-/

universe u w

open CategoryTheory Limits AlgebraicGeometry

namespace CategoryTheory.Abelian

/-- Isomorphic objects have the same `Ext` groups, in the first variable. -/
noncomputable def extPrecompAddEquiv {C : Type*} [Category C] [Abelian C] [HasExt.{w} C] {A B : C}
    (e : A ≅ B) (K : C) (n : ℕ) : Ext.{w} B K n ≃+ Ext.{w} A K n where
  toFun x := (Ext.mk₀ e.hom).comp x (zero_add n)
  invFun y := (Ext.mk₀ e.inv).comp y (zero_add n)
  left_inv x := by simp
  right_inv y := by simp
  map_add' x y := by simp

end CategoryTheory.Abelian

namespace AlgebraicGeometry.Scheme

open CategoryTheory.Abelian

attribute [local instance] HasExt.standard

variable {X : Scheme.{u}} (E : Stacks.Duality.LocallyFreeTwist.Mod X)
  [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E]

/-- The dual `E^∨` of a finite locally free sheaf. -/
noncomputable abbrev locallyFreeDual : Stacks.Duality.LocallyFreeTwist.Mod X :=
  Stacks.Duality.LocallyFreeTwist.dual E

/-- The functor `- ⊗ N` on `𝒪_X`-modules. -/
noncomputable abbrev tensorRightFunctor (N : Stacks.Duality.LocallyFreeTwist.Mod X) :
    Stacks.Duality.LocallyFreeTwist.Mod X ⥤ Stacks.Duality.LocallyFreeTwist.Mod X :=
  Stacks.Duality.LocallyFreeTwist.twist X N

/-- The functor `- ⊗ E^∨` preserves injective modules, since its left adjoint `- ⊗ E` is exact. -/
lemma preservesInjectiveObjects_tensorRightFunctor_dual :
    (tensorRightFunctor (locallyFreeDual E)).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (Stacks.Duality.LocallyFreeTwist.twistAdjunction E)

/-- `Ext^n(A ⊗ E, K) ≅ Ext^n(A, K ⊗ E^∨)`. -/
noncomputable def extTensorRightAddEquiv (A K : Stacks.Duality.LocallyFreeTwist.Mod X) (n : ℕ) :
    Abelian.Ext.{u + 1} ((tensorRightFunctor E).obj A) K n ≃+
      Abelian.Ext.{u + 1} A ((tensorRightFunctor (locallyFreeDual E)).obj K) n :=
  haveI := preservesInjectiveObjects_tensorRightFunctor_dual E
  Stacks.Cohomology.OverObjectCohomology.extAdjEquiv
    (Stacks.Duality.LocallyFreeTwist.twistAdjunction E) A K n

omit [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E] in
/-- `𝒪_X ⊗ E ≅ E`. -/
noncomputable def unitTensorIso :
    (tensorRightFunctor E).obj (SheafOfModules.unit (structureSheafRing X.toRingedSpace)) ≅ E :=
  AlgebraicGeometry.SheafOfModules.tensorSheafUnitLeftIso X.toRingedSpace E

/-- `Ext^n(E, K) ≅ Ext^n(𝒪_X, K ⊗ E^∨)`. -/
noncomputable def extAddEquivExtUnit (K : Stacks.Duality.LocallyFreeTwist.Mod X) (n : ℕ) :
    Abelian.Ext.{u + 1} E K n ≃+
      Abelian.Ext.{u + 1} (SheafOfModules.unit (structureSheafRing X.toRingedSpace))
        ((tensorRightFunctor (locallyFreeDual E)).obj K) n :=
  (extPrecompAddEquiv (unitTensorIso E) K n).trans (extTensorRightAddEquiv E _ K n)

/-- `Ext^n(E, K) ≅ H^n(X, K ⊗ E^∨)` for a finite locally free sheaf `E`. -/
noncomputable def extAddEquivCohomologyOfLocallyFree
    (K : Stacks.Duality.LocallyFreeTwist.Mod X) (n : ℕ) :
    Abelian.Ext.{u + 1} E K n ≃+
      _root_.Hgroup (structureSheafRing X.toRingedSpace) ⊤ n
        ((tensorRightFunctor (locallyFreeDual E)).obj K) :=
  (extAddEquivExtUnit E K n).trans
    (Stacks.Cohomology.SpaceModules.extEquivCohomology (structureSheafRing X.toRingedSpace) _ n)

end AlgebraicGeometry.Scheme
