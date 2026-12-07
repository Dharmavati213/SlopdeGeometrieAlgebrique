/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.CategoryTheory.Sites.Cohomology.Localization.RestrictionPreservesInjectives
import StacksFrontier.CategoryTheory.Sites.GlobalSections.CohomologyOverAnObject
import StacksFrontier.CategoryTheory.Sites.Modules.ExtensionByZero
import StacksFrontier.CategoryTheory.Abelian.RightDerivedPostcompose
import StacksFrontier.CategoryTheory.Sites.Cohomology.Slice.QuasiIsomorphismLocality
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Generator
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt

/-!
# SGA 4 V 2.2, 2.3.1, 2.4.2 and 3.1 for any sheaf of rings

`R` is a sheaf of rings on a small site, not always commutative.

* `preservesInjectiveObjects_forget`: V 3.1. An injective sheaf of modules is also an injective presheaf of modules.
* `projective_freeYoneda`, `ext_freeYoneda_subsingleton`: V 2.3.1. For presheaves of modules, the free module `A_X` on an object `X` of the site is
  projective. So it has no higher `Ext`.
* `higherSectionsIso`: V 2.4.2. The derived functors of "sheaf ↦ presheaf" are the presheaves `X ↦ H^q(X, M)`.
* `extRestrictionEquiv`: V 2.2.1. `Ext^q(j_! M, N) = Ext^q(M, j^* N)`, for the restriction `j^*` to `C/U`.
-/

universe w u

open CategoryTheory Limits Opposite Abelian

namespace SGA.SGA4.ExposeV

section Presheaves

variable {C : Type u} [SmallCategory C] (R : Cᵒᵖ ⥤ RingCat.{u})

/-- V.2.3.1: the free presheaf of modules on an object `X` is projective. -/
theorem projective_freeYoneda (X : C) : Projective ((PresheafOfModules.free R).obj (yoneda.obj X)) where
  factors {M N} f e _ := by
    have h : Epi ((PresheafOfModules.evaluation R (op X)).map e) := inferInstance
    obtain ⟨m, hm⟩ : ∃ m : M.obj (op X), e.app (op X) m = PresheafOfModules.freeYonedaEquiv f :=
      (ModuleCat.epi_iff_surjective _).1 h (PresheafOfModules.freeYonedaEquiv f)
    refine ⟨PresheafOfModules.freeYonedaEquiv.symm m, PresheafOfModules.freeYonedaEquiv.injective ?_⟩
    rw [PresheafOfModules.freeYonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hm

/-- V.2.3.1: for presheaves of modules, `H^q(X, M) = Ext^q(A_X, M)` is zero for `q > 0`. -/
theorem ext_freeYoneda_subsingleton [HasExt.{w} (PresheafOfModules.{u} R)] (X : C) (M : PresheafOfModules.{u} R) (q : ℕ) (hq : 0 < q) :
    Subsingleton (Ext ((PresheafOfModules.free R).obj (yoneda.obj X)) M q) := by
  have := projective_freeYoneda R X
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  exact Ext.subsingleton_of_projective _ _ _

end Presheaves

section Sheaves

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})

/-- V.3.1: an injective sheaf of modules is an injective presheaf of modules. -/
theorem preservesInjectiveObjects_forget : (SheafOfModules.forget.{u} R).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj))

/-- V.2.4.2: `ℋ^q(M)(X) = H^q(X, M)`, where `ℋ^q` is the `q`-th derived functor of "sheaf of modules ↦ presheaf of modules", and `H^q(X, -)` the `q`-th
derived functor of "sections over `X`". Natural in `M`. -/
noncomputable def higherSectionsIso (X : C) (q : ℕ) :
    (SheafOfModules.forget.{u} R).rightDerived q ⋙ PresheafOfModules.evaluation R.obj (op X) ≅
      (SheafOfModules.forget.{u} R ⋙ PresheafOfModules.evaluation R.obj (op X)).rightDerived q :=
  (Functor.rightDerivedCompIso _ _ q).symm

/-- V.2.2.1: `Ext^q(j_! M, N) = Ext^q(M, j^* N)`, where `j^*` is the restriction to the site `C/U` and `j_!` its left adjoint. `U` is an object of the
site. -/
noncomputable def extRestrictionEquiv (U : C) [HasExt.{w} (SheafOfModules.{u} R)] [HasExt.{w} (SheafOfModules.{u} (R.over U))]
    (M : SheafOfModules.{u} (R.over U)) (N : SheafOfModules.{u} R) (q : ℕ) :
    Ext ((SheafOfModules.extensionByZero R U).obj M) N q ≃+ Ext M ((SheafOfModules.overFunctor.{u} R U).obj N) q :=
  have := Stacks.Cohomology.Localization.preservesInjectiveObjects_overFunctor J R U
  have : (SheafOfModules.overFunctor.{u} R U).PreservesHomology := Stacks.SheafOfModules.preservesHomology_overFunctor U
  have : PreservesFiniteColimits (SheafOfModules.overFunctor.{u} R U) := Functor.preservesFiniteColimits_of_preservesHomology _
  Stacks.Cohomology.OverObjectCohomology.extAdjEquiv (SheafOfModules.extensionByZeroAdjunction R U) M N q

end Sheaves

end SGA.SGA4.ExposeV
