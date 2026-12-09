/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.GroupFunctor
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes

/-!
# SGA 3, Exposé II, 5.2.2 (i): invariants of a product

Let a group functor `G` act on presheaves of sets `E` and `H` (I 2.3.1, `PresheafAction`).

* `diagonalAction`: the diagonal action on `E × H`.
* `mem_invariants_diagonalAction_iff`: **5.2.2 (i)**, `E^G × H^G → (E × H)^G` is an isomorphism: a
  section of `E × H` is invariant iff both components are.

5.2.2 (ii) (`F^G` is good if `F` is) is in `GoodInvariants`.
-/

universe w v u

open CategoryTheory Opposite

namespace SGA.SGA3.ExposeII

variable {C : Type u} [Category.{v} C] {G : Cᵒᵖ ⥤ GrpCat.{w}} {E H : Cᵒᵖ ⥤ Type w}

/-- The diagonal action of `G` on `E × H`. -/
def diagonalAction (a : PresheafAction G E) (b : PresheafAction G H) :
    PresheafAction G (FunctorToTypes.prod E H) where
  smul U g x := (a.smul U g x.1, b.smul U g x.2)
  one_smul U x := Prod.ext (a.one_smul U x.1) (b.one_smul U x.2)
  mul_smul U g h x := Prod.ext (a.mul_smul U g h x.1) (b.mul_smul U g h x.2)
  map_smul f g x := Prod.ext (a.map_smul f g x.1) (b.map_smul f g x.2)

/-- **II 5.2.2 (i)**: the canonical map `E^G × H^G → (E × H)^G` is an isomorphism: a section of
`E × H` is invariant iff both components are. -/
theorem mem_invariants_diagonalAction_iff (a : PresheafAction G E) (b : PresheafAction G H) {U : Cᵒᵖ}
    (x : (FunctorToTypes.prod E H).obj U) :
    x ∈ (diagonalAction a b).invariants.obj U ↔
      x.1 ∈ a.invariants.obj U ∧ x.2 ∈ b.invariants.obj U := by
  refine ⟨fun h ↦ ⟨fun V f g ↦ congrArg Prod.fst (h f g), fun V f g ↦ congrArg Prod.snd (h f g)⟩,
    fun ⟨h₁, h₂⟩ V f g ↦ Prod.ext (h₁ f g) (h₂ f g)⟩

end SGA.SGA3.ExposeII
