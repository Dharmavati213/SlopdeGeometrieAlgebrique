/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.Flatness.FiniteNeighborhood

/-!
# SGA 4, Exposé XV, 1.2: quasi-finite morphisms are finite, locally for the étale topology

Let `f : X ⟶ Y` be locally quasi-finite. Near each point of `X` there is a square with étale horizontal maps, whose left map is
finite (`exists_etale_isFinite`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA4.ExposeXV

/-- XV.1.2 (Stacks 02LK): let `f : X ⟶ Y` be locally of finite type and locally quasi-finite, and `x` a point of `X`. There is a
commutative square `b ≫ c = a ≫ f` with `a : X₁ ⟶ X` and `c : Y₁ ⟶ Y` étale, `b : X₁ ⟶ Y₁` finite, and `x` in the image of `a`. -/
theorem exists_etale_isFinite {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] [LocallyQuasiFinite f] (x : X) :
    ∃ (X₁ Y₁ : Scheme.{u}) (a : X₁ ⟶ X) (b : X₁ ⟶ Y₁) (c : Y₁ ⟶ Y), Etale a ∧ Etale c ∧ IsFinite b ∧ b ≫ c = a ≫ f ∧
      x ∈ Set.range a := by
  obtain ⟨N⟩ := Stacks.Flatness.exists_etaleNeighborhood_finiteAt f x
    (f.quasiFiniteAt_iff_isOpen_singleton_asFiber.1 (f.quasiFiniteAt x))
  obtain ⟨hfin, ⟨v, hv, -⟩, hx⟩ := N.spec
  have he : Etale N.neighborhood.toBase := inferInstance
  have he' : Etale (pullback.fst f N.neighborhood.toBase) := inferInstance
  exact ⟨_, _, N.openSubscheme.ι ≫ pullback.fst f N.neighborhood.toBase,
    N.openSubscheme.ι ≫ pullback.snd f N.neighborhood.toBase, N.neighborhood.toBase, inferInstance, he, hfin, by
      rw [Category.assoc, Category.assoc, pullback.condition], ⟨v, (hx v hv).1⟩⟩

end SGA.SGA4.ExposeXV
