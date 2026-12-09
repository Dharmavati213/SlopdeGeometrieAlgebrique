/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Sites.Sheaf
import Mathlib.Algebra.Category.Grp.Basic

/-!
# SGA 3, Exposé XVIII, 2.1: homomorphisms are determined on a generating subset

* `eq_of_eqOn`: **2.1**, let `G` be a presheaf of groups on a site and `U ⊆ G` such that
  `U × U → G`, `(u, v) ↦ u v`, is locally surjective (for sheaves, an epimorphism:
  `Sheaf.isLocallySurjective_iff_epi`). Two homomorphisms `G → H` to a separated presheaf of groups
  that agree on `U` are equal. SGA asks `U` to be a subsheaf; its stability under restriction is
  not used.

Not done: 2.2 and the rest of the exposé (Weil's theorem on rational maps, XL).
-/

universe w v u

open CategoryTheory Opposite

namespace SGA.SGA3.ExposeXVIII

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {G H : Cᵒᵖ ⥤ GrpCat.{w}}

/-- **XVIII 2.1**: let `G` be a presheaf of groups on a site and `U ⊆ G` a family of subsets such
that `U × U → G`, `(u, v) ↦ u v`, is locally surjective (for sheaves: an epimorphism). Two
homomorphisms `f, g : G → H` to a separated presheaf of groups which agree on `U` are equal. -/
theorem eq_of_eqOn (hH : Presieve.IsSeparated J (H ⋙ forget GrpCat))
    (U : ∀ X : C, Set (G.obj (op X)))
    (hU : ∀ (X : C) (x : G.obj (op X)), ∃ S ∈ J X, ∀ ⦃Y : C⦄ (h : Y ⟶ X), S h →
      ∃ a ∈ U Y, ∃ b ∈ U Y, (G.map h.op).hom x = a * b)
    (f g : G ⟶ H) (hfg : ∀ (X : C), ∀ x ∈ U X, (f.app (op X)).hom x = (g.app (op X)).hom x) :
    f = g := by
  ext X x
  obtain ⟨S, hS, h⟩ := hU X.unop x
  refine (hH S hS).ext fun Y k hk ↦ ?_
  obtain ⟨a, ha, b, hb, e⟩ := h k hk
  have nf := ConcreteCategory.congr_hom (f.naturality k.op) x
  have ng := ConcreteCategory.congr_hom (g.naturality k.op) x
  change (H.map k.op).hom ((f.app X).hom x) = (H.map k.op).hom ((g.app X).hom x)
  simp only [GrpCat.comp_apply] at nf ng
  rw [← nf, ← ng, e, map_mul, map_mul, hfg Y a ha, hfg Y b hb]

end SGA.SGA3.ExposeXVIII
