/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeII.NormalizerLie


/-!
# SGA 3, Exposé II, 5.3.2: centralizers and normalizers for the adjoint representation

Let `G` be a very good group functor and `E` a family of submodules of `𝓛ie(G)` stable under
restriction. Take for the representation of 5.3.0–5.3.1 the adjoint representation
(`adjointAction`), whose derivative is the bracket (`Lie.bracket_def`).

* `mem_lieCentralizer_adjoint_iff`, `mem_lieNormalizer_adjoint_iff`: `Centr_{Lie(G/S)}(E)` and
  `Norm_{Lie(G/S)}(E)` are `{X | [X, E] = 0}` and `{X | [X, E] ⊆ E}` (after every base change).
* `val_mem_adjointCentralizer_iff`, `val_mem_adjointNormalizer_iff`: so by 5.3.1 the Lie algebras of
  `Centr_G(E)` and (for `E` saturated, for instance good, as SGA adds) `Norm_G(E)` are these.

That these subgroups are good (very good) is `isGoodGroup_centralizer`,
`isGoodGroup_linearNormalizer` with `A = adjointAction O G`.
-/

universe s w v u

open Opposite CategoryTheory SquareZero

namespace SGA.SGA3.ExposeII

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}} [SquareZero O]
  {G : Cᵒᵖ ⥤ GrpCat.{s}} [VeryGoodGroup O G]
  (E : ∀ T : C, Submodule (O.obj (op T)) ((lieModule O G).obj (op T)))

/-- **II 5.3.2**: for the adjoint representation, `Centr_{Lie(G/S)}(E)` is computed with the
bracket: `X` is in it if and only if `[X_{T'}, E(T')] = 0` for every `T' → T`. -/
lemma mem_lieCentralizer_adjoint_iff {T : C} (X : Lie O G T (O.obj (op T))) :
    X ∈ lieCentralizer (adjointAction O G) E T ↔ ∀ ⦃T' : C⦄ (f : T' ⟶ T),
      ∀ Y ∈ E T', ⁅Lie.dualRestrict f X, (toLieModule O G).symm Y⁆ = 0 := Iff.rfl

/-- **II 5.3.2**: for the adjoint representation, `Norm_{Lie(G/S)}(E)` is computed with the
bracket: `X` is in it if and only if `[X_{T'}, E(T')] ⊆ E(T')` for every `T' → T`. -/
lemma mem_lieNormalizer_adjoint_iff {T : C} (X : Lie O G T (O.obj (op T))) :
    X ∈ lieNormalizer (adjointAction O G) E T ↔ ∀ ⦃T' : C⦄ (f : T' ⟶ T),
      ∀ Y ∈ E T', toLieModule O G ⁅Lie.dualRestrict f X, (toLieModule O G).symm Y⁆ ∈ E T' :=
  Iff.rfl

variable {E} (hE : ∀ {T T' : C} (f : T' ⟶ T), ∀ e ∈ E T, (lieModule O G).map f.op e ∈ E T')

include hE in
/-- **II 5.3.2**: the Lie algebra of the centralizer of `E` (for the adjoint representation) is
`{X | [X, E] = 0}`, and the centralizer is very good. -/
theorem val_mem_adjointCentralizer_iff {T : C} (X : Lie O G T (O.obj (op T))) :
    X.val ∈ ((adjointAction O G).centralizer
        (fun U ↦ (E U.unop : Set ((lieModule O G).obj (op U.unop))))).obj (op (dual O T)) ↔
      ∀ ⦃T' : C⦄ (f : T' ⟶ T), ∀ Y ∈ E T', ⁅Lie.dualRestrict f X, (toLieModule O G).symm Y⁆ = 0 :=
  val_mem_centralizer_iff_mem_lieCentralizer hE X

include hE in
/-- **II 5.3.2**: if `E` is saturated (for instance good), the Lie algebra of the normalizer of `E`
(for the adjoint representation) is `{X | [X, E] ⊆ E}`. -/
theorem val_mem_adjointNormalizer_iff (hs : IsDualSaturated E) {T : C}
    (X : Lie O G T (O.obj (op T))) :
    X.val ∈ (linearNormalizer (adjointAction O G) E).obj (op (dual O T)) ↔
      ∀ ⦃T' : C⦄ (f : T' ⟶ T),
        ∀ Y ∈ E T', toLieModule O G ⁅Lie.dualRestrict f X, (toLieModule O G).symm Y⁆ ∈ E T' :=
  val_mem_linearNormalizer_iff hE hs X

end SGA.SGA3.ExposeII
