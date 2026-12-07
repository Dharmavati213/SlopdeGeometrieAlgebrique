/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIII.GroupLawLifting

/-!
# SGA 3, Exposé III, 3.10: groups with `H² = 0` have no deformations

SGA 3.10 says: let `S` be the dual numbers over `S₀`, and let `X₀` be a smooth group over `S₀`. Then every
smooth group over `S` that reduces to `X₀` is isomorphic to `X₀ ×_{S₀} S` if and only if
`H²(X₀, Lie(X₀)) = 0`.

This is false if `X₀` is not affine. For an elliptic curve `H²` is zero, because all functions on it are
constant. But elliptic curves have deformations that are not constant. The printed proof uses 3.5, where
the *scheme* `X` over `S` is given. An elliptic curve also has deformations as a scheme. (This remark is not
formalized.)

The statement is true for affine groups, because a smooth affine scheme lifts in only one way. Here it is
proved over an affine base: the group laws on a smooth affine scheme `X`, which induce the given law, are
all isomorphic if and only if `H²` is zero (`isZero_iff_forall_equiv`). The base is any thickening with
`J 𝔞 = 0`, not only the dual numbers.
-/

universe u

open CategoryTheory Limits Opposite TensorProduct AffOver GroupPoints GroupPoints.LawDeformation

namespace SGA.SGA3.ExposeIII

variable {R : Type u} [CommRing R] {𝔞 J : Ideal R} {B : Type u} [CommRing B] [Algebra R B]
  [Algebra.FormallySmooth R B] [Module.Flat R B] (law : LawLiftingData.GroupLaw (incl 𝔞 ⋙ homFun B))
  {V : Type u} [AddCommGroup V] [Module R V] (T : ThickeningModule ⊥ 𝔞 J V)

/-- III.3.10, corrected, over an affine base: let `A` be a group law on the smooth affine scheme `X` which
induces the given group law over `R / 𝔞`. Then `H²(X₀, L₀) = 0` if and only if every group law on `X` which
induces the given one is isomorphic to `A`, by an automorphism of `X` that is the identity over `R / 𝔞`.
SGA allows any isomorphism over `S`, and any lifting of the scheme `X₀`. -/
theorem isZero_iff_forall_equiv (A : LawLiftingData.GroupLaw (homFlat (R := R) B))
    (hA : InducesLaw law A) :
    IsZero ((GModule.cohomology _ _ 2).obj (lieModule₀ law T.le' V)) ↔
      ∀ (A' : LawLiftingData.GroupLaw (homFlat (R := R) B)), InducesLaw law A' →
        ∃ w : (lawData law T).FibreAut, ∀ (U : (flatAlg R).FullSubcategoryᵒᵖ) (x y : (homFlat B).obj U),
          w.toFun U ((A'.grp U).mul x y) = (A.grp U).mul (w.toFun U x) (w.toFun U y) := by
  refine ⟨fun h A' hA' ↦ exists_equiv_of_isZero law T h A A' hA hA', fun h ↦ ?_⟩
  have : Subsingleton ((GModule.cohomology _ _ 2).obj (lieModule₀ law T.le' V)) := by
    refine ⟨fun c c' ↦ ?_⟩
    have key : ∀ c, c = (0 : (GModule.cohomology _ _ 2).obj (lieModule₀ law T.le' V)) := by
      intro c
      obtain ⟨A', hA', rfl⟩ := exists_groupLawDiff_eq law T A hA c
      exact (groupLawDiff_eq_zero_iff law T A A' hA hA').mpr (h A' hA')
    rw [key c, key c']
  exact AddCommGrpCat.isZero_of_subsingleton _

end SGA.SGA3.ExposeIII
