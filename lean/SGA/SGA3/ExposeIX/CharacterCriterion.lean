/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.Bialgebra.Equiv
import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Mathlib.Algebra.MonoidAlgebra.Module

/-!
# SGA 3 IX 8.0: an affine group over a field is diagonalizable iff its characters span `k[H]`

Let `H` be an affine group scheme over a field `k`, with Hopf algebra `A = k[H]`. Its characters
`H → 𝔾_m` are the group-like elements of `A` (`Coalgebra.GroupLike k A`).

* The characters are linearly independent (`linearIndependent_characters`, mathlib).
* The bialgebra map `k[X(H)] → A` sending a character to itself is injective
  (`injective_liftGroupLikeBialgHom`); it is surjective iff the characters span `A`
  (`surjective_liftGroupLikeBialgHom_iff`).
* So `A` is the Hopf algebra of a diagonalizable group, i.e. isomorphic as a bialgebra to a group
  algebra `k[M]`, iff the characters span `A` (`nonempty_bialgEquiv_monoidAlgebra_iff`), and then
  `M` can be taken to be `X(H)` (`bialgEquivOfSpan`).

The statement is about Hopf algebras; the passage to group schemes `Spec A` is in
`CharacterCriterionSchemes`.
-/

open Coalgebra MonoidAlgebra

namespace SGA.SGA3.ExposeIX

universe u v

variable {k : Type u} [Field k] {A : Type v}

/-- IX.8.0, first sentence: the characters (group-like elements) of a coalgebra over a field are
linearly independent. -/
theorem linearIndependent_characters [AddCommGroup A] [Module k A] [Coalgebra k A] :
    LinearIndependent k (GroupLike.val (R := k) (A := A)) :=
  linearIndep_groupLikeVal

section Bialgebra

variable [Ring A] [Bialgebra k A]

lemma liftGroupLikeBialgHom_eq :
    (liftGroupLikeBialgHom (R := k) (A := A) : MonoidAlgebra k (GroupLike k A) →ₗ[k] A) =
      Finsupp.linearCombination k (GroupLike.val (R := k) (A := A)) ∘ₗ
        (MonoidAlgebra.basis (GroupLike k A) k).repr.toLinearMap := by
  refine (MonoidAlgebra.basis (GroupLike k A) k).ext fun g ↦ ?_
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Module.Basis.repr_self,
    Finsupp.linearCombination_single, one_smul, MonoidAlgebra.basis_apply]
  simp [lift_single]

/-- IX.8.0: the bialgebra map `k[X(H)] → k[H]` is injective (independence of characters). -/
theorem injective_liftGroupLikeBialgHom :
    Function.Injective (liftGroupLikeBialgHom (R := k) (A := A)) := by
  have h := congrArg DFunLike.coe (liftGroupLikeBialgHom_eq (k := k) (A := A))
  change ⇑(liftGroupLikeBialgHom (R := k) (A := A)) = _ at h
  rw [h, LinearMap.coe_comp]
  exact Function.Injective.comp (linearIndep_groupLikeVal (R := k) (A := A))
    (MonoidAlgebra.basis (GroupLike k A) k).repr.injective

/-- IX.8.0: the bialgebra map `k[X(H)] → k[H]` is surjective iff the characters span `k[H]`. -/
theorem surjective_liftGroupLikeBialgHom_iff :
    Function.Surjective (liftGroupLikeBialgHom (R := k) (A := A)) ↔
      Submodule.span k {a : A | IsGroupLikeElem k a} = ⊤ := by
  have h := congrArg DFunLike.coe (liftGroupLikeBialgHom_eq (k := k) (A := A))
  change ⇑(liftGroupLikeBialgHom (R := k) (A := A)) = _ at h
  have hr : Set.range (GroupLike.val (R := k) (A := A)) = {a : A | IsGroupLikeElem k a} :=
    Set.ext fun a ↦ ⟨by rintro ⟨g, rfl⟩; exact g.2, fun ha ↦ ⟨⟨a, ha⟩, rfl⟩⟩
  rw [h, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    Function.Surjective.of_comp_iff _ (MonoidAlgebra.basis (GroupLike k A) k).repr.surjective,
    ← LinearMap.range_eq_top, Finsupp.range_linearCombination, hr]

/-- IX.8.0: if the characters span `k[H]`, then `k[X(H)] → k[H]` is an isomorphism of bialgebras. -/
noncomputable def bialgEquivOfSpan (h : Submodule.span k {a : A | IsGroupLikeElem k a} = ⊤) :
    MonoidAlgebra k (GroupLike k A) ≃ₐc[k] A :=
  BialgEquiv.ofBijective liftGroupLikeBialgHom
    ⟨injective_liftGroupLikeBialgHom, surjective_liftGroupLikeBialgHom_iff.mpr h⟩

/-- If `A` is isomorphic as a bialgebra to a monoid algebra, its group-like elements span it. -/
theorem span_isGroupLikeElem_of_bialgEquiv {M : Type v} [Monoid M]
    (e : A ≃ₐc[k] MonoidAlgebra k M) : Submodule.span k {a : A | IsGroupLikeElem k a} = ⊤ := by
  have h : e.symm '' {x : MonoidAlgebra k M | IsGroupLikeElem k x} ⊆
      {a : A | IsGroupLikeElem k a} := by
    rintro _ ⟨x, hx, rfl⟩
    exact (isGroupLikeElem_map_equiv e.symm).mpr hx
  refine eq_top_mono (Submodule.span_mono h) ?_
  rw [show (e.symm : MonoidAlgebra k M → A) = (e.symm.toLinearEquiv : MonoidAlgebra k M →ₗ[k] A)
    from rfl, Submodule.span_image, MonoidAlgebra.span_isGroupLikeElem, Submodule.map_top,
    LinearMap.range_eq_top]
  exact e.symm.toLinearEquiv.surjective

end Bialgebra

/-- **IX.8.0**: the Hopf algebra `A = k[H]` of an affine group over a field `k` is that of a
diagonalizable group, i.e. isomorphic as a bialgebra to a group algebra `k[M]` of a commutative group,
iff the characters of `H` span `A`. -/
theorem nonempty_bialgEquiv_monoidAlgebra_iff [CommRing A] [HopfAlgebra k A] :
    (∃ (M : Type v) (_ : CommGroup M), Nonempty (A ≃ₐc[k] MonoidAlgebra k M)) ↔
      Submodule.span k {a : A | IsGroupLikeElem k a} = ⊤ :=
  ⟨fun ⟨_, _, ⟨e⟩⟩ ↦ span_isGroupLikeElem_of_bialgEquiv e,
    fun h ↦ ⟨GroupLike k A, inferInstance, ⟨(bialgEquivOfSpan h).symm⟩⟩⟩

end SGA.SGA3.ExposeIX
