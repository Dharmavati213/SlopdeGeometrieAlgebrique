/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXIV.CartanSubalgebrasOverBase
import StacksFrontier.RingTheory.Flat.FaithfullyFlat.Projective

/-!
# SGA 3, Exposé XIV, 2.4: Cartan subalgebras are local for the fpqc topology

SGA says, after 2.5, that the notions of 2.4 and 2.5 are local for the fpqc topology. For Cartan
subalgebras of a projective Lie algebra `L` over `A` and a faithfully flat `A → A'`:

* `exists_isCompl_of_baseChange`: a submodule `D` of a projective `L` has a complement if `A' ⊗ D`
  has one in `A' ⊗ L` (`A' ⊗ (L/D)` is then projective, so `L/D` is, by Stacks 05A9);
* `isCartanSubalgebra_of_baseChange`: `D` is a Cartan subalgebra if `A' ⊗ D` is one (with the
  fibres, `forall_isCartanOverClosure_fibre_baseChange_iff`).

Not done for regular sections: it needs the uniqueness of the Cartan subalgebra through a regular
section (2.6).
-/

universe u

open TensorProduct

namespace SGA.SGA3.ExposeXIV

variable {A : Type u} [CommRing A]

section Module

variable {L : Type u} [AddCommGroup L] [Module A L]

/-- Descent of "direct summand" along a faithfully flat `A → A'`, for `L` projective: if `A' ⊗ D`
has a complement in `A' ⊗ L`, then `D` has a complement in `L`. (`(A' ⊗ L)/(A' ⊗ D) = A' ⊗ (L/D)` is
projective, so `L/D` is, and `L → L/D` splits.) -/
theorem exists_isCompl_of_baseChange [Module.Projective A L] (A' : Type u) [CommRing A']
    [Algebra A A'] [Module.FaithfullyFlat A A'] (D : Submodule A L)
    (h : ∃ C' : Submodule A' (A' ⊗[A] L), IsCompl (D.baseChange A') C') :
    ∃ C : Submodule A L, IsCompl D C := by
  obtain ⟨C', hC'⟩ := h
  let p : A' ⊗[A] L →ₗ[A'] A' ⊗[A] (L ⧸ D) := D.mkQ.baseChange A'
  have hp : Function.Surjective p := LinearMap.baseChange_surjective A' (Submodule.mkQ_surjective D)
  have hker : LinearMap.ker p = D.baseChange A' := by
    have hex := lTensor_exact A' (LinearMap.exact_subtype_mkQ D) (Submodule.mkQ_surjective D)
    ext x
    rw [LinearMap.mem_ker]
    change (D.mkQ.lTensor A') x = 0 ↔ x ∈ LinearMap.range (D.subtype.baseChange A')
    rw [hex x]
    rfl
  -- `A' ⊗ (L / D)` is a direct summand of `A' ⊗ L`
  have hC'proj : Module.Projective A' C' :=
    Module.Projective.of_split C'.subtype (Submodule.projectionOnto C' _ hC'.symm)
      (LinearMap.ext fun x ↦ Submodule.projectionOnto_apply_left hC'.symm x)
  let e : A' ⊗[A] (L ⧸ D) ≃ₗ[A'] C' :=
    (p.quotKerEquivOfSurjective hp).symm ≪≫ₗ
      Submodule.quotEquivOfEq _ _ hker ≪≫ₗ Submodule.quotientEquivOfIsCompl _ _ hC'
  have : Module.Projective A' (A' ⊗[A] (L ⧸ D)) := Module.Projective.of_equiv e.symm
  have : Module.Projective A (L ⧸ D) := Module.Projective.of_projective_tensorProduct A'
  obtain ⟨s, hs⟩ := Module.projective_lifting_property D.mkQ LinearMap.id
    (Submodule.mkQ_surjective D)
  let π : Module.End A L := LinearMap.id - s ∘ₗ D.mkQ
  have hπ : IsIdempotentElem π := by
    change π * π = π
    ext x
    have hx : D.mkQ (s (D.mkQ x)) = D.mkQ x := congr($hs (D.mkQ x))
    simp only [π, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.comp_apply, map_sub, hx, sub_self, sub_zero]
  have hrange : LinearMap.range π = D := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      rw [← Submodule.Quotient.mk_eq_zero]
      change D.mkQ (y - s (D.mkQ y)) = 0
      have hy : D.mkQ (s (D.mkQ y)) = D.mkQ y := congr($hs (D.mkQ y))
      rw [map_sub, hy, sub_self]
    · intro hx
      refine ⟨x, ?_⟩
      change x - s (D.mkQ x) = x
      have h0 : D.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero D).mpr hx
      rw [h0, map_zero, sub_zero]
  exact ⟨LinearMap.ker π, hrange ▸ LinearMap.IsIdempotentElem.isCompl hπ⟩

end Module

variable {L : Type u} [LieRing L] [LieAlgebra A L] [Module.Finite A L]

/-- **XIV 2.4**, the notion is local for the fpqc topology: let `L` be projective and `A → A'`
faithfully flat. If `A' ⊗ D` is a Cartan subalgebra of `A' ⊗ L`, then `D` is one of `L`. -/
theorem isCartanSubalgebra_of_baseChange [Module.Projective A L] (A' : Type u) [CommRing A']
    [Algebra A A'] [Module.FaithfullyFlat A A'] {D : LieSubalgebra A L}
    (h : IsCartanSubalgebra A' (lieSubalgebraBaseChange A' D)) : IsCartanSubalgebra A D := by
  refine ⟨(exists_isIdempotentElem_range_eq_iff D.toSubmodule).2
    (exists_isCompl_of_baseChange A' D.toSubmodule
      ((exists_isIdempotentElem_range_eq_iff _).1 h.1)), ?_⟩
  refine (forall_isCartanOverClosure_fibre_baseChange_iff A' (fun p ↦ ?_) D).1 h.2
  obtain ⟨Q, hQ, hlies⟩ := Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := A') p.asIdeal
  exact ⟨⟨Q, hQ⟩, hlies.over.symm⟩

end SGA.SGA3.ExposeXIV
