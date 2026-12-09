/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXVII.UnipotentGroups
import SGA.SGA3.ExposeXVII.LocallyFiniteComodules

/-!
# SGA 3, Exposé XVII, 3.2 in any dimension

A nonzero representation of a unipotent group `G = Spec C` over a field, of any dimension, has a
nonzero invariant vector (`IsUnipotent.exists_invariant_of_nontrivial`). As in SGA, 3.1 iii)
(`Comodule.exists_finiteDimensional_subcomodule`) reduces to the finite-dimensional case
(`IsUnipotent.exists_invariant`): the comodule structure restricts to a finite-dimensional
subcomodule (`Comodule.exists_restrict`), and its axioms there follow from those on `V`, as
`N ⊗ C ⟶ V ⊗ C` is injective over a field.
-/

universe u

open CategoryTheory TensorProduct

namespace SGA.SGA3.ExposeXVII

variable {k : Type u} [Field k] {C : Type u} [CommRing C] [HopfAlgebra k C]

/-- A comodule restricted to a subspace `N` with `ρ(N) ⊆ N ⊗ C`. -/
lemma Comodule.exists_restrict {V : Type*} [AddCommGroup V] [Module k V] (ρ : V →ₗ[k] V ⊗[k] C)
    (N : Submodule k V) (hN : ∀ y ∈ N, ρ y ∈ LinearMap.range (N.subtype.rTensor C)) :
    ∃ ρN : N →ₗ[k] N ⊗[k] C, N.subtype.rTensor C ∘ₗ ρN = ρ ∘ₗ N.subtype := by
  have hinj : Function.Injective (N.subtype.rTensor C) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ N.injective_subtype
  let e := LinearEquiv.ofInjective _ hinj
  refine ⟨e.symm.toLinearMap ∘ₗ (ρ ∘ₗ N.subtype).codRestrict _ fun y ↦ hN y y.2, ?_⟩
  ext y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  have := e.apply_symm_apply ⟨ρ y, hN y y.2⟩
  exact congrArg Subtype.val this


variable {G : Grp (Over (AlgebraicGeometry.Spec (.of k)))} [Algebra.FiniteType k C]
  (e : G ≅ SGA.SGA3.ExposeIX.specGrp k C)

include e in
/-- **XVII 3.2** in any dimension: a nonzero representation of a unipotent group over a field, given
by a comodule `ρ : V → V ⊗ C`, has a nonzero invariant vector. By local finiteness (3.1 iii)), a
nonzero vector lies in a finite-dimensional subcomodule, to which the finite-dimensional case
applies. -/
theorem IsUnipotent.exists_invariant_of_nontrivial (hG : IsUnipotent G) {V : Type*}
    [AddCommGroup V] [Module k V] [Nontrivial V] (ρ : V →ₗ[k] V ⊗[k] C)
    (hρ : ∀ v, TensorProduct.assoc k V C C (ρ.rTensor C (ρ v)) =
      (Coalgebra.comul (R := k) (A := C)).lTensor V (ρ v))
    (hε : ∀ v, TensorProduct.rid k V ((Coalgebra.counit (R := k) (A := C)).lTensor V (ρ v)) = v) :
    ∃ v : V, v ≠ 0 ∧ ρ v = v ⊗ₜ[k] 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let c : Comodule k C V := { coact := ρ, coassoc := LinearMap.ext hρ, counit := LinearMap.ext hε }
  obtain ⟨N, hvN, hfd, hN⟩ := c.exists_finiteDimensional_subcomodule v
  obtain ⟨ρN, hρN⟩ := Comodule.exists_restrict ρ N hN
  have hρN' (n : N) : N.subtype.rTensor C (ρN n) = ρ n := congr($hρN n)
  have inj2 : Function.Injective (N.subtype.rTensor (C ⊗[k] C)) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ N.injective_subtype
  have hA (s : N ⊗[k] C) (x : C) :
      N.subtype.rTensor (C ⊗[k] C) (TensorProduct.assoc k N C C (s ⊗ₜ x)) =
      TensorProduct.assoc k V C C (N.subtype.rTensor C s ⊗ₜ x) := by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul n y => simp
    | add s s' hs hs' => simp only [add_tmul, map_add, hs, hs']
  have hcoassoc (n : N) : TensorProduct.assoc k N C C (ρN.rTensor C (ρN n)) =
      (Coalgebra.comul (R := k) (A := C)).lTensor N (ρN n) := by
    apply inj2
    have h1 (t : N ⊗[k] C) : N.subtype.rTensor (C ⊗[k] C)
        (TensorProduct.assoc k N C C (ρN.rTensor C t)) =
          TensorProduct.assoc k V C C (ρ.rTensor C (N.subtype.rTensor C t)) := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul n y =>
        rw [LinearMap.rTensor_tmul, hA, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, hρN']
        rfl
      | add t t' ht ht' => simp only [map_add, ht, ht']
    have h2 (t : N ⊗[k] C) : N.subtype.rTensor (C ⊗[k] C)
        ((Coalgebra.comul (R := k) (A := C)).lTensor N t) =
          (Coalgebra.comul (R := k) (A := C)).lTensor V (N.subtype.rTensor C t) := by
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
        LinearMap.lTensor_comp_rTensor]
    rw [h1, h2, hρN', hρ]
  have hcounit (n : N) : TensorProduct.rid k N
      ((Coalgebra.counit (R := k) (A := C)).lTensor N (ρN n)) = n := by
    apply N.injective_subtype
    have h3 (t : N ⊗[k] C) : N.subtype (TensorProduct.rid k N
        ((Coalgebra.counit (R := k) (A := C)).lTensor N t)) =
          TensorProduct.rid k V ((Coalgebra.counit (R := k) (A := C)).lTensor V
            (N.subtype.rTensor C t)) := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul n y => simp
      | add t t' ht ht' => simp only [map_add, ht, ht']
    rw [h3, hρN', hε]
    rfl
  have : Nontrivial N := ⟨⟨⟨v, hvN⟩, 0, fun h ↦ hv (congrArg Subtype.val h)⟩⟩
  obtain ⟨w, hw, hρw⟩ := hG.exists_invariant e ρN hcoassoc hcounit
  refine ⟨w, fun h ↦ hw (Subtype.ext h), ?_⟩
  rw [← hρN', hρw]
  rfl

end SGA.SGA3.ExposeXVII
