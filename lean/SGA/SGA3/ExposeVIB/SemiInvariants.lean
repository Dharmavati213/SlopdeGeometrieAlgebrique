/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.Flat.Basic
import SGA.Foundations.CommAlg.Comodule

/-!
# SGA 3, Exposé VI_B, 11.7 and 11.15: stable submodules and semi-invariant vectors

Let `A` be a coalgebra over a commutative ring `R`, and `M` a comodule over `A`.

* `restrictComodule` (11.7): a submodule `N` with `δ(N) ⊆ N ⊗ A` is a comodule, if `A` is flat.
* `IsSemiInvariant` (11.15): a vector `v` with `δ(v) = v ⊗ λ`. Over a field: `λ` is unique (`IsSemiInvariant.weight_unique`), it is group-like
  (`IsSemiInvariant.comul_eq`), and the condition says that `g v` is a multiple of `v` for all points `g` of the group (`isSemiInvariant_iff_points`).

These are SGA's statements for an affine base and an affine group.
-/

open TensorProduct

namespace SGA.SGA3.ExposeVIB

section Stable

variable {R A M : Type*} [CommRing R] [AddCommGroup A] [Module R A] [Coalgebra R A] [AddCommGroup M] [Module R M] (c : Comodule R A M)

/-- VI_B 11.7: a submodule `N` of a comodule `M` is stable if the coaction sends `N` to `N ⊗ A`. (SGA has the same condition for sheaves of modules.) -/
def IsStable (N : Submodule R M) : Prop := ∀ x ∈ N, c.coact x ∈ LinearMap.range (N.subtype.rTensor A)

variable {c} [Module.Flat R A] {N : Submodule R M} (hN : IsStable c N)

/-- The coaction of a stable submodule. -/
noncomputable def stableCoact : N →ₗ[R] N ⊗[R] A :=
  (LinearEquiv.ofInjective (N.subtype.rTensor A) (Module.Flat.rTensor_preserves_injective_linearMap _ N.injective_subtype)).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict _ (c.coact ∘ₗ N.subtype) fun x ↦ hN x.1 x.2

lemma rTensor_stableCoact (x : N) : N.subtype.rTensor A (stableCoact hN x) = c.coact x.1 := by
  have h := LinearEquiv.apply_symm_apply
    (LinearEquiv.ofInjective (N.subtype.rTensor A) (Module.Flat.rTensor_preserves_injective_linearMap _ N.injective_subtype))
    (LinearMap.codRestrict _ (c.coact ∘ₗ N.subtype) (fun x : N ↦ hN x.1 x.2) x)
  exact congrArg Subtype.val h

/-- VI_B 11.7: a stable submodule is a comodule. -/
noncomputable def restrictComodule : Comodule R A N where
  coact := stableCoact hN
  coassoc := by
    have hinj : Function.Injective (N.subtype.rTensor (A ⊗[R] A)) := Module.Flat.rTensor_preserves_injective_linearMap _ N.injective_subtype
    refine LinearMap.ext fun x ↦ hinj ?_
    have e₁ (z : (N ⊗[R] A) ⊗[R] A) : N.subtype.rTensor (A ⊗[R] A) (TensorProduct.assoc R N A A z) =
        TensorProduct.assoc R M A A ((N.subtype.rTensor A).rTensor A z) := by
      induction z with
      | zero => simp only [map_zero]
      | add z w hz hw => simp only [map_add, hz, hw]
      | tmul z a =>
        induction z with
        | zero => simp only [map_zero, TensorProduct.zero_tmul]
        | add z w hz hw => simp only [map_add, TensorProduct.add_tmul, hz, hw]
        | tmul n b => rfl
    have e₂ (z : N ⊗[R] A) : (N.subtype.rTensor A).rTensor A ((stableCoact hN).rTensor A z) = c.coact.rTensor A (N.subtype.rTensor A z) := by
      induction z with
      | zero => simp only [map_zero]
      | add z w hz hw => simp only [map_add, hz, hw]
      | tmul n a => simp only [LinearMap.rTensor_tmul, rTensor_stableCoact, Submodule.subtype_apply]
    have e₃ (z : N ⊗[R] A) : N.subtype.rTensor (A ⊗[R] A) ((Coalgebra.comul (R := R) (A := A)).lTensor N z) =
        (Coalgebra.comul (R := R) (A := A)).lTensor M (N.subtype.rTensor A z) := by
      induction z with
      | zero => simp only [map_zero]
      | add z w hz hw => simp only [map_add, hz, hw]
      | tmul n a => rfl
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [e₁, e₂, e₃, rTensor_stableCoact]
    exact c.assoc_rTensor_coact x.1
  counit := by
    refine LinearMap.ext fun x ↦ Subtype.ext ?_
    have e (z : N ⊗[R] A) : (TensorProduct.rid R N ((Coalgebra.counit (R := R) (A := A)).lTensor N z)).1 =
        TensorProduct.rid R M ((Coalgebra.counit (R := R) (A := A)).lTensor M (N.subtype.rTensor A z)) := by
      induction z with
      | zero => simp only [map_zero, Submodule.coe_zero]
      | add z w hz hw => simp only [map_add, Submodule.coe_add, hz, hw]
      | tmul n a => simp
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
    rw [e, rTensor_stableCoact]
    exact c.rid_lTensor_coact x.1

/-- VI_B 11.7: the inclusion of a stable submodule respects the coactions. -/
lemma restrictComodule_coact (x : N) : N.subtype.rTensor A ((restrictComodule hN).coact x) = c.coact x.1 := rTensor_stableCoact hN x

end Stable

section SemiInvariant

universe w

variable {k V : Type*} {A : Type w} [Field k] [CommRing A] [Bialgebra k A] [AddCommGroup V] [Module k V] (c : Comodule k A V)

/-- VI_B 11.15: the vector `v` is a semi-invariant of weight `χ`: `δ(v) = v ⊗ χ`. (SGA also asks that `v` is not zero.) -/
def IsSemiInvariant (v : V) (χ : A) : Prop := c.coact v = v ⊗ₜ χ

variable {c} {v : V} {χ : A}

/-- In a vector space, `v ⊗ x = v ⊗ y` implies `x = y` if `v` is not zero. -/
lemma tmul_right_injective {W : Type*} [AddCommGroup W] [Module k W] (hv : v ≠ 0) : Function.Injective fun x : W ↦ v ⊗ₜ[k] x := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero k hv
  intro x y h
  have h1 := congrArg (fun z ↦ TensorProduct.lid k W (f.rTensor W z)) h
  simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul] at h1
  exact smul_right_injective W hf h1

/-- VI_B 11.15: the weight of a semi-invariant is unique. -/
theorem IsSemiInvariant.weight_unique {χ' : A} (hv : v ≠ 0) (h : IsSemiInvariant c v χ) (h' : IsSemiInvariant c v χ') : χ = χ' :=
  tmul_right_injective hv (h.symm.trans h')

/-- VI_B 11.15: the weight of a semi-invariant is group-like: `Δ(χ) = χ ⊗ χ`. So it is a character of the group. -/
theorem IsSemiInvariant.comul_eq (hv : v ≠ 0) (h : IsSemiInvariant c v χ) : Coalgebra.comul (R := k) χ = χ ⊗ₜ[k] χ := by
  have h1 := c.assoc_rTensor_coact v
  have h' : c.coact v = v ⊗ₜ χ := h
  rw [h', LinearMap.rTensor_tmul, h', LinearMap.lTensor_tmul, TensorProduct.assoc_tmul] at h1
  exact (tmul_right_injective hv h1).symm

/-- VI_B 11.15: the weight has the value `1` at the unit. -/
theorem IsSemiInvariant.counit_eq (hv : v ≠ 0) (h : IsSemiInvariant c v χ) : Coalgebra.counit (R := k) χ = 1 := by
  have h1 := c.rid_lTensor_coact v
  have h' : c.coact v = v ⊗ₜ χ := h
  rw [h', LinearMap.lTensor_tmul, TensorProduct.rid_tmul] at h1
  refine smul_left_injective k hv ?_
  simpa using h1

/-- VI_B 11.15, (i) ⇔ (ii): the vector `v` is a semi-invariant iff for every algebra `S` and every point `g : A → S` the vector `g v = (id ⊗ g) δ(v)` is
of the form `v ⊗ f` with `f` in `S`. -/
theorem isSemiInvariant_iff_points :
    (∃ χ, IsSemiInvariant c v χ) ↔ ∀ (S : Type w) [CommRing S] [Algebra k S] (g : A →ₐ[k] S), ∃ f : S, g.toLinearMap.lTensor V (c.coact v) = v ⊗ₜ f := by
  constructor
  · rintro ⟨χ, hχ⟩ S _ _ g
    have h' : c.coact v = v ⊗ₜ χ := hχ
    exact ⟨g χ, by rw [h', LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply]⟩
  · intro h
    obtain ⟨f, hf⟩ := h A (AlgHom.id k A)
    refine ⟨f, ?_⟩
    rwa [AlgHom.toLinearMap_id, LinearMap.lTensor_id, LinearMap.id_apply] at hf

end SemiInvariant

end SGA.SGA3.ExposeVIB
