/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.SubHopf
import SGA.SGA3.ExposeVIA.FaithfullyFlatHopf
import SGA.SGA3.ExposeVIB.AffineQuotients
import SGA.SGA3.ExposeVIB.GroupsOverField

/-!
# SGA 3, Exposé VI_B, 11.13: affine groups over a field are limits of groups of finite type

Let `A` be the algebra of functions of an affine group `G` over a field `k`. We look at the finitely generated
subalgebras of `A` that are Hopf subalgebras (`IsAlgebraicSubalgebra`).

* They are the algebras of functions of affine groups of finite type (`IsAlgebraicSubalgebra.exists_hopfAlgebra`).
* Two of them are always contained in a third one (`exists_isAlgebraicSubalgebra_ge`), and every element of `A` is in
  one of them (VI_B 11.12).
* If `B ⊆ B'`, then `B'` is faithfully flat over `B` (`exists_transition`).
* `G` is the limit of these groups: a point of `G` is the same as a compatible family of points
  (`existsUnique_point`).

This is also VI_A 6.5 (i).
-/

universe u

open TensorProduct Coalgebra

namespace SGA.SGA3.ExposeVIB

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- A finitely generated subalgebra of `A` that is stable under the antipode, with `Δ(B) ⊆ B ⊗ B`. -/
structure IsAlgebraicSubalgebra (B : Subalgebra k A) : Prop where
  fg : B.FG
  comul_mem : ∀ b ∈ B, comul (R := k) b ∈ (HopfFlat.tensorInclusion B).range
  antipode_mem : ∀ b ∈ B, HopfAlgebra.antipode k b ∈ B

/-- VI_B 11.12: every element of `A` is in a finitely generated Hopf subalgebra. -/
theorem exists_isAlgebraicSubalgebra_mem (x : A) : ∃ B : Subalgebra k A, IsAlgebraicSubalgebra B ∧ x ∈ B := by
  obtain ⟨B, h₁, h₂, h₃, h₄⟩ := exists_fg_hopfSubalgebra_mem (k := k) x
  exact ⟨B, ⟨h₁, h₃, h₄⟩, h₂⟩

/-- VI_B 11.13: two finitely generated Hopf subalgebras are contained in a third one. -/
theorem exists_isAlgebraicSubalgebra_ge {B B' : Subalgebra k A} (h : IsAlgebraicSubalgebra B)
    (h' : IsAlgebraicSubalgebra B') : ∃ B'' : Subalgebra k A, IsAlgebraicSubalgebra B'' ∧ B ≤ B'' ∧ B' ≤ B'' := by
  obtain ⟨h₁, h₂⟩ := sup_stable h.comul_mem h'.comul_mem h.antipode_mem h'.antipode_mem
  exact ⟨B ⊔ B', ⟨h.fg.sup h'.fg, h₁, h₂⟩, le_sup_left, le_sup_right⟩

/-- VI_B 11.13: a finitely generated Hopf subalgebra is the algebra of an affine group of finite type. -/
theorem IsAlgebraicSubalgebra.exists_hopfAlgebra {B : Subalgebra k A} (h : IsAlgebraicSubalgebra B) :
    ∃ (C : Type u) (_ : CommRing C) (_ : HopfAlgebra k C) (f : C →ₐc[k] A),
      Function.Injective f ∧ Set.range f = B ∧ Algebra.FiniteType k C := by
  obtain ⟨C, _, _, f, hf, hr⟩ := HopfFlat.exists_hopfAlgebra_of_subalgebra B h.comul_mem h.antipode_mem
  refine ⟨C, inferInstance, inferInstance, f, hf, hr, ?_⟩
  have hB : (f : C →ₐ[k] A).range = B := SetLike.coe_injective hr
  have hfg : (f : C →ₐ[k] A).range.FG := hB ▸ h.fg
  have hft : Algebra.FiniteType k (f : C →ₐ[k] A).range := Subalgebra.fg_iff_finiteType _ |>.mp hfg
  exact hft.equiv (AlgEquiv.ofInjective (f : C →ₐ[k] A) hf).symm

section Transition

variable {C C' : Type u} [CommRing C] [HopfAlgebra k C] [CommRing C'] [HopfAlgebra k C']

/-- VI_B 11.13: the transition maps. Let `C` and `C'` be Hopf subalgebras of `A`, with `C` contained in `C'`. The
inclusion of `C` in `C'` is a homomorphism of Hopf algebras, and `C'` is faithfully flat over `C`. -/
theorem exists_transition (f : C →ₐc[k] A) (f' : C' →ₐc[k] A) (hf : Function.Injective f)
    (hf' : Function.Injective f') (hle : Set.range f ⊆ Set.range f') :
    ∃ g : C →ₐc[k] C', (∀ x, f' (g x) = f x) ∧ (g : C →+* C').FaithfullyFlat := by
  let e := AlgEquiv.ofInjective (f' : C' →ₐ[k] A) hf'
  let g₀ : C →ₐ[k] C' := e.symm.toAlgHom.comp ((f : C →ₐ[k] A).codRestrict (f' : C' →ₐ[k] A).range fun x ↦
    hle ⟨x, rfl⟩)
  have hg (x : C) : f' (g₀ x) = f x := congrArg Subtype.val (e.apply_symm_apply ⟨f x, hle ⟨x, rfl⟩⟩)
  have hinj : Function.Injective (TensorProduct.map (f' : C' →ₗ[k] A) (f' : C' →ₗ[k] A)) :=
    TensorProduct.map_injective_of_flat_flat _ _ hf' hf'
  have hcomp : (f' : C' →ₗ[k] A) ∘ₗ g₀.toLinearMap = (f : C →ₗ[k] A) := LinearMap.ext hg
  let g : C →ₐc[k] C' := BialgHom.ofAlgHom g₀
    (AlgHom.ext fun x ↦ by
      have h₁ : counit (R := k) (f' (g₀ x)) = counit (R := k) (g₀ x) := CoalgHomClass.counit_comp_apply f' (g₀ x)
      have h₂ : counit (R := k) (f x) = counit (R := k) x := CoalgHomClass.counit_comp_apply f x
      change counit (R := k) (g₀ x) = counit (R := k) x
      rw [← h₁, hg, h₂])
    (AlgHom.ext fun x ↦ hinj (by
      have h₁ : TensorProduct.map (f' : C' →ₗ[k] A) (f' : C' →ₗ[k] A) (comul (R := k) (g₀ x)) =
          comul (R := k) (f' (g₀ x)) := CoalgHomClass.map_comp_comul_apply f' (g₀ x)
      have h₂ : TensorProduct.map (f : C →ₗ[k] A) (f : C →ₗ[k] A) (comul (R := k) x) =
          comul (R := k) (f x) := CoalgHomClass.map_comp_comul_apply f x
      change TensorProduct.map (f' : C' →ₗ[k] A) (f' : C' →ₗ[k] A)
          (TensorProduct.map g₀.toLinearMap g₀.toLinearMap (comul (R := k) x)) =
        TensorProduct.map (f' : C' →ₗ[k] A) (f' : C' →ₗ[k] A) (comul (R := k) (g₀ x))
      rw [h₁, hg, ← h₂, ← LinearMap.comp_apply, ← TensorProduct.map_comp, hcomp]))
  refine ⟨g, hg, ExposeVIA.faithfullyFlat_of_injective g fun x y hxy ↦ hf ?_⟩
  rw [← hg, ← hg]
  exact congrArg f' hxy

end Transition

/-- VI_B 11.13: an affine group is the limit of the affine groups of finite type defined by the finitely generated
Hopf subalgebras. In terms of points with values in an algebra `R`: a compatible family of homomorphisms from these
subalgebras to `R` comes from exactly one homomorphism `A → R`. -/
theorem existsUnique_point {R : Type*} [CommRing R] [Algebra k R]
    (φ : ∀ B : Subalgebra k A, IsAlgebraicSubalgebra B → (B →ₐ[k] R))
    (hφ : ∀ (B B' : Subalgebra k A) (h : IsAlgebraicSubalgebra B) (h' : IsAlgebraicSubalgebra B') (hle : B ≤ B'),
      (φ B' h').comp (Subalgebra.inclusion hle) = φ B h) :
    ∃! ψ : A →ₐ[k] R, ∀ (B : Subalgebra k A) (h : IsAlgebraicSubalgebra B), ψ.comp B.val = φ B h := by
  let P := {B : Subalgebra k A // IsAlgebraicSubalgebra B}
  have : Nonempty P := by
    obtain ⟨B, h, -⟩ := exists_isAlgebraicSubalgebra_mem (k := k) (0 : A)
    exact ⟨⟨B, h⟩⟩
  have hdir : Directed (· ≤ ·) fun B : P ↦ B.1 := fun B B' ↦ by
    obtain ⟨B'', h, h₁, h₂⟩ := exists_isAlgebraicSubalgebra_ge B.2 B'.2
    exact ⟨⟨B'', h⟩, h₁, h₂⟩
  -- the value at `x` can be computed in any subalgebra that contains `x`
  have hval (B B' : P) (x : A) (hx : x ∈ B.1) (hx' : x ∈ B'.1) : φ B.1 B.2 ⟨x, hx⟩ = φ B'.1 B'.2 ⟨x, hx'⟩ := by
    obtain ⟨B'', h₁, h₂⟩ := hdir B B'
    rw [← hφ B.1 B''.1 B.2 B''.2 h₁, ← hφ B'.1 B''.1 B'.2 B''.2 h₂]
    rfl
  choose S hS hxS using exists_isAlgebraicSubalgebra_mem (k := k) (A := A)
  let v (x : A) : R := φ (S x) (hS x) ⟨x, hxS x⟩
  have hv (B : P) (x : A) (hx : x ∈ B.1) : v x = φ B.1 B.2 ⟨x, hx⟩ := hval ⟨S x, hS x⟩ B x (hxS x) hx
  have hpair (x y : A) : ∃ B : P, x ∈ B.1 ∧ y ∈ B.1 := by
    obtain ⟨B, h₁, h₂⟩ := hdir ⟨S x, hS x⟩ ⟨S y, hS y⟩
    exact ⟨B, h₁ (hxS x), h₂ (hxS y)⟩
  let ψ : A →ₐ[k] R :=
    { toFun := v
      map_one' := by
        rw [hv ⟨S 1, hS 1⟩ 1 (one_mem _)]
        exact map_one (φ (S 1) (hS 1))
      map_zero' := by
        rw [hv ⟨S 0, hS 0⟩ 0 (zero_mem _)]
        exact map_zero (φ (S 0) (hS 0))
      map_mul' x y := by
        obtain ⟨B, hx, hy⟩ := hpair x y
        rw [hv B x hx, hv B y hy, hv B _ (mul_mem hx hy)]
        exact map_mul (φ B.1 B.2) ⟨x, hx⟩ ⟨y, hy⟩
      map_add' x y := by
        obtain ⟨B, hx, hy⟩ := hpair x y
        rw [hv B x hx, hv B y hy, hv B _ (add_mem hx hy)]
        exact map_add (φ B.1 B.2) ⟨x, hx⟩ ⟨y, hy⟩
      commutes' a := by
        rw [hv ⟨S 1, hS 1⟩ _ (Subalgebra.algebraMap_mem _ a)]
        exact (φ (S 1) (hS 1)).commutes a }
  refine ⟨ψ, fun B h ↦ AlgHom.ext fun x ↦ hv ⟨B, h⟩ x.1 x.2, fun ψ' hψ' ↦ AlgHom.ext fun x ↦ ?_⟩
  exact congr($(hψ' (S x) (hS x)) ⟨x, hxS x⟩)

end SGA.SGA3.ExposeVIB
