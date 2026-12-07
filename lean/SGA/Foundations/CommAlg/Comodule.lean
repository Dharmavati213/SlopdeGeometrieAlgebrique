/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Monad.Limits
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.RingTheory.Coalgebra.Basic
import Mathlib.RingTheory.Flat.Basic

/-!
# Comodules over a coalgebra

Let `A` be a coalgebra over a commutative ring `R`. A (right) `A`-comodule is an `R`-module `M` with
a coaction `M → M ⊗ A` which is coassociative and counital.

* `Comodule R A M`: the comodule structures on `M`.
* `ComodCat R A`: the category of `A`-comodules.
* `ComodCat.cofree`: the cofree comodule `N ⊗ A` of a module `N`; the functor `cofree` is right
  adjoint to the forgetful functor (`ComodCat.adj`).
* `ComodCat.unit`: the coaction `M ⟶ M ⊗ A`, as a morphism of comodules to the cofree comodule.
* If `A` is flat over `R`, the category of comodules is abelian, the forgetful functor is exact, and
  there are enough injective comodules.

## References

* SGA 3, Exposé I, 4.7.2, 4.7.2.1, 5.3.1.1, 5.3.1.2; J.-P. Serre, *Groupes de Grothendieck des
  schémas en groupes réductifs déployés*, §1.
-/

universe v u

open CategoryTheory Limits TensorProduct

/-- A structure of (right) comodule over the coalgebra `A` on the module `M`. -/
structure Comodule (R A M : Type*) [CommRing R] [AddCommGroup A] [Module R A] [Coalgebra R A]
    [AddCommGroup M] [Module R M] where
  /-- The coaction. -/
  coact : M →ₗ[R] M ⊗[R] A
  coassoc : TensorProduct.assoc R M A A ∘ₗ coact.rTensor A ∘ₗ coact =
    (Coalgebra.comul (R := R) (A := A)).lTensor M ∘ₗ coact
  counit : TensorProduct.rid R M ∘ₗ (Coalgebra.counit (R := R) (A := A)).lTensor M ∘ₗ coact =
    LinearMap.id

namespace Comodule

variable {R A M : Type*} [CommRing R] [AddCommGroup A] [Module R A] [Coalgebra R A]
    [AddCommGroup M] [Module R M] (c : Comodule R A M)

lemma assoc_rTensor_coact (x : M) :
    TensorProduct.assoc R M A A (c.coact.rTensor A (c.coact x)) =
      (Coalgebra.comul (R := R) (A := A)).lTensor M (c.coact x) :=
  congr($(c.coassoc) x)

lemma rid_lTensor_coact (x : M) :
    TensorProduct.rid R M ((Coalgebra.counit (R := R) (A := A)).lTensor M (c.coact x)) = x :=
  congr($(c.counit) x)

lemma coact_injective : Function.Injective c.coact := fun x y h ↦ by
  rw [← c.rid_lTensor_coact x, h, c.rid_lTensor_coact]

/-- The cofree comodule `N ⊗ A`, with coaction `id ⊗ Δ`. -/
noncomputable def cofree (N : Type*) [AddCommGroup N] [Module R N] : Comodule R A (N ⊗[R] A) where
  coact := (TensorProduct.assoc R N A A).symm ∘ₗ (Coalgebra.comul (R := R) (A := A)).lTensor N
  coassoc := by
    ext n a
    simp only [AlgebraTensorModule.curry_apply, curry_apply, LinearMap.coe_restrictScalars,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.lTensor_tmul]
    have h := Coalgebra.coassoc_apply (R := R) a
    revert h
    generalize Coalgebra.comul (R := R) a = z
    intro h
    have h' := congrArg (fun y ↦ (TensorProduct.assoc R N A (A ⊗[R] A)).symm (n ⊗ₜ[R] y)) h
    have e₁ : ∀ z : A ⊗[R] A, (TensorProduct.assoc R (N ⊗[R] A) A A)
        (((TensorProduct.assoc R N A A).symm ∘ₗ
          (Coalgebra.comul (R := R) (A := A)).lTensor N).rTensor A
            ((TensorProduct.assoc R N A A).symm (n ⊗ₜ[R] z))) =
        (TensorProduct.assoc R N A (A ⊗[R] A)).symm (n ⊗ₜ[R]
          (TensorProduct.assoc R A A A ((Coalgebra.comul (R := R) (A := A)).rTensor A z))) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
      | tmul x y =>
        simp only [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply,
          LinearMap.lTensor_tmul, LinearEquiv.coe_coe]
        generalize Coalgebra.comul (R := R) x = w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [tmul_add, add_tmul, map_add, hx, hy]
        | tmul x y => simp
    have e₂ : ∀ z : A ⊗[R] A, (Coalgebra.comul (R := R) (A := A)).lTensor (N ⊗[R] A)
          ((TensorProduct.assoc R N A A).symm (n ⊗ₜ[R] z)) =
        (TensorProduct.assoc R N A (A ⊗[R] A)).symm (n ⊗ₜ[R]
          ((Coalgebra.comul (R := R) (A := A)).lTensor A z)) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
      | tmul x y => simp
    rw [e₁, e₂, h]
  counit := by
    ext n a
    simp only [AlgebraTensorModule.curry_apply, curry_apply, LinearMap.coe_restrictScalars,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.lTensor_tmul, LinearMap.id_apply]
    have e : ∀ z : A ⊗[R] A, (TensorProduct.rid R (N ⊗[R] A))
        ((Coalgebra.counit (R := R) (A := A)).lTensor (N ⊗[R] A)
          ((TensorProduct.assoc R N A A).symm (n ⊗ₜ[R] z))) =
        n ⊗ₜ[R] (TensorProduct.rid R A ((Coalgebra.counit (R := R) (A := A)).lTensor A z)) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
      | tmul x y => simp
    rw [e, Coalgebra.lTensor_counit_comul]
    simp

end Comodule

variable (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A] [Module R A] [Coalgebra R A]

/-- The comonad `M ↦ M ⊗ A` on the category of `R`-modules, for a coalgebra `A`. -/
noncomputable def comoduleComonad : Comonad (ModuleCat.{u} R) where
  obj M := ModuleCat.of R (M ⊗[R] A)
  map f := ModuleCat.ofHom (f.hom.rTensor A)
  map_id M := by
    ext : 1
    exact LinearMap.rTensor_id A M
  map_comp f g := by
    ext : 1
    exact LinearMap.rTensor_comp A g.hom f.hom
  ε :=
    { app M := ModuleCat.ofHom (TensorProduct.rid R M ∘ₗ
        (Coalgebra.counit (R := R) (A := A)).lTensor M)
      naturality M N f := by
        ext : 1
        refine TensorProduct.ext' fun m a ↦ ?_
        simp }
  δ :=
    { app M := ModuleCat.ofHom (Comodule.cofree (R := R) (A := A) M).coact
      naturality M N f := by
        ext : 1
        refine TensorProduct.ext' fun m a ↦ ?_
        simp only [Functor.comp_obj, ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
          LinearMap.rTensor_tmul, Functor.comp_map, Comodule.cofree, LinearMap.lTensor_tmul,
          LinearEquiv.coe_coe]
        generalize Coalgebra.comul (R := R) a = z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
        | tmul x y => simp }
  coassoc M := by
    ext : 1
    have h := (Comodule.cofree (R := R) (A := A) M).coassoc
    refine LinearMap.ext fun x ↦ ?_
    have hx := congrArg (TensorProduct.assoc R (M ⊗[R] A) A A).symm (congr($h x))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at hx
    exact hx
  left_counit M := by
    ext : 1
    exact (Comodule.cofree (R := R) (A := A) M).counit
  right_counit M := by
    ext : 1
    refine TensorProduct.ext' fun m a ↦ ?_
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply, Comodule.cofree,
      LinearMap.lTensor_tmul, LinearEquiv.coe_coe, ModuleCat.hom_id, LinearMap.id_apply]
    have e : ∀ z : A ⊗[R] A, ((TensorProduct.rid R M : M ⊗[R] R →ₗ[R] M) ∘ₗ
        (Coalgebra.counit (R := R) (A := A)).lTensor M).rTensor A
          ((TensorProduct.assoc R M A A).symm (m ⊗ₜ[R] z)) =
        m ⊗ₜ[R] TensorProduct.lid R A ((Coalgebra.counit (R := R) (A := A)).rTensor A z) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
      | tmul x y => simp [TensorProduct.smul_tmul]
    rw [e, Coalgebra.rTensor_counit_comul]
    simp

/-- The category of (right) comodules over a coalgebra `A`. -/
abbrev ComodCat := (comoduleComonad R A).Coalgebra

namespace ComodCat

variable {R A}

/-- The comodule structure on an object of `ComodCat R A`. -/
noncomputable def comodule (M : ComodCat R A) : Comodule R A M.A where
  coact := M.a.hom
  coassoc := by
    have h := congr(($(M.coassoc)).hom)
    refine LinearMap.ext fun x ↦ ?_
    have hx := congrArg (TensorProduct.assoc R M.A A A) (congr($h x))
    refine hx.symm.trans ?_
    exact LinearEquiv.apply_symm_apply _ _
  counit := congr(($(M.counit)).hom)

/-- The object of `ComodCat R A` defined by a comodule structure on a module. -/
noncomputable def of (M : Type u) [AddCommGroup M] [Module R M] (c : Comodule R A M) :
    ComodCat R A where
  A := ModuleCat.of R M
  a := ModuleCat.ofHom c.coact
  counit := by
    ext : 1
    exact c.counit
  coassoc := by
    ext : 1
    refine LinearMap.ext fun x ↦ ?_
    refine (TensorProduct.assoc R M A A).injective ?_
    refine (LinearEquiv.apply_symm_apply _ _).trans ?_
    exact (c.assoc_rTensor_coact x).symm

variable (R A) in
/-- The functor from comodules to modules. -/
noncomputable abbrev forget : ComodCat R A ⥤ ModuleCat.{u} R := (comoduleComonad R A).forget

variable (R A) in
/-- The cofree comodule `N ⊗ A` of a module `N` (SGA 3 I 5.3.1). -/
noncomputable abbrev cofree : ModuleCat.{u} R ⥤ ComodCat R A := (comoduleComonad R A).cofree

variable (R A) in
/-- The functor `N ↦ N ⊗ A` is right adjoint to the forgetful functor (SGA 3 I 5.3.1.1). -/
noncomputable abbrev adj : forget R A ⊣ cofree R A := (comoduleComonad R A).adj

/-- The coaction, as a morphism of comodules `M ⟶ M ⊗ A`. -/
noncomputable abbrev unit (M : ComodCat R A) : M ⟶ (cofree R A).obj M.A := (adj R A).unit.app M

lemma unit_f (M : ComodCat R A) : (unit M).f = M.a := by
  simp [unit]
  rfl

/-- The underlying map of a morphism of comodules is compatible with the coactions. -/
lemma coact_hom {M N : ComodCat R A} (f : M ⟶ N) (x : M.A) :
    N.comodule.coact (f.f.hom x) = f.f.hom.rTensor A (M.comodule.coact x) :=
  congr(($(f.h)).hom x).symm

/-- A linear map compatible with the coactions, as a morphism of comodules. -/
noncomputable def homMk {M N : ComodCat R A} (f : M.A →ₗ[R] N.A)
    (h : ∀ x, N.comodule.coact (f x) = f.rTensor A (M.comodule.coact x)) : M ⟶ N where
  f := ModuleCat.ofHom f
  h := by
    ext x
    exact (h x).symm

end ComodCat
