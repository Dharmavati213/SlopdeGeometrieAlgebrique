/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIIA.LiePAlgebras
import Mathlib.RingTheory.Bialgebra.TensorProduct


/-!
# SGA 3, Exposé VII_A, 6.1: the Lie `p`-algebra of an affine group, at every `T`

Let `A` be a commutative Hopf algebra over `R` and `B` a commutative `R`-algebra of
characteristic `p`.

* `pointDerivationsLie`, `pointDerivationsPStructure`: the derivations `A → B` at the unit are a
  Lie subalgebra of the convolution algebra, stable under the `p`-th power
  (`pow_mem_pointDerivationsLie`), hence a Lie `p`-algebra over `B`. Proof: `D` is a derivation at
  the unit iff `D ∘ μ = ε ⊗ D + D ⊗ ε` in the convolution algebra of `A ⊗ A`. The three maps
  `D ↦ D ∘ μ`, `ε ⊗ -`, `- ⊗ ε` are ring homomorphisms, and `ε ⊗ D` commutes with `D ⊗ ε`.
* `liePStructureAt`: for every `T` with `O(T)` of characteristic `p`, `Lie(G)(T)` is a Lie
  `p`-algebra over `O(T)`, transported by `x ↦ D_x` (`lieEquiv`, `pointDerivation_bracket`). The
  symbolic `p`-th power is the `p`-th convolution power (`pointDerivation_liePStructureAt_pow`).
  At the base it is `liePStructure` (`liePStructureAt_pow_eq`).
* `lieRestrict_pow`: functoriality in `T`: restriction along `T' ⟶ T` commutes with the symbolic
  `p`-th powers.

SGA states 6.1 for every group scheme, by the sheaf `U(G)`; here `G` is affine over `R`.
-/

open CategoryTheory Opposite LieAlgebra TensorProduct Coalgebra WithConv SquareZero AffineLie

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

universe u v w

namespace SGA.SGA3.ExposeVIIA

section Convolution

variable (R A B : Type*) [CommRing R] [CommRing A] [Bialgebra R A] [CommRing B] [Algebra R B]

/-- Composition with the product `A ⊗ A → A`: a ring homomorphism of convolution algebras, since
the product is a homomorphism of coalgebras. -/
noncomputable def mulPull : WithConv (A →ₗ[R] B) →+* WithConv (A ⊗[R] A →ₗ[R] B) where
  toFun f := toConv (f.ofConv ∘ₗ LinearMap.mul' R A)
  map_one' := by
    ext a b
    simp [mul_comm]
  map_mul' f g := by
    have := LinearMap.convMul_comp_coalgHom_distrib f g (Bialgebra.mulCoalgHom R A)
    exact ofConv_injective this
  map_zero' := rfl
  map_add' f g := by
    ext a b
    rfl

variable {R A B} in
/-- `φ ⊗ ψ : a ⊗ b ↦ φ(a) ψ(b)`. -/
noncomputable def tensorConv (φ ψ : WithConv (A →ₗ[R] B)) : WithConv (A ⊗[R] A →ₗ[R] B) :=
  toConv (LinearMap.mul' R B ∘ₗ TensorProduct.map φ.ofConv ψ.ofConv)

variable {R A B}

lemma tensorConv_apply (φ ψ : WithConv (A →ₗ[R] B)) (a b : A) :
    tensorConv φ ψ (a ⊗ₜ b) = φ a * ψ b := rfl

lemma tensorConv_mul (φ ψ φ' ψ' : WithConv (A →ₗ[R] B)) :
    tensorConv φ ψ * tensorConv φ' ψ' = tensorConv (φ * φ') (ψ * ψ') := by
  have h := LinearMap.algHom_comp_convMul_distrib (Algebra.TensorProduct.lmul' R (S := B))
    (toConv (TensorProduct.map φ.ofConv ψ.ofConv))
    (toConv (TensorProduct.map φ'.ofConv ψ'.ofConv))
  rw [TensorProduct.map_convMul_map] at h
  exact ofConv_injective h.symm

lemma tensorConv_one : tensorConv (1 : WithConv (A →ₗ[R] B)) 1 = 1 := by
  ext a b
  simp [tensorConv_apply, mul_comm]

variable (R A B) in
/-- `φ ↦ ε ⊗ φ`, a ring homomorphism of convolution algebras. -/
noncomputable def leftInc : WithConv (A →ₗ[R] B) →+* WithConv (A ⊗[R] A →ₗ[R] B) where
  toFun φ := tensorConv 1 φ
  map_one' := tensorConv_one
  map_mul' φ ψ := by rw [tensorConv_mul, one_mul]
  map_zero' := by
    ext a b
    simp [tensorConv_apply]
  map_add' φ ψ := by
    ext a b
    simp [tensorConv_apply, mul_add]

variable (R A B) in
/-- `φ ↦ φ ⊗ ε`, a ring homomorphism of convolution algebras. -/
noncomputable def rightInc : WithConv (A →ₗ[R] B) →+* WithConv (A ⊗[R] A →ₗ[R] B) where
  toFun φ := tensorConv φ 1
  map_one' := tensorConv_one
  map_mul' φ ψ := by rw [tensorConv_mul, one_mul]
  map_zero' := by
    ext a b
    simp [tensorConv_apply]
  map_add' φ ψ := by
    ext a b
    simp [tensorConv_apply, add_mul]

/-- The images of `leftInc` and `rightInc` commute. -/
lemma leftInc_mul_rightInc (φ ψ : WithConv (A →ₗ[R] B)) :
    leftInc R A B φ * rightInc R A B ψ = rightInc R A B ψ * leftInc R A B φ := by
  change tensorConv 1 φ * tensorConv ψ 1 = tensorConv ψ 1 * tensorConv 1 φ
  rw [tensorConv_mul, tensorConv_mul, one_mul, mul_one, one_mul, mul_one]

/-- `D` is a derivation at the unit iff `D ∘ μ = ε ⊗ D + D ⊗ ε`. -/
lemma ofConv_mem_pointDerivations_iff (D : WithConv (A →ₗ[R] B)) :
    D.ofConv ∈ pointDerivations R A B ↔
      mulPull R A B D = leftInc R A B D + rightInc R A B D := by
  constructor
  · intro h
    ext a b
    change D (a * b) = algebraMap R B (counit a) * D b + D a * algebraMap R B (counit b)
    rw [show D (a * b) = D.ofConv (a * b) from rfl, h a b, mul_comm (D a)]
  · intro h a b
    have := congr($h (a ⊗ₜ b))
    change D (a * b) = algebraMap R B (counit a) * D b + D a * algebraMap R B (counit b) at this
    rw [mul_comm (D a)] at this
    exact this

variable (R A B) in
/-- The derivations at the unit, as a Lie subalgebra of the convolution algebra: the bracket is
the commutator `D * E - E * D`. -/
def pointDerivationsLie : LieSubalgebra B (WithConv (A →ₗ[R] B)) where
  carrier := {D | D.ofConv ∈ pointDerivations R A B}
  add_mem' hD hE := (pointDerivations R A B).add_mem hD hE
  zero_mem' := (pointDerivations R A B).zero_mem
  smul_mem' c _ hD := (pointDerivations R A B).smul_mem c hD
  lie_mem' {D E} hD hE := by
    change _ ∈ pointDerivations R A B at hD hE ⊢
    rw [ofConv_mem_pointDerivations_iff] at hD hE ⊢
    rw [LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul, hD, hE, map_sub, map_mul,
      map_mul, map_sub, map_mul, map_mul]
    have c₁ := leftInc_mul_rightInc D E
    have c₂ := leftInc_mul_rightInc E D
    simp only [add_mul, mul_add]
    rw [c₁, c₂]
    abel

lemma mem_pointDerivationsLie_iff (D : WithConv (A →ₗ[R] B)) :
    D ∈ pointDerivationsLie R A B ↔ D.ofConv ∈ pointDerivations R A B := Iff.rfl

variable {p : ℕ} [CharP B p] [Fact p.Prime]

/-- **VII_A 6.1**: the `p`-th convolution power of a derivation at the unit is a derivation at the
unit. -/
theorem pow_mem_pointDerivationsLie {D : WithConv (A →ₗ[R] B)}
    (hD : D ∈ pointDerivationsLie R A B) : D ^ p ∈ pointDerivationsLie R A B := by
  rw [mem_pointDerivationsLie_iff, ofConv_mem_pointDerivations_iff] at hD ⊢
  rw [map_pow, hD, map_pow, map_pow]
  have hc : Commute (leftInc R A B D) (rightInc R A B D) := leftInc_mul_rightInc D D
  have hinj : Function.Injective (algebraMap B (WithConv (A ⊗[R] A →ₗ[R] B))) := by
    intro c c' h
    simpa using congr($h ((1 : A) ⊗ₜ[R] (1 : A)))
  have := charP_of_injective_algebraMap hinj p
  exact add_pow_char_of_commute _ hc

variable {B' : Type*} [CommRing B'] [Algebra R B'] in
/-- Composition with a homomorphism of algebras `B → B'`, a ring homomorphism of convolution
algebras. -/
noncomputable def algHomConv (h : B →ₐ[R] B') :
    WithConv (A →ₗ[R] B) →+* WithConv (A →ₗ[R] B') where
  toFun φ := toConv (h.toLinearMap ∘ₗ φ.ofConv)
  map_one' := by
    ext a
    simp
  map_mul' φ ψ := ofConv_injective (LinearMap.algHom_comp_convMul_distrib h φ ψ)
  map_zero' := by
    ext a
    simp
  map_add' φ ψ := by
    ext a
    simp

variable (R A B p) in
/-- **VII_A 6.1**: the derivations at the unit with values in a ring `B` of characteristic `p`
form a Lie `p`-algebra over `B`; the symbolic `p`-th power is the `p`-th convolution power. -/
noncomputable def pointDerivationsPStructure : PStructure B p (pointDerivationsLie R A B) :=
  PStructure.ofLieSubalgebra (associativePStructure B p _) _ fun _ hD ↦
    pow_mem_pointDerivationsLie hD

lemma pointDerivationsPStructure_pow (D : pointDerivationsLie R A B) :
    ((pointDerivationsPStructure R A B p).pow D).1 = D.1 ^ p := rfl

end Convolution

section LieAffine

variable {C : Type u} [Category.{v} C] {R A : Type w} [CommRing R] [CommRing A] [HopfAlgebra R A]
  {O : Cᵒᵖ ⥤ CommRingCat.{w}} [OverRing R O] {T : C} [SquareZero O] [IsSplit O]
  [VeryGoodGroup O (affinePoints R A O)]

/-- `x ↦ D_x`, an additive isomorphism from `Lie(G)(T)` to the derivations at the unit with values
in `O(T)`, in the convolution algebra. -/
noncomputable def lieAddEquivConv :
    Lie O (affinePoints R A O) T (O.obj (op T)) ≃+ pointDerivationsLie R A (O.obj (op T)) :=
  lieEquiv.toAddEquiv.trans
    { toFun D := ⟨toConv D.1, D.2⟩
      invFun D := ⟨D.1.ofConv, D.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }

lemma lieAddEquivConv_apply (x : Lie O (affinePoints R A O) T (O.obj (op T))) :
    (lieAddEquivConv x).1 = toConv (pointDerivation x).1 := rfl

variable (p : ℕ) [CharP (O.obj (op T)) p] [Fact p.Prime]

/-- **VII_A 6.1**, at every `T`: let `G` be an affine group over `R`, and `T` with `O(T)` of
characteristic `p`. Then `Lie(G)(T)` is a Lie `p`-algebra over `O(T)`: the symbolic `p`-th power
of `x` is the element whose derivation `D_x^(p)` is the `p`-th convolution power of `D_x`. -/
noncomputable def liePStructureAt :
    PStructure (O.obj (op T)) p (Lie O (affinePoints R A O) T (O.obj (op T))) :=
  transportPStructure (RingEquiv.refl _) lieAddEquivConv
    (fun r x ↦ by
      ext1
      change toConv (lieEquiv (r • x)).1 = r • toConv (lieEquiv x).1
      rw [map_smul]
      rfl)
    (fun x y ↦ by
      ext1
      change toConv (pointDerivation ⁅x, y⁆).1 =
        ⁅toConv (pointDerivation x).1, toConv (pointDerivation y).1⁆
      rw [pointDerivation_bracket, LieRing.of_associative_ring_bracket])
    (pointDerivationsPStructure R A (O.obj (op T)) p)

/-- The derivation of the symbolic `p`-th power is the `p`-th convolution power. -/
theorem pointDerivation_liePStructureAt_pow (x : Lie O (affinePoints R A O) T (O.obj (op T))) :
    (pointDerivation ((liePStructureAt (A := A) p).pow x)).1 =
      ((toConv (pointDerivation x).1) ^ p).ofConv := by
  have h : lieAddEquivConv ((liePStructureAt (A := A) p).pow x) =
      (pointDerivationsPStructure R A (O.obj (op T)) p).pow (lieAddEquivConv x) :=
    AddEquiv.apply_symm_apply _ _
  exact congrArg (fun D : pointDerivationsLie R A (O.obj (op T)) ↦ D.1.ofConv) h

/-- At the base, `O(T) = R`, the symbolic `p`-th power is that of `liePStructure`. -/
theorem liePStructureAt_pow_eq (e : R ≃ₐ[R] O.obj (op T)) [CharP R p]
    (x : Lie O (affinePoints R A O) T (O.obj (op T))) :
    (liePStructureAt (A := A) p).pow x = (liePStructure e p).pow x := by
  refine pointDerivation_injective (Subtype.ext ?_)
  have h := pointDerivation_pow (A := A) e p x
  have inj : Function.Injective fun D : A →ₗ[R] O.obj (op T) ↦ e.symm.toLinearMap ∘ₗ D := by
    intro D E hDE
    ext a
    simpa using congr($hDE a)
  refine inj ?_
  change e.symm.toLinearMap ∘ₗ _ = (pointDerivationsBase _ e (pointDerivation _)).1
  rw [h, pointDerivation_liePStructureAt_pow]
  change (algHomConv e.symm.toAlgHom (toConv (pointDerivation x).1 ^ p)).ofConv = _
  rw [map_pow]
  rfl

variable {T' : C}

/-- The restriction `Lie(G)(T) → Lie(G)(T')` along `f : T' ⟶ T`. -/
noncomputable def lieRestrict (f : T' ⟶ T) :
    Lie O (affinePoints R A O) T (O.obj (op T)) →+ Lie O (affinePoints R A O) T' (O.obj (op T')) :=
  Lie.restrict f (res O f).toAddMonoidHom fun a m ↦ by
    simp only [smul_eq_mul, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, map_mul]

omit [VeryGoodGroup O (affinePoints R A O)] in
/-- The derivation of the restriction of `x` is `D_x` followed by the restriction. -/
lemma pointDerivation_lieRestrict (f : T' ⟶ T) (x : Lie O (affinePoints R A O) T (O.obj (op T))) :
    (pointDerivation (lieRestrict f x)).1 = (resAlgHom f).toLinearMap ∘ₗ (pointDerivation x).1 := by
  ext a
  refine pointDerivationFun_eq ?_
  change ringMap (gres (affinePoints R A O) _ x.val) a = _
  rw [ringMap_gres, ringMap_val, map_add, res_algebraMap, res_map_coord]
  rfl

/-- **VII_A 6.1**, functoriality in the base: the restriction `Lie(G)(T) → Lie(G)(T')` along
`f : T' ⟶ T` commutes with the symbolic `p`-th powers. -/
theorem lieRestrict_pow (f : T' ⟶ T) [CharP (O.obj (op T')) p]
    (x : Lie O (affinePoints R A O) T (O.obj (op T))) :
    lieRestrict f ((liePStructureAt (A := A) (T := T) p).pow x) =
      (liePStructureAt (A := A) (T := T') p).pow (lieRestrict f x) := by
  refine pointDerivation_injective (Subtype.ext ?_)
  rw [pointDerivation_lieRestrict, pointDerivation_liePStructureAt_pow,
    pointDerivation_liePStructureAt_pow, pointDerivation_lieRestrict]
  change (algHomConv (resAlgHom f) (toConv (pointDerivation x).1 ^ p)).ofConv = _
  rw [map_pow]
  rfl

end LieAffine

end SGA.SGA3.ExposeVIIA
