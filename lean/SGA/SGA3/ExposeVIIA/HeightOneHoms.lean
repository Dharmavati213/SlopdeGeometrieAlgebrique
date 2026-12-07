/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIX.Integral
import SGA.SGA3.ExposeVIIA.HeightOneGroups

/-!
# SGA 3, Exposé VII_A, 7.2: homomorphisms from `G_p(L)` to an affine group

Let `R` be a ring of characteristic `p`, `L` a Lie `p`-algebra over `R`, free of finite rank, and `B` a commutative Hopf algebra over `R`. The Lie
algebra of `Spec B` is the module of derivations of `B` at the unit. It is a part of the algebra `HopfDual R B` of linear forms on `B`, with the
convolution product, and it is stable under commutators and `p`-th powers (6.1).

* `LieHom p L B`: the homomorphisms of Lie `p`-algebras from `L` to the Lie algebra of `Spec B`.
* `bialgHomEquivLie`: the homomorphisms of bialgebras from `B` to the functions on `G_p(L)` are the homomorphisms from `L` to the Lie algebra of
  `Spec B`.
* `homEquivLie`: 7.2 (i), for affine groups over an affine base: `Hom(G_p(L), Spec B) = Hom_p(L, Lie (Spec B))`.

SGA: `L` is locally free over any base, and `G` is any group scheme (or one of two other kinds of functors).
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open TensorProduct LieAlgebra LieAlgebra.PBW Coalgebra

namespace SGA.SGA3.ExposeVIIA

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local instance] hopfAlgebra

section Algebra

variable {R : Type*} [CommRing R] {p : ℕ} [CharP R p] [Fact p.Prime] {L : Type*} [LieRing L] [LieAlgebra R L] (P : PStructure R p L)
variable (B : Type*) [CommRing B] [Bialgebra R B]

/-- The homomorphisms of Lie `p`-algebras from `L` to the Lie algebra of `Spec B`: the homomorphisms of Lie algebras to the algebra of linear forms
on `B`, with values in the derivations at the unit, which send symbolic powers to `p`-th powers. -/
structure PLieHom where
  /-- The map. -/
  toLieHom : L →ₗ⁅R⁆ HopfDual R B
  mem (x : L) : HopfDual.toDual (toLieHom x) ∈ pointDerivations R B R
  map_pow (x : L) : toLieHom (P.pow x) = toLieHom x ^ p

variable {P B}

omit [Fact p.Prime] in
lemma PLieHom.ext {φ ψ : PLieHom P B} (h : ∀ x b, (φ.toLieHom x) b = (ψ.toLieHom x) b) : φ = ψ := by
  obtain ⟨φ, _, _⟩ := φ
  obtain ⟨ψ, _, _⟩ := ψ
  congr
  exact LieHom.ext fun x ↦ HopfDual.ext fun b ↦ h x b

omit [Fact p.Prime] in
lemma PLieHom.map_mul (φ : PLieHom P B) (x : L) (b c : B) :
    (φ.toLieHom x) (b * c) = Coalgebra.counit (R := R) b * (φ.toLieHom x) c + Coalgebra.counit (R := R) c * (φ.toLieHom x) b := φ.mem x b c

omit [Fact p.Prime] in
lemma PLieHom.apply_one (φ : PLieHom P B) (x : L) : (φ.toLieHom x) 1 = 0 := by
  have h := φ.map_mul x 1 1
  rw [mul_one, Bialgebra.counit_one, one_mul] at h
  exact left_eq_add.mp h

/-- The homomorphism of algebras from `U_p(L)` to the linear forms on `B`. -/
noncomputable def PLieHom.lift (φ : PLieHom P B) : P.RestrictedEnvelopingAlgebra →ₐ[R] HopfDual R B := P.lift φ.toLieHom φ.map_pow

lemma PLieHom.lift_j (φ : PLieHom P B) (x : L) : φ.lift (P.j x) = φ.toLieHom x := P.lift_j _ _ x

/-- The homomorphism of algebras from `U_p(L) ⊗ U_p(L)`. -/
noncomputable def PLieHom.lift₂ (φ : PLieHom P B) : P.RestrictedEnvelopingAlgebra ⊗[R] P.RestrictedEnvelopingAlgebra →ₐ[R]
    HopfDual R B ⊗[R] HopfDual R B := Algebra.TensorProduct.map φ.lift φ.lift

lemma PLieHom.lift_apply_one (φ : PLieHom P B) (u : P.RestrictedEnvelopingAlgebra) : (φ.lift u) 1 = Coalgebra.counit (R := R) u := by
  let W : Submodule R P.RestrictedEnvelopingAlgebra := LinearMap.eqLocus ((HopfDual.evalAt (R := R) (1 : B)).comp φ.lift.toLinearMap) (Coalgebra.counit (R := R))
  refine mem_of_left P (W := W) ?_ (fun x v _ ↦ ?_) u
  · change (φ.lift 1) 1 = Coalgebra.counit (R := R) (1 : P.RestrictedEnvelopingAlgebra)
    rw [map_one φ.lift, HopfDual.one_apply, Bialgebra.counit_one, Bialgebra.counit_one]
  · change (φ.lift (P.j x * v)) 1 = Coalgebra.counit (R := R) (P.j x * v)
    rw [_root_.map_mul φ.lift, Bialgebra.counit_mul, counit_j', zero_mul, HopfDual.mul_apply_repr _ _ HopfDual.oneRepr]
    refine (Finset.sum_singleton _ _).trans ?_
    change (φ.lift (P.j x)) 1 * (φ.lift v) 1 = 0
    rw [φ.lift_j, φ.apply_one, zero_mul]

/-- The value of `u ∈ U_p(L)` at a product, in terms of the comultiplication of `u`. -/
lemma PLieHom.lift_apply_mul (φ : PLieHom P B) (u : P.RestrictedEnvelopingAlgebra) (b c : B) :
    (φ.lift u) (b * c) = HopfDual.eval₂ b c (φ.lift₂ (Coalgebra.comul (R := R) u)) := by
  let W : Submodule R P.RestrictedEnvelopingAlgebra :=
    { carrier := {u | ∀ b c : B, (φ.lift u) (b * c) = HopfDual.eval₂ b c (φ.lift₂ (Coalgebra.comul (R := R) u))}
      add_mem' := fun {u v} hu hv b c ↦ by
        rw [map_add, HopfDual.add_apply, hu, hv, map_add, map_add, map_add]
      zero_mem' := fun b c ↦ by
        rw [map_zero, map_zero, map_zero, map_zero]
        rfl
      smul_mem' := fun r u hu b c ↦ by
        rw [map_smul, HopfDual.smul_apply, hu, map_smul, map_smul, map_smul, smul_eq_mul] }
  refine mem_of_left P (W := W) (fun b c ↦ ?_) (fun x v hv b c ↦ ?_) u b c
  · rw [map_one φ.lift, HopfDual.one_apply, Bialgebra.counit_mul, Bialgebra.comul_one, map_one φ.lift₂, Algebra.TensorProduct.one_def, HopfDual.eval₂_tmul,
      HopfDual.one_apply, HopfDual.one_apply]
  · let r := Coalgebra.Repr.arbitrary R b
    let r' := Coalgebra.Repr.arbitrary R c
    have e1 : φ.lift₂ (Coalgebra.comul (R := R) (P.j x * v)) = (φ.toLieHom x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] φ.toLieHom x) * φ.lift₂ (Coalgebra.comul (R := R) v) := by
      rw [Bialgebra.comul_mul, _root_.map_mul, comul_j', map_add]
      change (φ.lift (P.j x) ⊗ₜ[R] φ.lift 1 + φ.lift 1 ⊗ₜ[R] φ.lift (P.j x)) * _ = _
      rw [map_one, φ.lift_j]
    rw [e1, HopfDual.eval₂_mul r r', _root_.map_mul φ.lift, φ.lift_j, HopfDual.mul_apply_repr _ _ (HopfDual.mulRepr r r')]
    refine (Finset.sum_product _ _ _).trans ?_
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hv' : (φ.lift v) (r.right i * r'.right j) = HopfDual.eval₂ (r.right i) (r'.right j) (φ.lift₂ (Coalgebra.comul (R := R) v)) := hv _ _
    change (φ.toLieHom x) (r.left i * r'.left j) * (φ.lift v) (r.right i * r'.right j) = _
    rw [hv', φ.map_mul, map_add, HopfDual.eval₂_tmul, HopfDual.eval₂_tmul, HopfDual.one_apply, HopfDual.one_apply]
    ring

variable [Module.Free R L] [Module.Finite R L]

/-- The transpose of `U_p(L) → HopfDual R B`, as a linear map from `B` to the functions on `G_p(L)`. -/
noncomputable def PLieHom.transpose (φ : PLieHom P B) : B →ₗ[R] Functions P where
  toFun b := HopfDual.toDual.symm ((HopfDual.evalAt b).comp φ.lift.toLinearMap)
  map_add' b c := HopfDual.ext fun u ↦ HopfDual.map_add (φ.lift u) b c
  map_smul' r b := HopfDual.ext fun u ↦ HopfDual.map_smul (φ.lift u) r b

omit [Module.Free R L] [Module.Finite R L] in
@[simp] lemma PLieHom.transpose_apply (φ : PLieHom P B) (b : B) (u : P.RestrictedEnvelopingAlgebra) : (φ.transpose b) u = (φ.lift u) b := rfl

omit [Module.Free R L] [Module.Finite R L] in
lemma PLieHom.eval₂_lift₂ (φ : PLieHom P B) (b c : B) (z : P.RestrictedEnvelopingAlgebra ⊗[R] P.RestrictedEnvelopingAlgebra) :
    HopfDual.eval₂ b c (φ.lift₂ z) =
      LinearMap.mul' R R (TensorProduct.map (HopfDual.toDual (φ.transpose b)) (HopfDual.toDual (φ.transpose c)) z) := by
  induction z with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul u v =>
    change HopfDual.eval₂ b c (φ.lift u ⊗ₜ[R] φ.lift v) = _
    rw [HopfDual.eval₂_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply]
    rfl

omit [Module.Free R L] [Module.Finite R L] in
lemma eval₂_map_transpose (φ : PLieHom P B) (u v : P.RestrictedEnvelopingAlgebra) (z : B ⊗[R] B) :
    HopfDual.eval₂ u v (TensorProduct.map φ.transpose φ.transpose z) =
      LinearMap.mul' R R (TensorProduct.map (HopfDual.toDual (φ.lift u)) (HopfDual.toDual (φ.lift v)) z) := by
  induction z with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul b c =>
    rw [TensorProduct.map_tmul, HopfDual.eval₂_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply]
    rfl

/-- The homomorphism of bialgebras from `B` to the functions on `G_p(L)` defined by a homomorphism of Lie `p`-algebras. -/
noncomputable def PLieHom.toBialgHom (φ : PLieHom P B) : B →ₐc[R] Functions P :=
  BialgHom.ofAlgHom (AlgHom.ofLinearMap φ.transpose
    (HopfDual.ext fun u ↦ by rw [φ.transpose_apply, φ.lift_apply_one, HopfDual.one_apply])
    fun b c ↦ HopfDual.ext fun u ↦ by
      rw [φ.transpose_apply, φ.lift_apply_mul, φ.eval₂_lift₂, HopfDual.mul_apply])
    (AlgHom.ext fun b ↦ by
      change (φ.transpose b) 1 = Coalgebra.counit (R := R) b
      rw [φ.transpose_apply, map_one φ.lift, HopfDual.one_apply])
    (AlgHom.ext fun b ↦ HopfDual.ext₂ fun u v ↦ by
      change HopfDual.eval₂ u v (TensorProduct.map φ.transpose φ.transpose (Coalgebra.comul (R := R) b)) =
        HopfDual.eval₂ u v (Coalgebra.comul (R := R) (φ.transpose b))
      rw [eval₂_map_transpose, HopfDual.eval₂_comul, φ.transpose_apply, _root_.map_mul φ.lift, HopfDual.mul_apply])

@[simp] lemma PLieHom.toBialgHom_apply (φ : PLieHom P B) (b : B) (u : P.RestrictedEnvelopingAlgebra) : (φ.toBialgHom b) u = (φ.lift u) b := rfl

/-- The homomorphism of algebras from `U_p(L)` to the linear forms on `B` defined by a homomorphism of bialgebras `θ` from `B` to the functions on
`G_p(L)`. -/
noncomputable def algHomOfBialgHom (θ : B →ₐc[R] Functions P) : P.RestrictedEnvelopingAlgebra →ₐ[R] HopfDual R B :=
  AlgHom.ofLinearMap
    { toFun u := HopfDual.toDual.symm ((HopfDual.evalAt u).comp (θ : B →ₗ[R] Functions P))
      map_add' u v := HopfDual.ext fun b ↦ HopfDual.map_add (θ b) u v
      map_smul' r u := HopfDual.ext fun b ↦ HopfDual.map_smul (θ b) r u }
    (HopfDual.ext fun b ↦ by
      change (θ b) 1 = Coalgebra.counit (R := R) b
      rw [← HopfDual.counit_apply, CoalgHomClass.counit_comp_apply])
    fun u v ↦ HopfDual.ext fun b ↦ by
      change (θ b) (u * v) = _
      rw [← HopfDual.eval₂_comul, ← CoalgHomClass.map_comp_comul_apply, HopfDual.mul_apply]
      generalize Coalgebra.comul (R := R) b = z
      induction z with
      | zero => simp
      | add z w hz hw => rw [map_add, map_add, hz, hw, map_add, map_add]
      | tmul b c =>
        rw [TensorProduct.map_tmul, HopfDual.eval₂_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply]
        rfl

lemma algHomOfBialgHom_apply (θ : B →ₐc[R] Functions P) (u : P.RestrictedEnvelopingAlgebra) (b : B) :
    (algHomOfBialgHom θ u) b = (θ b) u := rfl

/-- The homomorphism of Lie `p`-algebras defined by a homomorphism of bialgebras from `B` to the functions on `G_p(L)`. -/
noncomputable def PLieHom.ofBialgHom (θ : B →ₐc[R] Functions P) : PLieHom P B where
  toLieHom := ((algHomOfBialgHom θ : P.RestrictedEnvelopingAlgebra →ₐ[R] HopfDual R B) :
    P.RestrictedEnvelopingAlgebra →ₗ⁅R⁆ HopfDual R B).comp P.j
  mem x b c := by
    change (θ (b * c)) (P.j x) = Coalgebra.counit (R := R) b * (θ c) (P.j x) + Coalgebra.counit (R := R) c * (θ b) (P.j x)
    rw [_root_.map_mul θ, mul_apply_j, ← HopfDual.counit_apply, ← HopfDual.counit_apply, CoalgHomClass.counit_comp_apply,
      CoalgHomClass.counit_comp_apply]
    ring
  map_pow x := by
    change algHomOfBialgHom θ (P.j (P.pow x)) = algHomOfBialgHom θ (P.j x) ^ p
    rw [P.j_pow, _root_.map_pow]

/-- VII_A 7.2, in terms of Hopf algebras: let `L` be a Lie `p`-algebra, free of finite rank over `R`, and `B` a commutative bialgebra. The homomorphisms
of bialgebras from `B` to the functions on `G_p(L)` are the homomorphisms of Lie `p`-algebras from `L` to the Lie algebra of `Spec B`. -/
noncomputable def bialgHomEquivLie : (B →ₐc[R] Functions P) ≃ PLieHom P B where
  toFun := PLieHom.ofBialgHom
  invFun := PLieHom.toBialgHom
  left_inv θ := BialgHom.ext fun b ↦ HopfDual.ext fun u ↦ by
    have h : (PLieHom.ofBialgHom θ).lift = algHomOfBialgHom θ := P.hom_ext fun x ↦ (PLieHom.ofBialgHom θ).lift_j x
    rw [PLieHom.toBialgHom_apply, h, algHomOfBialgHom_apply]
  right_inv φ := PLieHom.ext fun x b ↦ by
    change (φ.toBialgHom b) (P.j x) = (φ.toLieHom x) b
    rw [PLieHom.toBialgHom_apply, φ.lift_j]

end Algebra

section Schemes

open CategoryTheory AlgebraicGeometry Opposite SGA.SGA3.ExposeIX

variable {R : Type u} [CommRing R] {p : ℕ} [CharP R p] [Fact p.Prime] {L : Type u} [LieRing L] [LieAlgebra R L] (P : PStructure R p L)
variable (B : Type u) [CommRing B] [HopfAlgebra R B] [Module.Free R L] [Module.Finite R L]

/-- VII_A 7.1: the group scheme `G_p(L)` over `Spec R`. -/
noncomputable abbrev heightOneGroup : Grp (Over (Spec (.of R))) := specGrp R (Functions P)

/-- VII_A 7.2 (i), for affine groups over an affine base: let `R` be a ring of characteristic `p`, `L` a Lie `p`-algebra, free of finite rank over `R`,
and `G = Spec B` an affine group scheme over `R`. The homomorphisms from `G_p(L)` to `G` are the homomorphisms of Lie `p`-algebras from `L` to the Lie
algebra of `G`. (SGA: `L` is locally free over any base, and `G` is any group scheme.) -/
noncomputable def homEquivLie : (heightOneGroup P ⟶ specGrp R B) ≃ PLieHom P B :=
  ((hopfSpec.fullyFaithful (R := .of R)).homEquiv (X := op (CommHopfAlgCat.of R (Functions P))) (Y := op (CommHopfAlgCat.of R B))).symm.trans
    ((opEquiv _ _).trans ((ConcreteCategory.homEquiv (C := CommHopfAlgCat R)).trans bialgHomEquivLie))

end Schemes

end SGA.SGA3.ExposeVIIA
