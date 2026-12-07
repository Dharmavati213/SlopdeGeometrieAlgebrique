/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import SGA.Foundations.CommAlg.ComoduleWeights
import SGA.Foundations.GroupScheme.AffineGroupModule

/-!
# SGA 3, Exposé XIX, 3.1: the weight subfunctor `W(F)^α` is `W(F^α)`

Let `R` be a commutative ring, `Γ` a commutative group, and `M` a comodule over `R[Γ]`. This is a linear action of the diagonalizable group
`T = D(Γ) = Spec R[Γ]` on the module functor `W(M) : B ↦ B ⊗ M` (SGA 3 I 4.7.2, `AffOver.comoduleEquiv`). A point of `T` with values in
`B` is an algebra map `g : R[Γ] → B`; it acts on `B ⊗ M` by `AffOver.pointAct c.coact g`. An element `α ∈ Γ` is a character of `T`, with
value `α(g) = g(α)` at `g`.

* `IsWeightVector c α x`: the condition that defines `W(M)^α(B)` in XIX 3.1. An element `x ∈ B ⊗ M` is in `W(M)^α(B)` if `t x = α(t) x`
  for every point `t` of `T` with values in every `B`-algebra `B'`.
* `isWeightVector_iff`: the lemma of XIX 3.1. `W(M)^α = W(M^α)`: `x` is in `W(M)^α(B)` iff it comes from `B ⊗ M^α`, where `M^α` is the
  weight space `Comodule.weight c α`.
* `baseChange_weight_subtype_injective`: `B ⊗ M^α → B ⊗ M` is injective, because `M^α` is a direct summand of `M`
  (`Comodule.isProj_component`). So `W(M^α)` is a subfunctor of `W(M)`.
* `IsWeightVector.baseMap`: the condition is stable under base change, so `W(M)^α` is a subfunctor of `W(M)`.

## Comparison with SGA

SGA states the lemma over any scheme `S`, for any torus `T`, any character `α` and a locally free module `F` of finite type. It reduces to
the case proved here by fpqc descent: `S = Spec R` affine, `T = D(Γ)` diagonalizable, `α` a constant character, and test schemes that are
affine (as in the repo's I 4.6–4.7). Here `M` may be any comodule: no finiteness is needed. The module part (`M^α` is a direct summand,
so it is projective or finite when `M` is) is in `Foundations/CommAlg/ComoduleWeights`.
-/

universe u

open TensorProduct AffOver

namespace SGA.SGA3.ExposeXIX

variable {R Γ M : Type u} [CommRing R] [CommGroup Γ] [AddCommGroup M] [Module R M]
  (c : Comodule R (MonoidAlgebra R Γ) M)

/-- XIX 3.1: the condition that defines `W(M)^α`. An element `x ∈ B ⊗ M` satisfies it if `t x = α(t) x` for every point `t` of
`D(Γ)` with values in every `B`-algebra `B'`. A point is an algebra map `g : R[Γ] → B'`, and `α(g) = g(α)`. -/
def IsWeightVector (α : Γ) {B : Type u} [CommRing B] [Algebra R B] (x : B ⊗[R] M) : Prop :=
  ∀ (B' : Type u) [CommRing B'] [Algebra R B'] (φ : B →ₐ[R] B') (g : MonoidAlgebra R Γ →ₐ[R] B'),
    pointAct c.coact g (baseMap M φ x) = g (MonoidAlgebra.single α 1) • baseMap M φ x

/-- The condition of XIX 3.1 is stable under base change: `W(M)^α` is a subfunctor of `W(M)`. -/
lemma IsWeightVector.baseMap {α : Γ} {B B₁ : Type u} [CommRing B] [Algebra R B] [CommRing B₁] [Algebra R B₁] {x : B ⊗[R] M}
    (hx : IsWeightVector c α x) (ψ : B →ₐ[R] B₁) : IsWeightVector c α (AffOver.baseMap M ψ x) := by
  intro B' _ _ φ g
  have e : ∀ y : B ⊗[R] M, AffOver.baseMap M φ (AffOver.baseMap M ψ y) = AffOver.baseMap M (φ.comp ψ) y := fun y ↦ by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul b m => simp
  rw [e]
  exact hx B' (φ.comp ψ) g

omit [CommGroup Γ] in
/-- The coefficient of `a ∈ R[Γ]` at `α`. -/
lemma expand_tmul_apply (y : M) (a : MonoidAlgebra R Γ) (α : Γ) :
    Comodule.expand R Γ M (y ⊗ₜ a) α = a.coeff α • y := by
  classical
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [tmul_add, map_add, Finsupp.add_apply, ha, hb, MonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul]
  | single n r =>
    rw [Comodule.expand_tmul_single, MonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> simp

section Universal

variable (R Γ) in
/-- The map `B ⊗ R[Γ] → B`, `b ⊗ a ↦ a(α) b`: the coefficient at `α`. -/
noncomputable def coeffAt (B : Type u) [CommRing B] [Algebra R B] (α : Γ) : B ⊗[R] MonoidAlgebra R Γ →ₗ[R] B :=
  (TensorProduct.rid R B).toLinearMap ∘ₗ
    LinearMap.lTensor B ((Finsupp.lapply α) ∘ₗ (MonoidAlgebra.coeffLinearEquiv R).toLinearMap)

omit [CommGroup Γ] in
lemma coeffAt_tmul {B : Type u} [CommRing B] [Algebra R B] (α : Γ) (b : B) (a : MonoidAlgebra R Γ) :
    coeffAt R Γ B α (b ⊗ₜ a) = a.coeff α • b := by
  simp [coeffAt, MonoidAlgebra.coeffLinearEquiv]
  rfl

variable {B : Type u} [CommRing B] [Algebra R B]

/-- The universal point of `D(Γ)` over `B`: `R[Γ] → B ⊗ R[Γ]`, applied to `b ⊗ μ(m)`, and read at the coefficient `α`, gives
`b ⊗ μ_α(m)`. -/
lemma coeffAt_rTensor_smul_orbit (α : Γ) (b : B) (t : M ⊗[R] MonoidAlgebra R Γ) :
    (coeffAt R Γ B α).rTensor M ((b ⊗ₜ[R] (1 : MonoidAlgebra R Γ)) •
      TensorProduct.comm R M (B ⊗[R] MonoidAlgebra R Γ)
        ((Algebra.TensorProduct.includeRight (R := R) (A := B)).toLinearMap.lTensor M t)) =
      b ⊗ₜ Comodule.expand R Γ M t α := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, smul_add, map_add, hx, hy, map_add, Finsupp.add_apply, tmul_add]
  | tmul y a =>
    rw [LinearMap.lTensor_tmul, TensorProduct.comm_tmul, smul_tmul', LinearMap.rTensor_tmul, smul_eq_mul,
      AlgHom.toLinearMap_apply, Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one,
      _root_.one_mul, coeffAt_tmul, expand_tmul_apply, smul_tmul]

lemma coeffAt_rTensor_pointAct (α : Γ) (x : B ⊗[R] M) :
    (coeffAt R Γ B α).rTensor M (pointAct c.coact (Algebra.TensorProduct.includeRight (R := R) (A := B))
      (AffOver.baseMap M (Algebra.TensorProduct.includeLeft (R := R) (S := R) (B := MonoidAlgebra R Γ)) x)) =
      (c.component α).baseChange B x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add]
  | tmul b m =>
    rw [baseMap_tmul, pointAct_tmul, orbit_apply, Algebra.TensorProduct.includeLeft_apply, coeffAt_rTensor_smul_orbit,
      LinearMap.baseChange_tmul, Comodule.component_apply]

lemma coeffAt_rTensor_smul (α : Γ) (x : B ⊗[R] M) :
    (coeffAt R Γ B α).rTensor M ((Algebra.TensorProduct.includeRight (R := R) (A := B) (MonoidAlgebra.single α (1 : R))) •
      AffOver.baseMap M (Algebra.TensorProduct.includeLeft (R := R) (S := R) (B := MonoidAlgebra R Γ)) x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, smul_add, map_add, hx, hy]
  | tmul b m =>
    rw [baseMap_tmul, smul_tmul', LinearMap.rTensor_tmul, smul_eq_mul, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.tmul_mul_tmul, _root_.one_mul, _root_.mul_one, coeffAt_tmul,
      MonoidAlgebra.coeff_single, Finsupp.single_eq_same, one_smul]

end Universal

variable {B : Type u} [CommRing B] [Algebra R B]

/-- `B ⊗ M^α → B ⊗ M` is injective: `M^α` is a direct summand of `M`. -/
lemma baseChange_weight_subtype_injective (α : Γ) : Function.Injective ((c.weight α).subtype.baseChange B) := by
  refine Function.LeftInverse.injective (g := (c.weightRetraction α).baseChange B) fun y ↦ ?_
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, c.weightRetraction_comp_subtype, LinearMap.baseChange_id, LinearMap.id_apply]

/-- A point of `D(Γ)` acts on `B ⊗ M^α` through the character `α`. -/
lemma pointAct_baseChange_weight (α : Γ) (g : MonoidAlgebra R Γ →ₐ[R] B) (y : B ⊗[R] c.weight α) :
    pointAct c.coact g ((c.weight α).subtype.baseChange B y) = g (MonoidAlgebra.single α 1) • (c.weight α).subtype.baseChange B y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, smul_add]
  | tmul b m =>
    rw [LinearMap.baseChange_tmul, pointAct_tmul, orbit_apply, Submodule.subtype_apply, (c.mem_weight).mp m.2,
      LinearMap.lTensor_tmul, TensorProduct.comm_tmul, AlgHom.toLinearMap_apply, smul_tmul', smul_tmul', smul_eq_mul, smul_eq_mul,
      _root_.mul_comm]

/-- XIX 3.1, the lemma: `W(M)^α = W(M^α)`. An element `x ∈ B ⊗ M` satisfies `t x = α(t) x` for all points `t` of `D(Γ)` (after every
base change) iff it comes from `B ⊗ M^α`. This is SGA's statement over `S = Spec R`, for `T = D(Γ)` and a constant character `α`, with affine
test schemes. `M` need not be locally free. -/
theorem isWeightVector_iff (α : Γ) (x : B ⊗[R] M) :
    IsWeightVector c α x ↔ x ∈ LinearMap.range ((c.weight α).subtype.baseChange B) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h1 := congrArg ((coeffAt R Γ B α).rTensor M)
      (h (B ⊗[R] MonoidAlgebra R Γ) Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight)
    rw [coeffAt_rTensor_pointAct, coeffAt_rTensor_smul] at h1
    refine ⟨(c.weightRetraction α).baseChange B x, ?_⟩
    have e : (c.weight α).subtype ∘ₗ c.weightRetraction α = c.component α := rfl
    change ((c.weight α).subtype.baseChange B ∘ₗ (c.weightRetraction α).baseChange B) x = x
    rw [← LinearMap.baseChange_comp, e, h1]
  · rintro ⟨y, rfl⟩ B' _ _ φ g
    have e : AffOver.baseMap M φ ((c.weight α).subtype.baseChange B y) =
        (c.weight α).subtype.baseChange B' (AffOver.baseMap (c.weight α) φ y) := by
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul b m => simp
    rw [e]
    exact pointAct_baseChange_weight c α g _

/-- XIX 3.1, with the functor `W`: an element of `W(M)(U)` is in `W(M)^α(U)` iff it is in the image of `W(M^α)(U)`. -/
theorem isWeightVector_iff_mem_range_wMap (α : Γ) (U : (AffOver R)ᵒᵖ) (x : alg U ⊗[R] M) :
    IsWeightVector c α x ↔ x ∈ Set.range ((wMap (c.weight α).subtype).app U).hom := by
  rw [isWeightVector_iff c α x]
  rfl

end SGA.SGA3.ExposeXIX
