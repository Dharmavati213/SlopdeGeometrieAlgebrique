/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIIA.RightInvariantOperators


/-!
# SGA 3, Exposé VII_A, 2.3 for affine groups: invariance under translations

Let `G = Spec H` be an affine group (a bialgebra `H` over `R`). `InvariantOperators` and
`RightInvariantOperators` call an operator `D` on `H` invariant if `Δ ∘ D = (id ⊗ D) ∘ Δ`, and
right-invariant if `Δ ∘ D = (D ⊗ id) ∘ Δ` (SGA's `D m = m (D × G)`). The lemma of 2.3 says that
these are the operators which commute with the translations, after every base change:

* `rightTranslation T g`, `leftTranslation T g`: the translations of `G_T` by a point
  `g ∈ G(T)`, on the functions `H ⊗ T`;
* `isRightInvariant_iff_forall_comm` (2.3): `D` is right-invariant iff `D_T` commutes with the right
  translations by all points `g ∈ G(T)`, for all `T`;
* `isInvariant_iff_forall_comm`: the same for left translations.

As in SGA, one direction uses `T = H` and the universal point `id : H → H`.
-/

universe v

open TensorProduct

namespace SGA.SGA3.ExposeVIIA

variable {R : Type*} [CommRing R] {H : Type v} [CommRing H] [Bialgebra R H]

/-- The right translation of `G_T` by a point `g : H → T` of `G = Spec H`, on the functions of
`G_T`: `f ⊗ t ↦ ∑ f₁ ⊗ g(f₂) t`, i.e. `x ↦ x g`. -/
noncomputable def rightTranslation (T : Type*) [CommRing T] [Algebra R T] (g : H →ₐ[R] T) :
    H ⊗[R] T →ₗ[R] H ⊗[R] T :=
  (LinearMap.mul' R T).lTensor H ∘ₗ (TensorProduct.assoc R H T T).toLinearMap ∘ₗ
    (g.toLinearMap.lTensor H).rTensor T ∘ₗ (Coalgebra.comul (R := R) (A := H)).rTensor T

lemma rightTranslation_aux (T : Type*) [CommRing T] [Algebra R T] (g : H →ₐ[R] T)
    (z : H ⊗[R] H) (t : T) :
    (LinearMap.mul' R T).lTensor H ((TensorProduct.assoc R H T T)
      ((g.toLinearMap.lTensor H).rTensor T (z ⊗ₜ t))) =
      (LinearMap.mulRight R t).lTensor H (g.toLinearMap.lTensor H z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [TensorProduct.add_tmul, map_add, map_add, map_add, hx, hy, map_add,
      map_add]
  | tmul a b => rfl

lemma rightTranslation_tmul (T : Type*) [CommRing T] [Algebra R T] (g : H →ₐ[R] T) (f : H)
    (t : T) :
    rightTranslation T g (f ⊗ₜ t) =
      (LinearMap.mulRight R t).lTensor H (g.toLinearMap.lTensor H (Coalgebra.comul f)) :=
  rightTranslation_aux T g _ t

/-- The right translation of `G_H` by the universal point `id : H → H` is the comultiplication:
`f ⊗ 1 ↦ Δ f`. -/
lemma rightTranslation_id_tmul_one (f : H) :
    rightTranslation H (AlgHom.id R H) (f ⊗ₜ 1) = Coalgebra.comul f := by
  rw [rightTranslation_tmul]
  generalize Coalgebra.comul (R := R) f = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a b => simp

/-- **VII_A 2.3**, the lemma, for an affine group `G = Spec H`: a linear operator `D` on `H`
satisfies `Δ ∘ D = (D ⊗ id) ∘ Δ` (SGA's `D m = m (D × G)`) if and only if it is right-invariant:
after every base change `T` it commutes with the right translations of `G_T` by the points
`g ∈ G(T)`. -/
theorem isRightInvariant_iff_forall_comm (D : H →ₗ[R] H) :
    IsRightInvariant D ↔ ∀ (T : Type v) [CommRing T] [Algebra R T] (g : H →ₐ[R] T),
      rightTranslation T g ∘ₗ D.rTensor T = D.rTensor T ∘ₗ rightTranslation T g := by
  constructor
  · intro hD T _ _ g
    refine TensorProduct.ext' fun f t ↦ ?_
    have hf : Coalgebra.comul (D f) = D.rTensor H (Coalgebra.comul f) :=
      congrArg (· f) hD
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul, rightTranslation_tmul,
      rightTranslation_tmul, hf]
    generalize Coalgebra.comul (R := R) f = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => rfl
  · intro h
    refine LinearMap.ext fun f ↦ ?_
    have := congrArg (· (f ⊗ₜ (1 : H))) (h H (AlgHom.id R H))
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, rightTranslation_id_tmul_one] at this
    exact this

/-- The left translation of `G_T` by a point `g : H → T` of `G = Spec H`, on the functions of
`G_T`: `f ⊗ t ↦ ∑ f₂ ⊗ g(f₁) t`, i.e. `x ↦ g x`. -/
noncomputable def leftTranslation (T : Type*) [CommRing T] [Algebra R T] (g : H →ₐ[R] T) :
    H ⊗[R] T →ₗ[R] H ⊗[R] T :=
  (LinearMap.mul' R T).lTensor H ∘ₗ (TensorProduct.assoc R H T T).toLinearMap ∘ₗ
    (g.toLinearMap.lTensor H).rTensor T ∘ₗ (TensorProduct.comm R H H).toLinearMap.rTensor T ∘ₗ
      (Coalgebra.comul (R := R) (A := H)).rTensor T

lemma leftTranslation_tmul (T : Type*) [CommRing T] [Algebra R T] (g : H →ₐ[R] T) (f : H)
    (t : T) :
    leftTranslation T g (f ⊗ₜ t) = (LinearMap.mulRight R t).lTensor H
      (g.toLinearMap.lTensor H (TensorProduct.comm R H H (Coalgebra.comul f))) :=
  rightTranslation_aux T g _ t

lemma leftTranslation_id_tmul_one (f : H) :
    leftTranslation H (AlgHom.id R H) (f ⊗ₜ 1) = TensorProduct.comm R H H (Coalgebra.comul f) := by
  rw [leftTranslation_tmul]
  generalize TensorProduct.comm R H H (Coalgebra.comul (R := R) f) = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a b => simp

/-- **VII_A 2.3** on the other side (for 2.4 (ii)): `Δ ∘ D = (id ⊗ D) ∘ Δ` if and only if, after
every base change `T`, `D` commutes with the left translations of `G_T` by the points
`g ∈ G(T)`. -/
theorem isInvariant_iff_forall_comm (D : H →ₗ[R] H) :
    IsInvariant D ↔ ∀ (T : Type v) [CommRing T] [Algebra R T] (g : H →ₐ[R] T),
      leftTranslation T g ∘ₗ D.rTensor T = D.rTensor T ∘ₗ leftTranslation T g := by
  have hcomm (z : H ⊗[R] H) :
      TensorProduct.comm R H H (D.lTensor H z) = D.rTensor H (TensorProduct.comm R H H z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => rfl
  constructor
  · intro hD T _ _ g
    refine TensorProduct.ext' fun f t ↦ ?_
    have hf : Coalgebra.comul (D f) = D.lTensor H (Coalgebra.comul f) :=
      congrArg (· f) hD
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul, leftTranslation_tmul,
      leftTranslation_tmul, hf, hcomm]
    generalize TensorProduct.comm R H H (Coalgebra.comul (R := R) f) = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => rfl
  · intro h
    refine LinearMap.ext fun f ↦ ?_
    have := congrArg (· (f ⊗ₜ (1 : H))) (h H (AlgHom.id R H))
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, leftTranslation_id_tmul_one,
      ← hcomm] at this
    exact (TensorProduct.comm R H H).injective this

end SGA.SGA3.ExposeVIIA
