/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Lie.Prod
import SGA.SGA3.ExposeVIIA.LiePBaseChange

/-!
# SGA 3, Exposé VII_A, 5.4 c): products of Lie `p`-algebras

Let `L` and `L'` be Lie `p`-algebras over a ring `R` of characteristic `p`.

* `productPStructure`: the Lie `p`-algebra `L × L'`.
* `isHom_coprod_iff` and `lie_eq_zero_of_hom`: homomorphisms from `L × L'` are the pairs of homomorphisms from `L` and `L'` with commuting images.
* `envelopingProduct`: `U_p(L × L') = U_p(L) ⊗ U_p(L')`.
-/

open TensorProduct LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace SGA.SGA3.ExposeVIIA

variable {R : Type*} [CommRing R] {p : ℕ} [CharP R p] {L L' M : Type*} [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']
  [LieRing M] [LieAlgebra R M] (P : PStructure R p L) (P' : PStructure R p L') (Q : PStructure R p M)

/-- VII_A 5.4 c): the product of two Lie `p`-algebras: `(x, y)^(p) = (x^(p), y^(p))`. -/
def productPStructure : PStructure R p (L × L') where
  pow x := (P.pow x.1, P'.pow x.2)
  pow_smul c x := Prod.ext (P.pow_smul c x.1) (P'.pow_smul c x.2)
  ad_pow x := by
    ext y
    all_goals
      try exact (show ⁅P.pow x.1, _⁆ = LieHom.fst R L L' (((ad R (L × L') x) ^ p) _) by
        rw [map_ad_pow, ← ad_apply R, P.ad_pow]; rfl)
      try exact (show ⁅P'.pow x.2, _⁆ = LieHom.snd R L L' (((ad R (L × L') x) ^ p) _) by
        rw [map_ad_pow, ← ad_apply R, P'.ad_pow]; rfl)
  pow_add x y := by
    refine Prod.ext ?_ ?_
    · refine (P.pow_add x.1 y.1).trans ?_
      change _ - jacobsonSum R p (LieHom.fst R L L' x) (LieHom.fst R L L' y) = _ - LieHom.fst R L L' (jacobsonSum R p x y)
      rw [PStructure.map_jacobsonSum]
      rfl
    · refine (P'.pow_add x.2 y.2).trans ?_
      change _ - jacobsonSum R p (LieHom.snd R L L' x) (LieHom.snd R L L' y) = _ - LieHom.snd R L L' (jacobsonSum R p x y)
      rw [PStructure.map_jacobsonSum]
      rfl

lemma productPStructure_pow (x : L) (y : L') : (productPStructure P P').pow (x, y) = (P.pow x, P'.pow y) := rfl

/-- VII_A 5.4 c): the homomorphism `(x, y) ↦ f x + g y`, if the images of `f` and `g` commute. -/
def coprodLieHom (f : L →ₗ⁅R⁆ M) (g : L' →ₗ⁅R⁆ M) (h : ∀ x y, ⁅f x, g y⁆ = 0) : L × L' →ₗ⁅R⁆ M :=
  { (f : L →ₗ[R] M).coprod (g : L' →ₗ[R] M) with
    map_lie' := fun {x y} ↦ by
      change f ⁅x.1, y.1⁆ + g ⁅x.2, y.2⁆ = ⁅f x.1 + g x.2, f y.1 + g y.2⁆
      have h' : ⁅g x.2, f y.1⁆ = 0 := by rw [← lie_skew, h, neg_zero]
      rw [lie_add, add_lie, add_lie, h, h', f.map_lie, g.map_lie, add_zero, zero_add] }

lemma coprodLieHom_apply (f : L →ₗ⁅R⁆ M) (g : L' →ₗ⁅R⁆ M) (h : ∀ x y, ⁅f x, g y⁆ = 0) (x : L) (y : L') :
    coprodLieHom f g h (x, y) = f x + g y := rfl

variable {P P' Q} [Fact p.Prime]

lemma pow_zero_eq (P : PStructure R p L) : P.pow 0 = 0 := by
  have := P.pow_smul 0 0
  rwa [zero_smul, zero_pow (Fact.out : p.Prime).ne_zero, zero_smul] at this

/-- VII_A 5.4 c): the homomorphism `(x, y) ↦ f x + g y` respects the symbolic `p`-th powers iff `f` and `g` do. -/
theorem isHom_coprod_iff (f : L →ₗ⁅R⁆ M) (g : L' →ₗ⁅R⁆ M) (h : ∀ x y, ⁅f x, g y⁆ = 0) :
    (productPStructure P P').IsHom Q (coprodLieHom f g h) ↔ P.IsHom Q f ∧ P'.IsHom Q g := by
  constructor
  · intro H
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · have := H (x, 0)
      rwa [productPStructure_pow, coprodLieHom_apply, coprodLieHom_apply, pow_zero_eq, map_zero, add_zero, add_zero] at this
    · have := H (0, y)
      rwa [productPStructure_pow, coprodLieHom_apply, coprodLieHom_apply, pow_zero_eq, map_zero, zero_add, zero_add] at this
  · rintro ⟨hf, hg⟩ ⟨x, y⟩
    rw [productPStructure_pow, coprodLieHom_apply, coprodLieHom_apply, hf, hg, Q.pow_add, jacobsonSum_of_lie_eq_zero (h x y), sub_zero]

omit [CharP R p] [Fact p.Prime] in
/-- VII_A 5.4 c), converse: a homomorphism from `L × L'` is `(x, y) ↦ f x + g y`, and the images of `f` and `g` commute. -/
theorem lie_eq_zero_of_hom (φ : L × L' →ₗ⁅R⁆ M) (x : L) (y : L') :
    ⁅φ (x, 0), φ (0, y)⁆ = 0 ∧ φ (x, y) = φ (x, 0) + φ (0, y) := by
  constructor
  · rw [← φ.map_lie, LieAlgebra.Prod.bracket_apply, lie_zero, zero_lie]
    exact map_zero φ
  · rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]

section Enveloping

variable (P P')

/-- VII_A 5.4 c): the homomorphism `U_p(L × L') → U_p(L) ⊗ U_p(L')`, with `(x, y) ↦ x ⊗ 1 + 1 ⊗ y`. -/
noncomputable def envelopingProductHom :
    (productPStructure P P').RestrictedEnvelopingAlgebra →ₐ[R] P.RestrictedEnvelopingAlgebra ⊗[R] P'.RestrictedEnvelopingAlgebra :=
  let l : P.RestrictedEnvelopingAlgebra →ₐ[R] P.RestrictedEnvelopingAlgebra ⊗[R] P'.RestrictedEnvelopingAlgebra :=
    Algebra.TensorProduct.includeLeft
  let r : P'.RestrictedEnvelopingAlgebra →ₐ[R] P.RestrictedEnvelopingAlgebra ⊗[R] P'.RestrictedEnvelopingAlgebra :=
    Algebra.TensorProduct.includeRight
  (productPStructure P P').lift
    (coprodLieHom ((l : P.RestrictedEnvelopingAlgebra →ₗ⁅R⁆ _).comp P.j) ((r : P'.RestrictedEnvelopingAlgebra →ₗ⁅R⁆ _).comp P'.j) fun x y ↦ by
      change ⁅P.j x ⊗ₜ[R] (1 : P'.RestrictedEnvelopingAlgebra), (1 : P.RestrictedEnvelopingAlgebra) ⊗ₜ[R] P'.j y⁆ = 0
      rw [LieRing.of_associative_ring_bracket, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        mul_one, one_mul, sub_self])
    ((isHom_coprod_iff (Q := .ofAssociative R p _) _ _ _).mpr ⟨fun x ↦ by
      change l (P.j (P.pow x)) = (l (P.j x)) ^ p
      rw [P.j_pow, map_pow], fun y ↦ by
      change r (P'.j (P'.pow y)) = (r (P'.j y)) ^ p
      rw [P'.j_pow, map_pow]⟩)

lemma envelopingProductHom_j (x : L) (y : L') :
    envelopingProductHom P P' ((productPStructure P P').j (x, y)) = P.j x ⊗ₜ 1 + 1 ⊗ₜ P'.j y := by
  unfold envelopingProductHom
  exact PStructure.lift_j ..

/-- VII_A 5.4 c): the homomorphism `U_p(L × L') → U_p(L) ⊗ U_p(L')` is bijective. -/
theorem bijective_envelopingProductHom : Function.Bijective (envelopingProductHom P P') := by
  set Q := productPStructure P P' with hQ
  let f : P.RestrictedEnvelopingAlgebra →ₐ[R] Q.RestrictedEnvelopingAlgebra := P.lift (Q.j.comp (LieHom.inl R L L')) fun x ↦ by
    change Q.j (P.pow x, 0) = Q.j (x, 0) ^ p
    rw [← Q.j_pow, hQ, productPStructure_pow, pow_zero_eq]
  let g : P'.RestrictedEnvelopingAlgebra →ₐ[R] Q.RestrictedEnvelopingAlgebra := P'.lift (Q.j.comp (LieHom.inr R L L')) fun x ↦ by
    change Q.j (0, P'.pow x) = Q.j (0, x) ^ p
    rw [← Q.j_pow, hQ, productPStructure_pow, pow_zero_eq]
  have hf (x : L) : f (P.j x) = Q.j (x, 0) := P.lift_j _ _ x
  have hg (y : L') : g (P'.j y) = Q.j (0, y) := P'.lift_j _ _ y
  have hgen {A : Type _} [Ring A] [Algebra R A] (W : Subalgebra R A) (φ : P.RestrictedEnvelopingAlgebra →ₐ[R] A) (h : ∀ x, φ (P.j x) ∈ W) (u) : φ u ∈ W := by
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective u
    exact PStructure.mem_of_forall_ι_mem (W.comap (φ.comp (Ideal.Quotient.mkₐ R P.ideal))) h v
  have hgen' {A : Type _} [Ring A] [Algebra R A] (W : Subalgebra R A) (φ : P'.RestrictedEnvelopingAlgebra →ₐ[R] A) (h : ∀ x, φ (P'.j x) ∈ W) (u) : φ u ∈ W := by
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective u
    exact PStructure.mem_of_forall_ι_mem (W.comap (φ.comp (Ideal.Quotient.mkₐ R P'.ideal))) h v
  have hc₀ (x : L) (y : L') : Q.j (x, 0) * Q.j (0, y) = Q.j (0, y) * Q.j (x, 0) := by
    have := (lie_eq_zero_of_hom Q.j x y).1
    rwa [LieRing.of_associative_ring_bracket, sub_eq_zero] at this
  have hc₁ (x : L) (v) : Q.j (x, 0) * g v = g v * Q.j (x, 0) := by
    refine Subalgebra.mem_centralizer_iff R |>.mp (hgen' (Subalgebra.centralizer R {Q.j (x, 0)}) g (fun y ↦ ?_) v) _ rfl
    rw [hg, Subalgebra.mem_centralizer_iff]
    rintro _ rfl
    exact hc₀ x y
  have hc (u v) : Commute (f u) (g v) := by
    refine (Subalgebra.mem_centralizer_iff R |>.mp (hgen (Subalgebra.centralizer R {g v}) f (fun x ↦ ?_) u) _ rfl).symm
    rw [hf, Subalgebra.mem_centralizer_iff]
    rintro _ rfl
    exact (hc₁ x v).symm
  let k : P.RestrictedEnvelopingAlgebra ⊗[R] P'.RestrictedEnvelopingAlgebra →ₐ[R] Q.RestrictedEnvelopingAlgebra :=
    Algebra.TensorProduct.lift f g hc
  have hk (u v) : k (u ⊗ₜ v) = f u * g v := Algebra.TensorProduct.lift_tmul _ _ _ _ _
  have h₁ : k.comp (envelopingProductHom P P') = AlgHom.id R _ := by
    refine Q.hom_ext fun z ↦ ?_
    obtain ⟨x, y⟩ := z
    rw [AlgHom.comp_apply, AlgHom.id_apply, envelopingProductHom_j, map_add, hk, hk, map_one, map_one, mul_one, one_mul, hf, hg]
    exact ((lie_eq_zero_of_hom Q.j x y).2).symm
  have h₂ : (envelopingProductHom P P').comp k = AlgHom.id R _ := by
    refine Algebra.TensorProduct.ext (P.hom_ext fun x ↦ ?_) (P'.hom_ext fun y ↦ ?_)
    · change envelopingProductHom P P' (k (P.j x ⊗ₜ 1)) = P.j x ⊗ₜ 1
      rw [hk, map_one, mul_one, hf, envelopingProductHom_j, map_zero, tmul_zero, add_zero]
    · change envelopingProductHom P P' (k (1 ⊗ₜ P'.j y)) = 1 ⊗ₜ P'.j y
      rw [hk, map_one, one_mul, hg, envelopingProductHom_j, map_zero, zero_tmul, zero_add]
  exact ⟨Function.LeftInverse.injective (g := k) fun u ↦ DFunLike.congr_fun h₁ u,
    Function.RightInverse.surjective (g := k) fun u ↦ DFunLike.congr_fun h₂ u⟩

/-- VII_A 5.4 c): `U_p(L × L') = U_p(L) ⊗ U_p(L')`. -/
noncomputable def envelopingProduct :
    (productPStructure P P').RestrictedEnvelopingAlgebra ≃ₐ[R] P.RestrictedEnvelopingAlgebra ⊗[R] P'.RestrictedEnvelopingAlgebra :=
  AlgEquiv.ofBijective (envelopingProductHom P P') (bijective_envelopingProductHom P P')

end Enveloping

end SGA.SGA3.ExposeVIIA
