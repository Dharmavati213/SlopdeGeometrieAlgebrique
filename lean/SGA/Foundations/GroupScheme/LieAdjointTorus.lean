/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.LieAdjointConvolution

/-!
# The adjoint action of a diagonalizable group: weight spaces of the Lie algebra

Let `A` be a commutative Hopf algebra over `R` (the functions on an affine group `G`), `Γ` a commutative group, and
`φ : A → R[Γ]` a map of bialgebras (a homomorphism `T = D(Γ) → G`). The Lie algebra of `G` at the unit is the module `L` of
derivations at the unit `D : A → R` (`pointDerivations R A R`). A point `t` of `T` with values in `B` acts on `B`-valued derivations
by the adjoint action `D ↦ (t ∘ φ) * D * (t ∘ φ)⁻¹` (`HopfAdjoint.conj`, which is `Lie.Ad`: `LieAffineScheme.lieEquiv_Ad`).

* `HopfAdjoint.adjoint φ D = φ * D * φ⁻¹ : A → R[Γ]`: the action of the universal point of `T`.
* `HopfAdjoint.component φ γ D`: its coefficient at `γ ∈ Γ`, a derivation at the unit if `D` is one.
* `HopfAdjoint.weightSpace φ α`: the derivations `D` with `adjoint φ D = α • D`.
* `HopfAdjoint.mem_weightSpace_iff`: this is the usual condition `Ad(t) D = α(t) D` for every point `t` of `T`, with values in every
  algebra `B`.
* `HopfAdjoint.isInternal_weightSpace`: if `A` is of finite type, `L` is the direct sum of the weight spaces.

The key point is that `adjoint` is a coaction: comparing the coefficients of `Δ ∘ adjoint φ D` in `R[Γ] ⊗ R[Γ]` in two ways shows that
the components are orthogonal projectors (`HopfAdjoint.adjoint_component`).

## References

* SGA 3, Exposé XIX, 1.10; Exposé I, 4.7.3.
-/

set_option linter.unusedSectionVars false

universe u

open WithConv TensorProduct

namespace HopfAdjoint

variable {R A Γ : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A] [CommGroup Γ]

section Basic

variable {B : Type u} [CommRing B] [Algebra R B]

/-- The value at `1` of a derivation at the unit is zero. -/
lemma map_one_eq_zero {D : A →ₗ[R] B} (hD : D ∈ pointDerivations R A B) : D 1 = 0 := by
  have := hD 1 1
  rw [mul_one, Bialgebra.counit_one, (algebraMap R B).map_one, one_mul] at this
  exact left_eq_add.mp this

/-- A derivation at the unit which is zero on a set of generators is zero. -/
lemma eq_zero_of_adjoin_eq_top {D : A →ₗ[R] B} (hD : D ∈ pointDerivations R A B) {s : Set A}
    (hs : Algebra.adjoin R s = ⊤) (h : ∀ x ∈ s, D x = 0) : D = 0 := by
  refine LinearMap.ext fun a ↦ ?_
  have ha : a ∈ Algebra.adjoin R s := hs ▸ Algebra.mem_top
  rw [LinearMap.zero_apply]
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap r => rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one_eq_zero hD, smul_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | mul x y _ _ hx hy => rw [hD x y, hx, hy, mul_zero, mul_zero, add_zero]

/-- `f ∘ (D, seen in B) = (D, seen in B')` for an algebra map `f : B → B'`. -/
lemma comp_linearMap_comp {B' : Type u} [CommRing B'] [Algebra R B'] (f : B →ₐ[R] B') (D : A →ₗ[R] R) :
    f.toLinearMap ∘ₗ (Algebra.linearMap R B ∘ₗ D) = Algebra.linearMap R B' ∘ₗ D :=
  LinearMap.ext fun a ↦ f.commutes (D a)

end Basic

/-- The coefficient at `γ`, as a linear map `R[Γ] → R`. -/
noncomputable def coeffLin (γ : Γ) : MonoidAlgebra R Γ →ₗ[R] R :=
  Finsupp.lapply γ ∘ₗ (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

lemma coeffLin_apply (γ : Γ) (h : MonoidAlgebra R Γ) : coeffLin γ h = h.coeff γ := rfl

lemma coeffLin_single (γ δ : Γ) (r : R) :
    coeffLin δ (MonoidAlgebra.single γ r) = Finsupp.single γ r δ := by
  rw [coeffLin_apply, MonoidAlgebra.coeff_single]

/-- The coefficient of a derivation at the unit with values in `R[Γ]` is a derivation at the unit. -/
lemma coeffLin_comp_mem {D : A →ₗ[R] MonoidAlgebra R Γ}
    (hD : D ∈ pointDerivations R A (MonoidAlgebra R Γ)) (γ : Γ) :
    coeffLin γ ∘ₗ D ∈ pointDerivations R A R := by
  intro a b
  simp only [LinearMap.comp_apply, hD a b, map_add, ← Algebra.smul_def, map_smul, smul_eq_mul,
    Algebra.algebraMap_self, RingHom.id_apply]

variable (φ : A →ₐc[R] MonoidAlgebra R Γ)

/-- The adjoint action of the universal point of `T = D(Γ)`: `D ↦ φ * D * φ⁻¹`, with `D` seen in `R[Γ]`. -/
noncomputable def adjoint (D : A →ₗ[R] R) : A →ₗ[R] MonoidAlgebra R Γ :=
  conj (φ : A →ₐ[R] MonoidAlgebra R Γ) (Algebra.linearMap R (MonoidAlgebra R Γ) ∘ₗ D)

lemma adjoint_add (D E : A →ₗ[R] R) : adjoint φ (D + E) = adjoint φ D + adjoint φ E := by
  rw [adjoint, LinearMap.comp_add, map_add]
  rfl

lemma adjoint_smul (r : R) (D : A →ₗ[R] R) : adjoint φ (r • D) = r • adjoint φ D := by
  have e : Algebra.linearMap R (MonoidAlgebra R Γ) ∘ₗ (r • D) =
      algebraMap R (MonoidAlgebra R Γ) r • (Algebra.linearMap R (MonoidAlgebra R Γ) ∘ₗ D) :=
    LinearMap.ext fun a ↦ by simp [Algebra.smul_def]
  rw [adjoint, e, map_smul, algebraMap_smul]
  rfl

lemma adjoint_mem {D : A →ₗ[R] R} (hD : D ∈ pointDerivations R A R) :
    adjoint φ D ∈ pointDerivations R A (MonoidAlgebra R Γ) := by
  refine conj_mem _ fun a b ↦ ?_
  simp only [LinearMap.comp_apply, Algebra.linearMap_apply, hD a b, map_add, map_mul,
    Algebra.algebraMap_self, RingHom.id_apply]

/-- The component of weight `γ` of `D`: the coefficient at `γ` of `adjoint φ D`. -/
noncomputable def component (γ : Γ) : (A →ₗ[R] R) →ₗ[R] (A →ₗ[R] R) where
  toFun D := coeffLin γ ∘ₗ adjoint φ D
  map_add' D E := by rw [adjoint_add, LinearMap.comp_add]
  map_smul' r D := by rw [adjoint_smul, LinearMap.comp_smul, RingHom.id_apply]

lemma component_apply (γ : Γ) (D : A →ₗ[R] R) (a : A) :
    component φ γ D a = (adjoint φ D a).coeff γ := rfl

lemma component_mem {D : A →ₗ[R] R} (hD : D ∈ pointDerivations R A R) (γ : Γ) :
    component φ γ D ∈ pointDerivations R A R :=
  coeffLin_comp_mem (adjoint_mem φ hD) γ

/-- If `A` is of finite type, a derivation has only finitely many nonzero components. -/
lemma exists_finset_component_eq_zero [Algebra.FiniteType R A] {D : A →ₗ[R] R}
    (hD : D ∈ pointDerivations R A R) : ∃ F : Finset Γ, ∀ γ ∉ F, component φ γ D = 0 := by
  classical
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra R A).FG)
  refine ⟨s.biUnion fun x ↦ (adjoint φ D x).coeff.support, fun γ hγ ↦ ?_⟩
  refine eq_zero_of_adjoin_eq_top (component_mem φ hD γ) hs fun x hx ↦ ?_
  rw [component_apply]
  by_contra h
  exact hγ (Finset.mem_biUnion.mpr ⟨x, hx, Finsupp.mem_support_iff.mpr h⟩)

/-- `adjoint φ D = ∑_γ γ • D_γ`, the sum over a finite set outside which the components are zero. -/
lemma adjoint_eq_sum {D : A →ₗ[R] R} {F : Finset Γ} (hF : ∀ γ ∉ F, component φ γ D = 0) :
    adjoint φ D = ∑ γ ∈ F, MonoidAlgebra.single γ (1 : R) •
      (Algebra.linearMap R (MonoidAlgebra R Γ) ∘ₗ component φ γ D) := by
  classical
  refine LinearMap.ext fun a ↦ MonoidAlgebra.coeff_injective (Finsupp.ext fun δ ↦ ?_)
  change coeffLin δ (adjoint φ D a) = coeffLin δ ((∑ γ ∈ F, MonoidAlgebra.single γ (1 : R) •
      (Algebra.linearMap R (MonoidAlgebra R Γ) ∘ₗ component φ γ D)) a)
  rw [LinearMap.sum_apply, map_sum]
  have e (γ : Γ) : coeffLin δ ((MonoidAlgebra.single γ (1 : R) • (Algebra.linearMap R (MonoidAlgebra R Γ) ∘ₗ
      component φ γ D)) a) = if γ = δ then component φ δ D a else 0 := by
    rw [LinearMap.smul_apply, LinearMap.comp_apply, Algebra.linearMap_apply, smul_eq_mul,
      ← Algebra.commutes, ← Algebra.smul_def, map_smul, coeffLin_single, smul_eq_mul, Finsupp.single_apply]
    split_ifs with h
    · rw [h, mul_one]
    · rw [mul_zero]
  simp only [e, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · change component φ δ D a = 0
    rw [hF δ h, LinearMap.zero_apply]

/-- The counit of `R[Γ]` undoes the adjoint action: `ε ∘ adjoint φ D = D`. -/
lemma counit_comp_adjoint (D : A →ₗ[R] R) :
    (Bialgebra.counitAlgHom R (MonoidAlgebra R Γ)).toLinearMap ∘ₗ adjoint φ D = D := by
  have hc : (Bialgebra.counitAlgHom R (MonoidAlgebra R Γ)).comp (φ : A →ₐ[R] MonoidAlgebra R Γ) =
      Bialgebra.counitAlgHom R A :=
    AlgHom.toLinearMap_injective (CoalgHomClass.counit_comp φ)
  have e : Bialgebra.counitAlgHom R A = (1 : WithConv (A →ₐ[R] R)).ofConv := AlgHom.ext fun _ ↦ rfl
  rw [adjoint, comp_conj, comp_linearMap_comp, hc, e, conj_one]
  exact LinearMap.ext fun _ ↦ rfl

/-- `D` is the sum of its components. -/
lemma sum_component {D : A →ₗ[R] R} {F : Finset Γ} (hF : ∀ γ ∉ F, component φ γ D = 0) :
    ∑ γ ∈ F, component φ γ D = D := by
  conv_rhs => rw [← counit_comp_adjoint φ D, adjoint_eq_sum φ hF]
  refine LinearMap.ext fun a ↦ ?_
  rw [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply, Algebra.linearMap_apply, smul_eq_mul,
    AlgHom.toLinearMap_apply, map_mul, AlgHom.commutes, Bialgebra.counitAlgHom_apply,
    MonoidAlgebra.counit_single, CommSemiring.counit_apply, Algebra.algebraMap_self, RingHom.id_apply,
    one_mul]

section Coaction

/-- `x ↦ x ⊗ 1`. -/
local notation "i₁" => (Algebra.TensorProduct.includeLeft :
  MonoidAlgebra R Γ →ₐ[R] MonoidAlgebra R Γ ⊗[R] MonoidAlgebra R Γ)

/-- `x ↦ 1 ⊗ x`. -/
local notation "i₂" => (Algebra.TensorProduct.includeRight :
  MonoidAlgebra R Γ →ₐ[R] MonoidAlgebra R Γ ⊗[R] MonoidAlgebra R Γ)

/-- `f ∘ (c • X) = f(c) • (f ∘ X)` for an algebra map `f`. -/
lemma comp_smul_left {B B' : Type u} [CommRing B] [Algebra R B] [CommRing B'] [Algebra R B']
    (f : B →ₐ[R] B') (c : B) (X : A →ₗ[R] B) :
    f.toLinearMap ∘ₗ (c • X) = f c • (f.toLinearMap ∘ₗ X) :=
  LinearMap.ext fun a ↦ by simp

/-- `Δ ∘ φ` is the convolution product of `a ↦ φ(a) ⊗ 1` and `a ↦ 1 ⊗ φ(a)`. -/
lemma comul_comp_eq_mul :
    (Bialgebra.comulAlgHom R (MonoidAlgebra R Γ)).comp (φ : A →ₐ[R] MonoidAlgebra R Γ) =
      (toConv ((Algebra.TensorProduct.includeLeft : MonoidAlgebra R Γ →ₐ[R] _).comp
          (φ : A →ₐ[R] MonoidAlgebra R Γ)) *
        toConv ((Algebra.TensorProduct.includeRight : MonoidAlgebra R Γ →ₐ[R] _).comp
          (φ : A →ₐ[R] MonoidAlgebra R Γ))).ofConv := by
  refine AlgHom.toLinearMap_injective (toConv_injective ?_)
  have e : LinearMap.mul' R (MonoidAlgebra R Γ ⊗[R] MonoidAlgebra R Γ) ∘ₗ TensorProduct.map
      ((Algebra.TensorProduct.includeLeft : MonoidAlgebra R Γ →ₐ[R] _).comp
        (φ : A →ₐ[R] MonoidAlgebra R Γ)).toLinearMap
      ((Algebra.TensorProduct.includeRight : MonoidAlgebra R Γ →ₐ[R] _).comp
        (φ : A →ₐ[R] MonoidAlgebra R Γ)).toLinearMap =
      TensorProduct.map (φ : A →ₗ[R] MonoidAlgebra R Γ) (φ : A →ₗ[R] MonoidAlgebra R Γ) :=
    TensorProduct.ext' fun a b ↦ by simp
  rw [AlgHom.toLinearMap_convMul, LinearMap.convMul_def, ← LinearMap.comp_assoc, e]
  exact congrArg toConv (CoalgHomClass.map_comp_comul φ).symm

/-- The adjoint action is a coaction: `Δ ∘ adjoint φ D = (φ ⊗ 1) * (1 ⊗ adjoint φ D) * (φ ⊗ 1)⁻¹`. This is
`Ad(t₁ t₂) = Ad(t₁) Ad(t₂)` for the two universal points `t₁, t₂` of `T` with values in `R[Γ] ⊗ R[Γ]`. -/
lemma comul_comp_adjoint (D : A →ₗ[R] R) :
    (Bialgebra.comulAlgHom R (MonoidAlgebra R Γ)).toLinearMap ∘ₗ adjoint φ D =
      conj ((Algebra.TensorProduct.includeLeft : MonoidAlgebra R Γ →ₐ[R] _).comp (φ : A →ₐ[R] MonoidAlgebra R Γ))
        ((Algebra.TensorProduct.includeRight : MonoidAlgebra R Γ →ₐ[R] _).toLinearMap ∘ₗ adjoint φ D) := by
  have e : (Bialgebra.comulAlgHom R (MonoidAlgebra R Γ)).toLinearMap ∘ₗ
      (Algebra.linearMap R (MonoidAlgebra R Γ) ∘ₗ D) =
      (Algebra.TensorProduct.includeRight : MonoidAlgebra R Γ →ₐ[R] _).toLinearMap ∘ₗ
        (Algebra.linearMap R (MonoidAlgebra R Γ) ∘ₗ D) := by
    rw [comp_linearMap_comp, comp_linearMap_comp]
  rw [adjoint, comp_conj, e, comul_comp_eq_mul, conj_mul, ofConv_toConv, ofConv_toConv, ← comp_conj]

/-- If `γ ∈ F`, then `∑_{δ ∈ F} [δ = γ] x_δ = x_γ`. -/
lemma sum_single_smul {M : Type*} [AddCommMonoid M] [Module R M] {F : Finset Γ} {γ : Γ} (hγ : γ ∈ F)
    (x : Γ → M) : ∑ δ ∈ F, Finsupp.single δ (1 : R) γ • x δ = x γ := by
  classical
  rw [Finset.sum_eq_single γ (fun δ _ hδ ↦ by simp [hδ])
    (fun h ↦ absurd hγ h), Finsupp.single_eq_same, one_smul]

/-- The components are orthogonal projectors: `adjoint φ D_γ = γ • D_γ`. So `D_γ` has weight `γ`. -/
theorem adjoint_component [Algebra.FiniteType R A] {D : A →ₗ[R] R} (hD : D ∈ pointDerivations R A R)
    (γ : Γ) : adjoint φ (component φ γ D) =
      MonoidAlgebra.single γ (1 : R) • (Algebra.linearMap R (MonoidAlgebra R Γ) ∘ₗ component φ γ D) := by
  classical
  obtain ⟨F, hF⟩ := exists_finset_component_eq_zero φ hD
  by_cases hγ : γ ∈ F
  swap
  · rw [hF γ hγ, LinearMap.comp_zero, smul_zero, adjoint, LinearMap.comp_zero, map_zero]
  -- `ψ` reads the coefficient at `γ` of the second factor
  obtain ⟨ψ, hψ⟩ : ∃ ψ : MonoidAlgebra R Γ ⊗[R] MonoidAlgebra R Γ →ₗ[R] MonoidAlgebra R Γ,
      ∀ (x : MonoidAlgebra R Γ) (δ : Γ),
        ψ (x ⊗ₜ MonoidAlgebra.single δ (1 : R)) = Finsupp.single δ (1 : R) γ • x :=
    ⟨TensorProduct.rid R (MonoidAlgebra R Γ) ∘ₗ LinearMap.lTensor (MonoidAlgebra R Γ) (coeffLin γ),
      fun x δ ↦ by simp [coeffLin_single]⟩
  have hsum (a : A) : adjoint φ D a = ∑ δ ∈ F, component φ δ D a • MonoidAlgebra.single δ (1 : R) := by
    rw [adjoint_eq_sum φ hF, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [LinearMap.smul_apply, LinearMap.comp_apply, Algebra.linearMap_apply, smul_eq_mul, mul_comm,
      ← Algebra.smul_def]
  -- `1 ⊗ adjoint φ D` as a combination
  have h2 : AlgHom.toLinearMap i₂ ∘ₗ adjoint φ D =
      ∑ δ ∈ F, i₂ (MonoidAlgebra.single δ (1 : R)) •
        (AlgHom.toLinearMap i₁ ∘ₗ (Algebra.linearMap R (MonoidAlgebra R Γ) ∘ₗ component φ δ D)) := by
    refine LinearMap.ext fun a ↦ ?_
    rw [LinearMap.comp_apply, hsum a, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, Algebra.linearMap_apply]
    simp only [AlgHom.toLinearMap_apply, AlgHom.commutes]
    rw [smul_eq_mul, ← Algebra.commutes, ← Algebra.smul_def]
  -- conjugating by `φ ⊗ 1` acts on each term
  have h3 : conj ((i₁).comp (φ : A →ₐ[R] MonoidAlgebra R Γ)) (AlgHom.toLinearMap i₂ ∘ₗ adjoint φ D) =
      ∑ δ ∈ F, i₂ (MonoidAlgebra.single δ (1 : R)) • (AlgHom.toLinearMap i₁ ∘ₗ
        conj (φ : A →ₐ[R] MonoidAlgebra R Γ) (Algebra.linearMap R (MonoidAlgebra R Γ) ∘ₗ component φ δ D)) := by
    rw [h2, map_sum]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [map_smul, ← comp_conj]
  refine LinearMap.ext fun a ↦ ?_
  -- the left side of `comul_comp_adjoint`, read at the coefficient `γ` of the second factor
  have lhs : ψ (((Bialgebra.comulAlgHom R (MonoidAlgebra R Γ)).toLinearMap ∘ₗ adjoint φ D) a) =
      component φ γ D a • MonoidAlgebra.single γ (1 : R) := by
    rw [LinearMap.comp_apply, hsum a, map_sum, map_sum]
    have e (δ : Γ) : ψ ((Bialgebra.comulAlgHom R (MonoidAlgebra R Γ)).toLinearMap
        (component φ δ D a • MonoidAlgebra.single δ (1 : R))) =
        Finsupp.single δ (1 : R) γ • (component φ δ D a • MonoidAlgebra.single δ (1 : R)) := by
      rw [map_smul, map_smul, Bialgebra.toLinearMap_comulAlgHom, MonoidAlgebra.comul_single,
        CommSemiring.comul_apply, TensorProduct.map_tmul, MonoidAlgebra.lsingle_apply, hψ, smul_comm]
    simp only [e]
    exact sum_single_smul hγ (fun δ ↦ component φ δ D a • MonoidAlgebra.single δ (1 : R))
  -- the right side, read in the same way
  have rhs (δ : Γ) : ψ ((i₂ (MonoidAlgebra.single δ (1 : R)) • (AlgHom.toLinearMap i₁ ∘ₗ
      conj (φ : A →ₐ[R] MonoidAlgebra R Γ) (Algebra.linearMap R (MonoidAlgebra R Γ) ∘ₗ component φ δ D))) a) =
      Finsupp.single δ (1 : R) γ •
        conj (φ : A →ₐ[R] MonoidAlgebra R Γ) (Algebra.linearMap R (MonoidAlgebra R Γ) ∘ₗ component φ δ D) a := by
    rw [LinearMap.smul_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply, smul_eq_mul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, hψ]
  have key : ψ (((Bialgebra.comulAlgHom R (MonoidAlgebra R Γ)).toLinearMap ∘ₗ adjoint φ D) a) =
      ψ ((∑ δ ∈ F, i₂ (MonoidAlgebra.single δ (1 : R)) • (AlgHom.toLinearMap i₁ ∘ₗ
        conj (φ : A →ₐ[R] MonoidAlgebra R Γ) (Algebra.linearMap R (MonoidAlgebra R Γ) ∘ₗ component φ δ D))) a) := by
    rw [comul_comp_adjoint, h3]
  rw [lhs, LinearMap.sum_apply, map_sum] at key
  simp only [rhs] at key
  rw [sum_single_smul hγ (fun δ ↦ conj (φ : A →ₐ[R] MonoidAlgebra R Γ)
    (Algebra.linearMap R (MonoidAlgebra R Γ) ∘ₗ component φ δ D) a)] at key
  rw [LinearMap.smul_apply, LinearMap.comp_apply, Algebra.linearMap_apply, smul_eq_mul, mul_comm,
    ← Algebra.smul_def]
  exact key.symm

end Coaction

section WeightSpace

/-- XIX 1.10: the weight space `𝔤^α` of the adjoint action of `T = D(Γ)` on the Lie algebra `L` of derivations at the unit: the
derivations `D` with `adjoint φ D = α • D`. By `mem_weightSpace_iff`, this is SGA's condition `Ad(t) D = α(t) D` for all points `t`. -/
def weightSpace (α : Γ) : Submodule R (pointDerivations R A R) where
  carrier := {D | adjoint φ D.1 =
    MonoidAlgebra.single α (1 : R) • (Algebra.linearMap R (MonoidAlgebra R Γ) ∘ₗ D.1)}
  add_mem' {D E} hD hE := by
    change adjoint φ D.1 = _ at hD
    change adjoint φ E.1 = _ at hE
    change adjoint φ (D.1 + E.1) = _
    rw [adjoint_add, hD, hE, Submodule.coe_add, LinearMap.comp_add, smul_add]
  zero_mem' := by
    change adjoint φ 0 = MonoidAlgebra.single α (1 : R) • (Algebra.linearMap R (MonoidAlgebra R Γ) ∘ₗ 0)
    rw [LinearMap.comp_zero, smul_zero, adjoint, LinearMap.comp_zero, map_zero]
  smul_mem' r D hD := by
    change adjoint φ D.1 = _ at hD
    change adjoint φ (r • D.1) = _
    rw [adjoint_smul, hD, Submodule.coe_smul, LinearMap.comp_smul, smul_comm]

lemma mem_weightSpace {α : Γ} {D : pointDerivations R A R} : D ∈ weightSpace φ α ↔
    adjoint φ D.1 = MonoidAlgebra.single α (1 : R) • (Algebra.linearMap R (MonoidAlgebra R Γ) ∘ₗ D.1) :=
  Iff.rfl

/-- XIX 1.10, the definition of `𝔤^α` as in SGA: `D` has weight `α` iff `Ad(t) D = α(t) D` for every point `t` of `T = D(Γ)` with values
in every commutative `R`-algebra `B`. A point is an algebra map `t : R[Γ] → B`; its image in `G` is `t ∘ φ`, and `α(t) = t(α)`. The adjoint
action `conj` is the one of II 4.1 (`LieAffineScheme.lieEquiv_Ad`). The test objects are the affine schemes `Spec B`, as in the repo's
I 4.6–4.7. -/
theorem mem_weightSpace_iff (α : Γ) (D : pointDerivations R A R) :
    D ∈ weightSpace φ α ↔ ∀ (B : Type u) [CommRing B] [Algebra R B] (t : MonoidAlgebra R Γ →ₐ[R] B),
      conj (t.comp (φ : A →ₐ[R] MonoidAlgebra R Γ)) (Algebra.linearMap R B ∘ₗ D.1) =
        t (MonoidAlgebra.single α 1) • (Algebra.linearMap R B ∘ₗ D.1) := by
  refine ⟨fun h B _ _ t ↦ ?_, fun h ↦ ?_⟩
  · have e : t.toLinearMap ∘ₗ adjoint φ D.1 = t.toLinearMap ∘ₗ
        (MonoidAlgebra.single α (1 : R) • (Algebra.linearMap R (MonoidAlgebra R Γ) ∘ₗ D.1)) := by
      rw [(mem_weightSpace φ).1 h]
    rwa [adjoint, comp_conj, comp_linearMap_comp, comp_smul_left, comp_linearMap_comp] at e
  · have e := h (MonoidAlgebra R Γ) (AlgHom.id R _)
    rwa [AlgHom.id_comp, AlgHom.id_apply] at e

/-- On the weight space `𝔤^α`, the component of weight `γ` is `D` if `γ = α`, and `0` otherwise. -/
lemma component_of_mem {α : Γ} {D : pointDerivations R A R} (h : D ∈ weightSpace φ α) (γ : Γ) :
    component φ γ D.1 = Finsupp.single α D.1 γ := by
  classical
  refine LinearMap.ext fun a ↦ ?_
  rw [component_apply, (mem_weightSpace φ).1 h, LinearMap.smul_apply, LinearMap.comp_apply,
    Algebra.linearMap_apply, smul_eq_mul, ← Algebra.commutes, ← Algebra.smul_def, ← coeffLin_apply, map_smul,
    coeffLin_single, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> simp

/-- The projection of `L` to the weight space `𝔤^γ`. -/
noncomputable def componentL [Algebra.FiniteType R A] (γ : Γ) :
    pointDerivations R A R →ₗ[R] pointDerivations R A R :=
  LinearMap.codRestrict _ (component φ γ ∘ₗ (pointDerivations R A R).subtype)
    fun D ↦ component_mem φ D.2 γ

/-- XIX 1.10.1, over any ring `R`: if `A` is of finite type, the Lie algebra `L` is the direct sum of the weight spaces `𝔤^α` of the
adjoint action of `T = D(Γ)`. -/
theorem isInternal_weightSpace [Algebra.FiniteType R A] [DecidableEq Γ] :
    DirectSum.IsInternal (weightSpace φ) := by
  refine ⟨fun u v huv ↦ ?_, fun D ↦ ?_⟩
  · have key : ∀ (w : DirectSum Γ fun m ↦ weightSpace φ m) (n : Γ),
        componentL φ n (DirectSum.coeAddMonoidHom (weightSpace φ) w) = (w n : pointDerivations R A R) := by
      intro w n
      induction w using DirectSum.induction_on with
      | zero => simp
      | add x y hx hy => simp [hx, hy]
      | of m y =>
        rw [DirectSum.coeAddMonoidHom_of, DirectSum.of_apply]
        refine Subtype.ext ?_
        change component φ n (y : pointDerivations R A R).1 = _
        rw [component_of_mem φ y.2 n, Finsupp.single_apply]
        by_cases hm : m = n
        · subst hm
          simp
        · simp [hm]
    refine DFinsupp.ext fun n ↦ Subtype.ext ?_
    rw [← key u n, ← key v n, huv]
  · obtain ⟨F, hF⟩ := exists_finset_component_eq_zero φ D.2
    refine ⟨∑ m ∈ F, DirectSum.of (fun m ↦ weightSpace φ m) m ⟨componentL φ m D,
      adjoint_component φ D.2 m⟩, ?_⟩
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    refine Subtype.ext ?_
    rw [Submodule.coe_sum]
    exact sum_component φ hF

end WeightSpace

end HopfAdjoint
