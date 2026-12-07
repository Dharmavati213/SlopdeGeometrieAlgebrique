/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import Mathlib.RingTheory.TensorProduct.Pi
import SGA.Foundations.GroupScheme.AffineGroupModule

/-!
# Invariant integrals on Hopf algebras

Let `A` be a commutative Hopf algebra over `R`, with affine group `G = Spec A`. An element of `A` is a function on `G`. An
*invariant integral* on `A` with values in an `R`-algebra `R'` is a linear map `J : A → R'` such that `J 1 = 1` and such that
`∫ a(g h) dh = J a` and `∫ a(h g) dh = J a` for every function `a`, where `∫` stands for `J`.

* `IsInvariantIntegral.unique`: there is at most one.
* `IsInvariantIntegral.pi`: integrals with values in finitely many algebras give one with values in their product.
* `IsInvariantIntegral.descend`: if there is one with values in a faithfully flat algebra `R'`, there is one with values in `R`.
* `IsInvariantIntegral.ofCharacters`: if, for every `R'`-algebra `B`, the group `G(B)` is the group of homomorphisms `M → Bˣ`,
  for a commutative group `M`, functorially in `B`, there is one with values in `R'`.

This is the averaging used for groups of multiplicative type (SGA 3 I 5.3.3, IX 3.1).

## References

* SGA 3, Exposé I, 5.3; Exposé IX, 3.1.
-/

universe u

open TensorProduct

variable {R A R' R'' : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A] [CommRing R'] [Algebra R R']
  [CommRing R''] [Algebra R R'']

/-- A linear map `J : A → R'` is an invariant integral if `J 1 = 1` and `∫ a(g h) dh = J a = ∫ a(h g) dh`. -/
structure IsInvariantIntegral (J : A →ₗ[R] R') : Prop where
  apply_one : J 1 = 1
  right (a : A) : J.rTensor A (Coalgebra.comul (R := R) a) = J a ⊗ₜ 1
  left (a : A) : J.rTensor A (TensorProduct.comm R A A (Coalgebra.comul (R := R) a)) = J a ⊗ₜ 1

namespace IsInvariantIntegral

/-- There is at most one invariant integral. -/
lemma unique {J J' : A →ₗ[R] R'} (h : IsInvariantIntegral J) (h' : IsInvariantIntegral J') : J = J' := by
  refine LinearMap.ext fun a ↦ ?_
  let m (K : A →ₗ[R] R') : R' ⊗[R] A →ₗ[R] R' := TensorProduct.lift ((LinearMap.mul R R').compl₂ K)
  have hm (K : A →ₗ[R] R') (r : R') (a : A) : m K (r ⊗ₜ a) = r * K a := by simp [m]
  have e (z : A ⊗[R] A) : m J' (J.rTensor A z) = m J (J'.rTensor A (TensorProduct.comm R A A z)) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => rw [TensorProduct.comm_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, hm, hm, mul_comm]
  have := e (Coalgebra.comul (R := R) a)
  rwa [h.right, h'.left, hm, hm, h.apply_one, h'.apply_one, mul_one, mul_one] at this

/-- An invariant integral with values in `R'` gives one with values in every `R'`-algebra. -/
lemma map {J : A →ₗ[R] R'} (h : IsInvariantIntegral J) (φ : R' →ₐ[R] R'') :
    IsInvariantIntegral (φ.toLinearMap ∘ₗ J) where
  apply_one := by simp [h.apply_one]
  right a := by rw [LinearMap.rTensor_comp, LinearMap.comp_apply, h.right, LinearMap.rTensor_tmul]; rfl
  left a := by rw [LinearMap.rTensor_comp, LinearMap.comp_apply, h.left, LinearMap.rTensor_tmul]; rfl

/-- The conditions for an invariant integral can be checked after an injective base change. -/
lemma of_injective {J : A →ₗ[R] R} (hR : ∀ x y : A, (1 : R') ⊗ₜ[R] x = 1 ⊗ₜ y → x = y)
    (hR' : Function.Injective (algebraMap R R'))
    (h : IsInvariantIntegral ((Algebra.ofId R R').toLinearMap ∘ₗ J)) : IsInvariantIntegral J := by
  have key (x : R ⊗[R] A) (r : R) (hx : (Algebra.ofId R R').toLinearMap.rTensor A x = algebraMap R R' r ⊗ₜ 1) :
      x = r ⊗ₜ 1 := by
    obtain ⟨a, rfl⟩ := (TensorProduct.lid R A).symm.surjective x
    rw [TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, _root_.map_one,
      Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul] at hx
    rw [TensorProduct.lid_symm_apply, hR _ _ hx, ← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  refine ⟨hR' ?_, fun a ↦ key _ _ ?_, fun a ↦ key _ _ ?_⟩
  · exact h.apply_one.trans (_root_.map_one (algebraMap R R')).symm
  · rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
    exact h.right a
  · rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
    exact h.left a

/-- If there is an invariant integral with values in a faithfully flat `R`-algebra, there is one with values in `R`. -/
theorem descend [Module.FaithfullyFlat R R'] {J : A →ₗ[R] R'} (h : IsInvariantIntegral J) :
    ∃ I : A →ₗ[R] R, IsInvariantIntegral I ∧ (Algebra.ofId R R').toLinearMap ∘ₗ I = J := by
  have hinj : Function.Injective (algebraMap R R') := FaithfulSMul.algebraMap_injective R R'
  have e := unique (h.map (Algebra.TensorProduct.includeLeft : R' →ₐ[R] R' ⊗[R] R'))
    (h.map (Algebra.TensorProduct.includeRight : R' →ₐ[R] R' ⊗[R] R'))
  have hr (a : A) : ∃ r : R, algebraMap R R' r = J a := by
    refine (Algebra.IsEffective.of_faithfullyFlat R R' (J a)).mp ?_
    rw [Algebra.TensorProduct.includeLeftSubRight_apply, sub_eq_zero]
    exact congr($e a)
  choose I hI using hr
  let I' : A →ₗ[R] R :=
    { toFun := I
      map_add' a b := hinj (by rw [hI, map_add, map_add, hI, hI])
      map_smul' r a := hinj (by rw [hI, map_smul, smul_eq_mul, map_mul, hI, RingHom.id_apply, Algebra.smul_def]) }
  have hI' : (Algebra.ofId R R').toLinearMap ∘ₗ I' = J := LinearMap.ext fun a ↦ hI a
  refine ⟨I', of_injective (R' := R') (fun x y hxy ↦ ?_) hinj (hI' ▸ h), hI'⟩
  exact Module.FaithfullyFlat.tensorProduct_mk_injective A hxy

/-- Invariant integrals with values in finitely many algebras give one with values in their product. -/
lemma pi {ι : Type u} [Finite ι] {B : ι → Type u} [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
    {J : ∀ i, A →ₗ[R] B i} (h : ∀ i, IsInvariantIntegral (J i)) : IsInvariantIntegral (LinearMap.pi J) := by
  classical
  have := Fintype.ofFinite ι
  have hinj (x y : (∀ i, B i) ⊗[R] A)
      (hxy : ∀ i, (LinearMap.proj i : (∀ i, B i) →ₗ[R] B i).rTensor A x =
        (LinearMap.proj i : (∀ i, B i) →ₗ[R] B i).rTensor A y) : x = y := by
    refine (TensorProduct.comm R _ _).injective ((TensorProduct.piRight R R A B).injective (funext fun i ↦ ?_))
    have key (z : (∀ i, B i) ⊗[R] A) : TensorProduct.piRight R R A B (TensorProduct.comm R _ _ z) i =
        TensorProduct.comm R _ _ ((LinearMap.proj i : (∀ i, B i) →ₗ[R] B i).rTensor A z) := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
      | tmul x y => simp
    rw [key, key, hxy]
  have hp (i : ι) : (LinearMap.proj i : (∀ i, B i) →ₗ[R] B i) ∘ₗ LinearMap.pi J = J i := rfl
  refine ⟨funext fun i ↦ (h i).apply_one, fun a ↦ hinj _ _ fun i ↦ ?_, fun a ↦ hinj _ _ fun i ↦ ?_⟩
  · rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hp, (h i).right, LinearMap.rTensor_tmul]
    rfl
  · rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hp, (h i).left, LinearMap.rTensor_tmul]
    rfl

section Characters

variable {M : Type u} [CommGroup M]

/-- Suppose that for every `R'`-algebra `B` the group `G(B)` of points of `Spec A` is the group of homomorphisms `M → Bˣ`,
functorially in `B`. (So the base change of `Spec A` to `R'` is the diagonalizable group `D(M)`.) Then there is an invariant
integral on `A` with values in `R'`. -/
theorem exists_of_characters
    (c : ∀ (B : Type u) [CommRing B] [Algebra R' B] [Algebra R B] [IsScalarTower R R' B],
      WithConv (A →ₐ[R] B) ≃* (M →* Bˣ))
    (hc : ∀ (B B' : Type u) [CommRing B] [Algebra R' B] [Algebra R B] [IsScalarTower R R' B] [CommRing B']
      [Algebra R' B'] [Algebra R B'] [IsScalarTower R R' B'] (φ : B →ₐ[R'] B') (x : WithConv (A →ₐ[R] B)) (m : M),
      (c B' (WithConv.toConv ((φ.restrictScalars R).comp x.ofConv)) m : B') = φ (c B x m : B)) :
    ∃ J : A →ₗ[R] R', IsInvariantIntegral J := by
  classical
  -- the point of `Spec A` with values in `R'[M]` which corresponds to `M → R'[M]ˣ`
  let B₀ := MonoidAlgebra R' M
  let χ₀ : M →* B₀ˣ := MonoidHom.toHomUnits (MonoidAlgebra.of R' M)
  let ψ : A →ₐ[R] B₀ := ((c B₀).symm χ₀).ofConv
  have hψ (m : M) : (c B₀ (WithConv.toConv ψ) m : B₀) = MonoidAlgebra.single m 1 := by
    change (c B₀ ((c B₀).symm χ₀) m : B₀) = _
    rw [MulEquiv.apply_symm_apply]
    rfl
  -- the points of `Spec A` with values in `(R' ⊗ A)[M]`
  let B₁ := R' ⊗[R] A
  let B := MonoidAlgebra B₁ M
  let κ : M →* B₁ˣ := c B₁ (WithConv.toConv (Algebra.TensorProduct.includeRight : A →ₐ[R] B₁))
  let j : B₁ →ₐ[R'] B := MonoidAlgebra.singleOneAlgHom
  let g : B₀ →ₐ[R'] B := MonoidAlgebra.lift R' B M (MonoidAlgebra.of B₁ M)
  let l : B₀ →ₐ[R'] B := MonoidAlgebra.lift R' B M
    { toFun m := MonoidAlgebra.single m (κ m : B₁)
      map_one' := by rw [_root_.map_one]; rfl
      map_mul' m n := by rw [MonoidAlgebra.single_mul_single, map_mul, Units.val_mul] }
  let p₁ : WithConv (A →ₐ[R] B) := WithConv.toConv ((g.restrictScalars R).comp ψ)
  let p₂ : WithConv (A →ₐ[R] B) := WithConv.toConv ((j.restrictScalars R).comp Algebra.TensorProduct.includeRight)
  let p : WithConv (A →ₐ[R] B) := WithConv.toConv ((l.restrictScalars R).comp ψ)
  have h₁ (m : M) : (c B p₁ m : B) = MonoidAlgebra.single m 1 := by
    refine (hc B₀ B g (WithConv.toConv ψ) m).trans ?_
    rw [hψ]
    exact (MonoidAlgebra.lift_single _ _ _).trans (one_smul R' _)
  have h₂ (m : M) : (c B p₂ m : B) = MonoidAlgebra.single 1 (κ m : B₁) :=
    hc B₁ B j (WithConv.toConv Algebra.TensorProduct.includeRight) m
  have h₃ (m : M) : (c B p m : B) = MonoidAlgebra.single m (κ m : B₁) := by
    refine (hc B₀ B l (WithConv.toConv ψ) m).trans ?_
    rw [hψ]
    exact (MonoidAlgebra.lift_single _ _ _).trans (one_smul R' _)
  have h₁₂ : p₁ * p₂ = p := by
    refine (c B).injective (MonoidHom.ext fun m ↦ Units.ext ?_)
    rw [map_mul, MonoidHom.mul_apply, Units.val_mul, h₁, h₂, h₃, MonoidAlgebra.single_mul_single, mul_one, one_mul]
  have h₂₁ : p₂ * p₁ = p := by
    refine (c B).injective (MonoidHom.ext fun m ↦ Units.ext ?_)
    rw [map_mul, MonoidHom.mul_apply, Units.val_mul, h₁, h₂, h₃, MonoidAlgebra.single_mul_single, mul_one, one_mul]
  -- the coefficient of the unit of `M`
  let ε : B →ₗ[R'] B₁ := Finsupp.lapply (R := R') (1 : M) ∘ₗ (MonoidAlgebra.coeffLinearEquiv R').toLinearMap
  let ε₀ : B₀ →ₗ[R'] R' := Finsupp.lapply (R := R') (1 : M) ∘ₗ (MonoidAlgebra.coeffLinearEquiv R').toLinearMap
  have hε (m : M) (b : B₁) : ε (MonoidAlgebra.single m b) = if m = 1 then b else 0 := by
    change (Finsupp.single m b) 1 = _
    rw [Finsupp.single_apply]
  have hε₀ (m : M) (r : R') : ε₀ (MonoidAlgebra.single m r) = if m = 1 then r else 0 := by
    change (Finsupp.single m r) 1 = _
    rw [Finsupp.single_apply]
  let J : A →ₗ[R] R' := ε₀.restrictScalars R ∘ₗ ψ.toLinearMap
  have hl (x : B₀) : ε (l x) = ε₀ x ⊗ₜ 1 := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, add_tmul]
    | single m r =>
      have : l (MonoidAlgebra.single m r) = r • MonoidAlgebra.single m (κ m : B₁) := MonoidAlgebra.lift_single _ _ _
      rw [this, map_smul, hε, hε₀]
      split_ifs with hm
      · subst hm
        rw [_root_.map_one, Units.val_one, Algebra.TensorProduct.one_def, smul_tmul', smul_eq_mul, mul_one]
      · simp
  have hg (x : B₀) (b : B₁) : ε (g x * j b) = ε₀ x • b := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, add_mul, add_smul, hx, hy]
    | single m r =>
      have : g (MonoidAlgebra.single m r) = r • MonoidAlgebra.single m (1 : B₁) := MonoidAlgebra.lift_single _ _ _
      have hj : j b = MonoidAlgebra.single 1 b := rfl
      rw [this, hj, smul_mul_assoc, MonoidAlgebra.single_mul_single, mul_one, one_mul, map_smul, hε, hε₀]
      split_ifs <;> simp
  have key (z : A ⊗[R] A) : ε (Algebra.TensorProduct.lift p₁.ofConv p₂.ofConv (fun _ _ ↦ Commute.all _ _) z) =
      J.rTensor A z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      rw [Algebra.TensorProduct.lift_tmul, LinearMap.rTensor_tmul]
      refine (hg (ψ x) (1 ⊗ₜ y)).trans ?_
      rw [smul_tmul', smul_eq_mul, mul_one]
      rfl
  have key' (z : A ⊗[R] A) : ε (Algebra.TensorProduct.lift p₂.ofConv p₁.ofConv (fun _ _ ↦ Commute.all _ _) z) =
      J.rTensor A (TensorProduct.comm R A A z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      rw [Algebra.TensorProduct.lift_tmul, TensorProduct.comm_tmul, LinearMap.rTensor_tmul, mul_comm]
      refine (hg (ψ y) (1 ⊗ₜ x)).trans ?_
      rw [smul_tmul', smul_eq_mul, mul_one]
      rfl
  refine ⟨J, ⟨?_, fun a ↦ ?_, fun a ↦ ?_⟩⟩
  · change ε₀ (ψ 1) = 1
    rw [_root_.map_one]
    exact (hε₀ 1 1).trans (ite_eq_left rfl)
  · rw [← key]
    refine (congrArg ε (AlgHom.convMul_apply p₁ p₂ a).symm).trans ?_
    rw [h₁₂]
    exact hl (ψ a)
  · rw [← key']
    refine (congrArg ε (AlgHom.convMul_apply p₂ p₁ a).symm).trans ?_
    rw [h₂₁]
    exact hl (ψ a)

end Characters

end IsInvariantIntegral
