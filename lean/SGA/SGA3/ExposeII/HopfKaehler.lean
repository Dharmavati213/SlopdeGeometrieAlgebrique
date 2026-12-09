/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIIA.HeightOneFlat


/-!
# SGA 3, Exposé II, 4.11.4 a) for affine groups: `Ω¹_{G/S} ≅ π^*(ω_{G/S})`

Let `A` be a commutative Hopf algebra over `R` (`G = Spec A` over `S = Spec R`), `ω = I / I²` with
`I` the augmentation ideal.

* `hopfShearEquiv`: the shear `a ⊗ b ↦ (a ⊗ 1) Δ(b)` is an automorphism of the `A`-algebra
  `A ⊗_R A` (left factor), with inverse `a ⊗ b ↦ (a ⊗ 1) (S ⊗ id)(Δ(b))` (`S` the antipode). The two
  identities are coassociativity and the antipode axioms, as identities of linear maps
  (`hopfShear_antipode_comul`, `hopfUnshear_comul`).
* `counitRight_comp_hopfShear`: `(id ⊗ ε) ∘ shear = μ`, so the shear sends the kernel of the
  multiplication (whose cotangent module is `Ω_{A/R}`) to the kernel of `id ⊗ ε`
  (`hopfShearCotangentEquiv`), the augmentation ideal of `A ⊗_R A` over `A` (`ker_counitRight_eq`).
* `kaehlerEquivTensorCotangent`: **4.11.4 a)**, `Ω_{A/R} ≅ A ⊗_R ω` as `A`-modules, with VII_A's
  `cotangentBaseChange` (the cotangent module of the augmentation ideal commutes with base change).

* `free_kaehler`, `finite_kaehler`, `projective_kaehler`, `finrank_kaehler`: so `Ω_{A/R}` is free,
  finitely generated, projective over `A` when `ω` is so over `R`, with the same rank (SGA: `Ω` is
  locally free if `ω` is).

SGA deduces this from I 6.8.1 (equivariant modules); the shear is that argument for `G` acting on
itself.
-/

universe u

open TensorProduct

namespace SGA.SGA3.ExposeII

variable {R A : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A]

variable (R A) in
/-- The hopfShear `a ⊗ b ↦ (a ⊗ 1) Δ(b)` of `A ⊗_R A`, an `A`-algebra map for the left factor. -/
noncomputable def hopfShear : A ⊗[R] A →ₐ[A] A ⊗[R] A :=
  Algebra.TensorProduct.lift (Algebra.TensorProduct.includeLeft) (Bialgebra.comulAlgHom R A)
    fun _ _ ↦ Commute.all _ _

variable (R A) in
/-- The inverse hopfShear `a ⊗ b ↦ (a ⊗ 1) (S ⊗ id)(Δ(b))`. -/
noncomputable def hopfUnshear : A ⊗[R] A →ₐ[A] A ⊗[R] A :=
  Algebra.TensorProduct.lift (Algebra.TensorProduct.includeLeft)
    ((Algebra.TensorProduct.map (HopfAlgebra.antipodeAlgHom R A) (AlgHom.id R A)).comp
      (Bialgebra.comulAlgHom R A)) fun _ _ ↦ Commute.all _ _

/-- Left multiplication by `x ⊗ 1` on `A ⊗ A` is `(μ ⊗ id) ∘ assoc⁻¹ ∘ (x ⊗ -)`. -/
lemma tmul_one_mul (x : A) (w : A ⊗[R] A) :
    (x ⊗ₜ[R] (1 : A)) * w = (LinearMap.mul' R A).rTensor A
      ((TensorProduct.assoc R A A A).symm (x ⊗ₜ w)) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul y z => simp
  | add w w' hw hw' => rw [mul_add, hw, hw', TensorProduct.tmul_add, map_add, map_add]

variable (R A) in
lemma hopfShear_linear : (hopfShear R A).toLinearMap.restrictScalars R =
    (LinearMap.mul' R A).rTensor A ∘ₗ (TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ
      (Coalgebra.comul (R := R) (A := A)).lTensor A := by
  refine TensorProduct.ext' fun x y ↦ ?_
  change (x ⊗ₜ[R] (1 : A)) * Coalgebra.comul y = _
  rw [tmul_one_mul]
  rfl

variable (R A) in
lemma hopfUnshear_linear : (hopfUnshear R A).toLinearMap.restrictScalars R =
    (LinearMap.mul' R A).rTensor A ∘ₗ (TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ
      ((HopfAlgebra.antipode R).rTensor A ∘ₗ Coalgebra.comul (R := R) (A := A)).lTensor A := by
  refine TensorProduct.ext' fun x y ↦ ?_
  change (x ⊗ₜ[R] (1 : A)) * (Algebra.TensorProduct.map (HopfAlgebra.antipodeAlgHom R A)
    (AlgHom.id R A) (Coalgebra.comul y)) = _
  rw [tmul_one_mul]
  rfl

lemma rTensor_antipode_comm (w : A ⊗[R] A) :
    (Coalgebra.comul (R := R) (A := A)).lTensor A ((HopfAlgebra.antipode R).rTensor A w) =
      (HopfAlgebra.antipode R).rTensor (A ⊗[R] A)
        ((Coalgebra.comul (R := R) (A := A)).lTensor A w) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
    LinearMap.rTensor_comp_lTensor]

lemma assoc_symm_rTensor (w : A ⊗[R] (A ⊗[R] A)) (f : A →ₗ[R] A) :
    (TensorProduct.assoc R A A A).symm (f.rTensor (A ⊗[R] A) w) =
      (f.rTensor A).rTensor A ((TensorProduct.assoc R A A A).symm w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul x yz =>
    induction yz using TensorProduct.induction_on with
    | zero => simp
    | tmul y z => rfl
    | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
  | add u v hu hv => simp only [map_add, hu, hv]

/-- The key identity: `(μ ⊗ id)(assoc⁻¹((id ⊗ Δ)((S ⊗ id)(Δ b)))) = 1 ⊗ b`. -/
lemma hopfShear_antipode_comul (b : A) :
    (LinearMap.mul' R A).rTensor A ((TensorProduct.assoc R A A A).symm
      ((Coalgebra.comul (R := R) (A := A)).lTensor A
        ((HopfAlgebra.antipode R).rTensor A (Coalgebra.comul b)))) = (1 : A) ⊗ₜ[R] b := by
  rw [rTensor_antipode_comm, assoc_symm_rTensor, Coalgebra.coassoc_symm_apply]
  have e (f : A ⊗[R] A →ₗ[R] A) (g : A →ₗ[R] A ⊗[R] A) (w : A ⊗[R] A) :
      f.rTensor A (g.rTensor A w) = (f ∘ₗ g).rTensor A w := by
    rw [LinearMap.rTensor_comp]
    rfl
  have e' (f : A ⊗[R] A →ₗ[R] A ⊗[R] A) (g : A →ₗ[R] A ⊗[R] A) (w : A ⊗[R] A) :
      f.rTensor A (g.rTensor A w) = (f ∘ₗ g).rTensor A w := by
    rw [LinearMap.rTensor_comp]
    rfl
  rw [e', e, HopfAlgebra.mul_antipode_rTensor_comul, LinearMap.rTensor_comp, LinearMap.comp_apply,
    Coalgebra.rTensor_counit_comul]
  simp

lemma assoc_symm_lTensor_rTensor (w : A ⊗[R] (A ⊗[R] A)) (f : A →ₗ[R] A) :
    (TensorProduct.assoc R A A A).symm ((f.rTensor A).lTensor A w) =
      (f.lTensor A).rTensor A ((TensorProduct.assoc R A A A).symm w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul x yz =>
    induction yz using TensorProduct.induction_on with
    | zero => simp
    | tmul y z => rfl
    | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
  | add u v hu hv => simp only [map_add, hu, hv]

/-- The second identity: `(μ ⊗ id)(assoc⁻¹((id ⊗ (S ⊗ id) ∘ Δ)(Δ b))) = 1 ⊗ b`. -/
lemma hopfUnshear_comul (b : A) :
    (LinearMap.mul' R A).rTensor A ((TensorProduct.assoc R A A A).symm
      (((HopfAlgebra.antipode R).rTensor A ∘ₗ Coalgebra.comul (R := R) (A := A)).lTensor A
        (Coalgebra.comul b))) = (1 : A) ⊗ₜ[R] b := by
  rw [LinearMap.lTensor_comp, LinearMap.comp_apply, assoc_symm_lTensor_rTensor,
    Coalgebra.coassoc_symm_apply]
  have e (f : A ⊗[R] A →ₗ[R] A) (g : A →ₗ[R] A ⊗[R] A) (w : A ⊗[R] A) :
      f.rTensor A (g.rTensor A w) = (f ∘ₗ g).rTensor A w := by
    rw [LinearMap.rTensor_comp]
    rfl
  have e' (f : A ⊗[R] A →ₗ[R] A ⊗[R] A) (g : A →ₗ[R] A ⊗[R] A) (w : A ⊗[R] A) :
      f.rTensor A (g.rTensor A w) = (f ∘ₗ g).rTensor A w := by
    rw [LinearMap.rTensor_comp]
    rfl
  rw [e', e, HopfAlgebra.mul_antipode_lTensor_comul, LinearMap.rTensor_comp, LinearMap.comp_apply,
    Coalgebra.rTensor_counit_comul]
  simp

variable (R A) in
lemma hopfShear_comp_hopfUnshear : (hopfShear R A).comp (hopfUnshear R A) = AlgHom.id A _ := by
  refine Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.ext fun b ↦ ?_)
  change hopfShear R A (hopfUnshear R A ((1 : A) ⊗ₜ b)) = (1 : A) ⊗ₜ b
  have h1 : hopfUnshear R A ((1 : A) ⊗ₜ b) =
      (HopfAlgebra.antipode R).rTensor A (Coalgebra.comul (R := R) b) := by
    rw [hopfUnshear, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  rw [h1, ← AlgHom.toLinearMap_apply, ← LinearMap.restrictScalars_apply (R := R) (S := A),
    hopfShear_linear]
  exact hopfShear_antipode_comul b

variable (R A) in
lemma hopfUnshear_comp_hopfShear : (hopfUnshear R A).comp (hopfShear R A) = AlgHom.id A _ := by
  refine Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.ext fun b ↦ ?_)
  change hopfUnshear R A (hopfShear R A ((1 : A) ⊗ₜ b)) = (1 : A) ⊗ₜ b
  have h1 : hopfShear R A ((1 : A) ⊗ₜ b) = Coalgebra.comul (R := R) b := by
    rw [hopfShear, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  rw [h1, ← AlgHom.toLinearMap_apply, ← LinearMap.restrictScalars_apply (R := R) (S := A),
    hopfUnshear_linear]
  exact hopfUnshear_comul b

variable (R A) in
/-- **The hopfShear isomorphism** `A ⊗ A ≅ A ⊗ A`, `a ⊗ b ↦ (a ⊗ 1) Δ(b)`, of `A`-algebras. -/
noncomputable def hopfShearEquiv : A ⊗[R] A ≃ₐ[A] A ⊗[R] A :=
  AlgEquiv.ofAlgHom (hopfShear R A) (hopfUnshear R A) (hopfShear_comp_hopfUnshear R A)
    (hopfUnshear_comp_hopfShear R A)

variable (R A) in
/-- `a ⊗ b ↦ a ε(b)`, the counit of `A ⊗ A` over `A`. -/
noncomputable def counitRight : A ⊗[R] A →ₐ[A] A :=
  Algebra.TensorProduct.lift (AlgHom.id A A) ((Algebra.ofId R A).comp (Bialgebra.counitAlgHom R A))
    fun _ _ ↦ Commute.all _ _

variable (R A) in
/-- The multiplication `a ⊗ b ↦ a b`, as a map of `A`-algebras. -/
noncomputable def mulAlgHomLeft : A ⊗[R] A →ₐ[A] A :=
  Algebra.TensorProduct.lift (AlgHom.id A A) (AlgHom.id R A) fun _ _ ↦ Commute.all _ _

variable (R A) in
/-- `(id ⊗ ε) ∘ hopfShear = μ`. -/
lemma counitRight_comp_hopfShear : (counitRight R A).comp (hopfShear R A) = mulAlgHomLeft R A := by
  refine Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.ext fun b ↦ ?_)
  change counitRight R A (hopfShear R A ((1 : A) ⊗ₜ b)) = (1 : A) * b
  rw [hopfShear, Algebra.TensorProduct.lift_tmul, map_one, one_mul, one_mul]
  have h : (counitRight R A).toLinearMap.restrictScalars R =
      (TensorProduct.rid R A).toLinearMap ∘ₗ (Coalgebra.counit (R := R) (A := A)).lTensor A := by
    refine TensorProduct.ext' fun x y ↦ ?_
    change x * algebraMap R A (Coalgebra.counit y) = _
    simp [Algebra.smul_def, mul_comm]
  change (counitRight R A).toLinearMap.restrictScalars R (Coalgebra.comul b) = b
  rw [h, LinearMap.comp_apply, Coalgebra.lTensor_counit_comul]
  simp

/-- Equal ideals have the same cotangent module. -/
def cotangentEquivOfEq {S B : Type*} [CommRing S] [CommRing B] [Algebra S B] {I J : Ideal B}
    (h : I = J) : I.Cotangent ≃ₗ[S] J.Cotangent := by
  subst h
  exact LinearEquiv.refl S I.Cotangent

variable (R A) in
lemma ker_mulAlgHomLeft_le : RingHom.ker (mulAlgHomLeft R A) ≤
    (RingHom.ker (counitRight R A)).comap (hopfShear R A) := fun x hx ↦ by
  change counitRight R A (hopfShear R A x) = 0
  rw [← AlgHom.comp_apply, counitRight_comp_hopfShear]
  exact hx

variable (R A) in
lemma ker_counitRight_le : RingHom.ker (counitRight R A) ≤
    (RingHom.ker (mulAlgHomLeft R A)).comap (hopfUnshear R A) := fun x hx ↦ by
  change mulAlgHomLeft R A (hopfUnshear R A x) = 0
  rw [← counitRight_comp_hopfShear, AlgHom.comp_apply, ← AlgHom.comp_apply (hopfShear R A),
    hopfShear_comp_hopfUnshear, AlgHom.id_apply]
  exact hx

variable (R A) in
/-- The hopfShear identifies the cotangent modules of `ker μ` and of `ker (id ⊗ ε)`. -/
noncomputable def hopfShearCotangentEquiv :
    (RingHom.ker (mulAlgHomLeft R A)).Cotangent ≃ₗ[A] (RingHom.ker (counitRight R A)).Cotangent :=
  LinearEquiv.ofLinearMap
    (Ideal.mapCotangent _ _ (hopfShear R A) (ker_mulAlgHomLeft_le R A))
    (Ideal.mapCotangent _ _ (hopfUnshear R A) (ker_counitRight_le R A))
    (LinearMap.ext fun x ↦ by
      obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ x
      rw [LinearMap.comp_apply, Ideal.mapCotangent_toCotangent, Ideal.mapCotangent_toCotangent,
        LinearMap.id_apply]
      congr 1
      apply Subtype.ext
      exact AlgHom.congr_fun (hopfShear_comp_hopfUnshear R A) x.1)
    (LinearMap.ext fun x ↦ by
      obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ x
      rw [LinearMap.comp_apply, Ideal.mapCotangent_toCotangent, Ideal.mapCotangent_toCotangent,
        LinearMap.id_apply]
      congr 1
      apply Subtype.ext
      exact AlgHom.congr_fun (hopfUnshear_comp_hopfShear R A) x.1)

variable (R A) in
lemma kaehlerIdeal_eq : KaehlerDifferential.ideal R A = RingHom.ker (mulAlgHomLeft R A) := by
  have h : (Algebra.TensorProduct.lmul' R : A ⊗[R] A →ₐ[R] A).toLinearMap =
      (mulAlgHomLeft R A).toLinearMap.restrictScalars R :=
    TensorProduct.ext' fun x y ↦ by
      change x * y = x * y
      rfl
  ext x
  change Algebra.TensorProduct.lmul' R x = 0 ↔ mulAlgHomLeft R A x = 0
  rw [show Algebra.TensorProduct.lmul' R x = mulAlgHomLeft R A x from congr($h x)]

variable (R A) in
lemma ker_counitRight_eq : RingHom.ker (counitRight R A) = ExposeVIIA.augIdeal A (A ⊗[R] A) := by
  have h : Bialgebra.counitAlgHom A (A ⊗[R] A) = counitRight R A :=
    Algebra.TensorProduct.ext' fun x y ↦ by
      change Coalgebra.counit (R := A) (x ⊗ₜ[R] y) = x * algebraMap R A (Coalgebra.counit y)
      rw [TensorProduct.counit_tmul, Algebra.smul_def, mul_comm]
      rfl
  rw [ExposeVIIA.augIdeal, h]

variable (R A) in
/-- **II 4.11.4 a)** for an affine group `G = Spec A` over `Spec R`: `Ω_{A/R} ≅ A ⊗_R ω_{G/S}`, so
`Ω¹_{G/S} = π^*(ω_{G/S})`. Through the hopfShear `a ⊗ b ↦ (a ⊗ 1) Δ(b)` of `A ⊗ A`, which sends the
kernel of the multiplication to the kernel of `id ⊗ ε`, then VII_A's `cotangentBaseChange`. -/
noncomputable def kaehlerEquivTensorCotangent :
    Ω[A⁄R] ≃ₗ[A] A ⊗[R] (ExposeVIIA.augIdeal R A).Cotangent :=
  ((cotangentEquivOfEq (kaehlerIdeal_eq R A)).trans (hopfShearCotangentEquiv R A)).trans
    ((cotangentEquivOfEq (ker_counitRight_eq R A)).trans
      (ExposeVIIA.cotangentBaseChange R A A).symm)

section Consequences

variable (R A)

/-- **II 4.11.4 a)**: if `ω` is free over `R`, then `Ω_{A/R}` is free over `A`. -/
theorem free_kaehler [Module.Free R (ExposeVIIA.augIdeal R A).Cotangent] :
    Module.Free A Ω[A⁄R] :=
  Module.Free.of_equiv (kaehlerEquivTensorCotangent R A).symm

/-- **II 4.11.4 a)**: if `ω` is finitely generated over `R`, then `Ω_{A/R}` is finitely generated
over `A`. -/
theorem finite_kaehler [Module.Finite R (ExposeVIIA.augIdeal R A).Cotangent] :
    Module.Finite A Ω[A⁄R] :=
  Module.Finite.equiv (kaehlerEquivTensorCotangent R A).symm

/-- **II 4.11.4 a)**: if `ω` is projective over `R`, then `Ω_{A/R}` is projective over `A`. -/
theorem projective_kaehler [Module.Projective R (ExposeVIIA.augIdeal R A).Cotangent] :
    Module.Projective A Ω[A⁄R] :=
  Module.Projective.of_equiv (kaehlerEquivTensorCotangent R A).symm

/-- **II 4.11.4 a)**: if `ω` is free of rank `n` over `R`, so is `Ω_{A/R}` over `A`. -/
theorem finrank_kaehler [Nontrivial A] [Module.Free R (ExposeVIIA.augIdeal R A).Cotangent]
    [Module.Finite R (ExposeVIIA.augIdeal R A).Cotangent] [Nontrivial R] [StrongRankCondition R] :
    Module.finrank A Ω[A⁄R] = Module.finrank R (ExposeVIIA.augIdeal R A).Cotangent := by
  rw [(kaehlerEquivTensorCotangent R A).finrank_eq, Module.finrank_baseChange]

end Consequences

end SGA.SGA3.ExposeII
