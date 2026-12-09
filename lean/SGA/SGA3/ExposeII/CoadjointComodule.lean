/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.LieAdjointConvolution
import SGA.Foundations.GroupScheme.LieCotangent
import SGA.Foundations.CommAlg.Comodule


/-!
# SGA 3, Exposé II, 4.11.4 b): `ω` as a comodule, inducing the adjoint action

Let `G = Spec A` be an affine group over `R`, `I` the augmentation ideal and `ω = I/I²`.

* `coadAlgHom`: the conjugation `G × G → G`, `(x, g) ↦ g⁻¹ x g`, on functions:
  `a ↦ ∑ a₂ ⊗ S(a₁) a₃`. It is the point `g⁻¹ x g` of `G(A ⊗ A)` for the two inclusions, so its
  coassociativity and counit (`coadAlgHom_coassoc`, `coadAlgHom_counit`) are identities in groups
  of points; mathlib has no formula for `Δ ∘ S`, and none is needed.
* `comul_comp_antipode`: for a commutative Hopf algebra, `Δ ∘ S = (S ⊗ S) ∘ τ ∘ Δ`, which is
  `(x y)⁻¹ = y⁻¹ x⁻¹` in the group of points (a step towards 4.11.5).
* `coadComodule`: **4.11.4 b)**, the induced comodule structure `ω → ω ⊗ A`,
  `[a] ↦ ∑ [a₂] ⊗ S(a₁) a₃`. It is well defined because `a ↦ [a - ε(a)]` is a derivation at the
  unit (`toOmega_mul`) and `(ε ⊗ 1) ∘ κ = ε` (`coadAlgHom_counit_left`).
* `pointDerivationsToCotangent_conj`: on `V(ω) = Lie(G)`, `Hom_R(ω, B) = Der_ε(A, B)`
  (`pointDerivationsEquivCotangent`), the contragredient of the comodule is the adjoint action
  `D ↦ g D g⁻¹` (`HopfAdjoint.conj`, which is `Ad` by `AffineLie.pointDerivation_conj`). The key
  identity `μ ∘ (D ⊗ g) ∘ κ = g⁻¹ D g` (`mul_map_comp_coadAlgHom`) is proved over the dual numbers.
* `dualActionHom`: footnote (87), the generalized adjoint operation. A comodule `M` gives, for every
  `B` and every `B`-module `N`, a `B`-linear action of `G(B)` on `Hom_R(M, N)`, by
  `φ ↦ (n ⊗ b ↦ b n) ∘ (φ ⊗ g⁻¹) ∘ coact`. For `M = ω`, `N = B` it is `Ad`
  (`dualAction_coadComodule`). SGA's functoriality in `N(Y)` is not stated.

SGA gets the structure from I 6.8.2, for any base; here the base is affine and `G` is affine.
-/

universe u

open TensorProduct WithConv

attribute [local instance] AffOver.pointsGroup

namespace SGA.SGA3.ExposeII

namespace Coadjoint

variable {R A : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A]

/-- Composition with an algebra map `C → C'`: a homomorphism of groups of points. -/
noncomputable def postComp {C C' : Type u} [CommRing C] [Algebra R C] [CommRing C']
    [Algebra R C'] (ψ : C →ₐ[R] C') : WithConv (A →ₐ[R] C) →* WithConv (A →ₐ[R] C') where
  toFun f := toConv (ψ.comp f.ofConv)
  map_one' := by
    refine congrArg toConv (AlgHom.ext fun a ↦ ?_)
    exact ψ.commutes _
  map_mul' f g := congrArg toConv (AlgHom.comp_convMul_distrib ψ f g)

lemma ofConv_postComp {C C' : Type u} [CommRing C] [Algebra R C] [CommRing C'] [Algebra R C']
    (ψ : C →ₐ[R] C') (f : WithConv (A →ₐ[R] C)) : (postComp ψ f).ofConv = ψ.comp f.ofConv := rfl

variable (R A) in
/-- The left inclusion `A → A ⊗ A`, a point of `G(A ⊗ A)`. -/
noncomputable abbrev incL : WithConv (A →ₐ[R] A ⊗[R] A) :=
  toConv Algebra.TensorProduct.includeLeft

variable (R A) in
/-- The right inclusion `A → A ⊗ A`, a point of `G(A ⊗ A)`. -/
noncomputable abbrev incR : WithConv (A →ₐ[R] A ⊗[R] A) :=
  toConv Algebra.TensorProduct.includeRight

variable (R A) in
/-- **II 4.11.4 b)**: the conjugation `G × G → G`, `(x, g) ↦ g⁻¹ x g`, on functions: the point
`g⁻¹ x g` of `G(A ⊗ A)` for the two projections `x`, `g`. In Sweedler's notation,
`a ↦ ∑ a₂ ⊗ S(a₁) a₃`. -/
noncomputable def coadAlgHom : A →ₐ[R] A ⊗[R] A := ((incR R A)⁻¹ * incL R A * incR R A).ofConv

/-- The comultiplication is the product of the two inclusions in `G(A ⊗ A)`. -/
lemma comul_eq_incL_mul_incR :
    Bialgebra.comulAlgHom R A = (incL R A * incR R A).ofConv := by
  refine AlgHom.toLinearMap_injective (toConv_injective ?_)
  rw [AlgHom.toLinearMap_convMul]
  have h : LinearMap.mul' R (A ⊗[R] A) ∘ₗ
      TensorProduct.map (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A)
        (B := A)).toLinearMap (Algebra.TensorProduct.includeRight (R := R) (A := A)
          (B := A)).toLinearMap = LinearMap.id := by
    ext a b
    simp
  change _ = toConv (LinearMap.mul' R (A ⊗[R] A) ∘ₗ TensorProduct.map _ _ ∘ₗ Coalgebra.comul)
  rw [← LinearMap.comp_assoc, h, LinearMap.id_comp]
  rfl

lemma postComp_conj {C C' : Type u} [CommRing C] [Algebra R C] [CommRing C'] [Algebra R C']
    (ψ : C →ₐ[R] C') (x g : WithConv (A →ₐ[R] C)) :
    ψ.comp (g⁻¹ * x * g).ofConv = (((postComp ψ) g)⁻¹ * postComp ψ x * postComp ψ g).ofConv := by
  rw [← ofConv_postComp, map_mul, map_mul, map_inv]

section Coassoc

omit [CommRing R] [CommRing A] [HopfAlgebra R A] in
lemma conj_conj {G : Type*} [Group G] (x g h : G) :
    h⁻¹ * (g⁻¹ * x * g) * h = h⁻¹ * g⁻¹ * x * (g * h) := by
  group

variable (R A) in
/-- The three inclusions `A → A ⊗ (A ⊗ A)`. -/
noncomputable abbrev inc₁ : WithConv (A →ₐ[R] A ⊗[R] (A ⊗[R] A)) :=
  toConv Algebra.TensorProduct.includeLeft

variable (R A) in
@[inherit_doc inc₁]
noncomputable abbrev inc₂ : WithConv (A →ₐ[R] A ⊗[R] (A ⊗[R] A)) :=
  toConv (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft)

variable (R A) in
@[inherit_doc inc₁]
noncomputable abbrev inc₃ : WithConv (A →ₐ[R] A ⊗[R] (A ⊗[R] A)) :=
  toConv (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight)

/-- **II 4.11.4 b)**: the conjugation coaction is coassociative:
`(gh)⁻¹ x (gh) = h⁻¹ (g⁻¹ x g) h`. -/
theorem coadAlgHom_coassoc :
    (Algebra.TensorProduct.assoc R R R A A A).toAlgHom.comp
      ((Algebra.TensorProduct.map (coadAlgHom R A) (AlgHom.id R A)).comp (coadAlgHom R A)) =
    (Algebra.TensorProduct.map (AlgHom.id R A) (Bialgebra.comulAlgHom R A)).comp
      (coadAlgHom R A) := by
  let ψ₁ : A ⊗[R] A →ₐ[R] A ⊗[R] (A ⊗[R] A) :=
    (Algebra.TensorProduct.assoc R R R A A A).toAlgHom.comp
      (Algebra.TensorProduct.map (coadAlgHom R A) (AlgHom.id R A))
  let χ : A ⊗[R] A →ₐ[R] A ⊗[R] (A ⊗[R] A) :=
    (Algebra.TensorProduct.assoc R R R A A A).toAlgHom.comp Algebra.TensorProduct.includeLeft
  let ψ₂ : A ⊗[R] A →ₐ[R] A ⊗[R] (A ⊗[R] A) :=
    Algebra.TensorProduct.map (AlgHom.id R A) (Bialgebra.comulAlgHom R A)
  let ι : A ⊗[R] A →ₐ[R] A ⊗[R] (A ⊗[R] A) := Algebra.TensorProduct.includeRight
  have e₁ : postComp ψ₁ (incR R A) = inc₃ R A :=
    congrArg toConv (AlgHom.ext fun a ↦ by
      simp [ψ₁, Algebra.TensorProduct.one_def, Algebra.TensorProduct.assoc_tmul])
  have e₂ : postComp ψ₁ (incL R A) = postComp χ (toConv (coadAlgHom R A)) :=
    congrArg toConv (AlgHom.ext fun a ↦ by simp [ψ₁, χ])
  have e₃ : postComp χ (incL R A) = inc₁ R A :=
    congrArg toConv (AlgHom.ext fun a ↦ by
      simp [χ, Algebra.TensorProduct.one_def, Algebra.TensorProduct.assoc_tmul])
  have e₄ : postComp χ (incR R A) = inc₂ R A :=
    congrArg toConv (AlgHom.ext fun a ↦ by
      simp [χ, Algebra.TensorProduct.assoc_tmul])
  have e₅ : postComp ψ₂ (incL R A) = inc₁ R A :=
    congrArg toConv (AlgHom.ext fun a ↦ by simp [ψ₂])
  have e₆ : postComp ψ₂ (incR R A) = postComp ι (toConv (Bialgebra.comulAlgHom R A)) :=
    congrArg toConv (AlgHom.ext fun a ↦ by simp [ψ₂, ι])
  have e₇ : postComp ι (incL R A) = inc₂ R A := rfl
  have e₈ : postComp ι (incR R A) = inc₃ R A := rfl
  have hc : toConv (coadAlgHom R A) = (incR R A)⁻¹ * incL R A * incR R A := rfl
  have hΔ : toConv (Bialgebra.comulAlgHom R A) = incL R A * incR R A := by
    rw [comul_eq_incL_mul_incR]
  rw [← AlgHom.comp_assoc]
  change ψ₁.comp (coadAlgHom R A) = ψ₂.comp (coadAlgHom R A)
  rw [← ofConv_postComp, ← ofConv_postComp, hc, map_mul, map_mul, map_inv, map_mul, map_mul,
    map_inv, e₁, e₂, e₅, e₆, hc, hΔ, map_mul, map_mul, map_inv, map_mul, e₃, e₄, e₇, e₈]
  congr 1
  rw [show (inc₂ R A * inc₃ R A)⁻¹ = (inc₃ R A)⁻¹ * (inc₂ R A)⁻¹ from
    mul_inv_rev (inc₂ R A) (inc₃ R A)]
  exact conj_conj (inc₁ R A) (inc₂ R A) (inc₃ R A)

omit [CommRing R] [CommRing A] [HopfAlgebra R A] in
lemma one_inv_mul_mul_one {G : Type*} [Group G] (x : G) : (1 : G)⁻¹ * x * 1 = x := by
  group

omit [CommRing R] [CommRing A] [HopfAlgebra R A] in
lemma inv_mul_one_mul {G : Type*} [Group G] (g : G) : g⁻¹ * 1 * g = 1 := by
  group

/-- The counit: `1⁻¹ x 1 = x`. -/
theorem coadAlgHom_counit :
    (Algebra.TensorProduct.rid R R A).toAlgHom.comp
      ((Algebra.TensorProduct.map (AlgHom.id R A) (Bialgebra.counitAlgHom R A)).comp
        (coadAlgHom R A)) = AlgHom.id R A := by
  let ψ : A ⊗[R] A →ₐ[R] A := (Algebra.TensorProduct.rid R R A).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id R A) (Bialgebra.counitAlgHom R A))
  have e₁ : postComp ψ (incL R A) = toConv (AlgHom.id R A) :=
    congrArg toConv (AlgHom.ext fun a ↦ by simp [ψ])
  have e₂ : postComp ψ (incR R A) = 1 :=
    congrArg toConv (AlgHom.ext fun a ↦ by simp [ψ, Algebra.algebraMap_eq_smul_one])
  rw [← AlgHom.comp_assoc]
  change ψ.comp (coadAlgHom R A) = _
  rw [← ofConv_postComp]
  change (postComp ψ ((incR R A)⁻¹ * incL R A * incR R A)).ofConv = _
  rw [map_mul, map_mul, map_inv, e₁, e₂, one_inv_mul_mul_one]

/-- `(ε ⊗ 1) ∘ κ = ε`: `x⁻¹ 1 x = 1`. -/
theorem coadAlgHom_counit_left :
    (Algebra.TensorProduct.lid R A).toAlgHom.comp
      ((Algebra.TensorProduct.map (Bialgebra.counitAlgHom R A) (AlgHom.id R A)).comp
        (coadAlgHom R A)) = (Algebra.ofId R A).comp (Bialgebra.counitAlgHom R A) := by
  let ψ : A ⊗[R] A →ₐ[R] A := (Algebra.TensorProduct.lid R A).toAlgHom.comp
    (Algebra.TensorProduct.map (Bialgebra.counitAlgHom R A) (AlgHom.id R A))
  have e₁ : postComp ψ (incL R A) = 1 :=
    congrArg toConv (AlgHom.ext fun a ↦ by simp [ψ, Algebra.algebraMap_eq_smul_one])
  have e₂ : postComp ψ (incR R A) = toConv (AlgHom.id R A) :=
    congrArg toConv (AlgHom.ext fun a ↦ by simp [ψ])
  rw [← AlgHom.comp_assoc]
  change ψ.comp (coadAlgHom R A) = _
  rw [← ofConv_postComp]
  change (postComp ψ ((incR R A)⁻¹ * incL R A * incR R A)).ofConv = _
  rw [map_mul, map_mul, map_inv, e₁, e₂, inv_mul_one_mul]
  rfl

omit [CommRing R] [CommRing A] [HopfAlgebra R A] in
lemma group_mul_inv_rev' {G : Type*} [Group G] (g h : G) : (g * h)⁻¹ = h⁻¹ * g⁻¹ := mul_inv_rev g h

variable (R A) in
/-- For a commutative Hopf algebra, the comultiplication reverses the antipode:
`Δ ∘ S = (S ⊗ S) ∘ τ ∘ Δ`. In the group of points this is `(x y)⁻¹ = y⁻¹ x⁻¹`. -/
theorem comul_comp_antipode :
    (Bialgebra.comulAlgHom R A).comp (HopfAlgebra.antipodeAlgHom R A) =
      (Algebra.TensorProduct.map (HopfAlgebra.antipodeAlgHom R A)
        (HopfAlgebra.antipodeAlgHom R A)).comp
        ((Algebra.TensorProduct.comm R A A).toAlgHom.comp (Bialgebra.comulAlgHom R A)) := by
  let ψ : A ⊗[R] A →ₐ[R] A ⊗[R] A := (Algebra.TensorProduct.map (HopfAlgebra.antipodeAlgHom R A)
    (HopfAlgebra.antipodeAlgHom R A)).comp (Algebra.TensorProduct.comm R A A).toAlgHom
  have e₁ : postComp ψ (incL R A) = (incR R A)⁻¹ :=
    congrArg toConv (AlgHom.ext fun a ↦ by simp [ψ])
  have e₂ : postComp ψ (incR R A) = (incL R A)⁻¹ :=
    congrArg toConv (AlgHom.ext fun a ↦ by simp [ψ])
  have hΔ : toConv (Bialgebra.comulAlgHom R A) = incL R A * incR R A := by
    rw [comul_eq_incL_mul_incR]
  rw [← AlgHom.comp_assoc]
  change (toConv (Bialgebra.comulAlgHom R A))⁻¹.ofConv = (postComp ψ
    (toConv (Bialgebra.comulAlgHom R A))).ofConv
  rw [hΔ, map_mul, e₁, e₂, group_mul_inv_rev' (incL R A) (incR R A)]


end Coassoc

section Cotangent

variable (R A) in
/-- `a ↦ [a - ε(a)]`, from `A` to `ω = I/I²`. -/
noncomputable def toOmega : A →ₗ[R] (augmentationIdeal R A).Cotangent :=
  ((augmentationIdeal R A).toCotangent.restrictScalars R) ∘ₗ subCounit

lemma toOmega_coe (x : augmentationIdeal R A) :
    toOmega R A (x : A) = (augmentationIdeal R A).toCotangent x := by
  simp only [toOmega, LinearMap.comp_apply, subCounit_coe, LinearMap.coe_restrictScalars]

lemma toOmega_one : toOmega R A 1 = 0 := by
  have h : (subCounit (R := R) (1 : A)) = 0 :=
    Subtype.ext (by simp [subCounit, Bialgebra.counit_one])
  simp only [toOmega, LinearMap.comp_apply, h, map_zero]

lemma toOmega_mul_of_mem {x y : A} (hx : x ∈ augmentationIdeal R A)
    (hy : y ∈ augmentationIdeal R A) : toOmega R A (x * y) = 0 := by
  rw [toOmega_coe ⟨x * y, Ideal.mul_mem_left _ x hy⟩, Ideal.toCotangent_eq_zero, pow_two]
  exact Ideal.mul_mem_mul hx hy

/-- `a ↦ [a - ε(a)]` is a derivation at the unit. -/
lemma toOmega_mul (a b : A) : toOmega R A (a * b) =
    Coalgebra.counit (R := R) a • toOmega R A b + Coalgebra.counit (R := R) b • toOmega R A a := by
  set εa := Coalgebra.counit (R := R) a
  set εb := Coalgebra.counit (R := R) b
  have hx : a - algebraMap R A εa ∈ augmentationIdeal R A := (subCounit (R := R) a).2
  have hy : b - algebraMap R A εb ∈ augmentationIdeal R A := (subCounit (R := R) b).2
  have e : a * b = (a - algebraMap R A εa) * (b - algebraMap R A εb) + εa • b + εb • a -
      (εa * εb) • (1 : A) := by
    simp only [Algebra.smul_def, map_mul, mul_one]
    ring
  rw [e, map_sub, map_add, map_add, toOmega_mul_of_mem hx hy, map_smul, map_smul, map_smul,
    toOmega_one, smul_zero, sub_zero, zero_add]

variable (R A) in
/-- `a ⊗ b ↦ ε(a) b`. -/
noncomputable def counitLeft : A ⊗[R] A →ₗ[R] A :=
  (TensorProduct.lid R A).toLinearMap ∘ₗ (Coalgebra.counit (R := R) (A := A)).rTensor A

lemma counitLeft_tmul (a b : A) : counitLeft R A (a ⊗ₜ b) = Coalgebra.counit (R := R) a • b := rfl

/-- The derivation `a ↦ [a - ε(a)]`, tensored with `A`: a Leibniz rule on `A ⊗ A`. -/
lemma toOmega_rTensor_mul (X Y : A ⊗[R] A) : (toOmega R A).rTensor A (X * Y) =
    (LinearMap.mul R A (counitLeft R A X)).lTensor _ ((toOmega R A).rTensor A Y) +
      (LinearMap.mul R A (counitLeft R A Y)).lTensor _ ((toOmega R A).rTensor A X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X X' hX hX' =>
    rw [add_mul, map_add, hX, hX']
    simp only [map_add, LinearMap.lTensor_add, LinearMap.add_apply]
    abel
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add Y Y' hY hY' =>
      rw [mul_add, map_add, hY, hY']
      simp only [map_add, LinearMap.lTensor_add, LinearMap.add_apply]
      abel
    | tmul c d =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul, toOmega_mul,
        LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        LinearMap.lTensor_tmul, counitLeft_tmul, counitLeft_tmul, add_tmul, smul_tmul,
        smul_tmul]
      simp only [LinearMap.mul_apply', smul_mul_assoc, mul_comm d b]

/-- `(ε ⊗ 1) ∘ κ = ε` on elements. -/
lemma counitLeft_coadAlgHom (a : A) :
    counitLeft R A (coadAlgHom R A a) = algebraMap R A (Coalgebra.counit (R := R) a) :=
  congr($(coadAlgHom_counit_left (R := R) (A := A)) a)

variable (R A) in
/-- `a ↦ ∑ [a₂ - ε(a₂)] ⊗ S(a₁) a₃`, from `A` to `ω ⊗ A`. -/
noncomputable def coadOmegaAux : A →ₗ[R] (augmentationIdeal R A).Cotangent ⊗[R] A :=
  (toOmega R A).rTensor A ∘ₗ (coadAlgHom R A).toLinearMap

lemma coadOmegaAux_mul_of_mem {x y : A} (hx : x ∈ augmentationIdeal R A)
    (hy : y ∈ augmentationIdeal R A) : coadOmegaAux R A (x * y) = 0 := by
  rw [coadOmegaAux, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
    toOmega_rTensor_mul, counitLeft_coadAlgHom, counitLeft_coadAlgHom,
    mem_augmentationIdeal.mp hx, mem_augmentationIdeal.mp hy, map_zero, map_zero,
    LinearMap.lTensor_zero, LinearMap.zero_apply, LinearMap.zero_apply, zero_add]

lemma coadOmegaAux_one : coadOmegaAux R A 1 = 0 := by
  rw [coadOmegaAux, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one,
    Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul, toOmega_one, zero_tmul]

variable (R A) in
/-- **II 4.11.4 b)**: the coaction `ω → ω ⊗ A` of the conjugation of `G` on itself. -/
noncomputable def coadOmega :
    (augmentationIdeal R A).Cotangent →ₗ[R] (augmentationIdeal R A).Cotangent ⊗[R] A :=
  Ideal.Cotangent.lift (coadOmegaAux R A ∘ₗ (augmentationIdeal R A).subtype.restrictScalars R)
    fun x y ↦ coadOmegaAux_mul_of_mem x.2 y.2

lemma coadOmega_toOmega (a : A) : coadOmega R A (toOmega R A a) = coadOmegaAux R A a := by
  change coadOmegaAux R A (a - algebraMap R A (Coalgebra.counit (R := R) a)) = _
  rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, coadOmegaAux_one, smul_zero, sub_zero]

lemma coadOmega_comp_toOmega : coadOmega R A ∘ₗ toOmega R A = coadOmegaAux R A :=
  LinearMap.ext coadOmega_toOmega

lemma toOmega_surjective : Function.Surjective (toOmega R A) := by
  intro w
  obtain ⟨x, rfl⟩ := (augmentationIdeal R A).toCotangent_surjective w
  exact ⟨x, toOmega_coe x⟩

omit [CommRing A] [HopfAlgebra R A] in
lemma assoc_rTensor_rTensor {M N P Q : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q] (f : M →ₗ[R] N)
    (z : (M ⊗[R] P) ⊗[R] Q) :
    TensorProduct.assoc R N P Q ((f.rTensor P).rTensor Q z) =
      f.rTensor (P ⊗[R] Q) (TensorProduct.assoc R M P Q z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => rw [map_add, map_add, hz, hz', map_add, map_add]
  | tmul u q =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u u' hu hu' => rw [add_tmul, map_add, map_add, hu, hu', map_add, map_add]
    | tmul m p => rfl

omit [CommRing A] [HopfAlgebra R A] in
lemma rid_rTensor_apply {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (z : M ⊗[R] R) :
    TensorProduct.rid R N (f.rTensor R z) = f (TensorProduct.rid R M z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => rw [map_add, map_add, hz, hz', map_add, map_add]
  | tmul m r => simp

variable (R A) in
/-- **II 4.11.4 b)**: `ω = I/I²` is a comodule over `A`, for the conjugation of `G` on itself:
`[a] ↦ ∑ [a₂] ⊗ S(a₁) a₃`. -/
noncomputable def coadComodule : Comodule R A (augmentationIdeal R A).Cotangent where
  coact := coadOmega R A
  coassoc := by
    refine LinearMap.ext fun w ↦ ?_
    obtain ⟨x, rfl⟩ := toOmega_surjective (R := R) (A := A) w
    have hc := congr($(coadAlgHom_coassoc (R := R) (A := A)) x)
    change TensorProduct.assoc R A A A ((coadAlgHom R A).toLinearMap.rTensor A
      (coadAlgHom R A x)) = (Coalgebra.comul (R := R) (A := A)).lTensor A (coadAlgHom R A x) at hc
    simp only [LinearMap.comp_apply, coadOmega_toOmega]
    rw [coadOmegaAux, LinearMap.comp_apply, ← LinearMap.rTensor_comp_apply,
      coadOmega_comp_toOmega, coadOmegaAux, LinearMap.rTensor_comp_apply]
    simp only [LinearEquiv.coe_coe, AlgHom.toLinearMap_apply]
    rw [assoc_rTensor_rTensor, hc, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor]
  counit := by
    refine LinearMap.ext fun w ↦ ?_
    obtain ⟨x, rfl⟩ := toOmega_surjective (R := R) (A := A) w
    have hc := congr($(coadAlgHom_counit (R := R) (A := A)) x)
    change TensorProduct.rid R A ((Coalgebra.counit (R := R) (A := A)).lTensor A
      (coadAlgHom R A x)) = x at hc
    simp only [LinearMap.comp_apply, coadOmega_toOmega, LinearMap.id_apply]
    rw [coadOmegaAux, LinearMap.comp_apply, ← LinearMap.comp_apply
      ((Coalgebra.counit (R := R) (A := A)).lTensor _), LinearMap.lTensor_comp_rTensor,
      ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply]
    simp only [LinearEquiv.coe_coe, AlgHom.toLinearMap_apply]
    rw [rid_rTensor_apply, hc]

section Adjoint

variable {B : Type u} [CommRing B] [Algebra R B]

omit [CommRing R] [CommRing A] [HopfAlgebra R A] in
lemma group_inv_mul_cancel {G : Type*} [Group G] (g : G) : g⁻¹ * g = 1 := inv_mul_cancel g

omit [CommRing R] [CommRing A] [HopfAlgebra R A] in
lemma group_inv_inv {G : Type*} [Group G] (g : G) : g⁻¹⁻¹ = g := inv_inv g

/-- The key identity: `μ ∘ (D ⊗ g) ∘ κ = g⁻¹ * D * g` in the convolution algebra, for a derivation
`D` at the unit and a point `g`. In Sweedler's notation, `∑ D(a₂) g(S(a₁) a₃)`. -/
theorem mul_map_comp_coadAlgHom {D : A →ₗ[R] B} (hD : D ∈ pointDerivations R A B)
    (g : A →ₐ[R] B) :
    LinearMap.mul' R B ∘ₗ TensorProduct.map D g.toLinearMap ∘ₗ (coadAlgHom R A).toLinearMap =
      (toConv (g.comp (HopfAlgebra.antipodeAlgHom R A)).toLinearMap * toConv D *
        toConv g.toLinearMap).ofConv := by
  let i := TrivSqZeroExt.inlAlgHom R B B
  let xD := HopfAdjoint.dualPointAlgHom hD
  let Λ : A ⊗[R] A →ₐ[R] TrivSqZeroExt B B :=
    (Algebra.TensorProduct.lmul' R).comp (Algebra.TensorProduct.map xD (i.comp g))
  have e₁ : postComp Λ (incL R A) = toConv xD :=
    congrArg toConv (AlgHom.ext fun a ↦ by simp [Λ])
  have e₂ : postComp Λ (incR R A) = toConv (i.comp g) :=
    congrArg toConv (AlgHom.ext fun a ↦ by simp [Λ])
  have hΛ : Λ.comp (coadAlgHom R A) =
      ((toConv (i.comp g))⁻¹ * toConv xD * toConv (i.comp g)).ofConv := by
    rw [← ofConv_postComp]
    change (postComp Λ ((incR R A)⁻¹ * incL R A * incR R A)).ofConv = _
    rw [map_mul, map_mul, map_inv, e₁, e₂]
  have hinv : toConv ((i.comp g).comp (HopfAlgebra.antipodeAlgHom R A)).toLinearMap *
      toConv (i.comp g).toLinearMap = 1 := by
    have h := AlgHom.toLinearMap_convMul (toConv (i.comp g))⁻¹ (toConv (i.comp g))
    rw [group_inv_mul_cancel (toConv (i.comp g))] at h
    exact h.symm
  have key : toConv (Λ.comp (coadAlgHom R A)).toLinearMap =
      1 + (TrivSqZeroExt.inr (1 : B) : TrivSqZeroExt B B) • toConv (i.toLinearMap ∘ₗ
        (toConv (g.comp (HopfAlgebra.antipodeAlgHom R A)).toLinearMap * toConv D *
          toConv g.toLinearMap).ofConv) := by
    rw [hΛ, AlgHom.toLinearMap_convMul, AlgHom.toLinearMap_convMul]
    change toConv ((i.comp g).comp (HopfAlgebra.antipodeAlgHom R A)).toLinearMap *
      toConv (HopfAdjoint.dualPoint D) * toConv (i.comp g).toLinearMap = _
    rw [HopfAdjoint.toConv_dualPoint, mul_add, add_mul, mul_one, hinv, mul_smul_comm,
      smul_mul_assoc, LinearMap.algHom_comp_convMul_distrib,
      LinearMap.algHom_comp_convMul_distrib]
    rfl
  have hsnd (X : A ⊗[R] A) :
      (Λ X).snd = LinearMap.mul' R B (TensorProduct.map D g.toLinearMap X) := by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X Y hX hY => rw [map_add, TrivSqZeroExt.snd_add, hX, hY, map_add, map_add]
    | tmul u v =>
      simp [Λ, xD, i, HopfAdjoint.dualPointAlgHom, HopfAdjoint.snd_dualPoint,
        HopfAdjoint.fst_dualPoint, mul_comm]
  refine LinearMap.ext fun a ↦ ?_
  have ha := congrArg TrivSqZeroExt.snd congr(($key).ofConv a)
  change (Λ (coadAlgHom R A a)).snd = _ at ha
  rw [hsnd] at ha
  rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, ha]
  simp [i, TrivSqZeroExt.algebraMap_eq_inl']

lemma pointDerivationsToCotangent_toOmega (D : pointDerivations R A B) (a : A) :
    pointDerivationsToCotangent D (toOmega R A a) = D.1 a := by
  change D.1 (a - algebraMap R A (Coalgebra.counit (R := R) a)) = _
  rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, pointDerivations_one D.2, smul_zero,
    sub_zero]

/-- **II 4.11.4 b)**: the comodule `ω` induces on `V(ω) = Lie(G)` the adjoint action. Let `x` be
a point of `Lie(G)` with values in `B`, that is a derivation `D` at the unit, or the linear map
`φ_D : ω → B`; and let `g` be a point of `G` with values in `B`. The action of `g` on `ω ⊗ B` given
by the comodule, followed by `φ_D ⊗ B`, is `φ_{Ad(g⁻¹) x}`. So the action on `V(ω)`, the
contragredient of that on `ω`, is `Ad`. (`HopfAdjoint.conj` is `Ad`: `pointDerivation_conj`.) -/
theorem pointDerivationsToCotangent_conj (D : pointDerivations R A B) (g : A →ₐ[R] B) :
    LinearMap.mul' R B ∘ₗ TensorProduct.map (pointDerivationsToCotangent D) g.toLinearMap ∘ₗ
        coadOmega R A =
      pointDerivationsToCotangent ⟨HopfAdjoint.conj ((toConv g)⁻¹).ofConv D.1,
        HopfAdjoint.conj_mem _ D.2⟩ := by
  have hg : ((g.comp (HopfAlgebra.antipodeAlgHom R A)).comp
      (HopfAlgebra.antipodeAlgHom R A)) = g := congrArg ofConv (group_inv_inv (toConv g))
  refine LinearMap.ext fun w ↦ ?_
  obtain ⟨a, rfl⟩ := toOmega_surjective (R := R) (A := A) w
  rw [pointDerivationsToCotangent_toOmega, LinearMap.comp_apply, LinearMap.comp_apply,
    coadOmega_toOmega, coadOmegaAux, LinearMap.comp_apply, ← LinearMap.comp_apply
      (TensorProduct.map _ _), LinearMap.map_comp_rTensor]
  have hφ : pointDerivationsToCotangent D ∘ₗ toOmega R A = D.1 :=
    LinearMap.ext (pointDerivationsToCotangent_toOmega D)
  rw [hφ, ← LinearMap.comp_apply (LinearMap.mul' R B), ← LinearMap.comp_apply,
    LinearMap.comp_assoc, mul_map_comp_coadAlgHom D.2 g]
  change _ = (toConv (g.comp (HopfAlgebra.antipodeAlgHom R A)).toLinearMap * toConv D.1 *
    toConv ((g.comp (HopfAlgebra.antipodeAlgHom R A)).comp
      (HopfAlgebra.antipodeAlgHom R A)).toLinearMap).ofConv a
  rw [hg]

end Adjoint

end Cotangent

section GeneralizedAdjoint

variable {B : Type u} [CommRing B] [Algebra R B] {M N : Type u} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module B N] [Module R N] [IsScalarTower R B N]

variable (R B N) in
/-- `n ⊗ b ↦ b n`. -/
noncomputable def actRight : N ⊗[R] B →ₗ[R] N :=
  TensorProduct.lift ((LinearMap.lsmul B N).flip.restrictScalars₁₂ R R)

@[simp]
lemma actRight_tmul (n : N) (b : B) : actRight R B N (n ⊗ₜ b) = b • n := rfl

/-- The contragredient of a comodule: a point `g` of `G` with values in `B` acts on
`Hom_R(M, N)` by `φ ↦ (n ⊗ b ↦ b n) ∘ (φ ⊗ g⁻¹) ∘ coact`. -/
noncomputable def dualAction (c : Comodule R A M) (g : WithConv (A →ₐ[R] B)) (φ : M →ₗ[R] N) :
    M →ₗ[R] N :=
  actRight R B N ∘ₗ TensorProduct.map φ g⁻¹.ofConv.toLinearMap ∘ₗ c.coact

lemma actRight_map_algebraMap_counit (φ : M →ₗ[R] N) :
    actRight R B N ∘ₗ TensorProduct.map φ (Algebra.linearMap R B ∘ₗ Coalgebra.counit) =
      φ ∘ₗ (TensorProduct.rid R M).toLinearMap ∘ₗ
        (Coalgebra.counit (R := R) (A := A)).lTensor M := by
  ext m a
  simp [algebraMap_smul]

/-- The unit acts trivially. -/
lemma dualAction_one (c : Comodule R A M) (φ : M →ₗ[R] N) :
    dualAction c (1 : WithConv (A →ₐ[R] B)) φ = φ := by
  have h1 : ((1 : WithConv (A →ₐ[R] B))⁻¹).ofConv.toLinearMap =
      Algebra.linearMap R B ∘ₗ Coalgebra.counit := by
    rw [inv_one]
    rfl
  rw [dualAction, h1, ← LinearMap.comp_assoc, actRight_map_algebraMap_counit,
    LinearMap.comp_assoc, LinearMap.comp_assoc, c.counit, LinearMap.comp_id]

omit [CommRing R] [CommRing A] [HopfAlgebra R A] in
lemma group_mul_inv_rev {G : Type*} [Group G] (g h : G) : (g * h)⁻¹ = h⁻¹ * g⁻¹ := mul_inv_rev g h

/-- The action of a product: `(gh) · φ = g · (h · φ)`. -/
lemma dualAction_mul (c : Comodule R A M) (g h : WithConv (A →ₐ[R] B)) (φ : M →ₗ[R] N) :
    dualAction c (g * h) φ = dualAction c g (dualAction c h φ) := by
  set u := g⁻¹.ofConv.toLinearMap
  set v := h⁻¹.ofConv.toLinearMap
  have hinv : ((g * h)⁻¹).ofConv.toLinearMap =
      (LinearMap.mul' R B ∘ₗ TensorProduct.map v u) ∘ₗ Coalgebra.comul := by
    rw [group_mul_inv_rev g h]
    exact congrArg ofConv (AlgHom.toLinearMap_convMul h⁻¹ g⁻¹)
  have key : actRight R B N ∘ₗ
      TensorProduct.map φ (LinearMap.mul' R B ∘ₗ TensorProduct.map v u) ∘ₗ
        (TensorProduct.assoc R M A A).toLinearMap =
      actRight R B N ∘ₗ TensorProduct.map (actRight R B N ∘ₗ TensorProduct.map φ v) u := by
    ext m a a'
    simp [mul_comm, mul_smul]
  refine LinearMap.ext fun x ↦ ?_
  have hco := congr($(c.coassoc) x)
  simp only [LinearMap.comp_apply] at hco
  simp only [dualAction, LinearMap.comp_apply]
  rw [hinv, ← LinearMap.map_comp_lTensor, LinearMap.comp_apply, ← hco]
  have k := congr($key (c.coact.rTensor A (c.coact x)))
  simp only [LinearMap.comp_apply] at k
  rw [k, ← LinearMap.comp_apply (TensorProduct.map _ u), LinearMap.map_comp_rTensor]
  rfl

/-- The action is `B`-linear. -/
lemma dualAction_smul (c : Comodule R A M) (g : WithConv (A →ₐ[R] B)) (b : B) (φ : M →ₗ[R] N) :
    dualAction c g (b • φ) = b • dualAction c g φ := by
  have h : actRight R B N ∘ₗ TensorProduct.map (b • φ) g⁻¹.ofConv.toLinearMap =
      b • (actRight R B N ∘ₗ TensorProduct.map φ g⁻¹.ofConv.toLinearMap) := by
    ext m a
    simp [smul_comm b]
  rw [dualAction, ← LinearMap.comp_assoc, h, LinearMap.smul_comp]
  rfl

lemma dualAction_add (c : Comodule R A M) (g : WithConv (A →ₐ[R] B)) (φ ψ : M →ₗ[R] N) :
    dualAction c g (φ + ψ) = dualAction c g φ + dualAction c g ψ := by
  simp only [dualAction, TensorProduct.map_add_left, LinearMap.comp_add, LinearMap.add_comp]

variable (B N) in
/-- **II 4.11.4 b)**, footnote (87): the generalized adjoint operation. A comodule `M` over `A`
gives, for every commutative `R`-algebra `B` and `B`-module `N`, an action of `G(B)` on
`Hom_R(M, N) = Hom_B(M ⊗ B, N)`, by `B`-linear maps: the contragredient of the action of `G(B)` on
`M ⊗ B`. -/
noncomputable def dualActionHom (c : Comodule R A M) :
    WithConv (A →ₐ[R] B) →* Module.End B (M →ₗ[R] N) where
  toFun g :=
    { toFun := dualAction c g
      map_add' := dualAction_add c g
      map_smul' := dualAction_smul c g }
  map_one' := LinearMap.ext (dualAction_one c)
  map_mul' g h := LinearMap.ext (dualAction_mul c g h)

lemma actRight_eq_mul' : actRight R B B = LinearMap.mul' R B := by
  ext b b'
  simp [mul_comm]

/-- **II 4.11.4 b)**: for `M = ω` and `N = B`, the generalized adjoint operation is the adjoint
action on `V(ω)(B) = Lie(G)(B)`, `D ↦ g D g⁻¹`, through `Hom_R(ω, B) = Der_ε(A, B)`. -/
theorem dualAction_coadComodule (D : pointDerivations R A B) (g : WithConv (A →ₐ[R] B)) :
    dualAction (coadComodule R A) g (pointDerivationsToCotangent D) =
      pointDerivationsToCotangent ⟨HopfAdjoint.conj g.ofConv D.1, HopfAdjoint.conj_mem _ D.2⟩ := by
  have h := pointDerivationsToCotangent_conj D g⁻¹.ofConv
  rw [toConv_ofConv, group_inv_inv g, ← actRight_eq_mul'] at h
  exact h

end GeneralizedAdjoint

end Coadjoint

end SGA.SGA3.ExposeII
