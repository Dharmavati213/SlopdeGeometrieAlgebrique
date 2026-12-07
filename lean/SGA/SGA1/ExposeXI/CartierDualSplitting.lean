/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import SGA.Foundations.CommAlg.TwistedCoalgebra
import SGA.SGA1.ExposeXI.CartierDualTorsors
import SGA.SGA1.ExposeXI.GroupSheaves

/-!
# SGA 1, Exposé XI.6.11: symmetric cocycles of a finite group scheme with values in `𝔾_m`

Let `A` be a finite commutative and cocommutative Hopf algebra over a field `k`, and `D = Spec A`.

* `specOver`, `specMap`: affine schemes over `k`; `unitVal`: the sections of `𝔾_m` over `Spec R` are the units of `R`.
* `exists_cocycle_splitting`: a symmetric cocycle `u(d, d')` of `D` with values in `𝔾_m`, over an affine scheme `Spec R`, becomes
  trivial over a finite free extension `R'` of `R`: there is a function `m` on `Spec R' × D` with
  `m(d) m(d') = u(d, d') m(d d')`.
-/

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped TensorProduct

namespace SGA.SGA1.ExposeXI

variable (k : Type u) [Field k]

/-- The scheme `Spec R` over `k`. -/
noncomputable abbrev specOver (R : Type u) [CommRing R] [Algebra k R] : Over (Spec (.of k)) :=
  (Spec (.of R)).asOver (Spec (.of k))

variable {k} {R R' R'' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] [CommRing R''] [Algebra k R'']

/-- The map of spectra of a homomorphism of algebras. -/
noncomputable abbrev specMap (f : R →ₐ[k] R') : specOver k R' ⟶ specOver k R :=
  (Spec.map (CommRingCat.ofHom f.toRingHom)).asOver (Spec (.of k))

lemma specMap_comp (f : R →ₐ[k] R') (g : R' →ₐ[k] R'') : specMap g ≫ specMap f = specMap (g.comp f) := by
  ext1
  exact (Spec.map_comp (CommRingCat.ofHom f.toRingHom) (CommRingCat.ofHom g.toRingHom)).symm

/-- The sections of `𝔾_m` over `Spec R` are the units of `R`. -/
noncomputable def unitVal : (Gm (Spec (.of k))).obj (op (specOver k R)) ≃* Rˣ :=
  Units.mapEquiv (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toMulEquiv

lemma unitVal_map (f : R →ₐ[k] R') (m : (Gm (Spec (.of k))).obj (op (specOver k R))) :
    (unitVal ((Gm (Spec (.of k))).map (specMap f).op m) : R') = f (unitVal m : R) := by
  have h := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f.toRingHom)
  exact congrArg (fun φ ↦ φ (show (Γ(Spec (.of R), ⊤))ˣ from m).1) h

/-- The spectrum of a tensor product is the product of the spectra. -/
noncomputable def specProd (R R' : Type u) [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] :
    specOver k (R ⊗[k] R') ⟶ specOver k R ⊗ specOver k R' :=
  lift (specMap Algebra.TensorProduct.includeLeft) (specMap Algebra.TensorProduct.includeRight)

instance : IsIso (specProd (k := k) R R') := by
  have h : (specProd (k := k) R R').left = (pullbackSpecIso k R R').inv := by
    refine pullback.hom_ext ?_ ?_
    · refine Eq.trans ?_ (pullbackSpecIso_inv_fst k R R').symm
      exact congr($(lift_fst (specMap (k := k) (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] R'))
        (specMap (k := k) (Algebra.TensorProduct.includeRight : R' →ₐ[k] R ⊗[k] R'))).left)
    · refine Eq.trans ?_ (pullbackSpecIso_inv_snd k R R').symm
      exact congr($(lift_snd (specMap (k := k) (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] R'))
        (specMap (k := k) (Algebra.TensorProduct.includeRight : R' →ₐ[k] R ⊗[k] R'))).left)
  have : IsIso ((Over.forget _).map (specProd (k := k) R R')) := by
    change IsIso (specProd (k := k) R R').left
    rw [h]
    exact (pullbackSpecIso k R R').isIso_inv
  exact isIso_of_reflects_iso _ (Over.forget _)

section Hopf

variable {A : Type u} [CommRing A] [HopfAlgebra k A]

lemma specMap_mul (χ χ' : A →ₐ[k] R) : specMap χ * specMap χ' = specMap (IsTwist.mulPoint χ χ') := by
  have h := map_mul (Spec.mapMulEquiv (R := k) (S := A) (T := R)) (WithConv.toConv χ) (WithConv.toConv χ')
  refine h.symm.trans ?_
  change specMap (WithConv.toConv χ * WithConv.toConv χ').ofConv = _
  congr 1
  refine AlgHom.ext fun a ↦ ?_
  exact AlgHom.convMul_apply (WithConv.toConv χ) (WithConv.toConv χ') a

/-- The value of a section over `T × (D × D)` at a point. -/
noncomputable def ev₂ {T D : Over (Spec (.of k))} (U : (Gm (Spec (.of k))).obj (op (T ⊗ (D ⊗ D)))) {T' : Over (Spec (.of k))}
    (t : T' ⟶ T) (d d' : T' ⟶ D) : (Gm (Spec (.of k))).obj (op T') := (Gm (Spec (.of k))).map (lift t (lift d d')).op U

lemma map_ev₂ {T D : Over (Spec (.of k))} (U : (Gm (Spec (.of k))).obj (op (T ⊗ (D ⊗ D)))) {T' T'' : Over (Spec (.of k))}
    (a : T'' ⟶ T') (t : T' ⟶ T) (d d' : T' ⟶ D) :
    (Gm (Spec (.of k))).map a.op (ev₂ U t d d') = ev₂ U (a ≫ t) (a ≫ d) (a ≫ d') := by
  rw [ev₂, ev₂, ← comp_lift, ← comp_lift, op_comp, Functor.map_comp]
  rfl

/-- The value of a section over `Spec R × (D × D)` at a point with values in an algebra, for `D = Spec A`. -/
noncomputable def val₂ (U : (Gm (Spec (.of k))).obj (op (specOver k R ⊗ (specOver k A ⊗ specOver k A)))) (ρ : R →ₐ[k] R')
    (χ χ' : A →ₐ[k] R') : R'ˣ := unitVal (ev₂ U (specMap ρ) (specMap χ) (specMap χ'))

omit [HopfAlgebra k A] in
lemma map_val₂ [Algebra k A] (U : (Gm (Spec (.of k))).obj (op (specOver k R ⊗ (specOver k A ⊗ specOver k A))))
    (ρ : R →ₐ[k] R') (χ χ' : A →ₐ[k] R') (f : R' →ₐ[k] R'') :
    f (unitVal (ev₂ U (specMap ρ) (specMap χ) (specMap χ')) : R') =
      (unitVal (ev₂ U (specMap (f.comp ρ)) (specMap (f.comp χ)) (specMap (f.comp χ'))) : R'') := by
  rw [← unitVal_map, map_ev₂, specMap_comp, specMap_comp, specMap_comp]

/-- The restriction to `A` of a point of `R ⊗ A`. -/
def restrictPt [Algebra R R'] [IsScalarTower k R R'] (ξ : R ⊗[k] A →ₐ[R] R') : A →ₐ[k] R' :=
  (ξ.restrictScalars k).comp Algebra.TensorProduct.includeRight

lemma restrictPt_mulPoint [Algebra R R'] [IsScalarTower k R R'] (ξ ξ' : R ⊗[k] A →ₐ[R] R') :
    restrictPt (IsTwist.mulPoint ξ ξ') = IsTwist.mulPoint (restrictPt ξ) (restrictPt ξ') := by
  refine AlgHom.ext fun a ↦ ?_
  change Algebra.TensorProduct.lift ξ ξ' (fun _ _ ↦ Commute.all _ _) (Coalgebra.comul ((1 : R) ⊗ₜ[k] a)) =
    Algebra.TensorProduct.lift (restrictPt ξ) (restrictPt ξ') (fun _ _ ↦ Commute.all _ _) (Coalgebra.comul a)
  rw [TensorProduct.comul_tmul]
  have h (x : A ⊗[k] A) : Algebra.TensorProduct.lift ξ ξ' (fun _ _ ↦ Commute.all _ _)
      (TensorProduct.AlgebraTensorModule.tensorTensorTensorComm k R k R R R A A (Coalgebra.comul (R := R) (1 : R) ⊗ₜ x)) =
      Algebra.TensorProduct.lift (restrictPt ξ) (restrictPt ξ') (fun _ _ ↦ Commute.all _ _) x := by
    induction x with
    | zero => simp
    | tmul a b =>
      have e : Coalgebra.comul (R := R) (1 : R) = 1 ⊗ₜ 1 := rfl
      rw [e]
      simp [restrictPt]
    | add a b ha hb => rw [TensorProduct.tmul_add, map_add, map_add, ha, hb, map_add]
  exact h _

section Splitting

variable [Coalgebra.IsCocomm k A] [Module.Finite k A]
  (U : (Gm (Spec (.of k))).obj (op (specOver k R ⊗ (specOver k A ⊗ specOver k A))))
  (hcoc : ∀ ⦃T : Over (Spec (.of k))⦄ (t : T ⟶ specOver k R) (a b c : T ⟶ specOver k A),
    ev₂ U t a b * ev₂ U t (a * b) c = ev₂ U t b c * ev₂ U t a (b * c))
  (hsymm : ∀ ⦃T : Over (Spec (.of k))⦄ (t : T ⟶ specOver k R) (a b : T ⟶ specOver k A), ev₂ U t a b = ev₂ U t b a)

/-- The value at a pair of points of `R ⊗ A` with values in an `R`-algebra. -/
noncomputable def valPt [Algebra R R'] [IsScalarTower k R R'] (ξ ξ' : R ⊗[k] A →ₐ[R] R') : R'ˣ :=
  val₂ U (IsScalarTower.toAlgHom k R R') (restrictPt ξ) (restrictPt ξ')

omit [Coalgebra.IsCocomm k A] [Module.Finite k A] in
lemma map_valPt [Algebra R R'] [IsScalarTower k R R'] [Algebra R R''] [IsScalarTower k R R''] (ξ ξ' : R ⊗[k] A →ₐ[R] R')
    (f : R' →ₐ[R] R'') : f (valPt U ξ ξ' : R') = valPt U (f.comp ξ) (f.comp ξ') := by
  refine (map_val₂ U _ _ _ (f.restrictScalars k)).trans ?_
  have h : (f.restrictScalars k).comp (IsScalarTower.toAlgHom k R R') = IsScalarTower.toAlgHom k R R'' :=
    AlgHom.ext fun r ↦ f.commutes r
  rw [h]
  rfl

/-- The cocycle, as an element of `B ⊗ B` for `B = R ⊗ A`. -/
noncomputable def cocycleElement : (R ⊗[k] A) ⊗[R] (R ⊗[k] A) :=
  (valPt U Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight :
    ((R ⊗[k] A) ⊗[R] (R ⊗[k] A))ˣ)

omit [Coalgebra.IsCocomm k A] [Module.Finite k A] in
lemma lift_cocycleElement [Algebra R R'] [IsScalarTower k R R'] (ξ ξ' : R ⊗[k] A →ₐ[R] R') :
    Algebra.TensorProduct.lift ξ ξ' (fun _ _ ↦ Commute.all _ _) (cocycleElement U) = valPt U ξ ξ' := by
  rw [cocycleElement, map_valPt]
  congr 2
  · exact Algebra.TensorProduct.lift_comp_includeLeft _ _ fun _ _ ↦ Commute.all _ _
  · exact Algebra.TensorProduct.lift_comp_includeRight _ _ fun _ _ ↦ Commute.all _ _

omit [Coalgebra.IsCocomm k A] [Module.Finite k A] in
include hcoc in
lemma valPt_cocycle [Algebra R R'] [IsScalarTower k R R'] (a b c : R ⊗[k] A →ₐ[R] R') :
    valPt U a b * valPt U (IsTwist.mulPoint a b) c = valPt U b c * valPt U a (IsTwist.mulPoint b c) := by
  have h := hcoc (specMap (IsScalarTower.toAlgHom k R R')) (specMap (restrictPt a)) (specMap (restrictPt b))
    (specMap (restrictPt c))
  have h' := congrArg unitVal h
  rw [map_mul, map_mul, specMap_mul, specMap_mul, ← restrictPt_mulPoint, ← restrictPt_mulPoint] at h'
  exact h'

omit [Coalgebra.IsCocomm k A] [Module.Finite k A] in
include hcoc in
lemma cocycleElement_cocycle : Algebra.TensorProduct.assoc R R R (R ⊗[k] A) (R ⊗[k] A) (R ⊗[k] A)
    ((cocycleElement U ⊗ₜ 1) *
      Algebra.TensorProduct.map (Bialgebra.comulAlgHom R (R ⊗[k] A)) (.id R (R ⊗[k] A)) (cocycleElement U)) =
    (1 ⊗ₜ cocycleElement U) *
      Algebra.TensorProduct.map (.id R (R ⊗[k] A)) (Bialgebra.comulAlgHom R (R ⊗[k] A)) (cocycleElement U) := by
  let B := R ⊗[k] A
  let ξ₁ : B →ₐ[R] B ⊗[R] (B ⊗[R] B) := Algebra.TensorProduct.includeLeft
  let ξ₂ : B →ₐ[R] B ⊗[R] (B ⊗[R] B) := (Algebra.TensorProduct.includeRight).comp Algebra.TensorProduct.includeLeft
  let ξ₃ : B →ₐ[R] B ⊗[R] (B ⊗[R] B) := (Algebra.TensorProduct.includeRight).comp Algebra.TensorProduct.includeRight
  have e₁ : Algebra.TensorProduct.assoc R R R B B B (cocycleElement U ⊗ₜ 1) = valPt U ξ₁ ξ₂ := by
    rw [← lift_cocycleElement]
    generalize cocycleElement U = x
    induction x with
    | zero => simp
    | tmul a b => simp [ξ₁, ξ₂, Algebra.TensorProduct.tmul_mul_tmul]
    | add a b ha hb => rw [TensorProduct.add_tmul, map_add, ha, hb, map_add]
  have e₂ : Algebra.TensorProduct.assoc R R R B B B (Algebra.TensorProduct.map (Bialgebra.comulAlgHom R B) (.id R B)
      (cocycleElement U)) = valPt U (IsTwist.mulPoint ξ₁ ξ₂) ξ₃ := by
    rw [← lift_cocycleElement]
    generalize cocycleElement U = x
    induction x with
    | zero => simp
    | tmul a b =>
      have h (y : B ⊗[R] B) : Algebra.TensorProduct.assoc R R R B B B (y ⊗ₜ b) =
          Algebra.TensorProduct.lift ξ₁ ξ₂ (fun _ _ ↦ Commute.all _ _) y * ξ₃ b := by
        induction y with
        | zero => simp
        | tmul a' b' => simp [ξ₁, ξ₂, ξ₃, Algebra.TensorProduct.tmul_mul_tmul]
        | add a' b' ha hb => rw [TensorProduct.add_tmul, map_add, ha, hb, map_add, add_mul]
      exact h _
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  have e₃ : (1 : B) ⊗ₜ[R] cocycleElement U = valPt U ξ₂ ξ₃ := by
    rw [← lift_cocycleElement]
    generalize cocycleElement U = x
    induction x with
    | zero => simp
    | tmul a b => simp [ξ₂, ξ₃, Algebra.TensorProduct.tmul_mul_tmul]
    | add a b ha hb => rw [TensorProduct.tmul_add, ha, hb, map_add]
  have e₄ : Algebra.TensorProduct.map (.id R B) (Bialgebra.comulAlgHom R B) (cocycleElement U) =
      valPt U ξ₁ (IsTwist.mulPoint ξ₂ ξ₃) := by
    rw [← lift_cocycleElement]
    generalize cocycleElement U = x
    induction x with
    | zero => simp
    | tmul a b =>
      have h (y : B ⊗[R] B) : a ⊗ₜ[R] y = ξ₁ a * Algebra.TensorProduct.lift ξ₂ ξ₃ (fun _ _ ↦ Commute.all _ _) y := by
        induction y with
        | zero => simp
        | tmul a' b' => simp [ξ₁, ξ₂, ξ₃, Algebra.TensorProduct.tmul_mul_tmul]
        | add a' b' ha hb => rw [TensorProduct.tmul_add, ha, hb, map_add, mul_add]
      exact h _
    | add a b ha hb => rw [map_add, ha, hb, map_add]
  rw [map_mul]
  change _ * Algebra.TensorProduct.assoc R R R B B B (Algebra.TensorProduct.map (Bialgebra.comulAlgHom R B) (.id R B)
      (cocycleElement U)) = _
  rw [e₁, e₂, e₃, e₄, ← Units.val_mul, valPt_cocycle U hcoc, Units.val_mul]

omit [Coalgebra.IsCocomm k A] [Module.Finite k A] in
include hsymm in
lemma cocycleElement_symm : Algebra.TensorProduct.comm R (R ⊗[k] A) (R ⊗[k] A) (cocycleElement U) = cocycleElement U := by
  let B := R ⊗[k] A
  have e (x : B ⊗[R] B) : Algebra.TensorProduct.comm R B B x =
      Algebra.TensorProduct.lift (Algebra.TensorProduct.includeRight : B →ₐ[R] B ⊗[R] B)
        (Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[R] B) (fun _ _ ↦ Commute.all _ _) x := by
    induction x with
    | zero => simp
    | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul]
    | add a b ha hb => rw [map_add, ha, hb, map_add]
  refine (e _).trans ?_
  rw [lift_cocycleElement, cocycleElement]
  congr 1
  exact congrArg unitVal (hsymm _ _ _)

/-- The point of `R ⊗ A` that extends a point of `A`. -/
noncomputable def extendPt [Algebra R R'] [IsScalarTower k R R'] (χ : A →ₐ[k] R') : R ⊗[k] A →ₐ[R] R' :=
  Algebra.TensorProduct.lift (Algebra.ofId R R') χ fun _ _ ↦ Commute.all _ _

omit [Coalgebra.IsCocomm k A] [Module.Finite k A] in
lemma extendPt_one_tmul [Algebra R R'] [IsScalarTower k R R'] (χ : A →ₐ[k] R') (a : A) :
    (extendPt χ : R ⊗[k] A →ₐ[R] R') (1 ⊗ₜ a) = χ a := by simp [extendPt]

omit [Coalgebra.IsCocomm k A] [Module.Finite k A] in
lemma restrictPt_extendPt [Algebra R R'] [IsScalarTower k R R'] (χ : A →ₐ[k] R') :
    restrictPt (extendPt χ : R ⊗[k] A →ₐ[R] R') = χ :=
  AlgHom.ext fun a ↦ by simp [restrictPt, extendPt]

omit [Coalgebra.IsCocomm k A] [Module.Finite k A] in
lemma extendPt_restrictPt [Algebra R R'] [IsScalarTower k R R'] (ξ : R ⊗[k] A →ₐ[R] R') : extendPt (restrictPt ξ) = ξ :=
  Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.ext fun a ↦ by simp [restrictPt, extendPt])

section Val

variable {c : Rˣ} (hV : IsTwist (c • cocycleElement U)) {Q Q' : Type u} [CommRing Q] [Algebra k Q] [Algebra R Q]
  [IsScalarTower k R Q] [Algebra hV.DualAlg Q] [IsScalarTower R hV.DualAlg Q] [CommRing Q'] [Algebra k Q'] [Algebra R Q']
  [IsScalarTower k R Q'] [Algebra hV.DualAlg Q'] [IsScalarTower R hV.DualAlg Q']

/-- The value of the function that trivializes the cocycle. -/
noncomputable def splitVal (ξ : R ⊗[k] A →ₐ[R] Q) : Q :=
  algebraMap R Q ((c⁻¹ : Rˣ) : R) * IsTwist.evPoint hV.universalElement ξ

lemma splitVal_mul (ξ ξ' : R ⊗[k] A →ₐ[R] Q) :
    splitVal U hV ξ * splitVal U hV ξ' = valPt U ξ ξ' * splitVal U hV (IsTwist.mulPoint ξ ξ') := by
  have e : Algebra.TensorProduct.lift ξ ξ' (fun _ _ ↦ Commute.all _ _) (c • cocycleElement U) =
      algebraMap R Q c * valPt U ξ ξ' := by
    have h : c • cocycleElement U = (c : R) • cocycleElement U := rfl
    rw [h, map_smul, lift_cocycleElement, Algebra.smul_def]
  have hc : algebraMap R Q ((c⁻¹ : Rˣ) : R) * algebraMap R Q c = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have h := hV.evPoint_mul_evPoint ξ ξ'
  rw [e] at h
  rw [splitVal, splitVal, splitVal, _root_.mul_mul_mul_comm, h]
  linear_combination (algebraMap R Q ((c⁻¹ : Rˣ) : R) * (valPt U ξ ξ' : Q) *
    IsTwist.evPoint hV.universalElement (IsTwist.mulPoint ξ ξ')) * hc

omit [Algebra k Q] [IsScalarTower k R Q] in
lemma isUnit_splitVal (ξ : R ⊗[k] A →ₐ[R] Q) : IsUnit (splitVal U hV ξ) := by
  have hVu' : IsUnit (c • cocycleElement U) := by
    have e : c • cocycleElement U = algebraMap R _ (c : R) * cocycleElement U := by
      rw [← Algebra.smul_def]; rfl
    rw [e]
    exact (c.isUnit.map _).mul (Units.isUnit _)
  exact ((c⁻¹).isUnit.map _).mul (hV.isUnit_evPoint hVu' ξ)

omit [Algebra k Q] [IsScalarTower k R Q] [Algebra k Q'] [IsScalarTower k R Q'] in
lemma map_splitVal (ξ : R ⊗[k] A →ₐ[R] Q) (g : Q →ₐ[R] Q')
    (hg : ∀ x : hV.DualAlg, g (algebraMap hV.DualAlg Q x) = algebraMap hV.DualAlg Q' x) :
    g (splitVal U hV ξ) = splitVal U hV (g.comp ξ) := by
  rw [splitVal, splitVal, map_mul, AlgHom.commutes]
  congr 1
  rw [IsTwist.evPoint_universalElement, IsTwist.evPoint_universalElement, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, hg]
  rfl

end Val

/-- A function on the points of `Spec A` with values in `R'`-algebras, which trivializes the cocycle `U`. -/
structure SplitFun (R' : Type u) [CommRing R'] [Algebra R R'] where
  /-- The value at a point. -/
  val {Q : Type u} [CommRing Q] [Algebra k Q] [Algebra R Q] [IsScalarTower k R Q] [Algebra R' Q] [IsScalarTower R R' Q]
    (ξ : R ⊗[k] A →ₐ[R] Q) : Q
  isUnit_val {Q : Type u} [CommRing Q] [Algebra k Q] [Algebra R Q] [IsScalarTower k R Q] [Algebra R' Q]
    [IsScalarTower R R' Q] (ξ : R ⊗[k] A →ₐ[R] Q) : IsUnit (val ξ)
  val_mul {Q : Type u} [CommRing Q] [Algebra k Q] [Algebra R Q] [IsScalarTower k R Q] [Algebra R' Q]
    [IsScalarTower R R' Q] (ξ ξ' : R ⊗[k] A →ₐ[R] Q) : val ξ * val ξ' = valPt U ξ ξ' * val (IsTwist.mulPoint ξ ξ')
  map_val {Q Q' : Type u} [CommRing Q] [Algebra k Q] [Algebra R Q] [IsScalarTower k R Q] [Algebra R' Q]
    [IsScalarTower R R' Q] [CommRing Q'] [Algebra k Q'] [Algebra R Q'] [IsScalarTower k R Q'] [Algebra R' Q']
    [IsScalarTower R R' Q'] (ξ : R ⊗[k] A →ₐ[R] Q) (g : Q →ₐ[R] Q')
    (hg : ∀ x : R', g (algebraMap R' Q x) = algebraMap R' Q' x) : g (val ξ) = val (g.comp ξ)

/-- The function that trivializes a normalized cocycle. -/
noncomputable def splitFunOfTwist {c : Rˣ} (hV : IsTwist (c • cocycleElement U)) : SplitFun U hV.DualAlg where
  val ξ := splitVal U hV ξ
  isUnit_val ξ := isUnit_splitVal U hV ξ
  val_mul ξ ξ' := splitVal_mul U hV ξ ξ'
  map_val ξ g hg := map_splitVal U hV ξ g hg

include hcoc hsymm in
lemma exists_splitFun : ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R'),
    Module.FaithfullyFlat R R' ∧ Nonempty (SplitFun U R') := by
  obtain ⟨c, hV⟩ := isTwist_smul (Units.isUnit _) (cocycleElement_cocycle U hcoc) (cocycleElement_symm U hsymm)
  refine ⟨hV.DualAlg, inferInstance, inferInstance, ?_, ⟨splitFunOfTwist U hV⟩⟩
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨fun m hm h ↦ hm.ne_top (Subsingleton.elim _ _)⟩
  · have : Nontrivial hV.DualAlg := hV.nontrivial_dualAlg
    infer_instance

omit [Coalgebra.IsCocomm k A] [Module.Finite k A] in
lemma exists_section_of_splitFun [Algebra R R'] [IsScalarTower k R R'] (F : SplitFun U R') :
    ∃ m : (Gm (Spec (.of k))).obj (op (specOver k R' ⊗ specOver k A)),
      ∀ ⦃T : Over (Spec (.of k))⦄ (t : T ⟶ specOver k R') (d d' : T ⟶ specOver k A),
        ev m t d * ev m t d' = ev₂ U (t ≫ specMap (IsScalarTower.toAlgHom k R R')) d d' * ev m t (d * d') := by
  let φ : R →ₐ[k] R' := IsScalarTower.toAlgHom k R R'
  -- the function on `Spec R' × Spec A`
  let Q := R' ⊗[k] A
  let Q₂ := R' ⊗[k] (A ⊗[k] A)
  let ξ₀ : R ⊗[k] A →ₐ[R] Q := extendPt Algebra.TensorProduct.includeRight
  let w : Qˣ := (F.isUnit_val ξ₀).unit
  let m : (Gm (Spec (.of k))).obj (op (specOver k R' ⊗ specOver k A)) :=
    (Gm (Spec (.of k))).map (inv (specProd (k := k) R' A)).op (unitVal.symm w)
  have hm : (Gm (Spec (.of k))).map (specProd (k := k) R' A).op m = unitVal.symm w := by
    change ((Gm (Spec (.of k))).map (inv (specProd (k := k) R' A)).op ≫ (Gm (Spec (.of k))).map
      (specProd (k := k) R' A).op) (unitVal.symm w) = _
    rw [← CategoryTheory.Functor.map_comp, ← op_comp, IsIso.hom_inv_id, op_id, CategoryTheory.Functor.map_id]
    rfl
  have hval (χ : A →ₐ[k] Q₂) : (unitVal (ev m (specMap (IsScalarTower.toAlgHom k R' Q₂)) (specMap χ)) : Q₂) =
      F.val (extendPt χ) := by
    let g : Q →ₐ[R'] Q₂ := Algebra.TensorProduct.lift (Algebra.ofId R' Q₂) χ fun _ _ ↦ Commute.all _ _
    have e₁ : lift (specMap (IsScalarTower.toAlgHom k R' Q₂)) (specMap χ) =
        specMap (g.restrictScalars k) ≫ specProd (k := k) R' A := by
      rw [specProd, comp_lift, specMap_comp, specMap_comp]
      congr 2
      · exact AlgHom.ext fun r ↦ (g.commutes r).symm
      · refine AlgHom.ext fun a ↦ ?_
        exact (extendPt_one_tmul (R := R') χ a).symm
    have e₂ : ev m (specMap (IsScalarTower.toAlgHom k R' Q₂)) (specMap χ) =
        (Gm (Spec (.of k))).map (specMap (g.restrictScalars k)).op (unitVal.symm w) := by
      rw [ev, e₁, op_comp, Functor.map_comp, ← hm]
      rfl
    rw [e₂, unitVal_map, MulEquiv.apply_symm_apply]
    change g (F.val ξ₀) = _
    refine (F.map_val ξ₀ (g.restrictScalars R) fun x ↦ g.commutes x).trans ?_
    congr 1
    refine Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.ext fun a ↦ ?_)
    have e₁ : ξ₀ ((1 : R) ⊗ₜ[k] a) = (1 : R') ⊗ₜ[k] a := extendPt_one_tmul (R := R) _ a
    have e₂ : (extendPt χ : R ⊗[k] A →ₐ[R] Q₂) ((1 : R) ⊗ₜ[k] a) = χ a := extendPt_one_tmul (R := R) χ a
    change g (ξ₀ ((1 : R) ⊗ₜ[k] a)) = (extendPt χ : R ⊗[k] A →ₐ[R] Q₂) ((1 : R) ⊗ₜ[k] a)
    rw [e₁, e₂]
    exact extendPt_one_tmul (R := R') χ a
  refine ⟨m, fun T t d d' ↦ ?_⟩
  -- the universal point
  let χ₁ : A →ₐ[k] Q₂ := (Algebra.TensorProduct.includeRight).comp Algebra.TensorProduct.includeLeft
  let χ₂ : A →ₐ[k] Q₂ := (Algebra.TensorProduct.includeRight).comp Algebra.TensorProduct.includeRight
  let ρ : R' →ₐ[k] Q₂ := IsScalarTower.toAlgHom k R' Q₂
  have huniv : ev m (specMap ρ) (specMap χ₁) * ev m (specMap ρ) (specMap χ₂) =
      ev₂ U (specMap ρ ≫ specMap φ) (specMap χ₁) (specMap χ₂) * ev m (specMap ρ) (specMap χ₁ * specMap χ₂) := by
    apply unitVal.injective
    rw [map_mul, map_mul, specMap_mul, specMap_comp]
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, hval, hval, hval, F.val_mul]
    have e₁ : restrictPt (extendPt χ₁ : R ⊗[k] A →ₐ[R] Q₂) = χ₁ := restrictPt_extendPt χ₁
    have e₂ : restrictPt (extendPt χ₂ : R ⊗[k] A →ₐ[R] Q₂) = χ₂ := restrictPt_extendPt χ₂
    have e₃ : IsTwist.mulPoint (extendPt χ₁ : R ⊗[k] A →ₐ[R] Q₂) (extendPt χ₂) = extendPt (IsTwist.mulPoint χ₁ χ₂) := by
      have h := extendPt_restrictPt (IsTwist.mulPoint (extendPt χ₁ : R ⊗[k] A →ₐ[R] Q₂) (extendPt χ₂))
      rw [restrictPt_mulPoint, e₁, e₂] at h
      exact h.symm
    rw [e₃, valPt, e₁, e₂]
    rfl
  let j : specOver k Q₂ ⟶ specOver k R' ⊗ (specOver k A ⊗ specOver k A) :=
    specProd (k := k) R' (A ⊗[k] A) ≫ specOver k R' ◁ specProd (k := k) A A
  have hj : j = lift (specMap ρ) (lift (specMap χ₁) (specMap χ₂)) := by
    change specProd (k := k) R' (A ⊗[k] A) ≫ specOver k R' ◁ specProd (k := k) A A = _
    rw [specProd, lift_whiskerLeft, specProd, comp_lift, specMap_comp, specMap_comp]
    rfl
  let p : T ⟶ specOver k Q₂ := lift t (lift d d') ≫ inv j
  have hp : p ≫ j = lift t (lift d d') := by simp [p]
  rw [hj, comp_lift, comp_lift] at hp
  have hp₁ : p ≫ specMap ρ = t := by simpa using congrArg (· ≫ fst _ _) hp
  have hp₂ : p ≫ specMap χ₁ = d := by simpa using congrArg (· ≫ snd _ _ ≫ fst _ _) hp
  have hp₃ : p ≫ specMap χ₂ = d' := by simpa using congrArg (· ≫ snd _ _ ≫ snd _ _) hp
  have h := congrArg ((Gm (Spec (.of k))).map p.op) huniv
  rw [map_mul, map_mul, map_ev, map_ev, map_ev, map_ev₂, MonObj.comp_mul, ← Category.assoc, hp₁, hp₂, hp₃] at h
  exact h

include hcoc hsymm in
/-- A symmetric cocycle of the finite commutative group scheme `Spec A`, with values in `𝔾_m`, over an affine scheme `Spec R`,
becomes trivial over a faithfully flat extension `R'` of `R`. -/
theorem exists_cocycle_splitting : ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra k R') (φ : R →ₐ[k] R'),
    φ.toRingHom.FaithfullyFlat ∧ ∃ m : (Gm (Spec (.of k))).obj (op (specOver k R' ⊗ specOver k A)),
      ∀ ⦃T : Over (Spec (.of k))⦄ (t : T ⟶ specOver k R') (d d' : T ⟶ specOver k A),
        ev m t d * ev m t d' = ev₂ U (t ≫ specMap φ) d d' * ev m t (d * d') := by
  obtain ⟨R', _, _, hff, ⟨F⟩⟩ := exists_splitFun U hcoc hsymm
  let _ : Algebra k R' := Algebra.compHom R' (algebraMap k R)
  have : IsScalarTower k R R' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact ⟨R', inferInstance, inferInstance, IsScalarTower.toAlgHom k R R',
    (RingHom.faithfullyFlat_algebraMap_iff (R := R) (S := R')).2 hff, exists_section_of_splitFun U F⟩

end Splitting

end Hopf

end SGA.SGA1.ExposeXI
