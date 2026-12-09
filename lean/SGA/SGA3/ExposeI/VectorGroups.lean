/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.Diagonalizable
import SGA.SGA3.ExposeIX.Integral
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
import Mathlib.RingTheory.HopfAlgebra.Basic


/-!
# SGA 3, Exposé I, 4.6.1 over an affine base: the vector group `V(M)`

Let `S = Spec R` and `M` an `R`-module (a quasi-coherent module on `S`). SGA's `V(M)` is the
functor `T ↦ Hom_{𝒪_T}(M ⊗ 𝒪_T, 𝒪_T)`, represented by `Spec Sym_R(M)` (EGA II 1.7.8).

* `vectorFibrationPoints`: for every scheme `T` over `S` (not only affine ones), the `T`-points of
  `V(M) = Spec Sym_R(M)` are the `R`-linear maps `M → Γ(T, 𝒪_T)`; `vectorFibrationPointsHom` is
  SGA's form, `Hom_{Γ(T, 𝒪_T)}(Γ(T, 𝒪_T) ⊗_R M, Γ(T, 𝒪_T))`; natural in `T`
  (`vectorFibrationPoints_comp`).
* `instHopfAlgebraSymmetricAlgebra`: the Hopf algebra structure on `Sym_R(M)`, with `ι x`
  primitive and antipode `ι x ↦ -ι x` (mathlib has the bialgebra).
* `vectorGroupPoints`: `V(M)` is a commutative group scheme, and its group of `T`-points is the
  additive group of linear maps `M → Γ(T, 𝒪_T)`.

For `M = R` this is the additive group `𝔾_a = Spec R[T]`. Missing: the `𝒪_S`-module structure
as a morphism of schemes, a base `S` which is not affine, and 4.6.2–4.6.6 for `V`.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry
open scoped TensorProduct

namespace SGA.SGA3.ExposeI

section Hopf

open TensorProduct SymmetricAlgebra Coalgebra

variable (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M]

/-- The antipode of `Sym_R(M)`: the algebra map with `ι x ↦ -ι x`. -/
noncomputable def symAntipode : SymmetricAlgebra R M →ₐ[R] SymmetricAlgebra R M :=
  SymmetricAlgebra.lift (-SymmetricAlgebra.ι R M)

variable {R M} in
lemma symAntipode_ι (x : M) : symAntipode R M (ι R M x) = -ι R M x := by
  simp [symAntipode]

lemma lmul'_map_comul_left :
    (Algebra.TensorProduct.lmul' R).comp ((Algebra.TensorProduct.map (symAntipode R M)
      (AlgHom.id R _)).comp (Bialgebra.comulAlgHom R (SymmetricAlgebra R M))) =
      (Algebra.ofId R _).comp (Bialgebra.counitAlgHom R (SymmetricAlgebra R M)) := by
  apply SymmetricAlgebra.algHom_ext
  refine LinearMap.ext fun x ↦ ?_
  simp [comul_ι, symAntipode_ι, algebraMapInv]

lemma lmul'_map_comul_right :
    (Algebra.TensorProduct.lmul' R).comp ((Algebra.TensorProduct.map (AlgHom.id R _)
      (symAntipode R M)).comp (Bialgebra.comulAlgHom R (SymmetricAlgebra R M))) =
      (Algebra.ofId R _).comp (Bialgebra.counitAlgHom R (SymmetricAlgebra R M)) := by
  apply SymmetricAlgebra.algHom_ext
  refine LinearMap.ext fun x ↦ ?_
  simp [comul_ι, symAntipode_ι, algebraMapInv]

/-- The Hopf algebra `Sym_R(M)`, with `ι x` primitive: the algebra of functions of the vector
group `V(M)` (I 4.6.1). -/
noncomputable instance instHopfAlgebraSymmetricAlgebra :
    HopfAlgebra R (SymmetricAlgebra R M) where
  antipode := (symAntipode R M).toLinearMap
  mul_antipode_rTensor_comul := LinearMap.ext fun a ↦ congr($(lmul'_map_comul_left R M) a)
  mul_antipode_lTensor_comul := LinearMap.ext fun a ↦ congr($(lmul'_map_comul_right R M) a)

end Hopf

section Points

variable (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M]


/-- I 4.6.1, over `S = Spec R`: the vector fibration `V(M) = Spec Sym_R(M)` over `Spec R`. -/
noncomputable abbrev vectorFibration : Over (Spec (.of R)) :=
  (Spec (.of (SymmetricAlgebra R M))).asOver (Spec (.of R))

variable {R M} {T : Over (Spec (.of R))}

lemma toRingHom_left_comp_algebraMap (φ : T ⟶ vectorFibration R M) :
    φ.left.toRingHom.comp (algebraMap R (SymmetricAlgebra R M)) = T.hom.toRingHom :=
  (Scheme.Hom.toRingHom_comp_specMap (A := .of (SymmetricAlgebra R M)) φ.left
    (CommRingCat.ofHom (algebraMap R (SymmetricAlgebra R M)))).symm.trans
    (congrArg Scheme.Hom.toRingHom (Over.w φ))

/-- The ring homomorphism `Sym_R(M) → Γ(T, 𝒪_T)` defined by a semilinear map `M → Γ(T, 𝒪_T)`. -/
noncomputable def ringHomOfSemilinear (f : M →ₛₗ[T.hom.toRingHom] Γ(T.left, ⊤)) :
    SymmetricAlgebra R M →+* Γ(T.left, ⊤) :=
  letI := T.hom.toRingHom.toAlgebra
  (SymmetricAlgebra.lift
    { toFun := f, map_add' := f.map_add, map_smul' := fun r m ↦ f.map_smulₛₗ r m }).toRingHom

lemma ringHomOfSemilinear_ι (f : M →ₛₗ[T.hom.toRingHom] Γ(T.left, ⊤)) (m : M) :
    ringHomOfSemilinear f (SymmetricAlgebra.ι R M m) = f m := by
  let _ := T.hom.toRingHom.toAlgebra
  exact SymmetricAlgebra.lift_ι_apply _ m

lemma ringHomOfSemilinear_algebraMap (f : M →ₛₗ[T.hom.toRingHom] Γ(T.left, ⊤)) (r : R) :
    ringHomOfSemilinear f (algebraMap R (SymmetricAlgebra R M) r) = T.hom.toRingHom r := by
  let _ := T.hom.toRingHom.toAlgebra
  exact AlgHom.commutes _ r

/-- The morphism `T ⟶ V(M)` defined by a semilinear map `M → Γ(T, 𝒪_T)`. -/
noncomputable def specHomOfSemilinear (f : M →ₛₗ[T.hom.toRingHom] Γ(T.left, ⊤)) :
    T.left ⟶ Spec (.of (SymmetricAlgebra R M)) :=
  T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (ringHomOfSemilinear f))

lemma toRingHom_specHomOfSemilinear (f : M →ₛₗ[T.hom.toRingHom] Γ(T.left, ⊤)) :
    (specHomOfSemilinear f).toRingHom = ringHomOfSemilinear f :=
  Scheme.Hom.toRingHom_toSpecΓ_comp _

lemma specHomOfSemilinear_comp (f : M →ₛₗ[T.hom.toRingHom] Γ(T.left, ⊤)) :
    specHomOfSemilinear f ≫ Spec.map (CommRingCat.ofHom (algebraMap R (SymmetricAlgebra R M))) =
      T.hom := by
  apply Scheme.Hom.toRingHom_injective
  rw [Scheme.Hom.toRingHom_comp_specMap, toRingHom_specHomOfSemilinear]
  ext r
  exact ringHomOfSemilinear_algebraMap f r

/-- The semilinear map `M → Γ(T, 𝒪_T)` of a point `T ⟶ V(M)`. -/
noncomputable def semilinearOfHom (φ : T ⟶ vectorFibration R M) :
    M →ₛₗ[T.hom.toRingHom] Γ(T.left, ⊤) where
  toFun m := φ.left.toRingHom (SymmetricAlgebra.ι R M m)
  map_add' m n := by rw [map_add, map_add]
  map_smul' r m := by
    rw [map_smul, Algebra.smul_def, map_mul, ← RingHom.comp_apply,
      toRingHom_left_comp_algebraMap, smul_eq_mul]

/-- **I 4.6.1**, over `S = Spec R`, for every scheme `T` over `S`: the `T`-points of
`V(M) = Spec Sym_R(M)` are the `R`-linear maps `M → Γ(T, 𝒪_T)`. -/
noncomputable def vectorFibrationPoints (T : Over (Spec (.of R))) :
    (T ⟶ vectorFibration R M) ≃ (M →ₛₗ[T.hom.toRingHom] Γ(T.left, ⊤)) where
  toFun := semilinearOfHom
  invFun f := Over.homMk (V := vectorFibration R M) (specHomOfSemilinear f)
    (specHomOfSemilinear_comp f)
  left_inv φ := by
    ext1
    refine Scheme.Hom.toRingHom_injective ((toRingHom_specHomOfSemilinear _).trans ?_)
    refine RingHom.ext fun a ↦ ?_
    induction a using SymmetricAlgebra.induction with
    | algebraMap r =>
      rw [ringHomOfSemilinear_algebraMap, ← RingHom.comp_apply, toRingHom_left_comp_algebraMap]
    | ι m => rw [ringHomOfSemilinear_ι]; rfl
    | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  right_inv f := by
    ext m
    change (specHomOfSemilinear f).toRingHom (SymmetricAlgebra.ι R M m) = f m
    rw [toRingHom_specHomOfSemilinear, ringHomOfSemilinear_ι]

lemma vectorFibrationPoints_apply (φ : T ⟶ vectorFibration R M) (m : M) :
    vectorFibrationPoints T φ m = φ.left.toRingHom (SymmetricAlgebra.ι R M m) := rfl


lemma vectorFibrationPoints_comp {T T' : Over (Spec (.of R))} (g : T' ⟶ T)
    (φ : T ⟶ vectorFibration R M) (m : M) :
    vectorFibrationPoints T' (g ≫ φ) m = g.left.appTop (vectorFibrationPoints T φ m) :=
  congr($(Scheme.Hom.toRingHom_comp (A := .of (SymmetricAlgebra R M)) g.left φ.left)
    (SymmetricAlgebra.ι R M m))

/-- Semilinear maps `M → Γ(T, 𝒪_T)` are the `R`-linear maps for the algebra `Γ(T, 𝒪_T)`. -/
noncomputable def semilinearEquivLinear (T : Over (Spec (.of R))) :
    letI := T.hom.toRingHom.toAlgebra
    (M →ₛₗ[T.hom.toRingHom] Γ(T.left, ⊤)) ≃ (M →ₗ[R] Γ(T.left, ⊤)) :=
  letI := T.hom.toRingHom.toAlgebra
  { toFun f := { toFun := f, map_add' := f.map_add, map_smul' := f.map_smulₛₗ }
    invFun f := { toFun := f, map_add' := f.map_add, map_smul' := f.map_smul }
    left_inv _ := rfl
    right_inv _ := rfl }

/-- **I 4.6.1** in SGA's form, over `S = Spec R`, for every scheme `T` over `S`:
`V(M)(T) = Hom_{𝒪_T}(M ⊗ 𝒪_T, 𝒪_T)`, here on global sections,
`Hom_{Γ(T, 𝒪_T)}(Γ(T, 𝒪_T) ⊗_R M, Γ(T, 𝒪_T))`. -/
noncomputable def vectorFibrationPointsHom (T : Over (Spec (.of R))) :
    letI := T.hom.toRingHom.toAlgebra
    (T ⟶ vectorFibration R M) ≃ (Γ(T.left, ⊤) ⊗[R] M →ₗ[Γ(T.left, ⊤)] Γ(T.left, ⊤)) :=
  letI := T.hom.toRingHom.toAlgebra
  ((vectorFibrationPoints T).trans (semilinearEquivLinear T)).trans
    (LinearMap.liftBaseChangeEquiv _).toEquiv

end Points

section Group

open MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct

variable {R A : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A]

/-- If `x ∈ A` is primitive, then `φ ↦ φ^*(x)` is additive on the points of the group scheme
`Spec A`. -/
lemma toRingHom_mul_apply_of_isPrimitive {x : A}
    (hx : Coalgebra.comul (R := R) x = x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x)
    {T : Over (Spec (.of R))} (φ ψ : T ⟶ (Spec (.of A)).asOver (Spec (.of R))) :
    (φ * ψ).left.toRingHom x = φ.left.toRingHom x + ψ.left.toRingHom x := by
  let l : T.left ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (Spec.map (CommRingCat.ofHom (algebraMap R A))) := (lift φ ψ).left
  have h₁ : (l ≫ (pullbackSpecIso R A A).hom) ≫ Spec.map (CommRingCat.ofHom
      Algebra.TensorProduct.includeLeftRingHom) = φ.left := by
    rw [Category.assoc, pullbackSpecIso_hom_fst]
    exact congr($(lift_fst φ ψ).left)
  have h₂ : (l ≫ (pullbackSpecIso R A A).hom) ≫ Spec.map (CommRingCat.ofHom
      (RingHomClass.toRingHom Algebra.TensorProduct.includeRight)) = ψ.left := by
    rw [Category.assoc, pullbackSpecIso_hom_snd]
    exact congr($(lift_snd φ ψ).left)
  have h : (φ * ψ).left = (l ≫ (pullbackSpecIso R A A).hom) ≫
      Spec.map (CommRingCat.ofHom (Bialgebra.comulAlgHom R A).toRingHom) :=
    (Category.assoc _ _ _).symm
  rw [h, ← h₁, ← h₂, Scheme.Hom.toRingHom_comp_specMap, Scheme.Hom.toRingHom_comp_specMap,
    Scheme.Hom.toRingHom_comp_specMap]
  simp only [CommRingCat.hom_ofHom, RingHom.comp_apply, ← map_add]
  congr 1

variable {M : Type u} [AddCommGroup M] [Module R M]

/-- **I 4.6.1**, over `S = Spec R`: `V(M)` is a commutative group scheme (the group scheme of the
Hopf algebra `Sym_R(M)`), and its `T`-points form the additive group of `R`-linear maps
`M → Γ(T, 𝒪_T)`. -/
noncomputable def vectorGroupPoints (T : Over (Spec (.of R))) :
    (T ⟶ (ExposeIX.specGrp R (SymmetricAlgebra R M)).X) ≃*
      Multiplicative (M →ₛₗ[T.hom.toRingHom] Γ(T.left, ⊤)) where
  toEquiv := (vectorFibrationPoints T).trans Multiplicative.ofAdd
  map_mul' φ ψ := by
    apply Multiplicative.toAdd.injective
    ext m
    exact toRingHom_mul_apply_of_isPrimitive (SymmetricAlgebra.comul_ι R M m) φ ψ

end Group

end SGA.SGA3.ExposeI
