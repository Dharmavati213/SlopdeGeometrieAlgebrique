/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import SGA.Foundations.CommAlg.HopfDual

/-!
# Cartier duality for finite projective Hopf algebras

Let `A` be a bialgebra over `R` which is a finite and projective `R`-module, and `D = HopfDual R A` its dual.

* `HopfDual.evalEquiv`: the double dual of `A` is `A`, as a bialgebra.
* `HopfDual.pointsEquiv`: for a commutative `R`-algebra `C`, the homomorphisms of algebras `D → C` are the group-like elements of the
  `C`-bialgebra `C ⊗ A`. This is compatible with the group laws (`pointsEquiv_mul`) and natural in `C` (`pointsEquiv_comp`).

## References

* SGA 3, Exposé VII_A, 3.1.2.1, 3.3.0, 3.3.1.
-/

open TensorProduct Coalgebra

namespace HopfDual

section DoubleDual

variable {R A : Type*} [CommRing R] [Ring A] [Bialgebra R A] [Module.Finite R A] [Module.Projective R A]

/-- The dual is a finite module. -/
instance : Module.Finite R (HopfDual R A) := Module.Finite.equiv (toDual (R := R) (A := A)).symm

/-- The dual is a projective module. -/
instance : Module.Projective R (HopfDual R A) := Module.Projective.of_equiv (toDual (R := R) (A := A)).symm

/-- An element of `A`, as a linear form on the dual. -/
noncomputable def evalMap : A →ₗ[R] HopfDual R (HopfDual R A) where
  toFun x := toDual.symm (evalAt x)
  map_add' x y := HopfDual.ext fun f ↦ _root_.map_add (toDual f) x y
  map_smul' r x := HopfDual.ext fun f ↦ _root_.map_smul (toDual f) r x

@[simp] lemma evalMap_apply (x : A) (f : HopfDual R A) : (evalMap (R := R) x) f = f x := rfl

lemma bijective_evalMap : Function.Bijective (evalMap (R := R) (A := A)) := by
  obtain ⟨n, a, φ, hφ⟩ := exists_dualBasis R A
  refine ⟨fun x y h ↦ ?_, fun F ↦ ⟨∑ i, F (φ i) • a i, HopfDual.ext fun f ↦ ?_⟩⟩
  · rw [← hφ x, ← hφ y]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have := congrArg (fun F : HopfDual R (HopfDual R A) ↦ F (φ i)) h
    rw [evalMap_apply, evalMap_apply] at this
    rw [this]
  · rw [evalMap_apply, map_sum]
    conv_rhs => rw [eq_sum_of_dualBasis hφ f, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [_root_.map_smul, _root_.map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

omit [Module.Finite R A] [Module.Projective R A] in
lemma eval₂_eq_mul' (x y : A) (z : HopfDual R A ⊗[R] HopfDual R A) :
    eval₂ x y z = LinearMap.mul' R R (TensorProduct.map (evalAt x) (evalAt y) z) := by
  induction z with
  | zero => simp
  | add z w hz hw => simp only [_root_.map_add, hz, hw]
  | tmul f g => simp

lemma eval₂_map_evalMap (f g : HopfDual R A) (z : A ⊗[R] A) :
    eval₂ f g (TensorProduct.map evalMap evalMap z) = LinearMap.mul' R R (TensorProduct.map (toDual f) (toDual g) z) := by
  induction z with
  | zero => simp
  | add z w hz hw => simp only [_root_.map_add, hz, hw]
  | tmul x y => rw [TensorProduct.map_tmul, eval₂_tmul, evalMap_apply, evalMap_apply, TensorProduct.map_tmul, LinearMap.mul'_apply]

/-- VII_A 3.3.1: a finite and projective bialgebra is its double dual. -/
noncomputable def evalEquiv : A ≃ₐc[R] HopfDual R (HopfDual R A) :=
  BialgEquiv.ofAlgEquiv (AlgEquiv.ofLinearEquiv (LinearEquiv.ofBijective evalMap bijective_evalMap)
    (HopfDual.ext fun f ↦ by
      change f 1 = (1 : HopfDual R (HopfDual R A)) f
      rw [one_apply, counit_apply])
    fun x y ↦ HopfDual.ext fun f ↦ by
      change f (x * y) = (evalMap (R := R) x * evalMap (R := R) y) f
      rw [mul_apply, ← eval₂_comul, eval₂_eq_mul']
      rfl)
    (AlgHom.ext fun x ↦ by
      change counit (R := R) (evalMap (R := R) x) = counit (R := R) x
      rw [counit_apply, evalMap_apply, one_apply])
    (AlgHom.ext fun x ↦ ext₂ fun f g ↦ by
      change eval₂ f g (TensorProduct.map evalMap evalMap (comul x)) = eval₂ f g (comul (evalMap x))
      rw [eval₂_map_evalMap, eval₂_comul, evalMap_apply, mul_apply])

lemma evalEquiv_apply (x : A) (f : HopfDual R A) : (evalEquiv (R := R) x) f = f x := rfl

/-- The group-like elements of a finite projective bialgebra, in terms of linear forms. -/
theorem isGroupLikeElem_iff_forall (x : A) : IsGroupLikeElem R x ↔ (1 : HopfDual R A) x = 1 ∧ ∀ f g : HopfDual R A, (f * g) x = f x * g x := by
  rw [← isGroupLikeElem_map_equiv (evalEquiv (R := R) (A := A)), isGroupLikeElem_iff]
  rfl

end DoubleDual

section Map

variable {R A B E : Type*} [CommRing R] [Ring A] [Bialgebra R A] [Module.Finite R A] [Module.Projective R A] [Ring B] [Bialgebra R B]
  [Module.Finite R B] [Module.Projective R B] [Ring E] [Bialgebra R E] [Module.Finite R E] [Module.Projective R E]

/-- The transpose of a homomorphism of bialgebras, as a linear map. -/
noncomputable def mapLinear (f : A →ₐc[R] B) : HopfDual R B →ₗ[R] HopfDual R A where
  toFun g := toDual.symm ((toDual g).comp (f : A →ₗ[R] B))
  map_add' _ _ := HopfDual.ext fun _ ↦ rfl
  map_smul' _ _ := HopfDual.ext fun _ ↦ rfl

omit [Module.Finite R A] [Module.Projective R A] [Module.Finite R B] [Module.Projective R B] in
@[simp] lemma mapLinear_apply (f : A →ₐc[R] B) (g : HopfDual R B) (x : A) : (mapLinear f g) x = g (f x) := rfl

omit [Module.Finite R A] [Module.Projective R A] [Module.Finite R B] [Module.Projective R B] in
lemma eval₂_mapLinear (f : A →ₐc[R] B) (x y : A) (z : HopfDual R B ⊗[R] HopfDual R B) :
    eval₂ x y (TensorProduct.map (mapLinear f) (mapLinear f) z) = eval₂ (f x) (f y) z := by
  induction z with
  | zero => simp
  | add z w hz hw => simp only [_root_.map_add, hz, hw]
  | tmul g h => rw [TensorProduct.map_tmul, eval₂_tmul, eval₂_tmul, mapLinear_apply, mapLinear_apply]

omit [Module.Finite R A] [Module.Projective R A] [Module.Finite R B] [Module.Projective R B] in
lemma mul'_map_bialgHom (f : A →ₐc[R] B) (g h : HopfDual R B) (z : A ⊗[R] A) :
    LinearMap.mul' R R (TensorProduct.map (toDual g) (toDual h) (TensorProduct.map (f : A →ₗ[R] B) (f : A →ₗ[R] B) z)) =
      LinearMap.mul' R R (TensorProduct.map (toDual (mapLinear f g)) (toDual (mapLinear f h)) z) := by
  induction z with
  | zero => simp
  | add z w hz hw => simp only [_root_.map_add, hz, hw]
  | tmul x y => rfl

/-- VII_A 3.1.1, 3.3.1: the transpose of a homomorphism of bialgebras is a homomorphism of bialgebras. -/
noncomputable def map (f : A →ₐc[R] B) : HopfDual R B →ₐc[R] HopfDual R A :=
  BialgHom.ofAlgHom (AlgHom.ofLinearMap (mapLinear f)
    (HopfDual.ext fun x ↦ by rw [mapLinear_apply, one_apply, one_apply, CoalgHomClass.counit_comp_apply])
    fun g h ↦ HopfDual.ext fun x ↦ by
      rw [mapLinear_apply, mul_apply, mul_apply, ← CoalgHomClass.map_comp_comul_apply, ← mul'_map_bialgHom])
    (AlgHom.ext fun g ↦ by
      change (mapLinear f g) 1 = g 1
      rw [mapLinear_apply, map_one])
    (AlgHom.ext fun g ↦ ext₂ fun x y ↦ by
      change eval₂ x y (TensorProduct.map (mapLinear f) (mapLinear f) (comul g)) = eval₂ x y (comul (mapLinear f g))
      rw [eval₂_mapLinear, eval₂_comul, eval₂_comul, mapLinear_apply, map_mul f])

@[simp] lemma map_apply (f : A →ₐc[R] B) (g : HopfDual R B) (x : A) : (map f g) x = g (f x) := rfl

lemma map_id : map (BialgHom.id R A) = BialgHom.id R (HopfDual R A) := BialgHom.ext fun _ ↦ HopfDual.ext fun _ ↦ rfl

lemma map_comp (f : A →ₐc[R] B) (g : B →ₐc[R] E) : map (g.comp f) = (map f).comp (map g) :=
  BialgHom.ext fun _ ↦ HopfDual.ext fun _ ↦ rfl

/-- The isomorphism with the double dual is natural. -/
lemma map_map_evalEquiv (f : A →ₐc[R] B) (x : A) : map (map f) (evalEquiv x) = evalEquiv (R := R) (f x) := HopfDual.ext fun _ ↦ rfl

/-- VII_A 3.1.1: the functor "dual" is fully faithful on finite projective bialgebras. -/
theorem bijective_map : Function.Bijective (map (R := R) (A := A) (B := B)) := by
  refine ⟨fun f g h ↦ BialgHom.ext fun x ↦ (evalEquiv (R := R) (A := B)).injective ?_, fun φ ↦ ?_⟩
  · exact (map_map_evalEquiv f x).symm.trans ((congrArg (fun k ↦ map k (evalEquiv (R := R) x)) h).trans (map_map_evalEquiv g x))
  · refine ⟨((evalEquiv (R := R) (A := B)).symm : HopfDual R (HopfDual R B) →ₐc[R] B).comp ((map φ).comp
      (evalEquiv (R := R) (A := A) : A →ₐc[R] HopfDual R (HopfDual R A))), BialgHom.ext fun g ↦ HopfDual.ext fun x ↦ ?_⟩
    have h (F : HopfDual R (HopfDual R B)) : g ((evalEquiv (R := R) (A := B)).symm F) = F g := by
      conv_rhs => rw [← (evalEquiv (R := R) (A := B)).apply_symm_apply F, evalEquiv_apply]
    exact h _

end Map

section Points

variable {R A : Type*} [CommRing R] [Ring A] [Bialgebra R A] [Module.Finite R A] [Module.Projective R A]
variable (C : Type*) [CommRing C] [Algebra R C]

/-- The base change of a linear form. -/
noncomputable def baseChange (f : HopfDual R A) : HopfDual C (C ⊗[R] A) :=
  toDual.symm ((AlgebraTensorModule.rid R C C).toLinearMap.comp ((toDual f).baseChange C))

variable {C}

omit [Module.Finite R A] [Module.Projective R A] in
@[simp] lemma baseChange_tmul (f : HopfDual R A) (c : C) (x : A) : (baseChange C f) (c ⊗ₜ x) = f x • c := rfl

omit [Module.Finite R A] [Module.Projective R A] in
/-- Linear forms on `C ⊗ A` are determined by their values on `A`. -/
lemma ext_one_tmul {F G : HopfDual C (C ⊗[R] A)} (h : ∀ x : A, F (1 ⊗ₜ x) = G (1 ⊗ₜ x)) : F = G := by
  refine HopfDual.ext fun z ↦ ?_
  induction z with
  | zero => simp
  | add z w hz hw => simp only [_root_.map_add, hz, hw]
  | tmul c x =>
    have e : (c ⊗ₜ x : C ⊗[R] A) = c • ((1 : C) ⊗ₜ x) := by rw [smul_tmul', smul_eq_mul, mul_one]
    rw [e, _root_.map_smul, _root_.map_smul, h]

omit [Module.Finite R A] [Module.Projective R A] in
lemma baseChange_add (f g : HopfDual R A) : baseChange C (f + g) = baseChange C f + baseChange C g := ext_one_tmul fun x ↦ by
  rw [add_apply, baseChange_tmul, baseChange_tmul, baseChange_tmul, add_apply, add_smul]

omit [Module.Finite R A] [Module.Projective R A] in
lemma baseChange_smul (r : R) (f : HopfDual R A) : baseChange C (r • f) = algebraMap R C r • baseChange C f := ext_one_tmul fun x ↦ by
  rw [smul_apply, baseChange_tmul, baseChange_tmul, smul_apply, mul_smul, Algebra.smul_def]

omit [Module.Finite R A] [Module.Projective R A] in
lemma baseChange_one : baseChange C (1 : HopfDual R A) = 1 := ext_one_tmul fun x ↦ by
  rw [baseChange_tmul, one_apply, one_apply, TensorProduct.counit_tmul]
  simp

omit [Module.Finite R A] [Module.Projective R A] in
lemma mul'_tensorTensorTensorComm (f g : HopfDual R A) (z : A ⊗[R] A) :
    LinearMap.mul' C C (TensorProduct.map (R := C) (toDual (baseChange C f)) (toDual (baseChange C g))
      (AlgebraTensorModule.tensorTensorTensorComm R C R C C C A A (((1 : C) ⊗ₜ[C] (1 : C)) ⊗ₜ[R] z))) =
      algebraMap R C (LinearMap.mul' R R (TensorProduct.map (toDual f) (toDual g) z)) := by
  induction z with
  | zero => simp
  | add z w hz hw => simp only [tmul_add, _root_.map_add, hz, hw]
  | tmul x y =>
    rw [AlgebraTensorModule.tensorTensorTensorComm_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply, TensorProduct.map_tmul,
      LinearMap.mul'_apply, baseChange_tmul, baseChange_tmul, Algebra.smul_def, Algebra.smul_def, mul_one, mul_one, map_mul]

omit [Module.Finite R A] [Module.Projective R A] in
lemma baseChange_mul (f g : HopfDual R A) : baseChange C (f * g) = baseChange C f * baseChange C g := ext_one_tmul fun x ↦ by
  rw [baseChange_tmul, mul_apply, mul_apply, TensorProduct.comul_tmul, CommSemiring.comul_apply, mul'_tensorTensorTensorComm, Algebra.smul_def,
    mul_one]

omit [Module.Finite R A] [Module.Projective R A] in
/-- Linear forms on `C ⊗ A` are combinations of base changes. -/
lemma eq_sum_baseChange {n : ℕ} {a : Fin n → A} {φ : Fin n → HopfDual R A} (h : ∀ x, ∑ i, φ i x • a i = x) (F : HopfDual C (C ⊗[R] A)) :
    F = ∑ i, F (1 ⊗ₜ a i) • baseChange C (φ i) := ext_one_tmul fun x ↦ by
  have h1 : (∑ i, F (1 ⊗ₜ a i) • baseChange C (φ i)) ((1 : C) ⊗ₜ[R] x) = ∑ i, F (1 ⊗ₜ a i) * (baseChange C (φ i)) (1 ⊗ₜ x) := by
    change evalAt (R := C) ((1 : C) ⊗ₜ[R] x) _ = _
    rw [map_sum]
    rfl
  rw [h1]
  conv_lhs => rw [← h x, tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [baseChange_tmul, tmul_smul]
  change toDual F (φ i x • ((1 : C) ⊗ₜ[R] a i)) = _
  rw [LinearMap.map_smul_of_tower, Algebra.smul_def, Algebra.smul_def, mul_one, mul_comm]

/-- The homomorphism of algebras `D → C` defined by a group-like element of `C ⊗ A`. -/
noncomputable def pointOfGroupLike (z : GroupLike C (C ⊗[R] A)) : HopfDual R A →ₐ[R] C :=
  AlgHom.ofLinearMap
    { toFun f := (baseChange C f) z.val
      map_add' f g := by rw [baseChange_add, add_apply]
      map_smul' r f := by
        rw [baseChange_smul, smul_apply, Algebra.smul_def]
        rfl }
    (by
      change (baseChange C (1 : HopfDual R A)) z.val = 1
      rw [baseChange_one]
      exact ((isGroupLikeElem_iff_forall (R := C) z.val).mp z.2).1)
    fun f g ↦ by
      change (baseChange C (f * g)) z.val = (baseChange C f) z.val * (baseChange C g) z.val
      rw [baseChange_mul]
      exact ((isGroupLikeElem_iff_forall (R := C) z.val).mp z.2).2 _ _

@[simp] lemma pointOfGroupLike_apply (z : GroupLike C (C ⊗[R] A)) (f : HopfDual R A) : pointOfGroupLike z f = (baseChange C f) z.val := rfl

/-- The element `∑ ψ(φ i) ⊗ a i` of `C ⊗ A` defined by a homomorphism `ψ : D → C`. -/
lemma exists_groupLike (ψ : HopfDual R A →ₐ[R] C) : ∃ z : GroupLike C (C ⊗[R] A), pointOfGroupLike z = ψ := by
  obtain ⟨n, a, φ, hφ⟩ := exists_dualBasis R A
  let z : C ⊗[R] A := ∑ i, ψ (φ i) ⊗ₜ a i
  have hz (f : HopfDual R A) : (baseChange C f) z = ψ f := by
    rw [map_sum]
    conv_rhs => rw [eq_sum_of_dualBasis hφ f, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [baseChange_tmul, _root_.map_smul]
  have hg : IsGroupLikeElem C z := by
    refine (isGroupLikeElem_iff_forall (R := C) z).mpr ⟨by rw [← baseChange_one (R := R), hz, map_one], fun F G ↦ ?_⟩
    rw [eq_sum_baseChange hφ F, eq_sum_baseChange hφ G, Finset.sum_mul_sum]
    simp only [smul_mul_smul_comm, ← baseChange_mul]
    change evalAt (R := C) z _ = evalAt (R := C) z _ * evalAt (R := C) z _
    simp only [map_sum, _root_.map_smul, evalAt_apply, hz, map_mul, Finset.sum_mul_sum, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  exact ⟨⟨z, hg⟩, AlgHom.ext fun f ↦ hz f⟩

lemma injective_pointOfGroupLike : Function.Injective (pointOfGroupLike (R := R) (A := A) (C := C)) := fun z w h ↦ by
  obtain ⟨n, a, φ, hφ⟩ := exists_dualBasis R A
  refine GroupLike.val_injective ((bijective_evalMap (R := C) (A := C ⊗[R] A)).1 (HopfDual.ext fun F ↦ ?_))
  rw [evalMap_apply, evalMap_apply, eq_sum_baseChange hφ F]
  change evalAt (R := C) z.val _ = evalAt (R := C) w.val _
  simp only [map_sum, _root_.map_smul, evalAt_apply]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg _ (DFunLike.congr_fun h (φ i))

/-- VII_A 3.1.2.1 and 3.3.0: let `A` be a finite and projective bialgebra over `R`, and `D` its dual. For a commutative `R`-algebra `C`, the
homomorphisms of `R`-algebras `D → C` are the group-like elements of the `C`-bialgebra `C ⊗ A`. (The points of `Spec D`, if `D` is commutative, are
the points of `Spec* A`, in the notation of VII_A 3.1.2.) -/
noncomputable def pointsEquiv : GroupLike C (C ⊗[R] A) ≃ (HopfDual R A →ₐ[R] C) :=
  Equiv.ofBijective pointOfGroupLike ⟨injective_pointOfGroupLike, exists_groupLike⟩

lemma pointsEquiv_apply (z : GroupLike C (C ⊗[R] A)) (f : HopfDual R A) : pointsEquiv z f = (baseChange C f) z.val := rfl

/-- Elements of `C ⊗ A` are determined by the values of the linear forms of `A`. -/
lemma ext_baseChange {z w : C ⊗[R] A} (h : ∀ f : HopfDual R A, (baseChange C f) z = (baseChange C f) w) : z = w := by
  obtain ⟨n, a, φ, hφ⟩ := exists_dualBasis R A
  refine (bijective_evalMap (R := C) (A := C ⊗[R] A)).1 (HopfDual.ext fun F ↦ ?_)
  rw [evalMap_apply, evalMap_apply, eq_sum_baseChange hφ F]
  change evalAt (R := C) z _ = evalAt (R := C) w _
  simp only [map_sum, _root_.map_smul, evalAt_apply, h]

omit [Module.Finite R A] [Module.Projective R A] in
/-- The linear form `f ↦ f(z)` on the dual, for `z ∈ C ⊗ A`. -/
lemma exists_evalBase (z : C ⊗[R] A) : ∃ e : HopfDual R A →ₗ[R] C, ∀ f, e f = (baseChange C f) z :=
  ⟨{ toFun f := (baseChange C f) z
     map_add' f g := by rw [baseChange_add, add_apply]
     map_smul' r f := by
      rw [baseChange_smul, smul_apply, Algebra.smul_def]
      rfl }, fun _ ↦ rfl⟩

/-- The linear form `f ↦ f(z)` on the dual, for `z ∈ C ⊗ A`. -/
noncomputable def evalBase (z : C ⊗[R] A) : HopfDual R A →ₗ[R] C := (exists_evalBase z).choose

omit [Module.Finite R A] [Module.Projective R A] in
lemma evalBase_apply (z : C ⊗[R] A) (f : HopfDual R A) : evalBase z f = (baseChange C f) z := (exists_evalBase z).choose_spec f

omit [Module.Finite R A] [Module.Projective R A] in
lemma mul'_map_evalBase (c d : C) (x y : A) (u : HopfDual R A ⊗[R] HopfDual R A) :
    LinearMap.mul' R C (TensorProduct.map (evalBase (c ⊗ₜ x)) (evalBase (d ⊗ₜ y)) u) = eval₂ x y u • (c * d) := by
  induction u with
  | zero => simp
  | add u v hu hv => rw [_root_.map_add, _root_.map_add, hu, hv, _root_.map_add, add_smul]
  | tmul f g =>
    rw [TensorProduct.map_tmul, LinearMap.mul'_apply, evalBase_apply, evalBase_apply, baseChange_tmul, baseChange_tmul, eval₂_tmul,
      smul_mul_smul_comm]

/-- The value of `f` at a product, in terms of the comultiplication of `f`. -/
lemma baseChange_apply_mul (f : HopfDual R A) (z w : C ⊗[R] A) :
    (baseChange C f) (z * w) = LinearMap.mul' R C (TensorProduct.map (evalBase z) (evalBase w) (comul (R := R) f)) := by
  have hadd (z z' : C ⊗[R] A) : evalBase (R := R) (A := A) (z + z') = evalBase z + evalBase z' := LinearMap.ext fun f ↦ by
    rw [LinearMap.add_apply, evalBase_apply, evalBase_apply, evalBase_apply, _root_.map_add]
  have hzero : evalBase (R := R) (A := A) (0 : C ⊗[R] A) = 0 := LinearMap.ext fun f ↦ by
    rw [evalBase_apply, _root_.map_zero, LinearMap.zero_apply]
  induction z with
  | zero => simp [hzero]
  | add z z' hz hz' => rw [add_mul, _root_.map_add, hz, hz', hadd, TensorProduct.map_add_left, LinearMap.add_apply, _root_.map_add]
  | tmul c x =>
    induction w with
    | zero => simp [hzero]
    | add w w' hw hw' => rw [mul_add, _root_.map_add, hw, hw', hadd, TensorProduct.map_add_right, LinearMap.add_apply, _root_.map_add]
    | tmul d y => rw [Algebra.TensorProduct.tmul_mul_tmul, baseChange_tmul, mul'_map_evalBase, eval₂_comul]

/-- The bijection of `pointsEquiv` sends products to convolution products. -/
theorem pointsEquiv_mul (z w : GroupLike C (C ⊗[R] A)) (f : HopfDual R A) : pointsEquiv (z * w) f =
    LinearMap.mul' R C (TensorProduct.map (pointsEquiv z).toLinearMap (pointsEquiv w).toLinearMap (comul (R := R) f)) := by
  have h (z : GroupLike C (C ⊗[R] A)) : (pointsEquiv z).toLinearMap = evalBase z.val := LinearMap.ext fun f ↦ (evalBase_apply z.val f).symm
  rw [h, h, ← baseChange_apply_mul]
  rfl

/-- The bijection of `pointsEquiv` is natural in `C`. -/
theorem pointsEquiv_comp {C' : Type*} [CommRing C'] [Algebra R C'] (g : C →ₐ[R] C') (z : GroupLike C (C ⊗[R] A)) :
    (pointsEquiv.symm (g.comp (pointsEquiv z))).val = TensorProduct.map g.toLinearMap LinearMap.id z.val := by
  refine ext_baseChange fun f ↦ ?_
  have h1 : (baseChange C' f) (pointsEquiv.symm (g.comp (pointsEquiv z))).val = g (pointsEquiv z f) := by
    rw [← pointsEquiv_apply, Equiv.apply_symm_apply]
    rfl
  rw [h1, pointsEquiv_apply]
  generalize z.val = u
  induction u with
  | zero => simp
  | add u v hu hv => simp only [_root_.map_add, hu, hv]
  | tmul c x => rw [baseChange_tmul, TensorProduct.map_tmul, baseChange_tmul]; exact _root_.map_smul g _ _

end Points

end HopfDual
