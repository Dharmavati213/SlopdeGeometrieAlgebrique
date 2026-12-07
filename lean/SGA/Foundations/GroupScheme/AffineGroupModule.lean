/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom
import SGA.Foundations.CommAlg.Comodule
import SGA.Foundations.GroupScheme.GroupFunctorCohomology

/-!
# Modules with an action of an affine group, and comodules

Let `R` be a commutative ring and `A` a commutative Hopf algebra over `R`. We use the category
`AffOver R` of affine schemes over `Spec R`, the opposite of the category of commutative
`R`-algebras.

* `AffOver.ringFunctor R`: the ring functor `B ↦ B` on `AffOver R`.
* `AffOver.groupFunctor R A`: the group functor `B ↦ Hom(A, B)` of the affine group `Spec A`.
* `AffOver.W M`: the module functor `B ↦ B ⊗ M` of an `R`-module `M` (SGA 3 I 4.6.1).
* `AffOver.wHomEquiv`: `W` is fully faithful (SGA 3 I 4.6.2 (ii)).
* `Comodule.toGModule`: a comodule structure on `M` makes `W M` a module over the group functor.
* `AffOver.comoduleEquiv`: comodule structures on `M` are the same as actions of the group functor
  on `W M` (SGA 3 I 4.7.2).
* `AffOver.comoduleHomEquiv`: morphisms of comodules are the same as equivariant morphisms
  (SGA 3 I 4.7.2).

SGA uses all schemes over `S = Spec R` as test objects. Here only the affine ones are used.

## References

* SGA 3, Exposé I, 4.6, 4.7.2.
-/

universe u

open CategoryTheory Opposite TensorProduct

/-- The category of affine schemes over `Spec R`: the opposite of the category of commutative
`R`-algebras. -/
abbrev AffOver (R : Type u) [CommRing R] := (CommAlgCat.{u} R)ᵒᵖ

namespace AffOver

variable (R : Type u) [CommRing R]

variable {R} in
/-- The algebra of an object of `AffOver R`. -/
abbrev alg (U : (AffOver R)ᵒᵖ) : CommAlgCat.{u} R := U.unop.unop

variable {R} in
/-- The algebra homomorphism of a map in `AffOver R`. -/
abbrev algHom {U V : (AffOver R)ᵒᵖ} (f : U ⟶ V) : alg U →ₐ[R] alg V := f.unop.unop.hom

/-- The object of `AffOver R` defined by a commutative `R`-algebra. -/
abbrev spec (B : Type u) [CommRing B] [Algebra R B] : (AffOver R)ᵒᵖ := op (op (CommAlgCat.of R B))

variable {R} in
/-- The map in `AffOver R` defined by an algebra homomorphism. -/
abbrev specMap {B B' : Type u} [CommRing B] [Algebra R B] [CommRing B'] [Algebra R B']
    (φ : B →ₐ[R] B') : spec R B ⟶ spec R B' := (CommAlgCat.ofHom φ).op.op

/-- The ring functor `B ↦ B` on `AffOver R`. -/
noncomputable abbrev ringFunctor : (AffOver R)ᵒᵖ ⥤ RingCat.{u} where
  obj U := RingCat.of (alg U)
  map f := RingCat.ofHom (algHom f).toRingHom

/-- The group of points `Hom(A, B)` of the affine group of a commutative Hopf algebra `A`, with
values in a commutative algebra `B`. -/
noncomputable abbrev pointsGroup (A B : Type u) [CommRing A] [HopfAlgebra R A] [CommRing B]
    [Algebra R B] : Group (WithConv (A →ₐ[R] B)) :=
  { (inferInstance : Monoid (WithConv (A →ₐ[R] B))) with
    inv f := WithConv.toConv (f.ofConv.comp (HopfAlgebra.antipodeAlgHom R A))
    inv_mul_cancel f := by
      have h := AlgHom.comp_convMul_distrib f.ofConv
        (WithConv.toConv (HopfAlgebra.antipodeAlgHom R A)) (WithConv.toConv (AlgHom.id R A))
      rw [AlgHom.antipode_id_cancel] at h
      refine (congrArg WithConv.toConv h).symm.trans ?_
      refine congrArg WithConv.toConv (AlgHom.ext fun a ↦ ?_)
      exact f.ofConv.commutes _ }

/-- The group functor `B ↦ Hom(A, B)` of the affine group of a commutative Hopf algebra `A`. -/
noncomputable def groupFunctor (A : Type u) [CommRing A] [HopfAlgebra R A] :
    (AffOver R)ᵒᵖ ⥤ GrpCat.{u} where
  obj U := @GrpCat.of (WithConv (A →ₐ[R] alg U)) (pointsGroup R A (alg U))
  map {U V} f := @GrpCat.ofHom _ _ (pointsGroup R A (alg U)) (pointsGroup R A (alg V))
    { toFun g := WithConv.toConv ((algHom f).comp g.ofConv)
      map_one' := by
        refine congrArg WithConv.toConv (AlgHom.ext fun a ↦ ?_)
        exact (algHom f).commutes _
      map_mul' g h := by
        refine congrArg WithConv.toConv ?_
        exact AlgHom.comp_convMul_distrib (algHom f) g h }
  map_id U := rfl
  map_comp f g := rfl

variable {R} in
/-- The algebra homomorphism of a point of the group functor. -/
abbrev pointHom {A : Type u} [CommRing A] [HopfAlgebra R A] {U : (AffOver R)ᵒᵖ}
    (g : (groupFunctor R A).obj U) : A →ₐ[R] alg U :=
  WithConv.ofConv (show WithConv (A →ₐ[R] alg U) from g)

section W

variable (M : Type u) [AddCommGroup M] [Module R M]

/-- Base change `B ⊗ M → B' ⊗ M` along an algebra homomorphism. -/
noncomputable def baseMap {R : Type u} [CommRing R] (M : Type u) [AddCommGroup M] [Module R M]
    {B B' : Type u} [CommRing B] [Algebra R B] [CommRing B'] [Algebra R B']
    (φ : B →ₐ[R] B') : B ⊗[R] M →ₗ[R] B' ⊗[R] M := φ.toLinearMap.rTensor M

variable {R M}

@[simp]
lemma baseMap_tmul {B B' : Type u} [CommRing B] [Algebra R B] [CommRing B'] [Algebra R B']
    (φ : B →ₐ[R] B') (b : B) (m : M) : baseMap M φ (b ⊗ₜ m) = φ b ⊗ₜ m := rfl

lemma baseMap_smul {B B' : Type u} [CommRing B] [Algebra R B] [CommRing B'] [Algebra R B']
    (φ : B →ₐ[R] B') (b : B) (x : B ⊗[R] M) :
    baseMap M φ (b • x) = φ b • baseMap M φ x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | tmul c m => rw [smul_tmul', baseMap_tmul, baseMap_tmul, smul_tmul', smul_eq_mul, smul_eq_mul,
      map_mul]

variable (R M)

/-- The module functor `B ↦ B ⊗ M` (SGA 3 I 4.6.1, on affine schemes over `Spec R`). -/
noncomputable def W : PresheafOfModules.{u} (ringFunctor R) where
  obj U := ModuleCat.of (alg U) (alg U ⊗[R] M)
  map {U V} f := ModuleCat.ofHom (X := ModuleCat.of (alg U) (alg U ⊗[R] M))
    (Y := (ModuleCat.restrictScalars ((ringFunctor R).map f).hom).obj
      (ModuleCat.of (alg V) (alg V ⊗[R] M)))
    { toFun := baseMap M (algHom f)
      map_add' := map_add _
      map_smul' b x := baseMap_smul (algHom f) b x }
  map_id U := by
    ext x
    exact congr($(LinearMap.rTensor_id M (alg U)) x)
  map_comp f g := by
    ext x
    exact congr($(LinearMap.rTensor_comp M (algHom g).toLinearMap (algHom f).toLinearMap) x)

variable {R M}

lemma W_restrict {U V : (AffOver R)ᵒᵖ} (f : U ⟶ V) (x : alg U ⊗[R] M) :
    (W R M).restrictₛₗ f x = baseMap M (algHom f) x := rfl

variable {N : Type u} [AddCommGroup N] [Module R N]

/-- The morphism `W R M ⟶ W R N` defined by a linear map. -/
noncomputable def wMap (φ : M →ₗ[R] N) : W R M ⟶ W R N where
  app U := ModuleCat.ofHom (X := ModuleCat.of (alg U) (alg U ⊗[R] M))
    (Y := ModuleCat.of (alg U) (alg U ⊗[R] N)) (φ.baseChange (alg U))
  naturality {U V} f := by
    ext x
    change φ.baseChange (alg V) (baseMap M (algHom f) x) =
      baseMap N (algHom f) (φ.baseChange (alg U) x)
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b m => simp

lemma wMap_app (φ : M →ₗ[R] N) (U : (AffOver R)ᵒᵖ) (x : alg U ⊗[R] M) :
    ((wMap φ).app U).hom x = φ.baseChange (alg U) x := rfl

/-- The functor `W` is fully faithful (SGA 3 I 4.6.2 (ii), on affine schemes over `Spec R`). -/
noncomputable def wHomEquiv : (M →ₗ[R] N) ≃ (W R M ⟶ W R N) where
  toFun := wMap
  invFun ψ := (TensorProduct.lid R N).toLinearMap ∘ₗ
    ((ψ.app (spec R R)).hom.restrictScalars R : R ⊗[R] M →ₗ[R] R ⊗[R] N) ∘ₗ
      (TensorProduct.lid R M).symm.toLinearMap
  left_inv φ := by
    ext m
    change TensorProduct.lid R N (φ.baseChange R ((TensorProduct.lid R M).symm m)) = φ m
    simp
  right_inv ψ := by
    ext U x
    let u (U : (AffOver R)ᵒᵖ) : alg U ⊗[R] M →ₗ[alg U] alg U ⊗[R] N := (ψ.app U).hom
    change LinearMap.baseChange (alg U) _ x = u U x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b m =>
      have hn : u U (baseMap M (Algebra.ofId R (alg U)) ((1 : R) ⊗ₜ m)) =
          baseMap N (Algebra.ofId R (alg U)) (u (spec R R) ((1 : R) ⊗ₜ m)) :=
        PresheafOfModules.naturality_apply ψ (specMap (Algebra.ofId R (alg U)))
          ((1 : R) ⊗ₜ m : R ⊗[R] M)
      rw [baseMap_tmul, map_one] at hn
      have hb : (b ⊗ₜ[R] m : alg U ⊗[R] M) = b • ((1 : alg U) ⊗ₜ m) := by
        rw [smul_tmul', smul_eq_mul, mul_one]
      rw [hb, map_smul, map_smul, hn, LinearMap.baseChange_tmul]
      congr 1
      change (1 : alg U) ⊗ₜ[R]
        (TensorProduct.lid R N (u (spec R R) ((TensorProduct.lid R M).symm m))) = _
      rw [TensorProduct.lid_symm_apply]
      generalize u (spec R R) ((1 : R) ⊗ₜ m) = y
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
      | tmul r n =>
        rw [baseMap_tmul, TensorProduct.lid_tmul, tmul_smul, smul_tmul', Algebra.smul_def, mul_one]
        rfl

end W

end AffOver

namespace AffOver

variable {R A M : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A] [AddCommGroup M] [Module R M]
  (μ : M →ₗ[R] M ⊗[R] A)

section Orbit

variable {B : Type u} [CommRing B] [Algebra R B]

/-- The map `m ↦ g m`, from `M` to `B ⊗ M`, for a point `g` of `Spec A` with values in `B`: if
`μ(m) = ∑ mᵢ ⊗ aᵢ`, then `g m = ∑ g(aᵢ) ⊗ mᵢ`. -/
noncomputable def orbit (g : A →ₐ[R] B) : M →ₗ[R] B ⊗[R] M :=
  (TensorProduct.comm R M B).toLinearMap ∘ₗ g.toLinearMap.lTensor M ∘ₗ μ

lemma orbit_apply (g : A →ₐ[R] B) (m : M) :
    orbit μ g m = TensorProduct.comm R M B (g.toLinearMap.lTensor M (μ m)) := rfl

/-- The action of a point `g` of `Spec A` with values in `B` on `B ⊗ M`. -/
noncomputable def pointAct (g : A →ₐ[R] B) : B ⊗[R] M →ₗ[B] B ⊗[R] M :=
  (orbit μ g).liftBaseChange B

@[simp]
lemma pointAct_tmul (g : A →ₐ[R] B) (b : B) (m : M) :
    pointAct μ g (b ⊗ₜ m) = b • orbit μ g m :=
  LinearMap.liftBaseChange_tmul B (orbit μ g) b m

lemma pointAct_orbit_eq (g h : A →ₐ[R] B) (m : M) :
    pointAct μ g (orbit μ h m) = TensorProduct.comm R M B
      ((Algebra.TensorProduct.lift g h fun _ _ ↦ Commute.all _ _).toLinearMap.lTensor M
        (TensorProduct.assoc R M A A (μ.rTensor A (μ m)))) := by
  rw [orbit_apply]
  generalize μ m = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x a =>
    rw [LinearMap.lTensor_tmul, TensorProduct.comm_tmul, pointAct_tmul, LinearMap.rTensor_tmul,
      orbit_apply]
    generalize μ x = w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, smul_add, add_tmul, hx, hy]
    | tmul y b =>
      simp only [LinearMap.lTensor_tmul, TensorProduct.comm_tmul, TensorProduct.assoc_tmul,
        smul_tmul', smul_eq_mul, AlgHom.toLinearMap_apply, Algebra.TensorProduct.lift_tmul]
      rw [_root_.mul_comm]

lemma orbit_mul_eq (g h : WithConv (A →ₐ[R] B)) (m : M) :
    orbit μ (g * h).ofConv m = TensorProduct.comm R M B
      ((Algebra.TensorProduct.lift g.ofConv h.ofConv
        fun _ _ ↦ Commute.all _ _).toLinearMap.lTensor M ((Coalgebra.comul (R := R) (A := A)).lTensor M (μ m))) := by
  rw [orbit_apply]
  generalize μ m = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x a =>
    simp only [LinearMap.lTensor_tmul, TensorProduct.comm_tmul]
    congr 1
    exact AlgHom.convMul_apply g h a

lemma orbit_one_eq (m : M) : orbit μ (1 : WithConv (A →ₐ[R] B)).ofConv m =
    1 ⊗ₜ TensorProduct.rid R M ((Coalgebra.counit (R := R) (A := A)).lTensor M (μ m)) := by
  rw [orbit_apply]
  generalize μ m = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
  | tmul x a =>
    rw [LinearMap.lTensor_tmul, TensorProduct.comm_tmul, LinearMap.lTensor_tmul,
      TensorProduct.rid_tmul, tmul_smul, smul_tmul', Algebra.smul_def, _root_.mul_one]
    rfl

lemma baseMap_orbit {B' : Type u} [CommRing B'] [Algebra R B'] (φ : B →ₐ[R] B') (g : A →ₐ[R] B)
    (m : M) : baseMap M φ (orbit μ g m) = orbit μ (φ.comp g) m := by
  rw [orbit_apply, orbit_apply]
  generalize μ m = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x a => simp

lemma baseMap_pointAct {B' : Type u} [CommRing B'] [Algebra R B'] (φ : B →ₐ[R] B')
    (g : A →ₐ[R] B) (x : B ⊗[R] M) :
    baseMap M φ (pointAct μ g x) = pointAct μ (φ.comp g) (baseMap M φ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b m => rw [pointAct_tmul, baseMap_smul, baseMap_orbit, baseMap_tmul, pointAct_tmul]

end Orbit

end AffOver

namespace Comodule

lemma ext_coact {R A M : Type*} [CommRing R] [AddCommGroup A] [Module R A] [Coalgebra R A]
    [AddCommGroup M] [Module R M] {c c' : Comodule R A M} (h : c.coact = c'.coact) : c = c' := by
  cases c
  cases c'
  congr

open AffOver

variable {R A M : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A] [AddCommGroup M] [Module R M]
  (c : Comodule R A M) {B : Type u} [CommRing B] [Algebra R B]

lemma pointAct_one : pointAct c.coact (1 : WithConv (A →ₐ[R] B)).ofConv = LinearMap.id := by
  refine TensorProduct.AlgebraTensorModule.ext fun b m ↦ ?_
  rw [pointAct_tmul, orbit_one_eq, c.rid_lTensor_coact, smul_tmul', smul_eq_mul, _root_.mul_one]
  rfl

lemma pointAct_mul (g h : WithConv (A →ₐ[R] B)) : pointAct c.coact (g * h).ofConv =
    pointAct c.coact g.ofConv ∘ₗ pointAct c.coact h.ofConv := by
  refine TensorProduct.AlgebraTensorModule.ext fun b m ↦ ?_
  rw [LinearMap.comp_apply, pointAct_tmul, pointAct_tmul, map_smul, pointAct_orbit_eq,
    orbit_mul_eq, c.assoc_rTensor_coact]

/-- The module over the group functor of `Spec A` defined by a comodule (SGA 3 I 4.7.2). -/
noncomputable def toGModule : GModule.{u} (ringFunctor R) (groupFunctor R A) where
  module := W R M
  act _ :=
    { toFun g := pointAct c.coact (pointHom g)
      map_one' := c.pointAct_one
      map_mul' g h := c.pointAct_mul g h }
  restrict_act f g x := baseMap_pointAct c.coact (algHom f) (pointHom g) x

lemma toGModule_smul {U : (AffOver R)ᵒᵖ} (g : (groupFunctor R A).obj U)
    (x : c.toGModule.module.obj U) : g • x = pointAct c.coact (pointHom g) x := rfl

end Comodule

namespace AffOver

variable {R A M : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A] [AddCommGroup M] [Module R M]

variable (R A M) in
/-- The actions of the group functor of `Spec A` on the module functor `W M`. -/
structure WAction where
  /-- The action of the points with values in an algebra. -/
  act (U : (AffOver R)ᵒᵖ) :
    (groupFunctor R A).obj U →* Module.End (alg U) (alg U ⊗[R] M)
  baseMap_act {U V : (AffOver R)ᵒᵖ} (f : U ⟶ V) (g : (groupFunctor R A).obj U)
    (x : alg U ⊗[R] M) : baseMap M (algHom f) (act U g x) =
      act V (((groupFunctor R A).map f).hom g) (baseMap M (algHom f) x)

namespace WAction

variable (s : WAction R A M)

/-- The `G`-`O`-module with underlying module `W M` defined by an action. -/
noncomputable def toGModule : GModule.{u} (ringFunctor R) (groupFunctor R A) where
  module := W R M
  act := s.act
  restrict_act f g x := s.baseMap_act f g x

/-- The universal point of `Spec A`. -/
def univ : (groupFunctor R A).obj (spec R A) := WithConv.toConv (AlgHom.id R A)

/-- The linear map `M → M ⊗ A` defined by an action. -/
noncomputable def coact : M →ₗ[R] M ⊗[R] A :=
  (TensorProduct.comm R A M).toLinearMap ∘ₗ
    ((s.act (spec R A) univ).restrictScalars R : A ⊗[R] M →ₗ[R] A ⊗[R] M) ∘ₗ
      (TensorProduct.mk R A M 1)

lemma comm_coact (m : M) : TensorProduct.comm R M A (s.coact m) =
    s.act (spec R A) univ ((1 : A) ⊗ₜ m) :=
  (TensorProduct.comm R A M).symm_apply_apply _

/-- The action of any point is determined by the action of the universal point. -/
lemma act_eq (U : (AffOver R)ᵒᵖ) (g : (groupFunctor R A).obj U) :
    s.act U g = pointAct s.coact (pointHom g) := by
  refine TensorProduct.AlgebraTensorModule.ext fun b m ↦ ?_
  have hb : (b ⊗ₜ[R] m : alg U ⊗[R] M) = b • ((1 : alg U) ⊗ₜ m) := by
    rw [smul_tmul', smul_eq_mul, mul_one]
  rw [pointAct_tmul, hb, map_smul]
  congr 1
  have h := s.baseMap_act (specMap (pointHom g)) univ ((1 : A) ⊗ₜ m)
  have h' : s.act U g ((1 : alg U) ⊗ₜ m) = baseMap M (pointHom g)
      (s.act (spec R A) univ ((1 : A) ⊗ₜ m)) := by
    refine Eq.trans ?_ h.symm
    rw [show baseMap M (algHom (specMap (pointHom g))) ((1 : A) ⊗ₜ[R] m) = (1 : alg U) ⊗ₜ m from
      congrArg (· ⊗ₜ[R] m) (map_one (pointHom g))]
    rfl
  rw [h', ← comm_coact, orbit_apply]
  generalize s.coact m = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x a => simp

/-- The comodule structure on `M` defined by an action of the group functor on `W M`. -/
noncomputable def comodule : Comodule R A M where
  coact := s.coact
  coassoc := by
    refine LinearMap.ext fun m ↦ ?_
    let U : (AffOver R)ᵒᵖ := spec R (A ⊗[R] A)
    let g : (groupFunctor R A).obj U :=
      WithConv.toConv (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] A)
    let h : (groupFunctor R A).obj U :=
      WithConv.toConv (Algebra.TensorProduct.includeRight : A →ₐ[R] A ⊗[R] A)
    have e := congr($(map_mul (s.act U) g h) ((1 : A ⊗[R] A) ⊗ₜ m))
    rw [s.act_eq, Module.End.mul_apply, s.act_eq, s.act_eq, pointAct_tmul, pointAct_tmul, one_smul,
      one_smul, pointAct_orbit_eq] at e
    have e₂ := orbit_mul_eq s.coact (WithConv.toConv
      (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] A))
      (WithConv.toConv (Algebra.TensorProduct.includeRight : A →ₐ[R] A ⊗[R] A)) m
    have e₃ := (TensorProduct.comm R M (A ⊗[R] A)).injective (e₂.symm.trans e)
    have hL : (Algebra.TensorProduct.lift (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] A)
        (Algebra.TensorProduct.includeRight : A →ₐ[R] A ⊗[R] A)
          fun _ _ ↦ Commute.all _ _).toLinearMap = LinearMap.id := by
      refine TensorProduct.ext' fun a b ↦ ?_
      simp
    have key (z : M ⊗[R] (A ⊗[R] A)) : (Algebra.TensorProduct.lift
        (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] A)
        (Algebra.TensorProduct.includeRight : A →ₐ[R] A ⊗[R] A)
          fun _ _ ↦ Commute.all _ _).toLinearMap.lTensor M z = z := by
      rw [hL, LinearMap.lTensor_id, LinearMap.id_apply]
    exact ((key _).symm.trans e₃.symm).trans (key _)
  counit := by
    refine LinearMap.ext fun m ↦ ?_
    have e := congr($(map_one (s.act (spec R R))) ((1 : R) ⊗ₜ m))
    rw [s.act_eq, pointAct_tmul, one_smul] at e
    have e₂ := (orbit_one_eq s.coact m).symm.trans e
    have e₃ := congrArg (TensorProduct.lid R M) e₂
    refine Eq.trans (Eq.symm ?_) (e₃.trans ?_)
    · rw [TensorProduct.lid_tmul, one_smul]
      rfl
    · change TensorProduct.lid R M ((1 : R) ⊗ₜ m) = m
      rw [TensorProduct.lid_tmul, one_smul]

lemma ext {s s' : WAction R A M} (h : s.coact = s'.coact) : s = s' := by
  have h' : s.act = s'.act := by
    funext U
    ext g : 1
    rw [s.act_eq, s'.act_eq, h]
  cases s
  cases s'
  congr

end WAction

/-- A comodule structure on `M` over the Hopf algebra `A` is the same thing as an action of the
group functor of `Spec A` on the module functor `W M` (SGA 3 I 4.7.2). -/
noncomputable def comoduleEquiv : Comodule R A M ≃ WAction R A M where
  toFun c :=
    { act := c.toGModule.act
      baseMap_act f g x := c.toGModule.restrict_act f g x }
  invFun s := s.comodule
  left_inv c := by
    have h : WAction.coact
        { act := c.toGModule.act
          baseMap_act := fun f g x ↦ c.toGModule.restrict_act f g x } = c.coact := by
      refine LinearMap.ext fun m ↦ (TensorProduct.comm R M A).injective ?_
      rw [WAction.comm_coact]
      change pointAct c.coact (AlgHom.id R A) ((1 : A) ⊗ₜ m) = _
      rw [pointAct_tmul, one_smul, orbit_apply]
      congr 1
      exact congr($(LinearMap.lTensor_id M A) _)
    exact Comodule.ext_coact h
  right_inv s := by
    refine WAction.ext ?_
    refine LinearMap.ext fun m ↦ (TensorProduct.comm R M A).injective ?_
    rw [WAction.comm_coact]
    change pointAct s.coact (AlgHom.id R A) ((1 : A) ⊗ₜ m) = _
    rw [pointAct_tmul, one_smul, orbit_apply]
    congr 1
    exact congr($(LinearMap.lTensor_id M A) _)

/-- A linear map between comodules is a morphism of comodules iff it commutes with the action of the
group functor (SGA 3 I 4.7.2). -/
lemma comodule_hom_iff {N : Type u} [AddCommGroup N] [Module R N] (c : Comodule R A M)
    (c' : Comodule R A N) (f : M →ₗ[R] N) :
    (∀ m, c'.coact (f m) = f.rTensor A (c.coact m)) ↔
      ∀ (U : (AffOver R)ᵒᵖ) (g : (groupFunctor R A).obj U) (x : c.toGModule.module.obj U),
        ((wMap f).app U).hom (g • x) =
          (g • (show c'.toGModule.module.obj U from ((wMap f).app U).hom x)) := by
  have key {B : Type u} [CommRing B] [Algebra R B] (g : A →ₐ[R] B) (m : M) :
      f.baseChange B (orbit c.coact g m) = TensorProduct.comm R N B
        (g.toLinearMap.lTensor N (f.rTensor A (c.coact m))) := by
    rw [orbit_apply]
    generalize c.coact m = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x a => simp
  refine ⟨fun h U g x ↦ ?_, fun h m ↦ ?_⟩
  · change f.baseChange (alg U) (pointAct c.coact (pointHom g) x) =
      pointAct c'.coact (pointHom g) (f.baseChange (alg U) x)
    have hlin : f.baseChange (alg U) ∘ₗ pointAct c.coact (pointHom g) =
        pointAct c'.coact (pointHom g) ∘ₗ f.baseChange (alg U) := by
      refine TensorProduct.AlgebraTensorModule.ext fun b m ↦ ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, pointAct_tmul, LinearMap.baseChange_tmul,
        pointAct_tmul, map_smul, key, ← h, orbit_apply]
    exact congr($hlin x)
  · have e : f.baseChange A (pointAct c.coact (AlgHom.id R A) ((1 : A) ⊗ₜ m)) =
        pointAct c'.coact (AlgHom.id R A) (f.baseChange A ((1 : A) ⊗ₜ m)) :=
      h (spec R A) WAction.univ ((1 : A) ⊗ₜ m : A ⊗[R] M)
    rw [pointAct_tmul, one_smul, key, LinearMap.baseChange_tmul, pointAct_tmul, one_smul,
      orbit_apply] at e
    have e' := (TensorProduct.comm R N A).injective e
    have hid (z : N ⊗[R] A) : (AlgHom.id R A).toLinearMap.lTensor N z = z :=
      congr($(LinearMap.lTensor_id N A) z)
    rw [hid, hid] at e'
    exact e'.symm

/-- Morphisms of comodules are the same as morphisms of `G`-`O`-modules between the modules `W M`
(SGA 3 I 4.7.2). -/
noncomputable def comoduleHomEquiv {N : Type u} [AddCommGroup N] [Module R N]
    (c : Comodule R A M) (c' : Comodule R A N) :
    {f : M →ₗ[R] N // ∀ m, c'.coact (f m) = f.rTensor A (c.coact m)} ≃
      (c.toGModule ⟶ c'.toGModule) where
  toFun f := ⟨wMap f.1, (comodule_hom_iff c c' f.1).mp f.2⟩
  invFun φ := ⟨wHomEquiv.symm φ.hom, (comodule_hom_iff c c' _).mpr fun U g x ↦ by
    have h : wMap (wHomEquiv.symm φ.hom) = φ.hom := wHomEquiv.apply_symm_apply φ.hom
    rw [h]
    exact φ.app_smul U g x⟩
  left_inv f := Subtype.ext (wHomEquiv.symm_apply_apply f.1)
  right_inv φ := GModule.hom_ext (wHomEquiv.apply_symm_apply φ.hom)

end AffOver
