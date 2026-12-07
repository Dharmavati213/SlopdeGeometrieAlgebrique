/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeIV.FiniteModuleFunctorEquivalence

/-!
# SGA 2, IV.1: the inverse functor is `T ↦ T(A)`

Let `A` be a noetherian ring. After IV.1.1, SGA says that the functors `H ↦ Hom(-, H)` and `T ↦ T(A)` are inverse equivalences between
the `A`-modules and the left exact contravariant functors on the modules of finite type.

* `inverseEvaluationIso`: the inverse of `H ↦ Hom(-, H)` is `T ↦ T(A)`, naturally in `T`, as abelian groups;
* `inverseEvaluationModuleIso`: for each `T`, this is an isomorphism of `A`-modules, if `T(A)` has the action that `T` gives.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite

namespace SGA.SGA2.ExposeIV

set_option backward.isDefEq.respectTransparency false

variable (A : Type u) [CommRing A]

/-- The functor `T ↦ T(A)`, with values in abelian groups. -/
def evaluationAtRing : LeftExactFiniteModuleFunctor A ⥤ AddCommGrpCat.{u} :=
  (leftExactFiniteModuleFunctorProperty (R := A)).ι ⋙
    (evaluation _ _).obj (op (FGModuleCat.of A A))

/-- `Hom(A, H) = H`. -/
def homRingAddEquiv (H : ModuleCat.{u} A) : (ModuleCat.of A A ⟶ H) ≃+ H where
  toFun φ := φ (1 : A)
  invFun h := ModuleCat.ofHom (LinearMap.toSpanSingleton A H h)
  left_inv φ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change a • φ (1 : A) = φ a
    rw [← map_smul, smul_eq_mul, mul_one]
  right_inv h := one_smul A h
  map_add' _ _ := rfl

/-- `Hom(A, H) = H`, naturally in `H`. -/
def homRingIso :
    moduleToLeftExactFiniteFunctor (R := A) ⋙ evaluationAtRing A ≅
      forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u} :=
  NatIso.ofComponents (fun H => (homRingAddEquiv A H).toAddCommGrpIso) (fun _ => rfl)

variable [IsNoetherianRing A]

/-- After IV.1.1: the inverse of the equivalence `H ↦ Hom(-, H)` is `T ↦ T(A)`, naturally in `T`. Here both sides are seen as abelian
groups; see `inverseEvaluationModuleIso` for the action of `A`. -/
def inverseEvaluationIso :
    (finiteModuleFunctorEquivalence (R := A)).inverse ⋙ forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u} ≅
      evaluationAtRing A :=
  Functor.isoWhiskerLeft _ (homRingIso A).symm ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (finiteModuleFunctorEquivalence (R := A)).counitIso (evaluationAtRing A) ≪≫
      Functor.leftUnitor _

/-- After IV.1.1: for each `T`, the module that represents `T` is `T(A)`, with the action of `A` that `T` gives. -/
def inverseEvaluationModuleIso (T : LeftExactFiniteModuleFunctor A) :
    haveI : T.obj.Additive := T.property.1
    (finiteModuleFunctorEquivalence (R := A)).inverse.obj T ≅
      (additiveFunctorModuleLift (R := A) T.obj).obj (op (FGModuleCat.of A A)) :=
  haveI : T.obj.Additive := T.property.1
  haveI : PreservesFiniteLimits T.obj := T.property.2
  (moduleToLeftExactFiniteFunctor (R := A)).preimageIso
    ((finiteModuleFunctorEquivalence (R := A)).counitIso.app T ≪≫
      ObjectProperty.isoMk _ (additiveFiniteModuleRepresentationIso T.obj))

end SGA.SGA2.ExposeIV
