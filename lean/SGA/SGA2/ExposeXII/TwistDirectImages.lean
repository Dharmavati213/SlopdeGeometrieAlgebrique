/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.LeftExactHomologyEdge
import SGA.SGA2.ExposeI.RightDerivedPrecomposition
import SGA.SGA2.ExposeI.RightDerivedPostcomposition
import SGA.SGA2.ExposeXII.RelativeVanishingNoetherian
import StacksFrontier.Algebra.Homology.RightDerivedDelta

/-!
# Direct images and twists

Let `j : U ⟶ X` be a morphism of schemes and `L` an invertible module on `X`. Write `F(m)` for `F ⊗ (j^*L)^m` on `U`,
and `G(m)` for `G ⊗ L^m` on `X`.

* `isAcyclicClassFor_rightDerived`: the objects with `RⁱG = 0` for `i > 0` satisfy the conditions of `IsAcyclicClassFor`.
* `pushforwardTwistIso`: `j_*(F(m)) ≅ (j_*F)(m)`.
* `rightDerivedPushforwardTwistIso`: `Rⁿj_*(F(m)) ≅ (Rⁿj_*F)(m)`.
-/

noncomputable section

universe u v₁ v₂ u₁ u₂

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA2.ExposeXII

open Stacks.Divisors (twistPow)
open Stacks.Algebraization (tensorPowScheme)

section Acyclic

variable {B : Type u₁} [Category.{v₁} B] [Abelian B] [EnoughInjectives B] {C : Type u₂} [Category.{v₂} C] [Abelian C]

/-- The objects `M` with `RⁱG(M) = 0` for all `i > 0`. -/
def isRightAcyclic (G : B ⥤ C) [G.Additive] : ObjectProperty B := fun M ↦
  ∀ i : ℕ, 0 < i → IsZero ((G.rightDerived i).obj M)

instance isClosedUnderIsomorphisms_isRightAcyclic (G : B ⥤ C) [G.Additive] :
    (isRightAcyclic G).IsClosedUnderIsomorphisms where
  of_iso e h i hi := (h i hi).of_iso ((G.rightDerived i).mapIso e.symm)

/-- The acyclic objects of a left exact functor satisfy the conditions of `IsAcyclicClassFor`. -/
theorem isAcyclicClassFor_rightDerived (G : B ⥤ C) [G.Additive] [PreservesFiniteLimits G] :
    IsAcyclicClassFor (isRightAcyclic G) G where
  zero M hM i _ := by
    have : (G.rightDerived i).Additive := Functor.additive_rightDerived G i
    exact (G.rightDerived i).map_isZero hM
  extension S hS h₁ h₃ i hi :=
    Stacks.Cohomology.RightDerivedDelta.isZero_rightDerived_X₂ hS G i (h₁ i hi) (h₃ i hi)
  quotient S hS h₁ h₂ i hi :=
    Stacks.Cohomology.RightDerivedDelta.isZero_rightDerived_X₃ hS G i (h₂ i hi) (h₁ (i + 1) (Nat.succ_pos i))
  epi S hS h₁ := by
    obtain ⟨δ, -, hex⟩ := Stacks.Cohomology.RightDerivedDelta.exists_delta_exact_composableArrows₅ hS G
    have h3 := (hex 0).exact 1
    have hδ : δ 0 = 0 := (h₁ 1 one_pos).eq_of_tgt _ _
    have hepi : Epi ((G.rightDerived 0).map S.g) := by
      refine (ShortComplex.exact_iff_epi _ ?_).1 h3
      exact hδ
    have hn : G.map S.g = G.rightDerivedZeroIsoSelf.inv.app S.X₂ ≫ (G.rightDerived 0).map S.g ≫
        G.rightDerivedZeroIsoSelf.hom.app S.X₃ := by
      rw [G.rightDerivedZeroIsoSelf.hom.naturality S.g, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
    rw [hn]
    infer_instance

end Acyclic

section Twist

variable {U X : Scheme.{u}} (j : U ⟶ X) (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (m : ℤ)

instance isEquivalence_twistPowFunctor : (twistPowFunctor L m).IsEquivalence :=
  have := Stacks.Algebraization.isInvertibleModule_tensorPowScheme X L m
  Stacks.AmpleCohomologicalCriterion.isEquivalence_tensorRight X (tensorPowScheme X L m)

/-- The invertible module `j^*L`. -/
abbrev pullbackInvertible : U.Modules := (Scheme.Modules.pullback j).obj L

instance isInvertibleModule_pullbackInvertible : Stacks.Ample.IsInvertibleModule U (pullbackInvertible j L) :=
  Stacks.InvertiblePullback.isInvertibleModule_pullback j L

/-- An isomorphism of two functors of two variables, with the second variable fixed. -/
def sectionNatIso {C C' : Type*} [Category* C] [Category* C'] (T : C ⥤ C ⥤ C) (T' : C' ⥤ C' ⥤ C') (P : C ⥤ C')
    (e : Functor.uncurry.obj T ⋙ P ≅ Functor.prod P P ⋙ Functor.uncurry.obj T') (d : C) :
    T.flip.obj d ⋙ P ≅ P ⋙ T'.flip.obj (P.obj d) :=
  NatIso.ofComponents (fun c ↦ e.app (c, d)) fun {c c'} φ ↦ by
    have h := e.hom.naturality ((φ, 𝟙 d) : (c, d) ⟶ (c', d))
    simpa using h

/-- `j^*(G(m)) ≅ (j^*G)(m)`, as functors. -/
def pullbackTwistNatIso :
    twistPowFunctor L m ⋙ Scheme.Modules.pullback j ≅
      Scheme.Modules.pullback j ⋙ twistPowFunctor (pullbackInvertible j L) m :=
  sectionNatIso (Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf)
      (Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} U.sheaf) (Scheme.Modules.pullback j)
      (Stacks.PullbackTensorIso.pullbackTensorIso j.toLRSHom.toShHom) (tensorPowScheme X L m) ≪≫
    Functor.isoWhiskerLeft (Scheme.Modules.pullback j)
      ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} U.sheaf).flip.mapIso
        (Stacks.Algebraization.pullbackTensorPowSchemeIso j L m))

/-- `j_*(F(m)) ≅ (j_*F)(m)`, as functors. -/
def pushforwardTwistIso :
    twistPowFunctor (pullbackInvertible j L) m ⋙ Scheme.Modules.pushforward j ≅
      Scheme.Modules.pushforward j ⋙ twistPowFunctor L m :=
  let EU := (twistPowFunctor (pullbackInvertible j L) m).asEquivalence
  let EX := (twistPowFunctor L m).asEquivalence
  let adj₁ := (Scheme.Modules.pullbackPushforwardAdjunction j).comp EU.toAdjunction
  let adj₂ := EX.toAdjunction.comp (Scheme.Modules.pullbackPushforwardAdjunction j)
  let β : EU.inverse ⋙ Scheme.Modules.pushforward j ≅ Scheme.Modules.pushforward j ⋙ EX.inverse :=
    (conjugateIsoEquiv adj₁ adj₂) (pullbackTwistNatIso j L m)
  (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ EX.counitIso.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft EU.functor β.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight EU.unitIso.symm _ ≪≫ Functor.leftUnitor _) EX.functor

/-- `Rⁿj_*(F(m)) ≅ (Rⁿj_*F)(m)`. -/
def rightDerivedPushforwardTwistIso (n : ℕ) :
    twistPowFunctor (pullbackInvertible j L) m ⋙ (Scheme.Modules.pushforward j).rightDerived n ≅
      (Scheme.Modules.pushforward j).rightDerived n ⋙ twistPowFunctor L m :=
  have : (twistPowFunctor (pullbackInvertible j L) m).PreservesHomology := Functor.preservesHomologyOfExact _
  have : (twistPowFunctor L m).PreservesHomology := Functor.preservesHomologyOfExact _
  (ExposeI.rightDerivedPrecomposeIso (twistPowFunctor (pullbackInvertible j L) m) (Scheme.Modules.pushforward j) n).symm ≪≫
    ExposeI.rightDerivedFunctorIso (pushforwardTwistIso j L m) n ≪≫
      ExposeI.rightDerivedPostcomposeIso (Scheme.Modules.pushforward j) (twistPowFunctor L m) n

end Twist

end SGA.SGA2.ExposeXII
