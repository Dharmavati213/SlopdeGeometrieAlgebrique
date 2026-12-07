/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.Etale.DerivedUpperShriekAdjunction
import StacksFrontier.AlgebraicGeometry.Etale.FShriekModuleAdjunction
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.WeightedTrace.EtaleTraceIsCounit

/-!
# SGA 4, Exposé XVIII, 3.1.8: `Rf^!` for a quasi-finite morphism

For a quasi-finite morphism `f`, the exact functor `f_!` has a right adjoint `f^!`, and the derived
functor `Rf^!` of `f^!` is right adjoint to `f_!` on derived categories (3.1.8 (i)). For `f` étale,
`f^!` is `f^*`, and the adjunction arrow `f_! f^* F → F` is the trace (3.1.8 (iii)).

Differences with SGA. The small étale site is the one of a big étale site `B`, and `f_!` is the functor
of Stacks for a locally quasi-finite morphism. The ring `Λ` is constant; it need not be torsion. The
complexes may be unbounded. In (iii) the sheaves are abelian. The link between this `f_!` and the
functor `Rf_!` of a compactification, and 3.1.8 (ii), are not here.
-/

universe u v w r

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale

namespace SGA.SGA4.ExposeXVIII

section QuasiFinite

variable (B : BigEtaleSite.{u}) {X Y : B.Scheme} (f : X ⟶ Y)
  [LocallyOfFiniteType (B.inclusion.map f)] [LocallyQuasiFinite (B.inclusion.map f)]

/-- XVIII.3.1.8 (i), first half: `f_!` on abelian sheaves has a right adjoint. -/
theorem isLeftAdjoint_lowerShriek : (fShriekFunctor.{u, v} B f).IsLeftAdjoint :=
  (fShriekAdjunction.{u, v} B f).isLeftAdjoint

variable (Λ : Type r) [Ring Λ] [HasDerivedCategory.{w} (ModuleSheaf.{u, v, r} B X Λ)]
  [HasDerivedCategory.{w} (ModuleSheaf.{u, v, r} B Y Λ)]

/-- XVIII.3.1.8 (i) (Stacks 0F5N): the functor `f_!` on `D(X, Λ)` is left adjoint to the right derived
functor of `f^!`. -/
noncomputable def lowerShriekDerivedAdjunction :
    moduleFShriekDerivedFunctor.{u, v, w, r} B Λ f (fShriekMod.{u, v, r} B Λ f)
        (fShriekModForgetIso.{u, v, r} B Λ f) ⊣ moduleRUpperShriekFunctor.{u, v, w, r} B Λ f :=
  moduleFShriekRUpperShriekAdjunction B Λ f

/-- XVIII.3.1.8 (i): the right adjoint of `lowerShriekDerivedAdjunction` is a right derived functor
of `f^!`. -/
theorem isRightDerivedFunctor_upperShriek :
    (moduleRUpperShriekFunctor.{u, v, w, r} B Λ f).IsRightDerivedFunctor
      (moduleRUpperShriekFunctorUnit.{u, v, w, r} B Λ f)
      (HomotopyCategory.quasiIso (ModuleSheaf.{u, v, r} B Y Λ) (ComplexShape.up ℤ)) :=
  inferInstance

end QuasiFinite

section Etale

variable (B : BigEtaleSite.{u}) (X : Scheme.{u}) (hX : B.Contains X) (U : SmallEtale B X hX)

/-- XVIII.3.1.8 (iii) and XVII.6.2.11, first half: for `j : U → X` étale, the functor `j_!` on abelian
sheaves is left adjoint to `j^*`. -/
noncomputable def etaleLowerShriekAdjunction :
    fShriekFunctor.{u, u + 1} B U.obj.hom ⊣ abPullback.{u, u + 1} B U.obj.hom :=
  etaleFShriekAbPullbackAdjunction B X hX U

/-- XVIII.3.1.8 (iii) and XVII.6.2.11, second half (Stacks 0GL4): a map `j_! j^* F → F` has the stalks
of the trace if and only if it is the adjunction arrow. -/
theorem hasWeightedTraceStalks_iff_eq_adjunction
    (F : Sheaf (SmallEtale.topology B X hX) AddCommGrpCat.{u + 1})
    (τ : (fShriekFunctor.{u, u + 1} B U.obj.hom).obj
      ((abPullback.{u, u + 1} B U.obj.hom).obj F) ⟶ F) :
    HasWeightedTraceStalks.{u, u + 1} B U.obj.hom
        (flatQuasiFiniteWeight (B.inclusion.map U.obj.hom)) F τ ↔
      τ = (etaleLowerShriekAdjunction B X hX U).counit.app F :=
  hasWeightedTraceStalks_iff_eq_counit B X hX U F τ

end Etale

end SGA.SGA4.ExposeXVIII
