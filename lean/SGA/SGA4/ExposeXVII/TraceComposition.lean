/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXVII.CanonicalWeight
import SGA.SGA4.ExposeXVII.TraceQuasiFinite
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.WeightedTrace.WeightedTraceComposition

/-!
# SGA 4, Exposé XVII, 6.2: the trace of a composite

Condition (Var 3) of XVII.6.2.3 and 6.2.5: the trace of `g ∘ f` is the trace of `f` followed by the
trace of `g`. For weighted morphisms the composite has the product of the weights. For flat morphisms
the canonical weights multiply (`flatQuasiFiniteWeight_comp`). The differences with SGA are those of
`TraceQuasiFinite`.
-/

universe u v

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale

namespace SGA.SGA4.ExposeXVII

section Weighted

variable (B : BigEtaleSite.{u}) {X Y : B.Scheme} (f : X ⟶ Y)
  [LocallyOfFiniteType (B.inclusion.map f)] [LocallyQuasiFinite (B.inclusion.map f)]

/-- XVII.6.2.5, (Var 3): the trace of a composite `g ∘ f`, with the product weights, is the trace of
`f` followed by the trace of `g`. -/
theorem weightedTrace_comp_eq {Z : B.Scheme} (g : Y ⟶ Z) [LocallyOfFiniteType (B.inclusion.map g)]
    [LocallyQuasiFinite (B.inclusion.map g)] {wf : X.obj → ℤ} {wg : Y.obj → ℤ}
    (hf : IsWeighting (B.inclusion.map f) wf) (hg : IsWeighting (B.inclusion.map g) wg)
    (F : Sheaf (SmallEtale.topology B Z.obj Z.property) AddCommGrpCat.{max (u + 1) v}) :
    weightedTrace.{u, v} B (f ≫ g) (isWeighting_comp B f g hf hg) F =
      (fShriekFunctor.{u, v} B (f ≫ g)).map ((compPullbackIso B f g).inv.app F) ≫
        (fShriekCompIso B f g).hom.app
          ((abPullback.{u, v} B f).obj ((abPullback.{u, v} B g).obj F)) ≫
        (fShriekFunctor.{u, v} B g).map
          (weightedTrace.{u, v} B f hf ((abPullback.{u, v} B g).obj F)) ≫
        weightedTrace.{u, v} B g hg F :=
  weightedTrace_comp B f g hf hg F

end Weighted

section Flat

variable (B : BigEtaleSite.{u}) {X Y : B.Scheme} (f : X ⟶ Y) [Flat (B.inclusion.map f)]
  [LocallyOfFinitePresentation (B.inclusion.map f)] [LocallyQuasiFinite (B.inclusion.map f)]

/-- XVII.6.2.3, (Var 3): the trace of a composite is the composite of the traces. -/
theorem flatTrace_comp {Z : B.Scheme} (g : Y ⟶ Z) [Flat (B.inclusion.map g)]
    [LocallyOfFinitePresentation (B.inclusion.map g)] [LocallyQuasiFinite (B.inclusion.map g)]
    [Flat (B.inclusion.map (f ≫ g))] [LocallyOfFinitePresentation (B.inclusion.map (f ≫ g))]
    [LocallyQuasiFinite (B.inclusion.map (f ≫ g))]
    (F : Sheaf (SmallEtale.topology B Z.obj Z.property) AddCommGrpCat.{max (u + 1) v}) :
    flatTrace.{u, v} B (f ≫ g) F =
      (fShriekFunctor.{u, v} B (f ≫ g)).map ((compPullbackIso B f g).inv.app F) ≫
        (fShriekCompIso B f g).hom.app
          ((abPullback.{u, v} B f).obj ((abPullback.{u, v} B g).obj F)) ≫
        (fShriekFunctor.{u, v} B g).map
          (flatTrace.{u, v} B f ((abPullback.{u, v} B g).obj F)) ≫
        flatTrace.{u, v} B g F := by
  refine Eq.trans ?_ (weightedTrace_comp B f g
    (flatQuasiFiniteWeight_isWeighting (B.inclusion.map f))
    (flatQuasiFiniteWeight_isWeighting (B.inclusion.map g)) F)
  refine eq_weightedTrace B (f ≫ g) _ F ?_
  have hw : flatQuasiFiniteWeight (B.inclusion.map (f ≫ g)) = fun x =>
      flatQuasiFiniteWeight (B.inclusion.map f) x *
        flatQuasiFiniteWeight (B.inclusion.map g) (B.inclusion.map f x) := by
    funext x
    rw [Functor.map_comp]
    exact flatQuasiFiniteWeight_comp _ _ x
  rw [← hw]
  exact flatTrace_hasWeightedTraceStalks B (f ≫ g) F

end Flat

end SGA.SGA4.ExposeXVII
