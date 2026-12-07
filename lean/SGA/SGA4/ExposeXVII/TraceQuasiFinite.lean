/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.WeightedTrace.EtaleTraceIsCounit
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.WeightedTrace.WeightedTraceBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.WeightedTrace.WeightedTraceProperties
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.WeightedTrace.WeightedTraceExistence
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.Weighting.FlatLengthBaseChange

/-!
# SGA 4, Exposé XVII, 6.2: the trace of a quasi-finite morphism

For a flat quasi-finite morphism `f : X → Y` of finite presentation and an abelian étale sheaf `F` on
`Y` there is a trace `f_! f^* F → F` (6.2.3, `flatTrace`). More generally there is one for each
"weighting" of a quasi-finite morphism (6.2.5). We record that the trace exists, is unique, is
functorial, and is compatible with base change, from the theorems of Stacks about tags 0GKG and 0GKH.
Composition is in `TraceComposition`. For an étale morphism the trace is the adjunction arrow
(6.2.11, in `ExposeXVIII/UpperShriekQuasiFinite`).

Differences with SGA. The small étale site is the one of a big étale site `B` (Stacks), and `f_!` is
the functor of Stacks for a locally quasi-finite morphism; `f` need not be separated. The trace is
pinned down by its stalks: on the stalk of `f_! f^* F` at a geometric point `s`, a direct sum of
copies of `F_s`, it is the sum weighted by the weights. SGA pins it down by (Var 2), (Var 3) and the
condition (Var 4) about finite morphisms of constant rank; (Var 4) is not stated here.
-/

universe u v

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale

namespace SGA.SGA4.ExposeXVII

section Weighted

variable (B : BigEtaleSite.{u}) {X Y : B.Scheme} (f : X ⟶ Y)
  [LocallyOfFiniteType (B.inclusion.map f)] [LocallyQuasiFinite (B.inclusion.map f)]

/-- XVII.6.2.5 (Stacks 0GKG): a weighting `w` of a quasi-finite morphism `f` has, for each abelian
sheaf `F`, exactly one trace `f_! f^* F → F` whose stalks are the sums weighted by `w`. -/
theorem existsUnique_weightedTrace {w : X.obj → ℤ} (hw : IsWeighting (B.inclusion.map f) w)
    (F : Sheaf (SmallEtale.topology B Y.obj Y.property) AddCommGrpCat.{max (u + 1) v}) :
    ∃! τ : (fShriekFunctor.{u, v} B f).obj ((abPullback.{u, v} B f).obj F) ⟶ F,
      HasWeightedTraceStalks.{u, v} B f w F τ :=
  existsUnique_hasWeightedTraceStalks B f hw F

/-- XVII.6.2.5, (Var 1): the trace is functorial in `F`. -/
theorem weightedTrace_naturality {w : X.obj → ℤ} (hw : IsWeighting (B.inclusion.map f) w)
    {F G : Sheaf (SmallEtale.topology B Y.obj Y.property) AddCommGrpCat.{max (u + 1) v}}
    (φ : F ⟶ G) :
    (fShriekFunctor.{u, v} B f).map ((abPullback.{u, v} B f).map φ) ≫ weightedTrace.{u, v} B f hw G =
      weightedTrace.{u, v} B f hw F ≫ φ :=
  hasWeightedTraceStalks_naturality B f w φ (weightedTrace_hasWeightedTraceStalks B f hw F)
    (weightedTrace_hasWeightedTraceStalks B f hw G)

end Weighted

section Flat

variable (B : BigEtaleSite.{u}) {X Y : B.Scheme} (f : X ⟶ Y) [Flat (B.inclusion.map f)]
  [LocallyOfFinitePresentation (B.inclusion.map f)] [LocallyQuasiFinite (B.inclusion.map f)]

/-- XVII.6.2.3: the trace `f_! f^* F → F` of a flat quasi-finite morphism. -/
noncomputable def flatTrace
    (F : Sheaf (SmallEtale.topology B Y.obj Y.property) AddCommGrpCat.{max (u + 1) v}) :
    (fShriekFunctor.{u, v} B f).obj ((abPullback.{u, v} B f).obj F) ⟶ F :=
  weightedTrace.{u, v} B f (flatQuasiFiniteWeight_isWeighting (B.inclusion.map f)) F

/-- The stalks of `flatTrace` are the sums weighted by the canonical weights. -/
theorem flatTrace_hasWeightedTraceStalks
    (F : Sheaf (SmallEtale.topology B Y.obj Y.property) AddCommGrpCat.{max (u + 1) v}) :
    HasWeightedTraceStalks.{u, v} B f (flatQuasiFiniteWeight (B.inclusion.map f)) F
      (flatTrace.{u, v} B f F) :=
  weightedTrace_hasWeightedTraceStalks B f
    (flatQuasiFiniteWeight_isWeighting (B.inclusion.map f)) F

/-- XVII.6.2.3, (Var 1): the trace is functorial in `F`. -/
theorem flatTrace_naturality
    {F G : Sheaf (SmallEtale.topology B Y.obj Y.property) AddCommGrpCat.{max (u + 1) v}}
    (φ : F ⟶ G) :
    (fShriekFunctor.{u, v} B f).map ((abPullback.{u, v} B f).map φ) ≫ flatTrace.{u, v} B f G =
      flatTrace.{u, v} B f F ≫ φ :=
  weightedTrace_naturality B f (flatQuasiFiniteWeight_isWeighting (B.inclusion.map f)) φ

/-- XVII.6.2.3, (Var 2): the trace is compatible with every base change. -/
theorem flatTrace_baseChange {X' Y' : B.Scheme} (p : X' ⟶ X) (f' : X' ⟶ Y') (g : Y' ⟶ Y)
    (sq : IsPullback p f' f g) [Flat (B.inclusion.map f')]
    [LocallyOfFinitePresentation (B.inclusion.map f')] [LocallyQuasiFinite (B.inclusion.map f')]
    (F : Sheaf (SmallEtale.topology B Y.obj Y.property) AddCommGrpCat.{u + 1}) :
    (fShriekBaseChangeNatIso.{u} B p f' f g sq).hom.app ((abPullback.{u, u + 1} B f).obj F) ≫
        (fShriekFunctor.{u, u + 1} B f').map ((inverseImageSquareIso.{u} B p f' f g sq).hom.app F) ≫
          flatTrace.{u, u + 1} B f' ((abPullback.{u, u + 1} B g).obj F) =
      (abPullback.{u, u + 1} B g).map (flatTrace.{u, u + 1} B f F) := by
  refine (hasWeightedTraceStalks_baseChange B p f' f g sq
    (flatQuasiFiniteWeight (B.inclusion.map f)) F (flatTrace_hasWeightedTraceStalks B f F)).2 _ ?_
  rw [← flatQuasiFiniteWeight_of_isPullback (B.inclusion.map f) (sq.map B.inclusion)]
  exact flatTrace_hasWeightedTraceStalks B f' _

end Flat

end SGA.SGA4.ExposeXVII
