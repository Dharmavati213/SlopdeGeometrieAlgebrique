/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.LocalAcyclicity
import SGA.Foundations.Etale.StacksComparison
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.PushforwardBaseChangeUnconditional

/-!
# Base change along flat morphisms with geometrically reduced fibres

Let `f : X ⟶ S` be flat, locally of finite presentation, with geometrically reduced fibres. For
every cartesian square
```
Y --h--> X
|e       |f
T --g--> S
```
and every étale sheaf of sets `F` on `T`, the base change morphism `f^* g_* F ⟶ h_* e^* F` is an
isomorphism (`Scheme.isIso_etaleBaseChangeMap_of_flat_of_geometricallyReduced`). There is no
hypothesis on `g`. Since the hypotheses on `f` are stable under base change, `f` is universally
locally `0`-acyclic in the base change form
(`Scheme.Hom.isUniversallyZeroAcyclicBaseChange_of_flat_of_geometricallyReduced`). This is the
base change form of SGA 4 XV 4.1, and [Stacks, Tag 0EYS].

The theorem is proved in Axiom's Stacks Project library
(`Stacks.EtaleCohomology.isIso_smallEtaleSetBaseChange_of_flat_geometricallyReduced`) for sheaves
with values in `Type (u + 1)`. We transport it to sheaves with values in `Type u` by
`Scheme.isIso_etaleBaseChangeMap_app_iff_smallEtaleSetBaseChange`.

The Milnor fibre form of SGA 4 XV 4.1 (`Scheme.Hom.IsUniversallyLocallyZeroAcyclic`: the Milnor
fibres of every base change of `f` are connected and nonempty) is not deduced here.

## References

* [SGA 4, Exposé XV, 4.1][sga4]
* [Stacks Project, Tag 0EYS](https://stacks.math.columbia.edu/tag/0EYS)
-/

universe u

open CategoryTheory Limits

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.Scheme

variable {X S T Y : Scheme.{u}} {f : X ⟶ S} {g : T ⟶ S} {h : Y ⟶ X} {e : Y ⟶ T}

/-- **Base change along a flat morphism with geometrically reduced fibres** (SGA 4 XV 4.1 in base
change form, [Stacks, Tag 0EYS]): for a cartesian square `Y = X ×_S T` with `f : X ⟶ S` flat,
locally of finite presentation, with geometrically reduced fibres, and `g : T ⟶ S` arbitrary, the
base change morphism `f^* g_* F ⟶ h_* e^* F` is an isomorphism for every étale sheaf of sets `F`
on `T`. -/
theorem isIso_etaleBaseChangeMap_of_flat_of_geometricallyReduced (hsq : IsPullback h e f g)
    [Flat f] [LocallyOfFinitePresentation f] [GeometricallyReduced f]
    (F : Sheaf T.smallEtaleTopology (Type u)) :
    IsIso ((etaleBaseChangeMap hsq.flip.w).app F) :=
  (isIso_etaleBaseChangeMap_app_iff_smallEtaleSetBaseChange hsq.w.symm F).mpr
    (Stacks.EtaleCohomology.isIso_smallEtaleSetBaseChange_of_flat_geometricallyReduced.{u, 0}
      f h e g hsq ((etaleSheafULift T).obj F))

/-- SGA 4 XV 4.1 in base change form ([Stacks, Tag 0EYS]): a flat morphism locally of finite
presentation with geometrically reduced fibres is universally locally `0`-acyclic in the base
change form: after every base change of `f`, the formation of `g_* F` commutes with base change
along `f`, for every `g` and every étale sheaf of sets `F`. -/
theorem Hom.isUniversallyZeroAcyclicBaseChange_of_flat_of_geometricallyReduced (f : X ⟶ S)
    [Flat f] [LocallyOfFinitePresentation f] [GeometricallyReduced f] :
    f.IsUniversallyZeroAcyclicBaseChange := by
  intro S' X' s s' f' h₁ T Y g h e hsq F
  have : Flat f' := MorphismProperty.of_isPullback h₁ ‹_›
  have : LocallyOfFinitePresentation f' := MorphismProperty.of_isPullback h₁ ‹_›
  have : GeometricallyReduced f' := MorphismProperty.of_isPullback h₁ ‹_›
  exact isIso_etaleBaseChangeMap_of_flat_of_geometricallyReduced hsq F

end AlgebraicGeometry.Scheme
