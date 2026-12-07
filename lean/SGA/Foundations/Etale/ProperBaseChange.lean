/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.StacksComparison
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ProperPushforwardBaseChangeTheorem
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.StrictHenselizationSections

/-!
# Proper base change for étale sheaves of sets

For a cartesian square
```
X' --h--> X
|f'       |f
Y' --g--> Y
```
with `f` proper, the base change morphism `g^* f_* F ⟶ f'_* h^* F` is an isomorphism for every
étale sheaf of sets `F` on `X` (`Scheme.isIso_etaleBaseChangeMap_of_isProper`). This is the proper
base change theorem in degree `0` (SGA 4 XII 5.1 (i), [Stacks, Tag 0A3U]); there is no hypothesis
on `Y`.

The theorem is proved in Axiom's Stacks Project library for sheaves with values in `Type (u + 1)`:
it is `Stacks.EtaleCohomology.isIso_smallEtaleSetBaseChange_of_isProper`, which is the reduction
`Stacks.EtaleCohomology.isIso_smallEtaleSetBaseChange_of_isProper_of_strictHenselizationSet`
applied to
`Stacks.EtaleCohomology.isIso_inverseImage_smallEtaleSetBaseChange_strictHenselization`
(SGA 4 VIII 5.2 in degree `0`). We apply these two directly: the module of the Stacks library
stating their combination also contains [Stacks, Tag 0A4B] and would import the derived category
of abelian étale sheaves, which is not needed here. We transport the result to sheaves with values
in `Type u` by `Scheme.isIso_etaleBaseChangeMap_app_iff_smallEtaleSetBaseChange`.

## References

* [SGA 4, Exposé XII, 5.1][sga4]
* [Stacks Project, Tag 0A3U](https://stacks.math.columbia.edu/tag/0A3U)
-/

universe u

open CategoryTheory Limits

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.Scheme

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {h : X' ⟶ X} {f' : X' ⟶ Y'}

/-- **Proper base change for sheaves of sets** (SGA 4 XII 5.1 (i), [Stacks, Tag 0A3U]): for a
cartesian square `X' = X ×_Y Y'` with `f : X ⟶ Y` proper, the base change morphism
`g^* f_* F ⟶ f'_* h^* F` is an isomorphism for every étale sheaf of sets `F` on `X`. -/
theorem isIso_etaleBaseChangeMap_of_isProper (hsq : IsPullback h f' f g) [IsProper f]
    (F : Sheaf X.smallEtaleTopology (Type u)) :
    IsIso ((etaleBaseChangeMap hsq.w).app F) := by
  rw [isIso_etaleBaseChangeMap_app_iff_smallEtaleSetBaseChange hsq.w F]
  have : IsIso (Stacks.EtaleCohomology.smallEtaleSetBaseChange.{u, 0} h f' f g hsq.w) :=
    Stacks.EtaleCohomology.isIso_smallEtaleSetBaseChange_of_isProper_of_strictHenselizationSet
      (fun _ S φ _ s F ↦
        Stacks.EtaleCohomology.isIso_inverseImage_smallEtaleSetBaseChange_strictHenselization
          _ S _ s φ F)
      f g h f' hsq
  infer_instance

end AlgebraicGeometry.Scheme
