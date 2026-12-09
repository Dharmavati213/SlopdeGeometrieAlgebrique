/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkTensorComparisonWeak
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkTensor
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackFlatInverseImage
import StacksFrontier.CategoryTheory.Sites.Modules.FlatMorphisms.PushforwardInjective
import StacksFrontier.CategoryTheory.Sites.Modules.Gate18b.FlatRestriction

/-!
# SGA 4, Exposé V, 1.6, 1.6.1, 1.7.1, 4.9 (3) and 8.2.9: flat modules, in the Stacks library

* 1.6: a module is flat if and only if its stalks at enough points are flat (Stacks, Tag 05VC).
* 1.6.1: the restriction of a flat module to a localized site `C/V` is flat (Stacks, Tag 0E8J).
* 1.7.1, 8.2.9: the inverse image of a flat module is flat (Stacks, Tag 05VD).
* 4.9 (3): the direct image of an injective module by a flat morphism is injective (Stacks, Tag
  0730).

The rings are commutative, as everywhere in the Stacks library.
-/

namespace SGA.SGA4.ExposeV

/-- V.1.6 (2), and (1) for the points of the family: for a conservative family of points, a module
is flat if and only if all its stalks at these points are flat (Stacks, Tag 05VC). The points are
points of the site, and the rings are commutative. -/
alias isFlat_iff_stalks_flat := Stacks.isFlat_iff_forall_isFlatModuleStalk_of_weakSheafify

/-- V.1.6.1: for a flat module `M` and an object `V` of a ringed site, the restriction `j_V^* M`
to the localized site `C/V` is flat (Stacks, Tag 0E8J). Stated for a ringed site rather than a
topos (the localized topos `E/V` is the topos of `C/V`), and the rings are commutative. -/
alias isFlat_restriction := Stacks.SheafOfModules.FlatRestriction.isFlat_over

/-- V.1.7.1 and V.8.2.9: the inverse image of a flat module by a morphism of ringed topoi is flat
(Stacks, Tag 05VD). The rings are commutative. -/
alias isFlat_pullback := Stacks.Sheaves.RingedToposModules.isFlat_pullbackModules

/-- V.4.9 (3): for a flat morphism of ringed topoi, the direct image of an injective module is
injective (Stacks, Tag 0730). The rings are commutative. -/
alias injective_pushforward_of_isFlat :=
  AlgebraicGeometry.RingedToposHom.pushforwardModules_injective

end SGA.SGA4.ExposeV
