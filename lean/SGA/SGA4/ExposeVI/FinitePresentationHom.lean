/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.CategoryTheory.Sites.Modules.InternalHomAndFlatness.InternalHomFilteredColimitsSections

/-!
# SGA 4 VI 5.7, 5.8 in degree 0: `ℋom` and `Hom` out of a module of finite presentation

A module of finite presentation is a module of finite `1`-presentation (VI 5.6). For it, SGA 5.7
with `i = 0` says that `ℋom_A(G, -)` commutes with filtered colimits, and 5.8 with `i = 0` and `X`
the final object that `Hom_A(G, -)` does. Both are recorded from Stacks, on a ringed site with one
universe and a sheaf of commutative rings:

* `internalHom_preservesFilteredColimits` (Stacks 0GMZ);
* `hom_preservesFilteredColimits` (Stacks 0GN0), under Stacks' hypothesis on the site, which
  replaces SGA's "the final object is algebraic and coherent".

Higher `ℰxt^i`, `i ≥ 1`, and modules of finite `q`-presentation for `q ≥ 2` are not recorded.
-/

namespace SGA.SGA4.ExposeVI

/-- VI.5.7 for `i = 0` and `q = 1` (Stacks 0GMZ): on a ringed site, `ℋom_A(G, -)` commutes with
filtered colimits when `G` is of finite presentation. -/
alias internalHom_preservesFilteredColimits :=
  Stacks.SheafOfModules.InternalHom.internalHomSecondFunctor_preservesFilteredColimits

/-- VI.5.8 for `i = 0`, `q = 1` and `X` the final object (Stacks 0GN0): `Hom_A(G, -)` commutes with
filtered colimits when `G` is of finite presentation and the site satisfies Stacks' hypothesis
(a set of objects covering the final object, with quasi-compact squares). -/
alias hom_preservesFilteredColimits :=
  Stacks.SheafOfModules.InternalHom.coyoneda_preservesColimitsOfShape_of_isFinitePresentation

end SGA.SGA4.ExposeVI
