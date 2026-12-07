/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeIX.RegularQuotient
import SGA.SGA2.ExposeIX.Comparison
import SGA.SGA2.ExposeIX.Existence
import SGA.SGA2.ExposeIX.FormalFunctions
import SGA.SGA2.ExposeIX.ComparisonTheorem
import SGA.SGA2.ExposeIX.ComplementComparison
import SGA.SGA2.ExposeIX.ComparisonAnyBase

/-!
# SGA 2, Exposé IX: algebraization of formal coherent sheaves

Like Exposés VIII, X and XI, this exposé follows the SGA 1 conventions and is built on
`SGA.Foundations`, SGA 2 VIII and the Stacks Project in Lean, not on the files of Exposés I–VII.

* `RegularQuotient`: the hypotheses of IX.1.4–IX.2.3 (`A` a quotient of a regular ring, the set
  `T'` of IX (1.33)) in the vocabulary of SGA 2 VIII and of the Stacks Project;
* `Comparison`: IX.1.5 (`isIso_globalToFormalSections_of_le_depth`, Stacks 0EIG), without the
  hypothesis that `t` is `F`-regular;
* `Existence`: IX.2.2 for `T ⊆ V(t)` (`essImage_completionFunctor_of_le_depth`) and IX.2.3
  (`essImage_completionFunctor_of_isLocalRing`) (Stacks 0EKZ, 0EIL, with VIII.2.3);
  IX.2.1 stated in the principal, `t`-regular case;
* `FormalFunctions`: IX.1.1–IX.1.4 stated over an affine base;
* `ComplementComparison`: IX.1.4 for the maps `φ'_i` (`complementComparisonStatement`);
* `ComparisonTheorem`: IX.1.1 on the `φ` side (`comparisonTheoremStatement`), IX.1.2
  (`reesFinitenessOfRegularStatement`) and IX.1.3 (`completeBaseComparisonStatement`).
-/
