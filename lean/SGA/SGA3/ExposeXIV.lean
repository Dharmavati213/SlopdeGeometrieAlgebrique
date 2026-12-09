/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXIV.FittingDecomposition
import SGA.SGA3.ExposeXIV.FittingCharpoly
import SGA.SGA3.ExposeXIV.FittingLocalCharpoly
import SGA.SGA3.ExposeXIV.FittingLocal
import SGA.SGA3.ExposeXIV.MaximalToriOverFields
import SGA.SGA3.ExposeXIV.NilpotentLieAlgebras
import SGA.SGA3.ExposeXIV.StrictlyNilpotent
import SGA.SGA3.ExposeXIV.StrictlyLocallyNilpotent
import SGA.SGA3.ExposeXIV.QuasiRegularSections
import SGA.SGA3.ExposeXIV.CartanSubalgebrasOverBase
import SGA.SGA3.ExposeXIV.CartanSubalgebrasDescent
import SGA.SGA3.ExposeXIV.RegularSectionsCartan
import SGA.SGA3.ExposeXIV.RegularSectionsDescent
import SGA.SGA3.ExposeXIV.RegularSectionsLocal
import SGA.SGA3.ExposeXIV.RegularLocus
import SGA.SGA3.ExposeXIV.KillingPolynomialCondition
import SGA.SGA3.ExposeXIV.CartanStrictlyNilpotent
import SGA.SGA3.ExposeXIV.StrictlyLocallyNilpotentAway
import SGA.SGA3.ExposeXIV.StrictlyNilpotentConverse
import SGA.SGA3.ExposeXIV.CartanSubalgebrasFpqc
import SGA.SGA3.ExposeXIV.CoxeterElements

/-!
# SGA 3, Exposé XIV: regular elements, continued

* `FittingCharpoly`: 2.13, (i) ⇒ (iv) over a reduced ring, for free summands.
* `FittingLocal`: 2.13, (iv) ⇒ (i) with (iv) on a finite Zariski cover.
* `FittingDecomposition`: SGA 3, Exposé XIV, 2.13: the nilpotent part of an endomorphism

Partial: see `notes/topics/sga3-open-items.md`; the docstrings say how each statement differs from SGA.
-/
