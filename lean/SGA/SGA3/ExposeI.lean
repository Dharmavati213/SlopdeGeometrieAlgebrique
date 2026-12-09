/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeI.Presheaves
import SGA.SGA3.ExposeI.GroupFunctors
import SGA.SGA3.ExposeI.Examples
import SGA.SGA3.ExposeI.GModules
import SGA.SGA3.ExposeI.CohomologyOfGroups
import SGA.SGA3.ExposeI.CohomologyModules
import SGA.SGA3.ExposeI.ConstantObjects
import SGA.SGA3.ExposeI.GeneralLinear
import SGA.SGA3.ExposeI.Comodules
import SGA.SGA3.ExposeI.SliceFunctors
import SGA.SGA3.ExposeI.AutomorphismFunctors
import SGA.SGA3.ExposeI.LinearHomFunctors
import SGA.SGA3.ExposeI.ClassicalGroups
import SGA.SGA3.ExposeI.RootsOfUnityCharP
import SGA.SGA3.ExposeI.DiagonalizableProducts
import SGA.SGA3.ExposeI.VectorGroups
import SGA.SGA3.ExposeI.VectorBaseChange
import SGA.SGA3.ExposeI.VectorProducts

/-!
# SGA 3, Exposé I: group schemes: generalities

* `Presheaves`: I §1;
* `GroupFunctors`: I §2;
* `Examples`: I §4.1–4.4.

Built on `SGA.Foundations.GroupScheme`; see `notes/topics/sga3-plan.md`. The docstrings say how each
statement differs from SGA 3.
-/
