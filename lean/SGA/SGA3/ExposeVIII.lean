/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIII.Biduality
import SGA.SGA3.ExposeVIII.BidualityMaps
import SGA.SGA3.ExposeVIII.Exactness
import SGA.SGA3.ExposeVIII.Torsors
import SGA.SGA3.ExposeVIII.Descent
import SGA.SGA3.ExposeVIII.LocalRepresentability
import SGA.SGA3.ExposeVIII.EssentiallyFree
import SGA.SGA3.ExposeVIII.EssentiallyFreeExamples
import SGA.SGA3.ExposeVIII.ClosedSubgroups
import SGA.SGA3.ExposeVIII.DiagonalizableGroups
import SGA.SGA3.ExposeVIII.FreeActions
import SGA.SGA3.ExposeVIII.QuasiFree
import SGA.SGA3.ExposeVIII.LocallyDiagonalizableHom
import SGA.SGA3.ExposeVIII.SchematicClosure
import SGA.SGA3.ExposeVIII.IsomOfDiagonalizable
import SGA.SGA3.ExposeVIII.ArtinianEssentiallyFree
import SGA.SGA3.ExposeVIII.ActionTransporters
import SGA.SGA3.ExposeVIII.EssentiallyProjectiveDescent
import SGA.SGA3.ExposeVIII.LocallyDiagonalizableReflexive
import SGA.SGA3.ExposeVIII.TorsorsDegreeOne

/-!
# SGA 3, Exposé VIII: diagonalizable groups

* `Biduality`: VIII 1.2–1.4 and 1.6 (characters and biduality of `D_S(M)`); `BidualityMaps`:
  1.0.1 on morphisms and 1.4, second sentence (`u ↦ D(u)` is bijective);
* `Exactness`: VIII 2.1 a), 3.1 (i), 3.2 in part;
* `Torsors`: VIII 4.1, 4.2, 4.6 for graded algebras over a ring;
* `Descent`: VIII 1.7, 4.4, 4.5 in part.

Built on `SGA.Foundations.GroupScheme`; see `notes/topics/sga3-plan.md`. The docstrings say how each
statement differs from SGA 3.
-/
