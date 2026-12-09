/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeV.EquivalenceRelations
import SGA.SGA3.ExposeV.DescentData
import SGA.SGA3.ExposeV.AffineGroupoids
import SGA.SGA3.ExposeV.FiniteGroups
import SGA.SGA3.ExposeV.Lemmas
import SGA.SGA3.ExposeV.BaseChangeCokernel
import SGA.SGA3.ExposeV.FiniteTypeDescent
import SGA.SGA3.ExposeV.RingedSpaceCokernels

/-!
# SGA 3, Exposé V: quotients by groupoids

* `EquivalenceRelations`: V 4.1 for equivalence relations, with 4.1 (iv)
  (`exists_quotient_of_isEquivalenceRelation`, existence from Stacks 07S6);
* `DescentData`: V 4.1 (iv) for descent data;
* `AffineGroupoids`, `FiniteGroups`: V 4.1 for affine groupoids and for finite groups, (iii) only on
  pairs of points of `X₀`;
* `Lemmas`: V 4.1.1–4.1.3, 4.2, 7.4;
* `RingedSpaceCokernels`: V 1.2 (i).

Built on `SGA.Foundations.GroupScheme`; see `notes/topics/sga3-plan.md`. The docstrings say how each
statement differs from SGA 3.
-/
