/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIV.EffectiveEpimorphisms
import SGA.SGA3.ExposeIV.Topologies
import SGA.SGA3.ExposeIV.Torsors
import SGA.SGA3.ExposeIV.EffectiveDescent
import SGA.SGA3.ExposeIV.QuotientSheaves
import SGA.SGA3.ExposeIV.UniversalEffectiveEpimorphisms
import SGA.SGA3.ExposeIV.DescentMorphisms
import SGA.SGA3.ExposeIV.EffectiveRelations
import SGA.SGA3.ExposeIV.SubgroupRelations
import SGA.SGA3.ExposeIV.SeparatedSums
import SGA.SGA3.ExposeIV.SheafRelations
import SGA.SGA3.ExposeIV.SheafGroupQuotients
import SGA.SGA3.ExposeIV.ObjectGroupQuotients

/-!
# SGA 3, Exposé IV: topologies and sheaves

* `EffectiveEpimorphisms`: parts of IV §§1–3;
* `Topologies`: IV §§4.1–4.5 and 6.1–6.3;
* `Torsors`: IV §5.1.

Built on `SGA.Foundations.GroupScheme`; see `notes/topics/sga3-plan.md`. The docstrings say how each
statement differs from SGA 3.
-/
