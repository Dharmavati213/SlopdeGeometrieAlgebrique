/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeII.TangentBundles
import SGA.SGA3.ExposeII.LieAlgebras
import SGA.SGA3.ExposeII.Examples
import SGA.SGA3.ExposeII.FrobeniusModule
import SGA.SGA3.ExposeII.EtaleTangentVectors
import SGA.SGA3.ExposeII.IdealsOfSubgroups

/-!
# SGA 3, Exposé II: tangent bundles and Lie algebras

* `TangentBundles`: II §§2–3, in part (dual numbers, condition (E), tangent functors);
* `LieAlgebras`: II §4, in part (`Lie(G)`, `Ad`, the bracket, good and very good groups);
* `Examples`: the Lie algebras of `GL_n`, of `D_S(M)`, of kernels and products; parts of 5.2 and 5.3.

Built on `SGA.Foundations.GroupScheme`; see `notes/topics/sga3-plan.md`. The docstrings say how each
statement differs from SGA 3.
-/
