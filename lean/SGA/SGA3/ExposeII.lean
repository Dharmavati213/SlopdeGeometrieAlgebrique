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
import SGA.SGA3.ExposeII.CentralizerInclusions
import SGA.SGA3.ExposeII.InvariantProducts
import SGA.SGA3.ExposeII.LieStabilizers
import SGA.SGA3.ExposeII.FreeTangentVectors
import SGA.SGA3.ExposeII.LieExactSequences
import SGA.SGA3.ExposeII.ConditionELie
import SGA.SGA3.ExposeII.ConditionEExactSequences
import SGA.SGA3.ExposeII.GoodExactSequences
import SGA.SGA3.ExposeII.GoodInvariants
import SGA.SGA3.ExposeII.DiagonalizableLie
import SGA.SGA3.ExposeII.AffineTangentVectors
import SGA.SGA3.ExposeII.TangentBundleAffine
import SGA.SGA3.ExposeII.GoodVectorModules
import SGA.SGA3.ExposeII.GoodTensorModules
import SGA.SGA3.ExposeII.LieVectorFibration
import SGA.SGA3.ExposeII.DiagonalizableLieSheaf
import SGA.SGA3.ExposeII.GoodSubgroups
import SGA.SGA3.ExposeII.LieStabilizersSheaf
import SGA.SGA3.ExposeII.NormalizerLie
import SGA.SGA3.ExposeII.SubgroupCentralizersGood
import SGA.SGA3.ExposeII.AdjointStabilizers
import SGA.SGA3.ExposeII.TangentProducts
import SGA.SGA3.ExposeII.TangentBaseChange
import SGA.SGA3.ExposeII.LieVectorFibrationBaseChange
import SGA.SGA3.ExposeII.SectionTangentVectors
import SGA.SGA3.ExposeII.LieMonomorphisms
import SGA.SGA3.ExposeII.LieFreeBaseChange
import SGA.SGA3.ExposeII.HopfKaehler
import SGA.SGA3.ExposeII.CotangentProducts
import SGA.SGA3.ExposeII.CoadjointComodule
import SGA.SGA3.ExposeII.InvariantDifferentials

/-!
# SGA 3, Exposé II: tangent bundles and Lie algebras

* `TangentBundles`: II §§2–3, in part (dual numbers, condition (E), tangent functors);
* `LieAlgebras`: II §4, in part (`Lie(G)`, `Ad`, the bracket, good and very good groups);
* `Examples`: the Lie algebras of `GL_n`, of `D_S(M)`, of kernels and products; parts of 5.2
  and 5.3.
* `IdealsOfSubgroups`, `CentralizerInclusions`: 5.3.3, the inclusions of groups
  `Centr_G(K) ⊂ Centr_G(Lie(K))`, `Norm_G(K) ⊂ Norm_G(Lie(K))` and of Lie algebras; `Lie(K)` is an
  ideal if `K` is invariant.
* `FreeTangentVectors`: 2.2.1; `ConditionELie`: 4.1.1.2 a), condition (E) on the Lie algebras;
  `LieExactSequences`: 5.2.1 (i), (ii); `ConditionEExactSequences`: 5.2.1 (iii);
  `GoodExactSequences`: 5.2.1 (iv), (v); `InvariantProducts`: 5.2.2 (i);
  `GoodInvariants`: 5.2.2 (ii); `DiagonalizableLie`: 5.1.1; `LieStabilizers`: 5.3.0.

Built on `SGA.Foundations.GroupScheme`; see `notes/topics/sga3-plan.md`. The docstrings say how
each statement differs from SGA 3.
-/
