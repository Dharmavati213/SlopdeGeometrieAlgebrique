/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXVII.CompactSupport
import SGA.SGA4.ExposeXVII.OpenClosedLongExact
import SGA.SGA4.ExposeXVII.Constructibility
import SGA.SGA4.ExposeXVII.ProperBaseChangeComplexes
import SGA.SGA4.ExposeXVII.ProperExtensionByZero
import SGA.SGA4.ExposeXVII.SemilinearFrobenius
import SGA.SGA4.ExposeXVII.CohomologicalDimension
import SGA.SGA4.ExposeXVII.CompactSupportComplexes
import SGA.SGA4.ExposeXVII.Kunneth
import SGA.SGA4.ExposeXVII.TorDimension
import SGA.SGA4.ExposeXVII.TorDimensionResidueFields
import SGA.SGA4.ExposeXVII.KunnethArrow
import SGA.SGA4.ExposeXVII.CanonicalWeight
import SGA.SGA4.ExposeXVII.ProperSupport
import SGA.SGA4.ExposeXVII.TraceQuasiFinite
import SGA.SGA4.ExposeXVII.TraceComposition
import SGA.SGA4.ExposeXVII.TraceNormalization
import SGA.SGA4.ExposeXVII.ChowLemma
import SGA.SGA4.ExposeXVII.ExtensionByZeroBaseChange
import SGA.SGA4.ExposeXVII.TraceUniqueness
import SGA.SGA4.ExposeXVII.IsomorphismsAtResidueFields
import SGA.SGA4.ExposeXVII.WeightedTraceUniqueness
import SGA.SGA4.ExposeXVII.ExtensionByZeroPresheaf
import SGA.SGA4.ExposeXVII.ExtraordinaryCech
import SGA.SGA4.ExposeXVII.ExtraordinaryCechFamily
import SGA.SGA4.ExposeXVII.KunnethFamily

/-!
# SGA 4, Exposé XVII: cohomology with proper supports

* `Constructibility`: XVII 5.3.6 (`Λ` commutative) and 5.3.8;
* `CompactSupport`: `Rf_!` through a chosen compactification (Nagata), parts of XVII 3.2.6 and
  5.1.8, 5.1.16 (the triangle of an open subscheme and its closed complement), 5.2.6 (base
  change), 5.2.8 (fibres) and 5.2.9 (projection formula).

Built on mathlib's small étale site with the Stacks Project in Lean's abelian layer, through the
dictionaries in `SGA.Foundations.Etale`; see `notes/topics/sga4-plan.md`. The docstrings say how
each statement differs from SGA's.
-/
