/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeI.Presheaves
import SGA.SGA4.ExposeI.IndObjects
import SGA.SGA4.ExposeI.Adjoints
import SGA.SGA4.ExposeI.SievesAndKanExtensions
import SGA.SGA4.ExposeI.SetLimits
import SGA.SGA4.ExposeI.KanExtensionFormulas
import SGA.SGA4.ExposeI.ConservativeFamilies
import SGA.SGA4.ExposeI.GeneratingFamilies
import SGA.SGA4.ExposeI.DiscreteFibrations
import SGA.SGA4.ExposeI.IndFunctors
import SGA.SGA4.ExposeI.ProAdjoints
import SGA.SGA4.ExposeI.Counterexamples
import SGA.SGA4.ExposeI.IndexedDiagrams
import SGA.SGA4.ExposeI.StrictIndObjects
import SGA.SGA4.ExposeI.AdjointFunctorTheorem
import SGA.SGA4.ExposeI.LimitTests
import SGA.SGA4.ExposeI.SlicesOfPresheaves
import SGA.SGA4.ExposeI.SliceKanExtension
import SGA.SGA4.ExposeI.DiscreteFibrationSlices
import SGA.SGA4.ExposeI.GeneratingFamiliesCounts
import SGA.SGA4.ExposeI.EffectiveFamilyQuotients
import SGA.SGA4.ExposeI.CogeneratingBound
import SGA.SGA4.ExposeI.AccessibleFunctors
import SGA.SGA4.ExposeI.AccessibleLimits
import SGA.SGA4.ExposeI.AccessibleTopoi
import SGA.SGA4.ExposeI.StrictSubobjectsPreaccessible
import SGA.SGA4.ExposeI.CardinalFiltrations
import SGA.SGA4.ExposeI.FiltrationAccessibility
import SGA.SGA4.ExposeI.FilteredSubcategories
import SGA.SGA4.ExposeI.FiltrationCounterexample
import SGA.SGA4.ExposeI.AccessibleFromFamilies
import SGA.SGA4.ExposeI.CofinalFunctors
import SGA.SGA4.ExposeI.IndLimits
import SGA.SGA4.ExposeI.IndExtensions
import SGA.SGA4.ExposeI.Glossary
import SGA.SGA4.ExposeI.EasyRemarks

/-!
# SGA 4, Exposé I: presheaves

Mostly mathlib, with SGA's numbering (see the SGA 4 section of `lean/SGA/SGA1/CONVENTIONS.md`).

* `Presheaves`: I §§1–7 (universes, presheaves, Kan extensions, generating families);
* `IndObjects`: the core of I §8 (ind-objects and pro-objects).
-/
