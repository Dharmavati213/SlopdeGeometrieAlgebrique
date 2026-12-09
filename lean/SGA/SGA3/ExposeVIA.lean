/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIA.OverField
import SGA.SGA3.ExposeVIA.Supplements
import SGA.SGA3.ExposeVIA.DenseOpen
import SGA.SGA3.ExposeVIA.Homomorphisms
import SGA.SGA3.ExposeVIA.NeutralComponent
import SGA.SGA3.ExposeVIA.ConnectedComponents
import SGA.SGA3.ExposeVIA.CohenMacaulay
import SGA.SGA3.ExposeVIA.FlatParameters
import SGA.SGA3.ExposeVIA.FlatParametersGroups
import SGA.SGA3.ExposeVIA.Dominant
import SGA.SGA3.ExposeVIA.FiniteQuotients
import SGA.SGA3.ExposeVIA.ClosedImage
import SGA.SGA3.ExposeVIA.HomogeneousSpaces
import SGA.SGA3.ExposeVIA.OrbitMapFlat
import SGA.SGA3.ExposeVIA.AffineImages
import SGA.SGA3.ExposeVIA.FaithfullyFlatHopf
import SGA.SGA3.ExposeVIA.AffineQuotients
import SGA.SGA3.ExposeVIA.AffineBaseChange
import SGA.SGA3.ExposeVIA.NormalSubgroups
import SGA.SGA3.ExposeVIA.AffineCommutativeGroups
import SGA.SGA3.ExposeVIA.IrreducibleBaseChange
import SGA.SGA3.ExposeVIA.ReducedSmooth
import SGA.SGA3.ExposeVIA.ArtinianFiniteType
import SGA.SGA3.ExposeVIA.ArtinianImmersions
import SGA.SGA3.ExposeVIA.RealTorsorCounterexample
import SGA.SGA3.ExposeVIA.ArtinianGroups
import SGA.SGA3.ExposeVIA.ArtinianTranslations
import SGA.SGA3.ExposeVIA.NeutralOrbits
import SGA.SGA3.ExposeVIA.RetrocompactClosure
import SGA.SGA3.ExposeVIA.ImageComponents
import SGA.SGA3.ExposeVIA.DimensionFormula
import SGA.SGA3.ExposeVIA.HomogeneousSpaceDimension
import SGA.SGA3.ExposeVIA.CharacteristicNeutral
import SGA.SGA3.ExposeVIA.ArtinianNeutralComponent
import SGA.SGA3.ExposeVIA.ArtinianReducedSmooth
import SGA.SGA3.ExposeVIA.ArtinianHomogeneousSpaces
import SGA.SGA3.ExposeVIA.ArtinianOrbitMapFlat
import SGA.SGA3.ExposeVIA.NeutralSaturation

/-!
# SGA 3, Exposé VIA: group schemes over a field

* `OverField`: VI_A 0.2, 0.3, 0.5.1, 0.5.2, 1.3.1 (2), 2.6.5, 6.9 over a field, with the
  restrictions in the docstrings.

Built on `SGA.Foundations.GroupScheme`; see `notes/topics/sga3-plan.md`. The docstrings say how each
statement differs from SGA 3.
-/
