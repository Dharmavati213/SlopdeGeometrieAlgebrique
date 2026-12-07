/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVII.HomDetection
import SGA.SGA2.ExposeVII.CoherenceAvoidingDimension
import SGA.SGA2.ExposeVII.CoherenceBelowDepth
import SGA.SGA2.ExposeVII.CoherentExt
import SGA.SGA2.ExposeVII.DepthCriteria
import SGA.SGA2.ExposeVII.DimensionInterval
import SGA.SGA2.ExposeVII.RegularVanishing
import SGA.SGA2.ExposeVII.SupportedExtLocalization
import SGA.SGA2.ExposeVII.VanishingCriteria
import SGA.SGA2.ExposeVII.TopDegreeVanishing
import SGA.SGA2.ExposeVII.HomDetectionFinitePresentation
import SGA.SGA2.ExposeVII.SingleDegreeHom
import SGA.SGA2.ExposeVII.EmptySupportCounterexample
import SGA.SGA2.ExposeVII.CoherenceDeltaFunctor
import SGA.SGA2.ExposeVII.LocalEquationsVanishing
import SGA.SGA2.ExposeVII.SupportInclusionCounterexample
import SGA.SGA2.ExposeVII.RegularSubschemeVanishing

/-!
# SGA 2, Exposé VII: vanishing criteria and coherence

VII.1.3 is proved on locally noetherian schemes for the actual internal Hom
sheaf, literal stalk supports, a coherent source and an arbitrary quasi-coherent
target. The affine reduction uses genuine restricted modules and the canonical
affine coefficient presentations. The more general formulation of VII.1.3
without local noetherianity and the other vanishing and coherence results
remain to be formalized.
-/
