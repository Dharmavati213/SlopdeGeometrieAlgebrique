/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXII.Depth
import SGA.SGA2.ExposeXII.ConnectedComponents
import SGA.SGA2.ExposeXII.Comparison
import SGA.SGA2.ExposeXII.DepthVanishing
import SGA.SGA2.ExposeXII.Existence
import SGA.SGA2.ExposeXII.FundamentalGroup
import SGA.SGA2.ExposeXII.NormalFlatness
import SGA.SGA2.ExposeXII.Finiteness
import SGA.SGA2.ExposeXII.Picard
import SGA.SGA2.ExposeXII.ProperCoherence
import SGA.SGA2.ExposeXII.PicardLefschetz
import SGA.SGA2.ExposeXII.DepthVanishingAll
import SGA.SGA2.ExposeXII.DepthVanishingIff
import SGA.SGA2.ExposeXII.LayerCohomology
import SGA.SGA2.ExposeXII.SectionDepth
import SGA.SGA2.ExposeXII.PicardThickening
import SGA.SGA2.ExposeXII.FaithfulCompletion
import SGA.SGA2.ExposeXII.ComparisonInjective
import SGA.SGA2.ExposeXII.PuncturedSpectrumComplete
import SGA.SGA2.ExposeXII.NormalFlatnessDepth
import SGA.SGA2.ExposeXII.PurityAscent
import SGA.SGA2.ExposeXII.FlatPurityAscent
import SGA.SGA2.ExposeXII.NormalFlatnessFundamentalGroup
import SGA.SGA2.ExposeXII.LayerVanishing
import SGA.SGA2.ExposeXII.NormalFlatnessPicard
import SGA.SGA2.ExposeXII.NormalFlatnessSplitting
import SGA.SGA2.ExposeXII.NormalFlatnessFiniteness
import SGA.SGA2.ExposeXII.NormalFlatnessExistence
import SGA.SGA2.ExposeXII.ExistenceCoherent
import SGA.SGA2.ExposeXII.ProjectiveDuality
import SGA.SGA2.ExposeXII.CompleteIntersectionCohomology
import SGA.SGA2.ExposeXII.CompleteIntersectionPicard
import SGA.SGA2.ExposeXII.UniversalFiniteness
import SGA.SGA2.ExposeXII.ExtFlatBaseChange
import SGA.SGA2.ExposeXII.SheafExtTwist
import SGA.SGA2.ExposeXII.LocalToGlobalExt
import SGA.SGA2.ExposeXII.SheafExtDuality
import SGA.SGA2.ExposeXII.SheafExtStalk
import SGA.SGA2.ExposeXII.CohomologyVanishing
import SGA.SGA2.ExposeXII.ProjectingCone
import SGA.SGA2.ExposeXII.CohomologyVanishingAllDegrees
import SGA.SGA2.ExposeXII.GradedCohomology
import SGA.SGA2.ExposeXII.FibreSyzygy
import SGA.SGA2.ExposeXII.NegativeTwists
import SGA.SGA2.ExposeXII.RelativeDepth
import SGA.SGA2.ExposeXII.ClosedImmersionFibreDepth
import SGA.SGA2.ExposeXII.RelativeDepthVanishing
import SGA.SGA2.ExposeXII.CohomologyVanishingProjective
import SGA.SGA2.ExposeXII.RelativeComparison
import SGA.SGA2.ExposeXII.RelativeLefschetz
import SGA.SGA2.ExposeXII.RelativeFundamentalGroup
import SGA.SGA2.ExposeXII.GradedCechAnnihilation
import SGA.SGA2.ExposeXII.ChartCechDegrees
import SGA.SGA2.ExposeXII.ConeCohomologyFinite
import SGA.SGA2.ExposeXII.ConeShortExact
import SGA.SGA2.ExposeXII.RelativeExistence
import SGA.SGA2.ExposeXII.RegularOnFibres
import SGA.SGA2.ExposeXII.RelativeEffectiveLefschetz
import SGA.SGA2.ExposeXII.FormalLayerSequence
import SGA.SGA2.ExposeXII.FormalSections
import SGA.SGA2.ExposeXII.LayerVanishingRelative
import SGA.SGA2.ExposeXII.BaseRestriction
import SGA.SGA2.ExposeXII.RelativeVanishingNoetherian
import SGA.SGA2.ExposeXII.UniversalCoherence
import SGA.SGA2.ExposeXII.UniversalBaseChange
import SGA.SGA2.ExposeXII.UniversalRees
import SGA.SGA2.ExposeXII.UniversalGraded
import SGA.SGA2.ExposeXII.UniversalLocallyFree
import SGA.SGA2.ExposeXII.TwistDirectImages
import SGA.SGA2.ExposeXII.AsymptoticDirectImages
import SGA.SGA2.ExposeXII.GradedSectionsCoherent
import SGA.SGA2.ExposeXII.GradedSectionsNoetherian
import SGA.SGA2.ExposeXII.GradedDirectImages
import SGA.SGA2.ExposeXII.GradedDirectImagesNoetherian
import SGA.SGA2.ExposeXII.TotalGradedDirectImages
import SGA.SGA2.ExposeXII.UniversalCoherenceField
import SGA.SGA2.ExposeXII.NormalFlatnessRegularSequences

/-!
# SGA 2, Exposé XII: applications to projective algebraic schemes

Like Exposés VIII–XI, this exposé follows the SGA 1 conventions and is built on `SGA.Foundations`,
SGA 2 VIII–XI and the Stacks Project in Lean. `X` is proper over a field `k` (SGA: projective),
`L` ample, and `X₀` the zero scheme of a section of `L`; SGA's hypothesis that the section be
regular is never needed.

* `Depth`: SGA's depth at closed points and the Stacks hypotheses `depth + dim > σ`; inequality
  (16) (`depth_quotient_le_depth_of_flat`, Stacks 0338);
* `ConnectedComponents`: a fully faithful inverse image of étale coverings is bijective on `π₀`
  (`bijective_connectedComponentsMap_of_full_of_faithful`);
* `DepthVanishing`: XII.1.4 (ii) ⇒ (i) for `n ≤ 1` (Stacks 0FD7, 0FD8); XII.1.3 and XII.1.4 stated;
* `Comparison`: XII.2.2 for `i < n` (`isIso_zeroSchemeComparison_of_lt_sheafDepthAt`, Stacks 0EL1),
  XII.2.4 in the respective case, XII.2.5 over a field, XII.2.6 in local form (Stacks 046Z);
* `Existence`: XII.3.4 (`leff_zeroScheme_of_two_le_depth_of_three_le_depth`);
* `FundamentalGroup`: XII.3.5 in full (`π₀`, `π₁` onto `π₁(U)` and onto `lim π₁(U)`, the purity
  clause) and XII.4.9 a) over a field (Stacks 0BPD);
* `NormalFlatness`: XII.4.6 a), connectedness of the punctured spectrum, with depth `≥ 2` assumed
  for `U`; XII.4.5, XII.4.7, XII.4.8 stated;
* `Finiteness`, `ProperCoherence`: XII.5.1 (`properCoherenceStatement`);
* `Picard`, `PicardLefschetz`, `SectionDepth`, `LayerCohomology`, `PicardThickening`: XII.3.6
  (`picardLefschetz_zeroScheme`, the section regular as in SGA) and XII.4.9 b);
* `DepthVanishingAll`, `DepthVanishingIff`: XII.1.4 (i) ⇔ (ii) (`depthVanishingStatement`);
* `ComparisonInjective`, `FaithfulCompletion`: XII.2.2 for `i = n` (injectivity) and XII.2.4;
* `NormalFlatnessDepth`, `NormalFlatnessFundamentalGroup`, `PuncturedSpectrumComplete`,
  `PurityAscent`, `FlatPurityAscent`, `LayerVanishing`, `NormalFlatnessPicard`,
  `NormalFlatnessSplitting`, `NormalFlatnessFiniteness`, `NormalFlatnessExistence`: XII.4.5–4.8 and
  parts of 4.2;
* `ExistenceCoherent`: XII.3.1 over a field.

See `docs/formalization.md`.
-/
