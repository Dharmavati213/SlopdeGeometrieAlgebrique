/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGAModules
import SGA.SGA1.ExposeXII.GAGAProjective
import SGA.Foundations.Analytic.ModulesHomAnalytificationIso
import StacksFrontier.AlgebraicGeometry.CoherentOfFiniteType

/-!
# SGA 1, Exposé XII, 4.4: `F^an` is coherent, and `F ↦ F^an` is fully faithful on projective `X`

For a separated `ℂ`-scheme `X` locally of finite type, `φ : X^an → X` and an `𝒪_X`-module `F`,
`F^an = φ^* F` (`AnalyticGluing.analytification`):

* `AnalyticGluing.isFinitePresentation_analytification` (first clause of XII.4.4): `F^an` is of
  finite presentation for coherent `F` (`F` is of finite presentation since `X` is locally
  noetherian, Stacks 01XZ; inverse images preserve finite presentation, Stacks 01BQ);
* `AnalyticGluing.bijective_analytification_map_of_projective` (second clause of XII.4.4, for
  projective `X`; Serre, GAGA, no. 12, théorème 2): for coherent `F`, `G`, the map
  `Hom(F, G) → Hom(F^an, G^an)` is bijective, given XII.4.3 for projective `X`
  (`ProjectiveCohomologyComparisonStatement`, only used in degree `0` for the coherent sheaf
  `ℋom(F, G)`) and the existence of the canonical comparison `f^* ℋom(M, N) ⟶ ℋom(f^* M, f^* N)`
  of locally ringed spaces (`LocallyRingedSpace.Modules.SheafHomPullbackComparisonStatement`,
  EGA 0_I 4.4.6), which is an isomorphism for `φ` (flat) and `F` (finitely presented) by Stacks
  0C6I (`LocallyRingedSpace.Modules.isIso_of_isSheafHomPullbackComparison`). The proof is
  Serre's: `Hom(F, G) = Γ(X, ℋom(F, G)) → Γ(X^an, ℋom(F, G)^an) = Γ(X^an, ℋom(F^an, G^an))
  = Hom(F^an, G^an)`.
  The comparison exists (`sheafHomPullbackComparisonStatement`), so the second hypothesis is
  discharged in `SGA.SGA1.ExposeXII.GAGAHomProjective`
  (`bijective_analytification_map_of_projective'`).
-/

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace SGA.SGA1.ExposeXII.AnalyticGluing

open LocallyRingedSpace.Modules

section

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))]

omit [IsSeparated (X ↘ Spec (.of ℂ))] in
/-- On a scheme locally of finite type over `ℂ`, a coherent module (quasi-coherent of finite type)
is of finite presentation (Stacks 01XZ). -/
lemma isFinitePresentation_of_isCoherent (F : X.Modules) [F.IsCoherent] :
    F.IsFinitePresentation := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of ℂ))
  have := Scheme.Modules.IsCoherent.isQuasicoherent (M := F)
  have := Scheme.Modules.IsCoherent.isFiniteType (M := F)
  exact (Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_iff_isFinitePresentation F).mp
    (Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_of_isQuasicoherent_of_isFiniteType F)

/-- XII.4.4, first clause: for a coherent `𝒪_X`-module `F`, the analytic sheaf `F^an` is of finite
presentation (coherent in the sense of `CoherentEquivalenceStatement`). Deviation: `X` is separated
and locally of finite type over `ℂ` instead of proper (`X^an` is only built for separated `X`
here); this is more general. -/
theorem isFinitePresentation_analytification (F : X.Modules) [F.IsCoherent] :
    SheafOfModules.IsFinitePresentation.{0} ((analytification X).obj F) :=
  have := isFinitePresentation_of_isCoherent F
  isFinitePresentation_pullback (toScheme X) F

/-- The maps on stalks of `φ : X^an → X` are flat (`isComparison_toScheme`). -/
lemma flat_stalkMap_toScheme (x : analyticSpace X) : ((toScheme X).stalkMap x).hom.Flat :=
  (isComparison_toScheme.isComparisonHom x).flat

end

/-- XII.4.4, full faithfulness, for projective `X` (Serre, GAGA, no. 12, théorème 2): for a
`ℂ`-scheme `X` H-projective over `ℂ` and coherent `𝒪_X`-modules `F`, `G`, the map
`Hom(F, G) → Hom(F^an, G^an)`, `u ↦ u^an`, is bijective. Conditional on XII.4.3 for projective
`X` (`ProjectiveCohomologyComparisonStatement`; only its degree `0` case for `ℋom(F, G)` is used)
and on the existence of the canonical comparison morphism `f^* ℋom(M, N) ⟶ ℋom(f^* M, f^* N)` for
morphisms of locally ringed spaces (`SheafHomPullbackComparisonStatement`, used for `φ`; it is then
an isomorphism by Stacks 0C6I since `φ` is flat and `F` finitely presented). -/
theorem bijective_analytification_map_of_projective (h : ProjectiveCohomologyComparisonStatement)
    (hHom : SheafHomPullbackComparisonStatement.{0})
    (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] [IsHProjective (X ↘ Spec (.of ℂ))] (F G : X.Modules)
    [F.IsCoherent] [G.IsCoherent] :
    Function.Bijective ((analytification X).map : (F ⟶ G) → _) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of ℂ))
  have := isFinitePresentation_of_isCoherent F
  have := isCoherent_sheafHom (Z := X) F G
  have h0 := (bijective_pullbackCohomologyMap_zero_iff (toScheme X)
    (sheafHom (X := X.toLocallyRingedSpace) F G)).mp (h X _ 0)
  exact bijective_pullback_map_of_sheafHomPullback (toScheme X)
    (sheafHomPullbackStatement_of_comparison hHom) flat_stalkMap_toScheme F G h0

end SGA.SGA1.ExposeXII.AnalyticGluing
