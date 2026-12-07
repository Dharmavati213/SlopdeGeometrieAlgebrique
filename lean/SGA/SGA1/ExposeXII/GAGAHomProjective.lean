/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGAHom
import SGA.Foundations.Analytic.ModulesHomPullbackComparison

/-!
# SGA 1, Exposé XII, 4.4: full faithfulness of `F ↦ F^an` on projective `X`, given XII.4.3

`AnalyticGluing.bijective_analytification_map_of_projective'`: for a `ℂ`-scheme `X` H-projective
over `ℂ` and coherent `𝒪_X`-modules `F`, `G`, the map `Hom(F, G) → Hom(F^an, G^an)` is bijective,
assuming only XII.4.3 for projective `X` (`ProjectiveCohomologyComparisonStatement`). The second
hypothesis of `AnalyticGluing.bijective_analytification_map_of_projective`, the existence of the
canonical comparison `f^* ℋom(M, N) ⟶ ℋom(f^* M, f^* N)` (EGA 0_I 4.4.6), is
`LocallyRingedSpace.Modules.sheafHomPullbackComparisonStatement`.
-/

namespace SGA.SGA1.ExposeXII.AnalyticGluing

open AlgebraicGeometry LocallyRingedSpace.Modules

/-- XII.4.4, full faithfulness, for projective `X` (Serre, GAGA, no. 12, théorème 2): for a
`ℂ`-scheme `X` H-projective over `ℂ` and coherent `𝒪_X`-modules `F`, `G`, the map
`Hom(F, G) → Hom(F^an, G^an)`, `u ↦ u^an`, is bijective. Conditional on XII.4.3 for projective
`X` (`ProjectiveCohomologyComparisonStatement`; only its degree `0` case for `ℋom(F, G)` is
used). Deviation: `X` is H-projective over `ℂ` instead of proper, and only full faithfulness (not
essential surjectivity) is stated. -/
theorem bijective_analytification_map_of_projective' (h : ProjectiveCohomologyComparisonStatement)
    (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] [IsHProjective (X ↘ Spec (.of ℂ))] (F G : X.Modules)
    [F.IsCoherent] [G.IsCoherent] :
    Function.Bijective ((analytification X).map : (F ⟶ G) → _) :=
  bijective_analytification_map_of_projective h sheafHomPullbackComparisonStatement X F G

end SGA.SGA1.ExposeXII.AnalyticGluing
