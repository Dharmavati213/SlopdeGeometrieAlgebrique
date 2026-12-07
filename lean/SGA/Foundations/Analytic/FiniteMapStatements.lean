/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.Morphisms
import SGA.Foundations.Analytic.Modules
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.Analysis.Complex.Basic

/-!
# Statement: Grauert's finite mapping theorem

**Grauert's finite mapping theorem** ([Grauert–Remmert, *Coherent analytic sheaves*, 2.4];
[H. Cartan, Séminaire 1960/61, exp. 19 §5]): for a finite morphism `p : Y → X` of complex analytic
spaces (proper with finite fibres) and a coherent `𝒪_Y`-module `M`, the direct image `p_* M` is a
coherent `𝒪_X`-module (`AnalyticGeometry.FiniteMappingStatement`). It is the analytic input of
SGA 1 XII.4.6 in the ramified case: a finite analytic space `Y` over `X^an` gives the coherent
`𝒪_{X^an}`-algebra `p_* 𝒪_Y`, which by GAGA (XII.4.4) is algebraic.

Proved cases:
* the structure sheaf, `M = 𝒪_Y`, for every finite morphism of Hausdorff analytic spaces:
  `AnalyticGeometry.isFinitePresentation_pushforward_unit` (`SGA.Foundations.Analytic.
  FiniteMapGrauert`),
  which is what SGA 1 XII.4.6 needs;
* Weierstrass maps, for the structure sheaf: `AnalyticGeometry.LocalModelData.
  isFinitePresentation_weierstrassDirectImage` (the projection `Z(ω) → Z(D)` of the zero set of a
  monic polynomial `ω` in one variable over a local model `D`; its direct image is free of rank
  `deg ω`, `AnalyticGeometry.LocalModelData.isIso_weierstrassBasisHom`,
  `SGA.Foundations.Analytic.WeierstrassMap`);
* closed subspaces `Z(ω, e₁, …, e_r)` of Weierstrass models, for the structure sheaf
  (`AnalyticGeometry.LocalModelData.isFinitePresentation_weierstrassSubspaceDirectImage`,
  `SGA.Foundations.Analytic.WeierstrassSubspace`): the direct image is the cokernel of an explicit
  map between finite free modules;
* towers of Weierstrass maps and closed subspaces `Z(ω, e)` on top of them, for the structure sheaf
  (`AnalyticGeometry.LocalModelData.isFinitePresentation_pushforward_weierstrassSubspace`,
  `AlgebraicGeometry.LocallyRingedSpace.HasFreeDirectImage.comp`,
  `SGA.Foundations.Analytic.WeierstrassTower`), using that `p_*` is exact for `p` closed with
  finite fibres (`AlgebraicGeometry.LocallyRingedSpace.Modules.preservesHomology_pushforward`);
* the stalks of a direct image along a closed map with finite fibres are the products of the
  stalks over the fibre (`TopCat.Presheaf.bijective_stalkPushforwardToPi`,
  `SGA.Foundations.Analytic.FiniteMapStalk`).

Not proved: the general case. The standard proof reduces, locally on `X` and near a fibre, to a
closed subspace of `X × ℂᵐ` finite over `X` (graph embedding), then to `m = 1` by induction, and
for `m = 1` finds a Weierstrass polynomial `ω` in the annihilator of `M` (from the Fitting ideal of
a presentation, as the fibre is finite) and writes `M` as a cokernel of a map between finite free
`𝒪_{Z(ω)}`-modules, to which the Weierstrass case applies (`p_*` is exact for finite `p`).

Conventions are those of `SGA.SGA1.ExposeXII.CoherentEquivalenceStatement`: a coherent analytic
sheaf is a module of finite presentation (equivalent by Oka's theorem,
`AnalyticGeometry.isCoherent_unit_of_isAnalyticSpace`), and analytic spaces are Hausdorff.
-/

open CategoryTheory AlgebraicGeometry

namespace AnalyticGeometry

/-- **Grauert's finite mapping theorem** (statement only): let `p : Y → X` be a morphism of
Hausdorff complex analytic spaces (`X` with structure morphism `s : X ⟶ Spec ℂ`, `Y` with
`p ≫ s`) which is finite (proper with finite fibres, `IsFiniteMap`). Then for every `𝒪_Y`-module
`M` of finite presentation, the direct image `p_* M` is an `𝒪_X`-module of finite presentation.
The case `M = 𝒪_Y` is `isFinitePresentation_pushforward_unit`; that of Weierstrass maps is
`LocalModelData.isFinitePresentation_weierstrassDirectImage`, that of closed subspaces of
Weierstrass models `LocalModelData.isFinitePresentation_weierstrassSubspaceDirectImage`. -/
def FiniteMappingStatement : Prop :=
  ∀ (X Y : LocallyRingedSpace.{0}) (s : X ⟶ specField ℂ) (p : Y ⟶ X),
    IsAnalyticSpaceOver ℂ X s → IsAnalyticSpaceOver ℂ Y (p ≫ s) → T2Space X → T2Space Y →
    IsFiniteMap p → ∀ M : Y.Modules, SheafOfModules.IsFinitePresentation.{0} M →
      SheafOfModules.IsFinitePresentation.{0} ((LocallyRingedSpace.Modules.pushforward p).obj M)

end AnalyticGeometry
