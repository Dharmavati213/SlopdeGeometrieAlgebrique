/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.AnalyticGluing
import SGA.Foundations.Analytic.StructureSheafCoherentStacks
import SGA.Foundations.Analytic.StructureSheafCoherentStacksClosure

/-!
# SGA 1, Exposé XII: Oka's theorem on `X^an`; finitely presented `𝒪_{X^an}`-modules

For a scheme `X` separated and locally of finite type over `ℂ`, the structure sheaf of the
analytic space `X^an` is coherent (Oka's coherence theorem; Grauert–Remmert, *Coherent analytic
sheaves*, 2.5), in the sense of the Stacks library (Tag 01BV):
`AnalyticGluing.isCoherent_unit_analyticSpace`, an instance. Hence (Stacks Tag 01BZ) the
coherent analytic sheaves on `X^an` are the `𝒪_{X^an}`-modules of finite presentation
(`SheafOfModules.IsFinitePresentation`, the notion used in `CoherentEquivalenceStatement`), and
these are closed under kernels, cokernels and extensions
(`AnalyticGluing.isFinitePresentation_kernel`, `isFinitePresentation_cokernel`,
`isFinitePresentation_X₂_of_shortExact`). This is the sheaf-level Oka theorem used in Serre's
proof of the essential surjectivity in XII.4.4 (*GAGA*, no. 15–16).
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry AnalyticGeometry

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

variable (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))]

/-- **Oka's coherence theorem on `X^an`** (Grauert–Remmert, *Coherent analytic sheaves*, 2.5;
SGA 1, XII.1): the structure sheaf of `X^an` is a coherent module over itself in the sense of
the Stacks library (Stacks Tag 01BV). It is `AnalyticGeometry.isCoherent_unit_of_isAnalyticSpace`
for the analytic space `X^an` (`isAnalyticSpace_analyticSpace`). -/
instance isCoherent_unit_analyticSpace :
    Stacks.SheafOfModules.IsCoherent (SheafOfModules.unit (analyticSpace X).ringCatSheaf) :=
  isCoherent_unit_of_isAnalyticSpace (isAnalyticSpace_analyticSpace (X := X))

variable {X}

/-- **Kernels of coherent analytic sheaves** (Oka; Grauert–Remmert 2.5; Stacks 01BY, 01BZ): the
kernel of a morphism of `𝒪_{X^an}`-modules of finite presentation is of finite presentation. -/
theorem isFinitePresentation_kernel {M N : (analyticSpace X).Modules} (f : M ⟶ N)
    [M.IsFinitePresentation] [N.IsFinitePresentation] : (kernel f).IsFinitePresentation :=
  LocallyRingedSpace.Modules.isFinitePresentation_kernel f

/-- **Cokernels of coherent analytic sheaves** (Stacks 0H96, 01BZ): the cokernel of a morphism
of `𝒪_{X^an}`-modules of finite presentation is of finite presentation. This part does not use
Oka's theorem (see `LocallyRingedSpace.Modules.isFinitePresentation_cokernel_of_isFiniteType` for
a source of finite type only). -/
theorem isFinitePresentation_cokernel {M N : (analyticSpace X).Modules} (f : M ⟶ N)
    [M.IsFinitePresentation] [N.IsFinitePresentation] : (cokernel f).IsFinitePresentation :=
  LocallyRingedSpace.Modules.isFinitePresentation_cokernel f

/-- **Extensions of coherent analytic sheaves** (Oka; Grauert–Remmert 2.5; Stacks 01BY, 01BZ):
the middle term of a short exact sequence of `𝒪_{X^an}`-modules whose outer terms are of finite
presentation is of finite presentation. -/
theorem isFinitePresentation_X₂_of_shortExact {S : ShortComplex (analyticSpace X).Modules}
    (hS : S.ShortExact) [S.X₁.IsFinitePresentation] [S.X₃.IsFinitePresentation] :
    S.X₂.IsFinitePresentation :=
  LocallyRingedSpace.Modules.isFinitePresentation_X₂_of_shortExact hS

end AnalyticGluing

end SGA.SGA1.ExposeXII
