/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.Modules
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoherentIffFinitePresentation
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FinitePresentationCokernel

/-!
# Modules of finite presentation over a coherent structure sheaf

Let `X` be a locally ringed space whose structure sheaf is coherent in the sense of the Stacks
library (`Stacks.SheafOfModules.IsCoherent (SheafOfModules.unit X.ringCatSheaf)`; for analytic
spaces this is Oka's theorem, `AnalyticGeometry.isCoherent_unit_of_isAnalyticSpace`). By Stacks
Tag 01BZ the coherent `𝒪_X`-modules are then the `𝒪_X`-modules of finite presentation, and
coherent modules form a weak Serre subcategory (Tag 01BY). Hence the `𝒪_X`-modules of finite
presentation are closed under

* kernels (`LocallyRingedSpace.Modules.isFinitePresentation_kernel`),
* extensions (`LocallyRingedSpace.Modules.isFinitePresentation_X₂_of_shortExact`),

and, with no hypothesis on `𝒪_X` (Stacks Tag 0H96), under cokernels
(`LocallyRingedSpace.Modules.isFinitePresentation_cokernel`, and
`isFinitePresentation_cokernel_of_isFiniteType` for a source of finite type only) and
isomorphisms (`LocallyRingedSpace.Modules.isFinitePresentation_of_iso`).

Finite presentation is mathlib's `SheafOfModules.IsFinitePresentation`; for
`X : LocallyRingedSpace.{u}` all its universe parameters are determined by `X` (they are `0`
for `X : LocallyRingedSpace.{0}`, which is `SheafOfModules.IsFinitePresentation.{0}` as in
`SGA.SGA1.ExposeXII.CoherentEquivalenceStatement`).

References: Stacks Project, Tags 01BY, 01BZ, 0H96; Grauert–Remmert, *Coherent analytic
sheaves*, 2.5; EGA 0_I 5.3.
-/

noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

variable {X : LocallyRingedSpace.{u}}

/-- Finite presentation of `𝒪_X`-modules is invariant under isomorphism. -/
lemma isFinitePresentation_of_iso {M N : X.Modules} (e : M ≅ N) [M.IsFinitePresentation] :
    N.IsFinitePresentation :=
  (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso e ‹_›

/-- An `𝒪_X`-module of finite presentation is of finite type. (Instance search does not find
mathlib's instance for `M : X.Modules`, since `LocallyRingedSpace.Modules` is a definition.) -/
lemma isFiniteType_of_isFinitePresentation (M : X.Modules) [M.IsFinitePresentation] :
    M.IsFiniteType :=
  SheafOfModules.instIsFiniteTypeOfIsFinitePresentation M

/-- **Stacks 0H96**: the cokernel of a morphism from an `𝒪_X`-module of finite type to an
`𝒪_X`-module of finite presentation is of finite presentation. No hypothesis on `𝒪_X` is
needed. -/
lemma isFinitePresentation_cokernel_of_isFiniteType {M N : X.Modules} (f : M ⟶ N)
    [M.IsFiniteType] [N.IsFinitePresentation] : (cokernel f).IsFinitePresentation :=
  Stacks.SheafOfModules.isFinitePresentation_cokernel f

/-- **Cokernels** (Stacks 0H96): the cokernel of a morphism of `𝒪_X`-modules of finite
presentation is of finite presentation. No hypothesis on `𝒪_X` is needed. -/
lemma isFinitePresentation_cokernel {M N : X.Modules} (f : M ⟶ N) [M.IsFinitePresentation]
    [N.IsFinitePresentation] : (cokernel f).IsFinitePresentation :=
  have := isFiniteType_of_isFinitePresentation M
  isFinitePresentation_cokernel_of_isFiniteType f

variable [Stacks.SheafOfModules.IsCoherent (SheafOfModules.unit X.ringCatSheaf)]

/-- **Stacks 01BZ**: over a coherent structure sheaf, a module of finite presentation is
coherent. -/
lemma isCoherent_of_isFinitePresentation (M : X.Modules) [M.IsFinitePresentation] :
    Stacks.SheafOfModules.IsCoherent M :=
  (Stacks.SheafOfModules.isCoherent_iff_isFinitePresentation _ M).mpr ‹_›

/-- **Stacks 01BZ**: over a coherent structure sheaf, a coherent module is of finite
presentation. -/
lemma isFinitePresentation_of_isCoherent (M : X.Modules) [Stacks.SheafOfModules.IsCoherent M] :
    M.IsFinitePresentation :=
  (Stacks.SheafOfModules.isCoherent_iff_isFinitePresentation _ M).mp ‹_›

/-- **Kernels** (Stacks 01BY, 01BZ): if `𝒪_X` is coherent, the kernel of a morphism of
`𝒪_X`-modules of finite presentation is of finite presentation. -/
theorem isFinitePresentation_kernel {M N : X.Modules} (f : M ⟶ N) [M.IsFinitePresentation]
    [N.IsFinitePresentation] : (kernel f).IsFinitePresentation := by
  have := isCoherent_of_isFinitePresentation M
  have := isCoherent_of_isFinitePresentation N
  exact (Stacks.SheafOfModules.isCoherent_iff_isFinitePresentation _ _).mp
    (Stacks.SheafOfModules.isCoherent_kernel f)

/-- **Extensions** (Stacks 01BY, 01BZ): if `𝒪_X` is coherent, the middle term of a short exact
sequence of `𝒪_X`-modules whose outer terms are of finite presentation is of finite
presentation. -/
theorem isFinitePresentation_X₂_of_shortExact {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₁.IsFinitePresentation] [S.X₃.IsFinitePresentation] : S.X₂.IsFinitePresentation := by
  exact (Stacks.SheafOfModules.isCoherent_iff_isFinitePresentation _ _).mp
    (Stacks.SheafOfModules.isCoherent_X₂_of_shortExact hS (isCoherent_of_isFinitePresentation _)
      (isCoherent_of_isFinitePresentation _))

end AlgebraicGeometry.LocallyRingedSpace.Modules
