/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXVIII.CohenMacaulayMorphisms
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# SGA 4, Exposé XVIII, 2.3: the Cohen–Macaulay locus is of finite presentation, over a locally noetherian base

Let `f : X → S` be flat and locally of finite presentation. The file `CohenMacaulayMorphisms` shows that the points where `f` is
Cohen–Macaulay form an open set `U` (`cohenMacaulayOpens`). SGA adds that `U` is "relatively of finite presentation": the inclusion
`U → X` is of finite presentation. Here this is proved when `S` is locally noetherian (`finitePresentation_cohenMacaulayOpens_ι`).
For a general `S` one needs a limit argument, which is not done.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace SGA.SGA4.ExposeXVIII

variable {X S : Scheme.{u}} (f : X ⟶ S) [Flat f] [LocallyOfFinitePresentation f]

/-- The open set of the points where `f` is Cohen–Macaulay. -/
def cohenMacaulayOpens : X.Opens :=
  ⟨{x : X | Scheme.Hom.IsCohenMacaulayAt f (isLocallyNoetherian_fiber f) x}, isOpen_cohenMacaulay f⟩

/-- XVIII.2.3, "relatively of finite presentation", for a locally noetherian base: the inclusion of the Cohen–Macaulay locus of `f` is
quasi-compact, quasi-separated and locally of finite presentation. (SGA: any base `S`.) -/
theorem finitePresentation_cohenMacaulayOpens_ι [IsLocallyNoetherian S] :
    QuasiCompact (cohenMacaulayOpens f).ι ∧ QuasiSeparated (cohenMacaulayOpens f).ι ∧
      LocallyOfFinitePresentation (cohenMacaulayOpens f).ι := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  exact ⟨inferInstance, inferInstance, inferInstance⟩

end SGA.SGA4.ExposeXVIII
