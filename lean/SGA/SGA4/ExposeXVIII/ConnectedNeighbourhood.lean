/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.GaloisCoverLimits.SectionedModel
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.ShrinkingConsequences
import StacksFrontier.RingTheory.Smooth.GeometricallyReducedFibres

/-!
# SGA 4, Exposé XVIII, 1.6.8: a neighbourhood of a section with connected fibres

Let `f : X → S` be smooth with a section `x`. There is an open set of `X` which contains `x(S)` and
has geometrically connected fibres over `S`: `exists_open_geometricallyConnected`. (SGA's `f` is any
smooth morphism; here it is also quasi-compact and quasi-separated.)
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace SGA.SGA4.ExposeXVIII

/-- XVIII.1.6.8, for `f` quasi-compact and quasi-separated: let `f : X → S` be smooth and `x` a
section of `f`. There is an open `U ⊆ X` which contains the image of `x`, and whose geometric fibres
over `S` are connected. It is the union of the connected components of the fibres which meet the
section (Stacks 055R). -/
theorem exists_open_geometricallyConnected {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f]
    [QuasiCompact f] [QuasiSeparated f] (x : S ⟶ X) (hx : x ≫ f = 𝟙 S) :
    ∃ U : X.Opens, Set.range x ⊆ (U : Set X) ∧ GeometricallyConnected (U.ι ≫ f) := by
  let D : ConnectedAlongSection.{u} := ⟨X, S, f, x, hx⟩
  have hred : GeometricallyReduced f := geometricallyReduced_of_smooth f
  have hfp : FinitePresentation f := ⟨inferInstance, inferInstance, inferInstance⟩
  have : Flat D.f := inferInstanceAs (Flat f)
  have : GeometricallyReduced D.f := hred
  have hopen : IsOpen D.locus := ConnectedAlongSection.isOpen_locus D hfp
  refine ⟨⟨D.locus, hopen⟩, ?_,
    GaloisCoverLimits.geometricallyConnected_locus_ι_comp D hopen⟩
  rintro _ ⟨s, rfl⟩
  exact D.section_mem_locus s

end SGA.SGA4.ExposeXVIII
