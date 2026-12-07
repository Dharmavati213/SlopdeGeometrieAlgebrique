/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.Morphisms.CohenMacaulay.AffineSpaceCriterion
import StacksFrontier.AlgebraicGeometry.Morphisms.CohenMacaulay.Locus
import StacksFrontier.AlgebraicGeometry.Morphisms.CohenMacaulay.LocusOpen

/-!
# SGA 4, Exposé XVIII, 2.3 and 2.4: Cohen–Macaulay morphisms

Let `f : X → S` be flat and locally of finite presentation.

* 2.3: the points of `X` where `f` is Cohen–Macaulay form an open set, which is dense in each fibre
  (`isOpen_cohenMacaulay`, `dense_cohenMacaulay`).
* 2.4: if `f` is Cohen–Macaulay at `x`, some open neighbourhood of `x` has a quasi-finite flat map
  to an affine space over `S` (`exists_quasiFinite_flat_affineSpace`).
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace SGA.SGA4.ExposeXVIII

variable {X S : Scheme.{u}} (f : X ⟶ S) [Flat f] [LocallyOfFinitePresentation f]

omit [Flat f] in
/-- The fibres of `f` are locally noetherian. -/
theorem isLocallyNoetherian_fiber (s : S) : IsLocallyNoetherian (f.fiber s) :=
  isLocallyNoetherian_fiber_of_locallyOfFinitePresentation f s

/-- XVIII.2.3, first part (Stacks 045U): the set of points where `f` is Cohen–Macaulay is open.
(SGA adds that it is relatively of finite presentation, which is not proved here.) -/
theorem isOpen_cohenMacaulay :
    IsOpen {x : X | Scheme.Hom.IsCohenMacaulayAt f (isLocallyNoetherian_fiber f) x} :=
  isOpen_setOf_isCohenMacaulayAt f

/-- XVIII.2.3, second part (Stacks 045U): the set of points where `f` is Cohen–Macaulay is dense in
each fibre. -/
theorem dense_cohenMacaulay (s : S) : Dense ((f.fiberι s) ⁻¹'
    {x : X | Scheme.Hom.IsCohenMacaulayAt f (isLocallyNoetherian_fiber f) x}) :=
  dense_cohenMacaulayAt_fiber f s

/-- XVIII.2.4 (Stacks 0BUU): let `f` be Cohen–Macaulay at `x`, and let `n` be the dimension of the
fibre at `x`. Then some open neighbourhood `U` of `x` has a flat, locally quasi-finite `S`-morphism,
locally of finite type, to the affine space of dimension `n` over `S`. (SGA: `f` is of finite
presentation, `S` is quasi-separated, and the map is of finite presentation.) -/
theorem exists_quasiFinite_flat_affineSpace (x : X) (n : ℕ)
    (hn : topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) = (n : WithBot ℕ∞))
    (hx : Scheme.Hom.IsCohenMacaulayAt f (isLocallyNoetherian_fiber f) x) :
    ∃ (U : X.Opens) (_ : x ∈ U.1) (g : U.toScheme ⟶ AffineSpace (ULift.{u} (Fin n)) S),
      (g ≫ (AffineSpace (ULift.{u} (Fin n)) S ↘ S) = U.ι ≫ f) ∧
        (LocallyOfFiniteType g ∧ LocallyQuasiFinite g) ∧ Flat g :=
  ((isCohenMacaulayAt_tfae f x n hn).out 1 3).1 hx

end SGA.SGA4.ExposeXVIII
