/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleNeighbourhood.ResidueField

/-!
# SGA 2, Exposé XIV, 3.4: étale neighbourhoods with a given residue field

A finite separable extension of the residue field of a point `x` of a scheme `X` is the residue field of a point
over `x` in some affine étale `X`-scheme. This is in the Stacks Project ([Stacks, Tag 02LF]).
-/

universe u v

open AlgebraicGeometry CategoryTheory

namespace SGA.SGA2.ExposeXIV

/-- **XIV.3.4**: let `X` be a scheme, `x` a point of `X` and `K` a finite separable extension of `κ(x)`. Then there
are an affine étale `X`-scheme `X₁` and a point `x₁` of `X₁` over `x` such that `κ(x₁)` and `K` are isomorphic over
`κ(x)`. -/
theorem exists_etale_residueField_algEquiv (X : Scheme.{u}) (x : X) (K : Type v) [Field K]
    [Algebra (X.residueField x) K] [Module.Finite (X.residueField x) K]
    [Algebra.IsSeparable (X.residueField x) K] :
    ∃ U : EtaleNeighborhood X x, IsAffine U.scheme ∧
      (letI := U.residueFieldMap.hom.toAlgebra
      Nonempty (U.scheme.residueField U.point ≃ₐ[X.residueField x] K)) := by
  obtain ⟨U, hU, hU'⟩ := exists_etaleNeighborhood_residueField_algEquiv_and_isAffine X x K
  exact ⟨U, hU', hU⟩

end SGA.SGA2.ExposeXIV
