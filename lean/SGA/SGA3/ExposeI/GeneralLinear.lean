/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.GroupScheme.Examples.GeneralLinear

/-!
# SGA 3, Exposé I, 4.5: the general linear groups

The group schemes `GL_n` are those of the Stacks Project in Lean. Missing: the symplectic and
orthogonal groups.
-/

universe u

namespace SGA.SGA3.ExposeI

/-- I.4.5: the group functor `S ↦ GL(n, Γ(S, 𝒪_S))`. -/
alias generalLinearGroupFunctor :=
  AlgebraicGeometry.generalLinearGroupFunctor

/-- I.4.5: the functor `GL_n` is representable, by the spectrum of
`ℤ[T_ij, det(T_ij)⁻¹]`. -/
noncomputable alias generalLinearRepresentableBy :=
  AlgebraicGeometry.generalLinearRepresentableBy

/-- I.4.5: over a scheme `S`, the group scheme `GL_{n,S}` represents the group functor
`T ↦ GL(n, Γ(T, 𝒪_T))`. -/
noncomputable alias generalLinearPointsIso :=
  AlgebraicGeometry.baseChangeGroupPointsIso

end SGA.SGA3.ExposeI
