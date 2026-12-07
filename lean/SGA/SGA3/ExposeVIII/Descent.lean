/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.Representability
import StacksFrontier.AlgebraicGeometry.Descent.Germs.MorphismDescent

/-!
# SGA 3, Exposé VIII, 1.7: descent of representability

1.7.2 (i) is mathlib's `Scheme.LocalRepresentability.isRepresentable`. Missing: 1.7.3 and 1.7.4.
-/

universe u

open AlgebraicGeometry CategoryTheory

namespace SGA.SGA3.ExposeVIII

/-- VIII.1.7.1: the functor `T ↦ Hom_T(X_T, Y_T)` is a sheaf for the fpqc topology. -/
alias isSheaf_hom := AlgebraicGeometry.isSheaf_relativeHom_fpqc

/-- VIII.1.7.2 (ii), affine case: let `F` be an fpqc sheaf and `g : S' ⟶ V` a faithfully flat
quasi-compact morphism. If the restriction of `F` to schemes over `S'` is represented by a scheme
affine over `S'`, the restriction of `F` to schemes over `V` is represented by a scheme affine
over `V`. -/
alias representsOver_descend := SGA.SGA1.ExposeXI.RepresentsOver.descend

end SGA.SGA3.ExposeVIII
