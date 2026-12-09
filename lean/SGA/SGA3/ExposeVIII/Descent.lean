/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.Representability
import StacksFrontier.AlgebraicGeometry.Descent.Germs.MorphismDescent
import Mathlib.AlgebraicGeometry.Sites.Representability

/-!
# SGA 3, Exposé VIII, 1.7: descent of representability

1.7.2 (i) is mathlib's `Scheme.LocalRepresentability.isRepresentable` (`isRepresentable_of_openImmersions`), in
the absolute form of Stacks 01JJ. Missing: 1.7.4.
-/

universe u

open AlgebraicGeometry CategoryTheory

namespace SGA.SGA3.ExposeVIII

/-- VIII.1.7.1: the functor `T ↦ Hom_T(X_T, Y_T)` is a sheaf for the fpqc topology. -/
alias isSheaf_hom := AlgebraicGeometry.isSheaf_relativeHom_fpqc

/-- VIII.1.7.2 (i), in the form of Stacks 01JJ: a Zariski sheaf on schemes with a jointly surjective
family of relatively representable open immersions from schemes is representable. SGA's relative
statement over `S` (restrictions to an open covering of `S` representable) is not derived here. -/
alias isRepresentable_of_openImmersions :=
  AlgebraicGeometry.Scheme.LocalRepresentability.isRepresentable

/-- VIII.1.7.2 (ii), affine case: let `F` be an fpqc sheaf and `g : S' ⟶ V` a faithfully flat
quasi-compact morphism. If the restriction of `F` to schemes over `S'` is represented by a scheme
affine over `S'`, the restriction of `F` to schemes over `V` is represented by a scheme affine
over `V`. -/
alias representsOver_descend := SGA.SGA1.ExposeXI.RepresentsOver.descend

end SGA.SGA3.ExposeVIII
