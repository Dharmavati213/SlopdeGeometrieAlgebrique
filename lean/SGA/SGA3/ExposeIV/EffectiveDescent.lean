/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.Descent.QuasiAffineFpqcDescent

/-!
# SGA 3, Exposé IV, 6.4: effectiveness of descent

Missing: 6.4.1 and 6.4.2 in full (that being a closed, open or quasi-compact immersion can be
checked after the base change), and 6.4.3.
-/

namespace SGA.SGA3.ExposeIV

/-- IV 6.4.1, one half, and more general: for a covering of the fpqc topology, every descent datum
on schemes which are quasi-affine over the members of the covering is effective. SGA states this for
open immersions, closed immersions and quasi-compact immersions. Closed immersions and quasi-compact
immersions are quasi-affine; open immersions that are not quasi-compact are not covered. -/
alias isFamilyEffective_of_isQuasiAffineHom :=
  AlgebraicGeometry.DescentData.isFamilyEffective_of_isQuasiAffineHom

end SGA.SGA3.ExposeIV
