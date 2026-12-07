/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.CategoryTheory.Sites.QuasiCompact.ObjectsAndColimits

/-!
# SGA 4, Exposé VI, 1.2

An object of a site is quasi-compact if and only if the sheaf it represents is (Stacks, Tag 0D06).
-/

open CategoryTheory

universe v u

namespace SGA.SGA4.ExposeVI

/-- VI 1.2: an object `X` of a site is quasi-compact if and only if the associated sheaf `ε(X)` is quasi-compact in the
topos of sheaves (Stacks, Tag 0D06). Quasi-compactness in the topos is tested by the Stacks library on epimorphic
families of sheaves. -/
theorem isQuasiCompactObject_iff {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (X : C) :
    J.IsQuasiCompactObject X ↔ Sheaf.IsQuasiCompact ((Sheaf.sheafifiedYoneda J).obj X) :=
  J.isQuasiCompactObject_iff_isQuasiCompact_sheafifiedYoneda X

end SGA.SGA4.ExposeVI
