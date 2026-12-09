/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeIV.RingedTopoi

/-!
# SGA 4 V 6.11: the sheaf `Fer` is representable

For an object `X` of a topos `E`, SGA writes `Fer(X)` for the set of closed subtopoi of `E/X`; by
passing to the complement it is the set of opens of `E/X`, that is of subobjects of `X` (IV 8). The
presheaf `X ↦ Fer(X)` is a sheaf, hence representable. Here: the presheaf of subobjects
`X ↦ Sub(X)` of the topos of sheaves on a small site is representable, by the subobject classifier
(`subobjectPresheaf_isRepresentable`). The identification of `Sub(X)` with the closed subtopoi of
`E/X` (IV 9) is not stated here.
-/

universe w

open CategoryTheory

namespace SGA.SGA4.ExposeV

/-- **V.6.11**, with subobjects for closed subtopoi: the presheaf `X ↦ Sub(X)` on the topos of
sheaves of sets on a small site is representable. -/
theorem subobjectPresheaf_isRepresentable {C : Type w} [SmallCategory C]
    (J : GrothendieckTopology C) : (Subobject.presheaf (Sheaf J (Type w))).IsRepresentable := by
  obtain ⟨⟨c⟩⟩ := ExposeIV.sheaf_hasSubobjectClassifier J
  exact c.representableBy.isRepresentable

end SGA.SGA4.ExposeV
