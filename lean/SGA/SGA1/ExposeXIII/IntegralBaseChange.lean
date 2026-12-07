/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.IntegralBaseChange
import SGA.SGA1.ExposeXIII.CohomologicalProperness

/-!
# SGA 1, Exposé XIII, 1.9: integral morphisms, sheaves of sets in dimension `≤ 0`

The proof of XIII 1.9 rests on the base change theorem for integral morphisms (SGA 4 VIII 5.6):
for `f` integral, the formation of `f_* F` commutes with every change of base. It is
`AlgebraicGeometry.Scheme.isIso_etaleBaseChangeMap_of_isIntegralHom`, obtained from Axiom's Stacks
Project library ([Stacks, Tag 0EYP]). Hence `IntegralBaseChangeStatement` holds
(`integralBaseChangeStatement`), and XIII 1.9 for sheaves of sets in dimension `≤ 0` holds without
hypothesis (`isCohomologicallyProperLEZero_pushforward_iff_of_isIntegralHom`); the results of
`SGA.SGA1.ExposeXIII.CohomologicalProperness` only had it for `f` finite.

The statements of 1.9 about sheaves of groups in dimension `≤ 0` and `≤ 1` are not formalized.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry
-- `Scheme` is written in full: with the Stacks library imported there is also a root namespace
-- `Scheme`, and `open Scheme (…)` becomes ambiguous.
open AlgebraicGeometry.Scheme (etalePushforward)

namespace SGA.SGA1.ExposeXIII

variable {S X Y Z : Scheme.{u}}

/-- SGA 4 VIII 5.6 (used in XIII 1.9): for `f : X ⟶ Y` integral, every étale sheaf of sets `F` on
`X` is cohomologically proper for `f` in dimension `≤ 0` (relative to `Y`), i.e. the formation of
`f_* F` commutes with every change of base. -/
theorem isCohomologicallyProperLEZero_of_isIntegralHom (f : X ⟶ Y) [IsIntegralHom f]
    (F : Sheaf X.smallEtaleTopology (Type u)) : IsCohomologicallyProperLEZero (𝟙 Y) f F :=
  fun _ _ _ _ _ _ _ _ _ hX ↦ Scheme.isIso_etaleBaseChangeMap_of_isIntegralHom hX F

/-- SGA 4 VIII 5.6 (used in XIII 1.9): `IntegralBaseChangeStatement` holds. -/
theorem integralBaseChangeStatement : IntegralBaseChangeStatement.{u} := by
  intro X Y f _ F
  exact isCohomologicallyProperLEZero_of_isIntegralHom f F

variable {sZ : Z ⟶ S} {f : X ⟶ Y} {g : Y ⟶ Z} {F : Sheaf X.smallEtaleTopology (Type u)}

/-- XIII 1.9 for sheaves of sets, dimension `≤ 0`: for `f` integral, `(f_* F, g)` is
cohomologically proper relative to `S` in dimension `≤ 0` if and only if `(F, f ≫ g)` is. (SGA 1
states 1.9 for an ind-finite stack on `X`, in dimensions `≤ -1`, `≤ 0` and `≤ 1`; this is the case
of a sheaf of sets in dimension `≤ 0`, where no finiteness is needed. Dimension `≤ -1` is
`isCohomologicallyProperLENegOne_pushforward_iff_of_isIntegralHom`.) -/
theorem isCohomologicallyProperLEZero_pushforward_iff_of_isIntegralHom [IsIntegralHom f] :
    IsCohomologicallyProperLEZero sZ g ((etalePushforward f).obj F) ↔
      IsCohomologicallyProperLEZero sZ (f ≫ g) F :=
  isCohomologicallyProperLEZero_pushforward_iff integralBaseChangeStatement

/-- XIII 1.9 for sheaves of sets, dimension `≤ 0`, direction used with 1.6 1): if `f` is integral
and `(f_* F, g)` is cohomologically proper relative to `S` in dimension `≤ 0`, then so is
`(F, f ≫ g)`. -/
theorem IsCohomologicallyProperLEZero.comp_of_isIntegralHom [IsIntegralHom f]
    (hg : IsCohomologicallyProperLEZero sZ g ((etalePushforward f).obj F)) :
    IsCohomologicallyProperLEZero sZ (f ≫ g) F :=
  isCohomologicallyProperLEZero_pushforward_iff_of_isIntegralHom.mp hg

end SGA.SGA1.ExposeXIII
