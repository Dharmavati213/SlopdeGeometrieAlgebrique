/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.ProperBaseChange
import SGA.SGA1.ExposeXIII.CohomologicalProperness

/-!
# SGA 1, Exposé XIII, 1.4 and 1.8 for sheaves of sets over an arbitrary base

XIII 1.4 for sheaves of sets: for `f : X ⟶ Y` proper, every étale sheaf of sets on `X` is
cohomologically proper for `f` in dimension `≤ 0`
(`isCohomologicallyProperLEZero_of_isProper`, `properBaseChangeStatement`). This is the proper
base change theorem for `f_*` (SGA 4 XII 5.1 (i)), which is
`AlgebraicGeometry.Scheme.isIso_etaleBaseChangeMap_of_isProper`, obtained from Axiom's Stacks
Project library ([Stacks, Tag 0A3U]). There is no hypothesis on `Y`;
`SGA.SGA1.ExposeXIII.ProperBaseChangeNoetherian` proves the case of a locally noetherian `Y` by
SGA 4's argument, from Gabber's theorem over a noetherian henselian local ring.

Consequence: XIII 1.8 for sheaves of sets in dimension `≤ 0` over an arbitrary base
(`IsCohomologicallyProperLEZero.comp_isProper`).

XIII 1.4 for sheaves of ind-finite groups (dimension `≤ 1`) and for ind-finite stacks is not
formalized.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA1.ExposeXIII

variable {S X Y Z : Scheme.{u}}

/-- XIII 1.4 for sheaves of sets: for `f : X ⟶ Y` proper, every étale sheaf of sets `F` on `X` is
cohomologically proper for `f` in dimension `≤ 0` (relative to `Y`). (SGA 1 states 1.4 for an
ind-finite stack on `X`, in dimension `≤ 1`; this is the case of a sheaf of sets, where the
statement is in dimension `≤ 0` and no finiteness is needed.) -/
theorem isCohomologicallyProperLEZero_of_isProper (f : X ⟶ Y) [IsProper f]
    (F : Sheaf X.smallEtaleTopology (Type u)) : IsCohomologicallyProperLEZero (𝟙 Y) f F :=
  fun _ _ _ _ _ _ _ _ _ hX ↦ Scheme.isIso_etaleBaseChangeMap_of_isProper hX F

/-- XIII 1.4 for sheaves of sets: `ProperBaseChangeStatement` holds. -/
theorem properBaseChangeStatement : ProperBaseChangeStatement.{u} := by
  intro X Y f _ F
  exact isCohomologicallyProperLEZero_of_isProper f F

/-- XIII 1.4 for sheaves of sets, relative to any base `S`
(`isCohomologicallyProperLEZero_of_isProper`). -/
theorem isCohomologicallyProperLEZero_of_isProper' (f : X ⟶ Y) [IsProper f]
    (F : Sheaf X.smallEtaleTopology (Type u)) (s : Y ⟶ S) :
    IsCohomologicallyProperLEZero s f F :=
  (isCohomologicallyProperLEZero_of_isProper f F).of_id s

variable {sZ : Z ⟶ S} {f : X ⟶ Y} {g : Y ⟶ Z} {F : Sheaf X.smallEtaleTopology (Type u)}

/-- XIII 1.8 for sheaves of sets, dimension `≤ 0`: if `(F, f)` is cohomologically proper relative
to `S` in dimension `≤ 0` and `g` is proper, then `(F, f ≫ g)` is cohomologically proper relative
to `S` in dimension `≤ 0`. (SGA 1 states 1.8 for an ind-finite stack `Φ` and a coherent `f`, in
dimensions `≤ -1`, `≤ 0`, `≤ 1`; this is the case of a sheaf of sets in dimension `≤ 0`, where
neither the finiteness of `Φ` nor the coherence of `f` is needed. Dimension `≤ -1` is
`IsCohomologicallyProperLENegOne.comp_of_universallyClosed`.) -/
theorem IsCohomologicallyProperLEZero.comp_isProper [IsProper g]
    (hf : IsCohomologicallyProperLEZero (g ≫ sZ) f F) :
    IsCohomologicallyProperLEZero sZ (f ≫ g) F :=
  hf.comp_of_isProper properBaseChangeStatement

end SGA.SGA1.ExposeXIII
