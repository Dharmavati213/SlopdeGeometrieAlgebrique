/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.AbelianSheaves
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.BaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.ModuleBaseChange

/-!
# SGA 4, Exposé XVII, 5.1.2: base change for `j_!`

Let `j : V → Y` be étale, for example an open immersion, and let `f : X → Y` be any morphism. Then
`f^* j_! = j'_! f'^*`, where `j'` and `f'` are the two projections of `V ×_Y X`.

Differences with SGA: étale sheaves of abelian groups or of modules, instead of sheaves on any topos.
The map `j` is étale, instead of the inclusion of an open part. The square (5.1.2.1) with `j_*`, and the uniqueness of the
isomorphism, are not proved here.
-/

universe u r

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeXVII

variable {V X Y : Scheme.{u}} (j : V ⟶ Y) [Etale j] (f : X ⟶ Y)

/-- XVII.5.1.2, existence (Stacks 03S6): `f^* j_!` is isomorphic to `j'_! f'^*`. -/
noncomputable def extensionByZeroBaseChange :
    extensionByZero.{u, 0} j ⋙ etaleAbelianInverseImage.{u, 0} f ≅
      etaleAbelianInverseImage.{u, 0} (pullback.fst j f) ⋙
        extensionByZero.{u, 0} (pullback.snd j f) :=
  (extensionByZeroBaseChangeIso.{u, 0} j f).symm

/-- XVII.5.1.2, existence (Stacks 03S6), for sheaves of modules over a ring `Λ`. -/
noncomputable def moduleExtensionByZeroBaseChange (Λ : Type r) [Ring Λ] :
    etaleModuleExtensionByZero.{u, r} Λ j ⋙ etaleModuleInverseImage.{u, r} Λ f ≅
      etaleModuleInverseImage.{u, r} Λ (pullback.fst j f) ⋙
        etaleModuleExtensionByZero.{u, r} Λ (pullback.snd j f) :=
  (etaleModuleExtensionByZeroBaseChangeIso.{u, r} Λ j f).symm

end SGA.SGA4.ExposeXVII
