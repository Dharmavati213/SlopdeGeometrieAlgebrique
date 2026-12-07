/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.UniverseLift
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.PushforwardBaseChange

/-!
# Comparison with the base change maps of the Stacks library

Axiom's Stacks Project library states its base change theorems for étale sheaves of sets on
mathlib's small étale site with values in `Type (u + 1)` (or larger), for the base change functor
`Stacks.EtaleCohomology.smallEtaleBaseChange` and with the 2-cell of direct images written as
`(h_* ⋙ f_*) ≅ (h ≫ f)_* = (f' ≫ g)_* ≅ (f'_* ⋙ g_*)`. This file identifies these data with
those of `SGA.Foundations.Etale.BaseChange` and `SGA.Foundations.Etale.UniverseLift`:

* `Scheme.smallEtaleBaseChange_eq`: the base change functor is `Scheme.Etale.pullback`;
* `Scheme.smallEtalePushforwardCompIso_hom_eqToHom_inv`: the 2-cell is
  `Scheme.etalePushforwardSuccComparison`;
* `Scheme.isIso_etaleBaseChangeMap_app_iff_smallEtaleSetBaseChange`: the base change morphism
  `g^* f_* F ⟶ f'_* h^* F` of a `Type u` valued sheaf `F` is an isomorphism if and only if the base
  change map `Stacks.EtaleCohomology.smallEtaleSetBaseChange` of the Stacks library is an
  isomorphism on `ULift F`.

So a base change theorem of the Stacks library for sheaves of sets with values in `Type (u + 1)`
gives the same theorem for `Scheme.etaleBaseChangeMap`; see
`SGA.Foundations.Etale.ProperBaseChange`. For theorems stated on the small étale sites of bounded
size of a big étale site, see `SGA.Foundations.Etale.IntegralBaseChange`.
-/

universe u

open CategoryTheory Limits

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.Scheme

-- The names of the Stacks library are written in full: inside the namespace `AlgebraicGeometry`,
-- `smallEtaleBaseChange` could also be `AlgebraicGeometry.smallEtaleBaseChange` (base change of
-- the small étale sites of bounded size), depending on the imports.

variable {X Y X' Y' : Scheme.{u}}

/-- The base change functor of small étale sites of the Stacks library is
`Scheme.Etale.pullback`. -/
lemma smallEtaleBaseChange_eq (f : X ⟶ Y) :
    Stacks.EtaleCohomology.smallEtaleBaseChange f = Etale.pullback f :=
  rfl

/-- The composition isomorphism of direct images of the Stacks library is the inverse of
`etalePushforwardSuccComp`. -/
lemma smallEtalePushforwardCompIso_eq (h : X' ⟶ X) (f : X ⟶ Y) :
    Stacks.EtaleCohomology.smallEtalePushforwardCompIso.{u, 0} h f =
      (etalePushforwardSuccComp h f).symm :=
  rfl

variable {f : X ⟶ Y} {g : Y' ⟶ Y} {h : X' ⟶ X} {f' : X' ⟶ Y'}

/-- The 2-cell of direct images whose mate is the base change map of the Stacks library is
`etalePushforwardSuccComparison`. -/
lemma smallEtalePushforwardCompIso_hom_eqToHom_inv (w : h ≫ f = f' ≫ g) :
    (Stacks.EtaleCohomology.smallEtalePushforwardCompIso.{u, 0} h f).hom ≫
      (eqToIso (congrArg (fun k : X' ⟶ Y ↦
        (Stacks.EtaleCohomology.smallEtaleBaseChange k).sheafPushforwardContinuous
          (Type (u + 1)) (smallEtaleTopology Y) (smallEtaleTopology X')) w)).hom ≫
      (Stacks.EtaleCohomology.smallEtalePushforwardCompIso.{u, 0} f' g).inv =
    (etalePushforwardSuccComparison w).natTrans := by
  rw [etalePushforwardSuccComparison_eq, smallEtalePushforwardCompIso_eq,
    smallEtalePushforwardCompIso_eq]
  rfl

/-- The base change map `Stacks.EtaleCohomology.smallEtaleSetBaseChange` of the Stacks library is
the mate of `etalePushforwardSuccComparison`. -/
lemma smallEtaleSetBaseChange_eq (w : h ≫ f = f' ≫ g) :
    Stacks.EtaleCohomology.smallEtaleSetBaseChange.{u, 0} h f' f g w =
      ((mateEquiv (Stacks.EtaleCohomology.smallEtaleInverseImageAdjunction.{u, 0} h)
        (Stacks.EtaleCohomology.smallEtaleInverseImageAdjunction.{u, 0} g)).symm
          (etalePushforwardSuccComparison w)).natTrans := by
  have h₁ : etalePushforwardSuccComparison w = TwoSquare.mk _ _ _ _
      ((Stacks.EtaleCohomology.smallEtalePushforwardCompIso.{u, 0} h f).hom ≫
        (eqToIso (congrArg (fun k : X' ⟶ Y ↦
          (Stacks.EtaleCohomology.smallEtaleBaseChange k).sheafPushforwardContinuous
            (Type (u + 1)) (smallEtaleTopology Y) (smallEtaleTopology X')) w)).hom ≫
        (Stacks.EtaleCohomology.smallEtalePushforwardCompIso.{u, 0} f' g).inv) :=
    (smallEtalePushforwardCompIso_hom_eqToHom_inv w).symm
  rw [h₁]
  rfl

/-- The base change morphism `g^* f_* F ⟶ f'_* h^* F` of a `Type u` valued étale sheaf `F` is an
isomorphism if and only if the base change map of the Stacks library is an isomorphism on
`ULift F`. -/
theorem isIso_etaleBaseChangeMap_app_iff_smallEtaleSetBaseChange (w : h ≫ f = f' ≫ g)
    (F : Sheaf X.smallEtaleTopology (Type u)) :
    IsIso ((etaleBaseChangeMap w).app F) ↔
      IsIso ((Stacks.EtaleCohomology.smallEtaleSetBaseChange.{u, 0} h f' f g w).app
        ((etaleSheafULift X).obj F)) := by
  rw [isIso_etaleBaseChangeMap_app_iff_ulift w
    (Stacks.EtaleCohomology.smallEtaleInverseImageAdjunction.{u, 0} h)
    (Stacks.EtaleCohomology.smallEtaleInverseImageAdjunction.{u, 0} g) F,
    smallEtaleSetBaseChange_eq w]
  exact Iff.rfl

end AlgebraicGeometry.Scheme
