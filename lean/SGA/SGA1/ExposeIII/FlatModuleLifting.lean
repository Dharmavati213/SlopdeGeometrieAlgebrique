/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.Deformation.RingedSpaceThickening.CartesianStrict
import StacksFrontier.Deformation.RingedSpaceThickening.FlatModuleDeformation

/-!
# SGA 1, III.7.1: lifting flat modules along a first-order thickening

III.7.1 gives an obstruction in `H²` to extending a locally free sheaf `ℰ` on `Xₙ` to a locally free
sheaf on `Xₙ₊₁`, and says that the extensions form a principal homogeneous space under `H¹`.

Here `i : X ⟶ X'` is any first-order thickening of ringed spaces, with ideal `𝓘`, and `ℰ` is a flat
`𝒪_X`-module (a locally free sheaf is flat). We consider the flat extensions of `ℰ` to `X'`:

* `flatModuleObstruction`: the obstruction, in `Ext²(ℰ, i^*𝓘 ⊗ ℰ)`;
* `nonempty_flatLift_iff_flatModuleObstruction_eq_zero`: it is zero iff a flat extension exists;
* `flatLift_isPrincipalHomogeneous`: the classes of flat extensions form a principal homogeneous
  space under `Ext¹(ℰ, i^*𝓘 ⊗ ℰ)`.

This is the Stacks Project, Tag 08VR, with base `i : X ⟶ X'` itself (`idThickening`), so that "flat
over the base" means "flat".

Not done: if `ℰ` is locally free of finite rank, so is every flat extension of it, and
`Ext^q(ℰ, i^*𝓘 ⊗ ℰ)` is SGA's `H^q(X₀, 𝒢)`, where `𝒢 = ℋom(ℰ₀, ℰ₀) ⊗ gr^{n+1}`.
-/

universe u w w'

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.RingedSpaceThickening
open AlgebraicGeometry.RingedSpaceThickening.FlatModuleDeformation

namespace SGA.SGA1.ExposeIII

variable {X X' : RingedSpace.{u, u}} (i : X ⟶ X')

/-- The thickening `i : X ⟶ X'`, as a morphism of thickenings to itself. -/
noncomputable def idThickening (hi : IsThickening i) : MorphismOfThickenings.{u} where
  X := X
  X' := X'
  S := X
  S' := X'
  i := i
  t := i
  f := 𝟙 X
  f' := 𝟙 X'
  i_isThickening := hi
  t_isThickening := hi
  comm := by rw [Category.comp_id, Category.id_comp]

lemma isStrict_idThickening (hi : IsThickening i) : (idThickening i hi).IsStrict := by
  have : IsIso (idThickening i hi).f := inferInstanceAs (IsIso (𝟙 X))
  have : IsIso (idThickening i hi).f' := inferInstanceAs (IsIso (𝟙 X'))
  exact MorphismOfThickenings.isStrict_of_isPullback _
    (IsPullback.of_vert_isIso ⟨(idThickening i hi).comm⟩)

/-- The identity of a ringed space is flat. -/
lemma isFlat_id (X : RingedSpace.{u, u}) : AlgebraicGeometry.IsFlat (𝟙 X) := by
  intro x
  have h : (𝟙 X : X ⟶ X).hom.stalkMap x = 𝟙 _ :=
    PresheafedSpace.stalkMap.id X.toPresheafedSpace x
  change ((𝟙 X : X ⟶ X).hom.stalkMap x).hom.Flat
  rw [h]
  exact RingHom.Flat.id _

variable (hi : IsFirstOrderThickening i)
  [HasExt.{w} (SheafOfModules.{u} (structureSheafRing (idThickening i hi.1).X))]

section

variable [HasDerivedCategory.{w'} (SheafOfModules.{u} (structureSheafRing (idThickening i hi.1).X))]

/-- III.7.1: the obstruction, in `Ext²(ℰ, i^*𝓘 ⊗ ℰ)`, to extending an `𝒪_X`-module `ℰ` to a flat
`𝒪_{X'}`-module. -/
noncomputable def flatModuleObstruction
    (E : SheafOfModules.{u} (structureSheafRing (idThickening i hi.1).X)) :
    Abelian.Ext.{w} E (baseIdealTensor (idThickening i hi.1) E) 2 :=
  flatDeformationObstruction (idThickening i hi.1) hi
    (isIso_baseToSourceIdeal_of_isFlat _ (isStrict_idThickening i hi.1) (isFlat_id X')) E

/-- III.7.1, existence, for flat modules: a flat `𝒪_X`-module `ℰ` extends to a flat `𝒪_{X'}`-module
if and only if its obstruction in `Ext²(ℰ, i^*𝓘 ⊗ ℰ)` is zero.

SGA: `ℰ` and its extension are locally free, and the obstruction is in `H²(X₀, 𝒢)`. -/
theorem nonempty_flatLift_iff_flatModuleObstruction_eq_zero
    (E : SheafOfModules.{u} (structureSheafRing (idThickening i hi.1).X))
    (hE : AlgebraicGeometry.IsFlatOver (idThickening i hi.1).f E) :
    Nonempty (FlatLift (idThickening i hi.1) E) ↔ flatModuleObstruction i hi E = 0 :=
  nonempty_flatLift_iff_flatDeformationObstruction_eq_zero (idThickening i hi.1) hi hi
    (isStrict_idThickening i hi.1) (isFlat_id X') E hE

end

variable [HasExt.{w} (SheafOfModules.{u} (structureSheafRing (idThickening i hi.1).X'))]

/-- III.7.1, uniqueness, for flat modules: the classes of flat extensions of a flat `𝒪_X`-module `ℰ`
form a principal homogeneous space under `Ext¹(ℰ, i^*𝓘 ⊗ ℰ)`: the difference of two classes is
additive, and for every class `b` the map `a ↦ a - b` is a bijection onto `Ext¹`.

SGA: `ℰ` and its extensions are locally free, and the group is `H¹(X₀, 𝒢)`. -/
theorem flatLift_isPrincipalHomogeneous
    {E : SheafOfModules.{u} (structureSheafRing (idThickening i hi.1).X)}
    (hE : AlgebraicGeometry.IsFlatOver (idThickening i hi.1).f E) :
    (∀ a b c : FlatLiftClass (idThickening i hi.1) E,
      flatLiftClassDifferenceBase (idThickening i hi.1) hi (isStrict_idThickening i hi.1)
          (isIso_baseToSourceIdeal_of_isFlat _ (isStrict_idThickening i hi.1) (isFlat_id X'))
          E a b +
        flatLiftClassDifferenceBase (idThickening i hi.1) hi (isStrict_idThickening i hi.1)
          (isIso_baseToSourceIdeal_of_isFlat _ (isStrict_idThickening i hi.1) (isFlat_id X'))
          E b c =
        flatLiftClassDifferenceBase (idThickening i hi.1) hi (isStrict_idThickening i hi.1)
          (isIso_baseToSourceIdeal_of_isFlat _ (isStrict_idThickening i hi.1) (isFlat_id X'))
          E a c) ∧
      ∀ b : FlatLiftClass (idThickening i hi.1) E, Function.Bijective
        fun a ↦ flatLiftClassDifferenceBase (idThickening i hi.1) hi
          (isStrict_idThickening i hi.1)
          (isIso_baseToSourceIdeal_of_isFlat _ (isStrict_idThickening i hi.1) (isFlat_id X'))
          E a b :=
  flatLiftClassDifferenceBase_isPrincipalHomogeneous (idThickening i hi.1) hi hi
    (isStrict_idThickening i hi.1) (isFlat_id X') hE

end SGA.SGA1.ExposeIII
