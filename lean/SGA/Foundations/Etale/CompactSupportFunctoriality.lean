/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.CompactSupport
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.CompositionIsoIndependence
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ProperBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.FiniteComposition
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.InverseImageTorsion
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedUpperShriek.AdjointExistenceUnbounded

/-!
# Functoriality of `Rf_!` through the chosen compactification

`SGA.Foundations.Etale.CompactSupport` defines `Rf_! = Scheme.Hom.etaleDerivedLowerShriek f Λ`
on `D⁺(X_ét, Λ)` through a compactification of `f` chosen once and for all (Nagata, Stacks
0F41). The Stacks library proves the structure of `Rf_!` for arbitrary compactifications; this
file transports it to the chosen ones by the independence isomorphisms of Stacks 0F7I, so that
the statements of SGA 4 XVII 5.1–5.2 can be written without compactifications:

* `Scheme.Hom.etaleDerivedLowerShriekCompIso`: `R(g ∘ f)_! ≅ Rg_! ∘ Rf_!` on `D⁺_tors`
  (Stacks 0F7J), and its associativity `Scheme.Hom.etaleDerivedLowerShriekCompIso_assoc`
  (Stacks 0F7K);
* `Scheme.Hom.etaleDerivedLowerShriekIsoOfIsProper`: `Rf_! ≅ Rf_*` on `D⁺_tors` for `f` proper;
* `Scheme.Hom.etaleDerivedLowerShriekBaseChangeIso`: `g^* ∘ Rf_! ≅ Rf'_! ∘ g'^*` on `D⁺_tors` for
  a cartesian square (Stacks 0F7L);
* `Scheme.Hom.etaleDerivedLowerShriekUnbounded` and `Scheme.Hom.etaleDerivedUpperShriek`:
  `Rf_!` on the unbounded `D(X_ét, Λ)` for a torsion ring `Λ`, and its right adjoint `Rf^!`
  (Stacks 0G2C), with the adjunction `Scheme.Hom.etaleDerivedLowerShriekUpperShriekAdjunction`.

Here `D⁺_tors(X_ét, Λ)` is Stacks' full subcategory `Stacks.EtaleCohomology.isTorsionPlus Λ X` of
bounded below complexes with torsion cohomology sheaves (SGA 4 XVII 5.1.13), and `Λ : Type` as in
Stacks 0F7I.

## References

* [SGA 4, Exposé XVII, 5.1.8, 5.2.6; Exposé XVIII, 3.1.4], [Stacks Project, Tags 0F41, 0F7I,
  0F7J, 0F7K, 0F7L, 0G2C].
-/

universe u r

open CategoryTheory Stacks.EtaleCohomology

namespace AlgebraicGeometry.Scheme.Hom

attribute [local instance] HasDerivedCategory.standard

section Composition

variable {X Y Z T : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T) [CompactSpace X]
  [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y] [CompactSpace Z]
  [QuasiSeparatedSpace Z] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
  [IsSeparated g] [LocallyOfFiniteType g] [QuasiCompact g] (Λ : Type) [Ring Λ]

/-- The transitivity isomorphism `R(g ∘ f)_! ≅ Rg_! ∘ Rf_!` on `D⁺_tors(X_ét, Λ)` for separated
morphisms of finite type between quasi-compact quasi-separated schemes (Stacks 0F7J), with
`Rf_!`, `Rg_!`, `R(g ∘ f)_!` computed through the chosen compactifications. -/
noncomputable def etaleDerivedLowerShriekCompIso :
    (isTorsionPlus.{u, 0} Λ X).ι ⋙ (f ≫ g).etaleDerivedLowerShriek Λ ≅
      (isTorsionPlus.{u, 0} Λ X).ι ⋙ f.etaleDerivedLowerShriek Λ ⋙
        g.etaleDerivedLowerShriek Λ :=
  derivedLowerShriekCompIso Λ f g _ _ _

variable [CompactSpace T] [QuasiSeparatedSpace T] [IsSeparated h] [LocallyOfFiniteType h]
  [QuasiCompact h]

/-- The transitivity isomorphisms of `etaleDerivedLowerShriekCompIso` are associative
(Stacks 0F7K): the two isomorphisms `R(h ∘ g ∘ f)_! ≅ Rh_! ∘ Rg_! ∘ Rf_!` agree. -/
theorem etaleDerivedLowerShriekCompIso_assoc (K : (isTorsionPlus.{u, 0} Λ X).FullSubcategory) :
    (etaleDerivedLowerShriekCompIso f (g ≫ h) Λ).hom.app K ≫
        (etaleDerivedLowerShriekCompIso g h Λ).hom.app
          ⟨(f.etaleDerivedLowerShriek Λ).obj K.obj,
            isTorsionPlus_derivedLowerShriek_obj Λ f _ K.obj K.property⟩ =
      (etaleDerivedLowerShriekCompIso (f ≫ g) h Λ).hom.app K ≫
        (h.etaleDerivedLowerShriek Λ).map
          ((etaleDerivedLowerShriekCompIso f g Λ).hom.app K) :=
  derivedLowerShriekCompIso_assoc Λ f g h _ _ _ _ _ _ K

end Composition

section Proper

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [CompactSpace Y] [QuasiSeparatedSpace Y] [IsProper f]
  (Λ : Type) [Ring Λ]

/- With the Stacks library imported, instance search for `LocallyOfFiniteType f` from `IsProper f`
times out unless the projection is tried first. -/
attribute [local instance high] IsProper.toLocallyOfFiniteType

/-- For a proper morphism `f`, `Rf_! ≅ Rf_*` on `D⁺_tors(X_ét, Λ)`: the trivial
compactification computes `Rf_!` as `Rf_*` (Stacks' `derivedLowerShriekOfProperIso`), and
Stacks 0F7I compares it with the chosen compactification. -/
noncomputable def etaleDerivedLowerShriekIsoOfIsProper :
    (isTorsionPlus.{u, 0} Λ X).ι ⋙ f.etaleDerivedLowerShriek Λ ≅
      (isTorsionPlus.{u, 0} Λ X).ι ⋙ etaleModuleDerivedDirectImage.{u, 0} Λ f :=
  f.etaleDerivedLowerShriekIso (AlgebraicGeometry.CompactificationOf.ofProper f) Λ ≪≫
    Functor.isoWhiskerLeft _ (derivedLowerShriekOfProperIso Λ f)

end Proper

section BaseChange

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {g' : X' ⟶ X} {f' : X' ⟶ Y'}
  (sq : IsPullback g' f' f g) [CompactSpace Y] [QuasiSeparatedSpace Y] [CompactSpace Y']
  [QuasiSeparatedSpace Y'] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
  [IsSeparated f'] [LocallyOfFiniteType f'] [QuasiCompact f'] (Λ : Type) [Ring Λ]

/-- The inverse image `g'^* : D⁺_tors(X_ét, Λ) ⥤ D⁺_tors(X'_ét, Λ)`. -/
noncomputable abbrev etaleDerivedInverseImageTorsion (g' : X' ⟶ X) :
    (isTorsionPlus.{u, 0} Λ X).FullSubcategory ⥤ (isTorsionPlus.{u, 0} Λ X').FullSubcategory :=
  (isTorsionPlus.{u, 0} Λ X').lift
    ((isTorsionPlus.{u, 0} Λ X).ι ⋙ etaleModuleDerivedInverseImagePlus.{u, 0} Λ g')
    (fun K ↦ isTorsionPlus_etaleModuleDerivedInverseImagePlus_obj Λ g' K.obj K.property)

/-- Base change for `Rf_!` (Stacks 0F7L): for a cartesian square `X' = X ×_Y Y'` of
quasi-compact quasi-separated schemes with `f` separated of finite type, `g^* ∘ Rf_! ≅ Rf'_! ∘ g'^*`
on `D⁺_tors(X_ét, Λ)`, both `Rf_!` and `Rf'_!` computed through the chosen compactifications. -/
noncomputable def etaleDerivedLowerShriekBaseChangeIso :
    (isTorsionPlus.{u, 0} Λ X).ι ⋙ f.etaleDerivedLowerShriek Λ ⋙
        etaleModuleDerivedInverseImagePlus.{u, 0} Λ g ≅
      (isTorsionPlus.{u, 0} Λ X).ι ⋙ etaleModuleDerivedInverseImagePlus.{u, 0} Λ g' ⋙
        f'.etaleDerivedLowerShriek Λ :=
  derivedLowerShriekBaseChangeIso Λ sq f.chosenCompactification ≪≫
    Functor.isoWhiskerLeft (etaleDerivedInverseImageTorsion Λ g')
      (f'.etaleDerivedLowerShriekIso (f.chosenCompactification.baseChange sq) Λ).symm

end BaseChange

section Unbounded

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [CompactSpace Y] [QuasiSeparatedSpace Y] [IsSeparated f]
  [LocallyOfFiniteType f] [QuasiCompact f] (Λ : Type r) [Ring Λ]

/-- `Rf_! : D(X_ét, Λ) ⥤ D(Y_ét, Λ)` on the unbounded derived categories, through the chosen
compactification (Stacks 0F7H); for a torsion ring `Λ` it does not depend on the
compactification (Stacks 0F7I, `derivedLowerShriekUnboundedCompactificationIso`). -/
noncomputable abbrev etaleDerivedLowerShriekUnbounded :
    DerivedCategory (EtaleModules.{u, r} Λ X) ⥤ DerivedCategory (EtaleModules.{u, r} Λ Y) :=
  derivedLowerShriekUnbounded.{u, r} f f.chosenCompactification Λ

variable (hΛ : ∃ m : ℕ, 0 < m ∧ (m : Λ) = 0)

/-- `Rf^! : D(Y_ét, Λ) ⥤ D(X_ét, Λ)`, the right adjoint of `Rf_!` for a torsion ring `Λ`
(Stacks 0G2C, by Brown representability), through the chosen compactification. -/
noncomputable abbrev etaleDerivedUpperShriek :
    DerivedCategory (EtaleModules.{u, r} Λ Y) ⥤ DerivedCategory (EtaleModules.{u, r} Λ X) :=
  derivedUpperShriekUnbounded Λ f.chosenCompactification hΛ

/-- The adjunction `Rf_! ⊣ Rf^!` on the unbounded derived categories, `Λ` torsion
(Stacks 0G2C). -/
noncomputable def etaleDerivedLowerShriekUpperShriekAdjunction :
    f.etaleDerivedLowerShriekUnbounded Λ ⊣ f.etaleDerivedUpperShriek Λ hΛ :=
  derivedLowerShriekUnboundedAdjunction Λ f.chosenCompactification hΛ

end Unbounded

end AlgebraicGeometry.Scheme.Hom
