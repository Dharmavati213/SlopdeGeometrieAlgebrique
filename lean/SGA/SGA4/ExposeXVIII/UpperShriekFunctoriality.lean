/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.CompactSupportFunctoriality
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.CompositionIsoUnbounded
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ProperBaseChangeUnbounded
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedTensorHom.InverseImage

/-!
# SGA 4 XVIII 3.1.12.3–3.1.14: composition and base change for `Rf^!`

`Rf^!` is the right adjoint of `Rf_!`, so every isomorphism between composites of functors `Rf_!`
gives, by uniqueness of right adjoints, an isomorphism between the composites of the `Rf^!` in the
opposite order. Formalized here, for a constant torsion ring `Λ` and on the unbounded derived
categories:

* the composition isomorphism `R(g ∘ f)_! ≅ Rg_! ∘ Rf_!` and the base change isomorphism
  `g^* ∘ Rf_! ≅ Rf'_! ∘ g'^*` for the chosen compactifications
  (`etaleDerivedLowerShriekUnboundedCompIso`, `etaleDerivedLowerShriekUnboundedBaseChangeIso`,
  Stacks 0F7J, 0F7L);
* XVIII 3.1.13 (`etaleDerivedUpperShriekCompIso`): `Rf^! ∘ Rg^! ≅ R(g ∘ f)^!`, and the cobase
  change morphism 3.1.13.2 (`etaleDerivedCobaseChange`);
* XVIII 3.1.12.3 (`etaleDerivedUpperShriekBaseChangeIso`): `Rg'_* ∘ Rf'^! ≅ Rf^! ∘ Rg_*` for a
  cartesian square (Stacks 0GLE);
* XVIII 3.1.14 b) (`etaleDerivedUpperShriekBaseChangeMap`): the base change morphism
  `g'^* ∘ Rf^! ⟶ Rf'^! ∘ g^*`, and the agreement of its two descriptions
  (`etaleDerivedUpperShriekBaseChangeMap_counit`, `etaleDerivedUpperShriekBaseChangeMap_unit`).

Differences with SGA: `Λ` is a constant ring instead of a sheaf of rings on the base (commutative
and in `Type` for base change); SGA has `Rf^!` on `D⁺`, here it is defined on all of `D`.

Missing: the cocycle condition for a composite of three morphisms in 3.1.13 (Stacks has the
associativity of the isomorphisms `R(g ∘ f)_! ≅ Rg_! ∘ Rf_!` only on `D⁺_tors`); the
compatibilities of the last paragraph of 3.1.14; the induction isomorphism 3.1.12 and its special
cases 3.1.12.1, 3.1.12.2.
-/

universe u r

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeXVIII

attribute [local instance] HasDerivedCategory.standard

section Composition

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [CompactSpace X] [QuasiSeparatedSpace X]
  [CompactSpace Y] [QuasiSeparatedSpace Y] [CompactSpace Z] [QuasiSeparatedSpace Z]
  [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated g]
  [LocallyOfFiniteType g] [QuasiCompact g] (Λ : Type r) [Ring Λ]
  (hΛ : ∃ m : ℕ, 0 < m ∧ (m : Λ) = 0)

/-- The composition isomorphism `R(g ∘ f)_! ≅ Rg_! ∘ Rf_!` on `D(X_ét, Λ)`, `Λ` a torsion ring,
through the chosen compactifications (Stacks 0F7J, second case; SGA 4 XVII 5.1.8 (a)). -/
noncomputable def etaleDerivedLowerShriekUnboundedCompIso :
    (f ≫ g).etaleDerivedLowerShriekUnbounded Λ ≅
      f.etaleDerivedLowerShriekUnbounded Λ ⋙ g.etaleDerivedLowerShriekUnbounded Λ :=
  derivedLowerShriekUnboundedCompIso.{u, r} Λ hΛ f g _ _ _

/-- XVIII.3.1.13 (3.1.13.1): for `f : X ⟶ Y` and `g : Y ⟶ Z` separated of finite type between
quasi-compact quasi-separated schemes and a torsion ring `Λ`, `Rf^! ∘ Rg^! ≅ R(g ∘ f)^!`: the
transpose of the composition isomorphism of the `Rf_!`. SGA has a sheaf of torsion rings on a base
scheme and works on `D⁺`; here `Λ` is a constant ring and the isomorphism is on `D(Z_ét, Λ)`. The
cocycle condition for three morphisms is not proved. -/
noncomputable def etaleDerivedUpperShriekCompIso :
    g.etaleDerivedUpperShriek Λ hΛ ⋙ f.etaleDerivedUpperShriek Λ hΛ ≅
      (f ≫ g).etaleDerivedUpperShriek Λ hΛ :=
  conjugateIsoEquiv
    ((f.etaleDerivedLowerShriekUpperShriekAdjunction Λ hΛ).comp
      (g.etaleDerivedLowerShriekUpperShriekAdjunction Λ hΛ))
    ((f ≫ g).etaleDerivedLowerShriekUpperShriekAdjunction Λ hΛ)
    (etaleDerivedLowerShriekUnboundedCompIso f g Λ hΛ)

/-- The composition isomorphism of 3.1.13 is the transpose of the one of `Rf_!`: it is compatible
with the counits `Rf_! Rf^! → id`. -/
theorem etaleDerivedUpperShriekCompIso_counit
    (K : DerivedCategory (EtaleModules.{u, r} Λ Z)) :
    ((f ≫ g).etaleDerivedLowerShriekUnbounded Λ).map
        ((etaleDerivedUpperShriekCompIso f g Λ hΛ).hom.app K) ≫
      ((f ≫ g).etaleDerivedLowerShriekUpperShriekAdjunction Λ hΛ).counit.app K =
    (etaleDerivedLowerShriekUnboundedCompIso f g Λ hΛ).hom.app _ ≫
      ((f.etaleDerivedLowerShriekUpperShriekAdjunction Λ hΛ).comp
        (g.etaleDerivedLowerShriekUpperShriekAdjunction Λ hΛ)).counit.app K :=
  conjugateEquiv_counit _ _ (etaleDerivedLowerShriekUnboundedCompIso f g Λ hΛ).hom K

end Composition

section CobaseChange

variable {X X' S S' : Scheme.{u}} (f : X ⟶ S) (g : X' ⟶ X) (f' : X' ⟶ S') (g' : S' ⟶ S)
  (comm : f' ≫ g' = g ≫ f) [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace X']
  [QuasiSeparatedSpace X'] [CompactSpace S] [QuasiSeparatedSpace S] [CompactSpace S']
  [QuasiSeparatedSpace S'] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
  [IsSeparated g] [LocallyOfFiniteType g] [QuasiCompact g] [IsSeparated f']
  [LocallyOfFiniteType f'] [QuasiCompact f'] [IsSeparated g'] [LocallyOfFiniteType g']
  [QuasiCompact g'] (Λ : Type r) [Ring Λ] (hΛ : ∃ m : ℕ, 0 < m ∧ (m : Λ) = 0)

/-- For a commutative square `g' ∘ f' = f ∘ g` of separated morphisms of finite type,
`Rg'_! ∘ Rf'_! ≅ Rf_! ∘ Rg_!`: both are `R(g' ∘ f')_! = R(f ∘ g)_!`. -/
noncomputable def etaleDerivedLowerShriekUnboundedSquareIso :
    f'.etaleDerivedLowerShriekUnbounded Λ ⋙ g'.etaleDerivedLowerShriekUnbounded Λ ≅
      g.etaleDerivedLowerShriekUnbounded Λ ⋙ f.etaleDerivedLowerShriekUnbounded Λ :=
  (etaleDerivedLowerShriekUnboundedCompIso f' g' Λ hΛ).symm ≪≫
    eqToIso (by simp only [comm]) ≪≫
    etaleDerivedLowerShriekUnboundedCompIso g f Λ hΛ

/-- XVIII.3.1.13.2: for a commutative square `g' ∘ f' = f ∘ g` of separated morphisms of finite type
between quasi-compact quasi-separated schemes, the cobase change morphism
`Rf'_! ∘ Rg^! ⟶ Rg'^! ∘ Rf_!`, mate of `Rg'_! ∘ Rf'_! ≅ Rf_! ∘ Rg_!`. (SGA prints `Rg^!` on both
sides.) Constant torsion ring `Λ`, unbounded derived categories. -/
noncomputable def etaleDerivedCobaseChange :
    g.etaleDerivedUpperShriek Λ hΛ ⋙ f'.etaleDerivedLowerShriekUnbounded Λ ⟶
      f.etaleDerivedLowerShriekUnbounded Λ ⋙ g'.etaleDerivedUpperShriek Λ hΛ :=
  (mateEquiv (g.etaleDerivedLowerShriekUpperShriekAdjunction Λ hΛ)
    (g'.etaleDerivedLowerShriekUpperShriekAdjunction Λ hΛ)
    (TwoSquare.mk _ _ _ _ (etaleDerivedLowerShriekUnboundedSquareIso f g f' g' comm Λ hΛ).hom)
    ).natTrans

end CobaseChange

section BaseChange

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {g' : X' ⟶ X} {f' : X' ⟶ Y'}
  (sq : IsPullback g' f' f g) [CompactSpace Y] [QuasiSeparatedSpace Y] [CompactSpace Y']
  [QuasiSeparatedSpace Y'] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
  [IsSeparated f'] [LocallyOfFiniteType f'] [QuasiCompact f'] (Λ : Type) [CommRing Λ]
  (hΛ : ∃ m : ℕ, 0 < m ∧ (m : Λ) = 0)

/-- The base change isomorphism `g^* ∘ Rf_! ≅ Rf'_! ∘ g'^*` on `D(X_ét, Λ)` for a cartesian square,
`Λ` commutative and torsion, through the chosen compactifications (Stacks 0F7L, unbounded case;
SGA 4 XVII 5.2.6, XVIII 3.1.14.1). -/
noncomputable def etaleDerivedLowerShriekUnboundedBaseChangeIso :
    f.etaleDerivedLowerShriekUnbounded Λ ⋙ etaleModuleDerivedInverseImage.{u, 0} Λ g ≅
      etaleModuleDerivedInverseImage.{u, 0} Λ g' ⋙ f'.etaleDerivedLowerShriekUnbounded Λ :=
  derivedLowerShriekUnboundedBaseChangeIso Λ hΛ sq f.chosenCompactification ≪≫
    Functor.isoWhiskerLeft _ (derivedLowerShriekUnboundedCompactificationIsoUniv.{u, 0} f'
      (f.chosenCompactification.baseChange sq) f'.chosenCompactification Λ hΛ)

/-- XVIII.3.1.12.3 (also 3.1.14 a); Stacks 0GLE): for a cartesian square with `f` separated of
finite type and quasi-compact quasi-separated bases, `Rg'_* ∘ Rf'^! ≅ Rf^! ∘ Rg_*`, the transpose of
`g^* ∘ Rf_! ≅ Rf'_! ∘ g'^*`. SGA has a sheaf of torsion rings on the base and works on `D⁺`; here
`Λ : Type` is a constant commutative torsion ring and the isomorphism is on `D(Y'_ét, Λ)`. -/
noncomputable def etaleDerivedUpperShriekBaseChangeIso :
    f'.etaleDerivedUpperShriek Λ hΛ ⋙ etaleModuleDerivedDirectImageUnbounded.{u, 0} Λ g' ≅
      etaleModuleDerivedDirectImageUnbounded.{u, 0} Λ g ⋙ f.etaleDerivedUpperShriek Λ hΛ :=
  conjugateIsoEquiv
    ((etaleModuleDerivedInverseImageAdj.{u, 0} Λ g').comp
      (f'.etaleDerivedLowerShriekUpperShriekAdjunction Λ hΛ))
    ((f.etaleDerivedLowerShriekUpperShriekAdjunction Λ hΛ).comp
      (etaleModuleDerivedInverseImageAdj.{u, 0} Λ g))
    (etaleDerivedLowerShriekUnboundedBaseChangeIso sq Λ hΛ)

/-- XVIII.3.1.14 b) (3.1.14.2): the base change morphism `g'^* ∘ Rf^! ⟶ Rf'^! ∘ g^*` of a cartesian
square, defined by the first of SGA's two descriptions: it is adjoint to the composite
`Rf'_! g'^* Rf^! ≅ g^* Rf_! Rf^! → g^*`. Same hypotheses as
`etaleDerivedUpperShriekBaseChangeIso`. -/
noncomputable def etaleDerivedUpperShriekBaseChangeMap :
    f.etaleDerivedUpperShriek Λ hΛ ⋙ etaleModuleDerivedInverseImage.{u, 0} Λ g' ⟶
      etaleModuleDerivedInverseImage.{u, 0} Λ g ⋙ f'.etaleDerivedUpperShriek Λ hΛ :=
  (mateEquiv (f.etaleDerivedLowerShriekUpperShriekAdjunction Λ hΛ)
    (f'.etaleDerivedLowerShriekUpperShriekAdjunction Λ hΛ)
    (TwoSquare.mk _ _ _ _ (etaleDerivedLowerShriekUnboundedBaseChangeIso sq Λ hΛ).inv)).natTrans

/-- XVIII.3.1.14 b), first description of the base change morphism: the morphism adjoint to
`g'^* Rf^! K ⟶ Rf'^! g^* K` is the composite `Rf'_! g'^* Rf^! K ≅ g^* Rf_! Rf^! K → g^* K`. -/
theorem etaleDerivedUpperShriekBaseChangeMap_counit
    (K : DerivedCategory (EtaleModules.{u, 0} Λ Y)) :
    (f'.etaleDerivedLowerShriekUnbounded Λ).map
        ((etaleDerivedUpperShriekBaseChangeMap sq Λ hΛ).app K) ≫
      (f'.etaleDerivedLowerShriekUpperShriekAdjunction Λ hΛ).counit.app _ =
    (etaleDerivedLowerShriekUnboundedBaseChangeIso sq Λ hΛ).inv.app _ ≫
      (etaleModuleDerivedInverseImage.{u, 0} Λ g).map
        ((f.etaleDerivedLowerShriekUpperShriekAdjunction Λ hΛ).counit.app K) :=
  mateEquiv_counit (f.etaleDerivedLowerShriekUpperShriekAdjunction Λ hΛ)
    (f'.etaleDerivedLowerShriekUpperShriekAdjunction Λ hΛ)
    (TwoSquare.mk _ _ _ _ (etaleDerivedLowerShriekUnboundedBaseChangeIso sq Λ hΛ).inv) K

/-- XVIII.3.1.14 b), second description of the base change morphism: the morphism adjoint to
`g'^* Rf^! K ⟶ Rf'^! g^* K` is the composite `Rf^! K → Rf^! Rg_* g^* K ≅ Rg'_* Rf'^! g^* K`, the
isomorphism being that of 3.1.12.3. -/
theorem etaleDerivedUpperShriekBaseChangeMap_unit
    (K : DerivedCategory (EtaleModules.{u, 0} Λ Y)) :
    (etaleModuleDerivedInverseImageAdj.{u, 0} Λ g').unit.app _ ≫
      (etaleModuleDerivedDirectImageUnbounded.{u, 0} Λ g').map
        ((etaleDerivedUpperShriekBaseChangeMap sq Λ hΛ).app K) =
    (f.etaleDerivedUpperShriek Λ hΛ).map
        ((etaleModuleDerivedInverseImageAdj.{u, 0} Λ g).unit.app K) ≫
      (etaleDerivedUpperShriekBaseChangeIso sq Λ hΛ).inv.app
        ((etaleModuleDerivedInverseImage.{u, 0} Λ g).obj K) := by
  have h := iterated_mateEquiv_conjugateEquiv
    (f.etaleDerivedLowerShriekUpperShriekAdjunction Λ hΛ)
    (f'.etaleDerivedLowerShriekUpperShriekAdjunction Λ hΛ)
    (etaleModuleDerivedInverseImageAdj.{u, 0} Λ g') (etaleModuleDerivedInverseImageAdj.{u, 0} Λ g)
    (TwoSquare.mk _ _ _ _ (etaleDerivedLowerShriekUnboundedBaseChangeIso sq Λ hΛ).inv)
  have h' := unit_mateEquiv (etaleModuleDerivedInverseImageAdj.{u, 0} Λ g)
    (etaleModuleDerivedInverseImageAdj.{u, 0} Λ g')
    (mateEquiv (f.etaleDerivedLowerShriekUpperShriekAdjunction Λ hΛ)
      (f'.etaleDerivedLowerShriekUpperShriekAdjunction Λ hΛ)
      (TwoSquare.mk _ _ _ _ (etaleDerivedLowerShriekUnboundedBaseChangeIso sq Λ hΛ).inv)) K
  refine h'.symm.trans ?_
  exact congrArg _ (congrArg (fun t ↦ NatTrans.app t _) h)

end BaseChange

end SGA.SGA4.ExposeXVIII
