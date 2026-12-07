/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.StacksComparison
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.IntegralPushforwardBaseChangeLimitUnconditional
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.FiniteBaseChangeSiteTransfer
import StacksFrontier.AlgebraicGeometry.Topologies.Etale.Existence

/-!
# Base change for integral morphisms and étale sheaves of sets

For a cartesian square
```
X' --h--> X
|f'       |f
Y' --g--> Y
```
with `f` integral, the base change morphism `g^* f_* F ⟶ f'_* h^* F` is an isomorphism for every
étale sheaf of sets `F` on `X` (`Scheme.isIso_etaleBaseChangeMap_of_isIntegralHom`). This is
SGA 4 VIII 5.6 and [Stacks, Tag 0EYP].

The theorem is proved in Axiom's Stacks Project library
(`AlgebraicGeometry.isIso_smallEtaleBaseChangeNatTrans_of_isPullback_of_isIntegralHom`), for
sheaves with values in `Type (u + 1)` on the small étale sites of bounded size of a big étale site
containing the square. We transport it: to mathlib's small étale sites by
`AlgebraicGeometry.SmallEtale.isIso_mateEquiv_symm_unboundedBaseChangeMate_of_isIso`, and to
sheaves with values in `Type u` by `Scheme.isIso_etaleBaseChangeMap_app_iff_ulift`
(`Scheme.isIso_etaleBaseChangeMap_app_of_bigEtaleSite`).

## References

* [SGA 4, Exposé VIII, 5.6][sga4]
* [Stacks Project, Tag 0EYP](https://stacks.math.columbia.edu/tag/0EYP)
-/

universe u

open CategoryTheory Limits

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.Scheme

section Comp'

variable {X Y Z : Scheme.{u}}

/-- The identification of a composite of direct images with the direct image along a named
composite, in the Stacks library, in terms of `etalePushforwardSuccComp`. -/
lemma sheafPushforwardContinuousComp'_smallEtaleBaseChangeComp' (k : X ⟶ Y) (l : Y ⟶ Z)
    (Q : X ⟶ Z) (hQ : Q = k ≫ l) :
    Functor.sheafPushforwardContinuousComp'
        (Stacks.EtaleCohomology.smallEtaleBaseChangeComp' k l Q hQ).symm
        (Type (u + 1)) Z.smallEtaleTopology Y.smallEtaleTopology X.smallEtaleTopology =
      (etalePushforwardSuccComp k l).symm ≪≫
        eqToIso (congrArg (fun m : X ⟶ Z ↦ etalePushforwardSucc m) hQ.symm) := by
  subst hQ
  have h : Stacks.EtaleCohomology.smallEtaleBaseChangeComp' k l (k ≫ l) rfl =
      Etale.pullbackComp k l :=
    Iso.ext (by simp [Stacks.EtaleCohomology.smallEtaleBaseChangeComp']; rfl)
  rw [h]
  ext F : 3
  simp
  rfl

variable {X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {h : X' ⟶ X} {f' : X' ⟶ Y'}

/-- The 2-cell of direct images attached in the Stacks library to a commutative square with a
named diagonal `P` is `etalePushforwardSuccComparison`. -/
lemma sheafPushforwardContinuousComp'_hom_inv (P : X' ⟶ Y) (hP₁ : P = h ≫ f)
    (hP₂ : P = f' ≫ g) :
    (Functor.sheafPushforwardContinuousComp'
        (Stacks.EtaleCohomology.smallEtaleBaseChangeComp' h f P hP₁).symm
        (Type (u + 1)) Y.smallEtaleTopology X.smallEtaleTopology X'.smallEtaleTopology).hom ≫
      (Functor.sheafPushforwardContinuousComp'
        (Stacks.EtaleCohomology.smallEtaleBaseChangeComp' f' g P hP₂).symm
        (Type (u + 1)) Y.smallEtaleTopology Y'.smallEtaleTopology X'.smallEtaleTopology).inv =
      (etalePushforwardSuccComparison (hP₁.symm.trans hP₂)).natTrans := by
  rw [etalePushforwardSuccComparison_eq, sheafPushforwardContinuousComp'_smallEtaleBaseChangeComp',
    sheafPushforwardContinuousComp'_smallEtaleBaseChangeComp']
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, eqToIso.hom, eqToIso.inv,
    Category.assoc, eqToHom_trans_assoc]

end Comp'

section BigEtaleSite

variable (B : BigEtaleSite.{u}) {X' X Y' Y : B.Scheme} (h : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y)
  (g : Y' ⟶ Y)

/-- The 2-cell of direct images on mathlib's small étale sites attached to a commutative square of
a big étale site in the Stacks library is `etalePushforwardSuccComparison`. -/
lemma unboundedBaseChangeMate_natTrans (hc : h ≫ f = f' ≫ g)
    (w : B.inclusion.map h ≫ B.inclusion.map f = B.inclusion.map f' ≫ B.inclusion.map g) :
    (AlgebraicGeometry.SmallEtale.unboundedBaseChangeMate B (Type (u + 1)) f g h f' (h ≫ f) rfl
      hc.symm).natTrans = (etalePushforwardSuccComparison w).natTrans :=
  sheafPushforwardContinuousComp'_hom_inv (B.inclusion.map (h ≫ f)) (B.inclusion.map_comp h f)
    ((congrArg B.inclusion.map hc).trans (B.inclusion.map_comp f' g))

/-- If the base change map of a commutative square of a big étale site, for sheaves of sets with
values in `Type (u + 1)` on the small étale sites of bounded size, is an isomorphism, then the
base change morphism `g^* f_* F ⟶ f'_* h^* F` is an isomorphism for every étale sheaf of sets `F`
with values in `Type u`. -/
theorem isIso_etaleBaseChangeMap_app_of_bigEtaleSite (hc : h ≫ f = f' ≫ g)
    (hall : ∀ G, IsIso ((smallEtaleBaseChangeNatTrans B h f' f g hc).app G))
    (w : B.inclusion.map h ≫ B.inclusion.map f = B.inclusion.map f' ≫ B.inclusion.map g)
    (F : Sheaf X.obj.smallEtaleTopology (Type u)) :
    IsIso ((etaleBaseChangeMap w).app F) := by
  have key := AlgebraicGeometry.SmallEtale.isIso_mateEquiv_symm_unboundedBaseChangeMate_of_isIso
    B f g h f' hc hall (h ≫ f) rfl hc.symm (etaleAdjunctionSucc (B.inclusion.map g))
    (etaleAdjunctionSucc (B.inclusion.map h))
  rw [isIso_etaleBaseChangeMap_app_iff_ulift w (etaleAdjunctionSucc (B.inclusion.map h))
    (etaleAdjunctionSucc (B.inclusion.map g)) F]
  have h₁ : AlgebraicGeometry.SmallEtale.unboundedBaseChangeMate B (Type (u + 1)) f g h f'
      (h ≫ f) rfl hc.symm = etalePushforwardSuccComparison w :=
    unboundedBaseChangeMate_natTrans B h f' f g hc w
  rw [h₁] at key
  exact NatIso.isIso_app_of_isIso _ _

end BigEtaleSite

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {h : X' ⟶ X} {f' : X' ⟶ Y'}

/-- A commutative square of schemes lies in a big étale site (in the sense of the Stacks
library). -/
lemma exists_bigEtaleSite_contains (X' X Y' Y : Scheme.{u}) :
    ∃ B : BigEtaleSite.{u}, B.Contains X' ∧ B.Contains X ∧ B.Contains Y' ∧ B.Contains Y := by
  have := small_single.{u} Y
  have : Small.{u} ({X', X, Y', Y} : Set Scheme.{u}) := inferInstance
  refine ⟨BigEtaleSite.ofSet ({X', X, Y', Y} : Set Scheme.{u}), ?_, ?_, ?_, ?_⟩ <;>
    exact BigEtaleSite.contains_ofSet _ (by simp)

/-- **Base change for integral morphisms** (SGA 4 VIII 5.6, [Stacks, Tag 0EYP]): for a cartesian
square `X' = X ×_Y Y'` with `f : X ⟶ Y` integral, the base change morphism
`g^* f_* F ⟶ f'_* h^* F` is an isomorphism for every étale sheaf of sets `F` on `X`. -/
theorem isIso_etaleBaseChangeMap_of_isIntegralHom (hsq : IsPullback h f' f g) [IsIntegralHom f]
    (F : Sheaf X.smallEtaleTopology (Type u)) :
    IsIso ((etaleBaseChangeMap hsq.w).app F) := by
  obtain ⟨B, hX', hX, hY', hY⟩ := exists_bigEtaleSite_contains X' X Y' Y
  let bh : B.obj X' hX' ⟶ B.obj X hX := ObjectProperty.homMk h
  let bf' : B.obj X' hX' ⟶ B.obj Y' hY' := ObjectProperty.homMk f'
  let bf : B.obj X hX ⟶ B.obj Y hY := ObjectProperty.homMk f
  let bg : B.obj Y' hY' ⟶ B.obj Y hY := ObjectProperty.homMk g
  have hc : bh ≫ bf = bf' ≫ bg := ObjectProperty.hom_ext _ hsq.w
  have : IsIntegralHom (B.inclusion.map bf) := inferInstanceAs (IsIntegralHom f)
  have hiso : IsIso (smallEtaleBaseChangeNatTrans B bh bf' bf bg hc) :=
    isIso_smallEtaleBaseChangeNatTrans_of_isPullback_of_isIntegralHom B bh bf' bf bg hsq hc
  exact isIso_etaleBaseChangeMap_app_of_bigEtaleSite B bh bf' bf bg hc
    (fun G ↦ NatIso.isIso_app_of_isIso _ G) hsq.w F

end AlgebraicGeometry.Scheme
