/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.CategoryTheory.Sites.GlobalSections.BaseChangeComposition

/-!
# SGA 4 XII 4.4 in degree 0: composition of base change morphisms

A morphism of topoi `f` is an adjunction `f^* ⊣ f_*`. For a square with `f, f'` vertical and
`g, g'` horizontal, and a 2-cell `f'^* g^* ⟶ g'^* f^*` (an isomorphism for a cartesian square of
schemes), the base change morphism `φ_g : g^* f_* ⟶ f'_* g'^*` (XII 4.2 for `q = 0`) is the mate
of the 2-cell. The two compatibilities of 4.4 are the pasting laws for mates:

* 4.4 (i), two squares side by side: `φ_{gh} = φ_h g'^* ∘ h^* φ_g` (`baseChange_comp_horizontal`,
  mathlib `mateEquiv_vcomp`);
* 4.4 (ii), two squares one above the other: the base change morphism of `fe` is the composite of
  those of `f` and `e` (`baseChange_comp_vertical`, Stacks 0F6X).

These hold for any categories and adjunctions, so for morphisms of topoi. The statements for
`R^q f_*`, `q > 0`, and the morphism of spectral sequences in 4.4 (ii) are not formalized.
-/

open CategoryTheory TwoSquare

namespace SGA.SGA4.ExposeXII

universe v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

variable {S : Type u₁} {X : Type u₂} {S' : Type u₃} {X' : Type u₄} {S'' : Type u₅} {X'' : Type u₆}
  [Category.{v₁} S] [Category.{v₂} X] [Category.{v₃} S'] [Category.{v₄} X'] [Category.{v₅} S'']
  [Category.{v₆} X'']

/-- **XII.4.4 (i)**, for `q = 0` and any morphisms of topoi: for two squares side by side,
with vertical morphisms `f, f', f''` and horizontal inverse images `g^*, g'^*` and `h^*, h'^*`, the
base change morphism of the outer rectangle is `h^* φ_g` followed by `φ_h g'^*`. Here `φ_g` is the
mate of the 2-cell `χg : f'^* g^* ⟶ g'^* f^*`. -/
theorem baseChange_comp_horizontal {fInv : S ⥤ X} {fStar : X ⥤ S} (adjf : fInv ⊣ fStar)
    {f'Inv : S' ⥤ X'} {f'Star : X' ⥤ S'} (adjf' : f'Inv ⊣ f'Star)
    {f''Inv : S'' ⥤ X''} {f''Star : X'' ⥤ S''} (adjf'' : f''Inv ⊣ f''Star)
    {gInv : S ⥤ S'} {g'Inv : X ⥤ X'} {hInv : S' ⥤ S''} {h'Inv : X' ⥤ X''}
    (χg : TwoSquare gInv fInv f'Inv g'Inv) (χh : TwoSquare hInv f'Inv f''Inv h'Inv) :
    mateEquiv adjf adjf'' (χg ≫ₕ χh) = mateEquiv adjf adjf' χg ≫ᵥ mateEquiv adjf' adjf'' χh :=
  mateEquiv_vcomp adjf adjf' adjf'' χg χh

/-- **XII.4.4 (ii)**, for `q = 0` and any morphisms of topoi (Stacks 0F6X): for two squares one
above the other, the base change morphism of the composite vertical morphism is the composite of
the base change morphisms of the two squares. -/
alias baseChange_comp_vertical := ToposBaseChange.main

end SGA.SGA4.ExposeXII
