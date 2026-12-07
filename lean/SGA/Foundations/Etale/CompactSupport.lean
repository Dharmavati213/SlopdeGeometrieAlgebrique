/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.AbelianSheaves
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactificationIndependence.Independence

/-!
# Direct image with proper support, independent of the compactification

For a separated morphism of finite type `f : X ⟶ Y` of quasi-compact quasi-separated schemes,
the Stacks library defines `Rf_! = R\bar f_* ∘ j_!` on `D⁺(X_ét, Λ)` through a compactification
`X --j--> \bar X --\bar f--> Y` (`Stacks.EtaleCohomology.derivedLowerShriek f j Λ`, Stacks 0F7H),
proves that compactifications exist (Nagata, Stacks 0F41) and that on complexes with torsion
cohomology the functors attached to two compactifications are canonically isomorphic, the
isomorphisms being compatible (Stacks 0F7I).

This file chooses one compactification, `Scheme.Hom.chosenCompactification f`, so that
`Rf_!` can be written without one (`Scheme.Hom.etaleDerivedLowerShriek f Λ`), and records the
comparison with any other compactification (`Scheme.Hom.etaleDerivedLowerShriekIso`). This is
the definition of `Rf_!` in SGA 4 XVII 5.1.8–5.1.9 (on `D⁺` with torsion cohomology, with
`Λ : Type`), up to the transitivity isomorphisms `c_{g,h}` of XVII 5.1.8 (a), which are
Stacks' `derivedLowerShriek` composition isomorphisms and are not packaged here.

## References

* [SGA 4, Exposé XVII, §3 and 5.1], [Stacks Project, Tags 0F41, 0F7H, 0F7I].
-/

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [CompactSpace Y] [QuasiSeparatedSpace Y] [IsSeparated f]
  [LocallyOfFiniteType f] [QuasiCompact f]

/-- A compactification `X ⟶ \bar X ⟶ Y` of a separated morphism of finite type over a quasi-compact
quasi-separated base, chosen once and for all; it exists by Nagata's theorem (Stacks 0F41). -/
noncomputable def chosenCompactification : CompactificationOf (Over.mk f) :=
  (hasCompactification_of_compactSpace_quasiSeparatedSpace f).choose

attribute [local instance] HasDerivedCategory.standard

/-- The direct image with proper support `Rf_! : D⁺(X_ét, Λ) ⥤ D⁺(Y_ét, Λ)` (Stacks 0F7H),
computed through `f.chosenCompactification`. -/
noncomputable abbrev etaleDerivedLowerShriek (Λ : Type) [Ring Λ] :
    DerivedCategory.Plus (Stacks.EtaleCohomology.EtaleModules.{u, 0} Λ X) ⥤
      DerivedCategory.Plus (Stacks.EtaleCohomology.EtaleModules.{u, 0} Λ Y) :=
  Stacks.EtaleCohomology.derivedLowerShriek.{u, 0} f f.chosenCompactification Λ

/-- `Rf_!` does not depend on the compactification (Stacks 0F7I): on complexes with torsion
cohomology sheaves it is canonically isomorphic to `Rf_!` computed through any compactification
`j`. -/
noncomputable def etaleDerivedLowerShriekIso (j : CompactificationOf (Over.mk f)) (Λ : Type)
    [Ring Λ] :
    (Stacks.EtaleCohomology.isTorsionPlus.{u, 0} Λ X).ι ⋙ f.etaleDerivedLowerShriek Λ ≅
      (Stacks.EtaleCohomology.isTorsionPlus.{u, 0} Λ X).ι ⋙
        Stacks.EtaleCohomology.derivedLowerShriek.{u, 0} f j Λ :=
  Stacks.EtaleCohomology.derivedLowerShriekCompactificationIso f _ j Λ

/-- The comparisons of `etaleDerivedLowerShriekIso` are those of Stacks 0F7I, which compose. -/
lemma etaleDerivedLowerShriekIso_trans (j k : CompactificationOf (Over.mk f)) (Λ : Type)
    [Ring Λ] :
    f.etaleDerivedLowerShriekIso j Λ ≪≫
        Stacks.EtaleCohomology.derivedLowerShriekCompactificationIso f j k Λ =
      f.etaleDerivedLowerShriekIso k Λ :=
  Stacks.EtaleCohomology.derivedLowerShriekCompactificationIso_trans f Λ _ j k

end AlgebraicGeometry.Scheme.Hom
