/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.AbelianSheaves
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TopologicalInvarianceCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TopologicalInvariance.SiteIsomorphism

/-!
# SGA 4 VIII §1: topological invariance of the étale site

SGA 4 VIII 1.1: if `f : X' ⟶ X` is integral, radicial and surjective, base change
`X_ét ⥤ X'_ét` is an equivalence of sites, so `f_*` and `f^*` are quasi-inverse equivalences of
the étale topoi; VIII 1.2: consequently `H^i(X, F) ≅ H^i(X', f^* F)` for every abelian sheaf `F`.

A morphism is integral, radicial (universally injective) and surjective if and only if it is a
universal homeomorphism (EGA IV 18.12.11, Stacks 04DF), which is the hypothesis used here.

Formalized: all of VIII 1.1 and 1.2, from Stacks 03SI: the equivalence of sites, the
equivalence of the categories of sheaves of sets (with values in `Type (u + 1)`), and the
bijectivity on cohomology.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace SGA.SGA4.ExposeVIII

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [UniversalHomeomorphism f]

/-- VIII.1.1 (equivalence of sites): if `f : X ⟶ Y` is a universal homeomorphism (equivalently,
integral, radicial and surjective), base change `V ↦ V ×_Y X` is an equivalence of categories
`Y_ét ⥤ X_ét` which preserves and reflects covering sieves (Stacks 03SI (1)). -/
theorem isEquivalence_smallEtaleBaseChange_of_universalHomeomorphism :
    (Stacks.EtaleCohomology.smallEtaleBaseChange f).IsEquivalence ∧
      ∀ (V : Y.Etale) (S : Sieve V),
        S.functorPushforward (Stacks.EtaleCohomology.smallEtaleBaseChange f) ∈
            X.smallEtaleTopology ((Stacks.EtaleCohomology.smallEtaleBaseChange f).obj V) ↔
          S ∈ Y.smallEtaleTopology V :=
  Stacks.EtaleCohomology.smallEtaleSite_iso_of_universalHomeomorphism f

/-- VIII.1.1 (equivalence of topoi): if `f : X ⟶ Y` is a universal homeomorphism (equivalently,
integral, radicial and surjective), the inverse image `f^*` of étale sheaves of sets is an
equivalence of categories (Stacks 03SI (2)). Stated for sheaves with values in `Type (u + 1)`. -/
theorem isEquivalence_smallEtaleInverseImage_of_universalHomeomorphism :
    (Stacks.EtaleCohomology.smallEtaleInverseImage.{u, 0} f).IsEquivalence :=
  Stacks.EtaleCohomology.smallEtaleInverseImage_isEquivalence_of_universalHomeomorphism f

/-- VIII.1.2: if `f : X ⟶ Y` is a universal homeomorphism (equivalently, integral, radicial and
surjective), then for every abelian sheaf `F` on `Y_ét` the restriction maps
`H^i(Y, F) → H^i(X, f^* F)` are bijective (Stacks 03SI (3)). The second assertion of VIII 1.2
(for `F'` on `X`, with `F = f_* F'`) follows since `f_*` and `f^*` are quasi-inverse. -/
theorem bijective_etaleCohomologyRestrictionMap_of_universalHomeomorphism
    (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}) (q : ℕ) :
    Function.Bijective (Stacks.EtaleCohomology.etaleCohomologyRestrictionMap.{u, 0, u + 1} f F q) :=
  Stacks.EtaleCohomology.etaleCohomologyRestrictionMap_bijective_of_universalHomeomorphism f F q

end SGA.SGA4.ExposeVIII
