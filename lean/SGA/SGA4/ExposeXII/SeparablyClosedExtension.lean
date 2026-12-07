/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.AbelianSheaves
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.SeparablyClosedFieldExtension

/-!
# SGA 4, Exposé XII, 5.4 (iii): change of separably closed field

Let `k ⊂ K` be separably closed fields and `X` proper over `k`. Then `H^q(X, F) → H^q(X_K, F_K)` is bijective for every torsion
abelian sheaf `F` and every `q` (`bijective_restriction_of_isSepClosed`). There is no bound on the dimension of `X`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA4.ExposeXII

/-- XII.5.4 (iii) (Stacks 0DDG): let `k ⊂ K` be separably closed fields, `X` proper over `k` and `F` a torsion abelian sheaf on
`X`. Then `H^q(X, F) → H^q(X_K, F_K)` is bijective for every `q`. -/
theorem bijective_restriction_of_isSepClosed (k K : Type u) [Field k] [Field K] [Algebra k K] [IsSepClosed k] [IsSepClosed K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hF : Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology F) (q : ℕ) :
    Function.Bijective (Stacks.EtaleCohomology.etaleCohomologyRestrictionMap.{u, 0, u + 1}
      (Stacks.EtaleCohomology.scalarExtensionFst k K f) F q) :=
  Stacks.EtaleCohomology.bijective_etaleCohomologyRestrictionMap_scalarExtensionFst_of_isProper k K f F hF q

end SGA.SGA4.ExposeXII
