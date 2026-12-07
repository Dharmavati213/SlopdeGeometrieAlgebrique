/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.BoundedSite
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GaloisCohomology.EtaleGaloisCohomologyComparison
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SeparablyClosedFieldSheaves
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicVanishingAbsolute

/-!
# SGA 4 VIII §2: the étale cohomology of a field

SGA 4 VIII 2.1–2.2: for a field `k` with absolute Galois group `π`, étale sheaves of sets
(resp. abelian sheaves) on `Spec k` are equivalent to discrete `π`-sets (resp. `π`-modules), by
`F ↦ F_{\bar k}`. VIII 2.3: `H^*(Spec k, F) ≅ H^*(π, M)` as δ-functors, `M` the Galois module of
`F`. VIII 2.4: for `k` separably closed, global sections is an equivalence from étale sheaves of
sets on `Spec k` to sets, and `H^i(Spec k, F) = 0` for `i ≠ 0`.

Formalized: VIII 2.2 on mathlib's small étale site (`sheafEquivContinuousGModule`, Stacks 04JQ
transported through `SGA.Foundations.Etale.BoundedSite`); VIII 2.1 only on the bounded site
(Stacks' `etaleSheafStalkEquivalence`, Stacks 03QT), not restated here; VIII 2.3 as an
isomorphism of functors in each degree (Stacks 03QU), the compatibility with the connecting
morphisms being missing; VIII 2.4 (Stacks 03PT and its consequence for cohomology).

The Galois module of `F` is defined through the bounded small étale site of Stacks Tag 021B (the
stalk equivalence of Stacks 04JQ lives there), so the statements take a big étale site `B`
containing `Spec k`; `BigEtaleSite.containing` provides one.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace SGA.SGA4.ExposeVIII

section Galois

variable (B : BigEtaleSite.{u}) (K : Type u) [Field K] (hK : B.Contains (Spec (.of K)))
  (sbar : GeometricPoint (Spec (.of K)))

/-- VIII.2.2: for a field `K` with a geometric point `sbar`, abelian sheaves on the small étale
site of `Spec K` are equivalent to discrete (continuous) modules over the absolute Galois group
`Gal(K^sep/K)` (Stacks 04JQ). The functor is the stalk at `sbar` with its Galois action. -/
noncomputable def sheafEquivContinuousGModule :
    Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u + 1} ≌
      ContinuousGModule.{u, u + 1} (GeometricPoint.absoluteGaloisGroup sbar) :=
  (SmallEtale.sheafEquiv B (Spec (.of K)) hK AddCommGrpCat.{u + 1}).symm.trans
    (etaleContinuousGModuleEquivalence.{u, u + 1} B K hK sbar)

/-- VIII.2.3, in each degree: for a field `K` with a geometric point `sbar` and absolute Galois
group `π = Gal(K^sep/K)`, the functor `F ↦ H^q(Spec K, F)` on abelian étale sheaves is
isomorphic to `F ↦ H^q(π, M_F)`, the continuous cohomology of the discrete Galois module `M_F` of
`F` (Stacks 03QU). SGA asserts an isomorphism of δ-functors; the compatibility with the
connecting morphisms is not formalized. -/
noncomputable def sheafCohomologyIsoContinuousGroupCohomology (q : ℕ) :
    Sheaf.functorH.{u + 1, u + 1} (Spec (.of K)).smallEtaleTopology q ≅
      smallEtaleSheafRestriction B K hK ⋙
        ((etaleContinuousGModuleEquivalence.{u, u + 1} B K hK sbar).functor ⋙
          continuousGroupCohomologyFunctor.{u, u + 1}
            (GeometricPoint.absoluteGaloisGroup sbar) q) :=
  smallEtaleSheafCohomologyIsoContinuousGroupCohomologyFunctor B K hK sbar q

end Galois

section SeparablyClosed

variable (k : Type u) [Field k] [IsSepClosed k]

/-- VIII.2.4 (first assertion): for `k` separably closed, the global sections functor from étale
sheaves (of sets, or with values in any category `A` with limits of size `u`) on `Spec k` is an
equivalence of categories. -/
theorem isEquivalence_globalSections_of_isSepClosed (A : Type*) [Category* A]
    [HasLimitsOfSize.{0, u} A] :
    ((sheafSections (Spec (.of k)).smallEtaleTopology A).obj
      (op (Scheme.Etale.mk (𝟙 (Spec (.of k)))))).IsEquivalence :=
  Stacks.EtaleCohomology.isEquivalence_sheafSections_final_of_isSepClosed k A

/-- VIII.2.4 (second assertion): for `k` separably closed, `H^i(Spec k, F) = 0` for every abelian
sheaf `F` and every `i > 0`. -/
theorem subsingleton_sheafH_of_isSepClosed
    (F : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{u + 1}) (i : ℕ) (hi : 0 < i) :
    Subsingleton (Sheaf.H.{u + 1} F i) :=
  Stacks.EtaleCohomology.subsingleton_sheafH_spec_of_isSepClosed k F i hi

end SeparablyClosed

end SGA.SGA4.ExposeVIII
