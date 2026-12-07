/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.AbelianSheaves
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ClosedPointSupport.Basic
import StacksFrontier.AlgebraicGeometry.Topologies.SmallEtaleDenseSubsite
import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.SiteEquivalenceGlobalCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionStalkCriterionUnconditional

/-!
# The bounded small étale site and mathlib's small étale site

The Stacks Project library has two models of the small étale site of a scheme `X : Scheme.{u}`:

* mathlib's `X.smallEtaleTopology` on `X.Etale`, on which this repository states SGA 4
  (`SGA.Foundations.Etale.AbelianSheaves`), and
* the site `SmallEtale.topology B X hX` of Stacks Tag 021B, cut out of a big étale site
  `B : BigEtaleSite.{u}` containing `X`. Constructible sheaves, ℓ-adic sheaves, the trace formula
  and the Weil library live there, as do several basic theorems (for instance the vanishing of
  the cohomology of strictly henselian local schemes, Stacks 03QO).

The embedding `SmallEtale.toEtaleSite B X hX` is a dense subsite, and restriction of sheaves
along it is an equivalence, `SmallEtale.sheafEquiv B X hX A` (whose `inverse` is the
restriction). This file transports abelian cohomology along it:

* `SmallEtale.sheafCohomologyIso`: `H^q(X_ét, -)` on mathlib's site is restriction followed by
  `H^q` on the bounded site;
* `SmallEtale.sheafHRestrictionAddEquiv` and `SmallEtale.sheafHFunctorAddEquiv`: the same for
  one sheaf, in both directions;
* `SmallEtale.subsingleton_sheafH_restriction_iff`: vanishing statements transfer;
* `SmallEtale.etaleStalkSheafRestrictionAbIso`: the stalk (Stacks 040R) of the restriction of `F`
  at a geometric point is the stalk of `F` on mathlib's site.

So an SGA 4 statement about `H^q(X, F)` for `F` on mathlib's site follows from the bounded-site
statement for the restriction of `F`; see `SGA.SGA4.ExposeVIII.StrictlyLocal` for an example.
The comparison of derived categories and hypercohomology is Stacks'
`StacksFrontier.AlgebraicGeometry.EtaleCohomology.BoundedSmallEtaleSiteComparison`
(`derivedSheafEquiv`, `hypercohomologyIso`); constructibility of sheaves on mathlib's site is
defined in the Stacks library through the restriction to the bounded site of
`BigEtaleSite.containing X` (`Stacks.EtaleCohomology.IsConstructibleEtaleSetSheaf`,
`Stacks.EtaleCohomology.IsConstructibleEtaleModule`).

A big étale site containing a given scheme exists: `BigEtaleSite.containing X`.

## References

* [Stacks Project, Tags 021B, 03YX, 03YU].
-/

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)

attribute [instance] SmallEtale.isGrothendieckAbelian_sheaf_succ

/-- The `Ext` groups of abelian sheaves on the bounded small étale site, with values in
`AddCommGrpCat.{u + 1}`, live in `Type (u + 1)`. -/
instance (priority := high) hasExt_sheaf_topology_succ :
    HasExt.{u + 1} (Sheaf (SmallEtale.topology B X hX) AddCommGrpCat.{u + 1}) :=
  IsGrothendieckAbelian.hasExt _

/-- The comma categories `V ↓ toEtaleSite` are essentially small, so `AddCommGrpCat.{u + 1}` has
the limits needed to restrict sheaves along the embedding of the bounded site. -/
instance hasLimitsOfShape_structuredArrow_toEtaleSite_succ (V : X.Etaleᵒᵖ) :
    HasLimitsOfShape (StructuredArrow V (SmallEtale.toEtaleSite B X hX).op)
      AddCommGrpCat.{u + 1} :=
  hasLimitsOfShape_of_essentiallySmall.{u} _ _

/-- Restriction of abelian sheaves from mathlib's small étale site of `X` to the bounded small
étale site: the inverse of the equivalence `SmallEtale.sheafEquiv`. -/
noncomputable abbrev sheafRestrictionAb :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1} ⥤
      Sheaf (SmallEtale.topology B X hX) AddCommGrpCat.{u + 1} :=
  (SmallEtale.sheafEquiv B X hX AddCommGrpCat.{u + 1}).inverse

/-- Restriction to the bounded site is restriction of sheaves along `SmallEtale.toEtaleSite`. -/
lemma sheafRestrictionAb_eq : sheafRestrictionAb B hX =
    (SmallEtale.toEtaleSite B X hX).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
      (SmallEtale.topology B X hX) X.smallEtaleTopology :=
  rfl

/-- **The cohomology of mathlib's small étale site is the cohomology of the bounded small étale
site.** For every `q`, `H^q(X_ét, F) ≅ H^q(X_ét^{bd}, F|)`, naturally in the abelian sheaf `F`
on mathlib's small étale site; here `F|` is the restriction of `F` to the bounded site. -/
noncomputable def sheafCohomologyIso (q : ℕ) :
    sheafRestrictionAb B hX ⋙ Sheaf.functorH.{u + 1, u + 1} (SmallEtale.topology B X hX) q ≅
      Sheaf.functorH.{u + 1, u + 1} X.smallEtaleTopology q :=
  have : ((SmallEtale.toEtaleSite B X hX).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
      (SmallEtale.topology B X hX) X.smallEtaleTopology).IsEquivalence :=
    (SmallEtale.sheafEquiv B X hX AddCommGrpCat.{u + 1}).isEquivalence_inverse
  Stacks.Cohomology.SiteEquivalenceGlobal.sheafCohomologyIsoOfIsEquivalence.{u + 1}
    (SmallEtale.topology B X hX) X.smallEtaleTopology (SmallEtale.toEtaleSite B X hX) q

/-- The cohomology of an abelian sheaf `F` on mathlib's small étale site is the cohomology of its
restriction to the bounded small étale site. -/
noncomputable def sheafHRestrictionAddEquiv (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (q : ℕ) : Sheaf.H.{u + 1} ((sheafRestrictionAb B hX).obj F) q ≃+ Sheaf.H.{u + 1} F q :=
  ((sheafCohomologyIso B hX q).app F).addCommGroupIsoToAddEquiv

/-- The cohomology of an abelian sheaf `G` on the bounded small étale site is the cohomology of
the corresponding sheaf `(SmallEtale.sheafEquiv B X hX _).functor.obj G` on mathlib's small étale
site. -/
noncomputable def sheafHFunctorAddEquiv
    (G : Sheaf (SmallEtale.topology B X hX) AddCommGrpCat.{u + 1}) (q : ℕ) :
    Sheaf.H.{u + 1} G q ≃+
      Sheaf.H.{u + 1} ((SmallEtale.sheafEquiv B X hX AddCommGrpCat.{u + 1}).functor.obj G) q :=
  ((Sheaf.functorH.{u + 1, u + 1} (SmallEtale.topology B X hX) q).mapIso
      ((SmallEtale.sheafEquiv B X hX AddCommGrpCat.{u + 1}).unitIso.app G)
    ).addCommGroupIsoToAddEquiv.trans (sheafHRestrictionAddEquiv B hX _ q)

/-- A vanishing statement for the cohomology of an abelian sheaf on the bounded small étale site
is the same statement for the corresponding sheaf on mathlib's small étale site. -/
lemma subsingleton_sheafH_restriction_iff (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (q : ℕ) : Subsingleton (Sheaf.H.{u + 1} ((sheafRestrictionAb B hX).obj F) q) ↔
      Subsingleton (Sheaf.H.{u + 1} F q) :=
  (sheafHRestrictionAddEquiv B hX F q).toEquiv.subsingleton_congr

/-- The stalk at a geometric point `t` of the restriction of an abelian sheaf `F` to the bounded
small étale site (the colimit over the étale neighbourhoods of `t` in the bounded site, Stacks
040R) is the stalk of `F` on mathlib's small étale site: the bounded neighbourhoods are cofinal. -/
noncomputable def etaleStalkSheafRestrictionAbIso (t : GeometricPoint X)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    etaleStalk B X hX t ((sheafRestrictionAb B hX).obj F).obj ≅ (Scheme.etaleStalkAb t).obj F :=
  etaleStalkIsoSmallEtaleStalkAb B hX t F

end AlgebraicGeometry.SmallEtale
