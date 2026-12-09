/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Sites.Point.Conservative
import StacksFrontier.CategoryTheory.Sites.QuasiCompact
import StacksFrontier.CategoryTheory.Sites.QuasiCompact.ObjectsAndColimits
import StacksFrontier.CategoryTheory.Sites.Cohomology.FilteredColimits.GlobalCohomology
import StacksFrontier.CategoryTheory.Sites.InverseSystem.ColimitsOfSites
import StacksFrontier.CategoryTheory.Sites.InverseSystem.CohomologyOfColimitOfFiniteSites.CohomologyColimit
import StacksFrontier.CategoryTheory.Sites.Point.CriterionForExistenceOfPoints.DeligneCriterion

/-!
# SGA 4 VI: finiteness conditions, limits of sites, Deligne's theorem

* VI 1.1: quasi-compact objects of a site (Stacks 090H) and of the topos `Sh(C)`, quasi-compact
  topoi.
* VI 1.7, 1.13, 2.3 (definitions only): quasi-separated and coherent objects of `Sh(C)`, coherent
  and locally coherent topoi (`Sheaf.IsQuasiSeparatedObject`, `IsCoherentObject`,
  `IsLocallyCoherentTopos`, `IsCoherentTopos`); none of their properties (VI 1.8–1.26, 2.1–3.8)
  are formalized.
* VI 1.23, (i) ⇒ (ii) (Stacks 0738): sections over a quasi-compact object commute with filtered
  colimits of monomorphisms.
* VI 5.2, site form (Stacks 0GN3): cohomology commutes with filtered colimits on a site with a
  covering set of quasi-compact sheaves stable under products and equalizers up to covering (the
  translation of "coherent topos"; deriving it from `IsCoherentTopos` needs VI 1–2).
* VI 8.3.3 (2), 8.7.7, special cases (Stacks 09YL, 09YP): colimits of inverse systems of sites with
  finite coverings and their cohomology.
* VI 9.0 (Deligne), site form (Stacks 00YQ, 0DW0): a site with fibre products whose coverings are
  refined by finite ones has enough points. The topos form is `DeligneStatement`.

Coherent objects and morphisms (VI 1.7–3.8) are in the other `ExposeVI` files (`CoherentInTopos`,
`CoherentMorphisms`, `QuasiCompactObjects`, `AlgebraicTopoi`, …), and parts of VI 5–8
(`CohomologyFilteredColimits`, `FinitePresentationHom`, `TotalSite`, `LimitSite`, …). What is
still open (VI 4, 5.1 for coherent morphisms of topoi, 5.6–5.10 in general, 7 for general `I`,
8.1–8.3 as 2-limits, 8.4, 8.7) is listed in `notes/topics/sga4-open-items.md`.
-/

universe w

open CategoryTheory Limits

namespace SGA.SGA4.ExposeVI

/-- VI.1.1 (Stacks 090H): an object `U` of a site is quasi-compact if every covering family of `U`
is refined by a finite covering family. -/
alias IsQuasiCompactObject := GrothendieckTopology.IsQuasiCompactObject

/-- VI.1.1: an object `F` of the topos `Sh(C)` is quasi-compact if every epimorphic (locally
surjective) family `G_i → F` has a finite epimorphic subfamily. -/
alias IsQuasiCompact := Sheaf.IsQuasiCompact

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}

/-- VI.1.13 (via 1.7): an object `X` of `Sh(C)` is quasi-separated if for all quasi-compact objects
`U → X`, `V → X`, the fibre product `U ×_X V` is quasi-compact. -/
def IsQuasiSeparatedObject (X : Sheaf J (Type w)) : Prop :=
  ∀ (U V : Sheaf J (Type w)) (f : U ⟶ X) (g : V ⟶ X), Sheaf.IsQuasiCompact U →
    Sheaf.IsQuasiCompact V → Sheaf.IsQuasiCompact (pullback f g)

/-- VI.1.13: an object of `Sh(C)` is coherent if it is quasi-compact and quasi-separated. -/
def IsCoherentObject (X : Sheaf J (Type w)) : Prop :=
  Sheaf.IsQuasiCompact X ∧ IsQuasiSeparatedObject X

variable (J) in
/-- The coherent objects of the topos `Sh(C)` form a generating family. This is weaker than VI.2.3
(`IsLocallyAlgebraicTopos` in `SGA.SGA4.ExposeVI.LocallyCoherent`).
-/
def IsLocallyCoherentTopos : Prop :=
  ObjectProperty.IsSeparating (fun X : Sheaf J (Type w) ↦ IsCoherentObject X)

variable (J) in
/-- VI.2.3: the topos `Sh(C)` is coherent if it is locally coherent and its final object is
coherent. -/
def IsCoherentTopos : Prop :=
  IsLocallyCoherentTopos J ∧ IsCoherentObject (⊤_ (Sheaf J (Type w)))

/-- A form of VI.9.0 (Deligne's theorem) that says more than SGA, and is not proved:
`IsLocallyCoherentTopos` is weaker than SGA's "locally coherent" (VI.2.3). SGA's theorem is proved as
`hasEnoughPoints_of_isLocallyAlgebraicTopos` in `SGA.SGA4.ExposeVI.LocallyCoherent`, and its site form as
`hasEnoughPoints_of_exists_finite_refinement`. -/
def DeligneStatement : Prop :=
  ∀ (C : Type w) [SmallCategory C] (J : GrothendieckTopology C),
    IsLocallyCoherentTopos J → GrothendieckTopology.HasEnoughPoints.{w} J

/-- VI.1.23, (i) ⇒ (ii) (Stacks 0738): if `U` is quasi-compact, `Γ(U, -)` commutes with filtered
colimits of sheaves along monomorphisms (and is injective on all filtered colimits); further
clauses treat quasi-separated objects. -/
alias injective_and_bijective_colimit_post_sheafSections :=
  Sheaf.injective_and_bijective_colimit_post_sheafSections

/-- VI.5.2, site form (Stacks 0GN3): on a small site with a set `S` of quasi-compact sheaves
covering the final object and stable, up to covering, under lifting of coverings, finite products
and equalizers (e.g. the coherent objects of a coherent topos), every `H^p(Sh(C), -)` commutes with
small filtered colimits of abelian sheaves. -/
alias isIso_colimit_post_cohomology :=
  Stacks.Cohomology.ColimitsOfCohomology.isIso_colimit_post_rightDerived_globalSections

/-- VI.8.3.3 (2), site part (Stacks 09YL): the colimit of the underlying categories of an inverse
system of sites with finite coverings (strict transitions) is a site, whose coverings are the
images of the coverings of the terms. The universal property of the limit topos (VI 8.1–8.2) is
not formalized. -/
alias InverseSystemOfSites.exists_precoverage_of_colimit :=
  CategoryTheory.Sites.InverseSystem.InverseSystemOfSites.exists_precoverage_of_colimit

/-- VI.8.7.7, special case (Stacks 09YP): for a colimit of a directed system of sites with finite
coverings, the cohomology of the colimit site is the colimit of the cohomologies. -/
alias isColimitCohomologyCocone := Stacks.WeakSites.ColimitSiteCohomology.isColimitCohomologyCocone

/-- VI.9.0 (Deligne), site form (Stacks 00YQ): a site with fibre products, essentially small, in
which every covering sieve contains a finite covering family, has enough points. -/
alias hasEnoughPoints_of_exists_finite_refinement :=
  GrothendieckTopology.hasEnoughPoints_of_exists_finite_refinement

/-- VI.9.0 (Deligne), site form with a covering family of objects (Stacks 0DW0): enough points
for a site covered by objects `U_i` over which the slices have fibre products and coverings are
refined by finite ones. -/
alias hasEnoughPoints_of_coversTop_of_exists_finite_refinement :=
  GrothendieckTopology.hasEnoughPoints_of_coversTop_of_exists_finite_refinement

end SGA.SGA4.ExposeVI
