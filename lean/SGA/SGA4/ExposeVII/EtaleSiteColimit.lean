/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.AffineEtaleSites.ColimitSite

/-!
# SGA 4 VII 5.5–5.6: the étale site of a limit is the colimit of the étale sites

Let `X = lim X_i` be the limit of an inverse system of schemes over a directed set with affine
transition morphisms. SGA 5.6 says that the restricted étale site of `X` (étale schemes of finite
presentation, 3.2) is the colimit, as a site, of the restricted étale sites of the `X_i`. Recorded
here from Stacks 0EYL for the *affine* étale sites (affine étale schemes over the `X_i` and over
`X`), which define the same topoi (VII 3.1 and `isEquivalence_restriction`, `RestrictedSite`).

* objects descend to a stage (`etaleSiteColimit_obj_descends`);
* morphisms descend after increasing the stage (`etaleSiteColimit_hom_descends`);
* two morphisms equal over `X` are equal at a later stage (`etaleSiteColimit_hom_eventually_eq`);
* the coverings of `X` are the images of finite coverings from a stage
  (`etaleSiteColimit_mem_precoverage_iff`), and they form the colimit precoverage of Stacks 09YL
  (`etaleSiteColimit_isColimitPrecoverage`).

The stages are strict small models equivalent, as sites, to the affine étale sites of the `X_i`
(`Stacks.EtaleCohomology.affineEtaleSiteColimit_levelEquiv_isDenseSubsite`). SGA's statement for
sites of étale schemes of finite presentation is not recorded separately.
-/

namespace SGA.SGA4.ExposeVII

/-- VII.5.6 (Stacks 0EYL, affine étale sites): every affine étale `X`-scheme comes from a stage. -/
alias etaleSiteColimit_obj_descends := Stacks.EtaleCohomology.affineEtaleSiteColimit_obj_descends

/-- VII.5.6 (Stacks 0EYL, affine étale sites): a morphism over `X` between objects from one stage
comes from a later stage. -/
alias etaleSiteColimit_hom_descends := Stacks.EtaleCohomology.affineEtaleSiteColimit_hom_descends

/-- VII.5.6 (Stacks 0EYL, affine étale sites): two morphisms of a stage that agree over `X` agree at
a later stage. -/
alias etaleSiteColimit_hom_eventually_eq :=
  Stacks.EtaleCohomology.affineEtaleSiteColimit_hom_eventually_eq

/-- VII.5.6, "respecting the topologies" (Stacks 0EYL, affine étale sites): the coverings of the
affine étale site of `X` are the images of the finite coverings of a stage. -/
alias etaleSiteColimit_mem_precoverage_iff :=
  Stacks.EtaleCohomology.affineEtaleSiteColimit_mem_precoverage_iff

/-- VII.5.6 (Stacks 0EYL, affine étale sites): the étale precoverage of the affine étale site of `X`
is the colimit precoverage of the system of sites (Stacks 09YL). -/
alias etaleSiteColimit_isColimitPrecoverage :=
  Stacks.EtaleCohomology.affineEtaleSiteColimit_isColimitPrecoverage

end SGA.SGA4.ExposeVII
