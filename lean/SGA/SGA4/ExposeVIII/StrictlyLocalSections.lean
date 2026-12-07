/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.StrictlyHenselianVanishing

/-!
# SGA 4, Exposé VIII, 4.6

On a strictly local scheme, global sections are the stalk at the closed point (Stacks, Tag 03QO).
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace SGA.SGA4.ExposeVIII

/-- VIII 4.6: let `R` be a strictly henselian local ring and `s` a geometric point over the closed point of `Spec R`. For
every sheaf of sets `F` on the étale site, `Γ(Spec R, F) → F_s` is an isomorphism (Stacks, Tag 03QO). Differences from
SGA: the site is the Stacks library's bounded small étale site; the consequence that `Γ(Spec R, -)` commutes
with all colimits is not stated. -/
theorem isIso_globalSections_to_stalk (B : BigEtaleSite.{u}) (R : Type u) [CommRing R]
    [StrictlyHenselianLocalRing R] (hS : B.Contains (Spec (.of R))) (s : GeometricPoint (Spec (.of R)))
    (hs : s.LiesOver (IsLocalRing.closedPoint R))
    [HasWeakSheafify (SmallEtale.topology B (Spec (.of R)) hS) (Type (u + 1))]
    (F : Sheaf (SmallEtale.topology B (Spec (.of R)) hS) (Type (u + 1))) :
    IsIso (Stacks.StrictlyHenselian.globalSectionsToEtaleStalk B R hS s F) :=
  Stacks.StrictlyHenselian.isIso_globalSectionsToEtaleStalk B R hS s hs F

end SGA.SGA4.ExposeVIII
