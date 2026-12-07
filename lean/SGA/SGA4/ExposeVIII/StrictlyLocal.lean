/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.BoundedSite
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.StrictlyHenselianVanishing

/-!
# SGA 4 VIII §4: the cohomology of a strictly local scheme

SGA 4 VIII 4.6: on a strictly local scheme `X` with closed point `x`, `Γ(X, -)` is the fibre
functor at `x`; VIII 4.7: consequently `H^q(X, F) = 0` for `q ≠ 0` and every abelian sheaf `F`.

Formalized: VIII 4.7 on mathlib's small étale site, from the Stacks theorem on the bounded small
étale site (Stacks 03QO) through `SGA.Foundations.Etale.BoundedSite`.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace SGA.SGA4.ExposeVIII

/-- VIII.4.7: if `R` is a strictly henselian local ring (`Spec R` is strictly local), then
`H^q(Spec R, F) = 0` for every abelian sheaf `F` on `(Spec R)_ét` and every `q > 0`
(Stacks 03QO). -/
theorem subsingleton_sheafH_of_strictlyHenselianLocalRing (R : Type u) [CommRing R]
    [StrictlyHenselianLocalRing R]
    (F : Sheaf (Spec (.of R)).smallEtaleTopology AddCommGrpCat.{u + 1}) (q : ℕ) (hq : 0 < q) :
    Subsingleton (Sheaf.H.{u + 1} F q) := by
  let B := BigEtaleSite.containing (Spec (.of R))
  have hS : B.Contains (Spec (.of R)) := BigEtaleSite.contains_containing _
  exact (SmallEtale.subsingleton_sheafH_restriction_iff B hS F q).1
    (Stacks.StrictlyHenselian.subsingleton_etaleCohomology B R hS
      ((SmallEtale.sheafRestrictionAb B hS).obj F) q hq)

end SGA.SGA4.ExposeVIII
