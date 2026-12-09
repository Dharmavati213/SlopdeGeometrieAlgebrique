/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIB.AffineQuotients
import SGA.SGA3.ExposeVIB.GroupsOverField
import SGA.SGA3.ExposeVIB.CharacteristicSubgroups

/-!
# SGA 3, Exposé VI_B, 6.2.6 for affine groups

Let `G` be an affine group scheme over a field. Its centre `Z` is a closed subgroup scheme (6.2.5)
and is normal, so `G / Z` exists and is affine (11.17): `exists_affine_quotient_center`.

SGA states 6.2.6 for a connected algebraic group, not necessarily affine; its proof goes through
the adjoint representations on `𝒪_{G,e}/𝔪ⁿ⁺¹`. That case is missing.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.GroupScheme MonoidalCategory
open CartesianMonoidalCategory MonObj

namespace SGA.SGA3.ExposeVIB

variable {k : Type u} [Field k]

/-- **VI_B 6.2.6** for an affine group over a field (SGA: a connected algebraic group): the centre
`Z` of `G` is a closed subgroup scheme, and `G / Z` is affine: there is an affine group `Q` and a
faithfully flat homomorphism `G ⟶ Q` with kernel `Z` (11.17, `Z` being normal). -/
theorem exists_affine_quotient_center (G : Grp (Over (Spec (.of k)))) [IsAffineHom G.X.hom] :
    ∃ (Z : Grp (Over (Spec (.of k)))) (i : Z ⟶ G) (Q : Grp (Over (Spec (.of k)))) (q : G ⟶ Q),
      IsClosedImmersion i.hom.hom.left ∧
      ExposeVIII.rangeFunctor i.hom.hom = SubgroupFunctor.center (yonedaGrpObj G.X) ∧
      IsAffineHom Q.X.hom ∧ Flat q.hom.hom.left ∧ Surjective q.hom.hom.left ∧
      IsPullback i.hom.hom (toUnit Z.X) q.hom.hom η[Q.X] := by
  obtain ⟨C, c, _, _, hc, hr⟩ := exists_closed_center G.X
  let i : Grp.mk C ⟶ G := Grp.homMk c
  have hr' : ExposeVIII.rangeFunctor i.hom.hom = SubgroupFunctor.center (yonedaGrpObj G.X) := hr
  have : IsClosedImmersion i.hom.hom.left := hc
  have hN : (ExposeVIII.rangeFunctor i.hom.hom).IsNormal := by
    rw [hr']
    exact SubgroupFunctor.isCentral_center.isNormal
  obtain ⟨Q, q, h1, h2, h3, h4, -⟩ := ExposeVIA.exists_affine_quotient i hN
  exact ⟨_, i, Q, q, hc, hr', h1, h2, h3, h4⟩

end SGA.SGA3.ExposeVIB
