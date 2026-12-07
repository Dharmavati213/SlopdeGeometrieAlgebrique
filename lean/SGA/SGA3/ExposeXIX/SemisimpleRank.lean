/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXIX.Radical
import SGA.SGA3.ExposeXIX.ReductiveRankFormula

/-!
# SGA 3, Exposé XIX, 1.8: the semisimple rank

Let `G` be a smooth connected affine group over an algebraically closed field `k`. SGA calls the reductive rank of `G / rad(G)` the semisimple rank of `G`.

* `exists_semisimple_quotient_reductiveRank`: 1.8. There is a quotient `q : G ⟶ Q` by the radical `R`, with `Q` semisimple, and the reductive rank of `G` is the semisimple rank
  (the reductive rank of `Q`) plus the reductive rank of `R`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory GroupScheme
open SGA.SGA3.ExposeXII (reductiveRank)

namespace SGA.SGA3.ExposeXIX

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- XIX 1.8, the semisimple rank: let `G` be a smooth connected affine group over an algebraically closed field. There is a faithfully flat homomorphism `q : G ⟶ Q` onto a
semisimple group, whose kernel `j : R ⟶ G` is the radical of `G`, and `rgred(G) = rgred(Q) + rgred(R)`. So the semisimple rank `rgss(G) = rgred(G / rad(G))` is
`rgred(G) - rgred(rad(G))`. (SGA writes, for reductive `G`, `rgred(G) = rgss(G) + dim(rad(G))`: then `rad(G)` is a torus, whose reductive rank is its dimension. That last
step is not done here; the formula here holds for every smooth connected affine `G`.) -/
theorem exists_semisimple_quotient_reductiveRank {G : Grp (Over (Spec (.of k)))} [IsAffineHom G.X.hom] [Smooth G.X.hom] [ConnectedSpace G.X.left] :
    ∃ (R Q : Grp (Over (Spec (.of k)))) (j : R ⟶ G) (q : G ⟶ Q), IsConnectedSolvableNormal j ∧
      (∀ (U : Grp (Over (Spec (.of k)))) (i : U ⟶ G), IsConnectedSolvableNormal i → ∃ v : U ⟶ R, v ≫ j = i) ∧ IsSemisimpleGroup Q ∧ Flat q.hom.hom.left ∧
      Surjective q.hom.hom.left ∧ IsKernel j q ∧
      reductiveRank G (IsLocalRing.closedPoint k) = reductiveRank Q (IsLocalRing.closedPoint k) + reductiveRank R (IsLocalRing.closedPoint k) := by
  obtain ⟨R, Q, j, q, hj, hmax, hQ, hfl, hsu, hker⟩ := exists_semisimple_quotient (G := G)
  have i1 := hQ.isAffineHom
  have i2 := hQ.smooth
  have i3 := hQ.connectedSpace
  have i4 := hj.smooth
  have i5 := hj.isClosedImmersion
  have i6 : IsAffineHom R.X.hom := by
    rw [← Over.w j.hom.hom]
    infer_instance
  exact ⟨R, Q, j, q, hj, hmax, hQ, hfl, hsu, hker, reductiveRank_eq_add q j hker⟩

end SGA.SGA3.ExposeXIX
