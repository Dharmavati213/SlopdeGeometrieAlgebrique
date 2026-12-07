/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.Basic
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.ReducedCharacteristicZeroGeneral
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverFieldProperties.FaithfullyFlatHom

/-!
# SGA 3, Exposé VI_A, §6: groups that need not be of finite type

6.1 and 6.9, from the Stacks Project in Lean. Missing: 6.2–6.8, 6.10.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory MonObj

namespace SGA.SGA3.ExposeVIA

variable {k : Type u} [Field k] (G : Grp (Over (Spec (.of k))))

/-- VI_A 6.1: for every point `x` of a group scheme `G` over a field there is a point `u` of
`G × G` with `μ(u) = x` whose two projections are maximal points of `G` (the closure of each one is
an irreducible component). -/
theorem exists_mul_eq_of_maximal (x : G.X.left) :
    ∃ u : (G.X ⊗ G.X).left, μ[G.X].left u = x ∧
      closure {pullback.fst G.X.hom G.X.hom u} ∈ irreducibleComponents G.X.left ∧
      closure {pullback.snd G.X.hom G.X.hom u} ∈ irreducibleComponents G.X.left :=
  AlgebraicGeometry.exists_mul_eq_of_maximal k G x

/-- VI_A 6.9: if `k` has characteristic `0`, every group scheme over `k` is reduced. -/
theorem isReduced_left_of_charZero [CharZero k] : IsReduced G.X.left :=
  letI : GrpObj (Over.mk G.X.hom) := G.grp
  isReduced_of_grpObj_of_charZero k G.X.left G.X.hom

/-- VI_A 6.9: if `k` has characteristic `0`, every group scheme over `k` is geometrically reduced:
its base change to any extension field `K` is reduced. -/
theorem isReduced_baseChange_of_charZero [CharZero k] (K : Type u) [Field K] [Algebra k K] :
    IsReduced ((GroupScheme.baseChange
      (Spec.map (CommRingCat.ofHom (algebraMap k K)))).obj G).X.left :=
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  isReduced_left_of_charZero (k := K) _

end SGA.SGA3.ExposeVIA
