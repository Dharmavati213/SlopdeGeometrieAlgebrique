/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXII.ProperBaseChange

/-!
# SGA 4, Exposé XII, 5.3: vanishing of `R^q f_* F` at one point

Let `f : X → Y` be proper, `y` a geometric point of `Y` and `n` the dimension of the fibre at `y`.
Then `R^q f_* F` is zero at `y` for every torsion sheaf `F` and every `q > 2n`
(`isZero_etalePullbackAb_etaleHigherDirectImage`). By base change we may take `Y` to be the point,
and then this is 5.3 bis.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA4.ExposeXII

/-- XII.5.3, first assertion: let `f : X → Y` be proper, `y : Spec Ω → Y` a geometric point and
`F` a torsion abelian sheaf on `X`. If the fibre `X_y` has dimension `≤ n`, then the inverse image of
`R^q f_* F` on `Spec Ω` is zero for `q > 2n`; that is, the stalk of `R^q f_* F` at `y` is zero. Any
field `Ω` is allowed. (The assertion about `p`-torsion sheaves is not formalized.) -/
theorem isZero_etalePullbackAb_etaleHigherDirectImage {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    {Ω : Type u} [Field Ω] (y : Spec (.of Ω) ⟶ Y) (n : ℕ)
    (hn : topologicalKrullDim (pullback f y : Scheme.{u}) ≤ n)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hF : Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology F) (q : ℕ) (hq : 2 * n < q) :
    IsZero ((Scheme.etalePullbackAb y).obj ((Scheme.etaleHigherDirectImage f q).obj F)) := by
  refine IsZero.of_iso ?_ (etaleHigherDirectImageProperBaseChangeIso f y (pullback.fst f y)
    (pullback.snd f y) (IsPullback.of_hasPullback f y) F hF q)
  refine isZero_etaleHigherDirectImage_of_isProper (pullback.snd f y) n (fun s => ?_) _ ?_ q hq
  · exact (((pullback.snd f y).fiberι s).isEmbedding.isInducing.topologicalKrullDim_le).trans hn
  · exact Stacks.EtaleCohomology.torsionSheafProperty_etaleAbelianInverseImage.{u, 0}
      (pullback.fst f y) F hF

end SGA.SGA4.ExposeXII
