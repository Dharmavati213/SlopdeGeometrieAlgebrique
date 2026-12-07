/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.Variety.Geometric.IrreducibleComponentsBaseChange

/-!
# SGA 3, Exposé VI_A, 2.6.0: irreducible components after a change of field

* `image_eq_univ_of_mem_irreducibleComponents`: 2.6.0. Let `X` be an irreducible scheme over a field `k`, and `K` an extension of `k`. Every irreducible component of `X_K`
  maps onto `X`.

The proof is a wrapper of Stacks' `mapsTo_irreducibleComponents_baseChange`: the image of an irreducible component of `X_K` is an irreducible component of `X`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA3.ExposeVIA

/-- VI_A 2.6.0: let `X` be an irreducible scheme over a field `k`, `K` an extension of `k`, and `Z` an irreducible component of `X_K = X ×_k K`. The projection `X_K ⟶ X` maps
`Z` onto `X`. (As in SGA; `K` is any extension.) -/
theorem image_eq_univ_of_mem_irreducibleComponents (k K : Type u) [Field k] [Field K] [Algebra k K] {X : Scheme.{u}} [IrreducibleSpace X] (f : X ⟶ Spec (.of k))
    {Z : Set ↥(pullback (C := Scheme) f (Spec.map (CommRingCat.ofHom (algebraMap k K))))}
    (hZ : Z ∈ irreducibleComponents ↥(pullback (C := Scheme) f (Spec.map (CommRingCat.ofHom (algebraMap k K))))) :
    (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).base '' Z = Set.univ := by
  have h1 := mapsTo_irreducibleComponents_baseChange k K X f hZ
  exact Set.eq_univ_of_univ_subset (h1.2 (IrreducibleSpace.isIrreducible_univ X) (Set.subset_univ _))

end SGA.SGA3.ExposeVIA
