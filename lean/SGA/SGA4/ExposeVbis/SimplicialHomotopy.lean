/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy

/-!
# SGA 4 Vbis 3.0.2.3: simplicial homotopies give homotopies of complexes

From mathlib (`SimplicialObject.Homotopy.toChainHomotopy`). Simplicial homotopies are mathlib's:
maps `h_i : X_n → X'_{n+1}`, `0 ≤ i ≤ n`, with the simplicial identities. SGA (3.0.2.1) gives them as
maps `Hom_Δ([n], [1]) → Hom(X_n, X'_n)`; the two descriptions are the usual equivalent forms. The
complexes are the alternating face map complexes, as chain complexes; SGA reads them cohomologically.
-/

namespace SGA.SGA4.ExposeVbis

open CategoryTheory AlgebraicTopology

/-- **Vbis.3.0.2.3**: a simplicial homotopy from `f` to `g` (morphisms of simplicial objects of `E`)
and a functor `F : E ⥤ C` to a preadditive category give a homotopy between the morphisms of
complexes associated with `F(f)` and `F(g)`. -/
noncomputable def homotopyOfSimplicialHomotopy {E : Type*} [Category E] {C : Type*} [Category C]
    [Preadditive C] {X X' : SimplicialObject E} {f g : X ⟶ X'}
    (H : SimplicialObject.Homotopy f g) (F : E ⥤ C) :
    Homotopy ((alternatingFaceMapComplex C).map (((SimplicialObject.whiskering E C).obj F).map f))
      ((alternatingFaceMapComplex C).map (((SimplicialObject.whiskering E C).obj F).map g)) :=
  (H.whiskerRight F).toChainHomotopy

end SGA.SGA4.ExposeVbis
