/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeII.LieVectorFibration
import SGA.SGA3.ExposeI.VectorBaseChange
import SGA.SGA3.ExposeVIIA.HeightOneFlat

/-!
# SGA 3, Exposé II, 4.11.3: `𝕃ie(G/S)` commutes with base change, for affine groups

For `G = Spec A` an affine group over `S = Spec R` and `R → R'`:

* `vectorFibrationLieBaseChange`: `𝕃ie(G/S) ×_S S' ≅ 𝕃ie(G_{S'}/S')`, i.e.
  `V(ω_{G/S}) ×_S S' ≅ V(ω_{G_{S'}/S'})` over `S'`. It is `V(M) ×_S S' ≅ V(R' ⊗ M)`
  (`ExposeI.vectorFibrationBaseChange`) followed by `V` of `R' ⊗ ω_{G/S} ≅ ω_{G_{S'}/S'}`
  (`ExposeVIIA.cotangentBaseChange`).

Missing: that this isomorphism matches `lieEquivVectorFibration` with `LieBaseChange.lieEquiv` on
points; finite products.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry TensorProduct

namespace SGA.SGA3.ExposeII

variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [HopfAlgebra R A]
  (R' : Type u) [CommRing R'] [Algebra R R']

/-- **II 4.11.3**, base change, for an affine group `G = Spec A` over `S = Spec R` and
`S' = Spec R'`: `𝕃ie(G/S) ×_S S' ≅ 𝕃ie(G_{S'}/S')`, that is
`V(ω_{G/S}) ×_S S' ≅ V(ω_{G_{S'}/S'})` over `S'` (`G_{S'} = Spec(R' ⊗_R A)`). -/
noncomputable def vectorFibrationLieBaseChange :
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R R')))).obj
        (ExposeI.vectorFibration R (augmentationIdeal R A).Cotangent) ≅
      ExposeI.vectorFibration R' (augmentationIdeal R' (R' ⊗[R] A)).Cotangent :=
  ExposeI.vectorFibrationBaseChange R R' _ ≪≫
    ExposeI.vectorFibrationCongr R' (ExposeVIIA.cotangentBaseChange R A R')

end SGA.SGA3.ExposeII
