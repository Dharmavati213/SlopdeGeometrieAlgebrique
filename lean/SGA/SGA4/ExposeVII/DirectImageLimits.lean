/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeVII.HigherDirectImageLimits
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.DirectImageSystemColimitPresentation

/-!
# SGA 4, Exposé VII, 5.13: a sheaf on the limit and its direct images

Let `f_i : X_i → Y_i` be quasi-compact and quasi-separated, with affine transition maps. Let
`f : X → Y` be the limit, with projections `u_i : X → X_i` and `v_i : Y → Y_i`.

For any abelian sheaf `F` on `X`, the sheaf `R^n f_* F` is the colimit of the sheaves
`v_i^* R^n f_{i*} (u_{i*} F)`: `isHigherDirectImageColimit_directImageSystem`.

The proof: `F` is the colimit of the `u_i^* u_{i*} F` (Stacks 0EYN), so VII 5.11 applies.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology Stacks.EtaleCohomology.LimitHigherDirectImage

namespace SGA.SGA4.ExposeVII

variable {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I] {DX DY : Iᵒᵖ ⥤ Scheme.{u}}
  (f : DX ⟶ DY) [∀ {i j : Iᵒᵖ} (a : i ⟶ j), IsAffineHom (DX.map a)]
  [∀ {i j : Iᵒᵖ} (a : i ⟶ j), IsAffineHom (DY.map a)] [∀ i, QuasiCompact (f.app i)]
  [∀ i, QuasiSeparated (f.app i)] {cX : Cone DX} {cY : Cone DY} (hcX : IsLimit cX)
  (hcY : IsLimit cY)

include hcX in
/-- VII.5.13 (Stacks 0EYN and 0EYM): for an abelian sheaf `F` on `X`, the canonical maps
`v_i^* R^n f_{i*} (u_{i*} F) → R^n f_* F` make `R^n f_* F` the colimit. "Colimit" is said by its
universal property. The maps come from the counits `u_i^* u_{i*} F → F`. `I` is a directed set. -/
theorem isHigherDirectImageColimit_directImageSystem (n : ℕ)
    (F : Sheaf (smallEtaleTopology cX.pt) Ab.{u + 1}) :
    IsHigherDirectImageColimit f n cX cY hcY F (directImageSystem DX Ab.{u + 1} cX F)
      (coneDirectImageCounit cX F) :=
  isHigherDirectImageColimit f hcX hcY n _ F _ (fun a ↦ coneDirectImageCounit_cocone cX F a)
    (isPullbackColimitPresentation_directImageSystem F hcX)

end SGA.SGA4.ExposeVII
