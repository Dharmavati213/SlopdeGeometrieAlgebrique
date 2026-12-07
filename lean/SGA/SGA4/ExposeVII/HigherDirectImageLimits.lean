/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.AbelianSheaves
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.LimitHigherDirectImageColimitTheorem

/-!
# SGA 4, Exposé VII, 5.11: higher direct images and limits of schemes

Let `f_i : X_i → Y_i` be quasi-compact and quasi-separated, with affine transition maps. Let
`f : X → Y` be the limit of the `f_i`.

If `F` on `X` is the colimit of the inverse images of sheaves `F_i` on `X_i`, then `R^n f_* F` is
the colimit of the inverse images of the `R^n f_{i*} F_i`: `isHigherDirectImageColimit`
(Stacks 0EYM).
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
/-- VII.5.11 (Stacks 0EYM): the maps from the inverse images of `R^n f_{i*} F_i` to `R^n f_* F` make
`R^n f_* F` their colimit. Here `F` is any system of abelian sheaves `F_i` on the `X_i`, and `G` is
the colimit of their inverse images on `X`; in SGA the `F_i` are the inverse images of one sheaf
on one of the `X_i`. "Colimit" is said by its universal property. `I` is a directed set. -/
theorem isHigherDirectImageColimit (n : ℕ) (F : EtaleSheafSystem DX Ab.{u + 1})
    (G : Sheaf (smallEtaleTopology cX.pt) Ab.{u + 1})
    (ι : ∀ i : Iᵒᵖ, (smallEtalePullbackAb (cX.π.app i)).obj (F.obj i) ⟶ G)
    (hι : ∀ {i j : Iᵒᵖ} (a : i ⟶ j),
      (conePullbackComp cX a).inv.app (F.obj j) ≫
        (smallEtalePullbackAb (cX.π.app i)).map (F.map a) ≫ ι i = ι j)
    (hG : IsPullbackColimitPresentation cX G F ι) :
    IsHigherDirectImageColimit f n cX cY hcY G F ι :=
  (higherDirectImageColimit f hcX hcY n F G ι hι hG).2.2

end SGA.SGA4.ExposeVII
