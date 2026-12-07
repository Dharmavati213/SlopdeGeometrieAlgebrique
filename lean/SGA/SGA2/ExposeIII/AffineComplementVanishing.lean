/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeIII.AffineOpenCohomologyVanishing
import SGA.SGA2.ExposeIII.ExamplesIII313
import SGA.SGA2.ExposeVI.AffineLocalCohomologySheaf
import SGA.SGA2.ExposeVI.SupportedExtQuasicoherent

/-!
# SGA 2, III.3.13: an affine complement gives `ℋⁱ_Y(𝒪_X) = 0` for `i > 1`

III.3.13 takes `X = Spec A`, `A` a noetherian local normal ring of dimension 2, and a curve `Y` in `X`. SGA says that
`X - Y` is affine, so `ℋⁱ_Y(𝒪_X) ≅ ℋ^{i-1}_{X-Y}(𝒪_X) = 0` for `i > 1`. Here is the second step, for any noetherian
ring `A` and any closed set `Y` with affine complement:

* `isZero_schemeLocalCohomology_of_isAffineOpen_compl`: `ℋⁱ_Y(𝒪_X) = 0` for `i ≥ 2`.

Not done: that the complement of a curve in the spectrum of a normal local ring of dimension 2 is affine.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry
open SGA.SGA2.ExposeVI

namespace SGA.SGA2.ExposeIII

set_option backward.isDefEq.respectTransparency false

/-- III.3.13, second step: let `A` be a noetherian ring, `X = Spec A` and `Y` a closed subset of `X` such that `X - Y`
is affine. Then `ℋⁱ_Y(𝒪_X) = 0` for every `i ≥ 2` (`𝒪_X` is the sheaf associated with the module `A`). SGA states this
for `A` local, normal, of dimension 2 and `Y` a curve, and gets the affineness of `X - Y` from these conditions; here
the affineness is the hypothesis. -/
theorem isZero_schemeLocalCohomology_of_isAffineOpen_compl {R : CommRingCat.{u}} [IsNoetherianRing R]
    (Y : Closeds (Spec R)) (hU : IsAffineOpen Y.compl) (n : ℕ) :
    IsZero ((schemeLocalCohomology Y (n + 2)).obj (tilde (ModuleCat.of R R))) := by
  obtain ⟨I, rfl⟩ := exists_affineSupportClosed_eq R Y
  -- `H^{n+2}_Y(X, 𝒪_X) = H^{n+1}(X - Y, 𝒪_X)`, and the right side is zero because `X - Y` is affine
  have hH : Subsingleton (ExposeI.H_Z (ExposeII.affineSupportClosed I)
      (ExposeII.affineTildeAbSheaf (ModuleCat.of R R)) (n + 2)) :=
    (ExposeII.affineSupportedCohomologyEquivOpen (ModuleCat.of R R) _ n).subsingleton_congr.mpr
      (affineOpen_H_pos_subsingleton (X := Spec R) (tilde (ModuleCat.of R R)) _ hU n)
  have hmod : IsZero ((torsionCohomology I (n + 2)).obj (ModuleCat.of R R)) := by
    rw [ModuleCat.isZero_iff_subsingleton]
    exact ((torsionCohomologyIsoH_Z I (n + 2) _).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr).mpr hH
  exact ((tilde.functor R).map_isZero hmod).of_iso (schemeLocalCohomologyTildeIso I (n + 2) _)

end SGA.SGA2.ExposeIII
