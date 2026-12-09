/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIA.ArtinianNeutralComponent
import SGA.SGA3.ExposeVIB.CharacteristicNeutral

/-!
# SGA 3, Exposé VI_A, 2.6.5 (ii): `G⁰` is characteristic, without finiteness

* `isCharacteristic_neutralSubgroup_of_isArtinianRing`: **2.6.5 (ii)**, "characteristic", for any
  group scheme `G` over an artinian local ring: the subgroup functor `G⁰` of the points with values
  in the connected component of the unit (`neutralLocus_eq_connectedComponent`) is characteristic.
  This is VI_B 6.8 (`ExposeVIB.isCharacteristic_neutralSubgroup`). `NeutralComponent` has the form
  with the open subscheme `G⁰`, for `G` locally of finite type over a field.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace SGA.SGA3.ExposeVIA

variable {A : Type u} [CommRing A] [IsArtinianRing A] [IsLocalRing A]
  (G : Grp (Over (Spec (.of A))))

/-- **VI_A 2.6.5 (ii)**, without finiteness hypothesis: over an artinian local ring, `G⁰` (the
points of `G` with values in the connected component of the unit) is a characteristic subgroup
functor of `G`. -/
theorem isCharacteristic_neutralSubgroup_of_isArtinianRing :
    (ExposeVIB.neutralSubgroup G.X).IsCharacteristic :=
  ExposeVIB.isCharacteristic_neutralSubgroup G.X

end SGA.SGA3.ExposeVIA
