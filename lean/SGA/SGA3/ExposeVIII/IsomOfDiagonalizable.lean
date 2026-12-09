/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIX.Definitions

/-!
# SGA 3, Exposé VIII, 1.6: isomorphisms of diagonalizable groups over a connected base

If `S` is connected, the functor `M ↦ D_S(M)` is fully faithful (VIII 1.6, `bijective_hom`;
the instances are in `ExposeIX/Definitions`). So the isomorphisms `D_S(N) ≅ D_S(M)` are the group
isomorphisms `M ≃* N` (`diagonalizableIsoEquiv`). SGA supposes `M` of finite type; this is not
needed.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry

namespace SGA.SGA3.ExposeVIII

variable {S : Scheme.{u}} (M N : Type u) [CommGroup M] [CommGroup N]

/-- **VIII.1.6**, `Isom`: if `S` is connected, the isomorphisms `D_S(N) ≅ D_S(M)` of group schemes
are the isomorphisms of groups `M ≃* N`. -/
noncomputable def diagonalizableIsoEquiv [ConnectedSpace S] :
    (M ≃* N) ≃ ((diagonalizableGroupFunctor S).obj (op (CommGrpCat.of N)) ≅
      (diagonalizableGroupFunctor S).obj (op (CommGrpCat.of M))) :=
  (mulEquivIsoCommGroupIso (X := CommGrpCat.of M) (Y := CommGrpCat.of N)).toEquiv.trans
    ((isoOpEquiv (op (CommGrpCat.of N)) (op (CommGrpCat.of M))).symm.trans
      (Functor.FullyFaithful.ofFullyFaithful (diagonalizableGroupFunctor S)).isoEquiv)

end SGA.SGA3.ExposeVIII
