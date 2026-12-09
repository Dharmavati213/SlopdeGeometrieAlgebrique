/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIII.Biduality
import SGA.Foundations.GroupScheme.GroupFunctorDualMap

/-!
# SGA 3, Exposé VIII, 1.0.1 and 1.4: duals of homomorphisms

* `dualMap_bijective`: **1.0.1**, if `H` is reflexive, `u ↦ D(u)` is a bijection from the
  homomorphisms `G ⟶ H` to the homomorphisms `D(H) ⟶ D(G)`. (The anti-equivalence of 1.0.1 on
  morphisms; `CategoryTheory.dualGroupMap_bijective`.)
* `isReflexive_dual`: **1.0.1**, the dual of a reflexive group functor is reflexive.
* `bijective_dualGroupMap_constant`: **1.4**, second sentence: for commutative groups `M`, `N`, the
  natural map `Hom(M_S, N_S) → Hom(D(N_S), D(M_S))` is bijective (constant groups are reflexive,
  1.2).
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace SGA.SGA3.ExposeVIII

/-- **VIII 1.0.1**: if `H` is reflexive, `u ↦ D(u)` is a bijection from the homomorphisms `G ⟶ H`
to the homomorphisms `D(H) ⟶ D(G)`. -/
alias dualMap_bijective := CategoryTheory.dualGroupMap_bijective

/-- **VIII 1.0.1**: the dual of a reflexive group functor is reflexive. -/
alias isReflexive_dual := CategoryTheory.IsReflexive.dual

variable (S : Scheme.{u}) (M N : Type u) [CommGroup M] [CommGroup N]

/-- **VIII 1.4**, second sentence: if `M` and `N` are commutative groups, the natural map
`Hom(M_S, N_S) → Hom(D(N_S), D(M_S))`, `u ↦ D(u)`, is bijective. -/
theorem bijective_dualGroupMap_constant :
    Function.Bijective (dualGroupMap (unitsFunctor S) (G := constantGroupFunctor S M)
      (H := constantGroupFunctor S N)) :=
  dualGroupMap_bijective (isReflexive_constantGroupFunctor S N)

end SGA.SGA3.ExposeVIII
