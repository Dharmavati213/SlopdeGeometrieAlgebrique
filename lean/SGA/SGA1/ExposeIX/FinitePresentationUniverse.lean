/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.FinitePresentationCharZero
import SGA.SGA1.ExposeX.UniverseReduction

/-!
# SGA 1, IX.5.7 in every universe

`isTopologicallyFP_etaleFundamentalGroup_universe`: the fundamental group of a proper connected
scheme over an algebraically closed field of characteristic `0` is topologically finitely presented.
`SGA.SGA1.ExposeIX.FinitePresentationCharZero` proves this in universe `0`;
`SGA.SGA1.ExposeX.exists_model_universe_zero` gives a model in universe `0` with the same
fundamental group.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace SGA.SGA1.ExposeIX

/-- **IX.5.7** in every universe: let `k` be an algebraically closed field of characteristic `0` and
`X` a proper connected `k`-scheme. The fundamental group of `X` is topologically finitely presented,
at every geometric point. -/
theorem isTopologicallyFP_etaleFundamentalGroup_universe (k : Type u) [Field k] [IsAlgClosed k]
    [CharZero k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s] [ConnectedSpace X]
    (Ω : Type u) [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X) :
    IsTopologicallyFP (ExposeV.etaleFundamentalGroup Ω x) := by
  obtain ⟨k₁, _, _, ι, X₁, q, _, _, -, hE⟩ := ExposeX.exists_model_universe_zero k s
  have : CharZero k₁ := ι.charZero
  obtain ⟨p⟩ : Nonempty X₁ := ConnectedSpace.toNonempty
  let y := ExposeV.geometricPointAt X₁ p
  obtain ⟨E⟩ := hE _ y Ω x
  exact (isTopologicallyFP_etaleFundamentalGroup_of_charZero k₁ q _ y).congr E

end SGA.SGA1.ExposeIX
