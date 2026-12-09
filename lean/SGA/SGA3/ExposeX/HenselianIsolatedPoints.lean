/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.HenselianQuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# SGA 3, Exposé X, 4.3.0: isolated points of the closed fibre over a henselian base

Let `S = Spec A` be a henselian local scheme, `g : X ⟶ S` locally of finite type, and `x` an
isolated point of the closed fibre (`g` quasi-finite at `x`).

* (i): the generizations of `x`, the points of `Spec 𝒪_{X,x}`, form an open subscheme finite over
  `S` (`exists_opens_forall_specializes_isFinite_of_quasiFiniteAt` in
  `Foundations/HenselianQuasiFinite`, Stacks 04GG (13), 04GJ).
* (i): `𝒪_{X,x}` is finite over `A` (`finite_stalk_of_quasiFiniteAt`; on an affine chart,
  `finite_localization_atPrime`).
* (ii): if `g` is separated, this open subscheme is also closed
  (`exists_isClopen_forall_specializes`): finite over `S`, hence proper, so its inclusion into the
  separated `X` is proper, with closed image.

SGA states (i) as "`𝒪_{X,x}` is finite over `𝒪_{S,s}`": `finite_stalk_of_quasiFiniteAt`, with `A`
in place of `𝒪_{S,s} = A`; on an affine chart `Spec S` of `X` around `x`, this is
`finite_localization_atPrime`: the local ring `S_q` is finite over `A`.
-/

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace SGA.SGA3.ExposeX

/-- **X 4.3.0 (ii)**: let `S = Spec A` be a henselian local scheme, `g : X ⟶ S` separated and
locally of finite type, and `x` a point of the closed fibre where `g` is quasi-finite (an isolated
point of the fibre). Then the generizations of `x` (the points of `Spec 𝒪_{X,x}`) form an open and
closed subset of `X`, finite over `S`. -/
theorem exists_isClopen_forall_specializes {A : Type u} [CommRing A] [HenselianLocalRing A]
    {X : Scheme.{u}} (g : X ⟶ Spec (.of A)) [LocallyOfFiniteType g] [IsSeparated g] {x : X}
    (hx : g x = closedPoint A) (hqf : g.QuasiFiniteAt x) :
    ∃ W : X.Opens, IsClopen (W : Set X) ∧ x ∈ W ∧ (∀ z ∈ W, z ⤳ x) ∧ IsFinite (W.ι ≫ g) := by
  obtain ⟨W, hxW, hgen, hfin⟩ := exists_opens_forall_specializes_isFinite_of_quasiFiniteAt g hx hqf
  refine ⟨W, ⟨?_, W.isOpen⟩, hxW, hgen, hfin⟩
  have : IsProper (W.ι ≫ g) := inferInstance
  have : IsProper W.ι := IsProper.of_comp W.ι g
  have h := W.ι.isClosedMap.isClosed_range
  rwa [Scheme.Opens.range_ι] at h

/-- **X 4.3.0 (i)**, on an affine chart: let `A` be a henselian local ring, `S` an `A`-algebra of
finite type and `q` a prime of `S` over the maximal ideal of `A` at which `S` is quasi-finite. The
local ring `S_q` is finite over `A`. -/
alias finite_localization_atPrime := HenselianLocalRing.finite_localization_atPrime

/-- **X 4.3.0 (i)**: let `S = Spec A` be a henselian local scheme, `g : X ⟶ S` locally of finite
type, and `x` a point of the closed fibre where `g` is quasi-finite. Then `𝒪_{X,x}` is finite over
`A`. -/
alias finite_stalk_of_quasiFiniteAt := AlgebraicGeometry.finite_stalk_of_quasiFiniteAt

end SGA.SGA3.ExposeX
