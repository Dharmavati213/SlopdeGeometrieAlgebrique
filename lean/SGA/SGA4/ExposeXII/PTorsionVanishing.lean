/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXII.ProperBaseChange
import SGA.SGA4.ExposeX.CharacteristicPDimensionSepClosed
import SGA.SGA4.ExposeIX.TorsionSheavesOnSites
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperCohomologicalDimension.GeometricFibres

/-!
# SGA 4, Exposé XII, 5.3 and 5.3 bis: `p`-torsion sheaves in characteristic `p`

Let `f : X → Y` be proper.

* XII.5.3, second assertion: let `ξ` be a geometric point of `Y` of characteristic `p`, and `n` the dimension of the fibre `X_ξ`. For a
  `p`-torsion sheaf `F`, the stalk of `R^q f_* F` at `ξ` is zero for `q > n`
  (`isZero_sheafFiber_etaleHigherDirectImage_of_charP`).
* XII.5.3 bis, second assertion: if `Y` has characteristic `p` and all fibres of `f` have dimension `≤ n`, then `R^q f_* F = 0` for every
  `p`-torsion sheaf `F` and every `q > n` (`isZero_etaleHigherDirectImage_of_isProper_of_charP`).

As in SGA, this follows from the proper base change theorem (XII.5.2 (iii), Stacks 0DDF) and from X.5.2 over a separably closed field
(`ExposeX.etaleCohomologicalDimensionAt_le_of_isSepClosed`). A `p`-torsion sheaf is a sheaf in which each section is killed, locally, by a power
of `p` (`ExposeIX.IsTorsionFor {p}`, IX.1.1).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA4.ExposeXII

/-- A torsion sheaf for a set of primes `L` is a torsion sheaf. -/
theorem torsionSheafProperty_of_isTorsionFor {X : Scheme.{u}} {L : Set ℕ} {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (hF : ExposeIX.IsTorsionFor L F) : Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology F :=
  (ExposeIX.isTorsionFor_univ_iff F).1 fun U x => by
    obtain ⟨R, hR, h⟩ := hF U x
    exact ⟨R, hR, fun V g hg => by
      obtain ⟨n, hn, hx⟩ := h V g hg
      exact ⟨n, ⟨hn.1, fun _ _ _ => trivial⟩, hx⟩⟩

variable (p : ℕ) [Fact p.Prime]

/-- XII.5.3, second assertion: let `f : X → Y` be proper, and `ξ : Spec Ω → Y` a geometric point with `Ω` separably closed of characteristic
`p`. If the fibre `X_ξ` has dimension `≤ n`, then the stalk of `R^q f_* F` at `ξ` is zero for every `p`-torsion sheaf `F` and every `q > n`.
As in SGA. -/
theorem isZero_sheafFiber_etaleHigherDirectImage_of_charP {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] [CharP Ω p] (y : Spec (.of Ω) ⟶ Y) (n : ℕ)
    (hn : topologicalKrullDim (pullback f y : Scheme.{u}) ≤ n)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (hF : ExposeIX.IsTorsionFor {p} F) (q : ℕ) (hq : n < q) :
    IsZero ((((Scheme.pointSmallEtale y).ulift.{u + 1}).sheafFiber (A := AddCommGrpCat.{u + 1})).obj
      ((Scheme.etaleHigherDirectImage f q).obj F)) := by
  have hP : IsProper (pullback.snd f y) := inferInstance
  have : IsSeparated (pullback.snd f y) := hP.toIsSeparated
  have : LocallyOfFiniteType (pullback.snd f y) := hP.toLocallyOfFiniteType
  have : QuasiCompact f := inferInstance
  have : QuasiCompact (pullback.snd f y) := inferInstance
  have : CompactSpace (pullback f y : Scheme.{u}) := QuasiCompact.compactSpace_of_compactSpace (pullback.snd f y)
  have hX := (ExposeX.isNoetherian_and_natCast_eq_zero p Ω (pullback.snd f y)).1
  have : IsLocallyNoetherian (pullback f y : Scheme.{u}) := IsNoetherian.toIsLocallyNoetherian
  have : QuasiSeparatedSpace (pullback f y : Scheme.{u}) := IsLocallyNoetherian.quasiSeparatedSpace
  have hcd := ExposeX.etaleCohomologicalDimensionAt_le_of_isSepClosed p Ω (pullback.snd f y) hn
  have hsub : Subsingleton (Sheaf.H.{u + 1} ((Scheme.etalePullbackAb (pullback.fst f y)).obj F) q) :=
    (ExposeX.etaleCohomologicalDimensionAt_le_iff_isTorsionFor (Fact.out : p.Prime) _).1 hcd _
      (ExposeIX.isTorsionFor_inverseImage _ F hF) q (by exact_mod_cast hq)
  exact (AddCommGrpCat.isZero_of_subsingleton _).of_iso
    (etaleStalkHigherDirectImageIsoOfIsProper f y F (torsionSheafProperty_of_isTorsionFor hF) q)

/-- XII.5.3 bis, second assertion: let `f : X → Y` be proper, with all fibres of dimension `≤ n`, and let `Y` have characteristic `p`
(that is, `p = 0` on `Y`). Then `R^q f_* F = 0` for every `p`-torsion sheaf `F` and every `q > n`. As in SGA. -/
theorem isZero_etaleHigherDirectImage_of_isProper_of_charP {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] (hp : (p : Γ(Y, ⊤)) = 0)
    (n : ℕ) (hfib : ∀ y : Y, topologicalKrullDim (f.fiber y) ≤ n)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (hF : ExposeIX.IsTorsionFor {p} F) (q : ℕ) (hq : n < q) :
    IsZero ((Scheme.etaleHigherDirectImage f q).obj F) := by
  have : LocallyOfFiniteType f := (inferInstance : IsProper f).toLocallyOfFiniteType
  refine Stacks.EtaleCohomology.isZero_of_forall_isZero_sheafFiber_residueGeometricPoint.{u, 0} _ fun t => ?_
  let Ω := SeparableClosure (Y.residueField t)
  let y := Stacks.EtaleCohomology.residueGeometricPoint Y t
  have hΩ : (p : Γ(Spec (.of Ω), ⊤)) = 0 := ExposeX.natCast_eq_zero_of_hom p y hp
  have : CharP Ω p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
    rw [← map_natCast (Scheme.ΓSpecIso (.of Ω)).hom.hom, hΩ, map_zero])
  exact isZero_sheafFiber_etaleHigherDirectImage_of_charP p f y n
    (Stacks.EtaleCohomology.topologicalKrullDim_pullback_le_of_fiber f n hfib y) F hF q hq

end SGA.SGA4.ExposeXII
