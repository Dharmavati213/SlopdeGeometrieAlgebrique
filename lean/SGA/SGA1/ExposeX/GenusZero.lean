/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeV.FundamentalGroupStacks
import SGA.SGA1.ExposeX.Specialization
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.GenusZeroSimplyConnected
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparablyClosed

/-!
# SGA 1, X.3.10 in genus 0

Corollary X.3.10: for a proper, smooth and connected curve `X₀` of genus `g` over an algebraically
closed field of characteristic `p`, the group `π₁(X₀)^(p)` (the quotient of `π₁(X₀)` of X.3.9) is
isomorphic to `Γ^(p)`, where `Γ` is the group of Galois type with generators `sᵢ, tᵢ`
(`1 ≤ i ≤ g`) and the relation `∏ [sᵢ, tᵢ] = 1`. SGA proves it "by transcendental means", from
X.3.8 and the topological fundamental group of a compact Riemann surface.

For `g = 0` the group `Γ` is trivial, and the statement says that `π₁(X₀)^(p)` is trivial. This
case has an algebraic proof (Riemann–Hurwitz), which gives more: `π₁(X₀)` itself is trivial. It is
in the Stacks Project in Lean
(`AlgebraicGeometry.subsingleton_etaleFundamentalGroup_of_genus_eq_zero`), for the fundamental
group of that library; this file transfers it to the fundamental group of V.7 through the
dictionary `SGA.SGA1.ExposeV.etaleFundamentalGroupEquivStacks`.

The genus `g ≥ 1` is not formalized: it needs the comparison with the topological fundamental
group (Exposé XII) and the lifting of curves to characteristic 0 (III.7.4).

## Main results

* `SGA.SGA1.ExposeX.subsingleton_etaleFundamentalGroup_of_genus_eq_zero`: `π₁(X₀, s)` is trivial
  for a proper smooth curve `X₀` of genus 0 over an algebraically closed field, at every geometric
  point `s`.
* `SGA.SGA1.ExposeX.subsingleton_primeToQuotient_of_genus_eq_zero`: X.3.10 for `g = 0`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA1.ExposeX

open SGA.SGA1.ExposeV

variable (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [IsProper f] [Smooth f] [AlgebraicGeometry.IsCurve k f]

/-- X.3.10 for `g = 0`, in a stronger form: a proper smooth curve of genus 0 over an algebraically
closed field is simply connected, i.e. `π₁(X₀, s)` is trivial for every geometric point `s` (with
values in a separably closed field). Here a curve is an integral separated scheme of finite type
and of dimension 1 over `k` (`AlgebraicGeometry.IsCurve`; a smooth connected scheme over a field is
integral, so this is SGA's "connected curve"), and the genus is `dim_k H¹(X₀, 𝒪_{X₀})`
(`AlgebraicGeometry.genus`). The proof is the one of the Stacks Project in Lean
(Riemann–Hurwitz), not SGA's transcendental one. -/
theorem subsingleton_etaleFundamentalGroup_of_genus_eq_zero (hg : AlgebraicGeometry.genus f = 0)
    (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) :
    Subsingleton (etaleFundamentalGroup Ω s) := by
  have hint : IsIntegral X := (inferInstance : AlgebraicGeometry.IsVariety k f).toIsIntegral
  have : AlgebraicGeometry.GeometricallyIrreducible f :=
    AlgebraicGeometry.geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed k X f
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  let s' : Spec (.of (AlgebraicClosure (X.residueField x))) ⟶ X :=
    Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x)
      (AlgebraicClosure (X.residueField x)))) ≫ X.fromSpecResidueField x
  have := AlgebraicGeometry.subsingleton_etaleFundamentalGroup_of_genus_eq_zero k f hg
    ⟨AlgebraicClosure (X.residueField x), s'⟩
  obtain ⟨e⟩ := etaleFundamentalGroup.nonempty_continuousMulEquiv Ω
    (AlgebraicClosure (X.residueField x)) s s'
  exact (e.trans (etaleFundamentalGroupEquivStacks
    (AlgebraicClosure (X.residueField x)) s')).toEquiv.subsingleton

/-- X.3.10 for `g = 0`: for a proper smooth curve `X₀` of genus 0 over an algebraically closed
field, the group `π₁(X₀)^(p)` of X.3.9 (the quotient of `π₁(X₀, s)` by the intersection of its open
normal subgroups of index prime to `q`) is trivial, for every `q`. For `g = 0` the group `Γ` of
X.3.10 has no generators, so `Γ^(p)` is trivial and this is the isomorphism
`π₁(X₀)^(p) ≅ Γ^(p)`. SGA's statement for `g ≥ 1` is not formalized. -/
theorem subsingleton_primeToQuotient_of_genus_eq_zero (hg : AlgebraicGeometry.genus f = 0)
    (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) (q : ℕ) :
    Subsingleton (etaleFundamentalGroup Ω s ⧸ primeToKernel q (etaleFundamentalGroup Ω s)) :=
  have := subsingleton_etaleFundamentalGroup_of_genus_eq_zero k f hg Ω s
  inferInstance

end SGA.SGA1.ExposeX
