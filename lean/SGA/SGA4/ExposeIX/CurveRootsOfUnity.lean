/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeIX.KummerTheory
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.KummerTheory.CohomologySequence
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Curves.MultiplicativeGroupCoefficientUniverse
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Curves.SecondCohomologyOfRootsOfUnity
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Picard.RootsOfUnityFirstCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DegreeZero.RootsOfUnityCurve

/-!
# SGA 4 IX 4.5–4.7: cohomology of curves with values in `𝔾_m` and `μ_n`

Let `X` be a smooth curve over an algebraically closed field and `n` an integer invertible on `X`.

* IX 4.5: `H^q(X, 𝔾_m) = 0` for `q ≥ 2` (`subsingleton_sheafH_multiplicativeSheaf_of_smoothCurve`).
* IX 4.6: `H^q(X, μ_n) = 0` for `q > 2` (`subsingleton_sheafH_rootsOfUnitySheaf_of_smoothCurve`),
  and the exact sequence
  `0 → H⁰(μ_n) → H⁰(𝔾_m) → H⁰(𝔾_m) → H¹(μ_n) → H¹(𝔾_m) → H¹(𝔾_m) → H²(μ_n) → 0`, in which the maps
  `H^q(𝔾_m) → H^q(𝔾_m)` are multiplication by `n` (`Stacks.Kummer.sheafH_map_powMap`) and
  `H¹(𝔾_m) = Pic X` (IX 3.3). It is stated as one theorem for each place where the sequence is
  exact; all but the last hold for every scheme on which `n` is invertible.
* IX 4.7: `H¹(X, μ_n) ≅ Pic(X)[n]` for every integral proper scheme `X` over an algebraically closed
  field (`rootsOfUnityH1AddEquivPicardTorsion`), and `H²(X, μ_n) ≅ ℤ/n` for a smooth proper curve
  (`rootsOfUnityH2AddEquivZMod`), where the class of a line bundle goes to its degree modulo `n`.

SGA states 4.5 and 4.6 for `X` noetherian of dimension `1`, with separably closed residue fields at
the closed points and `cd_ℓ ≤ 1` for the ring of rational functions, `ℓ ∣ n`. Here a *smooth curve*
is an integral separated scheme of finite type and dimension `1`, smooth over an algebraically
closed field. SGA states 4.7 for every complete connected curve over a separably closed field, with
`H²(X, μ_n) ≅ (ℤ/n)^c`, `c` the set of irreducible components; here `c` has one element. Missing:
that generality (so 4.1–4.4); `H⁰(X, μ_n) = μ_n(k)` in 4.7 on mathlib's site. On Stacks' bounded
site it is recorded for a smooth projective curve (`rootsOfUnityH0_bijective_of_isCurve`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA4.ExposeIX

/-- IX.4.5, for a smooth curve over an algebraically closed field (Stacks 03RM): `H^q(X, 𝔾_m) = 0`
for `q ≥ 2`. SGA: `X` noetherian of dimension `1` with separably closed residue fields at the
closed points and `cd_ℓ ≤ 1` for its ring of rational functions; the conclusion there is that
`H^q(X, 𝔾_m)` has no `ℓ`-torsion. Here the whole group vanishes. -/
theorem subsingleton_sheafH_multiplicativeSheaf_of_smoothCurve {k : Type u} [Field k]
    [IsAlgClosed k] {X : Scheme.{u}} (g : X ⟶ Spec (.of k)) [IsCurve k g] [Smooth g] (q : ℕ)
    (hq : 2 ≤ q) : Subsingleton (Sheaf.H.{u + 1} (Stacks.Kummer.multiplicativeSheaf.{u, 0} X) q) :=
  Stacks.EtaleCohomology.subsingleton_sheafH_multiplicativeSheaf_of_smoothCurve_univ.{u, 0, u + 1}
    g q hq

section Kummer

variable (X : Scheme.{u}) {n : ℕ} (hn0 : n ≠ 0) (hX : IsUnit ((n : ℕ) : Γ(X, ⊤)))

include hn0 hX

/-- IX.4.6, exactness at the group `H^q(X, 𝔾_m)` that follows `H^q(X, μ_n)`, for `n` invertible on
any scheme `X`: a class is killed by `n` iff it comes from `H^q(X, μ_n)`. -/
theorem nsmul_eq_zero_iff_mem_range_rootsOfUnity (q : ℕ)
    (x : Sheaf.H.{u + 1} (Stacks.Kummer.multiplicativeSheaf.{u, 0} X) q) :
    n • x = 0 ↔ ∃ y, Sheaf.H.map.{u + 1} (Stacks.Kummer.rootsOfUnityι.{u, 0} X n) q y = x := by
  rw [← Stacks.Kummer.sheafH_map_powMap.{u + 1, u, 0} X n q x]
  exact (Stacks.Kummer.mem_range_sheafH_map_rootsOfUnityι_iff.{u + 1, u, 0} X hn0 hX q x).symm

/-- IX.4.6, exactness at the group `H^q(X, 𝔾_m)` that precedes `H^{q+1}(X, μ_n)`, for `n`
invertible on any scheme `X`: the Kummer coboundary of a class is zero iff the class is a multiple
of `n`. -/
theorem kummerδ_eq_zero_iff (q : ℕ)
    (x : Sheaf.H.{u + 1} (Stacks.Kummer.multiplicativeSheaf.{u, 0} X) q) :
    Stacks.Kummer.kummerδ.{u + 1, u, 0} X hn0 hX q x = 0 ↔ ∃ y, n • y = x := by
  rw [← Stacks.Kummer.mem_range_sheafH_map_powMap_iff.{u + 1, u, 0} X hn0 hX q x]
  exact exists_congr fun y ↦ by rw [Stacks.Kummer.sheafH_map_powMap.{u + 1, u, 0} X n q y]

/-- IX.4.6, exactness at `H^{q+1}(X, μ_n)`, for `n` invertible on any scheme `X`: a class becomes
zero in `H^{q+1}(X, 𝔾_m)` iff it is a Kummer coboundary. -/
theorem map_rootsOfUnity_eq_zero_iff (q : ℕ)
    (x : Sheaf.H.{u + 1} (Stacks.Kummer.rootsOfUnitySheaf.{u, 0} X n) (q + 1)) :
    Sheaf.H.map.{u + 1} (Stacks.Kummer.rootsOfUnityι.{u, 0} X n) (q + 1) x = 0 ↔
      ∃ y, Stacks.Kummer.kummerδ.{u + 1, u, 0} X hn0 hX q y = x :=
  (Stacks.Kummer.mem_range_kummerδ_iff.{u + 1, u, 0} X hn0 hX q x).symm

omit hn0 hX in
/-- IX.4.6, exactness at `H⁰(X, μ_n)`: `H⁰(X, μ_n) → H⁰(X, 𝔾_m)` is injective. -/
theorem injective_map_rootsOfUnity_zero (n : ℕ) : Function.Injective
    (Sheaf.H.map.{u + 1} (Stacks.Kummer.rootsOfUnityι.{u, 0} X n) 0) := by
  exact Abelian.Ext.postcomp_mk₀_injective_of_mono _ (Stacks.Kummer.rootsOfUnityι.{u, 0} X n)

end Kummer

section Curve

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (g : X ⟶ Spec (.of k))
  [IsCurve k g] [Smooth g] {n : ℕ} (hn0 : n ≠ 0) (hX : IsUnit ((n : ℕ) : Γ(X, ⊤)))

include g

/-- IX.4.6, first assertion, for a smooth curve over an algebraically closed field:
`H^q(X, μ_n) = 0` for `q > 2`. -/
theorem subsingleton_sheafH_rootsOfUnitySheaf_of_smoothCurve (hn0 : n ≠ 0)
    (hX : IsUnit ((n : ℕ) : Γ(X, ⊤))) (q : ℕ) (hq : 2 < q) :
    Subsingleton (Sheaf.H.{u + 1} (Stacks.Kummer.rootsOfUnitySheaf.{u, 0} X n) q) := by
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by lia⟩
  exact Stacks.Kummer.subsingleton_sheafH_rootsOfUnitySheaf.{u + 1, u, 0} X hn0 hX q
    (subsingleton_sheafH_multiplicativeSheaf_of_smoothCurve g q (by lia))
    (subsingleton_sheafH_multiplicativeSheaf_of_smoothCurve g (q + 1) (by lia))

/-- IX.4.6, exactness at `H²(X, μ_n)`, for a smooth curve over an algebraically closed field: the
Kummer coboundary `Pic X = H¹(X, 𝔾_m) → H²(X, μ_n)` is surjective. Its kernel is `n Pic X`
(`kummerδ_eq_zero_iff`), so `H²(X, μ_n) = Pic X / n`. -/
theorem surjective_kummerδ_of_smoothCurve :
    Function.Surjective (Stacks.Kummer.kummerδ.{u + 1, u, 0} X hn0 hX 1) :=
  Stacks.Kummer.surjective_kummerδ_one.{u + 1, u, 0} X hn0 hX
    (subsingleton_sheafH_multiplicativeSheaf_of_smoothCurve g 2 le_rfl)

/-- IX.4.7, degree `2`, for a smooth proper curve over an algebraically closed field:
`H²(X, μ_n) ≅ ℤ/n` (Stacks 03RQ). SGA: a complete connected curve over a separably closed field, and
`(ℤ/n)^c` with `c` the set of irreducible components. -/
noncomputable def rootsOfUnityH2AddEquivZMod [IsProper g] (hn : IsUnit (n : k)) :
    Sheaf.H.{u + 1} (Stacks.Kummer.rootsOfUnitySheaf.{u, u + 1} X n) 2 ≃+ ZMod n :=
  Stacks.EtaleCohomology.sheafHTwoRootsOfUnityAddEquivZMod g hn

/-- IX.4.7, degree `2`: the isomorphism `rootsOfUnityH2AddEquivZMod` sends the Kummer coboundary of
a class `a ∈ H¹(X, 𝔾_m) = Pic X` to the degree of `a` modulo `n`. -/
theorem rootsOfUnityH2AddEquivZMod_kummer [IsProper g] (hn : IsUnit (n : k))
    (a : Sheaf.H.{u + 1} (Stacks.Kummer.multiplicativeSheaf.{u, u + 1} X) 1) :
    rootsOfUnityH2AddEquivZMod g hn (Stacks.EtaleCohomology.curveKummerCoboundary g hn a) =
      Stacks.EtaleCohomology.sheafHOneMultiplicativeDegreeMod g n a :=
  Stacks.EtaleCohomology.sheafHTwoRootsOfUnityAddEquivZMod_curveKummerCoboundary g hn a

end Curve

section Proper

/-- IX.4.7, degree `1`: let `X` be integral and proper over an algebraically closed field `k`, and
`n` invertible in `k`. Then `H¹(X, μ_n) ≅ Pic(X)[n]`, the elements of `Pic X` killed by `n`. SGA:
`X` a complete connected curve over a separably closed field; here any dimension, but `X` integral
and `k` algebraically closed. -/
noncomputable def rootsOfUnityH1AddEquivPicardTorsion {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] [IsIntegral X] {n : ℕ} (hn0 : n ≠ 0)
    (hn : IsUnit (n : k)) :
    Sheaf.H.{u + 1} (Stacks.Kummer.rootsOfUnitySheaf.{u, 0} X n) 1 ≃+
      AddSubgroup.torsionBy (Stacks.Picard.ofScheme X) (n : ℤ) :=
  Stacks.Kummer.h1RootsOfUnityAddEquivPicardTorsion.{u + 1, 0, u} X n hn0
    (Stacks.Kummer.isUnit_natCast_globalSections X n f hn)
    (Stacks.Kummer.surjective_sheafH_map_powMap_zero.{u + 1, u, 0} X n
      (Stacks.Kummer.exists_pow_eq_globalUnit X n f (Nat.pos_of_ne_zero hn0)))

end Proper

/-- IX.4.7, `H⁰(X, μ_n) = μ_n(k)`: for a smooth projective curve `X` over an algebraically closed
field `k` and `n` invertible in `k`, pullback along `X → Spec k` is a bijection from the `n`-th roots
of unity of `k` onto `H⁰(X, μ_n)` (Stacks 03RQ, `q = 0`). Here `H⁰` is computed on Stacks' bounded
small étale site, not on mathlib's. -/
alias rootsOfUnityH0_bijective_of_isCurve := AlgebraicGeometry.baseRootsToEtaleH0_bijective_of_isCurve

end SGA.SGA4.ExposeIX
