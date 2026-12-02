/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXII.Depth
import Mathlib.Algebra.Homology.LocalCohomology
import StacksFrontier.AlgebraicGeometry.EnriquesSeveriZariski.H1Vanishing

/-!
# SGA 2, Exposé XII, 1.4: depth at closed points and vanishing of `Hⁱ(X, F(-m))`

SGA 2 XII.1.4: for `X = ℙʳ_k` (and then for every projective `X` with an ample `𝒪_X(1)`), a
coherent `F` and an integer `n`, the following are equivalent: (i) `Hⁱ(X, F(-m)) = 0` for `i ≤ n`
and `m` large; (i bis) the `Hⁱ(X, F(·))`, `i ≤ n`, are finitely generated over `k[t₀, …, t_r]`;
(ii) `depth F_x > n` at every closed point `x`; (iii) the same on the punctured projecting cone,
with `n + 1`. SGA deduces it from Serre duality (XII.1.1–1.3) and local duality.

The Stacks Project in Lean proves (ii) ⇒ (i) for `n ≤ 1` (the Enriques–Severi–Zariski lemmas
[Stacks, Tag 0FD7] and [Stacks, Tag 0FD8]), for any proper `X` over a field and any ample
invertible `L`. This file records:

* `exists_isZero_cohomologyOverField_zero_twist`: XII.1.4, (ii) ⇒ (i), `n = 0`;
* `exists_isZero_cohomologyOverField_twist_of_two_le`: XII.1.4, (ii) ⇒ (i), `n = 1`;
* `DepthVanishingStatement`: XII.1.4, (i) ⇔ (ii), for every `n` (statement only);
* `CohomologyVanishingStatement`: XII.1.3, (i) ⇔ (iii) (statement only).

XII.1.1 (Serre duality on `ℙʳ_k`), XII.1.2 and the conditions (ii), (ii bis), (iv) of XII.1.3 are
not formalized (the Stacks Project has the duality for proper Cohen–Macaulay schemes over a field,
[Stacks, Tag 0FVZ], and `ω_{ℙⁿ} ≅ 𝒪(-n-1)`, [Stacks, Tag 0A9W]; bridging them to `ℙʳ_k` is open),
nor is the relative version XII.1.5–1.6.

Cohomology is `AlgebraicGeometry.cohomologyOverField k f · i` (a `k`-vector space) and the twist
`F(m) = F ⊗ L^{⊗ m}` is `Stacks.Cohomology.TwistedGradedModule.twist X L F m`; SGA's `F(-m)` for
`m` large is the twist by `m ≤ m₀`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

namespace SGA.SGA2.ExposeXII

open Stacks.Algebraization (sheafDepthAt)

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
  (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (hL : Stacks.Ample.IsAmple X L)

/-- XII.1.4, (i) ⇔ (ii) (statement only): let `X` be proper over a field `k`, `L` an ample
invertible `𝒪_X`-module, `F` a coherent `𝒪_X`-module and `n` an integer. Then
`Hⁱ(X, F ⊗ L^{⊗ m}) = 0` for all `i ≤ n` and all `m ≤ m₀` (for some `m₀`) if and only if
`depth F_x > n` at every closed point `x` of `X`.

Compared with SGA: `X` is proper with an ample `L` (SGA: projective, `𝒪_X(1)` very ample, which is
equivalent up to replacing `L` by a power, the twists by the powers of `L` differing by a twist
by finitely many coherent modules of the same depth); the conditions (i bis) (finiteness over
`k[t₀, …, t_r]`) and (iii) (depth on the punctured projecting cone) are not stated. The direction
(ii) ⇒ (i) for `n ≤ 1` is `exists_isZero_cohomologyOverField_twist_of_two_le` and
`exists_isZero_cohomologyOverField_zero_twist`. -/
def DepthVanishingStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [IsProper f]
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L], Stacks.Ample.IsAmple X L →
    ∀ (F : X.Modules) [SheafOfModules.IsCoherent F] (n : ℕ),
      (∃ m₀ : ℤ, ∀ m : ℤ, m ≤ m₀ → ∀ i ≤ n,
          IsZero (cohomologyOverField k f
            (Stacks.Cohomology.TwistedGradedModule.twist X L F m) i)) ↔
        ∀ x : X, IsClosed ({x} : Set X) → (n : ℕ∞) < sheafDepthAt F x

/-- XII.1.3, (i) ⇔ (iii) (statement only): let `X` be proper over a field `k`, `L` an ample
invertible `𝒪_X`-module, `F` a coherent `𝒪_X`-module and `i` an integer. Then
`Hⁱ(X, F ⊗ L^{⊗ m}) = 0` for all `m ≤ m₀` (for some `m₀`) if and only if `Hⁱ_x(F_x) = 0` at every
closed point `x` of `X` (local cohomology of the `𝒪_{X,x}`-module `F_x` at the maximal ideal).

Compared with SGA: `X` is proper with an ample `L` (SGA: `ℙʳ_k`; SGA notes that (i) ⇔ (i bis) ⇔
(iii) remain valid for every projective `X`); the conditions (i bis), (ii), (ii bis) and (iv) are
not stated. -/
def CohomologyVanishingStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [IsProper f]
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L], Stacks.Ample.IsAmple X L →
    ∀ (F : X.Modules) [SheafOfModules.IsCoherent F] (i : ℕ),
      (∃ m₀ : ℤ, ∀ m : ℤ, m ≤ m₀ →
          IsZero (cohomologyOverField k f
            (Stacks.Cohomology.TwistedGradedModule.twist X L F m) i)) ↔
        ∀ x : X, IsClosed ({x} : Set X) →
          IsZero ((localCohomology (maximalIdeal (X.presheaf.stalk x)) i).obj
            (ModuleCat.of (X.presheaf.stalk x) (F.presheaf.stalk x)))

include hL in
/-- XII.1.4, (ii) ⇒ (i), for `n = 0` ([Stacks, Tag 0FD7]): let `X` be proper over a field `k`, `L`
an ample invertible `𝒪_X`-module and `F` a coherent `𝒪_X`-module with `depth F_x ≥ 1` at every
closed point `x` (no closed associated point). Then `H⁰(X, F ⊗ L^{⊗ m}) = 0` for `m` small enough.

Compared with SGA: `X` is proper with an ample `L` (SGA: `ℙʳ_k`, or projective with `𝒪_X(1)`). -/
theorem exists_isZero_cohomologyOverField_zero_twist (F : X.Modules)
    [SheafOfModules.IsCoherent F]
    (hdepth : ∀ x : X, IsClosed ({x} : Set X) → 1 ≤ sheafDepthAt F x) :
    ∃ m₀ : ℤ, ∀ m : ℤ, m ≤ m₀ →
      IsZero (cohomologyOverField k f (Stacks.Cohomology.TwistedGradedModule.twist X L F m) 0) :=
  open Stacks.EnriquesSeveriZariski in
  exists_forall_le_isZero_cohomologyOverField_zero_twistedGradedModuleTwist
    L k f hL F fun x hx => Stacks.Divisors.notMem_associatedPoints_of_one_le_depth F x (hdepth x hx)

include hL in
/-- XII.1.4, (ii) ⇒ (i), for `n = 1` ([Stacks, Tag 0FD7], [Stacks, Tag 0FD8]): let `X` be proper
over a field `k`, `L` an ample invertible `𝒪_X`-module and `F` a coherent `𝒪_X`-module with
`depth F_x ≥ 2` at every closed point `x`. Then `Hⁱ(X, F ⊗ L^{⊗ m}) = 0` for `i ≤ 1` and `m` small
enough.

Compared with SGA: `X` is proper with an ample `L` (SGA: `ℙʳ_k`, or projective with `𝒪_X(1)`). -/
theorem exists_isZero_cohomologyOverField_twist_of_two_le (F : X.Modules)
    [SheafOfModules.IsCoherent F]
    (hdepth : ∀ x : X, IsClosed ({x} : Set X) → 2 ≤ sheafDepthAt F x) :
    ∃ m₀ : ℤ, ∀ m : ℤ, m ≤ m₀ → ∀ i ≤ 1,
      IsZero (cohomologyOverField k f
        (Stacks.Cohomology.TwistedGradedModule.twist X L F m) i) := by
  obtain ⟨m₀, h0⟩ := exists_isZero_cohomologyOverField_zero_twist k f L hL F
    fun x hx => le_trans (by norm_num) (hdepth x hx)
  obtain ⟨m₁, h1⟩ := open Stacks.EnriquesSeveriZariski in
    exists_forall_le_isZero_cohomologyOverField_one_twistedGradedModuleTwist k f L hL F hdepth
  refine ⟨min m₀ m₁, fun m hm i hi => ?_⟩
  interval_cases i
  · exact h0 m (hm.trans (min_le_left _ _))
  · exact h1 m (hm.trans (min_le_right _ _))

end SGA.SGA2.ExposeXII
