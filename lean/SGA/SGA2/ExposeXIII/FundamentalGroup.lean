/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeV.FundamentalGroup
import StacksFrontier.AlgebraicGeometry.FormalGeometry.FormalSections

/-!
# SGA 2, Exposé XIII, 2.4: hyperplane sections of the punctured spectrum of a normal ring

SGA 2 XIII.2.4: let `A` be a complete normal noetherian local ring of dimension `≥ k + 2`,
`X' = Spec A ∖ {𝔪}`, `f₁, …, f_k ∈ 𝔪` and `Y' = X' ∩ V(f₁, …, f_k)`. Then `Y'` is connected and
`π₁(Y') → π₁(X')` is surjective. SGA's proof: XIII.2.1 for the connectedness, then "as in SGA 1
X.2.11". It is recorded here as a statement (`NormalSectionStatement`). Its connectedness part is
XIII.2.1 (`SGA.SGA2.ExposeXIII.isConnected_zeroLocus_diff_closedPoint`) once the numbers `c` and
`d` of the punctured spectrum of a normal complete local domain are computed (`d = dim A`,
`c ≥ dim A − 1` by Hartshorne's connectedness theorem for `(S₂)` rings), which is not formalized.

`X'` is `Stacks.LocalCohomology.complementZeroLocus A 𝔪` and `Y'` the closed subscheme
`Stacks.Algebraization.idealSheafNearVanishing A (f₁, …, f_k) 𝔪` of it; `π₁` is that of SGA 1 V,
at geometric points with values in a separably closed field.
-/

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace SGA.SGA2.ExposeXIII

open SGA.SGA1.ExposeV

/-- XIII.2.4 (statement only): let `A` be a complete normal noetherian local domain of dimension
`≥ k + 2` and `f₁, …, f_k ∈ 𝔪`. Then `Y' = (Spec A ∖ {𝔪}) ∩ V(f₁, …, f_k)` is connected and, for
every geometric point `y` of `Y'`, `π₁(Y', y) → π₁(Spec A ∖ {𝔪}, y)` is surjective.

Compared with SGA: "normal" is `IsDomain A ∧ IsIntegrallyClosed A` (a normal local ring is a
domain). -/
def NormalSectionStatement : Prop :=
  ∀ (A : Type u) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]
    [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] (k : ℕ),
    ((k + 2 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim A →
    ∀ f : Fin k → A, (∀ i, f i ∈ maximalIdeal A) →
      ConnectedSpace (Stacks.Algebraization.idealSheafNearVanishing A (Ideal.span (Set.range f))
          (maximalIdeal A)).subscheme ∧
        ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω]
          (y : Spec (.of Ω) ⟶ (Stacks.Algebraization.idealSheafNearVanishing A
            (Ideal.span (Set.range f)) (maximalIdeal A)).subscheme),
          Function.Surjective (etaleFundamentalGroup.map Ω
            (Stacks.Algebraization.idealSheafNearVanishing A (Ideal.span (Set.range f))
              (maximalIdeal A)).subschemeι y)

end SGA.SGA2.ExposeXIII
