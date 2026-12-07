/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.TateModuleSplitting
import SGA.SGA1.ExposeXIII.TameFundamentalGroup

/-!
# SGA 1, Exposé XIII, 5.6: the tame fundamental group as a product of the `ℤ_ℓ`

* `tameFundamentalGroupEquivProd`: the canonical isomorphism `π₁^tame(Ū) ≅ ∏_{i ∈ I(x)} ∏_ℓ ℤ_ℓ(1)`.
* `nonempty_tameFundamentalGroup_equiv_padicInt`: `π₁^tame(Ū)` is isomorphic, not canonically, to `∏_{i ∈ I(x)} ∏_ℓ ℤ_ℓ`.

The products are over the primes `ℓ` different from the characteristic of `κ(x)`
(`PrimeToResidueTateModule.isUnit_natCast_iff_ne_ringChar`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV SGA.SGA1.ExposeIX

variable {X S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X)
  {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)} {Ω' : Type u} [Field Ω'] [IsSepClosed Ω']
  (η : Spec (.of Ω') ⟶ (complementOpens ξ f : Scheme.{u})) {p : X ⟶ S} (hf : IsStrictNormalCrossings p f)
  (hξ : ξ.imagePoint ∈ ⋃ i, X.zeroLocus {f i}) [ConnectedSpace (complementOpens ξ f : Scheme.{u})]

/-- An isomorphism of topological groups, coordinate by coordinate. -/
def piEquivRight {I : Type*} {A B : Type*} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ* B) :
    (I → A) ≃ₜ* (I → B) :=
  { MulEquiv.piCongrRight fun _ : I ↦ e.toMulEquiv with
    continuous_toFun := continuous_pi fun i ↦ e.continuous_toFun.comp (continuous_apply i)
    continuous_invFun := continuous_pi fun i ↦ e.continuous_invFun.comp (continuous_apply i) }

/-- XIII 5.6: the tame fundamental group of `Ū`. With `A = 𝒪^{sh}_{X,x̄}`, the quotient `π₁^tame(Ū)` of `π₁(Ū)` is canonically
isomorphic, as a topological group, to the product over `i ∈ I(x)` and over the primes `ℓ` invertible in `A`, i.e. different
from the characteristic of `κ(x)`, of the groups `ℤ_ℓ(1) = lim μ_{ℓ^k}(A)`. The point `x` is assumed to lie on `Supp D`;
otherwise `Ū = X̄` and both groups are trivial. The base `S` is arbitrary. -/
noncomputable def tameFundamentalGroupEquivProd :
    haveI := normal_tameKernel ξ η hf hξ
    (etaleFundamentalGroup Ω' η ⧸ tameKernel (ξ.fromSpecStrictLocalization ≫ p) (complementOpens ξ f) η) ≃ₜ*
      ({i | ξ.imagePoint ∈ X.zeroLocus {f i}} → (ℓ : PrimeToResidueTateModule.InvertiblePrime ξ.strictLocalization) →
        RootsOfUnityTateModule ξ.strictLocalization ℓ.1) :=
  haveI := normal_tameKernel ξ η hf hξ
  (tameFundamentalGroupEquiv ξ η hf hξ).trans (piEquivRight PrimeToResidueTateModule.splitting)

/-- XIII 5.6, last sentence: `π₁^tame(Ū)` is isomorphic, not canonically, to the product of the `ℤ_ℓ`, over `i ∈ I(x)` and the
primes `ℓ` different from the characteristic of `κ(x)`. The point `x` is assumed to lie on `Supp D`. -/
theorem nonempty_tameFundamentalGroup_equiv_padicInt :
    haveI := normal_tameKernel ξ η hf hξ
    Nonempty ((etaleFundamentalGroup Ω' η ⧸ tameKernel (ξ.fromSpecStrictLocalization ≫ p) (complementOpens ξ f) η) ≃ₜ*
      ({i | ξ.imagePoint ∈ X.zeroLocus {f i}} → (ℓ : PrimeToResidueTateModule.InvertiblePrime ξ.strictLocalization) →
        Multiplicative ℤ_[ℓ.1])) := by
  have := normal_tameKernel ξ η hf hξ
  obtain ⟨e⟩ := PrimeToResidueTateModule.nonempty_padicInt_equiv ξ.strictLocalization
  exact ⟨(tameFundamentalGroupEquiv ξ η hf hξ).trans (piEquivRight e)⟩

end SGA.SGA1.ExposeXIII
