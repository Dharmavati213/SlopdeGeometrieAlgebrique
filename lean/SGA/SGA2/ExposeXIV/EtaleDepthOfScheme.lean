/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.EtaleDepthConverse

/-!
# SGA 2, Exposé XIV, 1.2: the étale depth of a scheme

Let `U ⊆ X` be open, with complement `Y`, and let `L` be a set of prime numbers.

* `HasSchemeEtaleDepth U L n`: **XIV.1.2**, the scheme `X` has étale `Y`-depth `≥ n` for `L`. This means that the constant
  sheaf `ℤ/ℓ` has étale `Y`-depth `≥ n`, for every `ℓ` in `L`.
* `HasSchemeEtaleDepth.of_le`: **XIV.1.3** for the depth of a scheme.
* `hasSchemeEtaleDepth_iff_restriction`: what this depth says about cohomology with coefficients in `ℤ/ℓ`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme Triangulated Pretriangulated
open Stacks.EtaleCohomology

namespace SGA.SGA2.ExposeXIV

-- As in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard

section Definition

variable {X : Scheme.{u}} (U : X.Opens)

/-- The constant abelian sheaf with value `A`, as a complex in degree `0`. -/
def constComplex (X : Scheme.{u}) (A : AddCommGrpCat.{u + 1}) : EtaleDerived X :=
  (DerivedCategory.singleFunctor _ 0).obj ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A)

/-- **XIV.1.2**: `X` has étale `Y`-depth `≥ n` for `L`, where `Y` is the complement of `U`. -/
def HasSchemeEtaleDepth (L : Set ℕ) (n : ℤ) : Prop :=
  ∀ ℓ ∈ L, ℓ.Prime → HasEtaleDepthComplex U (constComplex X (AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ)))) n

variable {U}

theorem HasSchemeEtaleDepth.of_ge {L : Set ℕ} {m n : ℤ} (h : HasSchemeEtaleDepth U L n) (hmn : m ≤ n) :
    HasSchemeEtaleDepth U L m := fun ℓ hℓ hp ↦ (h ℓ hℓ hp).of_ge hmn

theorem HasSchemeEtaleDepth.mono {L L' : Set ℕ} {n : ℤ} (h : HasSchemeEtaleDepth U L n) (hL : L' ⊆ L) :
    HasSchemeEtaleDepth U L' n := fun ℓ hℓ hp ↦ h ℓ (hL hℓ) hp

/-- **XIV.1.3**, for the depth of a scheme: if `X` has étale `Y`-depth `≥ n`, it has étale `Z`-depth `≥ n` for every closed
subset `Z` of `Y`. -/
theorem HasSchemeEtaleDepth.of_le {L : Set ℕ} {V : X.Opens} (hUV : U ≤ V) {n : ℤ} (h : HasSchemeEtaleDepth U L n) :
    HasSchemeEtaleDepth V L n := fun ℓ hℓ hp ↦ (h ℓ hℓ hp).of_le hUV

/-- **XIV.1.1 3°, (i) ⇔ (ii)**, for the depth of a scheme: `X` has étale `Y`-depth `≥ n` for `L` if and only if, for every
`ℓ` in `L` and every `W` étale over `X`, the map `Hᵖ(W, ℤ/ℓ) → Hᵖ(W_U, ℤ/ℓ)` is bijective for `p < n - 1` and injective for
`p = n - 1`. Here `W_U` is the part of `W` over `U`. -/
theorem hasSchemeEtaleDepth_iff_restriction {L : Set ℕ} {n : ℤ} :
    HasSchemeEtaleDepth U L n ↔ ∀ ℓ ∈ L, ℓ.Prime → ∀ (W : Scheme.{u}) (g : W ⟶ X) [Etale g] (p : ℤ),
      (p < n - 1 → Function.Bijective (etaleDerivedCohomologyRestriction.{u, 0} (g ⁻¹ᵁ U).ι p
        ((etaleAbelianDerivedInverseImage.{u, 0} g).obj
          (constComplex X (AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ))))))) ∧
      (p = n - 1 → Function.Injective (etaleDerivedCohomologyRestriction.{u, 0} (g ⁻¹ᵁ U).ι p
        ((etaleAbelianDerivedInverseImage.{u, 0} g).obj
          (constComplex X (AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ))))))) := by
  have hK : ∀ ℓ : ℕ, (constComplex X (AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ)))).IsGE 0 := fun ℓ ↦
    inferInstanceAs (DerivedCategory.IsGE ((DerivedCategory.singleFunctor _ 0).obj
      ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj _)) 0)
  exact forall_congr' fun ℓ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    hasEtaleDepthComplex_iff_restriction (hK ℓ)

end Definition

end SGA.SGA2.ExposeXIV
