/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIIA.FrobeniusIterates
import StacksFrontier.AlgebraicGeometry.GroupScheme.Examples.Additive

/-!
# SGA 3, Exposé VII_A, 4.1.4 b): the Frobenius kernel of `𝔾_a` is `α_p`

* `comp_relativeFrobenius_additive_iff`: **4.1.4 b)** for `𝓔 = 𝒪_S`, over a base of characteristic
  `p`: a point of `𝔾_{a,S}` with value `a ∈ Γ(T, 𝒪_T)` is in the kernel of
  `Fr : 𝔾_a ⟶ 𝔾_a^{(p)}` iff `a ^ p = 0`.

The points of `𝔾_a` are the global sections (Stacks 022V, `additiveGroupBaseChangePointMulEquiv`).
Missing: 4.1.4 b) for `W(𝓔)` with any quasi-coherent `𝓔`, and c), d).
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.GroupScheme MonoidalCategory
open CartesianMonoidalCategory MonObj Stacks.Frobenius Opposite

namespace SGA.SGA3.ExposeVIIA

variable {S : Scheme.{u}} (p : ℕ) [Fact p.Prime] (hS : IsInCharacteristic S p)

/-- **VII_A 4.1.4 b)** for `𝓔 = 𝒪_S`: a point of the additive group `𝔾_{a,S}`, with function
`a ∈ Γ(T, 𝒪_T)`, is in the Frobenius kernel iff `a ^ p = 0`. So the kernel is `α_p`. -/
theorem comp_relativeFrobenius_additive_iff {T : Over S}
    (x : T ⟶ Scheme.asOver (additiveGroupBaseChange S) S) :
    x ≫ relativeFrobenius S p hS (Scheme.asOver (additiveGroupBaseChange S) S) = 1 ↔
      (Multiplicative.toAdd (additiveGroupBaseChangePointMulEquiv S (op T) x) : Γ(T.left, ⊤)) ^ p
        = 0 := by
  rw [comp_relativeFrobenius_eq_one_iff]
  let F := absoluteFrobenius T.left p (isInCharacteristic_of_hom T.hom p hS)
  let T' : Over S := Over.mk (F ≫ T.hom)
  let φ : T' ⟶ T := Over.homMk F rfl
  let G := Scheme.asOver (additiveGroupBaseChange S) S
  have e₁ : (F ≫ x.left = F ≫ (1 : T ⟶ G).left) ↔ φ ≫ x = φ ≫ (1 : T ⟶ G) :=
    ⟨fun h ↦ Over.OverMorphism.ext h, fun h ↦ congrArg CommaMorphism.left h⟩
  have hF (a : Γ(T.left, ⊤)) : F.appTop.hom a = a ^ p :=
    absoluteFrobenius_app_apply T.left p _ ⊤ a
  let e := additiveGroupBaseChangePointMulEquiv S
  have e₂ : (Multiplicative.toAdd (e (op T') (φ ≫ x)) : Γ(T'.left, ⊤)) =
      (Multiplicative.toAdd (e (op T) x) : Γ(T.left, ⊤)) ^ p :=
    ((additiveGroupBaseChangeRepresentableBy S).homEquiv_comp φ x).trans (hF _)
  refine e₁.trans ?_
  rw [MonObj.comp_one, ← MulEquiv.map_eq_one_iff (e (op T')), ← e₂]
  exact ⟨fun h ↦ congrArg Multiplicative.toAdd h, fun h ↦ congrArg Multiplicative.ofAdd h⟩

end SGA.SGA3.ExposeVIIA
