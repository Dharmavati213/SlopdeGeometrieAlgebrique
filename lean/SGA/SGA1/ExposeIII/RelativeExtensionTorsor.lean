/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIII.ExtensionPseudoTorsor

/-!
# SGA 1, Exposé III, 5.3, without a given map

III.5.3: the extensions of `gₙ : Yₙ ⟶ Xₙ` to `Sₙ₊₁`-morphisms `Yₙ₊₁ ⟶ Xₙ₊₁` form a formally principal
homogeneous sheaf. `exists_simplyTransitive_addAction_relativeExtensions` proves this if a certain map
between conormal sheaves exists. If `gₙ` has no local extension, this map need not exist. Here no map is
needed: as in SGA, we use 5.1 for `Xₙ₊₁` over `Sₙ₊₁` and the morphism `Yₙ ⟶ Xₙ ⟶ Xₙ₊₁`
(`exists_simplyTransitive_addAction_relativeExtensions_of_comp`).
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.Immersion Stacks.Thickenings

namespace SGA.SGA1.ExposeIII

variable {X X' Y Y' Z' : Scheme.{u}} (i : Y ⟶ Y') [IsClosedImmersion i] (j : X ⟶ X')
  (h' : X' ⟶ Z') (p' : Y' ⟶ Z') (g : Y ⟶ X)

/-- An extension of `gₙ` to `Xₙ₊₁` is the same as an extension of `Yₙ ⟶ Xₙ ⟶ Xₙ₊₁`. -/
def liftsOverBaseEquivComp (V : Y'.Opens) :
    liftsOverBase i j p' h' g V ≃ liftsOverBase i (𝟙 X') p' h' (g ≫ j) V :=
  Equiv.subtypeEquivRight fun b ↦ by rw [Category.comp_id, Category.assoc]

omit [IsClosedImmersion i] in
lemma liftsOverBaseEquivComp_restrict {V V' : Y'.Opens} (hV : V' ≤ V)
    (c : liftsOverBase i j p' h' g V) :
    liftsOverBaseEquivComp i j h' p' g V' (liftsOverBaseRestrict i j p' h' g hV c) =
      liftsOverBaseRestrict i (𝟙 X') p' h' (g ≫ j) hV (liftsOverBaseEquivComp i j h' p' g V c) :=
  rfl

/-- III.5.3: let `i : Yₙ ⟶ Yₙ₊₁` be a closed subscheme with ideal `𝒥` of square zero, over `Sₙ₊₁`, let
`j : Xₙ ⟶ Xₙ₊₁` be a morphism to an `Sₙ₊₁`-scheme, and `gₙ : Yₙ ⟶ Xₙ` such that the composed morphism
`Yₙ ⟶ Xₙ₊₁` is an `Sₙ₊₁`-morphism. Then the sheaf `𝒫(gₙ)` on `Yₙ₊₁` of `Sₙ₊₁`-morphisms `Yₙ₊₁ ⟶ Xₙ₊₁` which
extend `gₙ` is formally principal homogeneous under `𝒢 = ℋom_{𝒪_{Yₙ}}(M, 𝒥)`, where `M` is the inverse
image of `Ω_{Xₙ₊₁/Sₙ₊₁}` on `Yₙ`. No condition on `Xₙ` is needed.

SGA writes `𝒢` as `ℋom_{𝒪_{Y₀}}(g₀^* Ω_{X₀/S₀}, gr^{n+1}(𝒪_Y))`. This is the same sheaf, because `𝒥` is an
`𝒪_{Y₀}`-module; that is not proved here. -/
theorem exists_simplyTransitive_addAction_relativeExtensions_of_comp (hsq : i.ker ^ 2 = ⊥)
    (hg : (g ≫ j) ≫ h' = i ≫ p') :
    ∃ act : ∀ V : Y'.Opens, deformationHomSections i (g ≫ j) h' V →
        liftsOverBase i j p' h' g V → liftsOverBase i j p' h' g V,
      (∀ (V : Y'.Opens) (c : liftsOverBase i j p' h' g V), act V 0 c = c) ∧
        (∀ (V : Y'.Opens) (θ η : deformationHomSections i (g ≫ j) h' V)
          (c : liftsOverBase i j p' h' g V), act V (θ + η) c = act V θ (act V η c)) ∧
        (∀ (V V' : Y'.Opens) (hV : V' ≤ V) (θ : deformationHomSections i (g ≫ j) h' V)
          (c : liftsOverBase i j p' h' g V),
          liftsOverBaseRestrict i j p' h' g hV (act V θ c)
            = act V' (moduleHomSections.restrict (i.preimage_mono hV) θ)
                (liftsOverBaseRestrict i j p' h' g hV c)) ∧
        ∀ (V : Y'.Opens) (b₀ c₀ : liftsOverBase i j p' h' g V),
          ∃! θ : deformationHomSections i (g ≫ j) h' V, act V θ b₀ = c₀ := by
  obtain ⟨act, h0, hadd, hres, huniq⟩ :=
    exists_simplyTransitive_addAction_extensions h' p' i (g ≫ j) hsq hg
  let E (V : Y'.Opens) := liftsOverBaseEquivComp i j h' p' g V
  refine ⟨fun V θ c ↦ (E V).symm (act V θ (E V c)), fun V c ↦ ?_, fun V θ η c ↦ ?_,
    fun V V' hV θ c ↦ ?_, fun V b₀ c₀ ↦ ?_⟩
  · exact (congrArg (E V).symm (h0 V (E V c))).trans ((E V).symm_apply_apply c)
  · exact congrArg (E V).symm ((hadd V θ η (E V c)).trans
      (congrArg (act V θ) ((E V).apply_symm_apply _).symm))
  · refine (E V').injective (Eq.trans ?_ ((E V').apply_symm_apply _).symm)
    refine Eq.trans ?_ (hres V V' hV θ (E V c))
    exact congrArg (liftsOverBaseRestrict i (𝟙 X') p' h' (g ≫ j) hV)
      ((E V).apply_symm_apply (act V θ (E V c)))
  · obtain ⟨θ, hθ, hθ'⟩ := huniq V (E V b₀) (E V c₀)
    refine ⟨θ, (congrArg (E V).symm hθ).trans ((E V).symm_apply_apply c₀),
      fun η hη ↦ hθ' η ?_⟩
    exact ((E V).apply_symm_apply _).symm.trans (congrArg (E V) hη)

end SGA.SGA1.ExposeIII
