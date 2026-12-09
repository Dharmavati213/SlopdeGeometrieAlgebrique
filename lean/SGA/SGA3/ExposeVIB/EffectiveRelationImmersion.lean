/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIA.FiniteQuotients

/-!
# SGA 3, Exposé VI_B, 9.2.1 (i): an effective relation is an immersion

Let `R` be an equivalence relation on an `S`-scheme `X`, given by `d₀, d₁ : R ⟶ X`, which is
effective: `R = X ×_Q X` for some `p : X ⟶ Q`.

* `isPullback_lift_diagonal`: `R ⟶ X ×_S X` is the base change of the diagonal `Q ⟶ Q ×_S Q` by
  `p × p`.
* `isImmersion_lift_of_isPullback`: so `R ⟶ X ×_S X` is an immersion, and
  `isClosedImmersion_lift_of_isPullback`: a closed immersion if `Q` is separated (**9.2.1 (i)**).

9.2.1 (ii), the converse for fppf quotients, is `ExposeVIA.isSeparated_of_isQuotient`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

namespace SGA.SGA3.ExposeVIB

variable {S : Scheme.{u}} {R X Q : Over S} {d₀ d₁ : R ⟶ X} {p : X ⟶ Q}

/-- If `R = X ×_Q X`, the relation `R ⟶ X ×_S X` is the base change of the diagonal of `Q` by
`p × p`. -/
theorem isPullback_lift_diagonal (hpb : IsPullback d₀ d₁ p p) :
    IsPullback (d₀ ≫ p) (lift d₀ d₁) (lift (𝟙 Q) (𝟙 Q)) (p ⊗ₘ p) := by
  refine IsPullback.of_isLimit' ⟨?_⟩ (PullbackCone.IsLimit.mk _
    (fun s ↦ hpb.lift (s.snd ≫ fst X X) (s.snd ≫ snd X X) ?_) (fun s ↦ ?_) (fun s ↦ ?_)
    (fun s m _ h₂ ↦ ?_))
  · rw [lift_map, comp_lift, Category.comp_id, ← hpb.w, hpb.w]
  · have h1 := s.condition =≫ fst Q Q
    have h2 := s.condition =≫ snd Q Q
    rw [Category.assoc, lift_fst, Category.comp_id, Category.assoc, tensorHom_fst] at h1
    rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, tensorHom_snd] at h2
    rw [Category.assoc, Category.assoc, ← h1, ← h2]
  · have h1 := s.condition =≫ fst Q Q
    rw [Category.assoc, lift_fst, Category.comp_id, Category.assoc, tensorHom_fst] at h1
    rw [← Category.assoc, IsPullback.lift_fst, Category.assoc, h1]
  · rw [comp_lift, IsPullback.lift_fst, IsPullback.lift_snd, lift_comp_fst_snd]
  · refine hpb.hom_ext ?_ ?_
    · rw [IsPullback.lift_fst, ← h₂, Category.assoc, lift_fst]
    · rw [IsPullback.lift_snd, ← h₂, Category.assoc, lift_snd]

/-- **VI_B 9.2.1 (i)**: let `R` be an effective equivalence relation on `X`, i.e. `R = X ×_Q X` for
some `p : X ⟶ Q`. Then `R ⟶ X ×_S X` is an immersion. -/
theorem isImmersion_lift_of_isPullback (hpb : IsPullback d₀ d₁ p p) :
    IsImmersion (lift d₀ d₁).left := by
  have h := (isPullback_lift_diagonal hpb).map (Over.forget S)
  have : IsImmersion (lift (𝟙 Q) (𝟙 Q)).left :=
    inferInstanceAs (IsImmersion (pullback.diagonal Q.hom))
  exact MorphismProperty.of_isPullback (P := @IsImmersion) h this

/-- **VI_B 9.2.1 (i)**: if moreover the quotient `Q` is separated over `S`, then `R ⟶ X ×_S X` is a
closed immersion. -/
theorem isClosedImmersion_lift_of_isPullback (hpb : IsPullback d₀ d₁ p p) [IsSeparated Q.hom] :
    IsClosedImmersion (lift d₀ d₁).left := by
  have h := (isPullback_lift_diagonal hpb).map (Over.forget S)
  have : IsClosedImmersion (lift (𝟙 Q) (𝟙 Q)).left :=
    inferInstanceAs (IsClosedImmersion (pullback.diagonal Q.hom))
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) h this

end SGA.SGA3.ExposeVIB
