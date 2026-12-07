/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.BigStackInverseImage
import SGA.SGA1.ExposeXIII.BigStackProper

/-!
# SGA 1, Exposé XIII, 1.4 in dimension `≤ 1`: a reduction

Let `f` be proper, and `Φ ⟶ Φ₁ ⇉ Φ₂ ⇶ Φ₃` a diagram of stacks which is exact over the étale site. By 1.4 in dimension `≤ 0`, the hypotheses of 1.12 2) on `Φ₂` and `Φ₃`
always hold. So `Φ` is cohomologically proper in dimension `≤ 1` as soon as `Φ₁` is (`IsCohomologicallyProperStackLEOne.of_isExactOverEtale_of_isProper`).
-/

universe w₃ w₂ w₁ w u

open CategoryTheory Limits AlgebraicGeometry

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII.BigStack

variable {X Y S : Scheme.{u}}

section Base

variable {𝓕 : Type w} [Category.{u} 𝓕] {p : 𝓕 ⥤ Over X}

/-- The condition for all `X`-schemes gives the condition for the base changes of `S`. -/
lemma IsFaithfulUnder.of_id (s : X ⟶ S) (h : IsFaithfulUnder (𝟙 X) p) : IsFaithfulUnder s p :=
  fun _ _ φ ψ hx hy hφψ t τ _ hτ ↦ h φ ψ hx hy hφψ τ (etaleOverBaseChange_id (p.obj t)) hτ

/-- The condition for all `X`-schemes gives the condition for the base changes of `S`. -/
lemma IsFullUnder.of_id (s : X ⟶ S) (h : IsFullUnder (𝟙 X) p) : IsFullUnder s p :=
  fun _ _ hx hy t τ σ _ ↦ h hx hy τ σ (etaleOverBaseChange_id (p.obj t))

end Base

variable {𝓐 : Type w} [Category.{u} 𝓐] {𝓐₁ : Type w₁} [Category.{u} 𝓐₁] {𝓐₂ : Type w₂} [Category.{u} 𝓐₂] {𝓐₃ : Type w₃} [Category.{u} 𝓐₃]
  {p : 𝓐 ⥤ Over X} {p₁ : 𝓐₁ ⥤ Over X} {p₂ : 𝓐₂ ⥤ Over X} {p₃ : 𝓐₃ ⥤ Over X}
  {P : FunctorOver p p₁} {P₁ P₂ : FunctorOver p₁ p₂} {a : P.F ⋙ P₁.F ≅ P.F ⋙ P₂.F} {P₁₂ P₂₃ P₃₁ : FunctorOver p₂ p₃} {a₁ : P₂.F ⋙ P₃₁.F ≅ P₁.F ⋙ P₁₂.F}
  {a₂ : P₂.F ⋙ P₁₂.F ≅ P₁.F ⋙ P₂₃.F} {a₃ : P₂.F ⋙ P₂₃.F ≅ P₁.F ⋙ P₃₁.F}

/-- **XIII 1.4 and 1.12**, dimension `≤ 1`: let `f : X ⟶ Y` be proper, and `Φ ⟶ Φ₁ ⇉ Φ₂ ⇶ Φ₃` a diagram of stacks which is exact over the étale `X`-schemes. If `(Φ₁, f)` is
cohomologically proper in dimension `≤ 1`, then `(Φ, f)` is so. (The stacks are fibred in groupoids. The hypotheses with `𝟙 X` say that the categories over all `X`-schemes
are the extensions of stacks on the étale site.) -/
theorem IsCohomologicallyProperStackLEOne.of_isExactOverEtale_of_isProper {f : X ⟶ Y} [IsProper f] {s : Y ⟶ S} (hp : p.IsFiberedInGroupoids)
    (hp₁ : p₁.IsFiberedInGroupoids) (hp₂ : p₂.IsFiberedInGroupoids) (hp₃ : p₃.IsFiberedInGroupoids) (h : IsExactOverEtale P P₁ P₂ a P₁₂ P₂₃ P₃₁ a₁ a₂ a₃)
    (ha : ∀ x, IsVertical (P.comp P₁) (P.comp P₂) (a.hom.app x)) (ha₁ : ∀ x, IsVertical (P₂.comp P₃₁) (P₁.comp P₁₂) (a₁.hom.app x))
    (ha₂ : ∀ x, IsVertical (P₂.comp P₁₂) (P₁.comp P₂₃) (a₂.hom.app x)) (ha₃ : ∀ x, IsVertical (P₂.comp P₂₃) (P₁.comp P₃₁) (a₃.hom.app x))
    (H : IsEtaleStack p) (Hp₁ : IsEtalePrestack p₁) (Hp₂ : IsEtalePrestack p₂) (Hp₃ : IsEtalePrestack p₃) (HF : IsFullUnder (𝟙 X) p) (HE : IsEssSurjUnder (𝟙 X) p)
    (H₁ : IsFaithfulUnder (𝟙 X) p₁) (H₁' : IsFullUnder (𝟙 X) p₁) (HE₁ : IsEssSurjUnder (𝟙 X) p₁) (H₂ : IsFaithfulUnder (𝟙 X) p₂) (H₂' : IsFullUnder (𝟙 X) p₂)
    (H₃ : IsFaithfulUnder (𝟙 X) p₃) (H₃' : IsFullUnder (𝟙 X) p₃) (hc : ∀ x, cocycle a₁ a₂ a₃ (a.hom.app x) = 𝟙 _)
    (K₁ : IsCohomologicallyProperStackLEOne s f p₁) : IsCohomologicallyProperStackLEOne s f p :=
  IsCohomologicallyProperStackLEOne.of_isExactOverEtale hp hp₁ hp₂ hp₃ h ha ha₁ ha₂ ha₃ H Hp₁ Hp₂ HF HE H₁ H₁' HE₁ H₂ H₂' H₃ hc K₁
    (isCohomologicallyProperStackLEZero_of_isProper hp₂ Hp₂ (H₂.of_id _) (H₂'.of_id _))
    (isCohomologicallyProperStackLEZero_of_isProper hp₃ Hp₃ (H₃.of_id _) (H₃'.of_id _)).leNegOne

end SGA.SGA1.ExposeXIII.BigStack
