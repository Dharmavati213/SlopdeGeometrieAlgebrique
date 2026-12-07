/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.FiniteConverse

/-!
# SGA 1, Exposé XII, 3.1 (vii): `f` is injective if and only if `f^an` is

For a morphism `f : X → Y` of separated schemes locally of finite type over `ℂ`, `f` is injective if and only if
`f^an` is (`AnalyticGluing.injective_iff_injective_analyticMap`). Both mean that `f` is universally injective
(`AnalyticGluing.universallyInjective_iff_injective_analyticMap`): the diagonal of `X` is closed in `X ×_Y X`, and
if `f^an` is injective it contains all closed points.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Topology Set

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

variable {X Y : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))] [Y.Over (Spec (.of ℂ))]
  [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))] [IsSeparated (Y ↘ Spec (.of ℂ))] (f : X ⟶ Y)
  [f.IsOver (Spec (.of ℂ))]

/-- If `f^an` is injective, `f` is universally injective. -/
theorem universallyInjective_of_injective_analyticMap
    (hf : Function.Injective (analyticMap f).base) : UniversallyInjective f := by
  have : LocallyOfFiniteType (f ≫ Y ↘ Spec (.of ℂ)) := by rw [comp_over]; infer_instance
  have : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f (Y ↘ Spec (.of ℂ))
  have : IsSeparated (f ≫ Y ↘ Spec (.of ℂ)) := by rw [comp_over]; infer_instance
  have : IsSeparated f := IsSeparated.of_comp f (Y ↘ Spec (.of ℂ))
  let P := pullback f f
  let : P.Over (Spec (.of ℂ)) := SchemePoints.pullbackOver f f
  have : LocallyOfFiniteType (P ↘ Spec (.of ℂ)) :=
    show LocallyOfFiniteType (pullback.fst f f ≫ X ↘ Spec (.of ℂ)) from inferInstance
  have hJ : JacobsonSpace P := LocallyOfFiniteType.jacobsonSpace (P ↘ Spec (.of ℂ))
  let Δ := pullback.diagonal f
  have hinj : Function.Injective (SchemePoints.map (K := ℂ) f) := by
    have hm : SchemePoints.map (K := ℂ) f =
        pointsHomeomorph Y ∘ (analyticMap f).base ∘ (pointsHomeomorph X).symm := by
      funext p
      simp only [Function.comp_apply]
      rw [pointsHomeomorph_analyticMap, Homeomorph.apply_symm_apply]
    rw [hm]
    exact (pointsHomeomorph Y).injective.comp (hf.comp (pointsHomeomorph X).symm.injective)
  rw [UniversallyInjective.iff_diagonal]
  refine ⟨fun q ↦ ?_⟩
  by_contra hq
  have hne : ((range Δ)ᶜ).Nonempty := ⟨q, hq⟩
  obtain ⟨r, hr, hrc⟩ := nonempty_inter_closedPoints (Z := (range Δ)ᶜ) hne
    (Δ.isClosedEmbedding.isClosed_range.isOpen_compl).isLocallyClosed
  obtain ⟨ρ, hρ⟩ := SchemePoints.exists_pt_eq hrc
  let h := SchemePoints.pullbackHomeomorph (K := ℂ) f f
  have hΔo' : Δ.IsOver (Spec (.of ℂ)) := SchemePoints.isOver_diagonal f
  have hΔ : ∀ p : SchemePoints ℂ X, (h (SchemePoints.map Δ p)).1 = (p, p) := fun p ↦ by
    refine Prod.ext (SchemePoints.ext ?_) (SchemePoints.ext ?_)
    · change (p.1 ≫ pullback.diagonal f) ≫ pullback.fst _ _ = p.1
      rw [Category.assoc, pullback.diagonal_fst, Category.comp_id]
    · change (p.1 ≫ pullback.diagonal f) ≫ pullback.snd _ _ = p.1
      rw [Category.assoc, pullback.diagonal_snd, Category.comp_id]
  have heq : (h ρ).1.1 = (h ρ).1.2 := hinj (h ρ).2
  have h₁ : h (SchemePoints.map Δ (h ρ).1.1) = h ρ := Subtype.ext ((hΔ _).trans (Prod.ext rfl heq))
  have h₂ : SchemePoints.map Δ (h ρ).1.1 = ρ := h.injective h₁
  refine hr ⟨((h ρ).1.1).pt, ?_⟩
  rw [← SchemePoints.pt_map, h₂]
  exact hρ

/-- `f` is universally injective if and only if `f^an` is injective. -/
theorem universallyInjective_iff_injective_analyticMap :
    UniversallyInjective f ↔ Function.Injective (analyticMap f).base :=
  ⟨fun _ ↦ injective_analyticMap_of_injective f f.injective,
    universallyInjective_of_injective_analyticMap f⟩

/-- **XII.3.1 (vii)**: `f` is injective if and only if `f^an` is. SGA does not ask `X` and `Y` to be separated;
here `X^an` is built for separated `X` only. -/
theorem injective_iff_injective_analyticMap :
    Function.Injective f ↔ Function.Injective (analyticMap f).base :=
  ⟨injective_analyticMap_of_injective f, fun h ↦
    have := universallyInjective_of_injective_analyticMap f h
    f.injective⟩

end AnalyticGluing

end SGA.SGA1.ExposeXII
