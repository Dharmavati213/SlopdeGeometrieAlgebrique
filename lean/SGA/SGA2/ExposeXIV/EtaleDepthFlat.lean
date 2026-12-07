/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.SectionsOverLocalBase
import SGA.SGA2.ExposeXIV.HomotopicalDepth

/-!
# SGA 2, XIV.1.18 1°: étale depth of inverse images of sheaves of sets

Let `f : X ⟶ S` be flat, `U` a retrocompact open subset of `X` with complement `Y`, and `F` an étale sheaf of
sets on `S`.

* `HasFibreDepth f y n`: the condition `prof_y(X_s) ≥ n` of SGA, for `n = 1, 2` and `s = f(y)`.
* `hasEtaleDepth_one_etalePullback` (XIV.1.18 1°, `n = 1`).
* `hasEtaleDepth_two_etalePullback` (XIV.1.18 1°, `n = 2`), for `f` locally `0`-acyclic.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme IsLocalRing

namespace SGA.SGA2.ExposeXIV

-- As in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The punctured closed fibre at a geometric point of `X`: the points of the strict localization of `X` over the
closed point of the strict localization of `S`, other than the closed point. -/
def puncturedFibre {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X) :
    Set (Spec ξ.strictLocalization) :=
  {z | f.strictLocalizationMap ξ z = closedPoint (ξ ≫ f).strictLocalization ∧
    z ≠ closedPoint ξ.strictLocalization}

/-- The condition `prof_y(X_s) ≥ n` on the fibre of `f` through `y`, for `n = 1` and `n = 2`: at every geometric
point over `y`, the punctured closed fibre is not empty (`n ≥ 1`), and connected (`n ≥ 2`). By XIV.1.6 b) this is
étale depth `≥ n` at `y` of the constant sheaves on the fibre. -/
def HasFibreDepth (y : X) (n : ℕ) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X), ξ.imagePoint = y →
    (1 ≤ n → (puncturedFibre f ξ).Nonempty) ∧ (2 ≤ n → _root_.IsConnected (puncturedFibre f ξ))

/-- The morphism of strict localizations as the morphism of spectra of a local homomorphism. -/
theorem exists_specMap_eq {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X) :
    ∃ φ : (ξ ≫ f).strictLocalization ⟶ ξ.strictLocalization, IsLocalHom φ.hom ∧
      Spec.map φ = f.strictLocalizationMap ξ := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (f.strictLocalizationMap ξ)
  refine ⟨φ, ?_, hφ⟩
  have h₃ : φ ≫ ξ.strictLocalizationToField = (ξ ≫ f).strictLocalizationToField := Spec.map_injective (by
    rw [Spec.map_comp, hφ]
    exact Scheme.Hom.toSpecStrictLocalization_strictLocalizationMap ξ f)
  have h₄ : IsLocalHom (ξ.strictLocalizationToField.hom.comp φ.hom) := by
    rw [← CommRingCat.hom_comp, h₃]
    infer_instance
  exact isLocalHom_of_comp φ.hom ξ.strictLocalizationToField.hom

variable (F : Sheaf S.smallEtaleTopology (Type u))

/-- The inverse image of `f^* F` on the strict localization of `X` is the inverse image of the inverse image of `F`
on the strict localization of `S`. -/
def strictLocalizationPullbackIso {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X)
    {φ : (ξ ≫ f).strictLocalization ⟶ ξ.strictLocalization} (hφ : Spec.map φ = f.strictLocalizationMap ξ) :
    (etalePullback (Spec.map φ)).obj ((etalePullback (ξ ≫ f).fromSpecStrictLocalization).obj F) ≅
      (etalePullback ξ.fromSpecStrictLocalization).obj ((etalePullback f).obj F) :=
  (etalePullbackComp (Spec.map φ) (ξ ≫ f).fromSpecStrictLocalization).app F ≪≫
    etalePullbackCongr F (by rw [hφ, Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization]) ≪≫
    ((etalePullbackComp ξ.fromSpecStrictLocalization f).app F).symm

theorem puncturedClosedFibre_eq {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X)
    {φ : (ξ ≫ f).strictLocalization ⟶ ξ.strictLocalization} [IsLocalHom φ.hom] [Flat (Spec.map φ)]
    (hφ : Spec.map φ = f.strictLocalizationMap ξ) : puncturedClosedFibre φ = puncturedFibre f ξ := by
  rw [puncturedClosedFibre, puncturedFibre, hφ]

/-- **XIV.1.18 1°, `n = 1`**: let `f` be flat and suppose that for every `y` in the complement `Y` of `U`, with
image `s`, one has `prof_s(F) ≥ 1` or `prof_y(X_s) ≥ 1`. Then `prof_Y(f^* F) ≥ 1`. SGA supposes `f` locally
`(-1)`-acyclic instead of flat, `U` retrocompact and the local rings at `Y` noetherian, and it makes the hypothesis
on `prof_{Y_s}(X_s)`, which implies the one on the `prof_y(X_s)`. -/
theorem hasEtaleDepth_one_etalePullback [Flat f] (U : X.Opens)
    (h : ∀ y, y ∉ U → HasEtaleDepthAt F (f y) 1 ∨ HasFibreDepth f y 1) :
    HasEtaleDepth U ((etalePullback f).obj F) 1 := by
  refine hasEtaleDepth_one_of_hasEtaleDepthAt U _ fun y hy ↦ (hasEtaleDepthAt_iff _ y 1).2 ?_
  intro Ω _ _ ξ hξ
  obtain ⟨φ, hφl, hφ⟩ := exists_specMap_eq f ξ
  have hfl : Flat (Spec.map φ) := by
    rw [hφ]
    infer_instance
  have hy' : (ξ ≫ f).imagePoint = f y := by rw [Scheme.Hom.imagePoint_comp, hξ]
  have h₁ := hasSectionDepth_one_of_flat (φ := φ) (F := (etalePullback (ξ ≫ f).fromSpecStrictLocalization).obj F)
    (SectionMap.isInverseImage_ofFamily (isInverseImageMap_unit (Spec.map φ) _)) (by
      rw [puncturedClosedFibre_eq f ξ hφ]
      exact (h y hy).imp (fun hF ↦ (hasEtaleDepthAt_iff F _ 1).1 hF Ω (ξ ≫ f) hy')
        fun hX ↦ (hX Ω ξ hξ).1 le_rfl)
  exact h₁.of_iso (strictLocalizationPullbackIso f F ξ hφ)

/-- **XIV.1.18 1°, `n = 2`**: let `f` be flat and locally `0`-acyclic, `U` retrocompact, and suppose that for every
`y` in the complement `Y` of `U`, with image `s`, one has `prof_s(F) ≥ 2`, or `prof_s(F) ≥ 1` and
`prof_y(X_s) ≥ 1`, or `prof_y(X_s) ≥ 2`. Then `prof_Y(f^* F) ≥ 2`. SGA does not suppose `f` flat; it supposes that
the local rings at `Y` are noetherian, which is not needed here, and it makes the hypothesis on
`prof_{Y_s}(X_s)`, which implies the one on the `prof_y(X_s)`. -/
theorem hasEtaleDepth_two_etalePullback [Flat f] (hf : f.IsLocallyZeroAcyclic) (U : X.Opens)
    [QuasiCompact U.ι] (h : ∀ y, y ∉ U → HasEtaleDepthAt F (f y) 2 ∨
      (HasEtaleDepthAt F (f y) 1 ∧ HasFibreDepth f y 1) ∨ HasFibreDepth f y 2) :
    HasEtaleDepth U ((etalePullback f).obj F) 2 := by
  refine (hasEtaleDepth_iff_hasEtaleDepthAt U _ 2).2 fun y hy ↦ (hasEtaleDepthAt_iff _ y 2).2 ?_
  intro Ω _ _ ξ hξ
  obtain ⟨φ, hφl, hφ⟩ := exists_specMap_eq f ξ
  have hfl : Flat (Spec.map φ) := by
    rw [hφ]
    infer_instance
  have hgc : GeometricallyConnected (Spec.map φ) := by
    rw [hφ]
    exact Scheme.Hom.geometricallyConnected_strictLocalizationMap hf ξ
  have hy' : (ξ ≫ f).imagePoint = f y := by rw [Scheme.Hom.imagePoint_comp, hξ]
  have h₁ := hasSectionDepth_two_of_flat (φ := φ) (F := (etalePullback (ξ ≫ f).fromSpecStrictLocalization).obj F)
    (SectionMap.isInverseImage_ofFamily (isInverseImageMap_unit (Spec.map φ) _)) (by
      rw [puncturedClosedFibre_eq f ξ hφ]
      exact (h y hy).imp (fun hF ↦ (hasEtaleDepthAt_iff F _ 2).1 hF Ω (ξ ≫ f) hy')
        (Or.imp (fun hFX ↦ ⟨(hasEtaleDepthAt_iff F _ 1).1 hFX.1 Ω (ξ ≫ f) hy', (hFX.2 Ω ξ hξ).1 le_rfl⟩)
          fun hX ↦ (hX Ω ξ hξ).2 le_rfl))
  exact h₁.of_iso (strictLocalizationPullbackIso f F ξ hφ)

end SGA.SGA2.ExposeXIV
