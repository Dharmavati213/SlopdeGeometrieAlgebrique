/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGAAffineSpaceChart
import SGA.Foundations.Analytic.TheoremB
import SGA.Foundations.Analytic.Modules
import SGA.Foundations.Cohomology.OpenEmbeddingCohomology

/-!
# Theorem B for `𝒪` transported along charts `ℂ^τ → Y`

Let `f : ℂ^τ → Y` be an open immersion of locally ringed spaces from `ℂ^τ` with its sheaf of
holomorphic functions (`modelSpace ℂ (τ → ℂ)`), for instance an affine-space chart of `X^an`
(`AnalyticGluing.affineChart`). Then `𝒪_Y(f(W)) ≅ 𝒪(W)` naturally in the open `W ⊆ ℂ^τ`
(`holomorphicAbSheafIsoRestrict`), so the cohomology of `𝒪_Y` on `f(W)` is that of `𝒪` on `W`
(`TopCat.Sheaf.H'AddEquivOfIsOpenEmbedding`). With Theorem B for `𝒪` on products of planes and
punctured planes (`AnalyticGeometry.H'_holomorphicAbSheaf_pi_subsingleton`), `𝒪_Y` has no higher
cohomology on `f(ℂᵃ × (ℂ*)ᵇ)` (`subsingleton_H'_unit_of_isOpenImmersion`).

This is the Leray acyclicity of the standard cover of `(ℙⁿ)^an` used in Serre's GAGA
(XII.4.3 on `ℙⁿ`, `GAGAProjectiveChart.lean`).
-/

noncomputable section

open CategoryTheory Topology TopologicalSpace Opposite AlgebraicGeometry AnalyticGeometry

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

variable {τ : Type} [Fintype τ] {Y : LocallyRingedSpace.{0}} (f : modelSpace ℂ (τ → ℂ) ⟶ Y)
  [LocallyRingedSpace.IsOpenImmersion f]

lemma isOpenEmbedding_base_of_isOpenImmersion : IsOpenEmbedding f.base :=
  (inferInstance : LocallyRingedSpace.IsOpenImmersion f).base_open

/-- For an open immersion `f : ℂ^τ → Y`, the holomorphic functions on `W ⊆ ℂ^τ` are the sections
of `𝒪_Y` over `f(W)`, naturally in `W` (as abelian groups). -/
def holomorphicAbSheafIsoRestrict :
    (holomorphicAbSheaf τ).obj ≅ (isOpenEmbedding_base_of_isOpenImmersion f).functor.op ⋙
      (LocallyRingedSpace.Modules.toAbSheaf (X := Y) (SheafOfModules.unit _)).obj :=
  NatIso.ofComponents
    (fun W ↦ (@asIso _ _ _ _ (PresheafedSpace.IsOpenImmersion.invApp f.toHom W.unop)
      (PresheafedSpace.IsOpenImmersion.instIsIsoInvApp f.toHom
        W.unop)).commRingCatIsoToRingEquiv.toAddEquiv.toAddCommGrpIso)
    fun {W W'} i ↦ by
      ext s
      exact congrArg (fun g ↦ g.hom s) (PresheafedSpace.IsOpenImmersion.inv_naturality f.toHom i)

/-- **Theorem B for `𝒪` along a chart**: for an open immersion `f : ℂ^τ → Y` and an open
`W ⊆ ℂ^τ` with `Hⁿ(W, 𝒪) = 0`, `Hⁿ(f(W), 𝒪_Y) = 0` (the open `V = f(W)` given up to equality of
sets). -/
lemma subsingleton_H'_unit_of_subsingleton {W : Opens (TopCat.of (τ → ℂ))} (V : Opens Y)
    (hV : (V : Set Y) = f.base '' (W : Set (τ → ℂ))) (n : ℕ)
    (h : Subsingleton ((holomorphicAbSheaf τ).H' n W)) :
    Subsingleton ((LocallyRingedSpace.Modules.toAbSheaf (X := Y) (SheafOfModules.unit _)).H' n V) :=
  TopCat.Sheaf.subsingleton_H'_of_isOpenEmbedding (isOpenEmbedding_base_of_isOpenImmersion f)
    (holomorphicAbSheafIsoRestrict f) n W V hV h

/-- **Theorem B for `𝒪` on `f(ℂᵃ × (ℂ*)ᵇ)`**: for an open immersion `f : ℂ^τ → Y` and a product
`W = ∏ₜ Ωₜ` of discs, planes, punctured planes and rectangles (`FactorKind`),
`Hⁿ(f(W), 𝒪_Y) = 0` for `n > 0`. -/
theorem subsingleton_H'_unit_of_isOpenImmersion (κ : τ → FactorKind) (V : Opens Y)
    (hV : (V : Set Y) = f.base '' Set.univ.pi fun t ↦ (κ t).domain) (n : ℕ) :
    Subsingleton
      ((LocallyRingedSpace.Modules.toAbSheaf (X := Y) (SheafOfModules.unit _)).H' (n + 1) V) :=
  subsingleton_H'_unit_of_subsingleton f (W := ⟨Set.univ.pi fun t ↦ (κ t).domain,
    isOpen_univ_pi fun t ↦ (κ t).isOpen_domain⟩) V hV (n + 1)
    (H'_holomorphicAbSheaf_pi_subsingleton κ n)

end AnalyticGluing

end SGA.SGA1.ExposeXII
