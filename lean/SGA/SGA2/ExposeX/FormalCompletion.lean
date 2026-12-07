/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Formal.EtaleCovering
import SGA.SGA1.ExposeIX.EtaleCoveringsClosedFibre

/-!
# SGA 2, Exposé X, 1.1: étale coverings of the formal completion

Let `X` be a locally noetherian scheme, `Y ⊆ X` closed, `ℐ` an ideal of definition of `Y` and
`Y_n = (Y, (𝒪_X/ℐ^{n+1})|_Y)`. The formal completion `X̂` of `X` along `Y` is the colimit of the
`Y_n`, and an étale covering of `X̂` is a compatible system of étale coverings of the `Y_n`
(EGA I 10.13). SGA 2 X.1.1: the functor `Et(X̂) → Et(Y)` is an equivalence (SGA 1 I.8.4).

Here `Y` is a closed subscheme, given by its ideal sheaf `ℐ` (`Y : X.IdealSheafData`); `Y_n` is the
closed subscheme `V(ℐ^{n+1})` and `infinitesimalNeighbourhoods Y` the sequence `Y₀ ⟶ Y₁ ⟶ ⋯`; the
étale coverings of `X̂` are `Scheme.FormalFiniteEtale` of SGA 1 I.8.4
(`SGA.Foundations.Formal.EtaleCovering`), and `Y = Y₀`. The proof is SGA's: each `Yₙ ⟶ Yₙ₊₁` is a
surjective closed immersion, along which base change of étale coverings is an equivalence
(SGA 1 IX.1.7, `SGA.SGA1.ExposeIX.isEquivalence_finiteEtale_pullback_of_isClosedImmersion`).
No noetherian hypothesis is needed.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace SGA.SGA2.ExposeX

variable {X : Scheme.{u}} (Y : X.IdealSheafData)

private lemma pow_succ_le_pow (n : ℕ) : Y ^ (n + 1 + 1) ≤ Y ^ (n + 1) :=
  Scheme.IdealSheafData.le_def.mpr fun _ ↦ Ideal.pow_le_pow_right (Nat.le_succ _)

/-- The infinitesimal neighbourhoods `Yₙ = V(ℐ^{n+1})` of the closed subscheme `Y = V(ℐ)`, with
their inclusions `Yₙ ⟶ Yₙ₊₁`: a presentation of the formal completion of `X` along `Y`. -/
noncomputable def infinitesimalNeighbourhoods : ℕ ⥤ Scheme.{u} :=
  Functor.ofSequence (X := fun n ↦ (Y ^ (n + 1)).subscheme)
    fun n ↦ Scheme.IdealSheafData.inclusion (pow_succ_le_pow Y n)

private lemma isClosedImmersion_inclusion {I J : X.IdealSheafData} (h : I ≤ J) :
    IsClosedImmersion (Scheme.IdealSheafData.inclusion h) := by
  have : IsClosedImmersion (Scheme.IdealSheafData.inclusion h ≫ I.subschemeι) := by
    rw [Scheme.IdealSheafData.inclusion_subschemeι]
    infer_instance
  exact IsClosedImmersion.of_comp _ I.subschemeι

private lemma surjective_inclusion {I J : X.IdealSheafData} (h : I ≤ J)
    (hs : I.support = J.support) : Surjective (Scheme.IdealSheafData.inclusion h) := by
  refine ⟨fun x ↦ ?_⟩
  have hx : I.subschemeι x ∈ Set.range J.subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι, ← hs, ← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := hx
  refine ⟨y, I.subschemeι.isEmbedding.injective ?_⟩
  rw [← hy, ← Scheme.Hom.comp_apply, Scheme.IdealSheafData.inclusion_subschemeι]

instance : Scheme.IsThickeningSequence (infinitesimalNeighbourhoods Y) where
  isClosedImmersion n := by
    rw [infinitesimalNeighbourhoods, Functor.ofSequence_map_homOfLE_succ]
    exact isClosedImmersion_inclusion _
  surjective n := by
    rw [infinitesimalNeighbourhoods, Functor.ofSequence_map_homOfLE_succ]
    exact surjective_inclusion _ (by simp)

/-- X.1.1: let `Y` be a closed subscheme of a scheme `X`, `X̂` the formal completion of `X` along
`Y`, presented by the infinitesimal neighbourhoods `Yₙ = V(ℐ^{n+1})`. Then the functor
`Et(X̂) → Et(Y₀)`, restriction of an étale covering of `X̂` to `Y₀ = Y`, is an equivalence. -/
theorem isEquivalence_formalFiniteEtale_toZero :
    (Scheme.FormalFiniteEtale.toZero (infinitesimalNeighbourhoods Y)).IsEquivalence :=
  Scheme.FormalFiniteEtale.isEquivalence_toZero _ fun _ _ i _ _ ↦
    SGA.SGA1.ExposeIX.isEquivalence_finiteEtale_pullback_of_isClosedImmersion i

end SGA.SGA2.ExposeX
