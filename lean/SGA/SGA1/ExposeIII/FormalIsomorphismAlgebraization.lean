/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.FormalGeometry.AdicClosedSubschemeRigidity
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionProper.AdicFiniteAlgebraizationTags

/-!
# Isomorphisms of proper schemes and of their formal completions (III.5.9)

SGA 1 III.5.9 says that Proposition III.5.8 (extension of an isomorphism `Y₀ ≅ X₀` to an
isomorphism of formal schemes `𝔜 ≅ 𝔛`, flat over a complete local ring `A`) remains valid for
ordinary schemes `X`, `Y` proper over `A`. SGA deduces it from III.5.8 and from the fact that the
`A`-isomorphisms `Y ≅ X` correspond bijectively to the `A`-isomorphisms of the formal completions
(EGA III 5.4.1).

This file proves that second ingredient, `existsUnique_iso_of_adicBaseChange`, from the Stacks
Project in Lean (Tag 0A42, `AlgebraicGeometry.existsUnique_algebraization_adicBaseChangeMap_holds`).
III.5.9 itself is not proved: III.5.8 is only available for affine formal schemes
(`FormalIsomorphism.lean`).
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SGA.SGA1.ExposeIII

/-- III.5.9, the reduction to formal schemes (EGA III 5.4.1): let `A` be a noetherian ring,
complete for an ideal `I`, and `X`, `Y` proper over `A`. Every isomorphism of the formal
completions, i.e. every compatible system of isomorphisms `gₙ : Yₙ ≅ Xₙ` over
`Spec (A ⧸ Iⁿ⁺¹)`, is induced by a unique `A`-isomorphism `Y ≅ X`.

This is the statement SGA quotes to pass from III.5.8 to III.5.9; III.5.9 (existence of the
isomorphism of formal schemes under `H¹(X₀, 𝔤_{X₀/k}) = 0`) is not proved here. -/
theorem existsUnique_iso_of_adicBaseChange (A : Type u) [CommRing A] [IsNoetherianRing A]
    (I : Ideal A) [IsAdicComplete I A] {X Y : Scheme.{u}} (fX : X ⟶ Spec (.of A))
    (fY : Y ⟶ Spec (.of A)) [IsProper fX] [IsProper fY]
    (g : ∀ n, adicBaseChange A I fY n ≅ adicBaseChange A I fX n)
    (g_over : ∀ n, (g n).hom ≫ pullback.snd fX (adicThickeningι A I n) =
      pullback.snd fY (adicThickeningι A I n))
    (g_compatible : ∀ n, adicBaseChangeSucc A I fY n ≫ (g (n + 1)).hom =
      (g n).hom ≫ adicBaseChangeSucc A I fX n) :
    ∃! e : {e : Y ≅ X // e.hom ≫ fX = fY},
      ∀ n, adicBaseChangeMap A I e.1.hom e.2 n = (g n).hom := by
  obtain ⟨⟨a, ha⟩, hprop, huniq⟩ := existsUnique_algebraization_adicBaseChangeMap_holds A I
    inferInstance fY fX (fun n ↦ (g n).hom) g_over g_compatible
  subst ha
  have : IsIso a :=
    isIso_of_adicBaseChangeMap_isIso A I (Stacks.AdicClosedSubschemeRigidity.adicRigidity A I) fX
      a fun n ↦ by
        have h := hprop n
        dsimp only at h
        rw [h]
        infer_instance
  refine ⟨⟨asIso a, rfl⟩, hprop, ?_⟩
  rintro ⟨e, he⟩ hprop'
  exact Subtype.ext (Iso.ext (congrArg Subtype.val (huniq ⟨e.hom, he⟩ hprop')))

end SGA.SGA1.ExposeIII
