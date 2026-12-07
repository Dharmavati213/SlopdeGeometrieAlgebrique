/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIII.FormalIsomorphismFlat
import SGA.SGA1.ExposeIII.FormalIsomorphismAlgebraization
import SGA.SGA1.ExposeIII.CurveLiftSmooth

/-!
# Isomorphisms of proper schemes over a complete local ring (III.5.9)

SGA 1 III.5.9: III.5.8 holds for ordinary schemes `X`, `Y` proper and flat over a complete local
ring `A`: if `X₀` is smooth over `k` and `H¹(X₀, 𝔤_{X₀/k}) = 0`, every `k`-isomorphism `Y₀ ≅ X₀`
extends to an `A`-isomorphism `Y ≅ X`, unique if moreover `H⁰(X₀, 𝔤_{X₀/k}) = 0`.

* `exists_iso_of_proper_of_flat`: existence;
* `existsUnique_iso_of_proper_of_flat`: existence and uniqueness.

Proof as in SGA: III.5.8 (`exists_isoSeq_of_flat`, `homSeq_eq_of_flat`) for the towers
`Xₙ = X ×_A A/𝔪ⁿ⁺¹` (`AlgebraicGeometry.adicBaseChange`), smooth over `A/𝔪ⁿ⁺¹` by the fibre
criterion (`CurveLift.smooth_of_isPullback`), then the algebraization of isomorphisms of
completions, EGA III 5.4.1 (`existsUnique_iso_of_adicBaseChange`, Stacks 0A42).
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open IsLocalRing

namespace SGA.SGA1.ExposeIII

attribute [local implicit_reducible]
  TopCat.Sheaf
  structureSheafRing
  SheafOfModules.toSheaf

attribute [local instance] Stacks.Thickenings.hasExtAbelianSheaf

section

variable (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

omit [IsNoetherianRing A] in
/-- The kernel of `A ⧸ 𝔪ⁿ⁺¹ ⟶ A ⧸ 𝔪` is maximal. -/
lemma isMaximal_ker_factorPow_maximalIdeal (n : ℕ) :
    (RingHom.ker
      (Ideal.Quotient.factorPow (maximalIdeal A) (by omega : 0 + 1 ≤ n + 1))).IsMaximal := by
  rw [Ideal.Quotient.factor_ker]
  have : (maximalIdeal A ^ (0 + 1)).IsMaximal := by rw [zero_add, pow_one]; infer_instance
  exact Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact Ideal.pow_le_pow_right (by omega))

omit [IsNoetherianRing A] in
/-- `A ⧸ 𝔪ⁿ⁺¹` is a local ring. -/
lemma isLocalRing_quotient_pow (n : ℕ) : IsLocalRing (A ⧸ maximalIdeal A ^ (n + 1)) := by
  have : Nontrivial (A ⧸ maximalIdeal A ^ (n + 1)) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top
      (Ideal.pow_le_self (by omega)))
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

variable {X : Scheme.{u}} (fX : X ⟶ Spec (.of A))

/-- The base changes `X ×_A A/𝔪ⁿ⁺¹` of a proper flat `A`-scheme with smooth closed fibre are
smooth (fibre criterion). -/
lemma smooth_adicBaseChange [IsProper fX] [Flat fX]
    [Smooth (pullback.snd fX (adicThickeningι A (maximalIdeal A) 0))] (n : ℕ) :
    Smooth (pullback.snd fX (adicThickeningι A (maximalIdeal A) n)) := by
  have := isLocalRing_quotient_pow A n
  have H := isPullback_seqComp (isPullback_adicBaseChangeSucc A (maximalIdeal A) fX) n
  rw [seqComp_adicThickeningSucc] at H
  exact CurveLift.smooth_of_isPullback (R := .of (A ⧸ maximalIdeal A ^ (n + 1)))
    (R₀ := .of (A ⧸ maximalIdeal A ^ (0 + 1))) _ _
    (Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (by omega)))
    (isMaximal_ker_factorPow_maximalIdeal A n) H

end

variable (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  [IsAdicComplete (maximalIdeal A) A] {X Y : Scheme.{u}} (fX : X ⟶ Spec (.of A))
  (fY : Y ⟶ Spec (.of A)) [IsProper fX] [IsProper fY] [Flat fX] [Flat fY]
  [Smooth (pullback.snd fX (adicThickeningι A (maximalIdeal A) 0))]

/-- III.5.9, existence: let `A` be a complete noetherian local ring with residue field `k`, and
`X`, `Y` proper and flat over `A`, with closed fibre `X₀` smooth over `k` and
`H¹(X₀, 𝔤_{X₀/k}) = 0`. Every `k`-isomorphism `e₀ : Y₀ ≅ X₀` of the closed fibres extends to an
`A`-isomorphism `Y ≅ X`.

The closed fibres are `adicBaseChange A 𝔪 _ 0`, over `Spec (A ⧸ 𝔪 ^ (0 + 1))`; `𝔤_{X₀/k}` is
`ℋom(Ω_{X₀/k}, 𝒪_{X₀})` and `H¹` is `CategoryTheory.Sheaf.H` of its underlying abelian sheaf. -/
theorem exists_iso_of_proper_of_flat
    (h1 : ∀ y : CategoryTheory.Sheaf.H.{u} ((SheafOfModules.toSheaf
      (adicBaseChange A (maximalIdeal A) fX 0).ringCatSheaf).obj
        (tangentSheafHom (pullback.snd fX (adicThickeningι A (maximalIdeal A) 0))).obj) 1,
      y = 0)
    (e₀ : adicBaseChange A (maximalIdeal A) fY 0 ≅ adicBaseChange A (maximalIdeal A) fX 0)
    (he₀ : e₀.hom ≫ pullback.snd fX (adicThickeningι A (maximalIdeal A) 0) =
      pullback.snd fY (adicThickeningι A (maximalIdeal A) 0)) :
    ∃ e : {e : Y ≅ X // e.hom ≫ fX = fY},
      adicBaseChangeMap A (maximalIdeal A) e.1.hom e.2 0 = e₀.hom := by
  have := smooth_adicBaseChange A fX
  obtain ⟨g, hg₀, hgp, hgc⟩ := exists_isoSeq_of_flat
    (isPullback_adicBaseChangeSucc A (maximalIdeal A) fX)
    (isPullback_adicBaseChangeSucc A (maximalIdeal A) fY) h1 e₀ he₀
  obtain ⟨e, he, -⟩ := existsUnique_iso_of_adicBaseChange A (maximalIdeal A) fX fY g hgp hgc
  exact ⟨e, by rw [he 0, hg₀]⟩

/-- III.5.9: with the hypotheses of `exists_iso_of_proper_of_flat`, if moreover
`H⁰(X₀, 𝔤_{X₀/k}) = 0`, the `A`-isomorphism `Y ≅ X` extending `e₀` is unique. -/
theorem existsUnique_iso_of_proper_of_flat
    (h1 : ∀ y : CategoryTheory.Sheaf.H.{u} ((SheafOfModules.toSheaf
      (adicBaseChange A (maximalIdeal A) fX 0).ringCatSheaf).obj
        (tangentSheafHom (pullback.snd fX (adicThickeningι A (maximalIdeal A) 0))).obj) 1,
      y = 0)
    (h0 : Subsingleton ((tangentSheafHom
      (pullback.snd fX (adicThickeningι A (maximalIdeal A) 0))).obj.val.obj (op ⊤)))
    (e₀ : adicBaseChange A (maximalIdeal A) fY 0 ≅ adicBaseChange A (maximalIdeal A) fX 0)
    (he₀ : e₀.hom ≫ pullback.snd fX (adicThickeningι A (maximalIdeal A) 0) =
      pullback.snd fY (adicThickeningι A (maximalIdeal A) 0)) :
    ∃! e : {e : Y ≅ X // e.hom ≫ fX = fY},
      adicBaseChangeMap A (maximalIdeal A) e.1.hom e.2 0 = e₀.hom := by
  have := smooth_adicBaseChange A fX
  obtain ⟨g, hg₀, hgp, hgc⟩ := exists_isoSeq_of_flat
    (isPullback_adicBaseChangeSucc A (maximalIdeal A) fX)
    (isPullback_adicBaseChangeSucc A (maximalIdeal A) fY) h1 e₀ he₀
  obtain ⟨e, he, huniq⟩ :=
    existsUnique_iso_of_adicBaseChange A (maximalIdeal A) fX fY g hgp hgc
  refine ⟨e, by dsimp only; rw [he 0, hg₀], fun e' he' ↦ huniq e' fun n ↦ ?_⟩
  -- the base changes of `e'` form a compatible system restricting to `e₀`, hence equal `g`
  have := homSeq_eq_of_flat (isPullback_adicBaseChangeSucc A (maximalIdeal A) fX)
    (isPullback_adicBaseChangeSucc A (maximalIdeal A) fY) h0 e₀
    (fun n ↦ adicBaseChangeMap A (maximalIdeal A) e'.1.hom e'.2 n) (fun n ↦ (g n).hom)
    (fun n ↦ adicBaseChangeMap_snd A (maximalIdeal A) _ _ n) hgp
    (fun n ↦ adicBaseChangeSucc_adicBaseChangeMap A (maximalIdeal A) _ _ n) hgc he'
    (by rw [hg₀])
  exact congrFun this n

end SGA.SGA1.ExposeIII
