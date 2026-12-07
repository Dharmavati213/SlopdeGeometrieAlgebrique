/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.RelativeAbhyankarAnyBase

/-!
# SGA 1, Exposé XIII, 5.5 when the maximal points of the base have characteristic zero

`relativeAbhyankarOver_of_charZero_maximalPoints`: XIII 5.5 (existence) holds over every scheme `S` all
of whose maximal points have characteristic `0`. Nothing else is assumed: `S` may be non-normal and
non-noetherian, may have infinitely many branches at a point, and its other points may have positive
characteristic (for instance `S` flat over `ℤ`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

/-- If the maximal points of `S` have characteristic `0`, so do the branches of its strict
localizations. -/
lemma charZero_quotient_of_charZero_maximalPoints {S : Scheme.{u}} {Ω : Type u} [Field Ω]
    (ζ : Spec (.of Ω) ⟶ S)
    (h : ∀ t : S, IsMaximalPointOf Set.univ t → CharZero (S.residueField t))
    (𝔭 : Ideal ζ.strictLocalization) (h𝔭 : 𝔭 ∈ minimalPrimes ζ.strictLocalization) :
    CharZero (ζ.strictLocalization ⧸ 𝔭) := by
  have : 𝔭.IsPrime := h𝔭.1.1
  let z : Spec ζ.strictLocalization := ⟨𝔭, this⟩
  have hflat : Flat ζ.fromSpecStrictLocalization := by
    have h₁ : Flat (Spec.map ζ.toStrictLocalization) := by
      rw [Flat.SpecMap_iff]
      exact RingHom.flat_algebraMap_iff.mpr
        (inferInstance : Module.Flat (S.presheaf.stalk ζ.imagePoint) ζ.strictLocalization)
    exact inferInstanceAs (Flat (Spec.map ζ.toStrictLocalization ≫ S.fromSpecStalk ζ.imagePoint))
  -- the image of `z` is a maximal point of `S`
  have hmax : IsMaximalPointOf Set.univ (ζ.fromSpecStrictLocalization z) := by
    refine ⟨trivial, fun t' _ ht' ↦ ?_⟩
    obtain ⟨z', hz', rfl⟩ := Flat.generalizingMap ζ.fromSpecStrictLocalization ht'
    have hle : z'.asIdeal ≤ z.asIdeal := (PrimeSpectrum.le_iff_specializes _ _).mpr hz'
    have : z' = z := PrimeSpectrum.ext (le_antisymm hle (h𝔭.2 ⟨z'.isPrime, bot_le⟩ hle))
    rw [this]
  have hchar := h _ hmax
  -- compare residue fields
  let κ := 𝔭.ResidueField
  let m : Spec (.of κ) ⟶ Spec ζ.strictLocalization :=
    Spec.map (CommRingCat.ofHom (algebraMap ζ.strictLocalization κ))
  let c : Spec (.of κ) := closedPoint κ
  have hm : m c = z := by
    refine PrimeSpectrum.ext ?_
    change (maximalIdeal κ).comap (algebraMap ζ.strictLocalization κ) = 𝔭
    rw [maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot, Ideal.ker_algebraMap_residueField]
  let g : Spec (.of κ) ⟶ S := m ≫ ζ.fromSpecStrictLocalization
  have hg : g.imagePoint = ζ.fromSpecStrictLocalization z := by
    rw [← g.apply_eq_imagePoint c, Scheme.Hom.comp_apply, hm]
  have hchar' : CharZero (S.residueField g.imagePoint) := by rw [hg]; exact hchar
  have hκ : CharZero κ := charZero_of_injective_ringHom g.residueFieldEmbedding.hom.injective
  refine charZero_of_inj_zero fun n hn ↦ ?_
  have h₁ : (n : ζ.strictLocalization) ∈ 𝔭 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact hn
  have h₂ : algebraMap ζ.strictLocalization κ (n : ζ.strictLocalization) = 0 :=
    (Ideal.algebraMap_residueField_eq_zero).mpr h₁
  rw [map_natCast] at h₂
  exact Nat.cast_eq_zero.mp h₂

/-- **XIII 5.5 (relative Abhyankar lemma, existence) over every base whose maximal points have
characteristic `0`.** `S` is otherwise arbitrary: not normal, not noetherian, with points of positive
characteristic. The case of maximal points of characteristic `p > 0` is not covered (for normal
locally noetherian `S` it is `relativeAbhyankarOver_of_isIntegrallyClosed`). -/
theorem relativeAbhyankarOver_of_charZero_maximalPoints {S : Scheme.{u}}
    (h : ∀ t : S, IsMaximalPointOf Set.univ t → CharZero (S.residueField t)) :
    RelativeAbhyankarOver S := by
  intro X p ι _ f hf Ω _ _ ξ hξ V₁ _
  exact relativeAbhyankar_of_minimalPrimes_charZero ξ hf hξ V₁
    (charZero_quotient_of_charZero_maximalPoints (ξ ≫ p) h)

end SGA.SGA1.ExposeXIII
