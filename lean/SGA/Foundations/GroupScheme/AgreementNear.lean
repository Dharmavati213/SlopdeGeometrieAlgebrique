/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.RingTheory.Filtration
import SGA.Foundations.SpecStalkLimit

/-!
# Immersions which are isomorphisms over a local scheme

* `Scheme.exists_lift_preimage`: let `p : Z ⟶ S` be quasi-compact and quasi-separated and let `i : E ⟶ Z` be locally of
  finite presentation. If `i` has a section over `Spec 𝒪_{S,s}`, it has a section over a neighbourhood of `s` (EGA IV 8.8.2).
* `isIso_of_forall_pow`: let `B` be a noetherian ring and `I` an ideal contained in the Jacobson radical. An immersion
  `E ⟶ Spec B` which has a section over every `Spec (B / I ^ n)` is an isomorphism (SGA 3 IX 5.0).
-/

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

/-- Let `p : Z ⟶ S` be quasi-compact and quasi-separated and let `i : E ⟶ Z` be locally of finite presentation. If `i` has a
section over `Z ×_S Spec 𝒪_{S,s}`, it has a section over the preimage of an open neighbourhood of `s`. -/
theorem Scheme.exists_lift_preimage {Z S E : Scheme.{u}} (p : Z ⟶ S) [QuasiCompact p] [QuasiSeparated p] (i : E ⟶ Z)
    [LocallyOfFinitePresentation i] (s : S) (l : pullback p (S.fromSpecStalk s) ⟶ E)
    (hl : l ≫ i = pullback.fst p (S.fromSpecStalk s)) :
    ∃ (U : S.Opens) (l' : (p ⁻¹ᵁ U).toScheme ⟶ E), s ∈ U ∧ IsAffineOpen U ∧ l' ≫ i = (p ⁻¹ᵁ U).ι := by
  obtain ⟨U, g, -, hg⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (preimageDiagram s p) (preimageDiagramTo s p (𝟙 Z)) i (preimageCone s p) (isLimitPreimageCone s p) l (by
      ext U
      simp [hl])
  exact ⟨U.1, g, U.2.2, U.2.1, by simpa using hg⟩

/-- An immersion to `Spec B` whose image contains the closed subset defined by an ideal of the Jacobson radical is a closed
immersion. -/
theorem isClosedImmersion_of_zeroLocus_subset {B : CommRingCat.{u}} {E : Scheme.{u}} (i : E ⟶ Spec B) [IsImmersion i]
    (I : Ideal B) (hI : I ≤ Ideal.jacobson ⊥) (h : PrimeSpectrum.zeroLocus (I : Set B) ⊆ Set.range i) :
    IsClosedImmersion i := by
  have htop : i.coborderRange = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨m, hm, hxm⟩ := Ideal.exists_le_maximal x.asIdeal x.2.ne_top
    let y : Spec B := ⟨m, hm.isPrime⟩
    have hy : y ∈ i.coborderRange := subset_coborder (h fun b hb ↦
      (Ideal.mem_sInf.mp (hI hb) ⟨bot_le, hm⟩ : b ∈ m))
    exact ((PrimeSpectrum.le_iff_specializes x y).mp hxm).mem_open i.coborderRange.2 hy
  have hι : IsIso i.coborderRange.ι := by rw [htop]; exact (Scheme.topIso (Spec B)).isIso_hom
  rw [← i.liftCoborder_ι]
  infer_instance

/-- Let `B` be a noetherian ring and `I` an ideal contained in the Jacobson radical of `B`. An immersion `i : E ⟶ Spec B` which
has a section over `Spec (B / I ^ n)` for every `n` is an isomorphism. -/
theorem isIso_of_forall_pow {B : CommRingCat.{u}} [IsNoetherianRing B] {E : Scheme.{u}} (i : E ⟶ Spec B) [IsImmersion i]
    (I : Ideal B) (hI : I ≤ Ideal.jacobson ⊥)
    (h : ∀ n : ℕ, ∃ l : Spec (.of (B ⧸ I ^ n)) ⟶ E, l ≫ i = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ n)))) :
    IsIso i := by
  have hc : IsClosedImmersion i := by
    refine isClosedImmersion_of_zeroLocus_subset i I hI ?_
    obtain ⟨l, hl⟩ := h 1
    intro x hx
    obtain ⟨y, hy⟩ : x ∈ Set.range (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ 1)))) := by
      rw [show Set.range (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ 1)))) =
        PrimeSpectrum.zeroLocus ((I ^ 1 : Ideal B) : Set B) from (range_comap_of_surjective _ _
          Ideal.Quotient.mk_surjective).trans (by rw [Ideal.mk_ker]), pow_one]
      exact hx
    exact ⟨l y, by rw [← Scheme.Hom.comp_apply, hl, hy]⟩
  obtain ⟨J, e, he⟩ := IsClosedImmersion.Spec_iff.mp hc
  have hJ : J = ⊥ := by
    rw [eq_bot_iff, ← Ideal.iInf_pow_smul_eq_bot_of_le_jacobson (M := B) I hI]
    refine le_iInf fun n b hb ↦ ?_
    obtain ⟨l, hl⟩ := h n
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (l ≫ e.hom)
    rw [he, ← Category.assoc, ← hφ, ← Spec.map_comp, Spec.map_inj] at hl
    have h0 : Ideal.Quotient.mk (I ^ n) b = 0 := by
      have := congr(($hl).hom b)
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply] at this
      rw [← this, Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero]
    simpa using Ideal.Quotient.eq_zero_iff_mem.mp h0
  subst hJ
  have : IsIso (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (⊥ : Ideal B)))) := by
    have : IsIso (CommRingCat.ofHom (Ideal.Quotient.mk (⊥ : Ideal B))) := by
      rw [ConcreteCategory.isIso_iff_bijective]
      exact ⟨(injective_iff_map_eq_zero _).mpr fun b hb ↦ by simpa using Ideal.Quotient.eq_zero_iff_mem.mp hb,
        Ideal.Quotient.mk_surjective⟩
    infer_instance
  rw [he]
  infer_instance

end AlgebraicGeometry
