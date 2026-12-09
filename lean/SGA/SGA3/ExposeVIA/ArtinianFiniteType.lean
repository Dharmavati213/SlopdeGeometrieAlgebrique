/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import StacksFrontier.RingTheory.Nilpotent.Descent

/-!
# SGA 3, Exposé VI_A, 2.5.1 (i): "locally of finite type" over an artinian ring

Let `A` be an artinian local ring with residue field `k` and `X` an `A`-scheme. If `X ⊗_A k` is
locally of finite type over `k`, so is `X` over `A` (`locallyOfFiniteType_of_isArtinianRing`). More
generally `k` may be `A / I` for any nilpotent ideal `I` (`locallyOfFiniteType_of_isNilpotent`). On
an affine open `Spec R` of `X`: `R ⊗_A (A / I) = R / I R` is of finite type over `A / I`, so `R` is
of finite type over `A` (Stacks 0G8U, `finiteType_of_isNilpotent_quotient_finiteType`).

The "of finite type" half: quasi-compactness passes along the surjection `X ⊗_A (A / I) ⟶ X`
(`locallyOfFiniteType_and_quasiCompact_of_isNilpotent`). 2.5.1 (ii) (immersions) is in
`ArtinianImmersions`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct

namespace SGA.SGA3.ExposeVIA

/-- The affine case of VI_A 2.5.1 (i): if `Spec R ⊗_A (A / I) → Spec (A / I)` is locally of finite
type and `I` is nilpotent, then `R` is of finite type over `A`. -/
theorem finiteType_of_locallyOfFiniteType_pullback (A R : Type u) [CommRing A] [CommRing R]
    [Algebra A R] (I : Ideal A) (hI : IsNilpotent I)
    (h : LocallyOfFiniteType (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap A R)))
      (Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ I)))))) :
    Algebra.FiniteType A R := by
  have h1 : LocallyOfFiniteType ((pullbackSpecIso A R (A ⧸ I)).inv ≫ pullback.snd _ _) :=
    inferInstance
  rw [pullbackSpecIso_inv_snd] at h1
  have h2 := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 h1
  rw [CommRingCat.hom_ofHom] at h2
  have heq : (Algebra.TensorProduct.includeRight.toRingHom :
      A ⧸ I →+* R ⊗[A] (A ⧸ I)).comp (Ideal.Quotient.mk I) = algebraMap A (R ⊗[A] (A ⧸ I)) := by
    ext a
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeRight_apply, Algebra.algebraMap_eq_smul_one]
    rw [Algebra.TensorProduct.one_def, ← TensorProduct.tmul_smul, ← Algebra.algebraMap_eq_smul_one]
    rfl
  have h3 : (algebraMap A (R ⊗[A] (A ⧸ I))).FiniteType := by
    rw [← heq]
    exact h2.comp (RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective)
  have h3' : Algebra.FiniteType A (R ⊗[A] (A ⧸ I)) := RingHom.finiteType_algebraMap.mp h3
  have h4 : Algebra.FiniteType A (R ⧸ I.map (algebraMap A R)) :=
    Algebra.FiniteType.equiv h3'
      ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot R I).symm.restrictScalars A)
  have h5 : Algebra.FiniteType (A ⧸ I) (R ⧸ I.map (algebraMap A R)) :=
    Algebra.FiniteType.of_restrictScalars_finiteType A _ _
  exact finiteType_of_isNilpotent_quotient_finiteType A I R hI h5


/-- **VI_A 2.5.1 (i)** (locally of finite type): let `I` be a nilpotent ideal of `A` (for instance
the maximal ideal of an artinian local ring) and `f : X ⟶ Spec A`. If `X ⊗_A (A / I)` is locally of
finite type over `A / I`, then `X` is locally of finite type over `A`. -/
theorem locallyOfFiniteType_of_isNilpotent {A : Type u} [CommRing A] {I : Ideal A}
    (hI : IsNilpotent I) {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
    (h : LocallyOfFiniteType
      (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ I)))))) :
    LocallyOfFiniteType f := by
  have : IsZariskiLocalAtSource (@LocallyOfFiniteType) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType)
      (Q := @RingHom.FiniteType)
  let r := Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ I)))
  have key (R' : CommRingCat.{u}) (a : Spec R' ⟶ X) [IsOpenImmersion a] :
      LocallyOfFiniteType (a ≫ f) := by
    have hpb : LocallyOfFiniteType (pullback.snd (a ≫ f) r) := by
      rw [← pullbackRightPullbackFstIso_inv_snd_snd f r a]
      infer_instance
    obtain ⟨φ, hφ⟩ : ∃ φ : CommRingCat.of A ⟶ R', Spec.map φ = a ≫ f :=
      ⟨Spec.preimage (a ≫ f), Spec.map_preimage _⟩
    let : Algebra A R' := φ.hom.toAlgebra
    have e : CommRingCat.ofHom (algebraMap A R') = φ := rfl
    have hpb' : LocallyOfFiniteType
        (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap A R'))) r) := by
      rw [e, hφ]
      exact hpb
    have hR := finiteType_of_locallyOfFiniteType_pullback A R' I hI hpb'
    rw [← hφ, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr hR
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFiniteType) X.affineCover]
  intro i
  have : IsOpenImmersion (X.affineCover.f i) := X.affineCover.map_prop i
  exact @key _ (X.affineCover.f i) this

/-- **VI_A 2.5.1 (i)** (locally of finite type) over an artinian local ring `A` with residue
field `k`: if `X ⊗_A k` is locally of finite type over `k`, then `X` is locally of finite type over
`A`. -/
theorem locallyOfFiniteType_of_isArtinianRing {A : Type u} [CommRing A] [IsArtinianRing A]
    [IsLocalRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
    (h : LocallyOfFiniteType (pullback.snd f (Spec.map (CommRingCat.ofHom
      (algebraMap A (A ⧸ IsLocalRing.maximalIdeal A)))))) :
    LocallyOfFiniteType f := by
  have hI : IsNilpotent (IsLocalRing.maximalIdeal A) := by
    rw [← IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    exact IsArtinianRing.isNilpotent_jacobson_bot
  exact locallyOfFiniteType_of_isNilpotent hI f h

/-- `Spec (A / I) ⟶ Spec A` is surjective for a nilpotent ideal `I`. -/
lemma surjective_spec_quotient {A : Type u} [CommRing A] {I : Ideal A} (hI : IsNilpotent I) :
    Surjective (Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ I)))) := by
  constructor
  intro x
  have h : Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) = Set.univ := by
    rw [range_comap_of_surjective _ (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective,
      Ideal.mk_ker, PrimeSpectrum.zeroLocus_eq_univ_iff]
    intro a ha
    obtain ⟨n, hn⟩ := hI
    exact ⟨n, by simpa [hn] using Ideal.pow_mem_pow ha n⟩
  obtain ⟨y, hy⟩ := h ▸ Set.mem_univ x
  exact ⟨y, hy⟩

/-- **VI_A 2.5.1 (i)** (of finite type): if `I` is nilpotent and `X ⊗_A (A / I)` is of finite type
over `A / I`, then `X` is of finite type over `A`. -/
theorem locallyOfFiniteType_and_quasiCompact_of_isNilpotent {A : Type u} [CommRing A] {I : Ideal A}
    (hI : IsNilpotent I) {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
    [LocallyOfFiniteType (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ I)))))]
    [QuasiCompact (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ I)))))] :
    LocallyOfFiniteType f ∧ QuasiCompact f := by
  refine ⟨locallyOfFiniteType_of_isNilpotent hI f inferInstance, ?_⟩
  have := surjective_spec_quotient hI
  have : CompactSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ I)))) :
      Scheme) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd _ _)
  have hs : Function.Surjective (pullback.fst f (Spec.map (CommRingCat.ofHom
      (algebraMap A (A ⧸ I))))).base := (pullback.fst f _).surjective
  have : CompactSpace X := hs.compactSpace (pullback.fst f _).continuous
  infer_instance

end SGA.SGA3.ExposeVIA
