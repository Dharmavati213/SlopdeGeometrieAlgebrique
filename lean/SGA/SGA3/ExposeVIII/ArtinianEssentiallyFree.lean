/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.Artinian.Ring
import SGA.SGA3.ExposeVIII.EssentiallyFreeExamples


/-!
# SGA 3, Exposé VIII, 6.2 a): over an artinian base, flat implies essentially free

* `free_of_flat_of_isNilpotent_maximalIdeal`: a flat module over a local ring with nilpotent
  maximal ideal is free, with no finiteness condition (the N.D.E. to 6.2: lift a basis of `k ⊗ M`;
  it is linearly independent by mathlib's `linearIndependent_of_flat`, and spans by Nakayama for a
  nilpotent ideal, `eq_top_of_sup_smul_eq_top_of_isNilpotent`).
* `isEssentiallyProjective_of_flat_of_isArtinianRing`: the converse in 6.2 a), over the spectrum of
  an artinian local ring; `isEssentiallyProjective_of_flat_of_isArtinianRing_of_spec`: over the
  spectrum of any artinian ring (each point is open, and `Spec A_s → {s}` is flat and surjective).
-/

open IsLocalRing TensorProduct CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA3.ExposeVIII

/-- Nakayama for a nilpotent ideal, with no finiteness: if `N + I M = M` and `I` is nilpotent,
then `N = M`. -/
theorem eq_top_of_sup_smul_eq_top_of_isNilpotent {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {I : Ideal R} (hI : IsNilpotent I) {N : Submodule R M}
    (h : N ⊔ I • (⊤ : Submodule R M) = ⊤) : N = ⊤ := by
  have key : ∀ k : ℕ, N ⊔ (I ^ k) • (⊤ : Submodule R M) = ⊤ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      refine top_le_iff.1 ?_
      calc (⊤ : Submodule R M) = N ⊔ (I ^ k) • (⊤ : Submodule R M) := ih.symm
        _ = N ⊔ (I ^ k) • (N ⊔ I • (⊤ : Submodule R M)) := by rw [h]
        _ = N ⊔ ((I ^ k) • N ⊔ (I ^ k) • I • (⊤ : Submodule R M)) := by rw [Submodule.smul_sup]
        _ ≤ N ⊔ (I ^ (k + 1)) • (⊤ : Submodule R M) := by
          have e : N ⊔ (I ^ k) • N = N := sup_eq_left.2 Submodule.smul_le_right
          rw [← sup_assoc, e, pow_succ, Submodule.mul_smul]
  obtain ⟨n, hn⟩ := hI
  simpa [hn] using key n

universe u

/-- A flat module over a local ring whose maximal ideal is nilpotent (for example an artinian local
ring) is free, with no finiteness condition (SGA 3 VIII 6.2, N.D.E.): lift a basis of `k ⊗ M`. -/
theorem free_of_flat_of_isNilpotent_maximalIdeal {R M : Type u} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] (hm : IsNilpotent (maximalIdeal R)) [Module.Flat R M] :
    Module.Free R M := by
  let b := Module.Free.chooseBasis (ResidueField R) ((ResidueField R) ⊗[R] M)
  have hsurj : Function.Surjective (TensorProduct.mk R (ResidueField R) M 1) :=
    TensorProduct.mk_surjective R M (ResidueField R) Ideal.Quotient.mk_surjective
  choose v hv using fun i ↦ hsurj (b i)
  have hvb : (TensorProduct.mk R (ResidueField R) M 1) ∘ v = b := funext hv
  have hli : LinearIndependent R v :=
    Module.IsLocalRing.linearIndependent_of_flat v (by rw [hvb]; exact b.linearIndependent)
  have hsp : Submodule.span R (Set.range v) = ⊤ := by
    refine eq_top_of_sup_smul_eq_top_of_isNilpotent hm ?_
    have hker : LinearMap.ker (TensorProduct.mk R (ResidueField R) M 1) =
        maximalIdeal R • (⊤ : Submodule R M) := LinearMap.ker_tensorProductMk M
    rw [← hker, ← Submodule.comap_map_eq, Submodule.map_span,
      ← Set.range_comp, hvb, ← Submodule.restrictScalars_span R (ResidueField R)
        Ideal.Quotient.mk_surjective, b.span_eq, Submodule.restrictScalars_top,
      Submodule.comap_top]
  exact Module.Free.of_basis (Module.Basis.mk hli hsp.ge)

/-- **VIII.6.2 a)**, the converse, over an artinian local base: a flat scheme over `Spec A` is
covered by affine open subsets whose rings are free over `A`. -/
lemma isCoveredByFree_of_flat_of_isArtinianRing {A : CommRingCat.{u}} [IsLocalRing A]
    [IsArtinianRing A] {Z : Scheme.{u}} (f : Z ⟶ Spec A) [Flat f] : IsCoveredByFree f := by
  intro z
  obtain ⟨R, v, hv, y, hy⟩ := Z.exists_Spec_apply_eq z
  refine ⟨R, Spec.preimage (v ≫ f), v, hv, ⟨y, hy⟩, (Spec.map_preimage _).symm, ?_⟩
  let : Algebra A R := (Spec.preimage (v ≫ f)).hom.toAlgebra
  have hflat : Flat (Spec.map (Spec.preimage (v ≫ f))) := by
    rw [Spec.map_preimage]
    infer_instance
  rw [HasRingHomProperty.Spec_iff (P := @Flat)] at hflat
  have : Module.Flat A R := hflat
  have hm : IsNilpotent (maximalIdeal A) := by
    rw [← IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    exact IsArtinianRing.isNilpotent_jacobson_bot
  exact free_of_flat_of_isNilpotent_maximalIdeal hm

/-- **VIII.6.2 a)**, the converse, over an artinian local base: a flat scheme over `Spec A` is
essentially projective (indeed covered by affine opens with free rings). -/
lemma isEssentiallyProjective_of_flat_of_isArtinianRing {A : CommRingCat.{u}} [IsLocalRing A]
    [IsArtinianRing A] {Z : Scheme.{u}} (f : Z ⟶ Spec A) [Flat f] : IsEssentiallyProjective f :=
  isEssentiallyProjective_of_isCoveredByProjective
    (isCoveredByFree_of_flat_of_isArtinianRing f).isCoveredByProjective

/-- **VIII.6.2 a)**, the converse, over the spectrum of any artinian ring: a flat scheme over
`Spec A` is essentially projective. Each point `s` is open; `Spec A_s → {s}` is flat and surjective,
and `A_s` is a local artinian ring. -/
lemma isEssentiallyProjective_of_flat_of_isArtinianRing_of_spec {A : CommRingCat.{u}}
    [IsArtinianRing A] {Z : Scheme.{u}} (f : Z ⟶ Spec A) [Flat f] : IsEssentiallyProjective f := by
  intro s
  have : DiscreteTopology (Spec A) := inferInstanceAs (DiscreteTopology (PrimeSpectrum A))
  obtain ⟨V, hV, hsV, hVs⟩ := exists_isAffineOpen_mem_and_subset
    (U := (⟨{s}, isOpen_discrete _⟩ : (Spec A).Opens)) (Set.mem_singleton s)
  let s' : PrimeSpectrum A := s
  let R := Localization.AtPrime s'.asIdeal
  let q : Spec (.of R) ⟶ Spec A := Spec.map (CommRingCat.ofHom (algebraMap A R))
  have hq : ∀ x, q x = s := by
    intro x
    let x' : PrimeSpectrum R := x
    have hx : x'.asIdeal = maximalIdeal R :=
      IsLocalRing.eq_maximalIdeal (IsArtinianRing.isMaximal_of_isPrime _)
    change PrimeSpectrum.comap (algebraMap A R) x' = s'
    ext1
    rw [PrimeSpectrum.comap_asIdeal, hx]
    exact IsLocalization.AtPrime.under_maximalIdeal R _
  have hrange : Set.range q ⊆ (V : Set (Spec A)) := by
    rintro _ ⟨x, rfl⟩
    rw [hq]
    exact hsV
  let p : Spec (.of R) ⟶ V := IsOpenImmersion.lift V.ι q (by rwa [Scheme.Opens.range_ι])
  have hp : p ≫ V.ι = q := IsOpenImmersion.lift_fac _ _ _
  have hqflat : Flat q := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  have hpb : IsPullback (𝟙 _) p q V.ι := by
    refine ⟨⟨by rw [Category.id_comp, hp]⟩, ⟨PullbackCone.IsLimit.mk _ (fun c ↦ c.fst)
      (fun c ↦ Category.comp_id _) (fun c ↦ ?_) (fun c m h₁ _ ↦ ?_)⟩⟩
    · rw [← cancel_mono V.ι, Category.assoc, hp, c.condition]
    · rw [← h₁, Category.comp_id]
  have : IsZariskiLocalAtTarget (@Flat : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @Flat (Q := RingHom.Flat)
  have hpflat : Flat p := IsZariskiLocalAtTarget.of_isPullback (P := @Flat) hpb hqflat
  have hpsurj : Surjective p := by
    refine ⟨fun v ↦ ?_⟩
    obtain ⟨x⟩ : Nonempty (Spec (.of R)) := inferInstanceAs (Nonempty (PrimeSpectrum R))
    refine ⟨x, V.ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hp, hq]
    exact (hVs v.2).symm
  refine ⟨V, hsV, hV, .of R, p, hpflat, hpsurj, ?_⟩
  have : IsLocalRing (CommRingCat.of R) := inferInstanceAs (IsLocalRing R)
  have : IsArtinianRing (CommRingCat.of R) := inferInstanceAs (IsArtinianRing R)
  exact (isCoveredByFree_of_flat_of_isArtinianRing _).isCoveredByProjective

end SGA.SGA3.ExposeVIII
