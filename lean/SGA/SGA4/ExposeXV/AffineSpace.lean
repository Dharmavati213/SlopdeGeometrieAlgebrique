/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.LocalCompleteIntersection.Composition
import SGA.SGA4.ExposeXV.AsphericalMorphisms
import SGA.SGA4.ExposeXVI.SmoothBaseChangeGroups

/-!
# SGA 4 XV 2.2 for sheaves of groups: affine spaces

* `isOneAspherical_affineSpace`: the affine space over a separably closed field is `1`-aspherical for the primes which are invertible in the field.
* `isOneAsphericalMorphism_affineSpace`: XV 2.2. The morphism from the affine space over `Y` to `Y` is `1`-aspherical for the primes which are invertible on `Y`.

For the affine line over an algebraically closed field, this is SGA 1 XIII 2.12 for `g = 0`, `n = 1`.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry
open SGA.SGA1
open SGA.SGA1.ExposeXIII hiding FundamentalGroup
open SGA.SGA4.ExposeXVI

namespace SGA.SGA4.ExposeXV

/-- A scheme which is `1`-aspherical for a set of primes is `1`-aspherical for every smaller set. -/
lemma isOneAspherical_mono {L L' : Set ℕ} (h : L ⊆ L') {X : Scheme.{u}} (hX : IsOneAspherical L' X) : IsOneAspherical L X := by
  refine ⟨hX.1, fun Ω _ _ z ↦ ?_⟩
  have hs := hX.2 Ω z
  have key : ∀ σ : SGA1.ExposeXIII.FundamentalGroup z, σ ∈ proLKernel L (SGA1.ExposeXIII.FundamentalGroup z) := fun σ ↦ by
    have h₁ : σ ∈ proLKernel L' (SGA1.ExposeXIII.FundamentalGroup z) := (QuotientGroup.eq_one_iff _).1 (Subsingleton.elim _ _)
    rw [mem_proLKernel] at h₁ ⊢
    exact fun N hN ho hL ↦ h₁ N hN ho ⟨hL.1, fun p hp hd ↦ h (hL.2 p hp hd)⟩
  refine ⟨fun a b ↦ ?_⟩
  induction a using QuotientGroup.induction_on
  induction b using QuotientGroup.induction_on
  exact QuotientGroup.eq.2 (key _)

/-- A prime which is invertible on `Y` is invertible in the field of every geometric point of `Y`. -/
lemma primesInvertibleOn_subset_of_point {Y : Scheme.{u}} {K : Type u} [Field K] (s : Spec (.of K) ⟶ Y) : primesInvertibleOn Y ⊆ primesInvertibleOn (Spec (.of K)) := by
  intro ℓ hℓ
  rw [primesInvertibleOn_spec_field]
  refine ⟨hℓ.1, ?_⟩
  let _ : Algebra (Y.residueField s.imagePoint) K := s.residueFieldEmbedding.hom.toAlgebra
  rw [← Algebra.ringChar_eq (Y.residueField s.imagePoint) K]
  exact hℓ.2 _

/-- The affine line over an algebraically closed field is `1`-aspherical for the primes which are invertible in the field. -/
theorem isOneAspherical_affineLine_of_isAlgClosed (k : Type u) [Field k] [IsAlgClosed k] :
    IsOneAspherical (primesInvertibleOn (Spec (.of k))) (Spec (.of (Polynomial k))) := by
  refine ⟨inferInstanceAs (ConnectedSpace (PrimeSpectrum (Polynomial k))), fun Ω _ _ z ↦ ?_⟩
  have h₁ : primesInvertibleOn (Spec (.of k)) = primesDifferentFrom (ringChar k) := by
    rw [primesInvertibleOn_spec_field]
    ext ℓ
    exact and_congr_right fun _ ↦ ne_comm
  rw [h₁]
  have h₂ := affineLinePrimeToPTrivialStatement (ringChar k) k Ω z
  refine ⟨fun a b ↦ ?_⟩
  induction a using QuotientGroup.induction_on
  induction b using QuotientGroup.induction_on
  refine QuotientGroup.eq.2 ?_
  rw [h₂]
  trivial

/-- The affine line over a separably closed field is `1`-aspherical for the primes which are invertible in the field. -/
theorem isOneAspherical_affineLine (K : Type u) [Field K] [IsSepClosed K] : IsOneAspherical (primesInvertibleOn (Spec (.of K))) 𝔸(PUnit.{u + 1}; Spec (.of K)) := by
  let K₁ := AlgebraicClosure K
  let a : Spec (.of K₁) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K K₁))
  have hpb : IsPullback (AffineSpace.map PUnit.{u + 1} a) (𝔸(PUnit.{u + 1}; Spec (.of K₁)) ↘ Spec (.of K₁)) (𝔸(PUnit.{u + 1}; Spec (.of K)) ↘ Spec (.of K)) a :=
    AffineSpace.isPullback_map a
  have hgc : GeometricallyConnected (AffineSpace.map PUnit.{u + 1} a) :=
    MorphismProperty.of_isPullback hpb.flip (geometricallyConnected_specMap_of_isSepClosed K K₁)
  have hfl : Flat (AffineSpace.map PUnit.{u + 1} a) := MorphismProperty.of_isPullback hpb.flip (inferInstanceAs (Flat a))
  have hqc : QuasiCompact (AffineSpace.map PUnit.{u + 1} a) := MorphismProperty.of_isPullback hpb.flip (inferInstanceAs (QuasiCompact a))
  have hsa : Surjective a := ⟨fun _ ↦ ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  have hs : Surjective (AffineSpace.map PUnit.{u + 1} a) := MorphismProperty.of_isPullback hpb.flip hsa
  refine isOneAspherical_of_isPullback_of_geometricallyConnected (AffineSpace.map PUnit.{u + 1} a) ?_
  rw [← primesInvertibleOn_spec_extension K K₁]
  let e : 𝔸(PUnit.{u + 1}; Spec (.of K₁)) ≅ Spec (.of (Polynomial K₁)) :=
    AffineSpace.SpecIso PUnit.{u + 1} (.of K₁) ≪≫ Scheme.Spec.mapIso (MvPolynomial.pUnitAlgEquiv.{u, u} K₁).toRingEquiv.toCommRingCatIso.symm.op
  exact ObjectProperty.prop_of_iso (IsOneAspherical _) e.symm (isOneAspherical_affineLine_of_isAlgClosed K₁)

/-- The geometric fibres of an affine space are affine spaces. -/
lemma isOneAspherical_fibre_affineSpace {n : Type u} {L : Set ℕ} {Y : Scheme.{u}} {K : Type u} [Field K] (s : Spec (.of K) ⟶ Y)
    (h : IsOneAspherical L 𝔸(n; Spec (.of K))) : IsOneAspherical L (pullback (𝔸(n; Y) ↘ Y) s) :=
  ObjectProperty.prop_of_iso (IsOneAspherical L) (AffineSpace.isPullback_map (n := n) s).isoPullback h

/-- The affine space over a separably closed field is `1`-aspherical for the primes which are invertible in the field. -/
theorem isOneAspherical_affineSpace (n : Type u) [Finite n] (K : Type u) [Field K] [IsSepClosed K] :
    IsOneAspherical (primesInvertibleOn (Spec (.of K))) 𝔸(n; Spec (.of K)) := by
  induction n using Finite.induction_empty_option with
  | of_equiv e h =>
    rename_i α β
    let i : 𝔸(α; Spec (.of K)) ≅ 𝔸(β; Spec (.of K)) :=
      AffineSpace.SpecIso α (.of K) ≪≫ Scheme.Spec.mapIso (MvPolynomial.renameEquiv K e).toRingEquiv.toCommRingCatIso.symm.op ≪≫ (AffineSpace.SpecIso β (.of K)).symm
    exact ObjectProperty.prop_of_iso (IsOneAspherical _) i h
  | h_empty =>
    exact ObjectProperty.prop_of_iso (IsOneAspherical _) (asIso (𝔸(PEmpty.{u + 1}; Spec (.of K)) ↘ Spec (.of K))).symm (isOneAspherical_spec K)
  | h_option h =>
    rename_i α _
    let R := MvPolynomial α K
    let i : 𝔸(PUnit.{u + 1}; Spec (.of R)) ≅ 𝔸(Option α; Spec (.of K)) :=
      AffineSpace.SpecIso PUnit.{u + 1} (.of R) ≪≫
        Scheme.Spec.mapIso ((MvPolynomial.pUnitAlgEquiv.{u, u} R).toRingEquiv.trans (MvPolynomial.optionEquivLeft K α).symm.toRingEquiv).toCommRingCatIso.symm.op ≪≫
        (AffineSpace.SpecIso (Option α) (.of K)).symm
    refine ObjectProperty.prop_of_iso (IsOneAspherical _) i ?_
    have hR : IsOneAspherical (primesInvertibleOn (Spec (.of K))) (Spec (.of R)) :=
      ObjectProperty.prop_of_iso (IsOneAspherical _) (AffineSpace.SpecIso α (.of K)) h
    have hsm : Smooth (𝔸(PUnit.{u + 1}; Spec (.of R)) ↘ Spec (.of R)) := smooth_affineSpace_over _ _
    have hlz : (𝔸(PUnit.{u + 1}; Spec (.of R)) ↘ Spec (.of R)).IsLocallyZeroAcyclic :=
      (ExposeXV.isUniversallyLocallyZeroAcyclic_of_smooth _).isLocallyAcyclicFor
    refine isOneAspherical_of_fibres hlz (fun Ω _ _ s ↦ ?_) hR
    let _ : Algebra K Ω := ((Spec.preimage s).hom.comp (algebraMap K R)).toAlgebra
    have h₁ := isOneAspherical_affineLine Ω
    rw [primesInvertibleOn_spec_extension K Ω] at h₁
    exact isOneAspherical_fibre_affineSpace s h₁

/-- **XV.2.2 for sheaves of groups**: the morphism from the affine space over `Y` to `Y` is `1`-aspherical for the set of the primes which are invertible on `Y`. (As affine
spaces are stable under base change, it is universally `1`-aspherical.) -/
theorem isOneAsphericalMorphism_affineSpace (n : Type u) [Finite n] (Y : Scheme.{u}) : IsOneAsphericalMorphism (primesInvertibleOn Y) (𝔸(n; Y) ↘ Y) := by
  have hsm : Smooth (𝔸(n; Y) ↘ Y) := smooth_affineSpace_over _ _
  have haff : IsAffineHom (𝔸(n; Y) ↘ Y) := inferInstance
  have hqc : QuasiCompact (𝔸(n; Y) ↘ Y) := quasiCompact_of_isAffineHom _
  have hqs : QuasiSeparated (𝔸(n; Y) ↘ Y) := quasiSeparated_of_isAffineHom _
  refine isOneAsphericalMorphism_of_isOneAspherical_fibres (ExposeXV.isUniversallyLocallyZeroAcyclic_of_smooth _).isLocallyAcyclicFor fun Ω _ _ s ↦ ?_
  exact isOneAspherical_fibre_affineSpace s (isOneAspherical_mono (primesInvertibleOn_subset_of_point s) (isOneAspherical_affineSpace n Ω))

end SGA.SGA4.ExposeXV
