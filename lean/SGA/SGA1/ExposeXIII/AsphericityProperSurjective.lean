/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.AsphericityMilnorFibres

/-!
# SGA 1, Exposé XIII, 3.3: local `1`-asphericity descends along proper surjective morphisms

Let `f : X ⟶ S` be a morphism, and `p : Y ⟶ X` proper, surjective and of finite presentation.

* `isLocallyOneAspherical_of_isProper_of_surjective`: if `Y` is locally `1`-aspherical over `S` for a set `L` of primes, and if `X`, `Y ×_X Y` and
  `Y ×_X Y ×_X Y` are locally `0`-acyclic over `S`, then `X` is locally `1`-aspherical over `S` for `L`.
* `isUniversallyLocallyOneAspherical_of_isProper_of_surjective`: the same with "universally".

This is the last part of the proof of XIII 3.3.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Ring

/-- Let `O₀` be strictly henselian, and `K` a separably closed field which is algebraic over `O₀`. Then `O₀ → K` factors through a normal strictly henselian
domain `O` which is integral over `O₀` and has fraction field `K`. -/
theorem exists_normal_isIntegral_isFractionRing {O₀ K : Type u} [CommRing O₀] [IsStrictlyHenselian O₀] [Field K] [IsSepClosed K] [Algebra O₀ K]
    (halg : ∀ z : K, ∃ p : Polynomial O₀, p.map (algebraMap O₀ K) ≠ 0 ∧ Polynomial.aeval z p = 0) :
    ∃ (O : Type u) (_ : CommRing O) (_ : IsDomain O) (_ : IsIntegrallyClosed O) (_ : IsStrictlyHenselian O) (_ : Algebra O₀ O) (_ : Algebra O K),
      IsScalarTower O₀ O K ∧ Algebra.IsIntegral O₀ O ∧ IsFractionRing O K := by
  let A := O₀ ⧸ RingHom.ker (algebraMap O₀ K)
  let : Algebra A K := (Ideal.Quotient.lift _ (algebraMap O₀ K) fun _ h => h).toAlgebra
  have : IsScalarTower O₀ A K := .of_algebraMap_eq fun _ => rfl
  have hAK : Function.Injective (algebraMap A K) := RingHom.lift_injective_of_ker_le_ideal _ _ le_rfl
  have hdomA : IsDomain A := hAK.isDomain (algebraMap A K)
  have hlocA : IsLocalRing A := IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have hshA : IsStrictlyHenselian A := IsStrictlyHenselian.of_finite (A := O₀) A
  have hAKalg : Algebra.IsAlgebraic A K := ⟨fun z => by
    obtain ⟨p, hp, hpz⟩ := halg z
    refine ⟨p.map (algebraMap O₀ A), fun h0 => hp ?_, ?_⟩
    · rw [IsScalarTower.algebraMap_eq O₀ A K, ← Polynomial.map_map, h0, Polynomial.map_zero]
    · rw [Polynomial.aeval_map_algebraMap, hpz]⟩
  let O := integralClosure A K
  have hfrO : IsFractionRing O K := integralClosure.isFractionRing_of_algebraic fun x hx => hAK (hx.trans (map_zero _).symm)
  have hicO : IsIntegrallyClosed O := (isIntegrallyClosed_iff K).2 fun {w} hw => ⟨⟨w, isIntegral_trans (R := A) (A := O) w hw⟩, rfl⟩
  have hlocO : IsLocalRing O := HenselianLocalRing.isLocalRing_of_isIntegral A fun e he => IsIdempotentElem.iff_eq_zero_or_one.1 he
  have hshO : IsStrictlyHenselian O := isStrictlyHenselian_of_isIntegral A O
  have hO₀O : Algebra.IsIntegral O₀ O := ⟨fun o => by
    have h1 : IsIntegral A o := Algebra.IsIntegral.isIntegral o
    exact isIntegral_trans (R := O₀) (A := A) o h1⟩
  exact ⟨O, inferInstance, inferInstance, hicO, hshO, inferInstance, inferInstance, inferInstance, hO₀O, hfrO⟩

/-- The spectrum of the fraction field of a domain is the generic point. -/
theorem exists_iso_functionField {O : CommRingCat.{u}} [IsDomain O] {K : Type u} [Field K] (ψ : O ⟶ .of K)
    (hψ : letI := ψ.hom.toAlgebra; IsFractionRing O K) :
    ∃ i : Spec (.of K) ⟶ Spec (Spec O).functionField, IsIso i ∧ i ≫ (Spec O).fromSpecStalk (genericPoint (Spec O)) = Spec.map ψ := by
  let : Algebra O K := ψ.hom.toAlgebra
  have hfr : IsFractionRing O K := hψ
  have hinj : Function.Injective ψ.hom := IsFractionRing.injective O K
  have hgen : Spec.map ψ (closedPoint K) = genericPoint (Spec O) := by
    refine (genericPoint_spec (Spec O)).eq ?_ |>.symm
    rw [isGenericPoint_def]
    have hpt : (Spec.map ψ (closedPoint K) : Spec O) = (⊥ : PrimeSpectrum O) := by
      refine PrimeSpectrum.ext ?_
      ext a
      change ψ.hom a ∈ maximalIdeal K ↔ a ∈ (⊥ : Ideal O)
      rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot, Ideal.mem_bot]
      exact ⟨fun h ↦ hinj (h.trans (map_zero _).symm), fun h ↦ by rw [h, map_zero]⟩
    rw [hpt]
    exact (PrimeSpectrum.closure_singleton (⊥ : PrimeSpectrum O)).trans (by
      refine Set.eq_univ_of_forall fun P ↦ ?_
      rw [PrimeSpectrum.mem_zeroLocus]
      intro a ha
      have h₁ : a ∈ (⊥ : Ideal O) := ha
      rw [Ideal.mem_bot] at h₁
      rw [h₁]
      exact zero_mem _)
  obtain ⟨i, hi⟩ := exists_comp_fromSpecStalk_eq (Spec.map ψ) hgen
  refine ⟨i, ?_, hi⟩
  obtain ⟨θ, rfl⟩ := Spec.map_surjective i
  let σ : O ⟶ (Spec O).functionField := Spec.preimage ((Spec O).fromSpecStalk (genericPoint (Spec O)))
  have hσ : σ ≫ θ = ψ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, hi]
  have hb : Function.Bijective θ.hom := by
    refine ⟨RingHom.injective θ.hom, fun k ↦ ?_⟩
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := O) k
    refine ⟨σ.hom a / σ.hom b, ?_⟩
    have h₁ (c : O) : θ.hom (σ.hom c) = algebraMap O K c := congr($hσ c)
    rw [map_div₀, h₁, h₁]
  have : IsIso θ := (ConcreteCategory.isIso_iff_bijective θ).2 hb
  infer_instance

/-- The surjective étale coverings of the spectrum of a strictly henselian ring have sections. -/
theorem exists_section_of_iso_spec {Z : Scheme.{u}} {B : CommRingCat.{u}} [IsStrictlyHenselian B] (i : Z ≅ Spec B) {X : Scheme.{u}} (b : X ⟶ Z) [Etale b]
    [Surjective b] : ∃ σ : Z ⟶ X, σ ≫ b = 𝟙 Z := by
  let Ω := AlgebraicClosure (ResidueField B)
  let α : B ⟶ .of Ω := CommRingCat.ofHom ((algebraMap (ResidueField B) Ω).comp (residue B))
  have hα : IsLocalHom α.hom := inferInstanceAs (IsLocalHom ((algebraMap (ResidueField B) Ω).comp (residue B)))
  obtain ⟨x₀, hx₀⟩ := b.surjective ((Spec.map α ≫ i.inv) default)
  obtain ⟨w, hw, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed b (Spec.map α ≫ i.inv) x₀ hx₀
  obtain ⟨g, hg, -⟩ := Scheme.exists_lift_of_isStrictlyHenselian α i.inv b w hw
  exact ⟨i.hom ≫ g, by rw [Category.assoc, hg, Iso.hom_inv_id]⟩

end Ring

section Main

variable {X S Y : Scheme.{u}} {f : X ⟶ S} {L : Set ℕ}

/-- Let `x` be a geometric point of `X`, `X~` and `S~` the strict localizations, `s' : S' ⟶ S~` integral, and `Z = X~ ×_{S~} S'`. Let `R` be an `X`-scheme which is
locally acyclic over `S`. Then `R ×_X Z` is locally acyclic over `S'`. -/
theorem isLocallyAcyclicFor_strictLocalization {P : ObjectProperty Scheme.{u}} [P.IsClosedUnderIsomorphisms] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ X) {S' : Scheme.{u}} (s' : S' ⟶ Spec (x ≫ f).strictLocalization) [IsIntegralHom s'] {R RZ : Scheme.{u}} {r : R ⟶ X} {b : RZ ⟶ R}
    {rZ : RZ ⟶ pullback (f.strictLocalizationMap x) s'}
    (h : IsPullback b rZ r (pullback.fst (f.strictLocalizationMap x) s' ≫ x.fromSpecStrictLocalization)) (hr : (r ≫ f).IsLocallyAcyclicFor P) :
    (rZ ≫ pullback.snd (f.strictLocalizationMap x) s').IsLocallyAcyclicFor P := by
  let ρ := x.fromSpecStrictLocalization
  let R₁ := pullback r ρ
  let r₁ : R₁ ⟶ Spec x.strictLocalization := pullback.snd r ρ
  have hR₁ : IsPullback (pullback.fst r ρ) r₁ r ρ := IsPullback.of_hasPullback r ρ
  have hw : WeaklyEtale (pullback.fst r ρ) := MorphismProperty.pullback_fst r ρ (inferInstanceAs (WeaklyEtale ρ))
  have h₁ : (pullback.fst r ρ ≫ r ≫ f).IsLocallyAcyclicFor P := hr.comp_weaklyEtale (pullback.fst r ρ)
  have h₂ : pullback.fst r ρ ≫ r ≫ f = (r₁ ≫ f.strictLocalizationMap x) ≫ (x ≫ f).fromSpecStrictLocalization := by
    rw [Category.assoc, Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization, reassoc_of% hR₁.w]
  rw [h₂] at h₁
  have h₃ : (r₁ ≫ f.strictLocalizationMap x).IsLocallyAcyclicFor P := h₁.of_comp_weaklyEtale _
  let c : RZ ⟶ R₁ := hR₁.lift b (rZ ≫ pullback.fst (f.strictLocalizationMap x) s') (by rw [h.w, Category.assoc])
  have hc₁ : c ≫ pullback.fst r ρ = b := hR₁.lift_fst _ _ _
  have hc₂ : c ≫ r₁ = rZ ≫ pullback.fst (f.strictLocalizationMap x) s' := hR₁.lift_snd _ _ _
  have h₄ : IsPullback c rZ r₁ (pullback.fst (f.strictLocalizationMap x) s') := by
    refine IsPullback.of_right (h₁₂ := pullback.fst r ρ) (h₂₂ := ρ) (v₁₃ := r) ?_ hc₂ hR₁
    rw [hc₁]
    exact h
  exact isLocallyAcyclicFor_of_isPullback h₃ (h₄.paste_vert (IsPullback.of_hasPullback (f.strictLocalizationMap x) s'))
    (Scheme.Hom.isLocallyIntegral_of_isIntegralHom s')

/-- **The last part of the proof of XIII 3.3**: let `p : Y ⟶ X` be proper, surjective and of finite presentation. If `Y` is locally `1`-aspherical over `S` for `L`, and if
`X`, `Y ×_X Y` and `Y ×_X Y ×_X Y` are locally `0`-acyclic over `S`, then `X` is locally `1`-aspherical over `S` for `L`.

SGA asks that `Y` is smooth over `S` and that `L` consists of primes which are invertible on `S`. Here only the result of SGA 4 XV 2.1 is used. -/
theorem isLocallyOneAspherical_of_isProper_of_surjective (p : Y ⟶ X) [IsProper p] [Surjective p] [LocallyOfFinitePresentation p] (h₀ : f.IsLocallyZeroAcyclic)
    (h₁ : IsLocallyOneAspherical L (p ≫ f)) (h₂ : ((pullback.fst p p ≫ p) ≫ f).IsLocallyZeroAcyclic)
    (h₃ : ((pullback.fst (pullback.fst p p ≫ p) p ≫ pullback.fst p p ≫ p) ≫ f).IsLocallyZeroAcyclic) : IsLocallyOneAspherical L f := by
  intro Ω _ _ x K _ _ t ht
  have hconn : ConnectedSpace ↥(pullback (f.strictLocalizationMap x) t : Scheme.{u}) := h₀ Ω x K t ht
  obtain ⟨κ, rfl⟩ := Spec.map_surjective t
  -- the normal base
  let O₀ := (x ≫ f).strictLocalization
  let _ : Algebra O₀ K := κ.hom.toAlgebra
  obtain ⟨O', _, _, _, _, _, _, htow, hint, hfr⟩ := exists_normal_isIntegral_isFractionRing (O₀ := O₀) (K := K)
    (fun z ↦ exists_polynomial_of_isAlgebraicPoint κ ht z)
  let O : CommRingCat.{u} := .of O'
  have hOsh : IsStrictlyHenselian O := ‹IsStrictlyHenselian O'›
  have hOic : IsIntegrallyClosed O := ‹IsIntegrallyClosed O'›
  have hOd : IsDomain O := ‹IsDomain O'›
  let φ : O₀ ⟶ O := CommRingCat.ofHom (algebraMap O₀ O')
  let ψ : O ⟶ .of K := CommRingCat.ofHom (algebraMap O' K)
  have hφψ : φ ≫ ψ = κ := CommRingCat.hom_ext (IsScalarTower.algebraMap_eq O₀ O' K).symm
  have hφi : IsIntegralHom (Spec.map φ) := IsIntegralHom.SpecMap_iff.2 hint.isIntegral
  have hnor : IsNormal (Spec O) := isNormal_spec_of_isIntegrallyClosed O'
  obtain ⟨i, hi, hiη⟩ := exists_iso_functionField ψ (by
    have h₄ : ψ.hom.toAlgebra = (inferInstance : Algebra O' K) := Algebra.algebra_ext _ _ fun _ ↦ rfl
    rw [h₄]
    exact hfr)
  have hfs : IsSepClosed (Spec O).functionField := by
    obtain ⟨θ, hθ⟩ := Spec.map_surjective i
    have hθi : IsIso θ := by
      have : IsIso (Spec.map θ) := by rw [hθ]; exact hi
      exact (ConcreteCategory.isIso_iff_bijective θ).2 (isIso_SpecMap_iff.1 this)
    exact IsSepClosed.of_ringEquiv' (asIso θ).commRingCatIsoToRingEquiv.symm
  -- the strictly local scheme over it
  let s' : Spec O ⟶ Spec O₀ := Spec.map φ
  let Z := pullback (f.strictLocalizationMap x) s'
  let z : Z ⟶ Spec O := pullback.snd (f.strictLocalizationMap x) s'
  let ζ : Z ⟶ X := pullback.fst (f.strictLocalizationMap x) s' ≫ x.fromSpecStrictLocalization
  let η := (Spec O).fromSpecStalk (genericPoint (Spec O))
  -- the generic fibre
  let V := pullback z η
  have hj : IsPullback (pullback.fst z η) (pullback.snd z η) z η := IsPullback.of_hasPullback z η
  have hts : i ≫ η ≫ s' = Spec.map κ := by rw [← Category.assoc, hiη, ← Spec.map_comp, hφψ]
  have hM : IsPullback (pullback.fst z η ≫ pullback.fst (f.strictLocalizationMap x) s') (pullback.snd z η ≫ inv i) (f.strictLocalizationMap x) (Spec.map κ) := by
    have h₄ := hj.paste_horiz (IsPullback.of_hasPullback (f.strictLocalizationMap x) s')
    exact IsPullback.of_iso h₄ (Iso.refl _) (Iso.refl _) (asIso i).symm (Iso.refl _) (by simp) (by simp) (by simp) (by simp [← hts])
  let ι : pullback (f.strictLocalizationMap x) (Spec.map κ) ≅ V := (IsPullback.of_hasPullback _ _).isoIsPullback _ _ hM
  have hVconn : ConnectedSpace ↥V := ObjectProperty.prop_of_iso (fun T : Scheme.{u} ↦ ConnectedSpace T) ι hconn
  refine ObjectProperty.prop_of_iso (IsOneAspherical L) ι.symm ?_
  -- the base change of `Y`
  let pZ : pullback p ζ ⟶ Z := pullback.snd p ζ
  have ha : IsPullback (pullback.fst p ζ) pZ p ζ := IsPullback.of_hasPullback p ζ
  obtain ⟨c₂, hc₂⟩ := isPullback_fst_comp ha ha
  obtain ⟨c₃, hc₃⟩ := isPullback_fst_comp ha hc₂
  have k₁ : IsLocallyOneAspherical L (pZ ≫ z) := isLocallyAcyclicFor_strictLocalization x s' ha h₁
  have k₂ : ((pullback.fst pZ pZ ≫ pZ) ≫ z).IsLocallyZeroAcyclic := isLocallyAcyclicFor_strictLocalization x s' hc₂ h₂
  have k₃ : ((pullback.fst (pullback.fst pZ pZ ≫ pZ) pZ ≫ pullback.fst pZ pZ ≫ pZ) ≫ z).IsLocallyZeroAcyclic :=
    isLocallyAcyclicFor_strictLocalization x s' hc₃ h₃
  -- the coverings of `Z` have sections
  let C₀ := x.strictLocalization
  let _ : Algebra O₀ C₀ := (strictLocalizationHom f x).hom.toAlgebra
  have hlocal : IsLocalHom (algebraMap O₀ C₀) := isLocalHom_strictLocalizationHom f x
  have hlocal' : IsLocalHom (algebraMap O₀ O') := by
    rw [isLocalHom_iff_comap_closedPoint]
    refine PrimeSpectrum.ext ?_
    have h₄ : ((maximalIdeal O').comap (algebraMap O₀ O')).IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := O₀) (maximalIdeal O')
    exact eq_maximalIdeal h₄
  have hloc : IsLocalRing (C₀ ⊗[O₀] O') := isLocalRing_tensorProduct O₀ C₀ O'
  have hsh : IsStrictlyHenselian (C₀ ⊗[O₀] O') := isStrictlyHenselian_of_isIntegral C₀ (C₀ ⊗[O₀] O')
  let e : Z ≅ Spec (.of (C₀ ⊗[O₀] O')) := pullback.congrHom (specMap_strictLocalizationHom f x).symm rfl ≪≫ pullbackSpecIso O₀ C₀ O'
  have hsh' : IsStrictlyHenselian (CommRingCat.of (C₀ ⊗[O₀] O')) := hsh
  refine isOneAspherical_generic_of_isProper hj pZ k₁ ?_ ?_ fun X' b _ _ _ ↦ exists_section_of_iso_spec e b
  · simpa only [Category.assoc] using k₂
  · simpa only [Category.assoc] using k₃

/-- The last part of the proof of XIII 3.3, with "universally". -/
theorem isUniversallyLocallyOneAspherical_of_isProper_of_surjective (p : Y ⟶ X) [IsProper p] [Surjective p] [LocallyOfFinitePresentation p]
    (h₀ : f.IsUniversallyLocallyZeroAcyclic) (h₁ : IsUniversallyLocallyOneAspherical L (p ≫ f))
    (h₂ : ((pullback.fst p p ≫ p) ≫ f).IsUniversallyLocallyZeroAcyclic)
    (h₃ : ((pullback.fst (pullback.fst p p ≫ p) p ≫ pullback.fst p p ≫ p) ≫ f).IsUniversallyLocallyZeroAcyclic) :
    IsUniversallyLocallyOneAspherical L f := by
  intro S' X' g g' f' hsq
  let p' : pullback p g' ⟶ X' := pullback.snd p g'
  have ha : IsPullback (pullback.fst p g') p' p g' := IsPullback.of_hasPullback p g'
  obtain ⟨c₂, hc₂⟩ := isPullback_fst_comp ha ha
  obtain ⟨c₃, hc₃⟩ := isPullback_fst_comp ha hc₂
  exact isLocallyOneAspherical_of_isProper_of_surjective p' (h₀ g g' f' hsq) (h₁ g _ _ (ha.paste_vert hsq)) (h₂ g _ _ (hc₂.paste_vert hsq))
    (h₃ g _ _ (hc₃.paste_vert hsq))

end Main

end SGA.SGA1.ExposeXIII
