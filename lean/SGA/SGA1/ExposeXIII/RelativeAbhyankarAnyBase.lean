/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.RelativeAbhyankarBranchModel

/-!
# SGA 1, Exposé XIII, 5.5 over an arbitrary base

* `relativeAbhyankar_of_modelsEventuallyTame`: XIII 5.5, existence, over any base `S`, when the models
  of `V₁` are tamely ramified along every branch `O/𝔭` of `O = 𝒪^{sh}_{S,s̄}`, once they are large
  enough (`ModelsEventuallyTame`).
* `relativeAbhyankar_of_minimalPrimes_charZero`: XIII 5.5, existence, over any base `S` whose maximal points have
  characteristic `0`. The residue characteristics at the other points are arbitrary, `S` need not be
  normal nor noetherian, and tameness is automatic.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace
open scoped TensorProduct

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV SGA.SGA1.ExposeIX

section Abstract

variable {O A : Type u} [CommRing O] [CommRing A] [Algebra O A] {I : Type} [Fintype I] (a : I → A)

variable (O) in
/-- The models of `V₁` are tamely ramified along the branch given by `O → K`, once they contain enough
elements: there are finite sets `s ⊆ A` and `S' ⊆ K` (integral over `O`) such that every model whose
functions hit `s` is tame over every normal finite type subring `R ⊇ S'` of `K`. -/
def ModelsEventuallyTame {U₁ : (Spec (.of A)).Opens} (V₁ : FEt (U₁ : Scheme.{u})) (K : Type u)
    [Field K] [Algebra O K] : Prop :=
  ∃ (s : Finset A) (S' : Finset K), (∀ x ∈ S', IsIntegral O x) ∧
    ∀ (k : ℕ) (R₀ : Type u) [CommRing R₀] (ρ : R₀ →+* O) (B₀ : Type u) [CommRing B₀]
      [Algebra (MvPolynomial (I ⊕ Fin k) R₀) B₀] [Algebra.Etale (MvPolynomial (I ⊕ Fin k) R₀) B₀]
      (β : B₀ →+* A) (U₀ : (Spec (.of B₀)).Opens) (V₀ : FEt (U₀ : Scheme.{u}))
      (u : (U₁ : Scheme.{u}) ⟶ U₀),
      (∀ x, β (algebraMap (MvPolynomial (I ⊕ Fin k) R₀) B₀ (MvPolynomial.C x)) =
        algebraMap O A (ρ x)) →
      (∀ i, β (modelCoord (κ := Fin k) R₀ B₀ i) = a i) →
      U₀ = PrimeSpectrum.basicOpen (∏ i : I, modelCoord (κ := Fin k) R₀ B₀ i) →
      u ≫ U₀.ι = U₁.ι ≫ Spec.map (CommRingCat.ofHom β) →
      Nonempty (V₁ ≅ (FEt.pullback u).obj V₀) → (∀ x ∈ s, x ∈ Set.range β) →
      ∀ (C : Subalgebra O K) (R : Subalgebra ℤ K) (r : R →+* C), R.FG → IsIntegrallyClosed R →
        (↑S' : Set K) ⊆ R → (∀ x, (r x : K) = x) →
        ModelIsTame (O := O) (A := A) (I := I) (κ := Fin k) (R₀ := R₀) β C R r V₀

/-- In characteristic `0`, models are tame. -/
theorem modelsEventuallyTame_of_charZero {U₁ : (Spec (.of A)).Opens} (V₁ : FEt (U₁ : Scheme.{u}))
    (K : Type u) [Field K] [Algebra O K] [CharZero K] : ModelsEventuallyTame O a V₁ K := by
  refine ⟨∅, ∅, by simp, ?_⟩
  intro k R₀ _ ρ B₀ _ _ _ β U₀ V₀ u _ _ hU₀ _ _ _ C R r hR _ _ hr
  have hnoeth : IsNoetherianRing R := by
    have : Algebra.FiniteType ℤ R := (Subalgebra.fg_iff_finiteType R).mp hR
    exact Algebra.FiniteType.isNoetherianRing ℤ R
  have : CharZero R := ⟨fun m n h ↦ by
    have := congrArg (Subtype.val : R → K) h
    exact_mod_cast this⟩
  exact modelIsTame_of_charZero β C R r hU₀ V₀

/-- One branch, abstractly: if `V₁` has models hitting any finite set of functions, the models are
eventually tame along `K`, and the Kummer coverings have connected geometric fibres over `Spec O`, then
some Kummer covering makes `V₁` trivial over `O/𝔭`. -/
theorem exists_hasSections_quotientSpec [IsStrictlyHenselian O] [IsStrictlyHenselian A]
    [IsLocalHom (algebraMap O A)] (ha : ∀ i, a i ∈ maximalIdeal A) {U₁ : (Spec (.of A)).Opens}
    (V₁ : FEt (U₁ : Scheme.{u})) (𝔭 : Ideal O) [𝔭.IsPrime] (K : Type u) [Field K] [Algebra O K]
    (hker : RingHom.ker (algebraMap O K) = 𝔭) (ht : ModelsEventuallyTame O a V₁ K)
    (hmodel : ∀ s : Finset A, ∃ (R₀ : Type u) (_ : CommRing R₀) (_ : Algebra.FiniteType ℤ R₀)
      (ρ : R₀ →+* O) (k : ℕ), HasModel (Fin k) R₀ ((algebraMap O A).comp ρ) a V₁ s)
    (hgeo : ∀ n : I → ℕ, (∀ i, 0 < n i) → (∀ i, IsUnit (n i : A)) →
      GeometricallyConnected (kummerSpecToBase (O := O) a U₁ n) ∧
        UniversallySubmersive (kummerSpecToBase (O := O) a U₁ n)) :
    ∃ n : I → ℕ, (∀ i, 0 < n i) ∧ (∀ i, IsUnit (n i : A)) ∧
      HasSections (pullback.snd V₁.hom (pullback.fst (kummerSpecToBase a U₁ n)
        (quotientSpec (O := .of O) 𝔭) ≫ kummerSpec a n ∣_ U₁)) := by
  obtain ⟨s, S', hS', ht⟩ := ht
  obtain ⟨R₀, _, _, ρ, k, H⟩ := hmodel s
  obtain ⟨B₀, _, _, _, β, U₀, hU₀, V₀, u, hβρ, hβ, hs, hu, ⟨eV⟩⟩ := H.exists_ring
  obtain ⟨C, _, _, _, _, hkerC, n, hn0, hn, hsec⟩ := exists_finite_hasSections a ρ β ha V₁ hβρ hβ hU₀
    V₀ u hu eV K S' hS' (ht k R₀ ρ B₀ β U₀ V₀ u hβρ hβ hU₀ hu ⟨eV⟩ hs)
  obtain ⟨h₁, h₂⟩ := hgeo n hn0 hn
  exact ⟨n, hn0, hn, hasSections_kummerSpec_quotientSpec a V₁ n h₁ h₂ 𝔭 C (hkerC.trans hker) hsec⟩

end Abstract

/-- `𝒪^{sh}_{X,x̄}` as an algebra over `𝒪^{sh}_{S,s̄}`. -/
noncomputable abbrev strictLocalizationAlgebra {X S : Scheme.{u}} {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (p : X ⟶ S) (ξ : Spec (.of Ω) ⟶ X) :
    Algebra (ξ ≫ p).strictLocalization ξ.strictLocalization :=
  (strictLocalizationHom p ξ).hom.toAlgebra

lemma isLocalHom_strictLocalizationHom {X S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (p : X ⟶ S) (ξ : Spec (.of Ω) ⟶ X) : IsLocalHom (strictLocalizationHom p ξ).hom := by
  have hcl : p.strictLocalizationMap ξ (closedPoint _) = closedPoint _ := by
    have h₁ := ξ.toSpecStrictLocalization_apply (closedPoint Ω)
    have h₂ : (ξ.toSpecStrictLocalization ≫ p.strictLocalizationMap ξ) (closedPoint Ω) =
        closedPoint _ := by
      rw [Scheme.Hom.toSpecStrictLocalization_strictLocalizationMap]
      exact Scheme.Hom.toSpecStrictLocalization_apply _ _
    exact (congr_arg _ h₁.symm).trans h₂
  rw [← specMap_strictLocalizationHom] at hcl
  refine ((local_hom_TFAE (strictLocalizationHom p ξ).hom).out 1 5).mpr ?_
  exact congrArg PrimeSpectrum.asIdeal hcl

variable {X S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X)
  {p : X ⟶ S} {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)} (hf : IsStrictNormalCrossings p f)
  (hξ : ξ.imagePoint ∈ ⋃ i, X.zeroLocus {f i})

include hf hξ in
/-- **XIII 5.5 (existence) over any base**, from the tameness of large models along every branch of
`S` at `s̄`: for each minimal prime `𝔭` of `O = 𝒪^{sh}_{S,s̄}`, the models of `V₁` are eventually tame
along some field `K` over `O/𝔭` (`ModelsEventuallyTame`). -/
theorem relativeAbhyankar_of_modelsEventuallyTame
    [Fintype {i | ξ.imagePoint ∈ X.zeroLocus {f i}}]
    (V₁ : FEt (complementOpens ξ f : Scheme.{u}))
    (ht : ∀ 𝔭 ∈ minimalPrimes (ξ ≫ p).strictLocalization, ∃ (K : Type u) (_ : Field K)
        (_ : Algebra (ξ ≫ p).strictLocalization K),
        RingHom.ker (algebraMap (ξ ≫ p).strictLocalization K) = 𝔭 ∧
        @ModelsEventuallyTame (ξ ≫ p).strictLocalization ξ.strictLocalization _ _
          (strictLocalizationAlgebra p ξ) _ _
          (fun i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} ↦ toStrictLocalizationTop ξ (f i)) _ V₁ K
          _ _) :
    ∃ n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ,
      (∀ i, ¬ ringChar (X.residueField ξ.imagePoint) ∣ n i) ∧
      ∃ E : FEt (Spec (.of (relativeAbhyankarRing ξ f _ n))),
        Nonempty ((FEt.pullback (kummerMap ξ n ⁻¹ᵁ complementOpens ξ f).ι).obj E ≅
          (FEt.pullback (kummerRestrict ξ n)).obj V₁) := by
  refine relativeAbhyankar_of_forall_minimalPrimes ξ hf hξ V₁ fun 𝔭 h𝔭 ↦ ?_
  have : 𝔭.IsPrime := h𝔭.1.1
  obtain ⟨K, _, _, hker, ht⟩ := ht 𝔭 h𝔭
  have hq (n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ) :
      (kummerMap ξ n ⁻¹ᵁ complementOpens ξ f).ι ≫ kummerMap ξ n ≫
        Spec.map (strictLocalizationHom p ξ) = kummerToBase ξ p n := by
    rw [specMap_strictLocalizationHom]
  have hgeo (n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ) (hn0 : ∀ i, 0 < n i)
      (hn : ∀ i, IsUnit (n i : ξ.strictLocalization)) :
      GeometricallyConnected ((kummerMap ξ n ⁻¹ᵁ complementOpens ξ f).ι ≫ kummerMap ξ n ≫
        Spec.map (strictLocalizationHom p ξ)) ∧
      UniversallySubmersive ((kummerMap ξ n ⁻¹ᵁ complementOpens ξ f).ι ≫ kummerMap ξ n ≫
        Spec.map (strictLocalizationHom p ξ)) := by
    rw [hq]
    have h₁ : GeometricallyConnected (kummerToBase ξ p n) :=
      geometricallyConnected_kummer ξ p hf hξ n hn0 hn
    have h₂ := quasiCompact_kummerToBase (p := p) ξ n
    have h₃ := flat_kummerToBase ξ hf hξ n hn
    exact ⟨h₁, universallySubmersive_of_geometricallyConnected _⟩
  obtain ⟨n, hn0, hn, h⟩ := @exists_hasSections_quotientSpec (ξ ≫ p).strictLocalization
    ξ.strictLocalization _ _ (strictLocalizationAlgebra p ξ) _ _
    (fun i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} ↦ toStrictLocalizationTop ξ (f i)) inferInstance
    inferInstance (isLocalHom_strictLocalizationHom p ξ)
    (fun i ↦ toStrictLocalizationTop_mem_maximalIdeal ξ (f i) i.2) _ V₁ 𝔭 _ K _ _ hker ht
    (exists_hasModel_fg p f hf ξ hξ V₁) hgeo
  refine ⟨n, hn0, hn, ?_⟩
  have key (q : kummerOpen ξ n ⟶ Spec (ξ ≫ p).strictLocalization) (hq : q = kummerToBase ξ p n)
      (h : HasSections (pullback.snd V₁.hom
        (pullback.fst q (quotientSpec 𝔭) ≫ kummerRestrict ξ n))) :
      HasSections (pullback.snd V₁.hom (pullback.fst (kummerToBase ξ p n)
        (quotientSpec 𝔭) ≫ kummerRestrict ξ n)) := by
    subst hq
    exact h
  exact key _ (hq n) h

include hf hξ in
/-- **XIII 5.5 (existence) over any base of generic characteristic `0`**: if every minimal prime of
`𝒪^{sh}_{S,s̄}` has residue characteristic `0` (for instance if the maximal points of `S` have
characteristic `0`), every étale covering `V₁` of `U₁` extends after a Kummer covering. `S` is
arbitrary otherwise; its other points may have positive characteristic. SGA assumes `V₁` tame at the
maximal points, which is automatic here. -/
theorem relativeAbhyankar_of_minimalPrimes_charZero (V₁ : FEt (complementOpens ξ f : Scheme.{u}))
    (h0 : ∀ 𝔭 ∈ minimalPrimes (ξ ≫ p).strictLocalization,
      CharZero ((ξ ≫ p).strictLocalization ⧸ 𝔭)) :
    ∃ n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ,
      (∀ i, ¬ ringChar (X.residueField ξ.imagePoint) ∣ n i) ∧
      ∃ E : FEt (Spec (.of (relativeAbhyankarRing ξ f _ n))),
        Nonempty ((FEt.pullback (kummerMap ξ n ⁻¹ᵁ complementOpens ξ f).ι).obj E ≅
          (FEt.pullback (kummerRestrict ξ n)).obj V₁) := by
  classical
  let _ : Fintype {i | ξ.imagePoint ∈ X.zeroLocus {f i}} := Fintype.ofFinite _
  refine relativeAbhyankar_of_modelsEventuallyTame ξ hf hξ V₁ fun 𝔭 h𝔭 ↦ ?_
  have : 𝔭.IsPrime := h𝔭.1.1
  have := h0 𝔭 h𝔭
  let K := FractionRing ((ξ ≫ p).strictLocalization ⧸ 𝔭)
  have : CharZero K := charZero_of_injective_algebraMap
    (IsFractionRing.injective ((ξ ≫ p).strictLocalization ⧸ 𝔭) K)
  let _ : Algebra (ξ ≫ p).strictLocalization K :=
    ((algebraMap ((ξ ≫ p).strictLocalization ⧸ 𝔭) K).comp (Ideal.Quotient.mk 𝔭)).toAlgebra
  refine ⟨K, inferInstance, inferInstance, ?_, @modelsEventuallyTame_of_charZero _ _ _ _
    (strictLocalizationAlgebra p ξ) _ _ _ _ V₁ K _ _ _⟩
  ext x
  rw [RingHom.mem_ker]
  change algebraMap _ K (Ideal.Quotient.mk 𝔭 x) = 0 ↔ _
  rw [map_eq_zero_iff _ (IsFractionRing.injective ((ξ ≫ p).strictLocalization ⧸ 𝔭) K),
    Ideal.Quotient.eq_zero_iff_mem]

end SGA.SGA1.ExposeXIII
