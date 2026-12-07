/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.RelativeAbhyankarModelCoordinates

/-!
# SGA 1, Exposé XIII, 5.5: the relative Abhyankar lemma over every base

`relativeAbhyankarStatement`: XIII 5.5 (existence) holds over every scheme `S`. The uniqueness is
`SGA.SGA1.ExposeXIII.RelativeAbhyankarUnique`.

For each minimal prime `𝔭` of `O = 𝒪^{sh}_{S,s̄}`, let `K` be an algebraic closure of `Frac (O/𝔭)`. The
geometric point `Spec K ⟶ S` lies over a maximal point of `S`, so `V₁` is tamely ramified on the
geometric fibre over it. This makes the models of `V₁` over the normal finite type subrings of `K` tame,
and 5.5 over these subrings makes `V₁` trivial over `O/𝔭` after a Kummer covering. The branches `O/𝔭` are
then put together (`relativeAbhyankar_of_forall_minimalPrimes`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace
open scoped TensorProduct

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV SGA.SGA1.ExposeIX

section Abstract

variable {O A : Type u} [CommRing O] [IsStrictlyHenselian O] [CommRing A] [IsStrictlyHenselian A]
  [Algebra O A] [IsLocalHom (algebraMap O A)] {I : Type} [Fintype I] (a : I → A)

/-- One branch of XIII 5.5, for abstract rings `O → A`. -/
theorem exists_hasSections_quotientSpec_of_isTamelyRamifiedSheafAt (ha : ∀ i, a i ∈ maximalIdeal A)
    {U₁ : (Spec (.of A)).Opens} (hU : U₁ = PrimeSpectrum.basicOpen (∏ i, a i))
    (V₁ : FEt (U₁ : Scheme.{u})) (𝔭 : Ideal O) [𝔭.IsPrime] (K : Type u) [Field K] [IsAlgClosed K]
    [Algebra O K] (hker : RingHom.ker (algebraMap O K) = 𝔭) {S : Scheme.{u}} (m : Spec (.of O) ⟶ S)
    [WeaklyEtale m]
    (hV : haveI : Etale V₁.hom := V₁.prop.2
      IsTamelyRamifiedSheafAt (Spec.map (CommRingCat.ofHom (algebraMap O A)) ≫ m)
        (U₁ : Set (Spec (.of A)))ᶜ U₁ ((Scheme.etaleYoneda _).obj (Scheme.Etale.mk V₁.hom)) K
        (Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫ m))
    (hmodel : ∃ (R₀ : Type u) (_ : CommRing R₀) (_ : Algebra.FiniteType ℤ R₀) (ρ : R₀ →+* O) (k : ℕ)
      (h : Fin k → A) (B : Type u) (_ : CommRing B) (_ : Algebra (MvPolynomial (I ⊕ Fin k) R₀) B)
      (_ : Algebra.Etale (MvPolynomial (I ⊕ Fin k) R₀) B) (β : B →+* A) (U₀ : (Spec (.of B)).Opens)
      (_ : U₀ = PrimeSpectrum.basicOpen (∏ i : I, modelCoord (κ := Fin k) R₀ B i))
      (V₀ : FEt (U₀ : Scheme.{u})) (w : (U₁ : Scheme.{u}) ⟶ U₀),
      @Algebra.WeaklyEtale _ A _ _ (coordinateHom (O := O) (Sum.elim a h)).toAlgebra ∧
      (∀ x, β (algebraMap (MvPolynomial (I ⊕ Fin k) R₀) B (MvPolynomial.C x)) =
        algebraMap O A (ρ x)) ∧
      (∀ v, β (algebraMap (MvPolynomial (I ⊕ Fin k) R₀) B (MvPolynomial.X v)) = Sum.elim a h v) ∧
      w ≫ U₀.ι = U₁.ι ≫ Spec.map (CommRingCat.ofHom β) ∧ Nonempty (V₁ ≅ (FEt.pullback w).obj V₀))
    (hgeo : ∀ n : I → ℕ, (∀ i, 0 < n i) → (∀ i, IsUnit (n i : A)) →
      GeometricallyConnected (kummerSpecToBase (O := O) a U₁ n) ∧
        UniversallySubmersive (kummerSpecToBase (O := O) a U₁ n)) :
    ∃ n : I → ℕ, (∀ i, 0 < n i) ∧ (∀ i, IsUnit (n i : A)) ∧
      HasSections (pullback.snd V₁.hom (pullback.fst (kummerSpecToBase a U₁ n)
        (quotientSpec (O := .of O) 𝔭) ≫ kummerSpec a n ∣_ U₁)) := by
  obtain ⟨R₀, _, _, ρ, k, h, B, _, _, _, β, U₀, hU₀, V₀, w, hA, hC, hX, hw, ⟨eV⟩⟩ := hmodel
  refine exists_hasSections_quotientSpec_of_isTameAtLocalRing a ρ β ha V₁ 𝔭 K hker hC
    (fun i ↦ hX (Sum.inl i)) hU₀ V₀ w hw eV (fun j ↦ ?_) hgeo
  obtain ⟨D, i₁, i₂, i₃, τ, d, h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
    exists_isTameAtLocalRing_of_coordinates a ha h hA m hU V₁ hV β hU₀ V₀ w hw eV j
  exact ⟨D, i₁, i₂, i₃, τ, d, h₁, fun v ↦ by rw [hX]; exact h₂ v, h₃, h₄, h₅, h₆⟩

end Abstract

variable {X S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X)
  {p : X ⟶ S} {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)} (hf : IsStrictNormalCrossings p f)
  (hξ : ξ.imagePoint ∈ ⋃ i, X.zeroLocus {f i})

include hf hξ in
/-- One branch of XIII 5.5: let `𝔭` be a minimal prime of `𝒪^{sh}_{S,s̄}` and `K` an algebraically closed
field over it, with kernel `𝔭`. If `V₁` is tamely ramified on the geometric fibre over `Spec K ⟶ S`, some
Kummer covering makes `V₁` trivial over `𝒪^{sh}_{S,s̄}/𝔭`. -/
theorem exists_hasSections_kummer_of_isTamelyRamifiedSheafAt
    [Fintype {i | ξ.imagePoint ∈ X.zeroLocus {f i}}] (V₁ : FEt (complementOpens ξ f : Scheme.{u}))
    (𝔭 : Ideal (ξ ≫ p).strictLocalization) [𝔭.IsPrime] (K : Type u) [Field K] [IsAlgClosed K]
    [Algebra (ξ ≫ p).strictLocalization K]
    (hker : RingHom.ker (algebraMap (ξ ≫ p).strictLocalization K) = 𝔭)
    (hV : haveI : Etale V₁.hom := V₁.prop.2
      IsTamelyRamifiedSheafAt (Spec.map (strictLocalizationHom p ξ) ≫ (ξ ≫ p).fromSpecStrictLocalization)
        (complementOpens ξ f : Set (Spec ξ.strictLocalization))ᶜ (complementOpens ξ f)
        ((Scheme.etaleYoneda _).obj (Scheme.Etale.mk V₁.hom)) K
        (Spec.map (CommRingCat.ofHom (algebraMap (ξ ≫ p).strictLocalization K)) ≫
          (ξ ≫ p).fromSpecStrictLocalization)) :
    ∃ n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ, (∀ i, 0 < n i) ∧
      (∀ i, IsUnit (n i : ξ.strictLocalization)) ∧
      HasSections (pullback.snd V₁.hom (pullback.fst ((kummerMap ξ n ⁻¹ᵁ complementOpens ξ f).ι ≫
        kummerMap ξ n ≫ Spec.map (strictLocalizationHom p ξ)) (quotientSpec 𝔭) ≫
          kummerRestrict ξ n)) := by
  have ha (i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}}) :
      toStrictLocalizationTop ξ (f i) ∈ maximalIdeal ξ.strictLocalization :=
    toStrictLocalizationTop_mem_maximalIdeal ξ (f i) i.2
  have hgeo (n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ) (hn0 : ∀ i, 0 < n i)
      (hn : ∀ i, IsUnit (n i : ξ.strictLocalization)) :
      GeometricallyConnected ((kummerMap ξ n ⁻¹ᵁ complementOpens ξ f).ι ≫ kummerMap ξ n ≫
        Spec.map (strictLocalizationHom p ξ)) ∧
      UniversallySubmersive ((kummerMap ξ n ⁻¹ᵁ complementOpens ξ f).ι ≫ kummerMap ξ n ≫
        Spec.map (strictLocalizationHom p ξ)) := by
    rw [specMap_strictLocalizationHom]
    have h₁ : GeometricallyConnected (kummerToBase ξ p n) :=
      geometricallyConnected_kummer ξ p hf hξ n hn0 hn
    have h₂ := quasiCompact_kummerToBase (p := p) ξ n
    have h₃ := flat_kummerToBase ξ hf hξ n hn
    exact ⟨h₁, universallySubmersive_of_geometricallyConnected _⟩
  exact @exists_hasSections_quotientSpec_of_isTamelyRamifiedSheafAt (ξ ≫ p).strictLocalization
    ξ.strictLocalization _ _ _ _ (strictLocalizationAlgebra p ξ) (isLocalHom_strictLocalizationHom p ξ)
    {i | ξ.imagePoint ∈ X.zeroLocus {f i}} _ (fun i ↦ toStrictLocalizationTop ξ (f i)) ha _
    (fromSpecStrictLocalization_preimage_iInf_basicOpen ξ f) V₁ 𝔭 _ K _ _ _ hker S
    (ξ ≫ p).fromSpecStrictLocalization inferInstance hV (exists_model_with_coordinates p f hf ξ hξ V₁)
    hgeo

omit [IsSepClosed Ω] in
/-- A minimal prime of the strict localization of `S` gives a maximal point of `S`. -/
lemma isMaximalPointOf_fromSpecStrictLocalization (ζ : Spec (.of Ω) ⟶ S)
    (𝔭 : Ideal ζ.strictLocalization) (h𝔭 : 𝔭 ∈ minimalPrimes ζ.strictLocalization) (K : Type u) [Field K]
    (φ : ζ.strictLocalization →+* K) (hφ : RingHom.ker φ = 𝔭) :
    IsMaximalPointOf Set.univ
      ((Spec.map (CommRingCat.ofHom φ) ≫ ζ.fromSpecStrictLocalization) (closedPoint K)) := by
  let z : Spec ζ.strictLocalization := Spec.map (CommRingCat.ofHom φ) (closedPoint K)
  have hz : z.asIdeal = 𝔭 := by
    change (maximalIdeal K).comap φ = 𝔭
    rw [maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot, hφ]
  have hzmax : IsMaximalPointOf Set.univ z := by
    refine ⟨trivial, fun z' _ hz' ↦ ?_⟩
    have hle : z'.asIdeal ≤ z.asIdeal := (PrimeSpectrum.le_iff_specializes _ _).mpr hz'
    exact PrimeSpectrum.ext (le_antisymm hle (hz ▸ h𝔭.2 ⟨z'.isPrime, bot_le⟩ (hz ▸ hle)))
  exact isMaximalPointOf_of_flat ζ.fromSpecStrictLocalization hzmax

/-- **XIII 5.5 (relative Abhyankar lemma, existence) over every base `S`.** No hypothesis on `S`. The
statement is SGA's, except that the uniqueness of the extension is not part of it
(`RelativeAbhyankarUnique`); see `RelativeAbhyankarStatement`. -/
theorem relativeAbhyankarOver (S : Scheme.{u}) : RelativeAbhyankarOver S := by
  classical
  intro X p ι _ f hf Ω _ _ ξ hξ V₁ hV
  let _ : Fintype {i | ξ.imagePoint ∈ X.zeroLocus {f i}} := Fintype.ofFinite _
  refine relativeAbhyankar_of_forall_minimalPrimes ξ hf hξ V₁ fun 𝔭 h𝔭 ↦ ?_
  have : 𝔭.IsPrime := h𝔭.1.1
  let O := (ξ ≫ p).strictLocalization
  let K := AlgebraicClosure (FractionRing (O ⧸ 𝔭))
  let φ : O →+* K := (algebraMap (FractionRing (O ⧸ 𝔭)) K).comp
    ((algebraMap (O ⧸ 𝔭) (FractionRing (O ⧸ 𝔭))).comp (Ideal.Quotient.mk 𝔭))
  let _ : Algebra O K := φ.toAlgebra
  have hker : RingHom.ker (algebraMap O K) = 𝔭 := by
    ext x
    rw [RingHom.mem_ker]
    change algebraMap (FractionRing (O ⧸ 𝔭)) K (algebraMap (O ⧸ 𝔭) _ (Ideal.Quotient.mk 𝔭 x)) = 0 ↔ _
    rw [map_eq_zero, map_eq_zero_iff _ (IsFractionRing.injective (O ⧸ 𝔭) (FractionRing (O ⧸ 𝔭))),
      Ideal.Quotient.eq_zero_iff_mem]
  have hmax := isMaximalPointOf_fromSpecStrictLocalization (ξ ≫ p) 𝔭 h𝔭 K (algebraMap O K) hker
  have hV₁ := hV K _ hmax
  -- rewrite the morphism `X₁ ⟶ S` and the complement of `U₁`
  have key (q : Spec ξ.strictLocalization ⟶ S) (hq : q = ξ.fromSpecStrictLocalization ≫ p)
      (Y : Set (Spec ξ.strictLocalization))
      (hY : Y = ξ.fromSpecStrictLocalization ⁻¹' ⋃ i, X.zeroLocus {f i}) :
      haveI : Etale V₁.hom := V₁.prop.2
      IsTamelyRamifiedSheafAt q Y (complementOpens ξ f)
        ((Scheme.etaleYoneda _).obj (Scheme.Etale.mk V₁.hom)) K
        (Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫ (ξ ≫ p).fromSpecStrictLocalization) := by
    subst hq hY
    exact hV₁
  have hq : Spec.map (strictLocalizationHom p ξ) ≫ (ξ ≫ p).fromSpecStrictLocalization =
      ξ.fromSpecStrictLocalization ≫ p := by
    rw [specMap_strictLocalizationHom, Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization]
  obtain ⟨n, hn0, hn, hsec⟩ := exists_hasSections_kummer_of_isTamelyRamifiedSheafAt ξ hf hξ V₁ 𝔭 K hker
    (key _ hq _ (fromSpecStrictLocalization_preimage_iUnion_zeroLocus ξ f).symm)
  refine ⟨n, hn0, hn, ?_⟩
  have key' (q : kummerOpen ξ n ⟶ Spec (ξ ≫ p).strictLocalization) (hq : q = kummerToBase ξ p n)
      (h : HasSections (pullback.snd V₁.hom
        (pullback.fst q (quotientSpec 𝔭) ≫ kummerRestrict ξ n))) :
      HasSections (pullback.snd V₁.hom (pullback.fst (kummerToBase ξ p n)
        (quotientSpec 𝔭) ≫ kummerRestrict ξ n)) := by
    subst hq
    exact h
  refine key' _ ?_ hsec
  rw [specMap_strictLocalizationHom]

/-- **XIII 5.5, the relative Abhyankar lemma (existence)**, over every base. -/
theorem relativeAbhyankarStatement : RelativeAbhyankarStatement.{u} :=
  relativeAbhyankarStatement_iff.mpr relativeAbhyankarOver

end SGA.SGA1.ExposeXIII
