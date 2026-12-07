/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.RelativeAbhyankarUnique
import SGA.SGA1.ExposeXIII.SectionsClosedCover
import SGA.SGA1.ExposeXIII.SectionsGalois

/-!
# SGA 1, Exposé XIII, 5.5: reduction to the branches of the base

Notation of XIII 5.5: `A = 𝒪^{sh}_{X,x̄}`, `O = 𝒪^{sh}_{S,s̄}`, `U₁ ⊆ Spec A` the complement of the
divisor and `V₁` an étale covering of `U₁`. For `n : I(x) → ℕ`, `U'₁` is the Kummer covering
`U₁[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)`.

`relativeAbhyankar_of_forall_minimalPrimes`: suppose that, for each minimal prime `𝔭` of `O`, some
Kummer covering makes `V₁` trivial over `Spec O/𝔭`. Then the conclusion of XIII 5.5 holds. The `n`
may depend on `𝔭`, and `O` may have infinitely many minimal primes. No hypothesis on `S`.

SGA does not do this: it reduces to `S` noetherian and uses the étale depth statement SGA 2 XIV 1.20.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace
open scoped TensorProduct

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV SGA.SGA1.ExposeIX

variable {X S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X)
  (p : X ⟶ S) {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)}

section Kummer

variable (n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ)

/-- The Kummer covering `U'₁` of `U₁`, as a scheme. -/
noncomputable abbrev kummerOpen : Scheme.{u} :=
  ((kummerMap ξ n ⁻¹ᵁ complementOpens ξ f : Scheme.Opens _) : Scheme.{u})

/-- The morphism `U'₁ ⟶ U₁`. -/
noncomputable abbrev kummerRestrict : kummerOpen ξ n ⟶ (complementOpens ξ f : Scheme.{u}) :=
  kummerMap ξ n ∣_ complementOpens ξ f

/-- The morphism `U'₁ ⟶ S₁ = Spec 𝒪^{sh}_{S,s̄}`. -/
noncomputable abbrev kummerToBase : kummerOpen ξ n ⟶ Spec (ξ ≫ p).strictLocalization :=
  (kummerMap ξ n ⁻¹ᵁ complementOpens ξ f).ι ≫ kummerMap ξ n ≫ p.strictLocalizationMap ξ

variable {n} in
/-- For `n ∣ m`, the morphism between Kummer coverings, over `U₁`. -/
lemma exists_kummerOpen_hom {m : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ}
    (hnm : ∀ i, n i ∣ m i) :
    ∃ e : kummerOpen ξ m ⟶ kummerOpen ξ n, e ≫ kummerRestrict ξ n = kummerRestrict ξ m := by
  choose k hk using hnm
  let a (i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}}) := toStrictLocalizationTop ξ (f i)
  let φ : KummerAlgebra n a →ₐ[ξ.strictLocalization] KummerAlgebra m a :=
    KummerAlgebra.lift (fun i ↦ KummerAlgebra.T m a i ^ k i) fun i ↦ by
      rw [← pow_mul, mul_comm, ← hk, KummerAlgebra.T_pow]
  let τ : Spec (.of (KummerAlgebra m a)) ⟶ Spec (.of (KummerAlgebra n a)) :=
    Spec.map (CommRingCat.ofHom φ.toRingHom)
  have hτ : τ ≫ kummerMap ξ n = kummerMap ξ m := by
    refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
    ext x
    exact φ.commutes x
  have sq := isPullback_morphismRestrict (kummerMap ξ n) (complementOpens ξ f)
  refine ⟨sq.lift (kummerRestrict ξ m) ((kummerMap ξ m ⁻¹ᵁ complementOpens ξ f).ι ≫ τ) ?_, ?_⟩
  · rw [Category.assoc, hτ, morphismRestrict_ι]
  · exact sq.lift_fst _ _ _

end Kummer

/-- The spectrum of `R/I ⊗ R/J` is connected, for proper ideals `I`, `J` of a local ring `R`. -/
lemma connectedSpace_pullback_quotientSpec {R : Type u} [CommRing R] [IsLocalRing R] (I J : Ideal R)
    (hI : I ≠ ⊤) (hJ : J ≠ ⊤) : ConnectedSpace ↥(pullback (quotientSpec (O := .of R) I)
      (quotientSpec (O := .of R) J)) := by
  let T := TensorProduct R (R ⧸ I) (R ⧸ J)
  let ψ : T →ₐ[R] R ⧸ maximalIdeal R := Algebra.TensorProduct.lift
    (Ideal.Quotient.factorₐ R (le_maximalIdeal hI)) (Ideal.Quotient.factorₐ R (le_maximalIdeal hJ))
    fun _ _ ↦ Commute.all _ _
  have : Nontrivial T := ψ.toRingHom.domain_nontrivial
  have hsurj : Function.Surjective (algebraMap R T) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ _ _⟩
    | tmul x y =>
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      refine ⟨a * b, ?_⟩
      have h₁ : algebraMap R T a = Ideal.Quotient.mk I a ⊗ₜ[R] (1 : R ⧸ J) := rfl
      have h₂ : algebraMap R T b = (1 : R ⧸ I) ⊗ₜ[R] Ideal.Quotient.mk J b :=
        (Algebra.TensorProduct.algebraMap_apply' (A := R ⧸ I) (B := R ⧸ J) b)
      rw [map_mul, h₁, h₂, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  have : IsLocalRing T := .of_surjective' (algebraMap R T) hsurj
  have : ConnectedSpace ↥(Spec (CommRingCat.of T)) :=
    inferInstanceAs (ConnectedSpace (PrimeSpectrum T))
  exact (pullbackSpecIso R (R ⧸ I) (R ⧸ J)).hom.homeomorph.connectedSpace_iff.mpr this

lemma universallySubmersive_of_geometricallyConnected {Y Z : Scheme.{u}} (g : Y ⟶ Z)
    [GeometricallyConnected g] [Flat g] [QuasiCompact g] : UniversallySubmersive g :=
  inferInstance

lemma quasiSeparated_ι_comp_affine {Y Z T : Scheme.{u}} (W : Y.Opens) (g : Y ⟶ Z) (h : Z ⟶ T)
    [IsAffineHom g] [IsAffineHom h] : QuasiSeparated (W.ι ≫ g ≫ h) :=
  inferInstance

/-- The image of `Spec R/I` in `Spec R` is `V(I)`. -/
lemma mem_range_quotientSpec {R : CommRingCat.{u}} (I : Ideal R) (x : Spec R)
    (hx : I ≤ x.asIdeal) : x ∈ Set.range (quotientSpec I) := by
  refine ⟨⟨x.asIdeal.map (Ideal.Quotient.mk I), Ideal.map_isPrime_of_surjective
    Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])⟩, PrimeSpectrum.ext ?_⟩
  change Ideal.comap (Ideal.Quotient.mk I) (x.asIdeal.map (Ideal.Quotient.mk I)) = _
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
    Ideal.mk_ker, sup_eq_left.mpr hx]

variable {p} (hf : IsStrictNormalCrossings p f) (hξ : ξ.imagePoint ∈ ⋃ i, X.zeroLocus {f i})

omit [IsSepClosed Ω] in
lemma quasiCompact_kummerToBase (n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ) :
    QuasiCompact (kummerToBase ξ p n) := by
  have hqc₁ : QuasiCompact (complementOpens ξ f).ι :=
    MorphismProperty.of_isPullback (P := @QuasiCompact)
      (isPullback_morphismRestrict ξ.fromSpecStrictLocalization (⨅ i, X.basicOpen (f i)))
      (quasiCompact_ι_iInf_basicOpen f)
  have hqc₂ : QuasiCompact (kummerMap ξ n ⁻¹ᵁ complementOpens ξ f).ι :=
    MorphismProperty.of_isPullback (P := @QuasiCompact)
      (isPullback_morphismRestrict (kummerMap ξ n) (complementOpens ξ f)) hqc₁
  infer_instance

omit [IsSepClosed Ω] in
include hf hξ in
lemma flat_kummerToBase (n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ)
    (hn : ∀ i, IsUnit (n i : ξ.strictLocalization)) : Flat (kummerToBase ξ p n) := by
  obtain ⟨d, -, ⟨W, hW, hs⟩, -⟩ := hf ξ.imagePoint hξ
  have : Smooth (W.ι ≫ p) := SmoothOfRelativeDimension.smooth d _
  have := flat_strictLocalizationMap_of_smooth_opens ξ p hW
  have := etale_kummerMap_restrict ξ n hn
  have hq : kummerToBase ξ p n = kummerRestrict ξ n ≫ (complementOpens ξ f).ι ≫
      p.strictLocalizationMap ξ := by
    rw [← Category.assoc (kummerRestrict ξ n), morphismRestrict_ι, Category.assoc]
  rw [hq]
  infer_instance

omit [IsSepClosed Ω] [Finite ι] in
/-- If `V₁` has sections through every point over the Kummer covering `U'₁`, its inverse image on
`U'₁` extends to an étale covering of `X'₁` (a sum of copies of `X'₁`). -/
lemma exists_fEt_of_hasSections (n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ)
    [ConnectedSpace (kummerOpen ξ n)] [ConnectedSpace ↥(Spec (.of (relativeAbhyankarRing ξ f _ n)))]
    (V₁ : FEt (complementOpens ξ f : Scheme.{u}))
    (h : HasSections (pullback.snd V₁.hom (kummerRestrict ξ n))) :
    ∃ E : FEt (Spec (.of (relativeAbhyankarRing ξ f _ n))),
      Nonempty ((FEt.pullback (kummerMap ξ n ⁻¹ᵁ complementOpens ξ f).ι).obj E ≅
        (FEt.pullback (kummerRestrict ξ n)).obj V₁) := by
  obtain ⟨k, ⟨e⟩⟩ := isCompletelyDecomposed_of_hasSections
    ((FEt.pullback (kummerRestrict ξ n)).obj V₁) h
  let H := FEt.pullback (kummerMap ξ n ⁻¹ᵁ complementOpens ξ f).ι
  obtain ⟨y⟩ : Nonempty (kummerOpen ξ n) := inferInstance
  let F' := FEt.fiber _ (geometricPointAt _ y)
  have : PreGaloisCategory.FiberFunctor (H ⋙ F') :=
    fiberFunctor_of_iso (FEt.pullbackFiberIso _ _ (geometricPointAt _ y)).symm
  obtain ⟨_, _⟩ := exact_of_fiberFunctor_comp H F'
  refine ⟨∐ fun _ : Fin k ↦ ⊤_ _, ⟨?_⟩⟩
  exact PreservesCoproduct.iso H _ ≪≫ Sigma.mapIso (fun _ ↦ PreservesTerminal.iso H) ≪≫ e.symm

include hf hξ in
/-- **XIII 5.5, reduction to the branches of `S`.** If, for each minimal prime `𝔭` of
`O = 𝒪^{sh}_{S,s̄}`, a Kummer covering `U'₁` (whose integers are positive and invertible in
`𝒪^{sh}_{X,x̄}`) makes `V₁` trivial over `Spec O/𝔭`, then the conclusion of 5.5 holds: some Kummer
covering makes the inverse image of `V₁` extend to `X'₁`. No hypothesis on `S`. -/
theorem relativeAbhyankar_of_forall_minimalPrimes
    (V₁ : FEt (complementOpens ξ f : Scheme.{u}))
    (h : ∀ 𝔭 ∈ minimalPrimes (ξ ≫ p).strictLocalization,
      ∃ n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ, (∀ i, 0 < n i) ∧
        (∀ i, IsUnit (n i : ξ.strictLocalization)) ∧
        HasSections (pullback.snd V₁.hom
          (pullback.fst (kummerToBase ξ p n) (quotientSpec 𝔭) ≫ kummerRestrict ξ n))) :
    ∃ n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ,
      (∀ i, ¬ ringChar (X.residueField ξ.imagePoint) ∣ n i) ∧
      ∃ E : FEt (Spec (.of (relativeAbhyankarRing ξ f _ n))),
        Nonempty ((FEt.pullback (kummerMap ξ n ⁻¹ᵁ complementOpens ξ f).ι).obj E ≅
          (FEt.pullback (kummerRestrict ξ n)).obj V₁) := by
  classical
  let O := (ξ ≫ p).strictLocalization
  have : IsFinite V₁.hom := V₁.prop.1
  have : Etale V₁.hom := V₁.prop.2
  choose n hn0 hn hsec using fun 𝔭 : {𝔭 : Ideal O // 𝔭 ∈ minimalPrimes O} ↦ h 𝔭.1 𝔭.2
  -- the Kummer coverings have connected geometric fibres over `Spec O`
  have hprop (m : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ) (hm0 : ∀ i, 0 < m i)
      (hm : ∀ i, IsUnit (m i : ξ.strictLocalization)) :
      GeometricallyConnected (kummerToBase ξ p m) ∧ UniversallySubmersive (kummerToBase ξ p m) ∧
        QuasiCompact (kummerToBase ξ p m) := by
    have h₁ : GeometricallyConnected (kummerToBase ξ p m) :=
      geometricallyConnected_kummer ξ p hf hξ m hm0 hm
    have h₂ := quasiCompact_kummerToBase (p := p) ξ m
    have h₃ := flat_kummerToBase ξ hf hξ m hm
    exact ⟨h₁, universallySubmersive_of_geometricallyConnected _, h₂⟩
  have hqs (m : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ) :
      QuasiSeparated (kummerToBase ξ p m) := by
    have h₁ : IsAffineHom (kummerMap ξ m) := inferInstance
    have h₂ : IsAffineHom (p.strictLocalizationMap ξ) := isAffineHom_of_isAffine _
    exact quasiSeparated_ι_comp_affine _ _ _
  -- spreading out from `O/𝔭` to `O/I`, `I` finitely generated
  have hI (𝔭 : {𝔭 : Ideal O // 𝔭 ∈ minimalPrimes O}) : ∃ I : Ideal O, I.FG ∧ I ≤ 𝔭.1 ∧
      HasSections (pullback.snd V₁.hom
        (pullback.fst (kummerToBase ξ p (n 𝔭)) (quotientSpec I) ≫ kummerRestrict ξ (n 𝔭))) := by
    obtain ⟨_, _, _⟩ := hprop (n 𝔭) (hn0 𝔭) (hn 𝔭)
    have : 𝔭.1.IsPrime := 𝔭.2.1.1
    have := hqs (n 𝔭)
    obtain ⟨I, hfg, hle, hs⟩ := exists_fg_hasSections (kummerToBase ξ p (n 𝔭))
      (pullback.snd V₁.hom (kummerRestrict ξ (n 𝔭))) 𝔭.1
      ((hasSections_pullback_snd_iff _ _ _).mpr (hsec 𝔭))
    exact ⟨I, hfg, hle, (hasSections_pullback_snd_iff _ _ _).mp hs⟩
  choose I hfg hle hs using hI
  obtain ⟨t, ht⟩ := exists_finset_forall_exists_le I hfg hle
  -- a common Kummer covering
  let m (i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}}) : ℕ := ∏ 𝔭 ∈ t, n 𝔭 i
  have hm0 (i) : 0 < m i := Finset.prod_pos fun 𝔭 _ ↦ hn0 𝔭 i
  have hm (i) : IsUnit (m i : ξ.strictLocalization) := by
    simp only [m, Nat.cast_prod]
    exact (IsUnit.prod_iff).mpr fun 𝔭 _ ↦ hn 𝔭 i
  obtain ⟨_, _, _⟩ := hprop m hm0 hm
  have hsm (𝔭 : t) : HasSections (pullback.snd V₁.hom
      (pullback.fst (kummerToBase ξ p m) (quotientSpec (I 𝔭)) ≫ kummerRestrict ξ m)) := by
    obtain ⟨e, he⟩ := exists_kummerOpen_hom ξ (n := n 𝔭.1) (m := m)
      fun i ↦ Finset.dvd_prod_of_mem (fun 𝔭 ↦ n 𝔭 i) 𝔭.2
    have hq (k : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ) : kummerToBase ξ p k =
        kummerRestrict ξ k ≫ (complementOpens ξ f).ι ≫ p.strictLocalizationMap ξ := by
      rw [← Category.assoc (kummerRestrict ξ k), morphismRestrict_ι, Category.assoc]
    have heq : e ≫ kummerToBase ξ p (n 𝔭.1) = kummerToBase ξ p m := by
      rw [hq, hq, reassoc_of% he]
    refine (hs 𝔭.1).pullback_snd_of_comp (pullback.lift (pullback.fst _ _ ≫ e) (pullback.snd _ _) (by
      rw [Category.assoc, heq, pullback.condition])) ?_
    rw [pullback.lift_fst_assoc, Category.assoc, he]
  -- gluing
  have hne (𝔭 : t) : I 𝔭.1 ≠ ⊤ := fun h ↦ 𝔭.1.2.1.1.ne_top (top_le_iff.mp (h ▸ hle 𝔭.1))
  have hglue : HasSections (pullback.snd V₁.hom (kummerRestrict ξ m)) := by
    refine hasSections_of_isIntegral (kummerToBase ξ p m) _ (J := t)
      (φ := fun 𝔭 ↦ CommRingCat.ofHom (Ideal.Quotient.mk (I 𝔭.1)))
      (fun 𝔭 ↦ RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective) (fun x ↦ ?_)
      (closedPoint O) (fun 𝔭 ↦ ?_) (fun 𝔭 𝔮 ↦ connectedSpace_pullback_quotientSpec _ _ (hne 𝔭) (hne 𝔮))
      fun 𝔭 ↦ (hasSections_pullback_snd_iff _ _ _).mpr (hsm 𝔭)
    · obtain ⟨𝔭, h𝔭, hx⟩ := ht x
      exact ⟨⟨𝔭, h𝔭⟩, mem_range_quotientSpec _ _ hx⟩
    · exact mem_range_quotientSpec _ _ (le_maximalIdeal (hne 𝔭))
  -- conclusion
  have : ConnectedSpace (kummerOpen ξ m) := connectedSpace_kummer_complement ξ m hf hξ hm0 hm
  have hloc : IsLocalRing (relativeAbhyankarRing ξ f _ m) := KummerAlgebra.isLocalRing hm0
    fun i ↦ by
      by_contra h
      have h₁ := (toStrictLocalizationTop_notMem_iff ξ
        (closedPoint ξ.strictLocalization : Spec ξ.strictLocalization) i.1).1 h
      rw [ξ.fromSpecStrictLocalization_closedPoint] at h₁
      have h₂ : ξ.imagePoint ∈ X.zeroLocus {f i.1} := i.2
      rw [Scheme.zeroLocus_singleton] at h₂
      exact h₂ h₁
  have : ConnectedSpace ↥(Spec (.of (relativeAbhyankarRing ξ f _ m))) :=
    inferInstanceAs (ConnectedSpace (PrimeSpectrum (relativeAbhyankarRing ξ f _ m)))
  refine ⟨m, fun i hdvd ↦ ?_, exists_fEt_of_hasSections ξ m V₁ hglue⟩
  let φ : X.residueField ξ.imagePoint →+* ResidueField ξ.strictLocalization :=
    IsLocalRing.ResidueField.map (algebraMap (X.presheaf.stalk ξ.imagePoint) ξ.strictLocalization)
  let _ : Algebra (X.residueField ξ.imagePoint) (ResidueField ξ.strictLocalization) := φ.toAlgebra
  have h₁ : ((m i : ℕ) : ResidueField ξ.strictLocalization) = 0 := by
    rw [ringChar.spec, ← Algebra.ringChar_eq (X.residueField ξ.imagePoint)
      (ResidueField ξ.strictLocalization)]
    exact hdvd
  have h₂ := (hm i).map (residue ξ.strictLocalization)
  rw [map_natCast, h₁] at h₂
  exact not_isUnit_zero h₂

end SGA.SGA1.ExposeXIII
