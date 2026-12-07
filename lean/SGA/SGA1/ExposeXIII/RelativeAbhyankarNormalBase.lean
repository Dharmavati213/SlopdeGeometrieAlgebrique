/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.StrictHenselizationFormallyEtale
import SGA.SGA1.ExposeXIII.RelativeAbhyankarCoordinates
import SGA.SGA1.ExposeXIII.RelativeAbhyankarEqualChar
import SGA.SGA1.ExposeXIII.RelativeAbhyankarNormalLocal

/-!
# SGA 1, Exposé XIII, 5.5 over a normal base

This file proves XIII.5.5 (existence part, `RelativeAbhyankarOver S`) for a locally noetherian
base `S` whose local rings are normal domains of equal characteristic
(`relativeAbhyankarOver_of_isIntegrallyClosed_of_equalChar`; special cases
`relativeAbhyankarOver_of_isIntegrallyClosed_of_charZero` for residue fields of characteristic
`0` and `relativeAbhyankarOver_of_isIntegrallyClosed_of_charP` for `S` of characteristic `p`).

SGA's proof: `X'₁ = X₁[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)` is regular over `S` (XIII.5.4), the covering extends
over the maximal points of `Y'₁` (X.3.6, Abhyankar's lemma for discrete valuation rings), and then
over `X'₁` by SGA 2 XIV 1.20. Here:

* XIII.5.4 is `exists_formallyEtale_aeval_germ_of_isStrictNormalCrossings` (étale coordinates at
  `x`), transported to the strict localization, which is formally étale over `𝒪_{X,x}`
  (`IsLocalRing.StrictHenselization.formallyEtale`):
  `exists_formallyEtale_aeval_strictLocalization`;
* the ring-level argument (X.3.6 and SGA 2 XIV 1.20 for `A' = A[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)`) is
  `exists_etale_kummerAlgebra_of_formallyEtale_aeval`, and
  `exists_fEt_kummerAlgebra_of_formallyEtale_aeval`, `relativeAbhyankar_of_formallyEtale_aeval`
  translate it into étale coverings;
* the tameness hypothesis on the geometric fibres over the maximal points of `S` gives tameness
  at the discrete valuation rings `A_(fᵢ)`
  (`isTamelyRamifiedAlong_of_isTamelyRamifiedSheafAt_of_isIntegrallyClosed`, through
  `isTamelyRamifiedAlong_of_isTamelyRamifiedSheafAt_of_stalk'`).

Not covered: mixed characteristic (SGA shows that the `nᵢ` are prime to `p` by a descent along
`X'₁ → X₁`), and the uniqueness of the extension.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct

namespace SGA.SGA1.ExposeXIII

open ExposeV

section GeometricPoint

variable {X : Scheme.{u}} {Ω : Type u} [Field Ω]

/-- XIII.5.5 in terms of étale coverings, at a strict localization with étale coordinates: let
`A` be a noetherian local ring of equal characteristic, formally étale over `O[tᵢ, u_k]`
(`tᵢ ↦ aᵢ ∈ 𝔪_A`, `O` a noetherian normal domain), `U₁ = D(∏ aᵢ) ⊆ Spec A` and `V₁` an étale
covering of `U₁` whose ring is tamely ramified along `Σ div aᵢ` (XIII.2.3 c)). Then there are
`nᵢ` prime to the residue characteristic and an étale covering of
`X' = Spec A[Tᵢ]/(Tᵢ^{nᵢ} - aᵢ)` restricting to the inverse image of `V₁` over `U₁`. -/
theorem exists_fEt_kummerAlgebra_of_formallyEtale_aeval {O : Type u} [CommRing O]
    [IsNoetherianRing O] [IsDomain O] [IsIntegrallyClosed O] (A : Type u) [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] [Algebra O A]
    (hchar : ringChar A = ringChar (ResidueField A)) {I K : Type} [Fintype I] (a : I → A)
    (h : K → A) (hφ : (MvPolynomial.aeval (R := O) (Sum.elim a h)).toRingHom.FormallyEtale)
    (ha : ∀ i, a i ∈ maximalIdeal A) (U₁ : (Spec (.of A)).Opens)
    (hU : U₁ = PrimeSpectrum.basicOpen (∏ i, a i)) (V₁ : FEt (U₁ : Scheme.{u}))
    (hV : letI : Algebra A Γ(V₁.left, ⊤) :=
        ((Scheme.ΓSpecIso (.of A)).inv ≫ (V₁.hom ≫ U₁.ι).appTop).hom.toAlgebra
      IsTamelyRamifiedAlong a Γ(V₁.left, ⊤)) :
    ∃ n : I → ℕ, (∀ i, (n i : A) ∉ maximalIdeal A) ∧
      ∃ E : FEt (Spec (.of (KummerAlgebra n a))),
        Nonempty ((FEt.pullback ((Spec.map (CommRingCat.ofHom (algebraMap A
            (KummerAlgebra n a)))) ⁻¹ᵁ U₁).ι).obj E ≅
          (FEt.pullback (Spec.map (CommRingCat.ofHom (algebraMap A (KummerAlgebra n a))) ∣_
            U₁)).obj V₁) := by
  classical
  have : IsFinite V₁.hom := V₁.prop.1
  have : Etale V₁.hom := V₁.prop.2
  obtain ⟨e₁, he₁⟩ := exists_iso_spec_away_of_eq_basicOpen (R := .of A) (∏ i, a i) U₁ hU
  have : IsAffine (U₁ : Scheme.{u}) := .of_isIso e₁.hom
  let v : V₁.left ⟶ (U₁ : Scheme.{u}) := V₁.hom
  have : IsAffine V₁.left := isAffine_of_isAffineHom v
  have : IsAffine ((𝟭 Scheme.{u}).obj V₁.left) := this
  let ψ : CommRingCat.of A ⟶ Γ(V₁.left, ⊤) :=
    (Scheme.ΓSpecIso (.of A)).inv ≫ (V₁.hom ≫ U₁.ι).appTop
  let ψ₀ : CommRingCat.of (Localization.Away (∏ i, a i)) ⟶ Γ(V₁.left, ⊤) :=
    (Scheme.ΓSpecIso (.of (Localization.Away (∏ i, a i)))).inv ≫ (V₁.hom ≫ e₁.hom).appTop
  let _ : Algebra A Γ(V₁.left, ⊤) := ψ.hom.toAlgebra
  let _ : Algebra (Localization.Away (∏ i, a i)) Γ(V₁.left, ⊤) := ψ₀.hom.toAlgebra
  have hψ : CommRingCat.ofHom (algebraMap A (Localization.Away (∏ i, a i))) ≫ ψ₀ = ψ := by
    simp only [ψ, ψ₀]
    rw [← he₁, Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop, Category.assoc]
  have : IsScalarTower A (Localization.Away (∏ i, a i)) Γ(V₁.left, ⊤) :=
    .of_algebraMap_eq fun x ↦ congr($(hψ.symm).hom x)
  obtain ⟨h₁, h₂⟩ := finite_and_etale_ΓSpecIso_inv_comp_appTop (V₁.hom ≫ e₁.hom)
  have : Module.Finite (Localization.Away (∏ i, a i)) Γ(V₁.left, ⊤) :=
    RingHom.finite_algebraMap.mp h₁
  have : Algebra.Etale (Localization.Away (∏ i, a i)) Γ(V₁.left, ⊤) :=
    RingHom.etale_algebraMap.mp h₂
  obtain ⟨n, hn, W, _, _, _, _, hW⟩ := exists_etale_kummerAlgebra_of_formallyEtale_aeval a h
    hchar hφ ha (Localization.Away (∏ i, a i)) Γ(V₁.left, ⊤) hV
  refine ⟨n, hn, ?_⟩
  obtain ⟨Ψ⟩ := hW (Localization.Away (algebraMap A (KummerAlgebra n a) (∏ i, a i)))
  obtain ⟨e', he'⟩ := exists_iso_spec_away_of_eq_basicOpen (R := .of (KummerAlgebra n a))
    (algebraMap A (KummerAlgebra n a) (∏ i, a i))
    (Spec.map (CommRingCat.ofHom (algebraMap A (KummerAlgebra n a))) ⁻¹ᵁ U₁) (by
      rw [hU]; rfl)
  let E : FEt (Spec (.of (KummerAlgebra n a))) :=
    (specFunctor (.of (KummerAlgebra n a))).obj
      (Opposite.op (CommAlgCat.FiniteEtale.of (KummerAlgebra n a) W))
  have hE : E.hom = Spec.map (CommRingCat.ofHom (algebraMap (KummerAlgebra n a) W)) := rfl
  -- the two fibre products as spectra of tensor products
  have hQ := (IsPullback.of_hasPullback V₁.hom
    (Spec.map (CommRingCat.ofHom (algebraMap A (KummerAlgebra n a))) ∣_ U₁)).flip.paste_horiz
    (isPullback_morphismRestrict
      (Spec.map (CommRingCat.ofHom (algebraMap A (KummerAlgebra n a)))) U₁).flip
  have hQ' := isPullback_specMap_tensorProduct_of_iso A (KummerAlgebra n a) Γ(V₁.left, ⊤)
    (Spec.map (CommRingCat.ofHom (algebraMap A (KummerAlgebra n a)))) (V₁.hom ≫ U₁.ι)
    (Iso.refl _) V₁.left.isoSpec (by simp)
    (eq_isoSpec_hom_comp_specMap (R := .of A) (V₁.hom ≫ U₁.ι))
  have hP := (IsPullback.of_hasPullback E.hom
    (Spec.map (CommRingCat.ofHom (algebraMap A (KummerAlgebra n a))) ⁻¹ᵁ U₁).ι).flip
  have hP' := isPullback_specMap_tensorProduct_of_iso (KummerAlgebra n a)
    (Localization.Away (algebraMap A (KummerAlgebra n a) (∏ i, a i))) W
    (Spec.map (CommRingCat.ofHom (algebraMap A (KummerAlgebra n a))) ⁻¹ᵁ U₁).ι E.hom
    e' (Iso.refl _) he'.symm (by rw [Iso.refl_hom, hE]; exact (Category.id_comp _).symm)
  have h3 : e'.inv ≫ (Spec.map (CommRingCat.ofHom (algebraMap A (KummerAlgebra n a))) ⁻¹ᵁ U₁).ι =
      Spec.map (CommRingCat.ofHom (algebraMap (KummerAlgebra n a)
        (Localization.Away (algebraMap A (KummerAlgebra n a) (∏ i, a i))))) := by
    rw [← he', Iso.inv_hom_id_assoc]
  have h4 : CommRingCat.ofHom (S := KummerAlgebra n a ⊗[A] Γ(V₁.left, ⊤))
        Algebra.TensorProduct.includeLeftRingHom ≫ Ψ.toRingEquiv.toCommRingCatIso.hom =
      CommRingCat.ofHom (algebraMap (KummerAlgebra n a)
        (Localization.Away (algebraMap A (KummerAlgebra n a) (∏ i, a i)))) ≫
      CommRingCat.ofHom (S := Localization.Away (algebraMap A (KummerAlgebra n a) (∏ i, a i))
        ⊗[KummerAlgebra n a] W) Algebra.TensorProduct.includeLeftRingHom := by
    refine CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_)
    have h := Ψ.commutes x
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply] at h
    exact h
  have h5 := IsPullback.isoIsPullback_inv_fst _ _ hQ hQ'
  have h6 := IsPullback.isoIsPullback_hom_fst _ _ hP hP'
  generalize hQ.isoIsPullback _ _ hQ' = iQ at h5
  generalize hP.isoIsPullback _ _ hP' = iP at h6
  rw [Iso.refl_inv, Category.comp_id] at h5
  have key : (iP ≪≫ Scheme.Spec.mapIso (Ψ.toRingEquiv.toCommRingCatIso).op ≪≫ iQ.symm).hom ≫
      pullback.snd V₁.hom (Spec.map (CommRingCat.ofHom (algebraMap A (KummerAlgebra n a))) ∣_ U₁) =
      pullback.snd E.hom
        (Spec.map (CommRingCat.ofHom (algebraMap A (KummerAlgebra n a))) ⁻¹ᵁ U₁).ι := by
    rw [← cancel_mono (Spec.map (CommRingCat.ofHom (algebraMap A (KummerAlgebra n a))) ⁻¹ᵁ U₁).ι,
      Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc, Category.assoc,
      h5, ← h6, Functor.mapIso_hom, Iso.op_hom, Scheme.Spec_map, Quiver.Hom.unop_op,
      ← Spec.map_comp, h4, Category.assoc, Category.assoc, h3, ← Spec.map_comp]
  exact ⟨E, ⟨MorphismProperty.Over.isoMk
    (iP ≪≫ Scheme.Spec.mapIso (Ψ.toRingEquiv.toCommRingCatIso).op ≪≫ iQ.symm) key⟩⟩

/-- XIII.5.5 at a geometric point `x̄` of `X` at which the strict localization
`A = 𝒪^{sh}_{X,x̄}` is noetherian of equal characteristic and has étale coordinates
`tᵢ ↦ fᵢ` (`i ∈ I(x)`) over a noetherian normal domain `O`, with the tameness of `V₁` along the
`fᵢ` expressed on `A` (XIII.2.3 c)): there are `nᵢ` prime to the characteristic of `κ(x)` such
that the inverse image of `V₁` extends to an étale covering of
`X'₁ = Spec A[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)`. -/
theorem relativeAbhyankar_of_formallyEtale_aeval {ι : Type} [Finite ι] (f : ι → Γ(X, ⊤))
    (ξ : Spec (.of Ω) ⟶ X) [IsNoetherianRing ξ.strictLocalization] {O : Type u} [CommRing O]
    [IsNoetherianRing O] [IsDomain O] [IsIntegrallyClosed O] [Algebra O ξ.strictLocalization]
    (hchar : ringChar ξ.strictLocalization = ringChar (ResidueField ξ.strictLocalization))
    {K : Type} (h : K → ξ.strictLocalization)
    (hφ : (MvPolynomial.aeval (R := O) (Sum.elim
      (fun i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} ↦ toStrictLocalizationTop ξ (f i))
        h)).toRingHom.FormallyEtale)
    (ha : ∀ i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}},
      toStrictLocalizationTop ξ (f i) ∈ maximalIdeal ξ.strictLocalization)
    (V₁ : ExposeV.FEt ((ξ.fromSpecStrictLocalization ⁻¹ᵁ ⨅ i, X.basicOpen (f i) :
      (Spec ξ.strictLocalization).Opens) : Scheme.{u}))
    (hV : letI : Algebra ξ.strictLocalization Γ(V₁.left, ⊤) :=
        ((Scheme.ΓSpecIso ξ.strictLocalization).inv ≫
          (V₁.hom ≫ Scheme.Opens.ι _).appTop).hom.toAlgebra
      IsTamelyRamifiedAlong
        (fun i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} ↦ toStrictLocalizationTop ξ (f i))
        Γ(V₁.left, ⊤)) :
    ∃ n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ,
      (∀ i, ¬ ringChar (X.residueField ξ.imagePoint) ∣ n i) ∧
      ∃ E : ExposeV.FEt (Spec (.of (relativeAbhyankarRing ξ f _ n))),
        Nonempty ((ExposeV.FEt.pullback ((Spec.map (CommRingCat.ofHom (algebraMap
            ξ.strictLocalization (relativeAbhyankarRing ξ f _ n)))) ⁻¹ᵁ
              (ξ.fromSpecStrictLocalization ⁻¹ᵁ ⨅ i, X.basicOpen (f i))).ι).obj E ≅
          (ExposeV.FEt.pullback (Spec.map (CommRingCat.ofHom (algebraMap ξ.strictLocalization
            (relativeAbhyankarRing ξ f _ n))) ∣_
              (ξ.fromSpecStrictLocalization ⁻¹ᵁ ⨅ i, X.basicOpen (f i)))).obj V₁) := by
  classical
  let _ : Fintype {i | ξ.imagePoint ∈ X.zeroLocus {f i}} := Fintype.ofFinite _
  obtain ⟨n, hn, E, hE⟩ := exists_fEt_kummerAlgebra_of_formallyEtale_aeval ξ.strictLocalization
    hchar _ h hφ ha _ (fromSpecStrictLocalization_preimage_iInf_basicOpen ξ f) V₁ hV
  refine ⟨n, fun i hdvd ↦ hn i ?_, E, hE⟩
  let φ : X.residueField ξ.imagePoint →+* ResidueField ξ.strictLocalization :=
    IsLocalRing.ResidueField.map (algebraMap (X.presheaf.stalk ξ.imagePoint) ξ.strictLocalization)
  let _ : Algebra (X.residueField ξ.imagePoint) (ResidueField ξ.strictLocalization) := φ.toAlgebra
  rw [← IsLocalRing.residue_eq_zero_iff, map_natCast, ringChar.spec,
    ← Algebra.ringChar_eq (X.residueField ξ.imagePoint) (ResidueField ξ.strictLocalization)]
  exact hdvd

/-- The stalk of `X` at a point of `Supp D` is noetherian when `D` has strictly normal crossings
relative to a locally noetherian `S` (`X` is smooth over `S` near `x`). -/
theorem isNoetherianRing_stalk_of_isStrictNormalCrossings {S : Scheme.{u}} [IsLocallyNoetherian S]
    (p : X ⟶ S) {ι : Type} [Finite ι] (f : ι → Γ(X, ⊤)) (hf : IsStrictNormalCrossings p f)
    (x : X) (hx : x ∈ ⋃ i, X.zeroLocus {f i}) : IsNoetherianRing (X.presheaf.stalk x) := by
  obtain ⟨n, -, hX, -⟩ := hf x hx
  obtain ⟨-, hfin⟩ := formallySmooth_and_kaehlerSpanLE_stalkMap p hX
  let _ := (p.stalkMap x).hom.toAlgebra
  have : Algebra.EssFiniteType (S.presheaf.stalk (p x)) (X.presheaf.stalk x) := hfin
  exact Algebra.EssFiniteType.isNoetherianRing (S.presheaf.stalk (p x)) _

/-- XIII.5.4 over a general base, at a geometric point: the strict localization
`A = 𝒪^{sh}_{X,x̄}` at a point of `Supp D` is formally étale over `𝒪_{S,s}[tᵢ, u_k]`,
`tᵢ ↦ fᵢ` (`i ∈ I(x)`), where `A` is an `𝒪_{S,s}`-algebra through `𝒪_{X,x}`. -/
theorem exists_formallyEtale_aeval_strictLocalization {S : Scheme.{u}} (p : X ⟶ S) {ι : Type}
    [Finite ι] (f : ι → Γ(X, ⊤)) (hf : IsStrictNormalCrossings p f) (ξ : Spec (.of Ω) ⟶ X)
    (hξ : ξ.imagePoint ∈ ⋃ i, X.zeroLocus {f i}) :
    letI : Algebra (S.presheaf.stalk (p ξ.imagePoint)) ξ.strictLocalization :=
      ((algebraMap (X.presheaf.stalk ξ.imagePoint) ξ.strictLocalization).comp
        (p.stalkMap ξ.imagePoint).hom).toAlgebra
    ∃ (q : ℕ) (h : Fin q → ξ.strictLocalization),
      (MvPolynomial.aeval (R := S.presheaf.stalk (p ξ.imagePoint)) (Sum.elim
        (fun i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} ↦ toStrictLocalizationTop ξ (f i))
          h)).toRingHom.FormallyEtale := by
  let B := X.presheaf.stalk ξ.imagePoint
  let O := S.presheaf.stalk (p ξ.imagePoint)
  let _ : Algebra O B := (p.stalkMap ξ.imagePoint).hom.toAlgebra
  let _ : Algebra O ξ.strictLocalization :=
    ((algebraMap B ξ.strictLocalization).comp (p.stalkMap ξ.imagePoint).hom).toAlgebra
  obtain ⟨q, h, hFE⟩ := exists_formallyEtale_aeval_germ_of_isStrictNormalCrossings p f hf
    ξ.imagePoint hξ
  have hBA : (algebraMap B ξ.strictLocalization).FormallyEtale := by
    rw [RingHom.formallyEtale_algebraMap]
    let _ := ξ.residueFieldAlgebra
    let _ := ξ.stalkAlgebra
    have := ξ.isScalarTower_stalkAlgebra
    exact inferInstanceAs (Algebra.FormallyEtale (X.presheaf.stalk ξ.imagePoint)
      (IsLocalRing.StrictHenselization (X.presheaf.stalk ξ.imagePoint) Ω))
  refine ⟨q, fun k ↦ algebraMap B ξ.strictLocalization (h k), ?_⟩
  have heq : (algebraMap B ξ.strictLocalization).comp
      (MvPolynomial.aeval (R := O) (Sum.elim
        (fun i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} ↦
          X.presheaf.germ ⊤ ξ.imagePoint trivial (f i)) h)).toRingHom =
      (MvPolynomial.aeval (R := O) (Sum.elim
        (fun i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} ↦ toStrictLocalizationTop ξ (f i))
          fun k ↦ algebraMap B ξ.strictLocalization (h k))).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun o ↦ ?_) fun v ↦ ?_
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_C]
      rfl
    · rcases v with i | k
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.aeval_X, Sum.elim_inl]
        exact (toStrictLocalizationTop_eq ξ (f i)).symm
      · simp
  rw [← heq]
  exact hFE.comp hBA

/-- The image in the strict localization of a function vanishing at `x` lies in the maximal
ideal. -/
theorem toStrictLocalizationTop_mem_maximalIdeal (ξ : Spec (.of Ω) ⟶ X) (g : Γ(X, ⊤))
    (hg : ξ.imagePoint ∈ X.zeroLocus {g}) :
    toStrictLocalizationTop ξ g ∈ maximalIdeal ξ.strictLocalization := by
  rw [toStrictLocalizationTop_eq]
  refine map_nonunit _ _ ?_
  rw [Scheme.zeroLocus_singleton, Set.mem_compl_iff, SetLike.mem_coe,
    Scheme.mem_basicOpen X g ξ.imagePoint trivial] at hg
  exact hg

end GeometricPoint

section Main

set_option backward.isDefEq.respectTransparency false in
/-- XIII.5.5, the tameness hypothesis over a normal base: let `S` be locally noetherian with
normal local rings, `D = Σ div fᵢ` with strictly normal crossings relative to `S`, `x̄` a
geometric point of `Supp D` and `V₁` an étale covering of `U₁` which is tamely ramified on the
geometric fibres of `X₁ = Spec 𝒪^{sh}_{X,x̄}` over the maximal points of `S` (the hypothesis of
XIII.5.5). Then `Γ(V₁)` is tamely ramified along the `fᵢ`, `i ∈ I(x)`, at the discrete valuation
rings `A_(fᵢ)` of `A = 𝒪^{sh}_{X,x̄}` (XIII.2.3 c)). `A` is a domain in which the `fᵢ` generate
distinct primes (XIII.5.4, `isDomain_and_isPrime_of_formallyEtale_aeval`), and the hypothesis at
the geometric generic point of `Spec 𝒪_{S,s}` descends to `A_(fᵢ)`
(`isTamelyRamifiedAlong_of_isTamelyRamifiedSheafAt_of_stalk'`). SGA uses this implicitly in the
proof of XIII.5.5. -/
theorem isTamelyRamifiedAlong_of_isTamelyRamifiedSheafAt_of_isIntegrallyClosed {S : Scheme.{u}}
    [IsLocallyNoetherian S] {X : Scheme.{u}} {Ω : Type u} [Field Ω]
    (hS : ∀ s : S, IsDomain (S.presheaf.stalk s) ∧ IsIntegrallyClosed (S.presheaf.stalk s))
    (p : X ⟶ S) {ι : Type} [Finite ι] (f : ι → Γ(X, ⊤)) (hf : IsStrictNormalCrossings p f)
    (ξ : Spec (.of Ω) ⟶ X) (hξ : ξ.imagePoint ∈ ⋃ i, X.zeroLocus {f i})
    (V₁ : ExposeV.FEt ((ξ.fromSpecStrictLocalization ⁻¹ᵁ ⨅ i, X.basicOpen (f i) :
      (Spec ξ.strictLocalization).Opens) : Scheme.{u}))
    (hV : ∀ (Ω' : Type u) [Field Ω'] [IsAlgClosed Ω'] (s : Spec (.of Ω') ⟶ S),
      IsMaximalPointOf Set.univ (s (closedPoint Ω')) →
      haveI : Etale V₁.hom := V₁.prop.2
      IsTamelyRamifiedSheafAt (ξ.fromSpecStrictLocalization ≫ p)
        (ξ.fromSpecStrictLocalization ⁻¹' ⋃ i, X.zeroLocus {f i})
        (ξ.fromSpecStrictLocalization ⁻¹ᵁ ⨅ i, X.basicOpen (f i))
        ((Scheme.etaleYoneda _).obj (Scheme.Etale.mk V₁.hom)) Ω' s) :
    letI : Algebra ξ.strictLocalization Γ(V₁.left, ⊤) :=
      ((Scheme.ΓSpecIso ξ.strictLocalization).inv ≫
        (V₁.hom ≫ Scheme.Opens.ι _).appTop).hom.toAlgebra
    IsTamelyRamifiedAlong
      (fun i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} ↦ toStrictLocalizationTop ξ (f i))
      Γ(V₁.left, ⊤) := by
  classical
  let _ : Fintype {i | ξ.imagePoint ∈ X.zeroLocus {f i}} := Fintype.ofFinite _
  have := isNoetherianRing_stalk_of_isStrictNormalCrossings p f hf ξ.imagePoint hξ
  have := isNoetherianRing_strictLocalization ξ
  let s := p ξ.imagePoint
  obtain ⟨_, _⟩ := hS s
  let _ : Algebra (S.presheaf.stalk s) ξ.strictLocalization :=
    ((algebraMap (X.presheaf.stalk ξ.imagePoint) ξ.strictLocalization).comp
      (p.stalkMap ξ.imagePoint).hom).toAlgebra
  obtain ⟨q, h, hφ⟩ := exists_formallyEtale_aeval_strictLocalization p f hf ξ hξ
  obtain ⟨⟨_, -⟩, hne, hp, hff⟩ := isDomain_and_isPrime_of_formallyEtale_aeval _ h hφ
    (fun i ↦ toStrictLocalizationTop_mem_maximalIdeal ξ (f i) i.2)
  -- `R₀ = 𝒪_{S,s}` and `φ₀ : R₀ → A`
  let φ₀ : S.presheaf.stalk s ⟶ CommRingCat.of ξ.strictLocalization :=
    p.stalkMap ξ.imagePoint ≫ ξ.toStrictLocalization
  have hq : ξ.fromSpecStrictLocalization ≫ p = Spec.map φ₀ ≫ S.fromSpecStalk s := by
    simp only [φ₀, Scheme.Hom.fromSpecStrictLocalization, Spec.map_comp, Category.assoc]
    congr 1
    exact (Scheme.SpecMap_stalkMap_fromSpecStalk p).symm
  -- `(fⱼ) ∩ R₀ = 0`
  have hP (j : {i | ξ.imagePoint ∈ X.zeroLocus {f i}}) :
      (Ideal.span {toStrictLocalizationTop ξ (f j)}).comap φ₀.hom = ⊥ := by
    rw [eq_bot_iff]
    intro c hc
    rw [Ideal.mem_bot]
    apply stalkMap_mem_span_germ_eq_zero p f hf ξ.imagePoint hξ c
    have key := Ideal.comap_map_eq_self_of_faithfullyFlat (B := ξ.strictLocalization)
      (Ideal.span (Set.range fun i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} ↦
        X.presheaf.germ ⊤ ξ.imagePoint trivial (f i)))
    rw [← key, Ideal.mem_comap]
    refine (Ideal.span_le.mpr ?_) hc
    rintro _ rfl
    rw [SetLike.mem_coe, toStrictLocalizationTop_eq]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j, rfl⟩)
  -- `A ⊗_{R₀} \overline{K₀}` is reduced
  have hred : letI := φ₀.hom.toAlgebra
      IsReduced (ξ.strictLocalization ⊗[S.presheaf.stalk s]
        AlgebraicClosure (FractionRing (S.presheaf.stalk s))) := by
    obtain ⟨n, -, ⟨V, hxV, hVs⟩, -⟩ := hf ξ.imagePoint hξ
    have : Smooth (V.ι ≫ p) := SmoothOfRelativeDimension.smooth n _
    exact isReduced_strictLocalization_tensorProduct_algebraicClosure p ξ hxV
  have hdvr (j : {i | ξ.imagePoint ∈ X.zeroLocus {f i}}) :
      ∃ _ : (Ideal.span {toStrictLocalizationTop ξ (f j)}).IsPrime,
        IsDiscreteValuationRing (Localization.AtPrime
          (Ideal.span {toStrictLocalizationTop ξ (f j)})) := by
    have := hp j
    exact ⟨hp j, isDiscreteValuationRing_localization_span_singleton (hne j)⟩
  exact isTamelyRamifiedAlong_of_isTamelyRamifiedSheafAt_of_stalk' ξ.strictLocalization
    (fun i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} ↦ toStrictLocalizationTop ξ (f i)) hne
    hdvr hff _ (fromSpecStrictLocalization_preimage_iInf_basicOpen ξ f) s φ₀ hP hred V₁
    fun Ω' _ _ s' hs' ↦ by
      have := hV Ω' s' hs'
      rw [fromSpecStrictLocalization_preimage_iUnion_zeroLocus, hq] at this
      exact this

/-- XIII.5.5 (relative Abhyankar lemma, existence part) over a locally noetherian base `S` whose
local rings are normal domains of equal characteristic (`char 𝒪_{S,s} = char κ(s)` for all `s`:
`S` of characteristic `p`, or all residue fields of characteristic `0`). At a geometric point `x̄`
of `Supp D`, the strict localization `A = 𝒪^{sh}_{X,x̄}` has étale coordinates over `𝒪_{S,s}`
(XIII.5.4, `exists_formallyEtale_aeval_strictLocalization`), the tameness hypothesis on the
geometric fibres gives the tameness of `V₁` at the discrete valuation rings `A_(fᵢ)`
(`isTamelyRamifiedAlong_of_isTamelyRamifiedSheafAt_of_isIntegrallyClosed`), and
`relativeAbhyankar_of_formallyEtale_aeval` applies (X.3.6 at the maximal points of `Y'₁`, then
SGA 2 XIV 1.20). Compared with SGA: equal characteristic replaces the descent argument showing
that the `nᵢ` are prime to the residue characteristic (mixed characteristic is not covered).
For `S` regular this is `relativeAbhyankarOver_of_isRegular_of_equalChar`. -/
theorem relativeAbhyankarOver_of_isIntegrallyClosed_of_equalChar {S : Scheme.{u}}
    [IsLocallyNoetherian S]
    (hS : ∀ s : S, IsDomain (S.presheaf.stalk s) ∧ IsIntegrallyClosed (S.presheaf.stalk s))
    (hchar : ∀ s : S, ringChar (S.presheaf.stalk s) = ringChar (S.residueField s)) :
    RelativeAbhyankarOver S := by
  classical
  intro X p ι _ f hf Ω _ _ ξ hξ V₁ hV
  have hT := isTamelyRamifiedAlong_of_isTamelyRamifiedSheafAt_of_isIntegrallyClosed hS p f hf ξ hξ
    V₁ hV
  have := isNoetherianRing_stalk_of_isStrictNormalCrossings p f hf ξ.imagePoint hξ
  have := isNoetherianRing_strictLocalization ξ
  obtain ⟨_, _⟩ := hS (p ξ.imagePoint)
  let _ : Algebra (S.presheaf.stalk (p ξ.imagePoint)) ξ.strictLocalization :=
    ((algebraMap (X.presheaf.stalk ξ.imagePoint) ξ.strictLocalization).comp
      (p.stalkMap ξ.imagePoint).hom).toAlgebra
  obtain ⟨q, h, hφ⟩ := exists_formallyEtale_aeval_strictLocalization p f hf ξ hξ
  have : IsLocalHom (algebraMap (S.presheaf.stalk (p ξ.imagePoint)) ξ.strictLocalization) :=
    inferInstanceAs (IsLocalHom ((algebraMap (X.presheaf.stalk ξ.imagePoint)
      ξ.strictLocalization).comp (p.stalkMap ξ.imagePoint).hom))
  have hcharA := ringChar_eq_ringChar_residueField_of_isLocalHom
    (algebraMap (S.presheaf.stalk (p ξ.imagePoint)) ξ.strictLocalization) (hchar _)
  exact relativeAbhyankar_of_formallyEtale_aeval f ξ hcharA h hφ
    (fun i ↦ toStrictLocalizationTop_mem_maximalIdeal ξ (f i) i.2) V₁ hT

/-- XIII.5.5 (relative Abhyankar lemma, existence part) over a locally noetherian base `S` whose
local rings are normal domains and whose residue fields have characteristic `0` (e.g. a normal
variety over `ℚ`, or `Spec ℂ[x, y, z]/(xy - z²)`). For `S` regular this is
`relativeAbhyankarOver_of_isRegular_of_charZero`. -/
theorem relativeAbhyankarOver_of_isIntegrallyClosed_of_charZero {S : Scheme.{u}}
    [IsLocallyNoetherian S]
    (hS : ∀ s : S, IsDomain (S.presheaf.stalk s) ∧ IsIntegrallyClosed (S.presheaf.stalk s))
    (hS₀ : ∀ s : S, CharZero (S.residueField s)) : RelativeAbhyankarOver S := by
  refine relativeAbhyankarOver_of_isIntegrallyClosed_of_equalChar hS fun s ↦ ?_
  have : CharZero (ResidueField (S.presheaf.stalk s)) := hS₀ s
  have : CharZero (S.presheaf.stalk s) := (residue _).charZero
  change ringChar _ = ringChar (ResidueField (S.presheaf.stalk s))
  rw [ringChar.eq_zero, ringChar.eq_zero]

/-- XIII.5.5 (relative Abhyankar lemma, existence part) over a locally noetherian base `S` of
characteristic `p` (all local rings of characteristic `p`, e.g. `S` over `𝔽_p`) whose local rings
are normal domains, e.g. a normal variety over a field of characteristic `p`. -/
theorem relativeAbhyankarOver_of_isIntegrallyClosed_of_charP {S : Scheme.{u}}
    [IsLocallyNoetherian S]
    (hS : ∀ s : S, IsDomain (S.presheaf.stalk s) ∧ IsIntegrallyClosed (S.presheaf.stalk s))
    (p : ℕ) [Fact p.Prime] (hp : ∀ s : S, CharP (S.presheaf.stalk s) p) :
    RelativeAbhyankarOver S :=
  relativeAbhyankarOver_of_isIntegrallyClosed_of_equalChar hS fun s ↦ by
    have := hp s
    let ψ : ZMod p →+* S.presheaf.stalk s := ZMod.castHom (dvd_refl p) _
    change ringChar _ = ringChar (ResidueField (S.presheaf.stalk s))
    rw [ringChar_eq_of_ringHom ψ, ringChar_eq_of_ringHom ((residue _).comp ψ)]

end Main

end SGA.SGA1.ExposeXIII
