/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.AbhyankarMixed
import SGA.SGA1.ExposeXIII.RelativeAbhyankarEqualChar

/-!
# SGA 1, Exposé XIII, 5.5 over regular bases of any characteristic

With XIII.5.2 proved for every regular local ring (`SGA.SGA1.ExposeXIII.AbhyankarMixed`: the
ramification indices above the `(fᵢ)` have a common multiple prime to the residue
characteristic), the equal-characteristic hypothesis of `RelativeAbhyankarLocal` and
`RelativeAbhyankarEqualChar` can be dropped. This file restates those results without it:

* `exists_etale_kummerAlgebra_of_isRegularLocalRing`,
  `exists_fEt_kummerAlgebra_of_isRegularLocalRing`: XIII.5.2 with exponents prime to the residue
  characteristic, ring and covering forms;
* `relativeAbhyankar_of_isTamelyRamifiedAlong_of_isRegularLocalRing`: the conclusion of XIII.5.5
  at a geometric point whose strict localization is regular;
* `relativeAbhyankarOver_of_isRegular`: XIII.5.5 (existence part, `RelativeAbhyankarOver S`) for
  every locally noetherian `S` with regular local rings, e.g. `Spec ℤ_p⟦t⟧` or `𝔸ⁿ_ℤ`.

The proofs are those of the equal-characteristic versions, with
`exists_ramificationIdx_dvd_notMem_maximalIdeal` providing the exponents.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct

namespace SGA.SGA1.ExposeXIII

section Ring

/-- XIII.5.2 for a regular local ring `A` (any characteristic), for a family `(aᵢ)_{i ∈ I}`
indexed by a finite type and any model `Aₕ` of `A[1/∏ aᵢ]`: if `B` is a finite étale `Aₕ`-algebra
tamely ramified along `Σ div aᵢ`, there are integers `nᵢ` prime to the residue characteristic and
a finite étale algebra `W` over `A' = A[Tᵢ]/(Tᵢ^{nᵢ} - aᵢ)` which restricts to `A' ⊗_A B` over
`A'[1/∏ aᵢ]` (any model `L` of it). The `nᵢ` are common multiples of the ramification indices above
`(aᵢ)`, prime to the residue characteristic (`exists_ramificationIdx_dvd_notMem_maximalIdeal`).
Same as `exists_etale_kummerAlgebra_of_ringChar_eq`, without the equal-characteristic
hypothesis. -/
theorem exists_etale_kummerAlgebra_of_isRegularLocalRing (A : Type u) [CommRing A]
    [IsRegularLocalRing A] {I : Type}
    [Fintype I] (a : I → A) (ha : IsPartOfRegularSystemOfParameters a) (Aₕ : Type u)
    [CommRing Aₕ] [Algebra A Aₕ] [IsLocalization.Away (∏ i, a i) Aₕ] (B : Type u) [CommRing B]
    [Algebra A B] [Algebra Aₕ B] [IsScalarTower A Aₕ B] [Module.Finite Aₕ B]
    [Algebra.Etale Aₕ B] (hB : IsTamelyRamifiedAlong a B) :
    ∃ n : I → ℕ, (∀ i, (n i : A) ∉ maximalIdeal A) ∧
      ∃ (W : Type u) (_ : CommRing W) (_ : Algebra (KummerAlgebra n a) W),
        Module.Finite (KummerAlgebra n a) W ∧ Algebra.Etale (KummerAlgebra n a) W ∧
        ∀ (L : Type u) [CommRing L] [Algebra (KummerAlgebra n a) L]
          [IsLocalization.Away (algebraMap A (KummerAlgebra n a) (∏ i, a i)) L],
          Nonempty (KummerAlgebra n a ⊗[A] B ≃ₐ[KummerAlgebra n a]
            L ⊗[KummerAlgebra n a] W) := by
  classical
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let g : Fin (Fintype.card I) → A := a ∘ e
  have hπ : ∏ i, g i = ∏ i, a i := Equiv.prod_comp e a
  have hg : IsPartOfRegularSystemOfParameters g := by
    obtain ⟨k, c, hmax, hdim⟩ := ha
    refine ⟨k, c, ?_, ?_⟩
    · rw [hmax, EquivLike.range_comp a e]
    · rw [← hdim, Nat.card_congr e]
  -- `B` as an algebra over `Localization.Away (∏ g)`
  have : IsLocalization.Away (∏ i, g i) Aₕ := hπ ▸ inferInstance
  let ε : Localization.Away (∏ i, g i) ≃ₐ[A] Aₕ :=
    IsLocalization.algEquiv (Submonoid.powers (∏ i, g i)) _ _
  let : Algebra (Localization.Away (∏ i, g i)) Aₕ := ε.toRingEquiv.toRingHom.toAlgebra
  let : Algebra (Localization.Away (∏ i, g i)) B :=
    ((algebraMap Aₕ B).comp (algebraMap (Localization.Away (∏ i, g i)) Aₕ)).toAlgebra
  have : IsScalarTower (Localization.Away (∏ i, g i)) Aₕ B := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A (Localization.Away (∏ i, g i)) B := .of_algebraMap_eq fun x ↦ by
    change _ = algebraMap Aₕ B (ε (algebraMap A _ x))
    rw [ε.commutes, ← IsScalarTower.algebraMap_apply]
  let ε' : Localization.Away (∏ i, g i) ≃ₐ[Localization.Away (∏ i, g i)] Aₕ :=
    { ε.toRingEquiv with commutes' := fun _ ↦ rfl }
  have : Module.Finite (Localization.Away (∏ i, g i)) Aₕ := Module.Finite.equiv ε'.toLinearEquiv
  have : Algebra.Etale (Localization.Away (∏ i, g i)) Aₕ := Algebra.Etale.of_equiv ε'
  have : Module.Finite (Localization.Away (∏ i, g i)) B := Module.Finite.trans Aₕ B
  have : Algebra.Etale (Localization.Away (∏ i, g i)) B :=
    Algebra.Etale.comp (Localization.Away (∏ i, g i)) Aₕ B
  have hgB : IsTamelyRamifiedAlong g B := fun i Q _ hQ ↦ hB (e i) Q hQ
  -- common multiples of the ramification indices, prime to the residue characteristic (XIII.5.2)
  have hN : ∀ i : I, ∃ n : ℕ, 0 < n ∧ (n : A) ∉ maximalIdeal A ∧
      ∀ (Q : Ideal (integralClosure A (FractionRing A ⊗[A] B))) [Q.IsPrime],
        Q.LiesOver (Ideal.span {a i}) → Q.ramificationIdx A ∣ n := fun i ↦ by
    have := exists_ramificationIdx_dvd_notMem_maximalIdeal g hg B hgB (e.symm i)
    simpa only [g, Function.comp_apply, Equiv.apply_symm_apply] using this
  choose n hnpos hnm hndvd using hN
  have : IsRegularLocalRing (KummerAlgebra n a) := KummerAlgebra.isRegularLocalRing hnpos ha
  have : IsDomain A := isDomain_of_isRegularLocalRing A
  have hπ0 : algebraMap A (KummerAlgebra n a) (∏ i, g i) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (KummerAlgebra.injective_algebraMap a hnpos)]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hg.ne_zero i
  obtain ⟨W, _, _, hfin, het, ⟨Φ⟩⟩ := exists_etale_of_forall_isEtaleAt (∏ i, g i) B
    (KummerAlgebra n a) hπ0 fun q _ hqt hqh ↦
      isEtaleAt_integralClosure_of_isTamelyRamifiedAlong A g hg B hgB (n ∘ e)
        (fun i Q _ hQ ↦ hndvd (e i) Q hQ)
        (fun i j h ↦ hnm (e i) (hg.span_singleton_le_maximalIdeal j h)) (KummerAlgebra n a)
        (KummerAlgebra.reindexEquiv e n a) q hqt hqh
  refine ⟨n, hnm, W, _, _, hfin, het, fun L _ _ _ ↦ ?_⟩
  have : IsLocalization.Away (algebraMap A (KummerAlgebra n a) (∏ i, g i)) L :=
    hπ.symm ▸ inferInstance
  let θ : Localization.Away (algebraMap A (KummerAlgebra n a) (∏ i, g i))
      ≃ₐ[KummerAlgebra n a] L :=
    IsLocalization.algEquiv (Submonoid.powers (algebraMap A (KummerAlgebra n a) (∏ i, g i))) _ _
  exact ⟨Φ.trans (Algebra.TensorProduct.congr θ AlgEquiv.refl)⟩

end Ring

section Scheme

open ExposeV

/-- XIII.5.2 in terms of étale coverings, for a regular local ring `A` of any characteristic:
let `(aᵢ)_{i ∈ I}` be part of a regular system of parameters, `U₁ = D(∏ aᵢ) ⊆ Spec A` and `V₁` an
étale covering of `U₁` whose ring is tamely ramified along `Σ div aᵢ` (XIII.2.3 c),
`IsTamelyRamifiedAlong`). Then there are integers `nᵢ` prime to the residue characteristic of `A`
and an étale covering `E` of `X' = Spec A[Tᵢ]/(Tᵢ^{nᵢ} - aᵢ)` whose restriction to the inverse
image `U'` of `U₁` is the inverse image of `V₁`. (The `nᵢ` are common multiples of the
ramification indices, not necessarily their l.c.m.; the uniqueness of `E` is not stated.) Same as
`exists_fEt_kummerAlgebra_of_isTamelyRamifiedAlong`, without the equal-characteristic
hypothesis. -/
theorem exists_fEt_kummerAlgebra_of_isRegularLocalRing (A : Type u) [CommRing A]
    [IsRegularLocalRing A] {I : Type}
    [Fintype I] (a : I → A) (ha : IsPartOfRegularSystemOfParameters a)
    (U₁ : (Spec (.of A)).Opens) (hU : U₁ = PrimeSpectrum.basicOpen (∏ i, a i))
    (V₁ : FEt (U₁ : Scheme.{u}))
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
  obtain ⟨n, hn, W, _, _, _, _, hW⟩ := exists_etale_kummerAlgebra_of_isRegularLocalRing A a ha
    (Localization.Away (∏ i, a i)) Γ(V₁.left, ⊤) hV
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

end Scheme

section GeometricPoint

variable {X : Scheme.{u}} {Ω : Type u} [Field Ω]

/-- XIII.5.5 at a geometric point `x̄` of a scheme `X` at which the strict localization
`A = 𝒪^{sh}_{X,x̄}` is a regular local ring (any characteristic) and the `fᵢ`, `i ∈ I(x)`, are
part of a regular system of parameters of `A`, with the tameness of `V₁` expressed on `A` itself
(XIII.2.3 c), `IsTamelyRamifiedAlong`): there are integers `nᵢ` prime to the characteristic of
`κ(x)` such that the inverse image of `V₁` extends to an étale covering of
`X'₁ = Spec A[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)`. Same as `relativeAbhyankar_of_isTamelyRamifiedAlong`, without
the equal-characteristic hypothesis. -/
theorem relativeAbhyankar_of_isTamelyRamifiedAlong_of_isRegularLocalRing {ι : Type} [Finite ι]
    (f : ι → Γ(X, ⊤)) (ξ : Spec (.of Ω) ⟶ X) [IsRegularLocalRing ξ.strictLocalization]
    (ha : IsPartOfRegularSystemOfParameters
      fun i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} ↦ toStrictLocalizationTop ξ (f i))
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
  obtain ⟨n, hn, E, hE⟩ := exists_fEt_kummerAlgebra_of_isRegularLocalRing ξ.strictLocalization
    _ ha _ (fromSpecStrictLocalization_preimage_iInf_basicOpen ξ f) V₁ hV
  refine ⟨n, fun i hdvd ↦ hn i ?_, E, hE⟩
  let φ : X.residueField ξ.imagePoint →+* ResidueField ξ.strictLocalization :=
    IsLocalRing.ResidueField.map (algebraMap (X.presheaf.stalk ξ.imagePoint) ξ.strictLocalization)
  let _ : Algebra (X.residueField ξ.imagePoint) (ResidueField ξ.strictLocalization) := φ.toAlgebra
  rw [← IsLocalRing.residue_eq_zero_iff, map_natCast, ringChar.spec,
    ← Algebra.ringChar_eq (X.residueField ξ.imagePoint) (ResidueField ξ.strictLocalization)]
  exact hdvd

end GeometricPoint

section Main

open ExposeV


set_option backward.isDefEq.respectTransparency false in
/-- XIII.5.5 (relative Abhyankar lemma, existence part) over every locally noetherian base `S`
whose local rings are regular, in every characteristic (equal or mixed). The proof of
`relativeAbhyankarOver_of_isRegular_of_equalChar` applies verbatim: `A = 𝒪^{sh}_{X,x̄}` is regular
with the `fᵢ` (`i ∈ I(x)`) part of a regular system of parameters (XIII.5.4 over a regular base),
the tameness along the `(fᵢ)` comes from the hypothesis of XIII.5.5 at the geometric generic point
of `Spec 𝒪_{S,s}` (`isTamelyRamifiedAlong_of_isTamelyRamifiedSheafAt_of_stalk`), and XIII.5.2 now
holds for every regular local ring (`exists_ramificationIdx_dvd_notMem_maximalIdeal`), so that the
equal-characteristic hypothesis is no longer needed. -/
theorem relativeAbhyankarOver_of_isRegular {S : Scheme.{u}} [IsLocallyNoetherian S]
    (hS : ∀ s : S, IsRegularLocalRing (S.presheaf.stalk s)) :
    RelativeAbhyankarOver S := by
  classical
  intro X p ι _ f hf Ω _ _ ξ hξ V₁ hV
  let _ : Fintype {i | ξ.imagePoint ∈ X.zeroLocus {f i}} := Fintype.ofFinite _
  -- XIII.5.4: `𝒪_{X,x}` and `A = 𝒪^{sh}_{X,x̄}` are regular, the `fᵢ` part of a r.s.p.
  obtain ⟨hreg, hrsp⟩ :=
    isPartOfRegularSystemOfParameters_germ_of_isStrictNormalCrossings_of_isRegular
      hS p f hf ξ.imagePoint hξ
  have := isNoetherianRing_strictLocalization ξ
  obtain ⟨hregA, hrspA⟩ := hrsp.map_of_flat (map_maximalIdeal_strictLocalization ξ)
  have ha : IsPartOfRegularSystemOfParameters
      fun i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} ↦ toStrictLocalizationTop ξ (f i) := by
    convert hrspA using 2 with i
    exact toStrictLocalizationTop_eq ξ (f i)
  -- `R₀ = 𝒪_{S,s}` and `φ₀ : R₀ → A`
  let s := p ξ.imagePoint
  have : IsRegularLocalRing (S.presheaf.stalk s) := hS s
  let φ₀ : S.presheaf.stalk s ⟶ CommRingCat.of ξ.strictLocalization :=
    p.stalkMap ξ.imagePoint ≫ ξ.toStrictLocalization
  have : IsLocalHom φ₀.hom := by
    change IsLocalHom (ξ.toStrictLocalization.hom.comp (p.stalkMap ξ.imagePoint).hom)
    infer_instance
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
  have hT := isTamelyRamifiedAlong_of_isTamelyRamifiedSheafAt_of_stalk ξ.strictLocalization
    (fun i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} ↦ toStrictLocalizationTop ξ (f i)) ha _
    (fromSpecStrictLocalization_preimage_iInf_basicOpen ξ f) s φ₀ hP hred V₁
    fun Ω' _ _ s' hs' ↦ by
      have := hV Ω' s' hs'
      rw [fromSpecStrictLocalization_preimage_iUnion_zeroLocus, hq] at this
      exact this
  exact relativeAbhyankar_of_isTamelyRamifiedAlong_of_isRegularLocalRing f ξ ha V₁ hT

end Main

end SGA.SGA1.ExposeXIII
