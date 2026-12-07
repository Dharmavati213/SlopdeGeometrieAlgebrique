/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.AbhyankarPurity
import SGA.SGA1.ExposeXIII.RelativeAbhyankar

/-!
# SGA 1, Exposé XIII, 5.5: the relative Abhyankar lemma over a regular strict localization

The conclusion of XIII.5.5 (`RelativeAbhyankarStatement`) is about the strict localization
`X₁ = Spec 𝒪^{sh}_{X,x̄}` only. This file proves it when `A = 𝒪^{sh}_{X,x̄}` is a regular local
ring of equal characteristic in which the `fᵢ`, `i ∈ I(x)`, are part of a regular system of
parameters, and the ring of `V₁` is tamely ramified along the `fᵢ` in the sense of XIII.2.3 c)
(`IsTamelyRamifiedAlong`: ramification indices and residue extensions at the primes of the
normalization of `A` above the `(fᵢ)`). This is the situation of XIII.5.5 when `S` is the spectrum
of a field (see `SGA.SGA1.ExposeXIII.RelativeAbhyankarField`), and there 5.5 is the absolute
lemma XIII.5.2 for `A`.

* `exists_etale_kummerAlgebra_of_ringChar_eq`: XIII.5.2 for a regular local ring of equal
  characteristic, for a family indexed by any finite type and any models of the localizations,
  with exponents prime to the residue characteristic.
* `exists_fEt_kummerAlgebra_of_isTamelyRamifiedAlong`: the same for an étale covering `V₁` of
  an open `U₁ = D(∏ aᵢ)` of `Spec A`, in terms of the categories of étale coverings.
* `relativeAbhyankar_of_isTamelyRamifiedAlong`: the conclusion of XIII.5.5 at a geometric point
  `x̄` of a scheme `X` under the hypotheses above.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct

namespace SGA.SGA1.ExposeXIII

section Ring

/-- Reindexing the variables of a Kummer algebra `B[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)` along a bijection of the
index types. -/
noncomputable def KummerAlgebra.reindexEquiv {B : Type*} [CommRing B] {ι κ : Type*} (e : κ ≃ ι)
    (n : ι → ℕ) (f : ι → B) : KummerAlgebra n f ≃ₐ[B] KummerAlgebra (n ∘ e) (f ∘ e) :=
  AlgEquiv.ofAlgHom
    (KummerAlgebra.lift (fun i ↦ KummerAlgebra.T (n ∘ e) (f ∘ e) (e.symm i)) fun i ↦ by
      simpa using KummerAlgebra.T_pow (n ∘ e) (f ∘ e) (e.symm i))
    (KummerAlgebra.lift (fun j ↦ KummerAlgebra.T n f (e j)) fun j ↦ KummerAlgebra.T_pow n f (e j))
    (KummerAlgebra.algHom_ext fun j ↦ by simp)
    (KummerAlgebra.algHom_ext fun i ↦ by simp)

/-- XIII.5.2 for a regular local ring `A` of equal characteristic (e.g. containing a field), for
a family `(aᵢ)_{i ∈ I}` indexed by a finite type and any model `Aₕ` of `A[1/∏ aᵢ]`: if `B` is a
finite étale `Aₕ`-algebra tamely ramified along `Σ div aᵢ`, there are integers `nᵢ` prime to the
residue characteristic and a finite étale algebra `W` over `A' = A[Tᵢ]/(Tᵢ^{nᵢ} - aᵢ)` which
restricts to `A' ⊗_A B` over `A'[1/∏ aᵢ]` (any model `L` of it). The `nᵢ` are common multiples of
the ramification indices above `(aᵢ)`, nonzero in `κ((aᵢ))`, which has the residue characteristic
of `A`. -/
theorem exists_etale_kummerAlgebra_of_ringChar_eq (A : Type u) [CommRing A]
    [IsRegularLocalRing A] (hchar : ringChar A = ringChar (ResidueField A)) {I : Type}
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
  -- common multiples of the ramification indices
  have hN : ∀ i : I, ∃ n : ℕ, (n : A) ∉ Ideal.span {a i} ∧
      ∀ (Q : Ideal (integralClosure A (FractionRing A ⊗[A] B))) [Q.IsPrime],
        Q.LiesOver (Ideal.span {a i}) → Q.ramificationIdx A ∣ n := fun i ↦ by
    obtain ⟨_, _⟩ := hg.isDiscreteValuationRing_localization (e.symm i)
    have := exists_ramificationIdx_dvd_of_isTamelyRamifiedAlong g hg.ne_zero B hgB (e.symm i)
    simpa only [g, Function.comp_apply, Equiv.apply_symm_apply] using this
  choose n hnf hndvd using hN
  have hnm (i : I) : (n i : A) ∉ maximalIdeal A := by
    rw [← natCast_mem_iff_of_ringChar_eq (ringChar_quotient_eq_of_ringChar_eq hchar
      (ha.span_singleton_le_maximalIdeal i))]
    exact hnf i
  have hnpos (i : I) : 0 < n i := Nat.pos_of_ne_zero fun h ↦ hnf i (by
    rw [h, Nat.cast_zero]; exact zero_mem _)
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

set_option backward.isDefEq.respectTransparency false in
/-- A morphism from an affine scheme to `Spec R` is `Spec` of its map on global sections. -/
theorem eq_isoSpec_hom_comp_specMap {R : CommRingCat.{u}} {T : Scheme.{u}} [IsAffine T]
    (g : T ⟶ Spec R) :
    g = T.isoSpec.hom ≫ Spec.map ((Scheme.ΓSpecIso R).inv ≫ g.appTop) := by
  have := (arrowIsoSpecΓOfIsAffine g).hom.w
  simp only [Arrow.mk_left, Arrow.mk_right, Arrow.isoMk_hom_left, arrowIsoSpecΓOfIsAffine,
    Arrow.isoMk_hom_right, Arrow.mk_hom, Scheme.isoSpec_Spec_hom] at this
  rw [Spec.map_comp, ← Category.assoc, this, Category.assoc, ← Spec.map_comp,
    Iso.inv_hom_id, Spec.map_id, Category.comp_id]

/-- A finite étale morphism to `Spec R` induces a finite étale ring map on global sections. -/
theorem finite_and_etale_ΓSpecIso_inv_comp_appTop {R : CommRingCat.{u}} {T : Scheme.{u}}
    (g : T ⟶ Spec R) [IsFinite g] [Etale g] :
    ((Scheme.ΓSpecIso R).inv ≫ g.appTop).hom.Finite ∧
      ((Scheme.ΓSpecIso R).inv ≫ g.appTop).hom.Etale := by
  have : IsAffine T := isAffine_of_isAffineHom g
  have hφ : Spec.map ((Scheme.ΓSpecIso R).inv ≫ g.appTop) = T.isoSpec.inv ≫ g := by
    rw [Iso.eq_inv_comp]
    exact (eq_isoSpec_hom_comp_specMap g).symm
  have h₁ : IsFinite (Spec.map ((Scheme.ΓSpecIso R).inv ≫ g.appTop)) := by
    rw [hφ]; infer_instance
  have h₂ : Etale (Spec.map ((Scheme.ΓSpecIso R).inv ≫ g.appTop)) := by
    rw [hφ]; infer_instance
  exact ⟨(IsFinite.SpecMap_iff _).mp h₁, (HasRingHomProperty.Spec_iff (P := @Etale)).mp h₂⟩

/-- The fibre product of two schemes isomorphic to `Spec B` and `Spec B'` over `Spec R` is
`Spec (B ⊗_R B')`. -/
theorem isPullback_specMap_tensorProduct_of_iso (R B B' : Type u) [CommRing R] [CommRing B]
    [CommRing B'] [Algebra R B] [Algebra R B'] {T T' : Scheme.{u}} (g : T ⟶ Spec (.of R))
    (g' : T' ⟶ Spec (.of R)) (e : T ≅ Spec (.of B)) (e' : T' ≅ Spec (.of B'))
    (hg : g = e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (hg' : g' = e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R B'))) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (S := B ⊗[R] B')
        Algebra.TensorProduct.includeLeftRingHom) ≫ e.inv)
      (Spec.map (CommRingCat.ofHom (S := B ⊗[R] B')
        Algebra.TensorProduct.includeRight.toRingHom) ≫ e'.inv) g g' :=
  (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R B B')).of_iso
    (Iso.refl _) e.symm e'.symm (Iso.refl _) (by simp) (by simp) (by simp [hg]) (by simp [hg'])

/-- An open of `Spec R` equal to `D(h)` is `Spec R[1/h]`. -/
theorem exists_iso_spec_away_of_eq_basicOpen {R : CommRingCat.{u}} (h : R) (U : (Spec R).Opens)
    (hU : U = PrimeSpectrum.basicOpen h) :
    ∃ e : (U : Scheme.{u}) ≅ Spec (.of (Localization.Away h)),
      e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away h))) = U.ι := by
  subst hU
  exact ⟨basicOpenIsoSpecAway h, basicOpenIsoSpecAway_hom_SpecMap h⟩

/-- XIII.5.2 in terms of étale coverings, for a regular local ring `A` of equal characteristic:
let `(aᵢ)_{i ∈ I}` be part of a regular system of parameters, `U₁ = D(∏ aᵢ) ⊆ Spec A` and `V₁` an
étale covering of `U₁` whose ring is tamely ramified along `Σ div aᵢ` (XIII.2.3 c),
`IsTamelyRamifiedAlong`). Then there are integers `nᵢ` prime to the residue characteristic of `A`
and an étale covering `E` of `X' = Spec A[Tᵢ]/(Tᵢ^{nᵢ} - aᵢ)` whose restriction to the inverse
image `U'` of `U₁` is the inverse image of `V₁`. (SGA takes for `nᵢ` the l.c.m. of the
ramification indices above `(aᵢ)`; here the `nᵢ` are common multiples of them. The uniqueness of
`E` is not stated.) -/
theorem exists_fEt_kummerAlgebra_of_isTamelyRamifiedAlong (A : Type u) [CommRing A]
    [IsRegularLocalRing A] (hchar : ringChar A = ringChar (ResidueField A)) {I : Type}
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
  obtain ⟨n, hn, W, _, _, _, _, hW⟩ := exists_etale_kummerAlgebra_of_ringChar_eq A hchar a ha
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

/-- The inverse image in the strict localization of the nonvanishing locus of a global
function. -/
theorem fromSpecStrictLocalization_preimage_basicOpen (ξ : Spec (.of Ω) ⟶ X) (g : Γ(X, ⊤)) :
    ξ.fromSpecStrictLocalization ⁻¹ᵁ X.basicOpen g =
      PrimeSpectrum.basicOpen (toStrictLocalizationTop ξ g) := by
  rw [Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine']
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A global function which does not vanish at the image of a geometric point is a unit in the
strict localization. -/
theorem isUnit_toStrictLocalizationTop (ξ : Spec (.of Ω) ⟶ X) (g : Γ(X, ⊤))
    (h : ξ.imagePoint ∉ X.zeroLocus {g}) : IsUnit (toStrictLocalizationTop ξ g) := by
  rw [Scheme.zeroLocus_singleton, Set.mem_compl_iff, not_not] at h
  have h' : closedPoint ξ.strictLocalization ∈
      ξ.fromSpecStrictLocalization ⁻¹ᵁ X.basicOpen g := by
    change ξ.fromSpecStrictLocalization (closedPoint _) ∈ X.basicOpen g
    rw [ξ.fromSpecStrictLocalization_closedPoint]
    exact h
  rw [fromSpecStrictLocalization_preimage_basicOpen] at h'
  exact IsLocalRing.notMem_maximalIdeal.mp h'

set_option backward.isDefEq.respectTransparency false in
/-- XIII.5.5, notation: the inverse image `U₁` of `U = ⋂ D(fᵢ)` in the strict localization is
the nonvanishing locus of the product of the `fᵢ`, `i ∈ I(x)` (the other `fᵢ` are units). -/
theorem fromSpecStrictLocalization_preimage_iInf_basicOpen (ξ : Spec (.of Ω) ⟶ X) {ι : Type}
    [Finite ι] (f : ι → Γ(X, ⊤)) [Fintype {i | ξ.imagePoint ∈ X.zeroLocus {f i}}] :
    ξ.fromSpecStrictLocalization ⁻¹ᵁ ⨅ i, X.basicOpen (f i) =
      PrimeSpectrum.basicOpen (∏ i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}},
        toStrictLocalizationTop ξ (f i)) := by
  ext P
  have h1 (i : ι) : ξ.fromSpecStrictLocalization P ∈ X.basicOpen (f i) ↔
      toStrictLocalizationTop ξ (f i) ∉ PrimeSpectrum.asIdeal P := by
    change P ∈ ξ.fromSpecStrictLocalization ⁻¹ᵁ X.basicOpen (f i) ↔ _
    rw [fromSpecStrictLocalization_preimage_basicOpen]
    rfl
  change ξ.fromSpecStrictLocalization P ∈ ((⨅ i, X.basicOpen (f i) : X.Opens) : Set X) ↔
    (∏ i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}}, toStrictLocalizationTop ξ (f i)) ∉
      PrimeSpectrum.asIdeal P
  rw [TopologicalSpace.Opens.coe_iInf, Set.mem_iInter, Ideal.IsPrime.prod_mem_iff]
  constructor
  · rintro h ⟨i, -, hi⟩
    exact (h1 i).mp (h i) hi
  · intro h i
    refine (h1 i).mpr fun hi ↦ ?_
    by_cases hx : ξ.imagePoint ∈ X.zeroLocus {f i}
    · exact h ⟨⟨i, hx⟩, Finset.mem_univ _, hi⟩
    · exact (PrimeSpectrum.isPrime P).ne_top
        (Ideal.eq_top_of_isUnit_mem _ hi (isUnit_toStrictLocalizationTop ξ (f i) hx))

/-- XIII.5.5 at a geometric point `x̄` of a scheme `X` at which the strict localization
`A = 𝒪^{sh}_{X,x̄}` is a regular local ring of equal characteristic and the `fᵢ`, `i ∈ I(x)`, are
part of a regular system of parameters of `A` (this holds when `X` is smooth over a field and
`Σ div fᵢ` has strictly normal crossings), with the tameness of `V₁` expressed on `A` itself
(XIII.2.3 c), `IsTamelyRamifiedAlong`) and not on geometric fibres as in XIII.5.5: there are
integers `nᵢ` prime to the characteristic of `κ(x)` such that the inverse image of `V₁` extends
to an étale covering of `X'₁ = Spec A[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)`. No base scheme `S` occurs. (The
uniqueness of the extension is not stated.) -/
theorem relativeAbhyankar_of_isTamelyRamifiedAlong {ι : Type} [Finite ι] (f : ι → Γ(X, ⊤))
    (ξ : Spec (.of Ω) ⟶ X) [IsRegularLocalRing ξ.strictLocalization]
    (hchar : ringChar ξ.strictLocalization = ringChar (ResidueField ξ.strictLocalization))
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
  obtain ⟨n, hn, E, hE⟩ := exists_fEt_kummerAlgebra_of_isTamelyRamifiedAlong ξ.strictLocalization
    hchar _ ha _ (fromSpecStrictLocalization_preimage_iInf_basicOpen ξ f) V₁ hV
  refine ⟨n, fun i hdvd ↦ hn i ?_, E, hE⟩
  let φ : X.residueField ξ.imagePoint →+* ResidueField ξ.strictLocalization :=
    IsLocalRing.ResidueField.map (algebraMap (X.presheaf.stalk ξ.imagePoint) ξ.strictLocalization)
  let _ : Algebra (X.residueField ξ.imagePoint) (ResidueField ξ.strictLocalization) := φ.toAlgebra
  rw [← IsLocalRing.residue_eq_zero_iff, map_natCast, ringChar.spec,
    ← Algebra.ringChar_eq (X.residueField ξ.imagePoint) (ResidueField ξ.strictLocalization)]
  exact hdvd

end GeometricPoint

end SGA.SGA1.ExposeXIII
