/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.RelativeAbhyankarBranchModel
import SGA.SGA1.ExposeXIII.TameGroundFieldLocal

/-!
# SGA 1, Exposé XIII, 5.5: tameness of a model

A model of `V₁` (`RelativeAbhyankarModel`) over a finite type `ℤ`-algebra `R₀` is an étale algebra `B₀`
over `R₀[tᵢ, u_k]` with an étale covering `V₀` of `D(∏ tᵢ) ⊆ Spec B₀`. Let `K` be a field over
`O = 𝒪^{sh}_{S,s̄}`, and for each `j` let `D` be a local ring of `A ⊗_O K` at a point minimal over `aⱼ`.
If `V₀` is tamely ramified over each `D`, it is tamely ramified along the `tⱼ` over every normal finite
type subring `R` of `K` (`modelIsTameOver_of_isTameAtLocalRing`). There is no condition on the size of
`R`: tameness does not see the ground field (`isTameAtLocalRing_localization_of_groundField`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace
open scoped TensorProduct

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV SGA.SGA1.ExposeIX

section Pullback

/-- The ring of an affine scheme obtained by base change is the tensor product. -/
lemma nonempty_algEquiv_tensorProduct_of_isPullback {A A' N : Type u} [CommRing A] [CommRing A']
    [CommRing N] [Algebra A A'] [Algebra A' N] {T T' : Scheme.{u}} [IsAffine T'] {g : T ⟶ T'}
    {t : T ⟶ Spec (.of A')} (v : T' ⟶ Spec (.of A))
    (h : IsPullback g t v (Spec.map (CommRingCat.ofHom (algebraMap A A')))) (e : T ≅ Spec (.of N))
    (he : t = e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A' N))) :
    letI : Algebra A Γ(T', ⊤) := ((Scheme.ΓSpecIso (.of A)).inv ≫ v.appTop).hom.toAlgebra
    Nonempty (N ≃ₐ[A'] A' ⊗[A] Γ(T', ⊤)) := by
  let _ : Algebra A Γ(T', ⊤) := ((Scheme.ΓSpecIso (.of A)).inv ≫ v.appTop).hom.toAlgebra
  have hT := isPullback_specMap_tensorProduct_of_iso A A' Γ(T', ⊤)
    (Spec.map (CommRingCat.ofHom (algebraMap A A'))) v (Iso.refl _) T'.isoSpec
    (by rw [Iso.refl_hom, Category.id_comp]) (eq_isoSpec_hom_comp_specMap (R := .of A) v)
  let i := h.isoIsPullback _ _ hT.flip
  have hi : i.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A' (A' ⊗[A] Γ(T', ⊤)))) = t := by
    calc i.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A' (A' ⊗[A] Γ(T', ⊤)))) =
        i.hom ≫ (Spec.map (CommRingCat.ofHom (S := A' ⊗[A] Γ(T', ⊤))
          Algebra.TensorProduct.includeLeftRingHom) ≫ (Iso.refl _).inv) := by
          rw [Iso.refl_inv, Category.comp_id]
      _ = t := h.isoIsPullback_hom_snd _ _ hT.flip
  refine nonempty_algEquiv_of_specMap_iso (e.symm ≪≫ i) ?_
  rw [Iso.trans_hom, Category.assoc, hi, he, Iso.symm_hom, Iso.inv_hom_id_assoc]

/-- The source of an étale covering of `D(a) ⊆ Spec A` is affine. -/
lemma isAffine_fEt_left {A : Type u} [CommRing A] (a : A) {U : (Spec (.of A)).Opens}
    (hU : U = PrimeSpectrum.basicOpen a) (V : FEt (U : Scheme.{u})) : IsAffine V.left := by
  have : IsFinite V.hom := V.prop.1
  obtain ⟨e, -⟩ := exists_iso_spec_away_of_eq_basicOpen (R := .of A) a U hU
  have : IsAffine (U : Scheme.{u}) := .of_isIso e.hom
  let v : V.left ⟶ (U : Scheme.{u}) := V.hom
  exact isAffine_of_isAffineHom v

/-- The ring of an étale covering of `D(a) ⊆ Spec A` is étale over `A`. -/
lemma etale_algebra_fEt {A : Type u} [CommRing A] (a : A) {U : (Spec (.of A)).Opens}
    (hU : U = PrimeSpectrum.basicOpen a) (V : FEt (U : Scheme.{u})) :
    letI : Algebra A Γ(V.left, ⊤) :=
      ((Scheme.ΓSpecIso (.of A)).inv ≫ (V.hom ≫ U.ι).appTop).hom.toAlgebra
    Algebra.Etale A Γ(V.left, ⊤) := by
  have : Etale V.hom := V.prop.2
  have hA : IsAffine V.left := isAffine_fEt_left a hU V
  have : IsAffine ((𝟭 Scheme.{u}).obj V.left) := hA
  let _ : Algebra A Γ(V.left, ⊤) :=
    ((Scheme.ΓSpecIso (.of A)).inv ≫ (V.hom ≫ U.ι).appTop).hom.toAlgebra
  have h₁ : Etale (V.hom ≫ U.ι) := inferInstance
  have h₂ : Etale (Spec.map ((Scheme.ΓSpecIso (.of A)).inv ≫ (V.hom ≫ U.ι).appTop)) := by
    have : Spec.map ((Scheme.ΓSpecIso (.of A)).inv ≫ (V.hom ≫ U.ι).appTop) =
        V.left.isoSpec.inv ≫ V.hom ≫ U.ι := by
      rw [Iso.eq_inv_comp]
      exact (eq_isoSpec_hom_comp_specMap (R := .of A) (V.hom ≫ U.ι)).symm
    rw [this]
    infer_instance
  exact RingHom.etale_algebraMap.mp (HasRingHomProperty.Spec_iff.mp h₂)

/-- The ring of the inverse image of an étale covering along `g : B → Λ` is the tensor product. -/
lemma nonempty_algEquiv_tensorProduct_fEt {B Λ : Type u} [CommRing B] [CommRing Λ] (g : B →+* Λ)
    (a : B) {U : (Spec (.of B)).Opens} (hU : U = PrimeSpectrum.basicOpen a)
    (V : FEt (U : Scheme.{u})) :
    letI V' := (FEt.pullback (Spec.map (CommRingCat.ofHom g) ∣_ U)).obj V
    letI : Algebra Λ Γ(V'.left, ⊤) := ((Scheme.ΓSpecIso (.of Λ)).inv ≫
      (V'.hom ≫ (Spec.map (CommRingCat.ofHom g) ⁻¹ᵁ U).ι).appTop).hom.toAlgebra
    letI : Algebra B Γ(V.left, ⊤) :=
      ((Scheme.ΓSpecIso (.of B)).inv ≫ (V.hom ≫ U.ι).appTop).hom.toAlgebra
    letI : Algebra B Λ := g.toAlgebra
    Nonempty (Γ(V'.left, ⊤) ≃ₐ[Λ] Λ ⊗[B] Γ(V.left, ⊤)) := by
  let c := Spec.map (CommRingCat.ofHom g) ∣_ U
  let V' := (FEt.pullback c).obj V
  let _ : Algebra B Λ := g.toAlgebra
  have hA : IsAffine V.left := isAffine_fEt_left a hU V
  have : IsAffine ((𝟭 Scheme.{u}).obj V.left) := hA
  have hU' : Spec.map (CommRingCat.ofHom g) ⁻¹ᵁ U = PrimeSpectrum.basicOpen (g a) := by
    rw [hU]
    rfl
  have hA' : IsAffine V'.left := isAffine_fEt_left (g a) hU' V'
  have : IsAffine ((𝟭 Scheme.{u}).obj V'.left) := hA'
  have : IsAffine (pullback V.hom c) := hA'
  let _ : Algebra Λ Γ(V'.left, ⊤) := ((Scheme.ΓSpecIso (.of Λ)).inv ≫
      (V'.hom ≫ (Spec.map (CommRingCat.ofHom g) ⁻¹ᵁ U).ι).appTop).hom.toAlgebra
  have h : IsPullback (pullback.fst V.hom c)
      (V'.hom ≫ (Spec.map (CommRingCat.ofHom g) ⁻¹ᵁ U).ι) (V.hom ≫ U.ι)
      (Spec.map (CommRingCat.ofHom (algebraMap B Λ))) :=
    (IsPullback.of_hasPullback V.hom c).paste_vert
      (isPullback_morphismRestrict (Spec.map (CommRingCat.ofHom g)) U)
  exact nonempty_algEquiv_tensorProduct_of_isPullback (A' := Λ) (N := Γ(V'.left, ⊤)) (V.hom ≫ U.ι) h
    V'.left.isoSpec (eq_isoSpec_hom_comp_specMap (R := .of Λ) _)

end Pullback

section Model

variable {O A : Type u} [CommRing O] [CommRing A] [Algebra O A] {I κ : Type} [Fintype I] [Finite κ]
  {R₀ : Type u} [CommRing R₀] {B₀ : Type u} [CommRing B₀]
  [Algebra (MvPolynomial (I ⊕ κ) R₀) B₀] [Algebra.Etale (MvPolynomial (I ⊕ κ) R₀) B₀]
  (β : B₀ →+* A)

/-- The tameness needed of the model over `R`, as in `ModelIsTame`, but only for the local rings `Λ` of
the model: the étale coordinates of `Λ` over `R` come from `B₀`, and the two maps `R₀ → Λ` agree. -/
def ModelIsTameOver (C : Type u) [CommRing C] [Algebra O C] (R : Type u) [CommRing R] (r : R →+* C)
    (ρR : R₀ →+* R) {U₀ : (Spec (.of B₀)).Opens} (V₀ : FEt (U₀ : Scheme.{u})) : Prop :=
  ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [Algebra R Λ]
    (h : κ → Λ) (g : B₀ →+* Λ) (l : Λ →+* A ⊗[O] C),
    (MvPolynomial.aeval (R := R) (Sum.elim (fun i : I ↦ g (modelCoord (κ := κ) R₀ B₀ i))
      h)).toRingHom.FormallyEtale →
    (∀ i : I, g (modelCoord (κ := κ) R₀ B₀ i) ∈ maximalIdeal Λ) →
    (∀ x, l (g x) = algebraMap A (A ⊗[O] C) (β x)) →
    (∀ x, l (algebraMap R Λ x) = 1 ⊗ₜ r x) →
    (∀ v, h v = g (algebraMap (MvPolynomial (I ⊕ κ) R₀) B₀ (MvPolynomial.X (Sum.inr v)))) →
    (∀ x, g (algebraMap (MvPolynomial (I ⊕ κ) R₀) B₀ (MvPolynomial.C x)) = algebraMap R Λ (ρR x)) →
    letI V := (FEt.pullback (Spec.map (CommRingCat.ofHom g) ∣_ U₀)).obj V₀
    letI : Algebra Λ Γ(V.left, ⊤) := ((Scheme.ΓSpecIso (.of Λ)).inv ≫
      (V.hom ≫ (Spec.map (CommRingCat.ofHom g) ⁻¹ᵁ U₀).ι).appTop).hom.toAlgebra
    IsTamelyRamifiedAlong (fun i : I ↦ g (modelCoord (κ := κ) R₀ B₀ i)) Γ(V.left, ⊤)

/-- **Tameness of the model.** Let `K` be a perfect field over `O` and `R ⊆ K` a noetherian normal
subring, with `R → C ⊆ K` and `R₀ → R` compatible. Suppose that for each `j` there is a discrete
valuation ring `D` over `A ⊗_O K`, weakly étale over `K[tᵢ, u_k]` (through the coordinates of the
model), with uniformizer `t_j` and `𝔪_D ∩ K[tᵢ, u_k] = (t_j)`, such that `V₀` is tamely ramified over
`D`. Then the model is tame over `R`. -/
theorem modelIsTameOver_of_isTameAtLocalRing (K : Type u) [Field K] [PerfectField K] [Algebra O K]
    (C : Type u) [CommRing C] [Algebra O C] (c : C →ₐ[O] K) (R : Type u) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] (r : R →+* C)
    (hr : Function.Injective (c.toRingHom.comp r))
    (ρR : R₀ →+* R) {U₀ : (Spec (.of B₀)).Opens}
    (hU₀ : U₀ = PrimeSpectrum.basicOpen (∏ i : I, modelCoord (κ := κ) R₀ B₀ i))
    (V₀ : FEt (U₀ : Scheme.{u}))
    (hD : letI : Algebra B₀ Γ(V₀.left, ⊤) :=
        ((Scheme.ΓSpecIso (.of B₀)).inv ≫ (V₀.hom ≫ U₀.ι).appTop).hom.toAlgebra
      ∀ j : I, ∃ (D : Type u) (_ : CommRing D) (_ : IsDomain D) (_ : IsDiscreteValuationRing D)
        (τ : A ⊗[O] K →+* D) (d : MvPolynomial (I ⊕ κ) K →+* D),
        (∀ x, d (MvPolynomial.C x) = τ (1 ⊗ₜ x)) ∧
        (∀ v, d (MvPolynomial.X v) =
          τ (β (algebraMap (MvPolynomial (I ⊕ κ) R₀) B₀ (MvPolynomial.X v)) ⊗ₜ 1)) ∧
        @Algebra.WeaklyEtale _ D _ _ d.toAlgebra ∧ maximalIdeal D = Ideal.span {d (MvPolynomial.X (Sum.inl j))} ∧
        (maximalIdeal D).comap d = Ideal.span {MvPolynomial.X (Sum.inl j)} ∧
        IsTameAtLocalRing Γ(V₀.left, ⊤)
          ((τ.comp (algebraMap A (A ⊗[O] K))).comp β)) :
    ModelIsTameOver (O := O) (A := A) (I := I) (κ := κ) (R₀ := R₀) β C R r ρR V₀ := by
  classical
  intro Λ _ _ _ _ h g l hFE hmem hlg hlR hhg hgC
  let W := Γ(V₀.left, ⊤)
  let _ : Algebra B₀ W := ((Scheme.ΓSpecIso (.of B₀)).inv ≫ (V₀.hom ≫ U₀.ι).appTop).hom.toAlgebra
  have hW : Algebra.Etale B₀ W := etale_algebra_fEt _ hU₀ V₀
  let V := (FEt.pullback (Spec.map (CommRingCat.ofHom g) ∣_ U₀)).obj V₀
  let _ : Algebra Λ Γ(V.left, ⊤) := ((Scheme.ΓSpecIso (.of Λ)).inv ≫
      (V.hom ≫ (Spec.map (CommRingCat.ofHom g) ⁻¹ᵁ U₀).ι).appTop).hom.toAlgebra
  let _ : Algebra B₀ Λ := g.toAlgebra
  obtain ⟨eV⟩ : Nonempty (Γ(V.left, ⊤) ≃ₐ[Λ] Λ ⊗[B₀] W) :=
    nonempty_algEquiv_tensorProduct_fEt g _ hU₀ V₀
  let σ := I ⊕ κ
  let P₀ := MvPolynomial σ R₀
  let t (v : σ) : B₀ := algebraMap P₀ B₀ (MvPolynomial.X v)
  obtain ⟨⟨_, _⟩, ht0, htp, -⟩ := isDomain_and_isPrime_of_formallyEtale_aeval (O := R)
    (fun i : I ↦ g (modelCoord (κ := κ) R₀ B₀ i)) h hFE hmem
  intro j Q _ hQ
  have : (Ideal.span {g (t (Sum.inl j))}).IsPrime := htp j
  let p : Ideal Λ := Ideal.span {g (t (Sum.inl j))}
  have hEdvr : IsDiscreteValuationRing (Localization.AtPrime p) :=
    isDiscreteValuationRing_localization_span_singleton (ht0 j)
  obtain ⟨D, _, _, _, τ, d, hdC, hdX, hd, hm, hc, hW'⟩ := hD j
  -- `λ : Λ → D`
  let cT : A ⊗[O] C →ₐ[O] A ⊗[O] K := Algebra.TensorProduct.map (AlgHom.id O A) c
  let lam : Λ →+* D := τ.comp (cT.toRingHom.comp l)
  have hlamB (x : B₀) : lam (g x) = τ (β x ⊗ₜ 1) := by
    change τ (cT (l (g x))) = _
    rw [hlg]
    change τ (Algebra.TensorProduct.map (AlgHom.id O A) c (β x ⊗ₜ 1)) = _
    rw [Algebra.TensorProduct.map_tmul, map_one]
    rfl
  let i : R →+* K := c.toRingHom.comp r
  have hlamR (x : R) : lam (algebraMap R Λ x) = d (MvPolynomial.C (i x)) := by
    change τ (cT (l (algebraMap R Λ x))) = _
    rw [hlR, hdC]
    change τ (Algebra.TensorProduct.map (AlgHom.id O A) c (1 ⊗ₜ r x)) = _
    rw [Algebra.TensorProduct.map_tmul, map_one]
    rfl
  have hlamX (v : σ) : lam (g (t v)) = d (MvPolynomial.X v) := by
    rw [hlamB, hdX]
  have hW'' : IsTameAtLocalRing W (lam.comp g) := by
    have : lam.comp g = (τ.comp (algebraMap A (A ⊗[O] K))).comp β := RingHom.ext hlamB
    rw [this]
    exact hW'
  have htame := isTameAtLocalRing_localization_of_lam (Sum.inl j) i hr ρR d hd hm hc g lam hgC hlamX
    hlamR (ht0 j) hW''
  exact isTamelyRamifiedAt_of_isTameAtLocalRing g p ⟨eV⟩ htame Q hQ

end Model

section Branch

variable {O A : Type u} [CommRing O] [IsStrictlyHenselian O] [CommRing A] [IsStrictlyHenselian A]
  [Algebra O A] [IsLocalHom (algebraMap O A)] {I κ : Type} [Fintype I] (a : I → A)
  {R₀ : Type u} [CommRing R₀] {B₀ : Type u} [CommRing B₀]
  [Algebra (MvPolynomial (I ⊕ κ) R₀) B₀] [Algebra.Etale (MvPolynomial (I ⊕ κ) R₀) B₀]
  (ρ : R₀ →+* O) (β : B₀ →+* A)

/-- **XIII 5.5 on one branch**: `exists_hasSections_of_model`, with the weaker tameness hypothesis
`ModelIsTameOver` (same proof). -/
theorem exists_hasSections_of_modelIsTameOver (ha : ∀ i, a i ∈ maximalIdeal A) {U₁ : (Spec (.of A)).Opens}
    (V₁ : FEt (U₁ : Scheme.{u})) [Finite κ]
    (hβρ : ∀ x, β (algebraMap (MvPolynomial (I ⊕ κ) R₀) B₀ (MvPolynomial.C x)) =
      algebraMap O A (ρ x))
    (hβ : ∀ i, β (modelCoord (κ := κ) R₀ B₀ i) = a i) {U₀ : (Spec (.of B₀)).Opens}
    (hU₀ : U₀ = PrimeSpectrum.basicOpen (∏ i : I, modelCoord (κ := κ) R₀ B₀ i))
    (V₀ : FEt (U₀ : Scheme.{u})) (u : (U₁ : Scheme.{u}) ⟶ U₀)
    (hu : u ≫ U₀.ι = U₁.ι ≫ Spec.map (CommRingCat.ofHom β)) (eV : V₁ ≅ (FEt.pullback u).obj V₀)
    (C : Type u) [CommRing C] [IsLocalRing C] [Algebra O C] [Module.Finite O C] (R : Type u)
    [CommRing R] [IsNoetherianRing R] [IsDomain R] [IsIntegrallyClosed R] (r : R →+* C)
    (ρR : R₀ →+* R) (hρR : ∀ x, r (ρR x) = algebraMap O C (ρ x))
    (ht : ModelIsTameOver (O := O) (A := A) (I := I) (κ := κ) (R₀ := R₀) β C R r ρR V₀) :
    ∃ n : I → ℕ, (∀ i, 0 < n i) ∧ (∀ i, IsUnit (n i : A)) ∧
      HasSections (pullback.snd V₁.hom
        (pullback.fst (kummerSpecToBase a U₁ n) (finiteSpec (O := O) C) ≫ kummerSpec a n ∣_ U₁)) := by
  classical
  let σ := I ⊕ κ
  let P₀ := MvPolynomial σ R₀
  let P := MvPolynomial σ R
  let _ : Algebra P₀ P := (MvPolynomial.map ρR).toAlgebra
  let BR := P ⊗[P₀] B₀
  let AC := A ⊗[O] C
  have hAC : IsLocalRing AC := tensorProduct_of_finite
  -- `B_R → A ⊗_O C`
  let ψP : P →+* AC := MvPolynomial.eval₂Hom
    ((Algebra.TensorProduct.includeRight : C →ₐ[O] AC).toRingHom.comp r)
    (fun v ↦ algebraMap A AC (β (algebraMap P₀ B₀ (MvPolynomial.X v))))
  let ψB : B₀ →+* AC := (algebraMap A AC).comp β
  have hψ : ψP.comp (algebraMap P₀ P) = ψB.comp (algebraMap P₀ B₀) := by
    refine MvPolynomial.ringHom_ext (fun x ↦ ?_) (fun v ↦ ?_)
    · change ψP (MvPolynomial.map ρR (MvPolynomial.C x)) = algebraMap A AC (β _)
      rw [MvPolynomial.map_C, hβρ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
      change (1 : A) ⊗ₜ[O] r (ρR x) = algebraMap O A (ρ x) ⊗ₜ[O] (1 : C)
      rw [hρR, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul]
    · change ψP (MvPolynomial.map ρR (MvPolynomial.X v)) = algebraMap A AC (β _)
      rw [MvPolynomial.map_X, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
  let _ : Algebra P₀ AC := (ψB.comp (algebraMap P₀ B₀)).toAlgebra
  let ψP' : P →ₐ[P₀] AC := { ψP with commutes' := fun x ↦ congr($hψ x) }
  let ψB' : B₀ →ₐ[P₀] AC := { ψB with commutes' := fun x ↦ rfl }
  let ψ : BR →ₐ[P₀] AC := Algebra.TensorProduct.lift ψP' ψB' fun _ _ ↦ Commute.all _ _
  -- the local ring `Λ`
  let q := (maximalIdeal AC).comap ψ.toRingHom
  let Λ := Localization.AtPrime q
  obtain ⟨l, hlloc, hl⟩ := exists_isLocalHom_localization ψ.toRingHom
  let _ : Algebra R Λ := ((algebraMap BR Λ).comp ((algebraMap P BR).comp MvPolynomial.C)).toAlgebra
  have hnoeth : IsNoetherianRing Λ := by
    have : IsNoetherianRing BR := Algebra.FiniteType.isNoetherianRing P BR
    exact IsLocalization.isNoetherianRing q.primeCompl _ inferInstance
  let h (k : κ) : Λ := algebraMap BR Λ (algebraMap P BR (MvPolynomial.X (Sum.inr k)))
  let g : B₀ →+* Λ :=
    (algebraMap BR Λ).comp (Algebra.TensorProduct.includeRight : B₀ →ₐ[P₀] BR).toRingHom
  let b (i : I) : Λ := g (modelCoord (κ := κ) R₀ B₀ i)
  have hbX (v : σ) : (1 : P) ⊗ₜ[P₀] algebraMap P₀ B₀ (MvPolynomial.X v) =
      algebraMap P BR (MvPolynomial.X v) := by
    have : algebraMap P₀ P (MvPolynomial.X v) = MvPolynomial.X v := MvPolynomial.map_X _ _
    change _ = (MvPolynomial.X v : P) ⊗ₜ[P₀] (1 : B₀)
    rw [← this, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul]
  have hFE : (MvPolynomial.aeval (R := R) (Sum.elim b h)).toRingHom.FormallyEtale := by
    have h₁ : (MvPolynomial.aeval (R := R) (Sum.elim b h)).toRingHom =
        (algebraMap BR Λ).comp (algebraMap P BR) := by
      refine MvPolynomial.ringHom_ext (fun x ↦ ?_) (fun v ↦ ?_)
      · exact (MvPolynomial.aeval (R := R) (Sum.elim b h)).commutes x
      · change MvPolynomial.aeval _ (MvPolynomial.X v) = _
        rw [MvPolynomial.aeval_X]
        rcases v with i | k
        · exact congrArg (algebraMap BR Λ) (hbX (Sum.inl i))
        · rfl
    rw [h₁]
    have h₂ : Algebra.FormallyEtale P BR := inferInstance
    have h₃ : Algebra.FormallyEtale BR Λ := .of_isLocalization q.primeCompl
    exact (RingHom.formallyEtale_algebraMap.mpr h₂).comp (RingHom.formallyEtale_algebraMap.mpr h₃)
  have hlg (x : B₀) : l (g x) = algebraMap A AC (β x) := by
    refine (hl _).trans ?_
    change ψ ((1 : P) ⊗ₜ[P₀] x) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  have hlR (x : R) : l (algebraMap R Λ x) = (1 : A) ⊗ₜ[O] r x := by
    refine (hl _).trans ?_
    change ψ ((MvPolynomial.C x : P) ⊗ₜ[P₀] (1 : B₀)) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    exact MvPolynomial.eval₂_C _ _ _
  have hmem (i : I) : b i ∈ maximalIdeal Λ := by
    have h₁ : algebraMap A AC (a i) ∈ maximalIdeal AC := by
      have := (comap_maximal_tensorProduct (R := O) (D := A) (C := C) (maximalIdeal AC)).1
      have h₂ := ha i
      rw [← this] at h₂
      exact h₂
    rw [← hβ, ← hlg] at h₁
    exact (map_mem_nonunits_iff l _).mp h₁
  have hhg (v : κ) : h v = g (algebraMap P₀ B₀ (MvPolynomial.X (Sum.inr v))) :=
    (congrArg (algebraMap BR Λ) (hbX (Sum.inr v))).symm
  have hgC (x : R₀) : g (algebraMap P₀ B₀ (MvPolynomial.C x)) = algebraMap R Λ (ρR x) := by
    refine congrArg (algebraMap BR Λ) ?_
    change (1 : P) ⊗ₜ[P₀] algebraMap P₀ B₀ (MvPolynomial.C x) =
      (MvPolynomial.C (ρR x) : P) ⊗ₜ[P₀] (1 : B₀)
    have : algebraMap P₀ P (MvPolynomial.C x) = MvPolynomial.C (ρR x) := MvPolynomial.map_C _ _
    rw [← this, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul]
  -- 5.5 over the normal base `R`
  let UΛ : (Spec (.of Λ)).Opens := Spec.map (CommRingCat.ofHom g) ⁻¹ᵁ U₀
  have hUΛ : UΛ = PrimeSpectrum.basicOpen (∏ i, b i) := by
    have : ∏ i, b i = g (∏ i : I, modelCoord (κ := κ) R₀ B₀ i) := (map_prod g _ _).symm
    rw [this]
    simp only [UΛ, hU₀]
    rfl
  let VΛ : FEt (UΛ : Scheme.{u}) := (FEt.pullback (Spec.map (CommRingCat.ofHom g) ∣_ U₀)).obj V₀
  obtain ⟨n, hn, E, ⟨eE⟩⟩ :=
    exists_fEt_kummerAlgebra_of_formallyEtale_aeval_of_isIntegrallyClosed (O := R) Λ b h hFE hmem UΛ
      hUΛ VΛ (ht Λ h g l hFE hmem hlg hlR hhg hgC)
  have hn0 (i : I) : 0 < n i := by
    refine Nat.pos_of_ne_zero fun h0 ↦ hn i ?_
    rw [h0, Nat.cast_zero]
    exact zero_mem _
  have hnA (i : I) : IsUnit (n i : A) := by
    by_contra hni
    have h₁ : (n i : A) ∈ maximalIdeal A := hni
    rw [← (comap_maximal_tensorProduct (R := O) (D := A) (C := C) (maximalIdeal AC)).1,
      Ideal.mem_comap, map_natCast, ← map_natCast l] at h₁
    exact hn i ((map_mem_nonunits_iff l _).mp h₁)
  refine ⟨n, hn0, hnA, ?_⟩
  -- the strictly local ring `T = A' ⊗_O C`
  let A' := KummerAlgebra n a
  have : IsLocalRing A' := KummerAlgebra.isLocalRing hn0 ha
  have : Algebra.IsIntegral A A' := KummerAlgebra.isIntegral _ hn0
  have : Algebra.FiniteType A A' := inferInstance
  have : Module.Finite A A' := Algebra.IsIntegral.finite
  have : IsStrictlyHenselian A' := IsStrictlyHenselian.of_finite (A := A) A'
  have hAA' : IsLocalHom (algebraMap A A') := isLocalHom_of_finite (A := A) A'
  have : IsLocalHom (algebraMap O A') := by
    rw [IsScalarTower.algebraMap_eq O A A']
    infer_instance
  let T := A' ⊗[O] C
  let γ : AC →ₐ[O] T :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom O A A') (AlgHom.id O C)
  let _ : Algebra Λ T := (γ.toRingHom.comp l).toAlgebra
  have hγ (x : A) : γ (algebraMap A AC x) = algebraMap A A' x ⊗ₜ[O] (1 : C) :=
    Algebra.TensorProduct.map_tmul _ _ _ _
  let θ : KummerAlgebra n b →ₐ[Λ] T := KummerAlgebra.lift
    (fun i ↦ KummerAlgebra.T n a i ⊗ₜ[O] (1 : C)) fun i ↦ by
      rw [Algebra.TensorProduct.tmul_pow, one_pow, KummerAlgebra.T_pow]
      change _ = γ (l (g _))
      rw [hlg, hβ, hγ]
  let W' := pullback (kummerSpecToBase a U₁ n) (finiteSpec (O := O) C)
  let res := kummerSpec a n ∣_ U₁
  let jT : W' ⟶ Spec (.of T) :=
    pullback.lift (pullback.fst _ _ ≫ (kummerSpec a n ⁻¹ᵁ U₁).ι) (pullback.snd _ _) (by
      have h₁ : Spec.map (CommRingCat.ofHom (algebraMap O A')) =
          kummerSpec a n ≫ Spec.map (CommRingCat.ofHom (algebraMap O A)) := by
        rw [IsScalarTower.algebraMap_eq O A A', CommRingCat.ofHom_comp, Spec.map_comp]
      rw [h₁, Category.assoc]
      exact pullback.condition) ≫ (pullbackSpecIso O A' C).hom
  have hjT : jT ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom : A' →+* T)) =
      pullback.fst _ _ ≫ (kummerSpec a n ⁻¹ᵁ U₁).ι := by
    rw [Category.assoc, pullbackSpecIso_hom_fst, pullback.lift_fst]
  let sθ : Spec (.of T) ⟶ Spec (.of (KummerAlgebra n b)) :=
    Spec.map (CommRingCat.ofHom θ.toRingHom)
  -- the two maps from `W'` to `Spec B₀` agree
  have key : (jT ≫ sθ) ≫ kummerSpec b n ≫ Spec.map (CommRingCat.ofHom g) =
      ((pullback.fst _ _ ≫ res) ≫ u) ≫ U₀.ι := by
    have h₁ : sθ ≫ kummerSpec b n ≫ Spec.map (CommRingCat.ofHom g) =
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : A' →+* T)) ≫
          kummerSpec a n ≫ Spec.map (CommRingCat.ofHom β) := by
      simp only [sθ, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      refine congrArg Spec.map (congrArg CommRingCat.ofHom (RingHom.ext fun x ↦ ?_))
      change θ (algebraMap Λ _ (g x)) = algebraMap A A' (β x) ⊗ₜ[O] (1 : C)
      rw [θ.commutes]
      change γ (l (g x)) = _
      rw [hlg, hγ]
    rw [Category.assoc, h₁, reassoc_of% hjT, Category.assoc, Category.assoc, hu,
      ← morphismRestrict_ι_assoc]
  let resΛ := kummerSpec b n ∣_ UΛ
  have sq := (isPullback_morphismRestrict (kummerSpec b n) UΛ).paste_horiz
    (isPullback_morphismRestrict (Spec.map (CommRingCat.ofHom g)) U₀)
  let gW : W' ⟶ ((kummerSpec b n ⁻¹ᵁ UΛ : Scheme.Opens _) : Scheme.{u}) :=
    sq.lift ((pullback.fst _ _ ≫ res) ≫ u) (jT ≫ sθ) key.symm
  have hgW₁ : gW ≫ resΛ ≫ (Spec.map (CommRingCat.ofHom g) ∣_ U₀) =
      (pullback.fst _ _ ≫ res) ≫ u := sq.lift_fst _ _ _
  have hgW₂ : gW ≫ (kummerSpec b n ⁻¹ᵁ UΛ).ι = jT ≫ sθ := sq.lift_snd _ _ _
  -- the chain of base changes
  have h₁ : HasSections (pullback.snd E.hom (jT ≫ sθ)) :=
    (hasSections_pullback_snd_iff E.hom sθ jT).mp
      (hasSections_of_fEt_tensorProduct C (A' := A') ((FEt.pullback sθ).obj E) jT)
  rw [← hgW₂, ← hasSections_pullback_snd_iff] at h₁
  have h₂ : HasSections (pullback.snd ((FEt.pullback resΛ).obj VΛ).hom gW) :=
    hasSections_pullback_snd_of_iso eE gW h₁
  have h₃ : HasSections (pullback.snd VΛ.hom (gW ≫ resΛ)) :=
    (hasSections_pullback_snd_iff VΛ.hom resΛ gW).mp h₂
  have h₄ : HasSections (pullback.snd V₀.hom
      ((gW ≫ resΛ) ≫ (Spec.map (CommRingCat.ofHom g) ∣_ U₀))) :=
    (hasSections_pullback_snd_iff V₀.hom _ _).mp h₃
  rw [Category.assoc, hgW₁] at h₄
  have h₅ : HasSections (pullback.snd ((FEt.pullback u).obj V₀).hom (pullback.fst _ _ ≫ res)) :=
    (hasSections_pullback_snd_iff V₀.hom u _).mpr h₄
  exact hasSections_pullback_snd_of_iso eV.symm _ h₅

/-- **One branch, tame case.** Let `K` be a perfect field over `O` and `𝔭` the kernel of `O → K`. Take a
model of `V₁` over `R₀`, of finite type over `ℤ`, such that `V₀` is tamely ramified over suitable discrete
valuation rings `D` over `A ⊗_O K`, one for each `j` (see `modelIsTameOver_of_isTameAtLocalRing`). If the
Kummer coverings have connected geometric fibres over `Spec O`, some Kummer covering makes `V₁` trivial
over `O/𝔭`. -/
theorem exists_hasSections_quotientSpec_of_isTameAtLocalRing [Algebra.FiniteType ℤ R₀] [Finite κ]
    (ha : ∀ i, a i ∈ maximalIdeal A) {U₁ : (Spec (.of A)).Opens} (V₁ : FEt (U₁ : Scheme.{u}))
    (𝔭 : Ideal O) [𝔭.IsPrime] (K : Type u) [Field K] [PerfectField K] [Algebra O K]
    (hker : RingHom.ker (algebraMap O K) = 𝔭)
    (hβρ : ∀ x, β (algebraMap (MvPolynomial (I ⊕ κ) R₀) B₀ (MvPolynomial.C x)) =
      algebraMap O A (ρ x))
    (hβ : ∀ i, β (modelCoord (κ := κ) R₀ B₀ i) = a i) {U₀ : (Spec (.of B₀)).Opens}
    (hU₀ : U₀ = PrimeSpectrum.basicOpen (∏ i : I, modelCoord (κ := κ) R₀ B₀ i))
    (V₀ : FEt (U₀ : Scheme.{u})) (u : (U₁ : Scheme.{u}) ⟶ U₀)
    (hu : u ≫ U₀.ι = U₁.ι ≫ Spec.map (CommRingCat.ofHom β)) (eV : V₁ ≅ (FEt.pullback u).obj V₀)
    (hD : letI : Algebra B₀ Γ(V₀.left, ⊤) :=
        ((Scheme.ΓSpecIso (.of B₀)).inv ≫ (V₀.hom ≫ U₀.ι).appTop).hom.toAlgebra
      ∀ j : I, ∃ (D : Type u) (_ : CommRing D) (_ : IsDomain D) (_ : IsDiscreteValuationRing D)
        (τ : A ⊗[O] K →+* D) (d : MvPolynomial (I ⊕ κ) K →+* D),
        (∀ x, d (MvPolynomial.C x) = τ (1 ⊗ₜ x)) ∧
        (∀ v, d (MvPolynomial.X v) =
          τ (β (algebraMap (MvPolynomial (I ⊕ κ) R₀) B₀ (MvPolynomial.X v)) ⊗ₜ 1)) ∧
        @Algebra.WeaklyEtale _ D _ _ d.toAlgebra ∧ maximalIdeal D = Ideal.span {d (MvPolynomial.X (Sum.inl j))} ∧
        (maximalIdeal D).comap d = Ideal.span {MvPolynomial.X (Sum.inl j)} ∧
        IsTameAtLocalRing Γ(V₀.left, ⊤)
          ((τ.comp (algebraMap A (A ⊗[O] K))).comp β))
    (hgeo : ∀ n : I → ℕ, (∀ i, 0 < n i) → (∀ i, IsUnit (n i : A)) →
      GeometricallyConnected (kummerSpecToBase (O := O) a U₁ n) ∧
        UniversallySubmersive (kummerSpecToBase (O := O) a U₁ n)) :
    ∃ n : I → ℕ, (∀ i, 0 < n i) ∧ (∀ i, IsUnit (n i : A)) ∧
      HasSections (pullback.snd V₁.hom (pullback.fst (kummerSpecToBase a U₁ n)
        (quotientSpec (O := .of O) 𝔭) ≫ kummerSpec a n ∣_ U₁)) := by
  obtain ⟨R, C, hRfg, hRic, -, hφR, hRC, hCfin, hClocal⟩ :=
    exists_normal_and_finite ρ K ∅ (by simp)
  let r : R →+* C := (Subalgebra.inclusion hRC).toRingHom
  have hRnoeth : IsNoetherianRing R := by
    have : Algebra.FiniteType ℤ R := (Subalgebra.fg_iff_finiteType R).mp hRfg
    exact Algebra.FiniteType.isNoetherianRing ℤ R
  let ρR : R₀ →+* R := ((algebraMap O K).comp ρ).codRestrict R hφR
  have hρR (x : R₀) : r (ρR x) = algebraMap O C (ρ x) := Subtype.ext rfl
  have hr : Function.Injective (C.val.toRingHom.comp r) := fun x y hxy ↦ Subtype.ext hxy
  obtain ⟨n, hn0, hn, hsec⟩ := exists_hasSections_of_modelIsTameOver a ρ β ha V₁ hβρ hβ hU₀ V₀ u hu
    eV C R r ρR hρR (modelIsTameOver_of_isTameAtLocalRing β K C C.val R r hr ρR hU₀ V₀ hD)
  have hkerC : RingHom.ker (algebraMap O C) = 𝔭 := by
    rw [← hker]
    ext x
    rw [RingHom.mem_ker, RingHom.mem_ker]
    exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
  obtain ⟨h₁, h₂⟩ := hgeo n hn0 hn
  exact ⟨n, hn0, hn, hasSections_kummerSpec_quotientSpec a V₁ n h₁ h₂ 𝔭 C hkerC hsec⟩

end Branch

end SGA.SGA1.ExposeXIII
