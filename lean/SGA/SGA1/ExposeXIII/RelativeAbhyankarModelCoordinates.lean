/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.RelativeAbhyankarAnyBase
import SGA.SGA1.ExposeXIII.RelativeAbhyankarFibrePoint
import StacksFrontier.AlgebraicGeometry.Morphisms.WeaklyEtale.Characterization

/-!
# SGA 1, Exposé XIII, 5.5: models with étale coordinates

`exists_model_with_coordinates`: in the situation of XIII 5.5, over any base `S`, the covering `V₁` has a
model over a finite type `ℤ`-algebra whose coordinates `tᵢ ↦ fᵢ`, `u_k ↦ h_k` are étale coordinates of
`A = 𝒪^{sh}_{X,x̄}` over `O = 𝒪^{sh}_{S,s̄}`: `A` is weakly étale over `O[tᵢ, u_k]`.
(`exists_hasModel_fg` says nothing about the `h_k`.)

The `h_k` can be chosen to be units of `A`: replace `h_k` by `h_k + 1` if necessary. Then all the
coordinates can be treated like the `tᵢ`, and `exists_hasModel_fg`'s proof keeps track of them.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace
open scoped TensorProduct

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV SGA.SGA1.ExposeIX

section Algebra

/-- `R[x_σ] → O[x_σ]` is weakly étale if `R → O` is. -/
lemma weaklyEtale_mvPolynomial_map (σ : Type) {R O : Type u} [CommRing R] [CommRing O] (ρ : R →+* O)
    (hρ : @Algebra.WeaklyEtale R O _ _ ρ.toAlgebra) :
    @Algebra.WeaklyEtale (MvPolynomial σ R) (MvPolynomial σ O) _ _ (MvPolynomial.map ρ).toAlgebra := by
  let _ : Algebra R O := ρ.toAlgebra
  have h : Algebra.WeaklyEtale R O := hρ
  let P := MvPolynomial σ R
  let N := P ⊗[R] O
  let _ : Algebra P (MvPolynomial σ O) := (MvPolynomial.map ρ).toAlgebra
  let e : N ≃+* MvPolynomial σ O :=
    (Algebra.TensorProduct.comm R P O).toRingEquiv.trans
      (MvPolynomial.algebraTensorAlgEquiv R O).toRingEquiv
  have he (p : P) : e (algebraMap P N p) = algebraMap P (MvPolynomial σ O) p := by
    change MvPolynomial.algebraTensorAlgEquiv R O ((1 : O) ⊗ₜ p) = MvPolynomial.map ρ p
    rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
    rfl
  let _ : Algebra N (MvPolynomial σ O) := e.toRingHom.toAlgebra
  have t : IsScalarTower P N (MvPolynomial σ O) := .of_algebraMap_eq fun p ↦ (he p).symm
  have h₁ : Algebra.Etale N (MvPolynomial σ O) := Algebra.Etale.of_equiv (A := N)
    (AlgEquiv.ofRingEquiv (f := e) fun _ ↦ rfl)
  have h₂ : Algebra.WeaklyEtale P N := inferInstance
  exact Algebra.WeaklyEtale.trans P N (MvPolynomial σ O)

/-- Let `A` be weakly étale over `R[x_σ]`, and `R → O → A` with `R → O` weakly étale. Then `A` is weakly
étale over `O[x_σ]`. -/
lemma weaklyEtale_coordinateHom {σ : Type} {R O A : Type u} [CommRing R] [CommRing O] [CommRing A]
    [Algebra O A] (ρ : R →+* O) (hρ : @Algebra.WeaklyEtale R O _ _ ρ.toAlgebra) (x : σ → A)
    (h : @Algebra.WeaklyEtale _ A _ _ (MvPolynomial.eval₂Hom ((algebraMap O A).comp ρ) x).toAlgebra) :
    @Algebra.WeaklyEtale _ A _ _ (coordinateHom (O := O) x).toAlgebra := by
  let _ : Algebra (MvPolynomial σ R) (MvPolynomial σ O) := (MvPolynomial.map ρ).toAlgebra
  let _ : Algebra (MvPolynomial σ O) A := (coordinateHom (O := O) x).toAlgebra
  let _ : Algebra (MvPolynomial σ R) A :=
    (MvPolynomial.eval₂Hom ((algebraMap O A).comp ρ) x).toAlgebra
  have t : IsScalarTower (MvPolynomial σ R) (MvPolynomial σ O) A := by
    refine .of_algebraMap_eq fun p ↦ ?_
    change MvPolynomial.eval₂Hom _ x p = MvPolynomial.eval₂Hom _ x (MvPolynomial.map ρ p)
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map]
  exact weaklyEtale_of_comp (MvPolynomial σ R) (MvPolynomial σ O) A
    (weaklyEtale_mvPolynomial_map σ ρ hρ) h

/-- The automorphism `x_v ↦ x_v + c_v` of `R[x_σ]`. -/
noncomputable def translateEquiv {σ : Type} {R : Type u} [CommRing R] (c : σ → R) :
    MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R :=
  AlgEquiv.ofAlgHom (MvPolynomial.aeval fun v ↦ MvPolynomial.X v + MvPolynomial.C (c v))
    (MvPolynomial.aeval fun v ↦ MvPolynomial.X v - MvPolynomial.C (c v))
    (MvPolynomial.algHom_ext fun v ↦ by
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        AlgHom.id_apply, MvPolynomial.algebraMap_eq, add_sub_cancel_right])
    (MvPolynomial.algHom_ext fun v ↦ by
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        AlgHom.id_apply, MvPolynomial.algebraMap_eq, sub_add_cancel])

end Algebra

section Convert

variable {A : Type u} [CommRing A] {I κ : Type} [Fintype I] [Fintype κ]

/-- A model for which all the coordinates are treated like the `tᵢ` gives a model, when the `h_k` are
units of `A`. -/
theorem exists_model_of_hasModel_sum {R : Type u} [CommRing R] {ρ : R →+* A} {a : I → A} {h : κ → A}
    (hh : ∀ v, IsUnit (h v)) {U₁ : (Spec (.of A)).Opens} {V₁ : FEt (U₁ : Scheme.{u})} {s : Finset A}
    (H : HasModel (Fin 0) R ρ (Sum.elim a h) V₁ s) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra (MvPolynomial (I ⊕ κ) R) B)
      (_ : Algebra.Etale (MvPolynomial (I ⊕ κ) R) B) (β : B →+* A) (U₀ : (Spec (.of B)).Opens)
      (_ : U₀ = PrimeSpectrum.basicOpen (∏ i : I, modelCoord (κ := κ) R B i))
      (V₀ : FEt (U₀ : Scheme.{u})) (w : (U₁ : Scheme.{u}) ⟶ U₀),
      (∀ x, β (algebraMap (MvPolynomial (I ⊕ κ) R) B (MvPolynomial.C x)) = ρ x) ∧
      (∀ v, β (algebraMap (MvPolynomial (I ⊕ κ) R) B (MvPolynomial.X v)) = Sum.elim a h v) ∧
      w ≫ U₀.ι = U₁.ι ≫ Spec.map (CommRingCat.ofHom β) ∧ Nonempty (V₁ ≅ (FEt.pullback w).obj V₀) := by
  obtain ⟨B, _, _, _, β, U, hU, V, w, hC, hX, -, hw, ⟨eV⟩⟩ := H.exists_ring
  let P := MvPolynomial (I ⊕ κ) R
  let P₀ := MvPolynomial ((I ⊕ κ) ⊕ Fin 0) R
  let e : P ≃ₐ[R] P₀ := MvPolynomial.renameEquiv R (Equiv.sumEmpty (I ⊕ κ) (Fin 0)).symm
  have heX (v : I ⊕ κ) : e (MvPolynomial.X v) = MvPolynomial.X (Sum.inl v) :=
    MvPolynomial.rename_X _ _
  have heC (x : R) : e (MvPolynomial.C x) = MvPolynomial.C x := MvPolynomial.rename_C _ _
  let _ : Algebra P P₀ := e.toRingEquiv.toRingHom.toAlgebra
  have hPP₀ : Algebra.Etale P P₀ := by
    let e' : P ≃ₐ[P] P₀ := AlgEquiv.ofRingEquiv (f := e.toRingEquiv) fun _ ↦ rfl
    exact Algebra.Etale.of_equiv e'
  let _ : Algebra P B := ((algebraMap P₀ B).comp (algebraMap P P₀)).toAlgebra
  have t₁ : IsScalarTower P P₀ B := .of_algebraMap_eq fun _ ↦ rfl
  have hPB : Algebra.Etale P B := .comp P P₀ B
  have hBX (v : I ⊕ κ) : algebraMap P B (MvPolynomial.X v) = modelCoord (κ := Fin 0) R B v :=
    congrArg (algebraMap P₀ B) (heX v)
  -- invert the coordinates `u_k`
  let s₀ : B := ∏ v : κ, algebraMap P B (MvPolynomial.X (Sum.inr v))
  let B' := Localization.Away s₀
  have hBB' : Algebra.Etale B B' := .of_isLocalizationAway s₀
  have hPB' : Algebra.Etale P B' := .comp P B B'
  have hs₀ : IsUnit (β s₀) := by
    rw [map_prod]
    refine IsUnit.prod_iff.mpr fun v _ ↦ ?_
    rw [hBX, hX]
    exact hh v
  let β' : B' →+* A := IsLocalization.Away.lift s₀ hs₀
  have hβ' (y : B) : β' (algebraMap B B' y) = β y := IsLocalization.Away.lift_eq s₀ hs₀ y
  let ε : Spec (.of B') ⟶ Spec (.of B) := Spec.map (CommRingCat.ofHom (algebraMap B B'))
  have hε : Spec.map (CommRingCat.ofHom β') ≫ ε = Spec.map (CommRingCat.ofHom β) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun z ↦ Spec.map (CommRingCat.ofHom z)) (RingHom.ext hβ')
  obtain ⟨w', hw', ⟨e'⟩⟩ := exists_refine V w hw ε (Spec.map (CommRingCat.ofHom β')) hε
  refine ⟨B', inferInstance, inferInstance, hPB', β', ε ⁻¹ᵁ U, ?_, (FEt.pullback (ε ∣_ U)).obj V, w',
    fun x ↦ ?_, fun v ↦ ?_, hw', ⟨eV ≪≫ e'⟩⟩
  · have h₁ : ε ⁻¹ᵁ U = PrimeSpectrum.basicOpen
        (algebraMap B B' (∏ v : I ⊕ κ, modelCoord (κ := Fin 0) R B v)) := by
      rw [hU]
      rfl
    have h₂ : algebraMap B B' (∏ v : I ⊕ κ, modelCoord (κ := Fin 0) R B v) =
        (∏ i : I, modelCoord (κ := κ) R B' i) * algebraMap B B' s₀ := by
      rw [Fintype.prod_sum_type, map_mul, map_prod, map_prod, map_prod]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← hBX, ← IsScalarTower.algebraMap_apply P B B']
      · refine Finset.prod_congr rfl fun v _ ↦ ?_
        rw [← hBX]
    have h₃ : PrimeSpectrum.basicOpen (algebraMap B B' s₀) = ⊤ := by
      refine TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun z hz ↦ ?_)
      exact z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hz
        (IsLocalization.Away.algebraMap_isUnit s₀))
    rw [h₁, h₂, PrimeSpectrum.basicOpen_mul, h₃, inf_top_eq]
  · rw [IsScalarTower.algebraMap_apply P B B', hβ', ← hC]
    exact congrArg (fun z ↦ β (algebraMap P₀ B z)) (heC x)
  · rw [IsScalarTower.algebraMap_apply P B B', hβ', hBX, hX]

end Convert

section Exists

variable {X S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]

set_option backward.isDefEq.respectTransparency false in
/-- **Every covering has a model over an affine open of `S`, with étale coordinates.** The `h_k` are
units of `A = 𝒪^{sh}_{X,x̄}`, and `A` is weakly étale over `𝒪^{sh}_{S,s̄}[tᵢ, u_k]`. -/
theorem exists_hasModel_with_coordinates (p : X ⟶ S) {ι : Type} [Finite ι] (f : ι → Γ(X, ⊤))
    (hf : IsStrictNormalCrossings p f) (ξ : Spec (.of Ω) ⟶ X)
    (hξ : ξ.imagePoint ∈ ⋃ i, X.zeroLocus {f i})
    [Fintype {i | ξ.imagePoint ∈ X.zeroLocus {f i}}]
    (V₁ : FEt (complementOpens ξ f : Scheme.{u})) :
    ∃ (R : CommRingCat.{u}) (ρ : R →+* (ξ ≫ p).strictLocalization) (k : ℕ)
      (h : Fin k → ξ.strictLocalization), (∀ v, IsUnit (h v)) ∧
      @Algebra.WeaklyEtale _ ξ.strictLocalization _ _
        (@coordinateHom _ (ξ ≫ p).strictLocalization ξ.strictLocalization _ _
          (strictLocalizationAlgebra p ξ)
          (Sum.elim (fun i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} ↦ toStrictLocalizationTop ξ (f i))
            h)).toAlgebra ∧
      HasModel (Fin 0) R ((strictLocalizationHom p ξ).hom.comp ρ)
        (Sum.elim (fun i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} ↦ toStrictLocalizationTop ξ (f i)) h)
        V₁ ∅ := by
  classical
  let A := ξ.strictLocalization
  let I := {i | ξ.imagePoint ∈ X.zeroLocus {f i}}
  let a (i : I) : A := toStrictLocalizationTop ξ (f i)
  obtain ⟨R, bS, _, k, B, b, _, θ, hθ, hxb, hθp, hθX⟩ :=
    exists_etale_coordinates p f hf ξ.imagePoint hξ
  -- the geometric point of `Spec B`
  have hrange : Set.range ξ ⊆ Set.range b := by
    rintro _ ⟨y, rfl⟩
    rw [ξ.apply_eq_imagePoint y]
    exact hxb
  let ζ : Spec (.of Ω) ⟶ Spec B := IsOpenImmersion.lift b ξ hrange
  have hζ : ζ ≫ b = ξ := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨j, hj⟩ := exists_iso_strictLocalization b ξ ζ hζ
  let mW : Spec A ⟶ Spec B := j.hom ≫ ζ.fromSpecStrictLocalization
  have hmW : mW ≫ b = ξ.fromSpecStrictLocalization := by rw [Category.assoc, hj]
  let μ : B ⟶ A := Spec.preimage mW
  have hμ : Spec.map μ = mW := Spec.map_preimage _
  have hμa (i : I) : μ.hom (θ (MvPolynomial.X (Sum.inl i))) = a i := by
    rw [hθX]
    have h₁ : b.appTop ≫ (Scheme.ΓSpecIso B).hom ≫ μ =
        ξ.fromSpecStrictLocalization.appTop ≫ (Scheme.ΓSpecIso A).hom := by
      rw [← Scheme.ΓSpecIso_naturality, hμ, ← Category.assoc, ← Scheme.Hom.comp_appTop, hmW]
    exact congr($(h₁).hom (f i))
  -- `R → 𝒪^{sh}_{S,s̄}`
  obtain ⟨ρ, hρ⟩ : ∃ ρ : R ⟶ (ξ ≫ p).strictLocalization,
      Spec.map ρ ≫ bS = (ξ ≫ p).fromSpecStrictLocalization := by
    have hs : (ξ ≫ p).imagePoint ∈ bS.opensRange := by
      obtain ⟨y, hy⟩ := hxb
      rw [Scheme.Hom.imagePoint_comp, ← hy, ← Scheme.Hom.comp_apply, ← hθp, Scheme.Hom.comp_apply]
      exact ⟨_, rfl⟩
    have hr : Set.range (ξ ≫ p).fromSpecStrictLocalization ⊆ Set.range bS := by
      rintro _ ⟨y, rfl⟩
      exact fromSpecStrictLocalization_mem_opens (ξ ≫ p) hs y
    exact ⟨Spec.preimage (IsOpenImmersion.lift bS _ hr), by
      rw [Spec.map_preimage, IsOpenImmersion.lift_fac]⟩
  have hρα : ρ ≫ strictLocalizationHom p ξ =
      CommRingCat.ofHom (θ.comp MvPolynomial.C) ≫ μ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, specMap_strictLocalizationHom, hμ, ← cancel_mono bS,
      Category.assoc, Category.assoc, hρ, Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization,
      hθp, reassoc_of% hmW]
  -- the shifted coordinates
  let h₀ (v : Fin k) : A := μ.hom (θ (MvPolynomial.X (Sum.inr v)))
  let c (v : Fin k) : R := if IsUnit (h₀ v) then 0 else 1
  let h (v : Fin k) : A := h₀ v + (strictLocalizationHom p ξ).hom (ρ.hom (c v))
  have hh (v : Fin k) : IsUnit (h v) := by
    by_cases hv : IsUnit (h₀ v)
    · have : c v = 0 := ite_eq_left hv
      simp only [h, this, map_zero, add_zero]
      exact hv
    · have : c v = 1 := ite_eq_right hv
      simp only [h, this, map_one]
      by_contra hcon
      have h₁ : h₀ v ∈ maximalIdeal A := hv
      have h₂ : h₀ v + 1 ∈ maximalIdeal A := hcon
      have h₃ : (1 : A) ∈ maximalIdeal A := by simpa using sub_mem h₂ h₁
      exact (Ideal.ne_top_iff_one _).mp (maximalIdeal.isMaximal A).ne_top h₃
  let e : MvPolynomial ((I ⊕ Fin k) ⊕ Fin 0) R ≃ₐ[R] MvPolynomial (I ⊕ Fin k) R :=
    (MvPolynomial.renameEquiv R (Equiv.sumEmpty (I ⊕ Fin k) (Fin 0))).trans
      (translateEquiv (Sum.elim (fun _ ↦ 0) c))
  have heX (v : I ⊕ Fin k) : e (MvPolynomial.X (Sum.inl v)) = MvPolynomial.X v +
      MvPolynomial.C (Sum.elim (fun _ ↦ 0) c v) := by
    have h₁ : MvPolynomial.renameEquiv R (Equiv.sumEmpty (I ⊕ Fin k) (Fin 0))
        (MvPolynomial.X (Sum.inl v)) = MvPolynomial.X v := MvPolynomial.rename_X _ _
    change translateEquiv _ (MvPolynomial.renameEquiv R _ _) = _
    rw [h₁]
    exact MvPolynomial.aeval_X _ _
  let qW : Spec B ⟶ Spec (.of (MvPolynomial ((I ⊕ Fin k) ⊕ Fin 0) R)) :=
    Spec.map (CommRingCat.ofHom θ) ≫ Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom)
  have hqθ : Etale (Spec.map (CommRingCat.ofHom θ)) := HasRingHomProperty.Spec_iff.mpr hθ
  have hisoe : IsIso (Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom)) := by
    have : IsIso (CommRingCat.ofHom e.toRingEquiv.toRingHom) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr e.bijective
    infer_instance
  have hqW : Etale qW := inferInstance
  let φ : R →+* A := (strictLocalizationHom p ξ).hom.comp ρ.hom
  have hC (x : R) : μ.hom (θ (MvPolynomial.C x)) = φ x := congr($(hρα).hom x).symm
  let x' : I ⊕ Fin k → A := Sum.elim a h
  have hμe (v : I ⊕ Fin k) : μ.hom (θ (e (MvPolynomial.X (Sum.inl v)))) = x' v := by
    rw [heX, map_add, map_add, hC]
    rcases v with i | v
    · change μ.hom (θ (MvPolynomial.X (Sum.inl i))) + φ 0 = a i
      rw [map_zero, add_zero, hμa]
    · rfl
  have hμeC (x : R) : μ.hom (θ (e (MvPolynomial.C x))) = φ x := by
    have : e (MvPolynomial.C x) = MvPolynomial.C x := e.commutes x
    rw [this, hC]
  have hcoord : mW ≫ qW = coordSpec R φ x' (fun v : Fin 0 ↦ v.elim0) := by
    have hring : (μ.hom.comp θ).comp e.toRingEquiv.toRingHom =
        MvPolynomial.eval₂Hom φ (Sum.elim x' fun v : Fin 0 ↦ v.elim0) := by
      refine MvPolynomial.ringHom_ext (fun x ↦ ?_) (fun v ↦ ?_)
      · rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
        exact hμeC x
      · rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
        rcases v with v | v
        · exact hμe v
        · exact v.elim0
    rw [← hμ]
    change Spec.map μ ≫ Spec.map (CommRingCat.ofHom θ) ≫
      Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) = _
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext hring)
  have hU : complementOpens ξ f = PrimeSpectrum.basicOpen (∏ v, x' v) := by
    have h₁ : ∏ v, x' v = (∏ i, a i) * ∏ v, h v := Fintype.prod_sum_type _
    have h₂ : IsUnit (∏ v, h v) := IsUnit.prod_iff.mpr fun v _ ↦ hh v
    have h₃ : PrimeSpectrum.basicOpen (∏ v, h v) = ⊤ := by
      refine TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun z hz ↦ ?_)
      exact z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hz h₂)
    rw [h₁, PrimeSpectrum.basicOpen_mul, h₃, inf_top_eq]
    exact fromSpecStrictLocalization_preimage_iInf_basicOpen ξ f
  refine ⟨R, ρ.hom, k, h, hh, ?_, hasModel_of_chart ζ qW j V₁ hU hcoord ∅⟩
  -- weakly étale coordinates
  have hwB : WeaklyEtale (Spec.map μ) := by
    rw [hμ]
    infer_instance
  have hwR : @Algebra.WeaklyEtale R (ξ ≫ p).strictLocalization _ _ ρ.hom.toAlgebra := by
    have h₁ : WeaklyEtale (Spec.map ρ ≫ bS) := by
      rw [hρ]
      infer_instance
    exact (weaklyEtale_specMap_iff ρ).mp (WeaklyEtale.of_comp _ bS)
  let τ : MvPolynomial (I ⊕ Fin k) R ≃ₐ[R] MvPolynomial (I ⊕ Fin k) R :=
    translateEquiv (Sum.elim (fun _ ↦ 0) c)
  have hisoτ : IsIso (Spec.map (CommRingCat.ofHom τ.toRingEquiv.toRingHom)) := by
    have : IsIso (CommRingCat.ofHom τ.toRingEquiv.toRingHom) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr τ.bijective
    infer_instance
  have hτ : (μ.hom.comp θ).comp τ.toRingEquiv.toRingHom = MvPolynomial.eval₂Hom φ x' := by
    refine MvPolynomial.ringHom_ext (fun x ↦ ?_) (fun v ↦ ?_)
    · rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
      have : τ (MvPolynomial.C x) = MvPolynomial.C x := τ.commutes x
      exact (congrArg (fun z ↦ μ.hom (θ z)) this).trans (hC x)
    · rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, ← hμe, heX]
      exact congrArg (fun z ↦ μ.hom (θ z)) (MvPolynomial.aeval_X _ _)
  have hwτ : WeaklyEtale (Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom φ x'))) := by
    rw [← hτ]
    have h₁ : CommRingCat.ofHom ((μ.hom.comp θ).comp τ.toRingEquiv.toRingHom) =
        CommRingCat.ofHom τ.toRingEquiv.toRingHom ≫ CommRingCat.ofHom θ ≫ μ := rfl
    rw [h₁, Spec.map_comp, Spec.map_comp]
    infer_instance
  exact @weaklyEtale_coordinateHom (I ⊕ Fin k) R (ξ ≫ p).strictLocalization A _ _ _
    (strictLocalizationAlgebra p ξ) ρ.hom hwR x' ((weaklyEtale_specMap_iff _).mp hwτ)

/-- **Every covering has a model over a finite type `ℤ`-algebra, with étale coordinates.** -/
theorem exists_model_with_coordinates (p : X ⟶ S) {ι : Type} [Finite ι] (f : ι → Γ(X, ⊤))
    (hf : IsStrictNormalCrossings p f) (ξ : Spec (.of Ω) ⟶ X)
    (hξ : ξ.imagePoint ∈ ⋃ i, X.zeroLocus {f i})
    [Fintype {i | ξ.imagePoint ∈ X.zeroLocus {f i}}]
    (V₁ : FEt (complementOpens ξ f : Scheme.{u})) :
    ∃ (R₀ : Type u) (_ : CommRing R₀) (_ : Algebra.FiniteType ℤ R₀)
      (ρ : R₀ →+* (ξ ≫ p).strictLocalization) (k : ℕ) (h : Fin k → ξ.strictLocalization)
      (B : Type u) (_ : CommRing B)
      (_ : Algebra (MvPolynomial ({i | ξ.imagePoint ∈ X.zeroLocus {f i}} ⊕ Fin k) R₀) B)
      (_ : Algebra.Etale (MvPolynomial ({i | ξ.imagePoint ∈ X.zeroLocus {f i}} ⊕ Fin k) R₀) B)
      (β : B →+* ξ.strictLocalization) (U₀ : (Spec (.of B)).Opens)
      (_ : U₀ = PrimeSpectrum.basicOpen (∏ i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}},
        modelCoord (κ := Fin k) R₀ B i))
      (V₀ : FEt (U₀ : Scheme.{u})) (w : (complementOpens ξ f : Scheme.{u}) ⟶ U₀),
      @Algebra.WeaklyEtale _ ξ.strictLocalization _ _
        (@coordinateHom _ (ξ ≫ p).strictLocalization ξ.strictLocalization _ _
          (strictLocalizationAlgebra p ξ)
          (Sum.elim (fun i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} ↦ toStrictLocalizationTop ξ (f i))
            h)).toAlgebra ∧
      (∀ x, β (algebraMap (MvPolynomial ({i | ξ.imagePoint ∈ X.zeroLocus {f i}} ⊕ Fin k) R₀) B
        (MvPolynomial.C x)) = strictLocalizationHom p ξ (ρ x)) ∧
      (∀ v, β (algebraMap (MvPolynomial ({i | ξ.imagePoint ∈ X.zeroLocus {f i}} ⊕ Fin k) R₀) B
        (MvPolynomial.X v)) = Sum.elim (fun i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} ↦
          toStrictLocalizationTop ξ (f i)) h v) ∧
      w ≫ U₀.ι = (complementOpens ξ f).ι ≫ Spec.map (CommRingCat.ofHom β) ∧
      Nonempty (V₁ ≅ (FEt.pullback w).obj V₀) := by
  obtain ⟨R, ρ, k, h, hh, hA, H⟩ := exists_hasModel_with_coordinates p f hf ξ hξ V₁
  obtain ⟨R₀, hfg, H₀⟩ := H.exists_fg
  obtain ⟨B, _, _, _, β, U₀, hU₀, V₀, w, hC, hX, hw, eV⟩ := exists_model_of_hasModel_sum hh H₀
  exact ⟨R₀, inferInstance, (Subalgebra.fg_iff_finiteType _).mp hfg, ρ.comp R₀.val.toRingHom, k, h, B,
    inferInstance, inferInstance, inferInstance, β, U₀, hU₀, V₀, w, hA, hC, hX, hw, eV⟩

end Exists

end SGA.SGA1.ExposeXIII
