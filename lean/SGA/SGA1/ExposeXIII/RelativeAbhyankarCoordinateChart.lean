/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.CoordinatesNeighbourhood
import SGA.SGA1.ExposeXIII.RelativeAbhyankarCoordinates

/-!
# SGA 1, Exposé XIII, 5.4: étale coordinate charts

Let `D = Σ div fᵢ` have strictly normal crossings relative to `S`, and let `x ∈ Supp D`. There are an
affine open `Spec R` of `S` and an affine open neighbourhood `Spec B` of `x`, étale over
`Spec R[tᵢ, u_k]` with `tᵢ ↦ fᵢ` for the `i` with `fᵢ(x) = 0` (`exists_etale_coordinates`). The base
is arbitrary. This spreads out the coordinates of the local ring
(`exists_formallyEtale_aeval_germ_of_isStrictNormalCrossings`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace Opposite

namespace SGA.SGA1.ExposeXIII

/-- A property stable under base change passes from `g ≫ j` to `g`, for a monomorphism `j`. -/
lemma of_comp_mono {P : MorphismProperty Scheme.{u}} [P.IsStableUnderBaseChange] {X Y Z : Scheme.{u}}
    (g : X ⟶ Y) (j : Y ⟶ Z) [Mono j] (h : P (g ≫ j)) : P g := by
  have sq : IsPullback (𝟙 X) g (g ≫ j) j :=
    ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ s.fst) (fun s ↦ Category.comp_id _)
      (fun s ↦ by
        rw [← cancel_mono j, Category.assoc]
        exact s.condition) fun s m h₁ _ ↦ (Category.comp_id m).symm.trans h₁⟩⟩
  exact MorphismProperty.of_isPullback sq h

/-- XIII 5.4, étale coordinates on a neighbourhood: near `x ∈ Supp D`, an affine open `Spec B` of `X`
is étale over `Spec R[tᵢ, u_k]`, `Spec R` an affine open of `S`, with `tᵢ ↦ fᵢ` for `fᵢ(x) = 0`. -/
theorem exists_etale_coordinates {X S : Scheme.{u}} (p : X ⟶ S) {ι : Type} [Finite ι]
    (f : ι → Γ(X, ⊤)) (hf : IsStrictNormalCrossings p f) (x : X)
    (hx : x ∈ ⋃ i, X.zeroLocus {f i}) :
    ∃ (R : CommRingCat.{u}) (bS : Spec R ⟶ S) (_ : IsOpenImmersion bS) (k : ℕ)
      (B : CommRingCat.{u}) (b : Spec B ⟶ X) (_ : IsOpenImmersion b)
      (θ : MvPolynomial ({i | x ∈ X.zeroLocus {f i}} ⊕ Fin k) R →+* B),
      θ.Etale ∧ x ∈ Set.range b ∧
      Spec.map (CommRingCat.ofHom (θ.comp MvPolynomial.C)) ≫ bS = b ≫ p ∧
      ∀ i : {i | x ∈ X.zeroLocus {f i}}, θ (MvPolynomial.X (Sum.inl i)) =
        (Scheme.ΓSpecIso B).hom (b.appTop (f i)) := by
  obtain ⟨d, -, ⟨V, hxV, hV⟩, -⟩ := hf x hx
  have hVsm : Smooth (V.ι ≫ p) := SmoothOfRelativeDimension.smooth d _
  let s : S := p x
  obtain ⟨US, hUS, hsU, -⟩ := exists_isAffineOpen_mem_and_subset (x := s) (U := ⊤) trivial
  obtain ⟨W, hW, hxW, hWle⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := V ⊓ p ⁻¹ᵁ US)
    ⟨hxV, hsU⟩
  have hWV : W ≤ V := fun z hz ↦ (hWle hz).1
  have hWU : W ≤ p ⁻¹ᵁ US := fun z hz ↦ (hWle hz).2
  let R := Γ(S, US)
  let B₀ := Γ(X, W)
  let φ : R ⟶ B₀ := p.appLE US W hWU
  have hφ : Spec.map φ ≫ hUS.fromSpec = hW.fromSpec ≫ p := hUS.SpecMap_appLE_fromSpec p hW hWU
  let _ : Algebra R B₀ := φ.hom.toAlgebra
  have hfp : Algebra.FinitePresentation R B₀ := by
    have h₁ : hW.fromSpec ≫ p = hW.isoSpec.inv ≫ X.homOfLE hWV ≫ V.ι ≫ p := by
      rw [← Category.assoc (X.homOfLE hWV), X.homOfLE_ι, ← Category.assoc, hW.isoSpec_inv_ι]
    have h₂ : LocallyOfFinitePresentation (Spec.map φ ≫ hUS.fromSpec) := by
      rw [hφ, h₁]
      infer_instance
    have h₃ : LocallyOfFinitePresentation (Spec.map φ) :=
      of_comp_mono (P := @LocallyOfFinitePresentation) _ _ h₂
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mp h₃
  -- the stalks
  let L := X.presheaf.stalk x
  let R' := S.presheaf.stalk s
  let xW : W := ⟨x, hxW⟩
  let sU : US := ⟨s, hsU⟩
  let _ : Algebra B₀ L := (X.presheaf.germ W x hxW).hom.toAlgebra
  let _ : Algebra R R' := (S.presheaf.germ US s hsU).hom.toAlgebra
  let q := (hW.primeIdealOf xW).asIdeal
  have hLq : IsLocalization.AtPrime L q := hW.isLocalization_stalk xW
  have hR' : IsLocalization (hUS.primeIdealOf sU).asIdeal.primeCompl R' :=
    hUS.isLocalization_stalk sU
  let _ : Algebra R' L := (p.stalkMap x).hom.toAlgebra
  let _ : Algebra R L := ((algebraMap B₀ L).comp (algebraMap R B₀)).toAlgebra
  have : IsScalarTower R B₀ L := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R R' L := by
    refine .of_algebraMap_eq fun r ↦ ?_
    have h₁ : S.presheaf.germ US s hsU ≫ p.stalkMap x = φ ≫ X.presheaf.germ W x hxW := by
      rw [Scheme.Hom.germ_stalkMap]
      simp only [φ, Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res]
    exact congr($(h₁.symm).hom r)
  let t (i : {i | x ∈ X.zeroLocus {f i}}) : B₀ := X.presheaf.map (homOfLE le_top).op (f i)
  have ht (i : {i | x ∈ X.zeroLocus {f i}}) :
      algebraMap B₀ L (t i) = X.presheaf.germ ⊤ x trivial (f i) :=
    X.presheaf.germ_res_apply (homOfLE le_top) x hxW (f i)
  obtain ⟨k, h, hFE⟩ := exists_formallyEtale_aeval_germ_of_isStrictNormalCrossings p f hf x hx
  have hFE' : (MvPolynomial.aeval (R := R')
      (Sum.elim (fun i ↦ algebraMap B₀ L (t i)) h)).toRingHom.FormallyEtale := by
    rw [show (fun i ↦ algebraMap B₀ L (t i)) =
      fun i : {i | x ∈ X.zeroLocus {f i}} ↦ X.presheaf.germ ⊤ x trivial (f i) from funext ht]
    exact hFE
  obtain ⟨B₂, _, _, θ, hθ, hopen, ⟨P, hP⟩, hθC, hθX⟩ :=
    Algebra.exists_etale_mvPolynomial_of_formallyEtale_atPrime q L
      (hUS.primeIdealOf sU).asIdeal.primeCompl R' t h hFE'
  let g : Spec (.of B₂) ⟶ Spec B₀ := Spec.map (CommRingCat.ofHom (algebraMap B₀ B₂))
  refine ⟨R, hUS.fromSpec, inferInstance, k, .of B₂, g ≫ hW.fromSpec, inferInstance, θ, hθ, ?_, ?_,
    fun i ↦ ?_⟩
  · let P' : Spec (.of B₂) := P
    refine ⟨P', ?_⟩
    have h₁ : g P' = hW.primeIdealOf xW := PrimeSpectrum.ext hP
    rw [Scheme.Hom.comp_apply, h₁]
    exact hW.fromSpec_primeIdealOf xW
  · have h₁ : θ.comp MvPolynomial.C = (algebraMap B₀ B₂).comp (algebraMap R B₀) :=
      RingHom.ext hθC
    rw [Category.assoc, ← hφ, h₁, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    rfl
  · rw [hθX]
    have h₁ : hW.fromSpec.appTop = X.presheaf.map (homOfLE le_top).op ≫
        (Scheme.ΓSpecIso B₀).inv := by
      refine (hW.fromSpec_app_of_le ⊤ le_top).trans ?_
      have h₂ : (Spec B₀).presheaf.map (homOfLE (le_top : (⊤ : (Spec B₀).Opens) ≤ ⊤)).op = 𝟙 _ :=
        (Spec B₀).presheaf.map_id _
      change _ ≫ _ ≫ (Spec B₀).presheaf.map (homOfLE (le_top : (⊤ : (Spec B₀).Opens) ≤ ⊤)).op = _
      rw [h₂, Category.comp_id]
    have h₃ : (g ≫ hW.fromSpec).appTop ≫ (Scheme.ΓSpecIso (.of B₂)).hom =
        X.presheaf.map (homOfLE le_top).op ≫ CommRingCat.ofHom (algebraMap B₀ B₂) := by
      rw [Scheme.Hom.comp_appTop, h₁, Category.assoc, Category.assoc,
        Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    exact (congr($(h₃).hom (f i))).symm

end SGA.SGA1.ExposeXIII
