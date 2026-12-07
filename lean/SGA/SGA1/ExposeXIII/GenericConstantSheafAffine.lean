/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Projective.ProjectiveSpaceSpec
import SGA.SGA1.ExposeXIII.GenericConstantSheaf

/-!
# SGA 1, Exposé XIII, 3.1 1): affine schemes

Let `A` be a noetherian domain, and `X ⟶ Y` a morphism of affine schemes of finite type over `A`. An affine scheme of finite type over `Y` is closed in an affine space over
`Y`, and this is open in a projective space. So finite constant sheaves on `X` are cohomologically proper in dimension `≤ 0` over a nonempty open subset of `Spec A`
(`isGenericallyConstLEZero_of_isAffine`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MvPolynomial

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

/-- Let `a : Spec R ⟶ X` be an open immersion, and `O` an open subset of `X`, which is in `Spec R` the set where a function is invertible. The same is true in the image of
`a`. -/
lemma exists_basicOpen_eq_of_isOpenImmersion {X : Scheme.{u}} {R : CommRingCat.{u}} (a : Spec R ⟶ X) [IsOpenImmersion a] {O : X.Opens} {f : R}
    (hO : a ⁻¹ᵁ O = PrimeSpectrum.basicOpen f) : ∃ h : Γ(X, a.opensRange), X.basicOpen h = a.opensRange ⊓ O := by
  let r : Γ(Spec R, ⊤) := (Scheme.ΓSpecIso R).inv.hom f
  have hr : (Spec R).basicOpen r = a ⁻¹ᵁ O := by
    rw [hO]
    exact (basicOpen_eq_of_affine f)
  have h₁ : a ''ᵁ ⊤ = a.opensRange := a.image_top_eq_opensRange
  rw [← h₁]
  refine ⟨(a.appIso ⊤).inv.hom r, ?_⟩
  have h₂ := Scheme.image_basicOpen a r
  refine h₂.symm.trans ?_
  rw [hr, a.image_preimage_eq_opensRange_inf, h₁]

/-- In the chart `D₊(xᵢ)` of the projective space, the open subset `D₊(xⱼ)` is the set where a function is invertible. -/
lemma exists_basicOpen_eq_projectiveSpace {σ : Type u} (S : Scheme.{u}) (i j : σ) :
    ∃ h : Γ(ℙ(σ; S), IndexedProjectiveSpace.basicOpen S i), ℙ(σ; S).basicOpen h = IndexedProjectiveSpace.basicOpen S i ⊓ IndexedProjectiveSpace.basicOpen S j := by
  let 𝒢 := IndexedProjectiveSpace.grading σ (ULift.{u} ℤ)
  let a := Proj.awayι 𝒢 (X i) (IndexedProjectiveSpace.X_mem_grading i) one_pos
  have ha : a.opensRange = Proj.basicOpen 𝒢 (X i) := Proj.opensRange_awayι _ _ _ _
  have key : ∃ h : Γ(AlgebraicGeometry.Proj 𝒢, Proj.basicOpen 𝒢 (X i)),
      (AlgebraicGeometry.Proj 𝒢).basicOpen h = Proj.basicOpen 𝒢 (X i) ⊓ Proj.basicOpen 𝒢 (X j) :=
    ha ▸ exists_basicOpen_eq_of_isOpenImmersion a (O := Proj.basicOpen 𝒢 (X j))
      (Proj.awayι_preimage_basicOpen 𝒢 (IndexedProjectiveSpace.X_mem_grading i) one_pos (IndexedProjectiveSpace.X_mem_grading j) one_pos)
  obtain ⟨h, hh⟩ := key
  refine ⟨((IndexedProjectiveSpace.toProj σ S).app _).hom h, ?_⟩
  refine (Scheme.preimage_basicOpen (IndexedProjectiveSpace.toProj σ S) h).symm.trans ?_
  rw [hh, Scheme.Hom.preimage_inf]
  rfl

/-- An affine scheme of finite type over an affine scheme `Y` is closed in an affine space over `Y`. -/
lemma exists_isClosedImmersion_affineSpace {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] (f : X ⟶ Y) [LocallyOfFiniteType f] :
    ∃ (m : ℕ) (i : X ⟶ 𝔸({j : ULift.{u} (Fin (m + 1)) // j ≠ ⟨0⟩}; Y)), IsClosedImmersion i ∧ i ≫ 𝔸({j : ULift.{u} (Fin (m + 1)) // j ≠ ⟨0⟩}; Y) ↘ Y = f := by
  let _ := f.appTop.hom.toAlgebra
  have hft : Algebra.FiniteType Γ(Y, ⊤) Γ(X, ⊤) := HasRingHomProperty.appTop (P := @LocallyOfFiniteType) f inferInstance
  obtain ⟨m, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 hft
  let τ := {j : ULift.{u} (Fin (m + 1)) // j ≠ ⟨0⟩}
  let e : Fin m → τ := fun k ↦ ⟨⟨k.succ⟩, fun h ↦ Fin.succ_ne_zero k (congrArg ULift.down h)⟩
  let e' : τ → Fin m := fun j ↦ j.1.down.pred fun h ↦ j.2 (ULift.ext _ _ h)
  have he' (k : Fin m) : e' (e k) = k := Fin.pred_succ k
  let ψ : MvPolynomial τ Γ(Y, ⊤) →ₐ[Γ(Y, ⊤)] Γ(X, ⊤) := φ.comp (rename e')
  have hψ : Function.Surjective ψ := by
    refine hφ.comp ?_
    intro p
    refine ⟨rename e p, ?_⟩
    change rename e' (rename e p) = p
    rw [rename_rename]
    have h₁ : e' ∘ e = id := funext he'
    rw [h₁, rename_id]
    rfl
  let i : X ⟶ 𝔸(τ; Y) := X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ (AffineSpace.isoOfIsAffine τ Y).inv
  refine ⟨m, i, ?_, ?_⟩
  · have h₁ : IsClosedImmersion (Spec.map (CommRingCat.ofHom ψ.toRingHom)) := IsClosedImmersion.spec_of_surjective _ hψ
    infer_instance
  · simp only [i, Category.assoc]
    rw [AffineSpace.isoOfIsAffine_inv_over, ← Spec.map_comp_assoc]
    have h₁ : CommRingCat.ofHom C ≫ CommRingCat.ofHom ψ.toRingHom = f.appTop := by
      refine CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_)
      exact ψ.commutes r
    rw [h₁, Scheme.isoSpec_inv_naturality, Iso.hom_inv_id_assoc]

/-- **XIII 3.1 1), affine schemes**: let `A` be a noetherian domain, and `f : X ⟶ Y` a morphism of affine schemes of finite type over `A`. Over a nonempty open subset of
`Spec A`, all finite constant sheaves on `X` are cohomologically proper for `f` in dimension `≤ 0`. -/
theorem isGenericallyConstLEZero_of_isAffine {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (qY : Y ⟶ Spec (.of A)) [LocallyOfFiniteType qY] (f : X ⟶ Y) [LocallyOfFiniteType f] : IsGenericallyConstLEZero qY f := by
  obtain ⟨m, i, hi, hif⟩ := exists_isClosedImmersion_affineSpace f
  let σ := ULift.{u} (Fin (m + 1))
  let i₀ : σ := ⟨0⟩
  let Z := ℙ(σ; Y)
  let U : Z.Opens := IndexedProjectiveSpace.basicOpen Y i₀
  let ψ := IndexedProjectiveSpace.basicOpenIsoAffineSpace Y i₀
  let x : X ⟶ U := i ≫ ψ.inv
  have hx : IsClosedImmersion x := inferInstance
  have hxf : (x ≫ U.ι) ≫ ℙ(σ; Y) ↘ Y = f := by
    have h₁ : ψ.inv ≫ U.ι ≫ ℙ(σ; Y) ↘ Y = 𝔸({j : σ // j ≠ i₀}; Y) ↘ Y := by
      rw [Iso.inv_comp_eq, IndexedProjectiveSpace.basicOpenIsoAffineSpace_hom_over]
    simp only [x, Category.assoc]
    rw [h₁]
    exact hif
  choose h hh using fun k : Fin (m + 1) ↦ exists_basicOpen_eq_projectiveSpace Y (⟨k⟩ : σ) i₀
  have key := isGenericallyConstLEZero_of_compactification qY (ℙ(σ; Y) ↘ Y) x (fun k : Fin (m + 1) ↦ IndexedProjectiveSpace.basicOpen Y (⟨k⟩ : σ)) (fun k ↦ ?_)
    (fun z ↦ ?_) h hh
  · rwa [hxf] at key
  · have h₁ : IsAffineHom ((IndexedProjectiveSpace.basicOpen Y (⟨k⟩ : σ)).ι ≫ ℙ(σ; Y) ↘ Y) := inferInstance
    exact isAffine_of_isAffineHom ((IndexedProjectiveSpace.basicOpen Y (⟨k⟩ : σ)).ι ≫ ℙ(σ; Y) ↘ Y)
  · obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 ((IndexedProjectiveSpace.iSup_basicOpen (σ := σ) Y).ge (Set.mem_univ z))
    exact ⟨k.down, hk⟩

end SGA.SGA1.ExposeXIII
