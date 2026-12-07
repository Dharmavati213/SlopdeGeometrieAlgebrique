/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.BoundaryModelSubalgebra
import SGA.SGA1.ExposeXIII.ConstantSheafProper
import SGA.SGA1.ExposeXIII.ExtendsClopensModel

/-!
# Charts of a compactification

* `extendsClopens_of_isBoundaryModel_baseChange`: the theorem `extendsClopens_of_isBoundaryModel`, where the charts are given over `B`, and the boundary models over a ring
  `B'` over `B`.
* `exists_ringEquiv_of_isPullback`: the functions on an affine open subset, after a change of the base from `B` to `K`.
* `IsNormalOver.isColonAlong`: a function `h` on an affine open subset such that the other functions are integrally closed in the localization at `h`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section BaseChange

variable {B B' : Type u} [CommRing B] [CommRing B'] [Algebra B B'] {P : Scheme.{u}} (p : P ⟶ Spec (.of B))

/-- A chart of `P`, after a change of the base from `B` to `B'`. -/
lemma exists_chart_baseChange {A : Type u} [CommRing A] [Algebra B A] (a : Spec (.of A) ⟶ P) (ha : a ≫ p = Spec.map (CommRingCat.ofHom (algebraMap B A))) :
    ∃ a' : Spec (.of (B' ⊗[B] A)) ⟶ pullback p (Spec.map (CommRingCat.ofHom (algebraMap B B'))),
      a' ≫ pullback.snd _ _ = Spec.map (CommRingCat.ofHom (algebraMap B' (B' ⊗[B] A))) ∧
      IsPullback (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : A →ₐ[B] B' ⊗[B] A).toRingHom)) a' a (pullback.fst _ _) := by
  have hQ := isPullback_specMap_tensorProduct (B := B) B' A
  rw [← ha] at hQ
  let β := Spec.map (CommRingCat.ofHom (algebraMap B B'))
  let r := Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : A →ₐ[B] B' ⊗[B] A).toRingHom)
  let s := Spec.map (CommRingCat.ofHom (algebraMap B' (B' ⊗[B] A)))
  let a' : Spec (.of (B' ⊗[B] A)) ⟶ pullback p β := pullback.lift (r ≫ a) s (by rw [Category.assoc]; exact hQ.w)
  have ha₁ : a' ≫ pullback.fst p β = r ≫ a := pullback.lift_fst _ _ _
  have ha₂ : a' ≫ pullback.snd p β = s := pullback.lift_snd _ _ _
  refine ⟨a', ha₂, IsPullback.of_bot (v₂₁ := pullback.snd p β) (v₂₂ := p) (h₃₁ := β) ?_ ha₁.symm (IsPullback.of_hasPullback p β)⟩
  rw [ha₂]
  exact hQ

/-- Let `P` be a scheme over `Spec B`, covered by affine schemes `Spec Aᵢ`, and `O` an open subset of `P`, which is in `Spec Aᵢ` the set where `hᵢ` is invertible. If there
are boundary models for the `hᵢ` over the part of `Spec B'` where `b` is invertible, the open and closed subsets extend along `O ×_S S' ⟶ P ×_S S'`, for every `S'` over
this part. -/
theorem extendsClopens_of_isBoundaryModel_baseChange {b : B'} {O : Set P} {κ : Type*} (A : κ → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra B (A i)]
    (a : ∀ i, Spec (.of (A i)) ⟶ P) [∀ i, IsOpenImmersion (a i)] (ha : ∀ i, a i ≫ p = Spec.map (CommRingCat.ofHom (algebraMap B (A i))))
    (hcov : ∀ y : P, ∃ i, y ∈ Set.range (a i)) {ι : κ → Type*} [∀ i, Finite (ι i)] {h : ∀ i, A i} {x : ∀ i, ι i → B' ⊗[B] A i}
    (H : ∀ i, IsBoundaryModel B' b ((1 : B') ⊗ₜ[B] h i) (x i)) (hO : ∀ i, a i ⁻¹' O = (PrimeSpectrum.basicOpen (h i) : Set (PrimeSpectrum (A i))))
    {S' P' U' : Scheme.{u}} {t : S' ⟶ Spec (.of B')} {p' : P' ⟶ S'} {g : P' ⟶ P} (hP : IsPullback g p' p (t ≫ Spec.map (CommRingCat.ofHom (algebraMap B B'))))
    (ht : Set.range t ⊆ (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum B'))) (j' : U' ⟶ P') [IsOpenImmersion j'] (hj' : Set.range j' = g ⁻¹' O) :
    ExtendsClopens j' := by
  let β := Spec.map (CommRingCat.ofHom (algebraMap B B'))
  let q₁ := pullback.fst p β
  let q₂ : pullback p β ⟶ Spec (.of B') := pullback.snd p β
  choose a' ha'₁ ha'₂ using fun i ↦ exists_chart_baseChange (B' := B') p (a i) (ha i)
  have ha'o (i) : IsOpenImmersion (a' i) := MorphismProperty.of_isPullback (ha'₂ i) inferInstance
  have hcov' (y : ↥(pullback p β)) : ∃ i, y ∈ Set.range (a' i) := by
    obtain ⟨i, z, hz⟩ := hcov (q₁ y)
    obtain ⟨w, -, hw⟩ := exists_point_of_isPullback (ha'₂ i) z y hz
    exact ⟨i, w, hw⟩
  have hO' (i) : a' i ⁻¹' (q₁ ⁻¹' O) = (PrimeSpectrum.basicOpen ((1 : B') ⊗ₜ[B] h i) : Set (PrimeSpectrum (B' ⊗[B] A i))) := by
    have h₁ : a' i ⁻¹' (q₁ ⁻¹' O) =
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : A i →ₐ[B] B' ⊗[B] A i).toRingHom) ⁻¹' (a i ⁻¹' O) := by
      ext y
      have h₂ := congr($((ha'₂ i).w) y)
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h₂
      change q₁ (a' i y) ∈ O ↔ a i _ ∈ O
      rw [h₂]
    rw [h₁, hO]
    rfl
  let g' : P' ⟶ pullback p β := pullback.lift g (p' ≫ t) (by rw [Category.assoc]; exact hP.w)
  have hg' : g' ≫ q₁ = g := pullback.lift_fst _ _ _
  have hP' : IsPullback g' p' q₂ t := by
    refine IsPullback.of_right (h₁₂ := q₁) (h₂₂ := β) (v₁₃ := p) ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback p β)
    rw [hg']
    exact hP
  refine extendsClopens_of_isBoundaryModel q₂ (fun i ↦ B' ⊗[B] A i) a' ha'₁ hcov' H hO' hP' ht j' ?_
  rw [hj']
  ext y
  change g y ∈ O ↔ q₁ (g' y) ∈ O
  rw [← Scheme.Hom.comp_apply, hg']

end BaseChange

section Functions

/-- The functions on an affine open subset, after a change of the base from `B` to `K`. -/
lemma exists_ringEquiv_of_isPullback {B K : Type u} [CommRing B] [CommRing K] [Algebra B K] {N NK : Scheme.{u}} {p : N ⟶ Spec (.of B)} {e : NK ⟶ N} {pK : NK ⟶ Spec (.of K)}
    (hN : IsPullback e pK p (Spec.map (CommRingCat.ofHom (algebraMap B K)))) {W : N.Opens} (hW : IsAffineOpen W) [Algebra B Γ(N, W)]
    (hφ : hW.fromSpec ≫ p = Spec.map (CommRingCat.ofHom (algebraMap B Γ(N, W)))) :
    ∃ ε : K ⊗[B] Γ(N, W) ≃+* Γ(NK, e ⁻¹ᵁ W), ∀ a, ε ((1 : K) ⊗ₜ[B] a) = (e.app W).hom a := by
  have he : IsAffineHom e := MorphismProperty.of_isPullback hN.flip inferInstance
  have hWK : IsAffineOpen (e ⁻¹ᵁ W) := hW.preimage e
  have h₁ : IsPullback hWK.fromSpec (Spec.map (e.app W)) e hW.fromSpec := by
    have h₂ : IsPullback (Spec.map (e.app W)) hWK.fromSpec hW.fromSpec e := by
      apply IsOpenImmersion.isPullback
      · have h₃ := hW.SpecMap_appLE_fromSpec e hWK le_rfl
        rw [← Scheme.Hom.app_eq_appLE] at h₃
        first | exact h₃ | exact h₃.symm
      · rw [hWK.opensRange_fromSpec, hW.opensRange_fromSpec]
    exact h₂.flip
  have h₃ : IsPullback (Spec.map (e.app W)) (hWK.fromSpec ≫ pK) (hW.fromSpec ≫ p) (Spec.map (CommRingCat.ofHom (algebraMap B K))) := h₁.flip.paste_vert hN
  rw [hφ] at h₃
  have h₄ := isPullback_specMap_tensorProduct (B := B) K Γ(N, W)
  let θ := h₃.isoIsPullback _ _ h₄
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective θ.hom
  have hψi : IsIso ψ := by
    have h₅ : IsIso (Spec.map ψ) := by rw [hψ]; infer_instance
    exact (ConcreteCategory.isIso_iff_bijective ψ).2 (isIso_SpecMap_iff.1 h₅)
  have hψa : CommRingCat.ofHom (Algebra.TensorProduct.includeRight : Γ(N, W) →ₐ[B] K ⊗[B] Γ(N, W)).toRingHom ≫ ψ = e.app W := by
    apply Spec.map_injective
    rw [Spec.map_comp, hψ]
    exact h₃.isoIsPullback_hom_fst _ _ h₄
  refine ⟨(asIso ψ).commRingCatIsoToRingEquiv, fun a ↦ ?_⟩
  exact congr(($hψa).hom a)

/-- The function `h` on `V`, seen as a function on the inverse image of `V` in `N`, is not a zero divisor, and the functions on this inverse image are integrally closed in
the functions on the subset where `h` is invertible. -/
def IsNormalOver {N Z : Scheme.{u}} (f : N ⟶ Z) (V : Z.Opens) (h : Γ(Z, V)) : Prop :=
  Function.Injective (N.presheaf.map (homOfLE (N.basicOpen_le ((f.app V).hom h))).op).hom ∧
    ∀ e, (N.presheaf.map (homOfLE (N.basicOpen_le ((f.app V).hom h))).op).hom.IsIntegralElem e →
      ∃ r, (N.presheaf.map (homOfLE (N.basicOpen_le ((f.app V).hom h))).op).hom r = e

/-- The consequences for rings. -/
lemma IsNormalOver.isColonAlong {N Z : Scheme.{u}} {f : N ⟶ Z} {V : Z.Opens} {h : Γ(Z, V)} (H : IsNormalOver f V h) (hW : IsAffineOpen (f ⁻¹ᵁ V)) :
    (f.app V).hom h ∈ nonZeroDivisors Γ(N, f ⁻¹ᵁ V) ∧ ∀ (r : ℕ) (y : Fin r → Γ(N, f ⁻¹ᵁ V)), (f.app V).hom h ∈ Ideal.span (Set.range y) →
      IsColonAlong ((f.app V).hom h) y := by
  let R := Γ(N, f ⁻¹ᵁ V)
  let k : R := (f.app V).hom h
  let L := Γ(N, N.basicOpen k)
  let _ : Algebra R L := (N.presheaf.map (homOfLE (N.basicOpen_le k)).op).hom.toAlgebra
  have hL : IsLocalization.Away k L := hW.isLocalization_basicOpen k
  have hinj : Function.Injective (algebraMap R L) := H.1
  have hnzd : k ∈ nonZeroDivisors R := by
    rw [mem_nonZeroDivisors_iff_right]
    intro a ha
    apply hinj
    have h₁ : algebraMap R L a * algebraMap R L k = 0 := by rw [← map_mul, ha, map_zero]
    rw [map_zero]
    exact ((IsLocalization.Away.algebraMap_isUnit (S := L) k).mul_left_eq_zero).1 h₁
  exact ⟨hnzd, fun r y hy ↦ isColonAlong_of_isIntegrallyClosedIn hnzd hy L H.2⟩

end Functions

end SGA.SGA1.ExposeXIII
