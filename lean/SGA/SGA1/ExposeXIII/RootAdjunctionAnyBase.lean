/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.AbhyankarSmooth
import SGA.SGA1.ExposeXIII.RelativeAbhyankarCoordinateChart
import SGA.SGA1.ExposeXIII.RelativeAbhyankarUnique
import SGA.SGA1.ExposeXIII.TameKummerStratum

/-!
# SGA 1, Exposé XIII, 5.4, over any base

Let `p : X ⟶ S` be a morphism, `D = Σ div fᵢ` a divisor with strictly normal crossings relative to `S`, `x` a point of `D`, `I` the set of the `i` with `fᵢ(x) = 0`, and
`X' = X[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)`, `i ∈ I`.

* `exists_smooth_globalKummer`: `X'` is smooth over `S` at the points over `x`.
* `connectedSpace_globalKummer_localRing`: let `X₁` be the spectrum of the local ring of `X` at `x`. If the `nᵢ` are prime to the characteristic of `x`, the part of
  `X' ×_X X₁` over the complement of the divisor is connected.

The base is not supposed to be noetherian.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Smooth

/-- An étale morphism followed by a smooth morphism is smooth. -/
private lemma smooth_comp_of_etale {Z₁ Z₂ Z₃ : Scheme.{u}} (a : Z₁ ⟶ Z₂) (b : Z₂ ⟶ Z₃) (ha : Etale a) (hb : Smooth b) : Smooth (a ≫ b) := inferInstance

/-- The Kummer algebra `R[tᵢ, uⱼ][Tᵢ]/(Tᵢ^{nᵢ} - tᵢ)` is smooth over `R`. -/
lemma smooth_kummerAlgebra_mvPolynomial (R : CommRingCat.{u}) {ι κ : Type} [Finite ι] [Finite κ] (n : ι → ℕ) :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (ι ⊕ κ) R) (KummerAlgebra n fun i ↦ (MvPolynomial.X (Sum.inl i) : MvPolynomial (ι ⊕ κ) R)))) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (ι ⊕ κ) R))) := by
  rw [← Spec.map_comp]
  refine (HasRingHomProperty.Spec_iff (P := @Smooth)).2 ?_
  have h₀ : Algebra.Smooth R (MvPolynomial (ι ⊕ κ) R) := { }
  have h₁ : Algebra.Smooth R (KummerAlgebra n fun i ↦ (MvPolynomial.X (Sum.inl i) : MvPolynomial (ι ⊕ κ) R)) :=
    Algebra.Smooth.of_equiv (KummerAlgebra.mvPolynomialEquiv (κ := κ) R n).symm
  exact RingHom.smooth_algebraMap.2 h₁

variable {X S : Scheme.{u}} {p : X ⟶ S} {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)}

omit [Finite ι] in
/-- The base change of the covering `X[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)` to an affine scheme. -/
lemma exists_isPullback_globalKummer_affine {B : CommRingCat.{u}} (b : Spec B ⟶ X) (I : Set ι) (n : I → ℕ) :
    ∃ l : Spec (.of (KummerAlgebra n fun i : I ↦ (Scheme.ΓSpecIso B).hom (b.appTop (f i)))) ⟶ globalKummer f I n,
      IsPullback l (Spec.map (CommRingCat.ofHom (algebraMap B (KummerAlgebra n fun i : I ↦ (Scheme.ΓSpecIso B).hom (b.appTop (f i)))))) (globalKummerMap f I n) b := by
  let ψ : Γ(X, ⊤) ⟶ B := b.appTop ≫ (Scheme.ΓSpecIso B).hom
  have hψ : Spec.map ψ = b ≫ X.toSpecΓ := by
    rw [Spec.map_comp, SpecMap_ΓSpecIso_hom, Scheme.toSpecΓ_naturality]
  obtain ⟨l, hl⟩ : ∃ l : Spec (.of (KummerAlgebra n fun i : I ↦ ψ.hom (f i))) ⟶ Spec (.of (KummerAlgebra n fun i : I ↦ f i)),
      IsPullback l (Spec.map (CommRingCat.ofHom (algebraMap B (KummerAlgebra n fun i : I ↦ ψ.hom (f i)))))
        (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) (KummerAlgebra n fun i : I ↦ f i)))) (Spec.map ψ) :=
    isPullback_specMap_kummerAlgebra ψ n (fun i : I ↦ f i)
  rw [hψ] at hl
  have w : (Spec.map (CommRingCat.ofHom (algebraMap B (KummerAlgebra n fun i : I ↦ ψ.hom (f i)))) ≫ b) ≫ X.toSpecΓ =
      l ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) (KummerAlgebra n fun i : I ↦ f i))) := by
    rw [Category.assoc]
    exact hl.w.symm
  refine ⟨pullback.lift _ l w, ?_⟩
  refine IsPullback.of_right (h₁₂ := pullback.snd X.toSpecΓ _) (h₂₂ := X.toSpecΓ)
    (v₁₃ := Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) (KummerAlgebra n fun i : I ↦ f i)))) ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback _ _).flip
  rw [pullback.lift_snd]
  exact hl

/-- **XIII 5.4**, smoothness, over any base: the scheme `X' = X[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)`, where `i` runs through the indices with `fᵢ(x) = 0`, is smooth over `S` at the points over `x`.
This is stated as: it is smooth over a neighbourhood of `x` in `X`. -/
theorem exists_smooth_globalKummer (hf : IsStrictNormalCrossings p f) {x : X} (hx : x ∈ ⋃ i, X.zeroLocus {f i}) (n : {i | x ∈ X.zeroLocus {f i}} → ℕ) :
    ∃ V : X.Opens, x ∈ V ∧ Smooth ((globalKummerMap f _ n ⁻¹ᵁ V).ι ≫ globalKummerMap f _ n ≫ p) := by
  obtain ⟨R, bS, _, k, B, b, _, θ, hθ, hxb, hp, hθX⟩ := exists_etale_coordinates p f hf x hx
  let I : Set ι := {i | x ∈ X.zeroLocus {f i}}
  let P : CommRingCat.{u} := .of (MvPolynomial (I ⊕ Fin k) R)
  let θ' : P ⟶ B := CommRingCat.ofHom θ
  have hθe : Etale (Spec.map θ') := (HasRingHomProperty.Spec_iff (P := @Etale)).2 hθ
  obtain ⟨l₁, hl₁⟩ := isPullback_specMap_kummerAlgebra θ' n (fun i ↦ (MvPolynomial.X (Sum.inl i) : MvPolynomial (I ⊕ Fin k) R))
  have hfun : (fun i ↦ θ'.hom (MvPolynomial.X (Sum.inl i))) = fun i : I ↦ (Scheme.ΓSpecIso B).hom (b.appTop (f i)) := funext fun i ↦ hθX i
  have hle : Etale l₁ := MorphismProperty.of_isPullback hl₁.flip hθe
  -- the Kummer covering of the chart is smooth over `R`
  have hsm : Smooth (Spec.map (CommRingCat.ofHom (algebraMap B (KummerAlgebra n fun i ↦ θ'.hom (MvPolynomial.X (Sum.inl i))))) ≫ Spec.map (CommRingCat.ofHom (θ.comp MvPolynomial.C))) := by
    have h₁ : Spec.map (CommRingCat.ofHom (θ.comp MvPolynomial.C)) = Spec.map θ' ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (I ⊕ Fin k) R)) := by
      rw [← Spec.map_comp]
      rfl
    rw [h₁, ← Category.assoc, ← hl₁.w, Category.assoc]
    exact smooth_comp_of_etale _ _ hle (smooth_kummerAlgebra_mvPolynomial R (κ := Fin k) n)
  rw [hfun] at hsm
  obtain ⟨l, hl⟩ := exists_isPullback_globalKummer_affine (f := f) b I n
  have hlo : IsOpenImmersion l := MorphismProperty.of_isPullback hl.flip ‹IsOpenImmersion b›
  refine ⟨b.opensRange, hxb, ?_⟩
  have hr : Set.range l = Set.range (globalKummerMap f I n ⁻¹ᵁ b.opensRange).ι := by
    rw [Scheme.Opens.range_ι]
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      change globalKummerMap f I n (l y) ∈ Set.range b
      rw [← Scheme.Hom.comp_apply, hl.w, Scheme.Hom.comp_apply]
      exact Set.mem_range_self _
    · rintro ⟨y, hy⟩
      obtain ⟨t, ht, -⟩ := Scheme.exists_preimage_of_isPullback hl z y hy.symm
      exact ⟨t, ht⟩
  let e := IsOpenImmersion.isoOfRangeEq l (globalKummerMap f I n ⁻¹ᵁ b.opensRange).ι hr
  have he : e.inv ≫ l = (globalKummerMap f I n ⁻¹ᵁ b.opensRange).ι := IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _
  have h₃ : (globalKummerMap f I n ⁻¹ᵁ b.opensRange).ι ≫ globalKummerMap f I n ≫ p =
      e.inv ≫ (Spec.map (CommRingCat.ofHom (algebraMap B (KummerAlgebra n fun i : I ↦ (Scheme.ΓSpecIso B).hom (b.appTop (f i))))) ≫
        Spec.map (CommRingCat.ofHom (θ.comp MvPolynomial.C))) ≫ bS := by
    rw [← he, Category.assoc, reassoc_of% hl.w, Category.assoc, hp]
  rw [h₃]
  have h₄ : Smooth ((Spec.map (CommRingCat.ofHom (algebraMap B (KummerAlgebra n fun i : I ↦ (Scheme.ΓSpecIso B).hom (b.appTop (f i))))) ≫
      Spec.map (CommRingCat.ofHom (θ.comp MvPolynomial.C))) ≫ bS) := MorphismProperty.comp_mem @Smooth _ _ hsm inferInstance
  exact smooth_comp_of_etale e.inv _ inferInstance h₄

end Smooth

section Connected

variable {X S : Scheme.{u}} {p : X ⟶ S} {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X)

/-- **XIII 5.4**, connectedness, over any base: let `ξ` be a geometric point over the point `x` of the divisor, and `X₁ = Spec 𝒪_{X,x}`. If the `nᵢ` are prime to the characteristic of
`x`, the inverse image `U'₁` of the covering `X[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)` on the part `U₁` of `X₁` over the complement of the divisor is connected. -/
theorem connectedSpace_globalKummer_localRing (hf : IsStrictNormalCrossings p f) (hξ : ξ.imagePoint ∈ ⋃ i, X.zeroLocus {f i})
    (n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ) (hn : ∀ i, ¬ ringChar Ω ∣ n i) :
    ConnectedSpace ↥(pullback (globalKummerMap f _ n) ((X.fromSpecStalk ξ.imagePoint ⁻¹ᵁ ⨅ i, X.basicOpen (f i)).ι ≫ X.fromSpecStalk ξ.imagePoint)) := by
  let U : X.Opens := ⨅ i, X.basicOpen (f i)
  have hn0 (i) : 0 < n i := Nat.pos_of_ne_zero fun h ↦ hn i (h ▸ dvd_zero _)
  have hnu (i) : IsUnit (n i : ξ.strictLocalization) := (isUnit_natCast_strictLocalization_iff ξ _).2 (hn i)
  have hK := connectedSpace_kummer_complement ξ n hf hξ hn0 hnu
  -- the covering over the strict localization
  obtain ⟨l, hl⟩ := isPullback_globalKummer f _ n ξ
  have hk : IsPullback ((kummerMap ξ n ⁻¹ᵁ complementOpens ξ f).ι ≫ l) (kummerRestrict ξ n) (globalKummerMap f _ n)
      ((complementOpens ξ f).ι ≫ ξ.fromSpecStrictLocalization) :=
    (isPullback_morphismRestrict (kummerMap ξ n) (complementOpens ξ f)).flip.paste_horiz hl
  -- the map from the strict localization to the local ring
  let σ : Spec ξ.strictLocalization ⟶ Spec (X.presheaf.stalk ξ.imagePoint) := Spec.map ξ.toStrictLocalization
  have hσ : Surjective σ := ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := X.presheaf.stalk ξ.imagePoint) (B := ξ.strictLocalization)⟩
  let V : (Spec (X.presheaf.stalk ξ.imagePoint)).Opens := X.fromSpecStalk ξ.imagePoint ⁻¹ᵁ U
  let c : (complementOpens ξ f : Scheme.{u}) ⟶ V := σ ∣_ V
  have hc : Surjective c := MorphismProperty.of_isPullback (isPullback_morphismRestrict σ V).flip hσ
  have hcι : c ≫ V.ι ≫ X.fromSpecStalk ξ.imagePoint = (complementOpens ξ f).ι ≫ ξ.fromSpecStrictLocalization := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
    rfl
  let T := pullback (globalKummerMap f _ n) (V.ι ≫ X.fromSpecStalk ξ.imagePoint)
  let d : kummerOpen ξ n ⟶ T := pullback.lift ((kummerMap ξ n ⁻¹ᵁ complementOpens ξ f).ι ≫ l) (kummerRestrict ξ n ≫ c) (by
    rw [Category.assoc (kummerRestrict ξ n), hcι]
    exact hk.w)
  have hd₁ : d ≫ pullback.fst _ _ = (kummerMap ξ n ⁻¹ᵁ complementOpens ξ f).ι ≫ l := pullback.lift_fst _ _ _
  have hd₂ : d ≫ pullback.snd _ _ = kummerRestrict ξ n ≫ c := pullback.lift_snd _ _ _
  have hd : IsPullback d (kummerRestrict ξ n) (pullback.snd (globalKummerMap f _ n) (V.ι ≫ X.fromSpecStalk ξ.imagePoint)) c := by
    refine IsPullback.of_right (h₁₂ := pullback.fst _ _) (h₂₂ := V.ι ≫ X.fromSpecStalk ξ.imagePoint) (v₁₃ := globalKummerMap f _ n) ?_ hd₂ (IsPullback.of_hasPullback _ _)
    rw [hd₁, hcι]
    exact hk
  have hds : Surjective d := MorphismProperty.of_isPullback hd.flip hc
  exact d.surjective.connectedSpace d.continuous

end Connected

end SGA.SGA1.ExposeXIII
