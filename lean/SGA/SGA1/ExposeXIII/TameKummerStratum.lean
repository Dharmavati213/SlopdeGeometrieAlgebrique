/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TameStrictlyLocal

/-!
# SGA 1, Exposé XIII, 5.6.1: one Kummer covering for a whole stratum

Let `D = Σ div fᵢ` be a divisor of `X` with strictly normal crossings relative to `S`, `U` its complement, `I` a set of indices.
Let `X_I` be the set of points where the `fᵢ` that vanish are exactly those with `i ∈ I`.

* `globalKummer f I n`: the covering `X[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)` of `X`, `i ∈ I`.
* `isPullback_globalKummer`: at a geometric point of `X_I`, its inverse image on `Spec 𝒪^{sh}` is the Kummer covering of 5.6.
* `isTamelyRamifiedCovering_iff_globalKummer`: 5.6.1. At every geometric point of `X_I` of characteristic `p`, a covering of `Ū`
  is tamely ramified if and only if it is trivial over the inverse image of `globalKummer f I n`, for some `nᵢ` prime to `p`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TensorProduct

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

section Global

variable {X : Scheme.{u}} {ι : Type} (f : ι → Γ(X, ⊤)) (I : Set ι) (n : I → ℕ)

/-- The covering `X[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)` of `X`, for `i ∈ I`. -/
noncomputable abbrev globalKummer : Scheme.{u} :=
  pullback X.toSpecΓ (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) (KummerAlgebra n fun i : I ↦ f i))))

/-- The map from `X[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)` to `X`. -/
noncomputable abbrev globalKummerMap : globalKummer f I n ⟶ X := pullback.fst _ _

variable {f I n} in
/-- The base change of a Kummer algebra, as a cartesian square. -/
lemma isPullback_specMap_kummerAlgebra {B A : CommRingCat.{u}} (ψ : B ⟶ A) {J : Type} (m : J → ℕ) (b : J → B) :
    ∃ l : Spec (.of (KummerAlgebra m fun i ↦ ψ.hom (b i))) ⟶ Spec (.of (KummerAlgebra m b)),
      IsPullback l (Spec.map (CommRingCat.ofHom (algebraMap A (KummerAlgebra m fun i ↦ ψ.hom (b i)))))
        (Spec.map (CommRingCat.ofHom (algebraMap B (KummerAlgebra m b)))) (Spec.map ψ) := by
  let : Algebra B A := ψ.hom.toAlgebra
  let e := KummerAlgebra.baseChangeEquiv m b A
  have h₁ := CommRingCat.isPushout_tensorProduct B A (KummerAlgebra m b)
  have h₂ := isPullback_SpecMap_of_isPushout _ _ _ _ h₁
  let j : CommRingCat.of (A ⊗[B] KummerAlgebra m b) ≅ CommRingCat.of (KummerAlgebra m fun i ↦ ψ.hom (b i)) :=
    e.toRingEquiv.toCommRingCatIso
  let i : Spec (.of (KummerAlgebra m fun i ↦ ψ.hom (b i))) ≅ Spec (.of (A ⊗[B] KummerAlgebra m b)) :=
    Scheme.Spec.mapIso j.op
  have hi : i.hom = Spec.map j.hom := rfl
  have h₃ : CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := B) (A := A) (B := KummerAlgebra m b)) ≫ j.hom =
      CommRingCat.ofHom (algebraMap A (KummerAlgebra m fun i ↦ ψ.hom (b i))) :=
    CommRingCat.hom_ext (RingHom.ext fun a ↦ e.commutes a)
  refine ⟨i.hom ≫ Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom)), ?_⟩
  have h₄ : IsPullback i.hom (Spec.map (CommRingCat.ofHom (algebraMap A (KummerAlgebra m fun i ↦ ψ.hom (b i)))))
      (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := B) (A := A) (B := KummerAlgebra m b))))
      (𝟙 (Spec A)) :=
    IsPullback.of_horiz_isIso ⟨by
      refine Eq.trans ?_ (Category.comp_id _).symm
      rw [hi, ← Spec.map_comp, h₃]⟩
  exact (h₄.paste_horiz h₂.flip).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans ((Category.id_comp _).trans (Category.id_comp _).symm))

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X)

omit [IsSepClosed Ω] in
/-- The inverse image of `X[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)` on `Spec 𝒪^{sh}` is the Kummer covering of `Spec 𝒪^{sh}`. -/
lemma isPullback_globalKummer : ∃ l : Spec (.of (KummerAlgebra n fun i : I ↦ toStrictLocalizationTop ξ (f i))) ⟶ globalKummer f I n,
    IsPullback l (Spec.map (CommRingCat.ofHom (algebraMap ξ.strictLocalization
      (KummerAlgebra n fun i : I ↦ toStrictLocalizationTop ξ (f i))))) (globalKummerMap f I n) ξ.fromSpecStrictLocalization := by
  let ψ : Γ(X, ⊤) ⟶ ξ.strictLocalization := ξ.fromSpecStrictLocalization.appTop ≫ (Scheme.ΓSpecIso ξ.strictLocalization).hom
  have hψ : Spec.map ψ = ξ.fromSpecStrictLocalization ≫ X.toSpecΓ := by
    rw [Spec.map_comp, SpecMap_ΓSpecIso_hom, Scheme.toSpecΓ_naturality]
  obtain ⟨l, hl⟩ : ∃ l : Spec (.of (KummerAlgebra n fun i : I ↦ toStrictLocalizationTop ξ (f i))) ⟶
      Spec (.of (KummerAlgebra n fun i : I ↦ f i)), IsPullback l (Spec.map (CommRingCat.ofHom (algebraMap ξ.strictLocalization
        (KummerAlgebra n fun i : I ↦ toStrictLocalizationTop ξ (f i)))))
        (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) (KummerAlgebra n fun i : I ↦ f i)))) (Spec.map ψ) :=
    isPullback_specMap_kummerAlgebra ψ n (fun i : I ↦ f i)
  rw [hψ] at hl
  have hr : IsPullback (pullback.snd X.toSpecΓ _) (globalKummerMap f I n) _ X.toSpecΓ :=
    (IsPullback.of_hasPullback X.toSpecΓ
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) (KummerAlgebra n fun i : I ↦ f i))))).flip
  have w : (Spec.map (CommRingCat.ofHom (algebraMap ξ.strictLocalization
      (KummerAlgebra n fun i : I ↦ toStrictLocalizationTop ξ (f i)))) ≫ ξ.fromSpecStrictLocalization) ≫ X.toSpecΓ =
        l ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) (KummerAlgebra n fun i : I ↦ f i))) := by
    rw [Category.assoc]
    exact hl.w.symm
  refine ⟨pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap ξ.strictLocalization
    (KummerAlgebra n fun i : I ↦ toStrictLocalizationTop ξ (f i)))) ≫ ξ.fromSpecStrictLocalization) l w, ?_⟩
  refine IsPullback.of_right (h₁₂ := pullback.snd X.toSpecΓ _) (h₂₂ := X.toSpecΓ)
    (v₁₃ := Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) (KummerAlgebra n fun i : I ↦ f i)))) ?_
      (pullback.lift_fst _ _ _) hr
  rw [pullback.lift_snd]
  exact hl

end Global

section Tame

/-- If `W` and `W'` over `U` are isomorphic, a covering with sections over `W` has sections over `W'`. -/
lemma hasSections_pullback_of_comp {V U W W' : Scheme.{u}} (v : V ⟶ U) {a : W ⟶ U} {a' : W' ⟶ U} (j : W' ⟶ W) (hj : j ≫ a = a')
    (h : HasSections (pullback.snd v a)) : HasSections (pullback.snd v a') := by
  subst hj
  let l : pullback v (j ≫ a) ⟶ pullback v a := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ j) (by
    rw [pullback.condition, Category.assoc])
  refine HasSections.of_isPullback (a := l) (b := j) ?_ h
  refine IsPullback.of_right (h₁₂ := pullback.fst v a) (h₂₂ := a) (v₁₃ := v) ?_ (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback v a)
  rw [pullback.lift_fst]
  exact (IsPullback.of_hasPullback v (j ≫ a))

variable {X S : Scheme.{u}} {p : X ⟶ S} {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)} (hf : IsStrictNormalCrossings p f)
  {I : Set ι} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X)

omit [IsSepClosed Ω] in
/-- A natural number is invertible in `𝒪^{sh}` if and only if it is prime to the characteristic of the point. -/
lemma isUnit_natCast_strictLocalization_iff (n : ℕ) : IsUnit (n : ξ.strictLocalization) ↔ ¬ ringChar Ω ∣ n := by
  rw [← isUnit_map_iff ξ.strictLocalizationToField.hom, map_natCast, isUnit_iff_ne_zero, ne_eq, ringChar.spec]

include hf in
/-- **XIII 5.6.1.** Let `I` be a nonempty set of indices and `ξ` a geometric point of `X`, such that the `fᵢ` that vanish at the
point are exactly those with `i ∈ I`. An étale covering `V₁` of `Ū` is tamely ramified relative to `S` if and only if there are
`nᵢ`, `i ∈ I`, prime to the characteristic of the point, such that `V₁` has a section through every point over the inverse image on
`Ū` of the covering `X[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)` of `X`. As this inverse image is connected, `V₁` is then trivial over it. So one
family of coverings of `X` works for all points of `X_I` of the same characteristic. (SGA: the inverse image on `Ū` of the limit
`Ũ_I` of these coverings is the tamely ramified universal covering of `Ū`.) -/
theorem isTamelyRamifiedCovering_iff_globalKummer (hI : I.Nonempty) (hξ : ∀ i, ξ.imagePoint ∈ X.zeroLocus {f i} ↔ i ∈ I)
    (V₁ : FEt (complementOpens ξ f : Scheme.{u})) :
    haveI : Etale V₁.hom := V₁.prop.2
    IsTamelyRamifiedCovering (ξ.fromSpecStrictLocalization ≫ p)
        (ξ.fromSpecStrictLocalization ⁻¹' ⋃ i, X.zeroLocus {f i}) (complementOpens ξ f)
        (Scheme.Etale.mk V₁.hom) ↔
      ∃ n : I → ℕ, (∀ i, ¬ ringChar Ω ∣ n i) ∧
        HasSections (pullback.snd V₁.hom
          (pullback.snd (globalKummerMap f I n) ((complementOpens ξ f).ι ≫ ξ.fromSpecStrictLocalization))) := by
  obtain rfl : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} = I := Set.ext hξ
  obtain ⟨i₀, hi₀⟩ := hI
  have hD : ξ.imagePoint ∈ ⋃ i, X.zeroLocus {f i} := Set.mem_iUnion.2 ⟨i₀, hi₀⟩
  rw [isTamelyRamifiedCovering_iff_exists_kummer ξ hf hD V₁]
  refine exists_congr fun n ↦ ?_
  obtain ⟨l, hl⟩ := isPullback_globalKummer f _ n ξ
  have hk : IsPullback ((kummerMap ξ n ⁻¹ᵁ complementOpens ξ f).ι ≫ l) (kummerRestrict ξ n) (globalKummerMap f _ n)
      ((complementOpens ξ f).ι ≫ ξ.fromSpecStrictLocalization) :=
    (isPullback_morphismRestrict (kummerMap ξ n) (complementOpens ξ f)).flip.paste_horiz hl
  have hiff : HasSections (pullback.snd V₁.hom (kummerRestrict ξ n)) ↔ HasSections (pullback.snd V₁.hom
      (pullback.snd (globalKummerMap f _ n) ((complementOpens ξ f).ι ≫ ξ.fromSpecStrictLocalization))) :=
    ⟨hasSections_pullback_of_comp _ hk.isoPullback.inv hk.isoPullback_inv_snd,
      hasSections_pullback_of_comp _ hk.isoPullback.hom hk.isoPullback_hom_snd⟩
  rw [hiff, ← and_assoc]
  refine and_congr_left fun _ ↦ ⟨fun h i ↦ (isUnit_natCast_strictLocalization_iff ξ _).1 (h.2 i), fun h ↦
    ⟨fun i ↦ Nat.pos_of_ne_zero fun h₀ ↦ h i (h₀ ▸ dvd_zero _), fun i ↦ (isUnit_natCast_strictLocalization_iff ξ _).2 (h i)⟩⟩

end Tame

end SGA.SGA1.ExposeXIII
