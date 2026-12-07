/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.HenselianFiniteLocal
import SGA.SGA1.ExposeIX.EtaleMorphismDescent
import SGA.SGA1.ExposeIX.GaloisFunctors
import SGA.SGA1.ExposeX.RestrictionFullyFaithful
import SGA.SGA1.ExposeX.TameLiftingReduction
import SGA.SGA1.ExposeXIII.TameBaseChangeFromBase

/-!
# SGA 1, Exposé XIII, 5.5: uniqueness

In XIII 5.5 the étale covering `V'₁` of `U'₁` extends to an étale covering of
`X'₁ = X₁[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)` "in a unique way, up to unique isomorphism". Over every base `S`, and
for `nᵢ > 0` prime to the characteristic of `κ(x)`:

* `full_and_faithful_pullback_kummer`: restriction from the étale coverings of `X'₁` to those of
  `U'₁` is fully faithful;
* `existsUnique_iso_kummer`: hence two extensions of the same covering are isomorphic by a unique
  isomorphism compatible with the restrictions.

SGA deduces this from `prof ét ≥ 2` (SGA 4 XVI 3.2 or SGA 2 XIV 1.19). Here: `U'₁` is connected
(`geometricallyConnected_kummer`) and `π₁(X'₁)` is trivial, `X'₁` being strictly local.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace

namespace SGA.SGA1.ExposeXIII

variable {X S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X)
  (p : X ⟶ S) {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)}
  (n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ)

/-- The morphism `X'₁ ⟶ X₁`. -/
noncomputable abbrev kummerMap : Spec (.of (relativeAbhyankarRing ξ f _ n)) ⟶
    Spec ξ.strictLocalization :=
  Spec.map (CommRingCat.ofHom (algebraMap ξ.strictLocalization (relativeAbhyankarRing ξ f _ n)))

omit [IsSepClosed Ω] in
/-- `U'₁ ⟶ U₁` is étale. -/
theorem etale_kummerMap_restrict (hn : ∀ i, IsUnit (n i : ξ.strictLocalization)) :
    Etale (kummerMap ξ n ∣_ complementOpens ξ f) := by
  let A := ξ.strictLocalization
  let I := {i | ξ.imagePoint ∈ X.zeroLocus {f i}}
  let a : I → A := fun i ↦ toStrictLocalizationTop ξ (f i)
  let U₁ := complementOpens ξ f
  have hU₁aff : IsAffineOpen U₁ := by
    have := Fintype.ofFinite ι
    have h : U₁ = (Spec A).basicOpen (∏ i, ξ.fromSpecStrictLocalization.appTop (f i)) := by
      apply Opens.ext
      ext z
      rw [SetLike.mem_coe, SetLike.mem_coe, Scheme.mem_basicOpen_top, map_prod,
        IsUnit.prod_univ_iff]
      change ξ.fromSpecStrictLocalization z ∈ (⨅ i, X.basicOpen (f i) : X.Opens) ↔ _
      rw [← SetLike.mem_coe, Opens.coe_iInf, Set.mem_iInter]
      refine forall_congr' fun i ↦ ?_
      have h₁ : z ∈ (Spec A).basicOpen (ξ.fromSpecStrictLocalization.appTop (f i)) ↔
          ξ.fromSpecStrictLocalization z ∈ X.basicOpen (f i) := by
        rw [← Scheme.preimage_basicOpen_top]
        rfl
      rw [SetLike.mem_coe, ← h₁, Scheme.mem_basicOpen_top]
    rw [h]
    exact (isAffineOpen_top _).basicOpen _
  let E := Γ(Spec A, U₁)
  let eU : (U₁ : Scheme.{u}) ≅ Spec E := hU₁aff.isoSpec
  let e : Spec E ⟶ Spec A := eU.inv ≫ U₁.ι
  obtain ⟨α, hα⟩ : ∃ α : CommRingCat.of A ⟶ E, Spec.map α = e := ⟨_, Spec.map_preimage e⟩
  let _ : Algebra A E := α.hom.toAlgebra
  obtain ⟨m, hm⟩ := isPullback_spec_kummerAlgebra (E := E) n a
  have hm' : IsPullback m (Spec.map (CommRingCat.ofHom (algebraMap E _))) (kummerMap ξ n) e :=
    hα ▸ hm
  have hunit : ∀ i, IsUnit (algebraMap A E (a i)) := by
    intro i
    by_contra hni
    obtain ⟨q, hq, hmem⟩ := exists_max_ideal_of_mem_nonunits hni
    let y : Spec E := ⟨q, hq.isPrime⟩
    have hy : Spec.map α y ∈ U₁ := by
      rw [hα]
      change U₁.ι (eU.inv y) ∈ U₁
      exact (eU.inv y).2
    have hy' : ξ.fromSpecStrictLocalization (Spec.map α y) ∈ X.basicOpen (f i) :=
      (iInf_le (fun i ↦ X.basicOpen (f i)) i.1) hy
    exact (toStrictLocalizationTop_notMem_iff ξ (Spec.map α y) i.1).2 hy' hmem
  have hunitn : ∀ i, IsUnit (n i : E) := fun i ↦ by
    have := (hn i).map (algebraMap A E)
    rwa [map_natCast] at this
  have hfin : Finite I := inferInstance
  have hetale : Algebra.Etale E (KummerAlgebra n fun i ↦ algebraMap A E (a i)) :=
    KummerAlgebra.etale hunitn hunit
  have : Etale (Spec.map (CommRingCat.ofHom (algebraMap E
      (KummerAlgebra n fun i ↦ algebraMap A E (a i))))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr hetale)
  have h₁ : IsPullback (kummerMap ξ n ∣_ U₁) (kummerMap ξ n ⁻¹ᵁ U₁).ι U₁.ι (kummerMap ξ n) :=
    isPullback_morphismRestrict _ _
  have h₂ : IsPullback m (Spec.map (CommRingCat.ofHom (algebraMap E
      (KummerAlgebra n fun i ↦ algebraMap A E (a i)))) ≫ eU.inv) (kummerMap ξ n) U₁.ι :=
    hm'.of_iso (Iso.refl _) (Iso.refl _) eU.symm (Iso.refl _) (by simp) (by simp) (by simp)
      (by simp [e])
  let c := h₂.isoIsPullback _ _ h₁.flip
  have hc : c.hom ≫ (kummerMap ξ n ∣_ U₁) = Spec.map (CommRingCat.ofHom (algebraMap E
      (KummerAlgebra n fun i ↦ algebraMap A E (a i)))) ≫ eU.inv :=
    h₂.isoIsPullback_hom_snd _ _ h₁.flip
  have h₃ : Etale (c.hom ≫ (kummerMap ξ n ∣_ U₁)) := by
    rw [hc]
    infer_instance
  exact (MorphismProperty.cancel_left_of_respectsIso @Etale _ _).1 h₃

section Unique

variable {p} (hf : IsStrictNormalCrossings p f) (hξ : ξ.imagePoint ∈ ⋃ i, X.zeroLocus {f i})
  (hn0 : ∀ i, 0 < n i) (hn : ∀ i, IsUnit (n i : ξ.strictLocalization))

include hf hξ hn0 hn in
/-- XIII 5.4: `U'₁` is connected, over every base. (SGA: over the local ring of `X` at `x`.) -/
theorem connectedSpace_kummer_complement :
    ConnectedSpace ((kummerMap ξ n ⁻¹ᵁ complementOpens ξ f : Scheme.Opens _) : Scheme.{u}) := by
  let U₁ := complementOpens ξ f
  let q := (kummerMap ξ n ⁻¹ᵁ U₁).ι ≫ kummerMap ξ n ≫ p.strictLocalizationMap ξ
  have hq : q = (kummerMap ξ n ∣_ U₁) ≫ U₁.ι ≫ p.strictLocalizationMap ξ := by
    rw [← Category.assoc (kummerMap ξ n ∣_ U₁), morphismRestrict_ι, Category.assoc]
  have hconn : GeometricallyConnected q := geometricallyConnected_kummer ξ p hf hξ n hn0 hn
  obtain ⟨d, -, ⟨W, hW, hs⟩, -⟩ := hf ξ.imagePoint hξ
  have : Smooth (W.ι ≫ p) := SmoothOfRelativeDimension.smooth d _
  have := flat_strictLocalizationMap_of_smooth_opens ξ p hW
  have := etale_kummerMap_restrict ξ n hn
  have hflat : Flat q := by
    rw [hq]
    infer_instance
  have hqc₁ : QuasiCompact U₁.ι := MorphismProperty.of_isPullback (P := @QuasiCompact)
    (isPullback_morphismRestrict ξ.fromSpecStrictLocalization (⨅ i, X.basicOpen (f i)))
    (quasiCompact_ι_iInf_basicOpen f)
  have hqc₂ : QuasiCompact (kummerMap ξ n ⁻¹ᵁ U₁).ι :=
    MorphismProperty.of_isPullback (P := @QuasiCompact)
      (isPullback_morphismRestrict (kummerMap ξ n) U₁) hqc₁
  have hqc : QuasiCompact q := by
    change QuasiCompact ((kummerMap ξ n ⁻¹ᵁ U₁).ι ≫ kummerMap ξ n ≫ p.strictLocalizationMap ξ)
    infer_instance
  have : SGA.SGA1.ExposeIX.Submersive q := ⟨Flat.isQuotientMap_of_surjective q⟩
  have : ConnectedSpace (Spec (ξ ≫ p).strictLocalization) :=
    inferInstanceAs (ConnectedSpace (PrimeSpectrum (ξ ≫ p).strictLocalization))
  exact SGA.SGA1.ExposeIX.connectedSpace_of_submersive q

include hξ hf hn0 hn in
/-- XIII 5.5, uniqueness, over every base: restriction from the étale coverings of `X'₁` to those of
`U'₁` is fully faithful. -/
theorem full_and_faithful_pullback_kummer :
    (ExposeV.FEt.pullback (kummerMap ξ n ⁻¹ᵁ complementOpens ξ f).ι).Full ∧
      (ExposeV.FEt.pullback (kummerMap ξ n ⁻¹ᵁ complementOpens ξ f).ι).Faithful := by
  let A := ξ.strictLocalization
  let I := {i | ξ.imagePoint ∈ X.zeroLocus {f i}}
  let a : I → A := fun i ↦ toStrictLocalizationTop ξ (f i)
  let R := KummerAlgebra n a
  have hU' := connectedSpace_kummer_complement ξ n hf hξ hn0 hn
  -- `X'₁` is strictly local
  have : IsLocalRing R := KummerAlgebra.isLocalRing hn0
    fun i ↦ by
      by_contra h
      have h₁ := (toStrictLocalizationTop_notMem_iff ξ
        (closedPoint ξ.strictLocalization : Spec ξ.strictLocalization) i.1).1 h
      rw [ξ.fromSpecStrictLocalization_closedPoint] at h₁
      have h₂ : ξ.imagePoint ∈ X.zeroLocus {f i.1} := i.2
      rw [Scheme.zeroLocus_singleton] at h₂
      exact h₂ h₁
  have hint : Algebra.IsIntegral A R := KummerAlgebra.isIntegral _ hn0
  have hfin : Finite I := inferInstance
  have : Algebra.FiniteType A R := inferInstance
  have : Module.Finite A R := Algebra.IsIntegral.finite
  have hR : IsStrictlyHenselian R := IsStrictlyHenselian.of_finite (A := A) R
  let X' : Scheme.{u} := Spec (.of R)
  have hX' : ConnectedSpace X' := inferInstanceAs (ConnectedSpace (PrimeSpectrum R))
  let j : ((kummerMap ξ n ⁻¹ᵁ complementOpens ξ f : X'.Opens) : Scheme.{u}) ⟶ X' :=
    (kummerMap ξ n ⁻¹ᵁ complementOpens ξ f : X'.Opens).ι
  let H := ExposeV.FEt.pullback j
  obtain ⟨y⟩ : Nonempty ((kummerMap ξ n ⁻¹ᵁ complementOpens ξ f : X'.Opens) : Scheme.{u}) :=
    inferInstance
  let F' := ExposeV.FEt.fiber _ (ExposeV.geometricPointAt _ y)
  have : PreGaloisCategory.FiberFunctor (H ⋙ F') :=
    ExposeV.fiberFunctor_of_iso
      (ExposeV.FEt.pullbackFiberIso _ j (ExposeV.geometricPointAt _ y)).symm
  -- `π₁(X'₁)` is trivial
  have hsurj : Function.Surjective (ExposeIX.autMap H F') := fun σ ↦ ⟨1, by
    rw [ExposeV.aut_eq_one_of_forall_iso_sigma_terminal _
      (SGA.SGA1.ExposeX.FEt.exists_iso_sigma_terminal_of_henselianLocalRing R) σ, map_one]⟩
  exact ⟨ExposeIX.full_of_surjective H F' hsurj, ExposeIX.faithful_of_fiberFunctor H F'⟩

include hξ hf hn0 hn in
/-- XIII 5.5, uniqueness, over every base: two étale coverings `E`, `E'` of `X'₁` with isomorphic
restrictions to `U'₁` are isomorphic, by a unique isomorphism which induces the given one. -/
theorem existsUnique_iso_kummer
    (E E' : ExposeV.FEt (Spec (.of (relativeAbhyankarRing ξ f _ n))))
    (e : (ExposeV.FEt.pullback (kummerMap ξ n ⁻¹ᵁ complementOpens ξ f).ι).obj E ≅
      (ExposeV.FEt.pullback (kummerMap ξ n ⁻¹ᵁ complementOpens ξ f).ι).obj E') :
    ∃! i : E ≅ E',
      (ExposeV.FEt.pullback (kummerMap ξ n ⁻¹ᵁ complementOpens ξ f).ι).mapIso i = e := by
  obtain ⟨_, _⟩ := full_and_faithful_pullback_kummer ξ n hf hξ hn0 hn
  let H := ExposeV.FEt.pullback (kummerMap ξ n ⁻¹ᵁ complementOpens ξ f).ι
  refine ⟨H.preimageIso e, Iso.ext (H.map_preimage e.hom), fun i hi ↦ ?_⟩
  apply Iso.ext
  apply H.map_injective
  rw [← Functor.mapIso_hom, hi, Functor.preimageIso_hom, Functor.map_preimage]

end Unique

end SGA.SGA1.ExposeXIII
