/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.RelativeAbhyankarAnyBase
import SGA.SGA1.ExposeXIII.RelativeAbhyankarBranch
import SGA.SGA4.ExposeXVI.FibrewiseDenseClopen

/-!
# Towards SGA 4 XVI 3.3: coverings which become trivial on a strict localization

Let `f : X → S` be smooth, and `U ⊂ X` a quasi-compact open part which is dense in all fibres. Let `E` be an étale covering of `U`.

* `hasSections_of_forall_minimalPrimes`: a covering with connected geometric fibres over a local scheme is trivial, if it is trivial over each branch of the local scheme.
* `hasSections_of_finite_cover`: suppose that `E` extends to the whole of `X`, after a finite surjective change of the base `S`. Then `E` is trivial on the part over `U` of each
  strict localization of `X`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TensorProduct

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA4.ExposeXVI

open SGA.SGA1 SGA.SGA1.ExposeV SGA.SGA1.ExposeIX
open SGA.SGA1.ExposeXIII hiding FEt

/-- Let `q : U ⟶ Spec O` be flat, quasi-compact and surjective, with connected geometric fibres, where `O` is a local ring. A covering of `U` which has sections through all its
points over each branch of `Spec O` has sections through all its points. -/
theorem hasSections_of_forall_minimalPrimes {O : CommRingCat.{u}} [IsLocalRing O] {U V : Scheme.{u}} (q : U ⟶ Spec O) (π : V ⟶ U) [GeometricallyConnected q]
    [UniversallySubmersive q] [QuasiCompact q] [QuasiSeparated q] [Etale π] [IsFinite π]
    (h : ∀ 𝔭 ∈ minimalPrimes O, HasSections (pullback.snd π (pullback.fst q (quotientSpec 𝔭)))) : HasSections π := by
  classical
  have hI (𝔭 : {𝔭 : Ideal O // 𝔭 ∈ minimalPrimes O}) : ∃ I : Ideal O, I.FG ∧ I ≤ 𝔭.1 ∧ HasSections (pullback.snd π (pullback.fst q (quotientSpec I))) := by
    have : 𝔭.1.IsPrime := 𝔭.2.1.1
    exact exists_fg_hasSections q π 𝔭.1 (h 𝔭.1 𝔭.2)
  choose I hfg hle hs using hI
  obtain ⟨t, ht⟩ := exists_finset_forall_exists_le I hfg hle
  have hne (𝔭 : t) : I 𝔭.1 ≠ ⊤ := fun h ↦ 𝔭.1.2.1.1.ne_top (top_le_iff.mp (h ▸ hle 𝔭.1))
  refine hasSections_of_isIntegral q π (J := t) (φ := fun 𝔭 ↦ CommRingCat.ofHom (Ideal.Quotient.mk (I 𝔭.1)))
    (fun 𝔭 ↦ RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective) (fun x ↦ ?_) (closedPoint O) (fun 𝔭 ↦ ?_)
    (fun 𝔭 𝔮 ↦ connectedSpace_pullback_quotientSpec _ _ (hne 𝔭) (hne 𝔮)) fun 𝔭 ↦ hs 𝔭.1
  · obtain ⟨𝔭, h𝔭, hx⟩ := ht x
    exact ⟨⟨𝔭, h𝔭⟩, mem_range_quotientSpec _ _ hx⟩
  · exact mem_range_quotientSpec _ _ (le_maximalIdeal (hne 𝔭))

/-- A covering which is isomorphic to a covering with sections through all its points has the same property. -/
lemma hasSections_of_fEt_iso {T : Scheme.{u}} {A B : FEt T} (i : A ≅ B) (h : HasSections A.hom) : HasSections B.hom :=
  h.of_iso ((MorphismProperty.Over.forget _ ⊤ T ⋙ Over.forget T).mapIso i.symm) (MorphismProperty.Over.w i.inv)

section Cover

variable {X S U : Scheme.{u}} (f : X ⟶ S) [Smooth f] (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]

/-- The part over `U` of a strict localization of `X`, seen over the strict localization of `S`. -/
noncomputable abbrev openPartToBase {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X) :
    pullback ξ.fromSpecStrictLocalization j ⟶ Spec (ξ ≫ f).strictLocalization :=
  pullback.fst ξ.fromSpecStrictLocalization j ≫ f.strictLocalizationMap ξ

omit [Smooth f] in
lemma quasiSeparated_openPartToBase {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X) : QuasiSeparated (openPartToBase f j ξ) := by
  have h₁ : IsAffineHom (f.strictLocalizationMap ξ) := isAffineHom_of_isAffine _
  have h₂ : IsSeparated (f.strictLocalizationMap ξ) := inferInstance
  have h₃ : IsSeparated (pullback.fst ξ.fromSpecStrictLocalization j) := inferInstance
  have h₄ : IsSeparated (openPartToBase f j ξ) := inferInstance
  infer_instance

omit [Smooth f] [IsOpenImmersion j] in
lemma quasiCompact_openPartToBase {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X) : QuasiCompact (openPartToBase f j ξ) := by
  have h₁ : QuasiCompact (f.strictLocalizationMap ξ) := inferInstance
  have h₂ : QuasiCompact (pullback.fst ξ.fromSpecStrictLocalization j) := inferInstance
  infer_instance

lemma universallySubmersive_openPartToBase (hU : ∀ s : S, Dense (f.fiberι s ⁻¹' Set.range j)) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X) :
    UniversallySubmersive (openPartToBase f j ξ) := by
  have h₁ : GeometricallyConnected (openPartToBase f j ξ) := geometricallyConnected_fst_strictLocalizationMap ξ f j hU
  have h₂ : Flat (f.strictLocalizationMap ξ) := flat_strictLocalizationMap_of_smooth_opens (W := ⊤) ξ f trivial
  have h₃ : Flat (openPartToBase f j ξ) := inferInstance
  have h₄ := quasiCompact_openPartToBase f j ξ
  exact universallySubmersive_of_geometricallyConnected _

omit [Smooth f] [QuasiCompact j] [IsOpenImmersion j] in
/-- One branch: let `O → A` be a local map of strictly henselian rings, lying over `f : X ⟶ S`, and let `C` be a finite local `O`-algebra with a map `Spec C ⟶ T` over `S`. If the
inverse image of `E` on `U ×_S T` extends to `X ×_S T`, then `E` becomes trivial on the part of `Spec A ×_O Spec C` over `U`. -/
theorem hasSections_of_branch (E : FEt U) {T : Scheme.{u}} (n : T ⟶ S) (E' : FEt (pullback f n))
    (e : (FEt.pullback (pullback.snd j (pullback.fst f n))).obj E' ≅ (FEt.pullback (pullback.fst j (pullback.fst f n))).obj E) {O A : Type u} [CommRing O]
    [IsStrictlyHenselian O] [CommRing A] [IsStrictlyHenselian A] [Algebra O A] [IsLocalHom (algebraMap O A)] (s : Spec (.of O) ⟶ S) (x : Spec (.of A) ⟶ X)
    (σ : Spec (.of A) ⟶ Spec (.of O)) (hσ : Spec.map (CommRingCat.ofHom (algebraMap O A)) = σ) (hσs : σ ≫ s = x ≫ f) (C : Type u) [CommRing C] [IsLocalRing C] [Algebra O C]
    [Module.Finite O C] (τ : Spec (.of C) ⟶ T) (hτ : τ ≫ n = finiteSpec (O := O) C ≫ s) :
    HasSections (pullback.snd E.hom (pullback.fst (pullback.fst x j ≫ σ) (finiteSpec (O := O) C) ≫ pullback.snd x j)) := by
  let γ : Spec (.of C) ⟶ Spec (.of O) := finiteSpec (O := O) C
  let q := pullback.fst x j ≫ σ
  let p₁ : Spec (.of (A ⊗[O] C)) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom)
  let p₂ : Spec (.of (A ⊗[O] C)) ⟶ Spec (.of C) := Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : C →ₐ[O] A ⊗[O] C).toRingHom)
  have hp : p₁ ≫ σ = p₂ ≫ γ := by
    rw [← hσ]
    have h₁ : (pullbackSpecIso O A C).inv ≫ pullback.fst _ _ = p₁ := pullbackSpecIso_inv_fst O A C
    have h₂ : (pullbackSpecIso O A C).inv ≫ pullback.snd _ _ = p₂ := pullbackSpecIso_inv_snd O A C
    rw [← h₁, ← h₂, Category.assoc, Category.assoc, pullback.condition]
  let b : Spec (.of (A ⊗[O] C)) ⟶ pullback f n := pullback.lift (p₁ ≫ x) (p₂ ≫ τ) (by
    rw [Category.assoc, ← hσs, reassoc_of% hp, Category.assoc, hτ])
  have hb : b ≫ pullback.fst f n = p₁ ≫ x := pullback.lift_fst _ _ _
  let W' := pullback q γ
  let a₀ : W' ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap O A))) (Spec.map (CommRingCat.ofHom (algebraMap O C))) :=
    pullback.lift (pullback.fst q γ ≫ pullback.fst x j) (pullback.snd q γ) (by
      rw [hσ, Category.assoc]
      exact pullback.condition)
  let a : W' ⟶ Spec (.of (A ⊗[O] C)) := a₀ ≫ (pullbackSpecIso O A C).hom
  have ha : a ≫ p₁ = pullback.fst q γ ≫ pullback.fst x j := by
    have h₁ : (pullbackSpecIso O A C).hom ≫ p₁ = pullback.fst _ _ := pullbackSpecIso_hom_fst O A C
    rw [Category.assoc, h₁]
    exact pullback.lift_fst _ _ _
  have key : HasSections (pullback.snd ((FEt.pullback b).obj E').hom a) := hasSections_of_fEt_tensorProduct (O := O) C ((FEt.pullback b).obj E') a
  have key' : HasSections (pullback.snd E'.hom (a ≫ b)) := (hasSections_pullback_snd_iff E'.hom b a).1 key
  -- the map to the open part of `X ×_S T`
  let u : W' ⟶ U := pullback.fst q γ ≫ pullback.snd x j
  let r : W' ⟶ pullback j (pullback.fst f n) := pullback.lift u (a ≫ b) (by
    rw [Category.assoc, Category.assoc, hb, reassoc_of% ha, pullback.condition])
  have hr₁ : r ≫ pullback.fst j (pullback.fst f n) = u := pullback.lift_fst _ _ _
  have hr₂ : r ≫ pullback.snd j (pullback.fst f n) = a ≫ b := pullback.lift_snd _ _ _
  rw [← hr₂, ← hasSections_pullback_snd_iff] at key'
  have key'' : HasSections ((FEt.pullback r).obj ((FEt.pullback (pullback.fst j (pullback.fst f n))).obj E)).hom :=
    hasSections_of_fEt_iso ((FEt.pullback r).mapIso e) key'
  have h₁ : HasSections (pullback.snd E.hom (r ≫ pullback.fst j (pullback.fst f n))) := (hasSections_pullback_snd_iff E.hom _ r).1 key''
  rwa [hr₁] at h₁

/-- Let `f : X ⟶ S` be smooth, `U ⊂ X` a quasi-compact open part which is dense in all fibres, and `E` an étale covering of `U`. Let `T ⟶ S` be finite and surjective, and suppose
that the inverse image of `E` on `U ×_S T` extends to an étale covering `E'` of `X ×_S T`. Then `E` is trivial on the part over `U` of every strict localization of `X`: it has
sections through all its points there. -/
theorem hasSections_of_finite_cover (hU : ∀ s : S, Dense (f.fiberι s ⁻¹' Set.range j)) (E : FEt U) {T : Scheme.{u}} (n : T ⟶ S) [IsFinite n] [Surjective n]
    (E' : FEt (pullback f n))
    (e : (FEt.pullback (pullback.snd j (pullback.fst f n))).obj E' ≅ (FEt.pullback (pullback.fst j (pullback.fst f n))).obj E)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X) : HasSections (pullback.snd E.hom (pullback.snd ξ.fromSpecStrictLocalization j)) := by
  have hE₁ : IsFinite E.hom := E.prop.1
  have hE₂ : Etale E.hom := E.prop.2
  let O : CommRingCat.{u} := (ξ ≫ f).strictLocalization
  let A : CommRingCat.{u} := ξ.strictLocalization
  let s : Spec O ⟶ S := (ξ ≫ f).fromSpecStrictLocalization
  let algA : Algebra O A := strictLocalizationAlgebra f ξ
  have hloc : IsLocalHom (algebraMap O A) := isLocalHom_strictLocalizationHom f ξ
  let σ : Spec A ⟶ Spec O := f.strictLocalizationMap ξ
  have hσ : Spec.map (CommRingCat.ofHom (algebraMap O A)) = σ := specMap_strictLocalizationHom f ξ
  have hσs : σ ≫ s = ξ.fromSpecStrictLocalization ≫ f := Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization ξ f
  let q := openPartToBase f j ξ
  have hq₁ : GeometricallyConnected q := geometricallyConnected_fst_strictLocalizationMap ξ f j hU
  have hq₂ : UniversallySubmersive q := universallySubmersive_openPartToBase f j hU ξ
  have hq₃ : QuasiCompact q := quasiCompact_openPartToBase f j ξ
  have hq₄ : QuasiSeparated q := quasiSeparated_openPartToBase f j ξ
  let π := pullback.snd E.hom (pullback.snd ξ.fromSpecStrictLocalization j)
  refine hasSections_of_forall_minimalPrimes q π fun 𝔭 h𝔭 ↦ ?_
  have h𝔭p : 𝔭.IsPrime := h𝔭.1.1
  -- the finite algebra over `O` given by `T`
  let M : Scheme.{u} := pullback n s
  let m : M ⟶ Spec O := pullback.snd n s
  have hm : IsFinite m := inferInstance
  have hMa : IsAffine M := isAffine_of_isAffineHom m
  let C₀ : CommRingCat.{u} := Γ(M, ⊤)
  let ψ : O ⟶ C₀ := Spec.preimage (M.isoSpec.inv ≫ m)
  have hψ : Spec.map ψ = M.isoSpec.inv ≫ m := Spec.map_preimage _
  have hψf : ψ.hom.Finite := by
    have h₁ : IsFinite (Spec.map ψ) := by rw [hψ]; infer_instance
    exact (IsFinite.SpecMap_iff ψ).1 h₁
  have hψs : Surjective (Spec.map ψ) := by rw [hψ]; infer_instance
  obtain ⟨Q₀, hQ₀⟩ := hψs.surj ⟨𝔭, h𝔭p⟩
  let algC₀ : Algebra O C₀ := ψ.hom.toAlgebra
  have hfinC₀ : Module.Finite O C₀ := hψf
  -- a branch of it over `𝔭`
  let C : Type u := C₀ ⧸ Q₀.asIdeal
  have hCd : IsDomain C := inferInstance
  have hfinC : Module.Finite O C := Module.Finite.of_surjective (Ideal.Quotient.mkₐ O Q₀.asIdeal).toLinearMap Ideal.Quotient.mk_surjective
  have hCl : IsLocalRing C := HenselianLocalRing.isLocalRing_of_finite_of_isDomain O C
  have hker : RingHom.ker (algebraMap O C) = 𝔭 := by
    have h₁ : (Spec.map ψ Q₀).asIdeal = 𝔭 := congrArg PrimeSpectrum.asIdeal hQ₀
    rw [← h₁]
    ext x
    change Ideal.Quotient.mk Q₀.asIdeal (ψ.hom x) = 0 ↔ ψ.hom x ∈ Q₀.asIdeal
    exact Ideal.Quotient.eq_zero_iff_mem
  refine hasSections_quotientSpec_of_finite (O := O) C q π 𝔭 hker ?_
  rw [hasSections_pullback_snd_iff]
  -- the map from this branch to `T`
  let γ : Spec (.of C) ⟶ Spec O := finiteSpec (O := O) C
  let τ₀ : Spec (.of C) ⟶ M := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk Q₀.asIdeal)) ≫ M.isoSpec.inv
  have hτ₀ : τ₀ ≫ m = γ := by
    rw [Category.assoc, ← hψ, ← Spec.map_comp]
    rfl
  let τ : Spec (.of C) ⟶ T := τ₀ ≫ pullback.fst n s
  have hτ : τ ≫ n = γ ≫ s := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ s) hτ₀
  exact hasSections_of_branch f j E n E' e (O := O) (A := A) s ξ.fromSpecStrictLocalization σ hσ hσs C τ hτ

end Cover

end SGA.SGA4.ExposeXVI
