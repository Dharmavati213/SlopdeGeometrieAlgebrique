/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.CurveTameFull

/-!
# SGA 1, XIII.2.12 over separably closed fields

Let `k` be a separably closed field, `K` an algebraically closed field which is purely inseparable over `k`, and `e : X' ⟶ X` the base change to `K` of a curve over `k`. The map `e`
is a universal homeomorphism. So `X` and `X'` have the same étale coverings.

* `isEquivalence_fEtPullback_of_flat`: a faithfully flat, quasi-compact, radicial morphism does not change the étale coverings (IX.4.11).
* `isPullback_strictLocalizationMap_of_isPurelyInseparable`: the strict localization of `X'` is the base change of the strict localization of `X`.
* `tameCurveFundamentalGroupStatement_zero`: **XIII.2.12, as SGA states it**, over every separably closed field, in universe `0`.
* `tameCurvePrimeToPStatement_zero`: the form "in other words".
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing PreGaloisCategory
open scoped Pointwise

namespace SGA.SGA1.ExposeXIII

open ExposeV

section Coverings

variable {T T' : Scheme.{u}} (g : T' ⟶ T) [Flat g] [QuasiCompact g] [Surjective g] [UniversallyInjective g]

/-- IX.4.11 for étale coverings: a faithfully flat, quasi-compact, radicial morphism does not change the étale coverings. -/
theorem isEquivalence_fEtPullback_of_flat : (FEt.pullback g).IsEquivalence := by
  have heq : (Scheme.Etale.pullback g).IsEquivalence := ExposeIX.isEquivalence_pullback_etale_of_flat g
  have hff := (Scheme.Etale.pullback g).asEquivalence.fullyFaithfulFunctor
  have hfaith : (FEt.pullback g).Faithful := ⟨fun {E E'} a b hab ↦ by
    let a' : fEtObj E ⟶ fEtObj E' := MorphismProperty.Over.homMk a.left (MorphismProperty.Over.w a)
    let b' : fEtObj E ⟶ fEtObj E' := MorphismProperty.Over.homMk b.left (MorphismProperty.Over.w b)
    have h₁ : (Scheme.Etale.pullback g).map a' = (Scheme.Etale.pullback g).map b' :=
      MorphismProperty.Over.Hom.ext (congrArg (fun r : (FEt.pullback g).obj E ⟶ (FEt.pullback g).obj E' ↦ r.left) hab)
    have h₂ : a' = b' := hff.map_injective h₁
    exact MorphismProperty.Over.Hom.ext (congrArg (fun r : fEtObj E ⟶ fEtObj E' ↦ r.left) h₂)⟩
  have hfull : (FEt.pullback g).Full := ⟨fun {E E'} c ↦ by
    let c' : (Scheme.Etale.pullback g).obj (fEtObj E) ⟶ (Scheme.Etale.pullback g).obj (fEtObj E') := MorphismProperty.Over.homMk c.left (MorphismProperty.Over.w c)
    let a' : fEtObj E ⟶ fEtObj E' := hff.preimage c'
    have ha' : (Scheme.Etale.pullback g).map a' = c' := hff.map_preimage c'
    refine ⟨MorphismProperty.Over.homMk a'.left (MorphismProperty.Over.w a') trivial, MorphismProperty.Over.Hom.ext ?_⟩
    exact congrArg (fun r : (Scheme.Etale.pullback g).obj (fEtObj E) ⟶ (Scheme.Etale.pullback g).obj (fEtObj E') ↦ r.left) ha'⟩
  have hess : (FEt.pullback g).EssSurj := ⟨fun E' ↦ by
    let W : T.Etale := (Scheme.Etale.pullback g).objPreimage (fEtObj E')
    let i : (Scheme.Etale.pullback g).obj W ≅ fEtObj E' := (Scheme.Etale.pullback g).objObjPreimageIso (fEtObj E')
    have hi : i.hom.left ≫ E'.hom = pullback.snd W.hom g := MorphismProperty.Over.w i.hom
    have hil : IsIso i.hom.left := by
      refine ⟨i.inv.left, ?_, ?_⟩
      · exact congrArg (fun r : (Scheme.Etale.pullback g).obj W ⟶ (Scheme.Etale.pullback g).obj W ↦ r.left) i.hom_inv_id
      · exact congrArg (fun r : fEtObj E' ⟶ fEtObj E' ↦ r.left) i.inv_hom_id
    have hfin : IsFinite (pullback.snd W.hom g) := by
      have h₁ : IsFinite E'.hom := E'.prop.1
      rw [← hi]
      exact MorphismProperty.comp_mem _ _ _ (inferInstanceAs (IsFinite i.hom.left)) h₁
    have hWf : IsFinite W.hom := MorphismProperty.of_isPullback_of_descendsAlong (P := @IsFinite) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      (IsPullback.of_hasPullback W.hom g).flip ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hfin
    let E : FEt T := MorphismProperty.Over.mk ⊤ W.hom ⟨hWf, W.prop⟩
    exact ⟨E, ⟨MorphismProperty.Over.isoMk (@asIso _ _ _ _ i.hom.left hil) hi⟩⟩⟩
  exact { }

end Coverings

section Local

variable {k K : Type u} [Field k] [IsSepClosed k] [Field K] [IsSepClosed K] [Algebra k K] [IsPurelyInseparable k K]

omit [IsPurelyInseparable k K] [Algebra k K] [IsSepClosed K] [Field K] in
/-- The strict localizations of the spectrum of a separably closed field are the spectrum. -/
lemma isIso_fromSpecStrictLocalization_of_isSepClosed {Ω : Type u} [Field Ω] (y : Spec (.of Ω) ⟶ Spec (.of k)) : IsIso y.fromSpecStrictLocalization := by
  obtain ⟨α, hα⟩ := Spec.map_surjective y
  have hloc : IsLocalHom α.hom := ⟨fun c hc ↦ by
    by_contra hn
    have h0 : c = 0 := by
      by_contra hne
      exact hn (isUnit_iff_ne_zero.2 hne)
    rw [h0, map_zero] at hc
    exact not_isUnit_zero hc⟩
  have hstrict : IsStrictlyHenselian (CommRingCat.of k) := isStrictlyHenselian_of_isSepClosed k
  have hhens : HenselianLocalRing (CommRingCat.of k) := hstrict.toHenselianLocalRing
  have hsep : IsSepClosed (ResidueField (CommRingCat.of k)) := hstrict.isSepClosed_residueField
  have hy : Spec.map α ≫ 𝟙 _ = y := (Category.comp_id _).trans hα
  obtain ⟨ψ, ⟨hψ₁, hψ₂⟩, -⟩ := y.existsUnique_lift_strictLocalization α (𝟙 _) hy (y.strictLocalizationToField_mem_range_of_isSepClosed α (𝟙 _) hy)
  refine ⟨ψ, ?_, hψ₁⟩
  refine y.eq_id_of_strictLocalization ?_ ?_
  · rw [Category.assoc, hψ₁, Category.comp_id]
  · rw [Scheme.Hom.toSpecStrictLocalization_fromSpecStrictLocalization_assoc]
    exact (congrArg (· ≫ ψ) hα).symm.trans hψ₂

variable {X X' : Scheme.{u}} {f : X ⟶ Spec (.of k)} {f' : X' ⟶ Spec (.of K)} {e : X' ⟶ X} (sq : IsPullback e f' f (Spec.map (CommRingCat.ofHom (algebraMap k K))))

include sq in
/-- The strict localization of the base change to a purely inseparable extension is the base change of the strict localization, over a separably closed field. -/
theorem isPullback_strictLocalizationMap_of_isPurelyInseparable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X') :
    IsPullback (e.strictLocalizationMap x) x.fromSpecStrictLocalization (x ≫ e).fromSpecStrictLocalization e := by
  let ρ : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have hρ : IsIntegralHom ρ := by
    have h₁ : Algebra.IsIntegral k K := inferInstance
    exact (IsIntegralHom.SpecMap_iff).2 (algebraMap_isIntegral_iff.2 h₁)
  have h : (x ≫ f') ≫ ρ = (x ≫ e) ≫ f := by rw [Category.assoc, Category.assoc, sq.w]
  have h₁ := Scheme.Hom.isPullback_strictLocalizationMap sq (Scheme.Hom.isLocallyIntegral_of_isIntegralHom ρ) x h
  have hi₁ := isIso_fromSpecStrictLocalization_of_isSepClosed (x ≫ f')
  have hi₂ := isIso_fromSpecStrictLocalization_of_isSepClosed ((x ≫ e) ≫ f)
  -- the squares of the maps to the schemes
  have e₁ : f'.strictLocalizationMap x ≫ (x ≫ f').fromSpecStrictLocalization = x.fromSpecStrictLocalization ≫ f' :=
    Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization x f'
  have e₂ : f.strictLocalizationMap (x ≫ e) ≫ ((x ≫ e) ≫ f).fromSpecStrictLocalization = (x ≫ e).fromSpecStrictLocalization ≫ f :=
    Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization (x ≫ e) f
  have e₃ : e.strictLocalizationMap x ≫ (x ≫ e).fromSpecStrictLocalization = x.fromSpecStrictLocalization ≫ e :=
    Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization x e
  have hbase : (ρ.strictLocalizationMap (x ≫ f') ≫ (Scheme.Hom.strictLocalizationIsoOfEq h).hom) ≫ ((x ≫ e) ≫ f).fromSpecStrictLocalization =
      (x ≫ f').fromSpecStrictLocalization ≫ ρ := by
    rw [Category.assoc, Scheme.Hom.strictLocalizationIsoOfEq_hom_fromSpecStrictLocalization]
    exact Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization (x ≫ f') ρ
  have h₂ : IsPullback ((x ≫ f').fromSpecStrictLocalization) (ρ.strictLocalizationMap (x ≫ f') ≫ (Scheme.Hom.strictLocalizationIsoOfEq h).hom) ρ
      ((x ≫ e) ≫ f).fromSpecStrictLocalization := IsPullback.of_horiz_isIso ⟨hbase.symm⟩
  have h₃ := h₁.paste_vert h₂.flip
  rw [e₁, e₂] at h₃
  exact (IsPullback.of_bot h₃ e₃ sq)

end Local

section Inertia

open AffineLineChart LoopInertia

/-- The image of an inertia group under a map which is surjective on the fundamental groups of the punctured strict localizations is an inertia group. -/
theorem isInertiaSubgroupAt_map_of_surjective {X X' : Scheme.{u}} {e : X' ⟶ X} {U : X.Opens} {Ω₀ : Type u} [Field Ω₀] [IsSepClosed Ω₀] {xb' : Spec (.of Ω₀) ⟶ X'}
    {xb : Spec (.of Ω₀) ⟶ X} (g : pullback (e ⁻¹ᵁ U).ι xb'.fromSpecStrictLocalization ⟶ pullback U.ι xb.fromSpecStrictLocalization)
    (hg : g ≫ pullback.fst U.ι xb.fromSpecStrictLocalization = pullback.fst _ _ ≫ e ∣_ U)
    (hsurj : ∀ (Ω' : Type u) [Field Ω'] [IsSepClosed Ω'] (η : Spec (.of Ω') ⟶ pullback (e ⁻¹ᵁ U).ι xb'.fromSpecStrictLocalization),
      Function.Surjective (etaleFundamentalGroup.map Ω' g η)) {Ω : Type u} [Field Ω] [IsSepClosed Ω] {ξ' : Spec (.of Ω) ⟶ (e ⁻¹ᵁ U : Scheme.{u})}
    {H' : Subgroup (etaleFundamentalGroup Ω ξ')} (hH' : IsInertiaSubgroupAt (e ⁻¹ᵁ U) xb' ξ' H') :
    IsInertiaSubgroupAt U xb (ξ' ≫ e ∣_ U) (H'.map (etaleFundamentalGroup.map Ω (e ∣_ U) ξ')) := by
  obtain ⟨Ω', i₁, i₂, η, γ, rfl⟩ := hH'
  obtain ⟨γ', hγ'⟩ := exists_map_range_map_comp (pullback.fst (e ⁻¹ᵁ U).ι xb'.fromSpecStrictLocalization) (e ∣_ U) η ξ' γ
  rw [hγ']
  clear hγ'
  revert γ'
  rw [← hg]
  intro γ'
  obtain ⟨γ'', hγ''⟩ := exists_map_range_map_comp g (pullback.fst U.ι xb.fromSpecStrictLocalization) η (η ≫ g) (Iso.refl _)
  refine ⟨Ω', i₁, i₂, η ≫ g, γ''.symm ≪≫ γ', ?_⟩
  have h₁ : ((etaleFundamentalGroup.map Ω' g η).range.map (etaleFundamentalGroup.continuousMulEquivOfPath Ω' Ω' (Iso.refl _)).toMonoidHom) = ⊤ := by
    rw [MonoidHom.range_eq_top.2 (hsurj Ω' η), ← MonoidHom.range_eq_map, MonoidHom.range_eq_top]
    exact (etaleFundamentalGroup.continuousMulEquivOfPath Ω' Ω' _).surjective
  rw [h₁, ← MonoidHom.range_eq_map] at hγ''
  rw [hγ'', map_continuousMulEquivOfPath_trans, Iso.self_symm_id_assoc]

variable {k K : Type u} [Field k] [IsSepClosed k] [Field K] [IsSepClosed K] [Algebra k K] [IsPurelyInseparable k K] {X X' : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {f' : X' ⟶ Spec (.of K)} {e : X' ⟶ X} (sq : IsPullback e f' f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) {U : X.Opens}

include sq in
omit [IsSepClosed k] [IsSepClosed K] in
/-- The base change to a purely inseparable extension is faithfully flat, quasi-compact and radicial. -/
lemma flat_quasiCompact_surjective_universallyInjective : Flat e ∧ QuasiCompact e ∧ Surjective e ∧ UniversallyInjective e := by
  let ρ : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have h₁ : Flat ρ := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat), CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]
    infer_instance
  have h₂ : QuasiCompact ρ := inferInstance
  have h₃ : Surjective ρ := ⟨fun _ ↦ ⟨closedPoint K, Subsingleton.elim (α := PrimeSpectrum k) _ _⟩⟩
  have h₄ : UniversallyInjective ρ := ExposeIX.universallyInjective_specMap_of_isPurelyInseparable k K
  exact ⟨MorphismProperty.of_isPullback sq.flip h₁, MorphismProperty.of_isPullback sq.flip h₂, MorphismProperty.of_isPullback sq.flip h₃,
    MorphismProperty.of_isPullback sq.flip h₄⟩

include sq in
/-- An inertia group of the base change to a purely inseparable extension is an inertia group, if the punctured strict localizations are connected. -/
theorem isInertiaSubgroupAt_map_of_isPurelyInseparable {Ω₀ : Type u} [Field Ω₀] [IsSepClosed Ω₀] {xb' : Spec (.of Ω₀) ⟶ X'}
    [ConnectedSpace ↥(pullback (e ⁻¹ᵁ U).ι xb'.fromSpecStrictLocalization)] {Ω : Type u} [Field Ω] [IsSepClosed Ω] {ξ' : Spec (.of Ω) ⟶ (e ⁻¹ᵁ U : Scheme.{u})}
    {H' : Subgroup (etaleFundamentalGroup Ω ξ')} (hH' : IsInertiaSubgroupAt (e ⁻¹ᵁ U) xb' ξ' H') :
    IsInertiaSubgroupAt U (xb' ≫ e) (ξ' ≫ e ∣_ U) (H'.map (etaleFundamentalGroup.map Ω (e ∣_ U) ξ')) := by
  have h₁ := isPullback_strictLocalizationMap_of_isPurelyInseparable sq xb'
  let s := e.strictLocalizationMap xb'
  have hs : s ≫ (xb' ≫ e).fromSpecStrictLocalization = xb'.fromSpecStrictLocalization ≫ e := h₁.w
  let g : pullback (e ⁻¹ᵁ U).ι xb'.fromSpecStrictLocalization ⟶ pullback U.ι (xb' ≫ e).fromSpecStrictLocalization :=
    pullback.lift (pullback.fst _ _ ≫ e ∣_ U) (pullback.snd _ _ ≫ s) (by
      rw [Category.assoc, Category.assoc, hs, morphismRestrict_ι, pullback.condition_assoc])
  have hg₁ : g ≫ pullback.fst U.ι (xb' ≫ e).fromSpecStrictLocalization = pullback.fst _ _ ≫ e ∣_ U := pullback.lift_fst _ _ _
  have hg₂ : g ≫ pullback.snd U.ι (xb' ≫ e).fromSpecStrictLocalization = pullback.snd _ _ ≫ s := pullback.lift_snd _ _ _
  have h₂ : IsPullback g (pullback.snd (e ⁻¹ᵁ U).ι xb'.fromSpecStrictLocalization) (pullback.snd U.ι (xb' ≫ e).fromSpecStrictLocalization) s := by
    refine IsPullback.of_right (h₁₂ := pullback.fst U.ι (xb' ≫ e).fromSpecStrictLocalization) (h₂₂ := (xb' ≫ e).fromSpecStrictLocalization) (v₁₃ := U.ι) ?_ hg₂
      (IsPullback.of_hasPullback U.ι (xb' ≫ e).fromSpecStrictLocalization)
    rw [hg₁, hs]
    exact (IsPullback.of_hasPullback (e ⁻¹ᵁ U).ι xb'.fromSpecStrictLocalization).paste_horiz (isPullback_morphismRestrict e U)
  obtain ⟨p₁, p₂, p₃, p₄⟩ := flat_quasiCompact_surjective_universallyInjective sq
  have q₁ : Flat s := MorphismProperty.of_isPullback h₁.flip p₁
  have q₂ : QuasiCompact s := MorphismProperty.of_isPullback h₁.flip p₂
  have q₃ : Surjective s := MorphismProperty.of_isPullback h₁.flip p₃
  have q₄ : UniversallyInjective s := MorphismProperty.of_isPullback h₁.flip p₄
  have r₁ : Flat g := MorphismProperty.of_isPullback h₂.flip q₁
  have r₂ : QuasiCompact g := MorphismProperty.of_isPullback h₂.flip q₂
  have r₃ : Surjective g := MorphismProperty.of_isPullback h₂.flip q₃
  have r₄ : UniversallyInjective g := MorphismProperty.of_isPullback h₂.flip q₄
  have hconn : ConnectedSpace ↥(pullback U.ι (xb' ≫ e).fromSpecStrictLocalization) := r₃.surj.connectedSpace g.continuous
  have heq := isEquivalence_fEtPullback_of_flat g
  exact isInertiaSubgroupAt_map_of_surjective g hg₁ (fun Ω' _ _ η ↦ ((bijective_etaleFundamentalGroup_map_iff_isEquivalence g Ω' η).2 heq).2) hH'

end Inertia

section Transport

variable {k k' : Type u} [Field k] [Field k'] {X X' : Scheme.{u}} {f : X ⟶ Spec (.of k)} {f' : X' ⟶ Spec (.of k')} {g n : ℕ} {a : Fin n → X} {a' : Fin n → X'}
  {U : X.Opens} {U' : X'.Opens} {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω'] {ξ : Spec (.of Ω) ⟶ (U : Scheme.{u})}
  {ξ' : Spec (.of Ω') ⟶ (U' : Scheme.{u})}

/-- The conclusion of XIII.2.12 is carried by an isomorphism of fundamental groups which respects the tame fundamental groups and the inertia groups. -/
theorem TameCurveFundamentalGroupConclusion.transport (h : TameCurveFundamentalGroupConclusion f' g n a' U' Ω' ξ') (hk : ringChar k' = ringChar k)
    (E : etaleFundamentalGroup Ω' ξ' ≃ₜ* etaleFundamentalGroup Ω ξ) (hN : ∀ γ, E γ ∈ tameKernel f U ξ ↔ γ ∈ tameKernel f' U' ξ')
    (hI : ∀ (j) (Ω₀ : Type u) [Field Ω₀] [IsSepClosed Ω₀] (xb' : Spec (.of Ω₀) ⟶ X') (H' : Subgroup (etaleFundamentalGroup Ω' ξ')), xb'.imagePoint = a' j →
      IsInertiaSubgroupAt U' xb' ξ' H' → ∃ xb : Spec (.of Ω₀) ⟶ X, xb.imagePoint = a j ∧ IsInertiaSubgroupAt U xb ξ (H'.map (E : _ →* _))) :
    TameCurveFundamentalGroupConclusion f g n a U Ω ξ := by
  obtain ⟨x, y, σ, h₁, h₂, h₃, h₄⟩ := h
  have hNE : (tameKernel f' U' ξ').map (E : _ →* _) = tameKernel f U ξ := by
    ext γ
    constructor
    · rintro ⟨δ, hδ, rfl⟩
      exact (hN δ).2 hδ
    · intro hγ
      refine ⟨E.symm γ, (hN _).1 ?_, E.apply_symm_apply γ⟩
      rw [E.apply_symm_apply]
      exact hγ
  refine ⟨E ∘ x, E ∘ y, E ∘ σ, ?_, ?_, fun j ↦ ?_, fun G _ _ _ hG b c d hw hc ↦ ?_⟩
  · rw [← map_surfaceWord, hN]
    exact h₁
  · have h₅ : (Subgroup.closure (Set.range x ∪ Set.range y ∪ Set.range σ) ⊔ tameKernel f' U' ξ').map (E : _ →* etaleFundamentalGroup Ω ξ) =
        Subgroup.closure (Set.range (E ∘ x) ∪ Set.range (E ∘ y) ∪ Set.range (E ∘ σ)) ⊔ tameKernel f U ξ := by
      rw [Subgroup.map_sup, hNE, MonoidHom.map_closure, Set.image_union, Set.image_union, ← Set.range_comp, ← Set.range_comp, ← Set.range_comp]
      rfl
    rw [← h₅]
    exact E.surjective.denseRange.dense_image E.continuous h₂
  · obtain ⟨Ω₀, _, _, xb', H', hxb', hH', hσ⟩ := h₃ j
    obtain ⟨xb, hxb, hH⟩ := hI j Ω₀ xb' H' hxb' hH'
    refine ⟨Ω₀, inferInstance, inferInstance, xb, _, hxb, hH, ?_⟩
    have e₁ := map_topologicalClosure_of_continuousMulEquiv E (H' ⊔ tameKernel f' U' ξ')
    have e₂ := map_topologicalClosure_of_continuousMulEquiv E (Subgroup.zpowers (σ j) ⊔ tameKernel f' U' ξ')
    rw [Subgroup.map_sup, hNE] at e₁ e₂
    rw [← e₁, hσ, e₂, MonoidHom.map_zpowers]
    rfl
  · rw [← hk] at hG
    obtain ⟨φ, hφ, hx, hy, hσ⟩ := h₄ G hG b c d hw hc
    refine ⟨⟨φ.toMonoidHom.comp E.symm.toMulEquiv.toMonoidHom, φ.continuous_toFun.comp E.symm.continuous⟩, fun γ hγ ↦ ?_, ?_, ?_, ?_⟩
    · have h₅ : E.symm γ ∈ tameKernel f' U' ξ' := by
        rw [← hN, E.apply_symm_apply]
        exact hγ
      exact hφ h₅
    · rw [← hx]
      exact funext fun i ↦ congrArg φ (E.symm_apply_apply (x i))
    · rw [← hy]
      exact funext fun i ↦ congrArg φ (E.symm_apply_apply (y i))
    · rw [← hσ]
      exact funext fun i ↦ congrArg φ (E.symm_apply_apply (σ i))

/-- The conclusion of XIII.2.12 does not depend on the base point. -/
theorem TameCurveFundamentalGroupConclusion.of_path {ζ : Spec (.of Ω') ⟶ (U : Scheme.{u})} (h : TameCurveFundamentalGroupConclusion f g n a U Ω' ζ)
    (δ : etalePaths Ω' Ω ζ ξ) : TameCurveFundamentalGroupConclusion f g n a U Ω ξ := by
  refine h.transport rfl (etaleFundamentalGroup.continuousMulEquivOfPath Ω' Ω δ) (fun γ ↦ ⟨fun hγ ↦ ?_, mem_tameKernel_path δ⟩)
    fun j Ω₀ _ _ xb' H' hxb' hH' ↦ ⟨xb', hxb', hH'.map_path δ⟩
  have h₁ := mem_tameKernel_path δ.symm hγ
  have h₂ : etaleFundamentalGroup.continuousMulEquivOfPath Ω Ω' δ.symm (etaleFundamentalGroup.continuousMulEquivOfPath Ω' Ω δ γ) = γ :=
    (etaleFundamentalGroup.continuousMulEquivOfPath Ω' Ω δ).symm_apply_apply γ
  rwa [h₂] at h₁

end Transport

section Tame

variable {k K : Type u} [Field k] [IsSepClosed k] [Field K] [IsAlgClosed K] [Algebra k K] [IsPurelyInseparable k K] {X X' : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {f' : X' ⟶ Spec (.of K)} {e : X' ⟶ X} (sq : IsPullback e f' f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) {U : X.Opens}
  (hY' : IsNormalCrossingsSupport f' ((e ⁻¹ᵁ U : X'.Opens) : Set X')ᶜ)

omit [IsSepClosed k] [IsAlgClosed K] in
/-- A geometric point of `k` with values in an algebraically closed field is a geometric point of `K`. -/
lemma exists_comp_specMap_eq {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of k)) :
    ∃ s' : Spec (.of Ω) ⟶ Spec (.of K), s' ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)) = s := by
  obtain ⟨c, rfl⟩ := Spec.map_surjective s
  let _ : Algebra k Ω := c.hom.toAlgebra
  let φ : K →ₐ[k] Ω := IsAlgClosed.lift
  refine ⟨Spec.map (CommRingCat.ofHom φ.toRingHom), ?_⟩
  rw [← Spec.map_comp]
  congr 1
  ext x
  exact φ.commutes x

include sq hY' in
omit [IsSepClosed k] [IsAlgClosed K] [IsPurelyInseparable k K] in
/-- The local rings of the geometric fibres at the removed points are discrete valuation rings. -/
lemma exists_isDiscreteValuationRing_of_isPullback {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s' : Spec (.of Ω) ⟶ Spec (.of K))
    (y : ↥(pullback f (s' ≫ Spec.map (CommRingCat.ofHom (algebraMap k K))))) (hy : IsMaximalPointOf ((pullback.fst f _) ⁻¹' (U : Set X)ᶜ) y) :
    ∃ _ : IsDomain ((pullback f (s' ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)))).presheaf.stalk y),
      IsDiscreteValuationRing ((pullback f (s' ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)))).presheaf.stalk y) := by
  obtain ⟨θ, hθ, hθ₁, hθ₂⟩ := exists_isIso_fibre sq s'
  have hpt (z : ↥(pullback f (s' ≫ Spec.map (CommRingCat.ofHom (algebraMap k K))))) : e (pullback.fst f' s' (θ z)) = pullback.fst f _ z := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hθ₁]
  have hinv (z) : inv θ (θ z) = z := by
    rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id]
    rfl
  have hinv' (z) : θ (inv θ z) = z := by
    rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
    rfl
  have hmax : θ y ∈ (pullback.fst f' s') ⁻¹' ((e ⁻¹ᵁ U : X'.Opens) : Set X')ᶜ := by
    change ¬ e (pullback.fst f' s' (θ y)) ∈ U
    rw [hpt]
    exact hy.1
  obtain ⟨hdom, hdvr⟩ := normalCrossingsLocalRingStatement f' _ hY' Ω s' (θ y) hmax fun z hz hzy ↦ by
    have h₁ : inv θ z = y := by
      refine hy.2 _ ?_ ?_
      · change ¬ pullback.fst f _ (inv θ z) ∈ U
        rw [← hpt, hinv']
        exact hz
      · have h₂ := hzy.map (inv θ).continuous
        rwa [hinv] at h₂
    rw [← hinv' z, h₁]
  have h₃ := isDiscreteValuationRing_stalk_of_etale (inv θ) (θ y)
  rwa [hinv] at h₃

include sq hY' in
omit [IsSepClosed k] [IsAlgClosed K] in
/-- A covering of `U` is tame relative to `k` if and only if its base change is tame relative to `K`. -/
theorem isTamelyRamifiedCovering_iff_of_isPurelyInseparable (E : FEt (U : Scheme.{u})) :
    IsTamelyRamifiedCovering f (U : Set X)ᶜ U (fEtObj E) ↔
      IsTamelyRamifiedCovering f' ((e ⁻¹ᵁ U : X'.Opens) : Set X')ᶜ (e ⁻¹ᵁ U) (fEtObj ((FEt.pullback (e ∣_ U)).obj E)) := by
  let i := Scheme.etalePullbackYonedaIso (e ∣_ U) (fEtObj E) ≪≫ (Scheme.etaleYoneda _).mapIso (fEtObjPullbackIso (e ∣_ U) E)
  have hdvr' (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of K)) (y : ↥(pullback f' s))
      (hy : IsMaximalPointOf ((pullback.fst f' s) ⁻¹' ((e ⁻¹ᵁ U : X'.Opens) : Set X')ᶜ) y) :=
    normalCrossingsLocalRingStatement f' _ hY' Ω s y hy.1 hy.2
  have hdvr (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of k)) (y : ↥(pullback f s)) (hy : IsMaximalPointOf ((pullback.fst f s) ⁻¹' (U : Set X)ᶜ) y) :
      ∃ _ : IsDomain ((pullback f s).presheaf.stalk y), IsDiscreteValuationRing ((pullback f s).presheaf.stalk y) := by
    obtain ⟨s', rfl⟩ := exists_comp_specMap_eq (K := K) s
    exact exists_isDiscreteValuationRing_of_isPullback sq hY' s' y hy
  constructor
  · intro hE
    have w : e ≫ f = f' ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)) := sq.w
    have hflat (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of K)) : Flat (changeOfBaseFibreMap e (Spec.map (CommRingCat.ofHom (algebraMap k K))) w s) := by
      have key : ∀ (p' : X' ⟶ Spec (.of K)) (e' : X' ⟶ X) (_ : p' = 𝟙 X' ≫ f') (_ : e' = 𝟙 X' ≫ e) (w' : e' ≫ f = p' ≫ Spec.map (CommRingCat.ofHom (algebraMap k K))),
          Flat (changeOfBaseFibreMap (p' := p') e' (Spec.map (CommRingCat.ofHom (algebraMap k K))) w' s) := by
        rintro _ _ rfl rfl w'
        exact flat_changeOfBaseFibreMap sq (𝟙 X') w' s
      exact key f' e (Category.id_comp f').symm (Category.id_comp e).symm w
    exact (IsTamelyRamifiedSheaf.of_flat hdvr hdvr' hE w hflat rfl (e ∣_ U) (morphismRestrict_ι e U)).of_iso i
  · intro hE Ω _ _ s
    obtain ⟨s', rfl⟩ := exists_comp_specMap_eq (K := K) s
    exact isTamelyRamifiedSheafAt_of_isPullback sq s' (fun y hy ↦ hdvr Ω _ y hy) (fun y hy ↦ hdvr' Ω s' y hy) ((hE Ω s').of_iso i.symm)

include sq hY' in
omit [IsSepClosed k] in
/-- The base change to `K` does not change the tame fundamental group. -/
theorem mem_tameKernel_iff_of_isPurelyInseparable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ (e ⁻¹ᵁ U : Scheme.{u})) (γ : etaleFundamentalGroup Ω ξ) :
    etaleFundamentalGroup.map Ω (e ∣_ U) ξ γ ∈ tameKernel f U (ξ ≫ e ∣_ U) ↔ γ ∈ tameKernel f' (e ⁻¹ᵁ U) ξ := by
  obtain ⟨p₁, p₂, p₃, p₄⟩ := flat_quasiCompact_surjective_universallyInjective sq
  have hsq := isPullback_morphismRestrict e U
  have q₁ : Flat (e ∣_ U) := MorphismProperty.of_isPullback hsq.flip p₁
  have q₂ : QuasiCompact (e ∣_ U) := MorphismProperty.of_isPullback hsq.flip p₂
  have q₃ : Surjective (e ∣_ U) := MorphismProperty.of_isPullback hsq.flip p₃
  have q₄ : UniversallyInjective (e ∣_ U) := MorphismProperty.of_isPullback hsq.flip p₄
  have heq := isEquivalence_fEtPullback_of_flat (e ∣_ U)
  let H := FEt.pullback (e ∣_ U)
  let u := fiberPullbackIso (e ∣_ U) ξ
  constructor
  · intro hγ
    rw [tameKernel]
    simp only [Subgroup.mem_iInf]
    intro E' hE' z
    -- the covering comes from `U`
    let E := H.objPreimage E'
    let i : H.obj E ≅ E' := H.objObjPreimageIso E'
    have hE : IsTamelyRamifiedCovering f (U : Set X)ᶜ U (fEtObj E) := by
      rw [isTamelyRamifiedCovering_iff_of_isPurelyInseparable sq hY']
      let i' : fEtObj (H.obj E) ≅ fEtObj E' := MorphismProperty.Over.isoMk (@asIso _ _ _ _ i.hom.left ⟨i.inv.left,
        congrArg (fun r : H.obj E ⟶ H.obj E ↦ r.left) i.hom_inv_id, congrArg (fun r : E' ⟶ E' ↦ r.left) i.inv_hom_id⟩) (MorphismProperty.Over.w i.hom)
      exact IsTamelyRamifiedSheaf.of_iso ((Scheme.etaleYoneda _).mapIso i'.symm) hE'
    have hfix (w : (FEt.fiber Ω ξ).obj (H.obj E)) : γ • w = w := by
      refine (fiberEquiv H u E).injective ?_
      have h₁ : etaleFundamentalGroup.map Ω (e ∣_ U) ξ γ • fiberEquiv H u E w = fiberEquiv H u E w := tameKernel_le_stabilizer f U _ E hE _ hγ
      exact (fiberEquiv_smul H u γ w).trans h₁
    have h₂ : (FEt.fiber Ω ξ).map i.hom ((FEt.fiber Ω ξ).map i.inv z) = z := FintypeCat.inv_hom_id_apply ((FEt.fiber Ω ξ).mapIso i) z
    rw [MulAction.mem_stabilizer_iff, ← h₂]
    exact (mulAction_naturality (FEt.fiber Ω ξ) γ i.hom _).trans (congrArg _ (hfix _))
  · intro hγ
    rw [tameKernel]
    simp only [Subgroup.mem_iInf]
    intro E hE z
    obtain ⟨w, rfl⟩ := (fiberEquiv H u E).surjective z
    have h₁ : γ • w = w := tameKernel_le_stabilizer f' (e ⁻¹ᵁ U) ξ _ ((isTamelyRamifiedCovering_iff_of_isPurelyInseparable sq hY' E).1 hE) w hγ
    exact (fiberEquiv_smul H u γ w).symm.trans (congrArg _ h₁)

end Tame

section Main

/-- **XIII.2.12, as SGA states it**, over a separably closed field: let `X` be a proper smooth connected curve of genus `g` over a separably closed field `k` of characteristic `p ≥ 0`,
let `a₁, …, aₙ` be distinct closed points, and `U = X ∖ {a₁, …, aₙ}`. The tame fundamental group of `U` is topologically generated by elements `xᵢ, yᵢ, σⱼ` with the relation
`∏ [xᵢ, yᵢ] ∏ σⱼ = 1`, such that `σⱼ` generates an inertia group at `aⱼ`. Elements `x'ᵢ, y'ᵢ, σ'ⱼ` with this relation in a finite group of order prime to `p` are the images of
`xᵢ, yᵢ, σⱼ` by a homomorphism of the tame fundamental group. The only difference from SGA: universe `0`. -/
theorem tameCurveFundamentalGroupStatement_zero : TameCurveFundamentalGroupStatement.{0} := by
  intro k _ _ X f _ _ _ g n hg a ha hac U hU Ω _ _ ξ
  change TameCurveFundamentalGroupConclusion f g n a U Ω ξ
  obtain ⟨p, hpk⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hp | rfl
  swap
  · have : CharZero k := CharP.charP_to_charZero k
    have : IsAlgClosed k := inferInstance
    exact tameCurveFundamentalGroupConclusion_of_isAlgClosed k X f g n hg a ha hac U hU Ω ξ
  -- the base change to the algebraic closure
  let K := AlgebraicClosure k
  have hKp : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have hins : IsPurelyInseparable k K := inferInstance
  let ρ : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let e := pullback.fst f ρ
  let f' := pullback.snd f ρ
  have sq : IsPullback e f' f ρ := IsPullback.of_hasPullback f ρ
  have hf' : SmoothOfRelativeDimension 1 f' := ExposeX.smoothOfRelativeDimension_baseChange 1 sq ‹_›
  obtain ⟨p₁, p₂, p₃, p₄⟩ := flat_quasiCompact_surjective_universallyInjective sq
  have hρint : IsIntegralHom ρ := by
    have h₁ : Algebra.IsIntegral k K := inferInstance
    exact (IsIntegralHom.SpecMap_iff).2 (algebraMap_isIntegral_iff.2 h₁)
  have heint : IsIntegralHom e := MorphismProperty.of_isPullback sq.flip hρint
  have hbij : Function.Bijective e := ⟨e.injective, p₃.surj⟩
  have hcl : IsClosedMap e := e.isClosedMap
  let θ : ↥(pullback f ρ) ≃ₜ X := (Equiv.ofBijective e hbij).toHomeomorphOfContinuousClosed e.continuous hcl
  have hc : ConnectedSpace ↥(pullback f ρ) := θ.symm.surjective.connectedSpace θ.symm.continuous
  let a' (j) : ↥(pullback f ρ) := θ.symm (a j)
  have ha' (j) : e (a' j) = a j := θ.apply_symm_apply (a j)
  have ha'inj : Function.Injective a' := fun i j hij ↦ ha (θ.symm.injective hij)
  have ha'c (j) : IsClosed {a' j} := by
    have h₁ : ({a' j} : Set ↥(pullback f ρ)) = e ⁻¹' {a j} := by
      ext z
      rw [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_singleton_iff, ← ha' j]
      exact ⟨fun h ↦ congrArg e h, fun h ↦ hbij.1 h⟩
    rw [h₁]
    exact (hac j).preimage e.continuous
  let U' := e ⁻¹ᵁ U
  have hU' : (U' : Set ↥(pullback f ρ)) = (Set.range a')ᶜ := by
    ext z
    change e z ∈ (U : Set X) ↔ _
    rw [hU, Set.mem_compl_iff, Set.mem_compl_iff, not_iff_not]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, hbij.1 ((ha' j).trans hj)⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j, (ha' j).symm⟩
  have hg' : f'.genus = g := by
    rw [← hg, Scheme.Hom.genus_eq_stacks, Scheme.Hom.genus_eq_stacks]
    exact AlgebraicGeometry.genus_baseChange k K e f' f sq
  -- a geometric point of the base change
  obtain ⟨z, hz⟩ := p₃.surj (ξ (closedPoint Ω)).1
  have hzU : z ∈ U' := by
    change e z ∈ U
    rw [hz]
    exact (ξ (closedPoint Ω)).2
  let ξ' := geometricPointAt (U' : Scheme.{0}) ⟨z, hzU⟩
  obtain ⟨hY', h⟩ := isNormalCrossingsSupport_and_tameCurveFundamentalGroupConclusion K p hp (pullback f ρ) f' g n hg' a' ha'inj ha'c U' hU' _ ξ'
  -- connectedness
  have hsm : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have hsm' : Smooth f' := SmoothOfRelativeDimension.smooth 1 f'
  obtain ⟨hint, -⟩ := isIntegral_and_isNormalScheme_of_smooth_field f
  obtain ⟨hint', -⟩ := isIntegral_and_isNormalScheme_of_smooth_field f'
  have hne : Nonempty (U : Scheme.{0}) := ⟨ξ (closedPoint Ω)⟩
  have hne' : Nonempty (U' : Scheme.{0}) := ⟨⟨z, hzU⟩⟩
  have hUi : IsIntegral (U : Scheme.{0}) := isIntegral_of_isOpenImmersion U.ι
  have hUi' : IsIntegral (U' : Scheme.{0}) := isIntegral_of_isOpenImmersion U'.ι
  have hUc : ConnectedSpace (U : Scheme.{0}) := inferInstance
  have hUc' : ConnectedSpace (U' : Scheme.{0}) := inferInstance
  -- the isomorphism of fundamental groups
  have hsq := isPullback_morphismRestrict e U
  have q₁ : Flat (e ∣_ U) := MorphismProperty.of_isPullback hsq.flip p₁
  have q₂ : QuasiCompact (e ∣_ U) := MorphismProperty.of_isPullback hsq.flip p₂
  have q₃ : Surjective (e ∣_ U) := MorphismProperty.of_isPullback hsq.flip p₃
  have q₄ : UniversallyInjective (e ∣_ U) := MorphismProperty.of_isPullback hsq.flip p₄
  have heq := isEquivalence_fEtPullback_of_flat (e ∣_ U)
  have hb := (bijective_etaleFundamentalGroup_map_iff_isEquivalence (e ∣_ U) _ ξ').mpr heq
  have hφ := etaleFundamentalGroup.continuous_map _ (e ∣_ U) ξ'
  let E₀ := Equiv.ofBijective (etaleFundamentalGroup.map _ (e ∣_ U) ξ') hb
  let E : etaleFundamentalGroup _ ξ' ≃ₜ* etaleFundamentalGroup _ (ξ' ≫ e ∣_ U) :=
    { toMulEquiv := MulEquiv.ofBijective (etaleFundamentalGroup.map _ (e ∣_ U) ξ') hb
      continuous_toFun := hφ
      continuous_invFun := (hφ.homeoOfEquivCompactToT2 (f := E₀)).symm.continuous }
  have hring : ringChar K = ringChar k := (Algebra.ringChar_eq k K).symm
  have h₁ : TameCurveFundamentalGroupConclusion f g n a U _ (ξ' ≫ e ∣_ U) := by
    refine h.transport hring E (fun γ ↦ mem_tameKernel_iff_of_isPurelyInseparable sq hY' ξ' γ) fun j Ω₀ _ _ xb' H' hxb' hH' ↦ ⟨xb' ≫ e, ?_, ?_⟩
    · rw [Scheme.Hom.imagePoint_comp, hxb', ha']
    · -- the punctured strict localization is connected
      obtain ⟨x, hxf, hxa⟩ := exists_section_of_isClosed f' (a' j) (ha'c j)
      have hcl' : IsClosed ({xb'.imagePoint} : Set ↥(pullback f ρ)) := by
        rw [hxb']
        exact ha'c j
      obtain ⟨hdom, hdvr⟩ := isDiscreteValuationRing_stalk_of_smooth f' xb'.imagePoint hcl'
      have hT : ConnectedSpace ↥(pullback U'.ι xb'.fromSpecStrictLocalization) := by
        have hOdom := isDomain_strictLocalization_of_isDiscreteValuationRing xb'
        have hopen : IsOpenImmersion (pullback.snd U'.ι xb'.fromSpecStrictLocalization) := inferInstance
        have hint₁ : IsIntegral (Spec xb'.strictLocalization) := inferInstance
        have hne₁ : Nonempty ↥(pullback U'.ι xb'.fromSpecStrictLocalization) :=
          nonempty_pullback_fromSpecStrictLocalization U' ⟨z, hzU⟩ xb'
        have hint₂ : IsIntegral (pullback U'.ι xb'.fromSpecStrictLocalization) := isIntegral_of_isOpenImmersion (pullback.snd U'.ι xb'.fromSpecStrictLocalization)
        infer_instance
      exact isInertiaSubgroupAt_map_of_isPurelyInseparable sq hH'
  obtain ⟨δ⟩ := etalePaths.nonempty _ Ω (ξ' ≫ e ∣_ U) ξ
  exact h₁.of_path δ

/-- **XIII.2.12, "in other words"**, over a separably closed field: `π₁^{p'}(U)` is the pro-`p'` group with generators `xᵢ, yᵢ, σⱼ` and the only relation `∏ [xᵢ, yᵢ] ∏ σⱼ = 1`, and
`σⱼ` generates an inertia group at `aⱼ`. Universe `0`. -/
theorem tameCurvePrimeToPStatement_zero : TameCurvePrimeToPStatement.{0} :=
  tameCurvePrimeToPStatement_of_tameCurveFundamentalGroupStatement' tameCurveFundamentalGroupStatement_zero

end Main

end SGA.SGA1.ExposeXIII
