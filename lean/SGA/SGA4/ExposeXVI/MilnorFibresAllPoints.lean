/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.WeaklyEtaleBaseChange
import SGA.SGA4.ExposeXV.LocalAsphericity
import SGA.SGA4.ExposeXVI.FieldExtensionCohomology

/-!
# Milnor fibres at all geometric points

Let `L` be a set of primes.

* `isOneAspherical_of_isPullback_field`: let `k ⊂ K` be separably closed fields in which the primes of `L` are invertible. If a quasi-compact and quasi-separated scheme
  over `k` is `1`-aspherical for `L`, this is still true over `K`. (SGA 4 XVI 1.6.)
* `isOneAspherical_milnorFibre_of_isLocallyOneAspherical`: SGA 4 XV 1.11 defines "locally `1`-aspherical" with the Milnor fibres at algebraic geometric points. If the primes
  of `L` are invertible, the Milnor fibres at all geometric points are then `1`-aspherical.
* `isUniversallyLocallyZeroAcyclic_strictLocalizationMap`: the maps of strict localizations given by a universally locally `0`-acyclic morphism are universally locally
  `0`-acyclic.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme (locConstGroup isSheaf_locConstGroup locConstConstantGroup)
open AlgebraicGeometry.Scheme.Hom (strictLocalizationIsoOfEq)
open SGA.SGA1
open SGA.SGA1.ExposeXIII hiding FundamentalGroup

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA4.ExposeXVI

/-- A finite `L`-group is an `L'`-group, if `L` is contained in `L'`. -/
lemma isLGroup_mono {L L' : Set ℕ} (h : L ⊆ L') {C : Type*} [Group C] (hC : IsLGroup L C) : IsLGroup L' C :=
  ⟨hC.1, fun p hp hd ↦ h (hC.2 p hp hd)⟩

/-- XVI.1.6: let `k ⊂ K` be separably closed fields, and `M` a quasi-compact and quasi-separated scheme over `k`. If `M` is `1`-aspherical for a set `L` of primes which are
invertible in `k`, then `M_K` is `1`-aspherical for `L`. -/
theorem isOneAspherical_of_isPullback_field {k K : Type u} [Field k] [IsSepClosed k] [Field K] [IsSepClosed K] [Algebra k K] {M M' : Scheme.{u}} [CompactSpace M]
    [QuasiSeparatedSpace M] {f : M ⟶ Spec (.of k)} {h : M' ⟶ M} {f' : M' ⟶ Spec (.of K)}
    (hsq : IsPullback h f' f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) {L : Set ℕ} (hL : L ⊆ primesInvertibleOn (Spec (.of k)))
    (hM : IsOneAspherical L M) : IsOneAspherical L M' := by
  have hMc := hM.connectedSpace
  have hgc : GeometricallyConnected f := geometricallyConnected_of_isSepClosed f
  have hconn : ConnectedSpace M' := GeometricallyConnected.geometrically_connectedSpace (f := f) _ _ _ hsq
  refine isOneAspherical_of_forall_torsor fun C _ hC P' ↦ ?_
  obtain ⟨P, Θ, -⟩ := exists_torsor_fieldExtension hsq (isSheaf_locConstGroup M C) (isSheaf_locConstGroup M' C) (isInverseImage_lcMap (C := C) h)
    (isGroupMap_lcMap (C := C) h)
    (isIndLGroupSheaf_of_constantGroup (isSheaf_locConstGroup M C) (locConstConstantGroup M C) (isLGroup_mono hL hC).isIndLGroup) P'
  obtain ⟨x⟩ := nonempty_section_of_isOneAspherical (isSheaf_locConstGroup M C) (locConstConstantGroup M C) hC hM P
  exact ⟨Θ.app (W := Scheme.Etale.top M) (V := Scheme.Etale.top M') h ((Category.comp_id h).trans (Category.id_comp h).symm) x⟩

/-- A geometric point factors through an algebraic geometric point. -/
theorem exists_algebraicPoint_factor {T : Scheme.{u}} {K : Type u} [Field K] [IsSepClosed K] (t : Spec (.of K) ⟶ T) :
    ∃ (K₀ : Type u) (_ : Field K₀) (_ : IsSepClosed K₀) (_ : Algebra K₀ K) (t₀ : Spec (.of K₀) ⟶ T), t₀.IsAlgebraicPoint ∧
      Spec.map (CommRingCat.ofHom (algebraMap K₀ K)) ≫ t₀ = t := by
  obtain ⟨⟨b, φ⟩, rfl⟩ := (Scheme.SpecToEquivOfField K T).symm.surjective t
  let κ := T.residueField b
  let _ : Algebra κ K := φ.hom.toAlgebra
  let K₀ := separableClosure κ K
  have hsep : IsSepClosed K₀ := (separableClosure.isSepClosure κ K).sep_closed
  let t₀ : Spec (.of K₀) ⟶ T := (Scheme.SpecToEquivOfField K₀ T).symm ⟨b, CommRingCat.ofHom (algebraMap κ K₀)⟩
  refine ⟨K₀, inferInstance, hsep, inferInstance, t₀, ?_, ?_⟩
  · exact Scheme.isAlgebraicPoint_SpecToEquivOfField_symm b _ (Algebra.IsIntegral.isIntegral (R := κ) (A := K₀))
  · simp only [t₀, Scheme.SpecToEquivOfField, Equiv.coe_fn_symm_mk, ← Category.assoc, ← Spec.map_comp]
    congr 2

/-- If `g` is locally `1`-aspherical for a set `L` of primes which are invertible on the strict localization of the target, then its Milnor fibres at all geometric points,
algebraic or not, are `1`-aspherical for `L`. -/
theorem isOneAspherical_milnorFibre_of_isLocallyOneAspherical {Y Y' : Scheme.{u}} {g : Y' ⟶ Y} {L : Set ℕ} (hg : IsLocallyOneAspherical L g) {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ Y') (hL : ∀ ℓ ∈ L, ℓ.Prime ∧ IsUnit (ℓ : (y ≫ g).strictLocalization)) (K : Type u) [Field K] [IsSepClosed K]
    (t : Spec (.of K) ⟶ Spec (y ≫ g).strictLocalization) : IsOneAspherical L (pullback (g.strictLocalizationMap y) t) := by
  obtain ⟨K₀, _, _, _, t₀, ht₀, ht⟩ := exists_algebraicPoint_factor t
  have hsq := Scheme.isPullback_pullbackMap (g.strictLocalizationMap y) t t₀ _ ht
  have hcomp : CompactSpace ↥(pullback (g.strictLocalizationMap y) t₀ : Scheme.{u}) := inferInstance
  have hqs : QuasiSeparatedSpace ↥(pullback (g.strictLocalizationMap y) t₀ : Scheme.{u}) := inferInstance
  refine isOneAspherical_of_isPullback_field hsq (fun ℓ hℓ ↦ ?_) (hg Ω y K₀ t₀ ht₀)
  rw [primesInvertibleOn_spec_field]
  refine ⟨(hL ℓ hℓ).1, fun hc ↦ ?_⟩
  obtain ⟨κ, rfl⟩ := Spec.map_surjective t₀
  have h₁ : IsUnit (κ.hom (ℓ : (y ≫ g).strictLocalization)) := (hL ℓ hℓ).2.map κ.hom
  rw [map_natCast] at h₁
  exact h₁.ne_zero ((ringChar.spec K₀ ℓ).2 (hc ▸ dvd_rfl))

/-- The composite of a weakly étale morphism and of a locally acyclic morphism is locally acyclic. -/
theorem isLocallyAcyclicFor_weaklyEtale_comp {P : ObjectProperty Scheme.{u}} [P.IsClosedUnderIsomorphisms] {X' X S : Scheme.{u}} (w : X' ⟶ X) [WeaklyEtale w]
    (s : X ⟶ S) (hs : s.IsLocallyAcyclicFor P) : (w ≫ s).IsLocallyAcyclicFor P := by
  intro Ω _ _ x K _ _ t ht
  have hw := w.isIso_strictLocalizationMap_of_weaklyEtale x
  let e := strictLocalizationIsoOfEq (Category.assoc x w s)
  have h₁ : (w ≫ s).strictLocalizationMap x = w.strictLocalizationMap x ≫ s.strictLocalizationMap (x ≫ w) ≫ e.hom := s.strictLocalizationMap_comp w x
  have h₂ : (t ≫ e.inv).IsAlgebraicPoint := isAlgebraicPoint_comp_isIntegralHom ht e.inv
  have h₃ := hs Ω (x ≫ w) K (t ≫ e.inv) h₂
  have h₄ : IsPullback (pullback.fst (s.strictLocalizationMap (x ≫ w)) (t ≫ e.inv) ≫ inv (w.strictLocalizationMap x))
      (pullback.snd (s.strictLocalizationMap (x ≫ w)) (t ≫ e.inv)) ((w ≫ s).strictLocalizationMap x) t := by
    refine IsPullback.of_iso (IsPullback.of_hasPullback (s.strictLocalizationMap (x ≫ w)) (t ≫ e.inv)) (Iso.refl _) (asIso (w.strictLocalizationMap x)).symm (Iso.refl _) e
      ?_ ?_ ?_ ?_
    · simp
    · simp
    · rw [h₁]
      simp
    · simp
  exact P.prop_of_iso h₄.isoPullback h₃

/-- If `g : Y' ⟶ Y` is universally locally `0`-acyclic, then the map of strict localizations at a geometric point of `Y'` is universally locally `0`-acyclic. -/
theorem isUniversallyLocallyZeroAcyclic_strictLocalizationMap {Y Y' : Scheme.{u}} {g : Y' ⟶ Y} (hg : g.IsUniversallyLocallyZeroAcyclic) {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ Y') : (g.strictLocalizationMap y).IsUniversallyLocallyZeroAcyclic := by
  intro T T' b b' σ' hsq
  -- `T'` is weakly étale over `T ×_Y Y'`
  let o := (y ≫ g).fromSpecStrictLocalization
  let o' := y.fromSpecStrictLocalization
  have ho : g.strictLocalizationMap y ≫ o = o' ≫ g := Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization y g
  have hwo : WeaklyEtale o := Scheme.Hom.weaklyEtale_fromSpecStrictLocalization (y ≫ g)
  have hwo' : WeaklyEtale o' := Scheme.Hom.weaklyEtale_fromSpecStrictLocalization y
  let w₀ : Spec y.strictLocalization ⟶ pullback g o := pullback.lift o' (g.strictLocalizationMap y) ho.symm
  have hw₀ : WeaklyEtale w₀ := by
    have : WeaklyEtale (w₀ ≫ pullback.fst g o) := by
      rw [pullback.lift_fst]
      exact hwo'
    exact WeaklyEtale.of_comp w₀ (pullback.fst g o)
  have hw₀s : w₀ ≫ pullback.snd g o = g.strictLocalizationMap y := pullback.lift_snd _ _ _
  let s₁ := pullback.snd (pullback.snd g o) b
  have hs₁ : IsPullback (pullback.fst (pullback.snd g o) b) s₁ (pullback.snd g o) b := .of_hasPullback _ _
  let w : T' ⟶ pullback (pullback.snd g o) b := hs₁.lift (b' ≫ w₀) σ' (by rw [Category.assoc, hw₀s, hsq.w])
  have hws : w ≫ s₁ = σ' := hs₁.lift_snd _ _ _
  have hwpb : IsPullback b' w w₀ (pullback.fst (pullback.snd g o) b) := by
    refine IsPullback.of_bot (v₂₁ := s₁) (v₂₂ := pullback.snd g o) (h₃₁ := b) ?_ (hs₁.lift_fst _ _ _).symm hs₁
    rw [hws, hw₀s]
    exact hsq
  have hw : WeaklyEtale w := MorphismProperty.of_isPullback hwpb inferInstance
  have hs₂ : IsPullback (pullback.fst (pullback.snd g o) b ≫ pullback.fst g o) s₁ g (b ≫ o) :=
    hs₁.paste_horiz (IsPullback.of_hasPullback g o)
  rw [← hws]
  exact isLocallyAcyclicFor_weaklyEtale_comp w s₁ (hg (b ≫ o) _ s₁ hs₂)

end SGA.SGA4.ExposeXVI
