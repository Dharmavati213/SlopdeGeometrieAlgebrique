/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.StrictLocalizationIntegral
import SGA.SGA1.ExposeV.QuotientResidueField
import SGA.SGA1.ExposeXIII.SpecializationSections

/-!
# SGA 1, Exposé XIII, 1.14: local acyclicity after an integral change of base

In XIII 1.14, SGA assumes that `f : X ⟶ S` is locally `0`-acyclic. The proof (SGA 4 XVI 2.3) uses the local acyclicity of `f` over a normal strictly
local scheme `S'`, which is integral over a strict localization of `S`.

* `isLocallyAcyclicFor_of_isPullback`: a base change of a locally acyclic morphism along `g : S' ⟶ S` is locally acyclic, if `g` is integral, or weakly
  étale, or a composite of such morphisms (SGA 4 XV 1.10). The two morphisms have the same Milnor fibres.
* `exists_normal_strictlyHenselian_isLocallyIntegral`: the normal strictly local scheme `S'`, with this property of `S' ⟶ S`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Acyclic

/-- A geometric point given by an integral extension of a residue field is algebraic. -/
lemma isAlgebraicPoint_of_eq {T : Scheme.{u}} {K : Type u} [Field K] {t : Spec (.of K) ⟶ T} {x : T} (e : T.residueField x ⟶ .of K)
    (he : e.hom.IsIntegral) (h : Spec.map e ≫ T.fromSpecResidueField x = t) : t.IsAlgebraicPoint := by
  have hx : x = t.imagePoint := by
    rw [← t.apply_eq_imagePoint (closedPoint K), ← h, Scheme.Hom.comp_apply]
    exact (Scheme.fromSpecResidueField_apply _ _).symm
  subst hx
  have h₁ : e = t.residueFieldEmbedding := by
    apply Spec.map_injective
    rw [← cancel_mono (T.fromSpecResidueField t.imagePoint), h, t.fromSpecResidueField_eq]
  rw [h₁] at he
  exact he

/-- Composing an algebraic geometric point with an integral morphism gives an algebraic geometric point. -/
lemma isAlgebraicPoint_comp_isIntegralHom {T T' : Scheme.{u}} {K : Type u} [Field K] {t : Spec (.of K) ⟶ T'} (ht : t.IsAlgebraicPoint) (b : T' ⟶ T)
    [IsIntegralHom b] : (t ≫ b).IsAlgebraicPoint := by
  refine isAlgebraicPoint_of_eq (b.residueFieldMap t.imagePoint ≫ t.residueFieldEmbedding) ?_ ?_
  · exact RingHom.IsIntegral.trans _ _ (ExposeV.isIntegral_residueFieldMap b t.imagePoint).isIntegral ht
  · rw [Spec.map_comp, Category.assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, ← Category.assoc, t.fromSpecResidueField_eq]

variable {X S X' S' : Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S} {g' : X' ⟶ X} {f' : X' ⟶ S'}

/-- SGA 4 XV 1.10, in the form used in XIII 1.14: let `f` be locally acyclic for `P`, and let `g : S' ⟶ S` be a morphism which gives integral maps between
strict localizations, for instance an integral morphism. Then the base change `f'` of `f` is locally acyclic for `P`: its Milnor fibres are Milnor
fibres of `f`. -/
theorem isLocallyAcyclicFor_of_isPullback {P : ObjectProperty Scheme.{u}} [P.IsClosedUnderIsomorphisms] (hf : f.IsLocallyAcyclicFor P)
    (hsq : IsPullback g' f' f g) (hg : g.IsLocallyIntegral) : f'.IsLocallyAcyclicFor P := by
  intro Ω _ _ ξ' K _ _ t ht
  have h : (ξ' ≫ f') ≫ g = (ξ' ≫ g') ≫ f := by rw [Category.assoc, Category.assoc, hsq.w]
  have hi := hg Ω (ξ' ≫ f')
  let b := g.strictLocalizationMap (ξ' ≫ f') ≫ (Scheme.Hom.strictLocalizationIsoOfEq h).hom
  have hb : IsIntegralHom b := inferInstance
  have h₁ := (IsPullback.of_hasPullback (f'.strictLocalizationMap ξ') t).flip.paste_vert (Scheme.Hom.isPullback_strictLocalizationMap hsq hg ξ' h).flip
  have h₂ := hf Ω (ξ' ≫ g') K (t ≫ b) (isAlgebraicPoint_comp_isIntegralHom ht b)
  exact P.prop_of_iso ((IsPullback.of_hasPullback (f.strictLocalizationMap (ξ' ≫ g')) (t ≫ b)).flip.isoIsPullback _ _ h₁) h₂

end Acyclic

section Normal

/-- Let `A` be strictly henselian and `t` a geometric point of `Spec A`, with values in a separably closed field `K`. There are a normal
strictly henselian domain `A'` with separably closed field of fractions, a local homomorphism `A → A'`, and a lifting of `t` to the
generic point of `Spec A'`. Moreover `Spec A' ⟶ Spec A` gives integral maps between strict localizations. -/
theorem exists_normal_strictlyHenselian_isLocallyIntegral {A : CommRingCat.{u}} [IsLocalRing A] {K : Type u} [Field K] [IsSepClosed K]
    (t : Spec (.of K) ⟶ Spec A) : ∃ (A' : CommRingCat.{u}) (_ : IsStrictlyHenselian A') (_ : AlgebraicGeometry.IsIntegral (Spec A'))
      (_ : IsNormal (Spec A')) (_ : IsSepClosed (Spec A').functionField) (φ : A ⟶ A') (_ : IsLocalHom φ.hom)
      (u : Spec (.of K) ⟶ Spec (Spec A').functionField), u ≫ (Spec A').fromSpecStalk (genericPoint (Spec A')) ≫ Spec.map φ = t ∧
        (Spec.map φ).IsLocallyIntegral := by
  let x := t (closedPoint K)
  obtain ⟨Y, _, h, _, _, _, hx, hsep⟩ := exists_isIntegralHom_isNormal_isSepClosed_functionField x
  -- `t` lifts to the generic point of `Y`
  obtain ⟨τ, hτ, hτg⟩ : ∃ τ : Spec (.of K) ⟶ Y, τ ≫ h = t ∧ τ (closedPoint K) = genericPoint Y := by
    obtain ⟨e, he⟩ := exists_comp_fromSpecResidueField_eq t ((t.apply_eq_imagePoint (closedPoint K)).symm.trans hx.symm)
    let _ : Algebra ((Spec A).residueField (h (genericPoint Y))) (Y.residueField (genericPoint Y)) :=
      (h.residueFieldMap (genericPoint Y)).hom.toAlgebra
    let _ : Algebra ((Spec A).residueField (h (genericPoint Y))) K := e.hom.toAlgebra
    let σ : Y.residueField (genericPoint Y) →ₐ[(Spec A).residueField (h (genericPoint Y))] K := IsSepClosed.lift
    have hσ : h.residueFieldMap (genericPoint Y) ≫ CommRingCat.ofHom σ.toRingHom = e :=
      CommRingCat.hom_ext (RingHom.ext fun c ↦ σ.commutes c)
    refine ⟨Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Y.fromSpecResidueField (genericPoint Y), ?_, ?_⟩
    · rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, ← Category.assoc, ← Spec.map_comp, hσ, he]
    · rw [Scheme.Hom.comp_apply]
      exact Scheme.fromSpecResidueField_apply _ _
  -- a point over the closed point
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Y, h y₀ = closedPoint A := by
    have h₁ : IsClosed (Set.range h) := h.isClosedMap.isClosed_range
    exact (specializes_closedPoint (R := A) (h (genericPoint Y))).mem_closed h₁ ⟨_, rfl⟩
  let A' := Y.presheaf.stalk y₀
  have hic : IsIntegrallyClosed A' := IsNormal.stalk_normal y₀
  obtain ⟨hA, hk⟩ := normal_local_domain_sepClosed_fractionField_isStrictlyHenselian A' Y.functionField
  have hA' : IsStrictlyHenselian A' := (isStrictlyHenselian_iff A').2 ⟨hA, hk⟩
  have hnor : IsNormal (Spec A') := isNormal_spec_of_isIntegrallyClosed (A' : Type u)
  have hfs : IsSepClosed (Spec A').functionField := IsSepClosed.of_ringEquiv'
    (IsLocalization.algEquiv (nonZeroDivisors A') Y.functionField (Spec A').functionField).toRingEquiv
  let φ : A ⟶ A' := Spec.preimage (Y.fromSpecStalk y₀ ≫ h)
  have hφ : Spec.map φ = Y.fromSpecStalk y₀ ≫ h := Spec.map_preimage _
  have hφl : IsLocalHom φ.hom := by
    rw [isLocalHom_iff_comap_closedPoint]
    have h₁ : Spec.map φ (closedPoint A') = closedPoint A := by
      rw [hφ, Scheme.Hom.comp_apply]
      exact (congrArg h (Y.fromSpecStalk_closedPoint (x := y₀))).trans hy₀
    exact h₁
  obtain ⟨u₁, hu₁⟩ := exists_comp_fromSpecStalk_eq τ hτg
  let τ' : Spec (.of K) ⟶ Spec A' := u₁ ≫ Spec.map (Y.presheaf.stalkSpecializes (genericPoint_specializes y₀))
  have hτ' : τ' ≫ Y.fromSpecStalk y₀ = τ := by
    rw [Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk, hu₁]
  have hτ'g : τ' (closedPoint K) = genericPoint (Spec A') := by
    refine (Y.fromSpecStalk y₀).injective ?_
    have h₁ : Y.fromSpecStalk y₀ (τ' (closedPoint K)) = genericPoint Y := by
      rw [← Scheme.Hom.comp_apply, hτ', hτg]
    have h₂ : Y.fromSpecStalk y₀ (genericPoint (Spec A')) ⤳ genericPoint Y := by
      rw [← h₁]
      exact (genericPoint_specializes (τ' (closedPoint K))).map (Y.fromSpecStalk y₀).continuous
    rw [h₁]
    exact (genericPoint_specializes _).antisymm h₂ |>.eq
  obtain ⟨u, hu⟩ := exists_comp_fromSpecStalk_eq τ' hτ'g
  refine ⟨A', hA', inferInstance, hnor, hfs, φ, hφl, u, ?_, ?_⟩
  · rw [← Category.assoc, hu, hφ, ← Category.assoc, hτ', hτ]
  · rw [hφ]
    have := weaklyEtale_fromSpecStalk Y y₀
    exact (Scheme.Hom.isLocallyIntegral_of_weaklyEtale (Y.fromSpecStalk y₀)).comp (Scheme.Hom.isLocallyIntegral_of_isIntegralHom h)

end Normal

end SGA.SGA1.ExposeXIII
