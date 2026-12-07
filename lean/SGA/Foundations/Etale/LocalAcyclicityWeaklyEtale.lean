/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.LocalAcyclicity
import SGA.Foundations.Etale.WeaklyEtaleBaseChange

/-!
# Local acyclicity and weakly étale morphisms

A weakly étale morphism does not change the strict localizations. So it does not change the Milnor fibres.

* `Scheme.Hom.IsLocallyAcyclicFor.comp_weaklyEtale`: if `f` is locally acyclic and `e` is weakly étale, then `e ≫ f` is locally acyclic.
* `Scheme.Hom.IsLocallyAcyclicFor.of_comp_weaklyEtale`: if `f ≫ e` is locally acyclic and `e` is weakly étale, then `f` is locally acyclic.
-/

universe u

open CategoryTheory Limits

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.Scheme.Hom

variable {P : ObjectProperty Scheme.{u}} [P.IsClosedUnderIsomorphisms] {X S : Scheme.{u}}

/-- Local acyclicity is inherited by `e ≫ f`, for `e` weakly étale. -/
theorem IsLocallyAcyclicFor.comp_weaklyEtale {f : X ⟶ S} {X' : Scheme.{u}} (e : X' ⟶ X) [WeaklyEtale e] (h : f.IsLocallyAcyclicFor P) :
    (e ≫ f).IsLocallyAcyclicFor P := by
  intro Ω _ _ x K _ _ t ht
  have he := e.isIso_strictLocalizationMap_of_weaklyEtale x
  refine P.prop_of_iso ?_ (h Ω (x ≫ e) K (t ≫ (strictLocalizationIsoOfEq (Category.assoc x e f)).inv)
    (isAlgebraicPoint_comp_strictLocalizationIsoOfEq (Category.assoc x e f).symm ht))
  exact (pullback.congrHom (strictLocalizationMap_comp f e x) rfl ≪≫
    asIso (pullback.map _ _ _ _ (e.strictLocalizationMap x) (𝟙 _)
      (strictLocalizationIsoOfEq (Category.assoc x e f)).inv (by simp) (by simp))).symm

/-- An isomorphism does not change the residue fields. -/
lemma isAlgebraicPoint_comp_of_isIso {T T' : Scheme.{u}} {K : Type u} [Field K] (τ : Spec (.of K) ⟶ T) (i : T ⟶ T') [IsIso i]
    (hτ : τ.IsAlgebraicPoint) : (τ ≫ i).IsAlgebraicPoint := by
  -- statement for a point which is equal to the image point
  have key (x : T') (e : T'.residueField x ⟶ .of K) (he : e.hom.IsIntegral) (h : Spec.map e ≫ T'.fromSpecResidueField x = τ ≫ i) :
      (τ ≫ i).IsAlgebraicPoint := by
    have hx : x = (τ ≫ i).imagePoint := by
      rw [← (τ ≫ i).apply_eq_imagePoint (IsLocalRing.closedPoint K), ← h, Scheme.Hom.comp_apply]
      exact (Scheme.fromSpecResidueField_apply _ _).symm
    subst hx
    have h₁ : e = (τ ≫ i).residueFieldEmbedding := by
      apply Spec.map_injective
      rw [← cancel_mono (T'.fromSpecResidueField (τ ≫ i).imagePoint), h, (τ ≫ i).fromSpecResidueField_eq]
    rw [h₁] at he
    exact he
  refine key (i τ.imagePoint) (i.residueFieldMap τ.imagePoint ≫ τ.residueFieldEmbedding) ?_ ?_
  · exact RingHom.IsIntegral.trans _ _ (RingHom.isIntegral_of_surjective _
      (ConcreteCategory.bijective_of_isIso (i.residueFieldMap τ.imagePoint)).2) hτ
  · rw [Spec.map_comp, Category.assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, ← Category.assoc, τ.fromSpecResidueField_eq]

/-- If `f ≫ e` is locally acyclic and `e` is weakly étale, then `f` is locally acyclic. -/
theorem IsLocallyAcyclicFor.of_comp_weaklyEtale {S' : Scheme.{u}} {f : X ⟶ S'} (e : S' ⟶ S) [WeaklyEtale e]
    (h : (f ≫ e).IsLocallyAcyclicFor P) : f.IsLocallyAcyclicFor P := by
  intro Ω _ _ x K _ _ t ht
  have he := e.isIso_strictLocalizationMap_of_weaklyEtale (x ≫ f)
  let c : Spec (x ≫ f).strictLocalization ⟶ Spec (x ≫ f ≫ e).strictLocalization :=
    e.strictLocalizationMap (x ≫ f) ≫ (strictLocalizationIsoOfEq (Category.assoc x f e)).hom
  have hc : IsIso c := inferInstance
  have hcomp : (f ≫ e).strictLocalizationMap x = f.strictLocalizationMap x ≫ c := strictLocalizationMap_comp e f x
  have h₁ := h Ω x K (t ≫ c) (isAlgebraicPoint_comp_of_isIso t c ht)
  refine P.prop_of_iso ?_ h₁
  exact pullback.congrHom hcomp rfl ≪≫
    (asIso (pullback.map (f.strictLocalizationMap x) t (f.strictLocalizationMap x ≫ c) (t ≫ c) (𝟙 _) (𝟙 _) c (by simp) (by simp))).symm

end AlgebraicGeometry.Scheme.Hom
