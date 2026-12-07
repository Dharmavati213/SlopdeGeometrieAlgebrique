/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.EffectiveEpi.Preserves
import Mathlib.CategoryTheory.Limits.Shapes.Equivalence
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import SGA.Foundations.Topos.GiraudExactness

/-!
# Giraud's conditions and equivalences of categories

Giraud's exactness conditions pass from a category to an equivalent one.
-/

universe w v u v' u'

open CategoryTheory Limits

namespace CategoryTheory

/-- A functor that keeps finite limits sends an equivalence relation to an equivalence relation. -/
theorem isEquivalenceRelation_of_preservesFiniteLimits {E : Type u} [Category.{v} E]
    {E' : Type u'} [Category.{v'} E']
    (F : E ⥤ E') [HasFiniteLimits E] [PreservesFiniteLimits F] {R X : E} (p₁ p₂ : R ⟶ X)
    [he : IsEquivalenceRelation p₁ p₂] : IsEquivalenceRelation (F.map p₁) (F.map p₂) := by
  obtain ⟨⟨e⟩⟩ := he
  have hj : JointlyMono₂ p₁ p₂ := e.toReflexiveRelation.toJointlyMono₂
  have hm : Mono (prod.lift p₁ p₂) := ⟨fun a b hab => hj.right_cancellation a b
    (by simpa using congrArg (fun t => t ≫ prod.fst) hab)
    (by simpa using congrArg (fun t => t ≫ prod.snd) hab)⟩
  have hj' : JointlyMono₂ (F.map p₁) (F.map p₂) := ⟨fun Y a b h₁ h₂ => by
    have hm' : Mono (F.map (prod.lift p₁ p₂)) := preserves_mono_of_preservesLimit F _
    rw [← cancel_mono (F.map (prod.lift p₁ p₂))]
    have hl := isLimitOfHasBinaryProductOfPreservesLimit F X X
    refine BinaryFan.IsLimit.hom_ext hl ?_ ?_
    · change (a ≫ F.map _) ≫ F.map prod.fst = (b ≫ F.map _) ≫ F.map prod.fst
      rw [Category.assoc, Category.assoc, ← F.map_comp, prod.lift_fst, h₁]
    · change (a ≫ F.map _) ≫ F.map prod.snd = (b ≫ F.map _) ≫ F.map prod.snd
      rw [Category.assoc, Category.assoc, ← F.map_comp, prod.lift_snd, h₂]⟩
  exact ⟨⟨{ __ := e.toReflexiveRelation.map F
            __ := e.toSymmetricRelation.map F
            __ := e.toTransitiveRelation.map F }⟩⟩

namespace Giraud

variable {E : Type u} [Category.{v} E] {E' : Type u'} [Category.{v'} E']

/-- Giraud's exactness conditions pass from a category to an equivalent one. -/
theorem Exactness.of_equivalence (h : Exactness.{w} E') (e : E ≌ E') : Exactness.{w} E := by
  have := h.hasFiniteLimits
  have := h.hasCoproducts
  have hl : HasFiniteLimits E := ⟨fun J _ _ => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  have hc' {ι : Type w} {X : ι → E} {c : Cofan X} (hc : IsColimit c) :
      IsColimit (Cofan.mk (e.functor.obj c.pt) fun i => e.functor.map (c.inj i)) :=
    (isColimitMapCoconeCofanMkEquiv e.functor X c.inj).1 (isColimitOfPreserves e.functor
      (IsColimit.ofIsoColimit hc (Cofan.ext (Iso.refl _) fun i => Category.comp_id _)))
  refine ⟨hl, fun J => Adjunction.hasColimitsOfShape_of_equivalence e.functor, ?_, ?_, ?_⟩
  · intro ι X
    have hd := h.disjoint fun i => e.functor.obj (X i)
    refine ⟨fun {c} hc {i j} hij s hs => ?_, fun {c} hc i => ?_⟩
    · have hs' := isLimitPullbackConeMapOfIsLimit e.functor s.condition
        (IsLimit.ofIsoLimit hs (PullbackCone.eta s))
      obtain ⟨hI⟩ := hd.nonempty_isInitial_of_ne (hc' hc) hij _ hs'
      exact ⟨IsInitial.isInitialOfObj e.functor _ hI⟩
    · have := hd.mono_inj (hc' hc) i
      exact e.functor.mono_of_mono_map this
  · intro ι X c hc
    have hu := h.universal _ _ (hc' hc)
    let α : Discrete.functor X ⋙ e.functor ⟶ Discrete.functor fun i => e.functor.obj (X i) :=
      Discrete.natTrans fun i => 𝟙 _
    have : IsIso α := NatIso.isIso_of_isIso_app _
    refine IsUniversalColimit.of_mapCocone e.functor
      ((hu.precompose_isIso α).of_iso (Cocone.ext (Iso.refl _) fun i => ?_))
    change (𝟙 _ ≫ e.functor.map (c.ι.app i)) ≫ 𝟙 _ = e.functor.map (c.ι.app i)
    rw [Category.id_comp, Category.comp_id]
  · intro R A p₁ p₂ hp
    have hp' : IsEquivalenceRelation (e.functor.map p₁) (e.functor.map p₂) :=
      isEquivalenceRelation_of_preservesFiniteLimits e.functor p₁ p₂
    obtain ⟨⟨r⟩⟩ := h.effective _ _ hp'
    let q : A ⟶ e.inverse.obj r.B := e.unit.app A ≫ e.inverse.map r.π
    have h₁ : e.inverse.map (e.functor.map p₁) ≫ e.unitInv.app A = e.unitInv.app R ≫ p₁ :=
      e.unitInv.naturality p₁
    have h₂ : e.inverse.map (e.functor.map p₂) ≫ e.unitInv.app A = e.unitInv.app R ≫ p₂ :=
      e.unitInv.naturality p₂
    have hq : e.inverse.map r.π ≫ 𝟙 _ = e.unitInv.app A ≫ q := by simp [q]
    have hk : IsKernelPair q p₁ p₂ := (r.isKernelPair.map e.inverse).of_iso
      (e.unitIso.symm.app R) (e.unitIso.symm.app A) (e.unitIso.symm.app A) (Iso.refl _) h₁ h₂ hq hq
    have hpo : IsPushout p₁ p₂ q q := (r.isPushout.map e.inverse).of_iso
      (e.unitIso.symm.app R) (e.unitIso.symm.app A) (e.unitIso.symm.app A) (Iso.refl _) h₁ h₂ hq hq
    obtain ⟨⟨s⟩⟩ := hp
    let s' : EffectiveEquivalenceRelation p₁ p₂ :=
      { s with B := _, π := q, isKernelPair := hk, isPushout := hpo }
    have hepi : IsRegularEpi s'.π := ⟨⟨Cofork.IsColimit.regularEpi s'.isCoequalizer⟩⟩
    have hepi' : Epi s'.π := inferInstance
    refine ⟨⟨{ s' with universally_effectiveEpi_π := fun X' Y' i₁ i₂ f' hf' => ?_ }⟩⟩
    have : Epi (e.functor.map s'.π) := inferInstance
    have : EffectiveEpi (e.functor.map f') :=
      h.universally_effectiveEpi (e.functor.map s'.π) _ _ _ (hf'.map e.functor)
    exact e.functor.effectiveEpi_of_map f' this

end Giraud

end CategoryTheory
