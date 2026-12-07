/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.FiniteEtaleLimit
import SGA.Foundations.Etale.LocalAcyclicityStrictLocalization
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleEmbedding.LocallyConstantLimit
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.StrictlyHenselianClosedGeometricFibre
import StacksFrontier.AlgebraicGeometry.PartTwoResidue.Complete

/-!
# Finite étale coverings over strictly henselian rings and change of base

A morphism `f : X ⟶ Y` has the property `FiniteEtaleSpecializes f` when, for every strictly henselian local ring `A`
and every `Spec A ⟶ Y`, the finite étale coverings of `X ×_Y Spec A` are the same as those of its geometric closed
fibre.

* `finiteEtaleSpecializes_of_isProper`: proper morphisms have this property (SGA 4 XII 5.5; Stacks 0A48, 0A49).
* `FiniteEtaleSpecializes.comp_isIntegralHom`: if `f` is proper and `p` is integral, `p ≫ f` has it.
* `FiniteEtaleSpecializes.isEquivalence_strictLocalization`: for such an `f` and a cartesian square `X' = X ×_Y Y'`,
  the finite étale coverings of `X ×_Y Spec 𝒪^{sh}_Y` and of `X' ×_{Y'} Spec 𝒪^{sh}_{Y'}` are the same.
-/

universe u

open CategoryTheory Limits IsLocalRing

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry

variable {X Y Z : Scheme.{u}}

/-- For every strictly henselian local ring `A` and `Spec A ⟶ Y`, the finite étale coverings of `X ×_Y Spec A` are the
same as those of its geometric closed fibre. -/
def FiniteEtaleSpecializes (f : X ⟶ Y) : Prop :=
  ∀ ⦃A : Type u⦄ [CommRing A] [HenselianLocalRing A] [IsSepClosed (ResidueField A)] ⦃K : Type u⦄ [Field K]
    [IsAlgClosed K] (r : Spec (.of A) ⟶ Y) (p : Spec (.of K) ⟶ Spec (.of A)), p (closedPoint K) = closedPoint A →
    ∀ ⦃P Q : Scheme.{u}⦄ (a : P ⟶ X) (b : P ⟶ Spec (.of A)), IsPullback a b f r →
      ∀ (c : Q ⟶ P) (d : Q ⟶ Spec (.of K)), IsPullback c d b p → (finiteEtaleBaseChange c).IsEquivalence

lemma FiniteEtaleSpecializes.of_isPullback {X' Y' : Scheme.{u}} {f : X ⟶ Y} (hf : FiniteEtaleSpecializes f)
    {h : X' ⟶ X} {f' : X' ⟶ Y'} {g : Y' ⟶ Y} (hsq : IsPullback h f' f g) : FiniteEtaleSpecializes f' :=
  fun _ _ _ _ _ _ _ r p hp _ _ _ _ hP c d hQ ↦ hf (r ≫ g) p hp _ _ (hP.paste_horiz hsq) c d hQ

/-- Proper morphisms: SGA 4 XII 5.5 for finite étale coverings (Stacks 0A48, 0A49). -/
theorem finiteEtaleSpecializes_of_isProper (f : X ⟶ Y) [IsProper f] : FiniteEtaleSpecializes f := by
  intro A _ _ _ K _ _ r p hp P Q a b hP c d hQ
  have : IsProper b := MorphismProperty.of_isPullback hP inferInstance
  have h₁ := isEquivalence_finiteEtaleBaseChange_pullback_fst_of_henselianLocalRing A b p hp
  have h₂ : c = hQ.isoPullback.hom ≫ pullback.fst b p := hQ.isoPullback_hom_fst.symm
  rw [h₂]
  exact isEquivalence_finiteEtaleBaseChange_isIso_comp _ _ h₁

/-- If `f : X ⟶ Y` is proper and `p : Z ⟶ X` is integral, then `p ≫ f` has the property `FiniteEtaleSpecializes`: over a
strictly henselian ring, `Z` is a limit of schemes finite over `X`, so proper. -/
theorem finiteEtaleSpecializes_of_isIntegralHom_of_isProper (p : Z ⟶ X) (f : X ⟶ Y) [IsIntegralHom p] [IsProper f] :
    FiniteEtaleSpecializes (p ≫ f) := by
  intro A _ _ _ K _ _ r k hk P Q a b hP c d hQ
  -- the schemes over `A`
  let XA := pullback f r
  let bX : XA ⟶ Spec (.of A) := pullback.snd f r
  have hXA := IsPullback.of_hasPullback f r
  let pA : P ⟶ XA := pullback.lift (a ≫ p) b (by rw [Category.assoc, hP.w])
  have hpA₁ : pA ≫ pullback.fst f r = a ≫ p := pullback.lift_fst _ _ _
  have hpA₂ : pA ≫ bX = b := pullback.lift_snd _ _ _
  have hP' : IsPullback a pA p (pullback.fst f r) :=
    IsPullback.of_bot (by rw [hpA₂]; exact hP) hpA₁.symm hXA
  have : IsIntegralHom pA := MorphismProperty.of_isPullback hP' inferInstance
  have : CompactSpace XA := QuasiCompact.compactSpace_of_compactSpace bX
  have : QuasiSeparatedSpace XA := quasiSeparatedSpace_of_quasiSeparated bX
  obtain ⟨L⟩ := Stacks.AlgebraicGeometry.Tag0817PartTwo.nonempty_integralLimitPresentation pA
  let := L.indexPreorder
  have := L.indexNonempty
  have := L.indexDirected
  have := L.stageFinite
  let D := L.diagram
  have hstr {i j : L.indexTypeᵒᵖ} (φ : i ⟶ j) : D.map φ ≫ L.structureMap.app j = L.structureMap.app i :=
    (L.structureMap.naturality φ).trans (Category.comp_id _)
  have haff {i j : L.indexTypeᵒᵖ} (φ : i ⟶ j) : IsAffineHom (D.map φ) := by
    have : IsAffineHom (D.map φ ≫ L.structureMap.app j) := by rw [hstr]; infer_instance
    exact IsAffineHom.of_comp (D.map φ) (L.structureMap.app j)
  let t (i) : D.obj i ⟶ XA := L.structureMap.app i
  have htfin (i) : IsFinite (t i) := L.stageFinite i
  have hcomp (i) : CompactSpace (D.obj i) := QuasiCompact.compactSpace_of_compactSpace (t i)
  have hqs (i) : QuasiSeparatedSpace (D.obj i) := quasiSeparatedSpace_of_quasiSeparated (t i)
  -- the geometric closed fibres
  let w : pullback bX k ⟶ XA := pullback.fst bX k
  have hw := IsPullback.of_hasPullback bX k
  let D₂ := overBaseChangeDiagram D w t hstr
  let c₁ : Cone D := Cone.mk P L.limitCone
  have ht (i) : c₁.π.app i ≫ t i = pA := (L.compatible i).symm
  let c₂ := overBaseChangeCone c₁ w t hstr pA ht
  have hc₂ : IsLimit c₂ := isLimitOverBaseChangeCone c₁ L.isLimit w t hstr pA ht
  have hcomp₂ (i) : CompactSpace (D₂.obj i) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd w (t i))
  have hqs₂ (i) : QuasiSeparatedSpace (D₂.obj i) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.snd w (t i))
  -- at each stage the coverings are the same, as the stage is proper
  have hstage (i) : (finiteEtaleBaseChange ((overBaseChangeDiagramSnd D w t hstr).app i)).IsEquivalence := by
    have hsq : IsPullback (pullback.snd w (t i)) (pullback.fst w (t i) ≫ pullback.snd bX k) (t i ≫ bX) k :=
      (IsPullback.of_hasPullback w (t i)).flip.paste_vert hw
    exact finiteEtaleSpecializes_of_isProper (t i ≫ bX) (𝟙 _) k hk (𝟙 _) (t i ≫ bX)
      (IsPullback.of_horiz_isIso ⟨by simp⟩) _ _ hsq
  have h₁ : (finiteEtaleBaseChange (pullback.snd w pA)).IsEquivalence := by
    have hff := nonempty_fullyFaithful_finiteEtaleBaseChange_of_isLimit L.isLimit hc₂
      (overBaseChangeDiagramSnd D w t hstr) (pullback.snd w pA)
      (fun i ↦ overBaseChangeCone_π_app_snd c₁ w t hstr pA ht i)
      (fun i ↦ have := hstage i; ⟨Functor.FullyFaithful.ofFullyFaithful _⟩)
    have hes := essSurj_finiteEtaleBaseChange_of_isLimit (c₁ := c₁) hc₂
      (overBaseChangeDiagramSnd D w t hstr) (pullback.snd w pA)
      (fun i ↦ overBaseChangeCone_π_app_snd c₁ w t hstr pA ht i)
      (fun i ↦ have := hstage i; inferInstance)
    have := hff.some.full
    have := hff.some.faithful
    exact { }
  have hQ' : IsPullback (pullback.snd w pA) (pullback.fst w pA ≫ pullback.snd bX k) b k := by
    rw [← hpA₂]
    exact (IsPullback.of_hasPullback w pA).flip.paste_vert hw
  have h₂ : c = (hQ.isoIsPullback _ _ hQ').hom ≫ pullback.snd w pA := (hQ.isoIsPullback_hom_fst _ _ hQ').symm
  rw [h₂]
  exact isEquivalence_finiteEtaleBaseChange_isIso_comp _ _ h₁

/-- Equivalences of categories of finite étale coverings: two out of three. -/
lemma isEquivalence_finiteEtaleBaseChange_of_comp {P Q R : Scheme.{u}} (c : R ⟶ Q) (q : Q ⟶ P)
    (hc : (finiteEtaleBaseChange c).IsEquivalence) (hcq : (finiteEtaleBaseChange (c ≫ q)).IsEquivalence) :
    (finiteEtaleBaseChange q).IsEquivalence := by
  have h₁ : (finiteEtaleBaseChange q ⋙ finiteEtaleBaseChange c).IsEquivalence :=
    Functor.isEquivalence_of_iso (finiteEtaleBaseChangeComp c q (c ≫ q) rfl)
  exact Functor.isEquivalence_of_comp_right (finiteEtaleBaseChange q) (finiteEtaleBaseChange c)

/-- For a cartesian square `X' = X ×_Y Y'` and a geometric point of `Y'`, the finite étale coverings of `X` and `X'`
over the strict localizations of `Y` and `Y'` are the same. -/
theorem FiniteEtaleSpecializes.isEquivalence_strictLocalization {X' Y' : Scheme.{u}} {f : X ⟶ Y}
    (hf : FiniteEtaleSpecializes f) {h : X' ⟶ X} {f' : X' ⟶ Y'} {g : Y' ⟶ Y} (hsq : IsPullback h f' f g)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (y : Spec (.of Ω) ⟶ Y') :
    (finiteEtaleBaseChange (Scheme.strictLocalizationPullbackMap hsq.w y)).IsEquivalence := by
  let q := Scheme.strictLocalizationPullbackMap hsq.w y
  have hq := Scheme.isPullback_strictLocalizationPullbackMap y hsq
  have hP' := (IsPullback.of_hasPullback y.fromSpecStrictLocalization f').flip
  have hP := (IsPullback.of_hasPullback (y ≫ g).fromSpecStrictLocalization f).flip
  have hQ := IsPullback.of_hasPullback (pullback.fst y.fromSpecStrictLocalization f') y.toSpecStrictLocalization
  have h₁ : (finiteEtaleBaseChange (pullback.fst (pullback.fst y.fromSpecStrictLocalization f')
      y.toSpecStrictLocalization)).IsEquivalence :=
    hf.of_isPullback hsq (A := y.strictLocalization) (K := Ω) y.fromSpecStrictLocalization y.toSpecStrictLocalization
      (y.toSpecStrictLocalization_apply _) _ _ hP' _ _ hQ
  refine isEquivalence_finiteEtaleBaseChange_of_comp _ q h₁ ?_
  have hQ' : IsPullback (pullback.fst (pullback.fst y.fromSpecStrictLocalization f')
      y.toSpecStrictLocalization ≫ q) (pullback.snd _ _) (pullback.fst (y ≫ g).fromSpecStrictLocalization f)
      (y ≫ g).toSpecStrictLocalization := by
    have := hQ.paste_horiz hq
    rwa [Scheme.Hom.toSpecStrictLocalization_strictLocalizationMap] at this
  exact hf (A := (y ≫ g).strictLocalization) (K := Ω) (y ≫ g).fromSpecStrictLocalization (y ≫ g).toSpecStrictLocalization
    ((y ≫ g).toSpecStrictLocalization_apply _) _ _ hP _ _ hQ'

end AlgebraicGeometry
