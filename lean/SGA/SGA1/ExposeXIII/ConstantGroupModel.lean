/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.FiniteEtaleSpecialization
import SGA.SGA1.ExposeXIII.ConstantGroupTorsor

/-!
# SGA 1, Exposé XIII, 1.4: coverings with an action, after a change of base

Let `X' = X ×_Y Y'` be a cartesian square, where the finite étale coverings of `X` over strictly henselian rings are
those of the closed fibre (`FiniteEtaleSpecializes`; for instance `X` proper over `Y`). Let `V'` be a finite étale
covering of `X'` with a simply transitive action of a finite group `C`.

* `exists_model_of_finiteEtaleSpecializes`: over the strict localization of `Y'` at a geometric point, `V'` comes from
  a covering with an action on `X ×_Y V`, for an étale neighbourhood `V` of the image of the point in `Y`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {h : X' ⟶ X} {f' : X' ⟶ Y'} {g : Y' ⟶ Y}

/-- A base change functor of finite étale coverings which is an equivalence detects isomorphisms of comparison maps. -/
lemma isIso_galoisCoverComparison_of_isEquivalence {P Q : Scheme.{u}} (q : Q ⟶ P)
    (hq : (finiteEtaleBaseChange q).IsEquivalence) {C : Type u} [Group C] [Finite C] (V : FiniteEtaleOver P)
    (act : Cᵐᵒᵖ →* Aut V)
    (hiso : IsIso ((Over.pullback q).map (galoisCoverComparisonOver V.hom
      (((MorphismProperty.Over.forget finiteEtale ⊤ P).mapAut V).comp act))).left) :
    IsIso (Stacks.Descent.galoisCoverComparison V.hom
      (((MorphismProperty.Over.forget finiteEtale ⊤ P).mapAut V).comp act)) := by
  have hV : finiteEtale V.hom := V.prop
  have : IsFinite V.hom := hV.1
  have : Etale V.hom := hV.2
  let a := ((MorphismProperty.Over.forget finiteEtale ⊤ P).mapAut V).comp act
  let A₁ : FiniteEtaleOver P := MorphismProperty.Over.mk ⊤ (Limits.Sigma.desc fun _ : C ↦ V.hom)
    (Stacks.FundamentalGroup.finiteEtale_sigmaDesc fun _ ↦ hV)
  let A₂ : FiniteEtaleOver P := MorphismProperty.Over.mk ⊤ (pullback.fst V.hom V.hom ≫ V.hom)
    ⟨inferInstance, inferInstance⟩
  let κ : A₁ ⟶ A₂ := MorphismProperty.Over.homMk (Stacks.Descent.galoisCoverComparison V.hom a)
    (galoisCoverComparison_fst_comp V.hom a)
  have h₁ : IsIso ((finiteEtaleBaseChange q).map κ).left := hiso
  have h₂ : IsIso ((finiteEtaleBaseChange q).map κ) := by
    let i := asIso ((finiteEtaleBaseChange q).map κ).left
    have hi : i.hom ≫ ((finiteEtaleBaseChange q).obj A₂).hom = ((finiteEtaleBaseChange q).obj A₁).hom :=
      MorphismProperty.Over.w _
    have h₃ : (finiteEtaleBaseChange q).map κ = (MorphismProperty.Over.isoMk i hi).hom :=
      MorphismProperty.Over.Hom.ext rfl
    rw [h₃]
    infer_instance
  have h₃ : IsIso κ := isIso_of_reflects_iso κ (finiteEtaleBaseChange q)
  exact inferInstanceAs (IsIso ((MorphismProperty.Over.forget finiteEtale ⊤ P ⋙ Over.forget P).map κ))

/-- A base change functor of finite étale coverings which is an equivalence detects surjective coverings. -/
lemma surjective_of_isEquivalence {P Q : Scheme.{u}} (q : Q ⟶ P)
    (hq : (finiteEtaleBaseChange q).IsEquivalence) (V : FiniteEtaleOver P)
    (hs : Surjective ((finiteEtaleBaseChange q).obj V).hom) : Surjective V.hom := by
  have hV : IsFinite V.hom := V.prop.1
  have hV' : Etale V.hom := V.prop.2
  -- the complement of the image
  have hcl : IsClosed (Set.range V.hom) := V.hom.isClosedMap.isClosed_range
  have hop : IsOpen (Set.range V.hom) := V.hom.isOpenMap.isOpen_range
  let U : P.Opens := ⟨(Set.range V.hom)ᶜ, hcl.isOpen_compl⟩
  have hU : finiteEtale U.ι := by
    refine ⟨?_, inferInstance⟩
    have : IsClosedImmersion U.ι := by
      refine IsClosedImmersion.of_isPreimmersion U.ι ?_
      rw [Scheme.Opens.range_ι]
      exact hop.isClosed_compl
    infer_instance
  let A : FiniteEtaleOver P := MorphismProperty.Over.mk ⊤ U.ι hU
  let E : FiniteEtaleOver P := MorphismProperty.Over.mk ⊤ (Scheme.emptyTo P) ⟨inferInstance, inferInstance⟩
  have hemp : IsEmpty ((finiteEtaleBaseChange q).obj A).left := by
    refine ⟨fun z ↦ ?_⟩
    let z₁ : (U : Scheme) := (pullback.fst U.ι q : pullback U.ι q ⟶ U) z
    let z₂ : Q := (pullback.snd U.ι q : pullback U.ι q ⟶ Q) z
    obtain ⟨t, ht⟩ := hs.surj z₂
    have h₁ : U.ι z₁ = q z₂ := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
    have h₂ : V.hom ((pullback.fst V.hom q : pullback V.hom q ⟶ V.left) t) = q z₂ := by
      have : (pullback.snd V.hom q : pullback V.hom q ⟶ Q) t = z₂ := ht
      rw [← this, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
      rfl
    have h₃ : U.ι z₁ ∈ U := z₁.2
    exact h₃ ⟨_, h₂.trans h₁.symm⟩
  let j : (finiteEtaleBaseChange q).obj A ⟶ (finiteEtaleBaseChange q).obj E :=
    MorphismProperty.Over.homMk ((isInitialOfIsEmpty (X := ((finiteEtaleBaseChange q).obj A).left)).to _)
      ((isInitialOfIsEmpty (X := ((finiteEtaleBaseChange q).obj A).left)).hom_ext _ _)
  let j' : A ⟶ E := (finiteEtaleBaseChange q).preimage j
  have hA : IsEmpty (U : Scheme) := ⟨fun z ↦ (IsEmpty.false (α := (∅ : Scheme.{u})) (j'.left z)).elim⟩
  refine ⟨fun p ↦ ?_⟩
  by_contra hp
  exact hA.false ⟨p, hp⟩

/-- Let `V'` be a finite étale covering of `X' = X ×_Y Y'` with a simply transitive action of a finite group. Over the
strict localization of `Y'` at a geometric point, it is the inverse image of a covering with a simply transitive action
of `X ×_Y V`, where `V` is an étale neighbourhood of the image of the point. -/
theorem exists_model_of_finiteEtaleSpecializes [QuasiCompact f] [QuasiSeparated f] (hf : FiniteEtaleSpecializes f)
    (hsq : IsPullback h f' f g) {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (y : Spec (.of Ω) ⟶ Y') {C : Type u} [Group C]
    [Finite C] (V' : FiniteEtaleOver X') (act' : Cᵐᵒᵖ →* Aut V')
    (hiso' : IsIso (Stacks.Descent.galoisCoverComparison V'.hom
      (((MorphismProperty.Over.forget finiteEtale ⊤ X').mapAut V').comp act'))) (hs' : Surjective V'.hom) :
    ∃ (k : (y ≫ g).AffineEtaleNbhd) (V : FiniteEtaleOver (pullback k.nbhd.hom f)) (act : Cᵐᵒᵖ →* Aut V)
      (_ : IsIso (Stacks.Descent.galoisCoverComparison V.hom
        (((MorphismProperty.Over.forget finiteEtale ⊤ _).mapAut V).comp act)))
      (_ : Surjective V.hom) (P : pullback V'.hom (pullback.snd y.fromSpecStrictLocalization f') ⟶ V.left),
      IsPullback P (pullback.snd V'.hom (pullback.snd y.fromSpecStrictLocalization f')) V.hom
        (Scheme.strictLocalizationPullbackMap hsq.w y ≫ ((y ≫ g).affineEtaleNbhdPullbackCone f).π.app k) ∧
      ∀ c : Cᵐᵒᵖ, pullback.map V'.hom (pullback.snd y.fromSpecStrictLocalization f') V'.hom
        (pullback.snd y.fromSpecStrictLocalization f') (act' c).hom.left (𝟙 _) (𝟙 _)
          ((Category.comp_id _).trans (MorphismProperty.Over.w (act' c).hom).symm) (by simp) ≫ P =
            P ≫ (act c).hom.left := by
  let π' := pullback.snd y.fromSpecStrictLocalization f'
  let q := Scheme.strictLocalizationPullbackMap hsq.w y
  have hq : (finiteEtaleBaseChange q).IsEquivalence := hf.isEquivalence_strictLocalization hsq y
  let Φ := finiteEtaleBaseChange q
  -- `V'` over the strict localization of `Y'`
  let VA := (finiteEtaleBaseChange π').obj V'
  let actA : Cᵐᵒᵖ →* Aut VA := ((finiteEtaleBaseChange π').mapAut V').comp act'
  have hVA : IsPullback (pullback.fst V'.hom π') VA.hom V'.hom π' := IsPullback.of_hasPullback V'.hom π'
  have hisoA : IsIso (Stacks.Descent.galoisCoverComparison VA.hom
      (((MorphismProperty.Over.forget finiteEtale ⊤ _).mapAut VA).comp actA)) :=
    GaloisCoverLimits.isIso_galoisCoverComparison_of_isPullback hVA
      (((MorphismProperty.Over.forget finiteEtale ⊤ X').mapAut V').comp act') _
      (fun c ↦ pullback.lift_fst _ _ _)
  -- it comes from the strict localization of `Y`
  let E := Φ.objPreimage VA
  let i : Φ.obj E ≅ VA := Φ.objObjPreimageIso VA
  let actE : Cᵐᵒᵖ →* Aut E := ((Functor.FullyFaithful.ofFullyFaithful Φ).autMulEquivOfFullyFaithful E).symm.toMonoidHom.comp
    (i.symm.conjAut.toMonoidHom.comp actA)
  have hactE (c : Cᵐᵒᵖ) : Φ.map (actE c).hom ≫ i.hom = i.hom ≫ (actA c).hom := by
    have h₁ : Φ.mapIso (actE c) = i ≪≫ actA c ≪≫ i.symm :=
      ((Functor.FullyFaithful.ofFullyFaithful Φ).autMulEquivOfFullyFaithful E).apply_symm_apply _
    have h₂ := congrArg Iso.hom h₁
    simp only [Functor.mapIso_hom, Iso.trans_hom, Iso.symm_hom] at h₂
    rw [h₂, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hi₁ : i.inv.left ≫ pullback.snd E.hom q = VA.hom := MorphismProperty.Over.w i.inv
  have hi₂ : i.hom.left ≫ i.inv.left = 𝟙 _ := congrArg (fun m ↦ m.left) i.hom_inv_id
  have hi₃ : i.inv.left ≫ i.hom.left = 𝟙 _ := congrArg (fun m ↦ m.left) i.inv_hom_id
  let θ : VA.left ⟶ E.left := i.inv.left ≫ pullback.fst E.hom q
  have hθ : IsPullback θ VA.hom E.hom q := by
    refine IsPullback.of_iso_pullback ⟨?_⟩ (⟨i.inv.left, i.hom.left, hi₃, hi₂⟩ : VA.left ≅ pullback E.hom q) rfl hi₁
    rw [Category.assoc, pullback.condition, reassoc_of% hi₁]
  have hθact (c : Cᵐᵒᵖ) : (actA c).hom.left ≫ θ = θ ≫ (actE c).hom.left := by
    have h₁ : (actA c).hom ≫ i.inv = i.inv ≫ Φ.map (actE c).hom := by
      rw [Iso.eq_inv_comp, ← Category.assoc, ← hactE, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have h₂ : (actA c).hom.left ≫ i.inv.left = i.inv.left ≫ (Φ.map (actE c).hom).left :=
      congrArg (fun m ↦ m.left) h₁
    have h₃ : (Φ.map (actE c).hom).left ≫ pullback.fst E.hom q = pullback.fst E.hom q ≫ (actE c).hom.left :=
      pullback.lift_fst _ _ _
    rw [reassoc_of% h₂, h₃, Category.assoc]
  have hisoE := isIso_galoisCoverComparison_of_isEquivalence q hq E actE
    ((GaloisCoverLimits.isIso_galoisCoverComparison_iff_isIso_pullback_map hθ
      (((MorphismProperty.Over.forget finiteEtale ⊤ _).mapAut E).comp actE)
      (((MorphismProperty.Over.forget finiteEtale ⊤ _).mapAut VA).comp actA) (fun c ↦ hθact c)).1 hisoA)
  have hsA : Surjective VA.hom := MorphismProperty.of_isPullback hVA hs'
  have hsE : Surjective E.hom := surjective_of_isEquivalence q hq E (by
    have h₁ : ((finiteEtaleBaseChange q).obj E).hom = i.hom.left ≫ VA.hom := (MorphismProperty.Over.w i.hom).symm
    have : IsIso i.hom.left := ⟨i.inv.left, hi₂, hi₃⟩
    rw [h₁]
    infer_instance)
  -- it comes from an étale neighbourhood
  let ha := (y ≫ g).isLimitAffineEtaleNbhdPullbackCone f
  have hisoE' : IsIso (Stacks.Descent.galoisCoverComparison E.hom
      (((MorphismProperty.Over.forget finiteEtale ⊤ ((y ≫ g).affineEtaleNbhdPullbackCone f).pt).mapAut E).comp
        actE)) := hisoE
  obtain ⟨k₀, V₀, act₀, P₀, hP₀, hP₀act, hiso₀⟩ := @GaloisCoverLimits.exists_torsor_model _ _
    ((y ≫ g).affineEtaleNbhdPullbackDiagram f) ((y ≫ g).affineEtaleNbhdPullbackCone f) _ _ _ _ ha C _ _ E actE
    hisoE'
  have hV₀ : Etale V₀.hom := V₀.prop.2
  obtain ⟨k, u, hu⟩ := exists_map_eq_top ((y ≫ g).affineEtaleNbhdPullbackDiagram f)
    ((y ≫ g).affineEtaleNbhdPullbackCone f) ha (i := k₀) ⟨Set.range V₀.hom, V₀.hom.isOpenMap.isOpen_range⟩ (by
      refine TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun z ↦ ?_)
      obtain ⟨e, rfl⟩ := hsE.surj z
      exact ⟨P₀ e, (Scheme.Hom.comp_apply _ _ _).symm.trans
        ((congr($hP₀.w e)).trans (Scheme.Hom.comp_apply _ _ _))⟩)
  let d := ((y ≫ g).affineEtaleNbhdPullbackDiagram f).map u
  have hd : ((y ≫ g).affineEtaleNbhdPullbackCone f).π.app k ≫ d =
      ((y ≫ g).affineEtaleNbhdPullbackCone f).π.app k₀ := ((y ≫ g).affineEtaleNbhdPullbackCone f).w u
  let V := (finiteEtaleBaseChange d).obj V₀
  let act : Cᵐᵒᵖ →* Aut V := ((finiteEtaleBaseChange d).mapAut V₀).comp act₀
  have hV : IsPullback (pullback.fst V₀.hom d) V.hom V₀.hom d := IsPullback.of_hasPullback V₀.hom d
  have hPw : (θ ≫ P₀) ≫ V₀.hom = (VA.hom ≫ q ≫ ((y ≫ g).affineEtaleNbhdPullbackCone f).π.app k) ≫ d := by
    rw [Category.assoc, hP₀.w, reassoc_of% hθ.w, Category.assoc, Category.assoc, hd]
  let P : VA.left ⟶ V.left := pullback.lift (θ ≫ P₀) _ hPw
  have hP₁ : P ≫ pullback.fst V₀.hom d = θ ≫ P₀ := pullback.lift_fst _ _ _
  have hP₂ : P ≫ V.hom = VA.hom ≫ q ≫ ((y ≫ g).affineEtaleNbhdPullbackCone f).π.app k := pullback.lift_snd _ _ _
  refine ⟨k, V, act, ?_, ?_, P, ?_, fun c ↦ ?_⟩
  · exact GaloisCoverLimits.isIso_galoisCoverComparison_of_isPullback hV
      (((MorphismProperty.Over.forget finiteEtale ⊤ _).mapAut V₀).comp act₀) _ (fun c ↦ pullback.lift_fst _ _ _)
  · refine ⟨fun x ↦ ?_⟩
    have hx : d x ∈ Set.range V₀.hom := by
      have h₀ : x ∈ (⊤ : (((y ≫ g).affineEtaleNbhdPullbackDiagram f).obj k).Opens) := trivial
      rw [← hu] at h₀
      exact h₀
    obtain ⟨v, hv⟩ := hx
    obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := V₀.hom) (g := d) v x hv
    exact ⟨z, hz⟩
  · refine IsPullback.of_right (h₁₂ := pullback.fst V₀.hom d) (h₂₂ := d) (v₁₃ := V₀.hom) ?_ hP₂ hV
    have h₁ : (q ≫ ((y ≫ g).affineEtaleNbhdPullbackCone f).π.app k) ≫ d =
        q ≫ ((y ≫ g).affineEtaleNbhdPullbackCone f).π.app k₀ := by rw [Category.assoc, hd]
    have h₂ := hθ.paste_horiz hP₀
    rw [← hP₁, ← h₁] at h₂
    exact h₂
  · have h₁ : pullback.map V'.hom π' V'.hom π' (act' c).hom.left (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans (MorphismProperty.Over.w (act' c).hom).symm) (by simp) = (actA c).hom.left := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst]
        exact (pullback.lift_fst _ _ _).symm
      · rw [pullback.lift_snd, Category.comp_id]
        exact (pullback.lift_snd _ _ _).symm
    have h₂ : (act c).hom.left ≫ pullback.fst V₀.hom d = pullback.fst V₀.hom d ≫ (act₀ c).hom.left :=
      pullback.lift_fst _ _ _
    refine (congrArg (· ≫ P) h₁).trans (pullback.hom_ext ?_ ?_)
    · have h₅ : (actA c).hom.left ≫ θ ≫ P₀ = (θ ≫ P₀) ≫ (act₀ c).hom.left :=
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ P₀) (hθact c)).trans ((Category.assoc _ _ _).trans
          ((congrArg (θ ≫ ·) (hP₀act c)).trans (Category.assoc _ _ _).symm)))
      have h₇ : ((actA c).hom.left ≫ P) ≫ pullback.fst V₀.hom d = (P ≫ (act c).hom.left) ≫ pullback.fst V₀.hom d :=
        (Category.assoc _ _ _).trans ((congrArg ((actA c).hom.left ≫ ·) hP₁).trans (h₅.trans
          ((congrArg (· ≫ (act₀ c).hom.left) hP₁.symm).trans ((Category.assoc _ _ _).trans
            ((congrArg (P ≫ ·) h₂.symm).trans (Category.assoc _ _ _).symm)))))
      exact h₇
    · have h₃ : (act c).hom.left ≫ V.hom = V.hom := MorphismProperty.Over.w (act c).hom
      have h₄ : (actA c).hom.left ≫ VA.hom = VA.hom := MorphismProperty.Over.w (actA c).hom
      change ((actA c).hom.left ≫ P) ≫ V.hom = (P ≫ (act c).hom.left) ≫ V.hom
      rw [Category.assoc, Category.assoc, h₃, hP₂, reassoc_of% h₄]

end SGA.SGA1.ExposeXIII
