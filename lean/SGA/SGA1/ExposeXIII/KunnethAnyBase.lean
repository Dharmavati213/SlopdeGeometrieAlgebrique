/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.KunnethLocallyConstant
import SGA.SGA1.ExposeXIII.SpecializationFiniteStalks

/-!
# SGA 1, Exposé XIII, 4.6 in characteristic `0`: the sheaf of maps between coverings of `X × Y`

Let `k` be an algebraically closed field of characteristic `0`, `X` a connected, quasi-compact and quasi-separated `k`-scheme, and `Y` a connected `k`-scheme.

* `homSheaf`: for a covering `E` of `X × Y` and a covering `A` of `X`, the sheaf on `Y` of the maps from `A × Y` to `E`.
* `isLocallyConstantFiniteSheaf_homSheaf`: it is locally constant with finite values, because `E` comes locally from `X` (`exists_etale_isConstantAfter`).

This sheaf is the tool for the gluing in 4.6 for any connected `Y`. The gluing is in `KunnethAnyBaseMain`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (etalePullback etalePushforward etaleYoneda IsLocallyConstantFiniteSheaf etaleBaseChangeMap)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV (FEt finiteEtaleHom)

namespace KunnethAnyBase

section Finite

/-- There are finitely many maps between two étale coverings of a connected scheme. -/
lemma finite_hom {T : Scheme.{u}} [ConnectedSpace T] (A B : FEt T) : Finite (A ⟶ B) := by
  obtain ⟨z⟩ : Nonempty T := inferInstance
  let t := T.fromSpecAlgClosure z
  have := ExposeV.galoisCategory_of_fiberFunctor (ExposeV.FEt.fiber (AlgebraicClosure (T.residueField z)) t)
  let F := ExposeV.FEt.fiber (AlgebraicClosure (T.residueField z)) t
  have hfin : Finite (F.obj A → F.obj B) := inferInstance
  exact Finite.of_injective (fun φ : A ⟶ B ↦ fun x ↦ F.map φ x) fun φ ψ h ↦
    F.map_injective (FintypeCat.hom_ext _ _ fun x ↦ congrFun h x)

/-- A covering of a covering of a connected scheme has finitely many sections. -/
lemma finite_sections {T B : Scheme.{u}} [ConnectedSpace T] (q : B ⟶ T) (hq : finiteEtaleHom q) (N : FEt B) :
    Finite (((etaleYoneda B).obj (fEtObj N)).obj.obj (op (Scheme.Etale.top B))) := by
  let B' : FEt T := MorphismProperty.Over.mk ⊤ q hq
  let N' : FEt T := MorphismProperty.Over.mk ⊤ (N.hom ≫ q) (finiteEtaleHom.comp_mem _ _ N.prop hq)
  have := finite_hom B' N'
  have hw (x : Scheme.Etale.top B ⟶ fEtObj N) : x.left ≫ N.hom = 𝟙 B := MorphismProperty.Over.w x
  refine Finite.of_injective (fun x : Scheme.Etale.top B ⟶ fEtObj N ↦
    (MorphismProperty.Over.homMk x.left (by
      change x.left ≫ N.hom ≫ q = q
      rw [reassoc_of% hw x]
      exact Category.id_comp q) : B' ⟶ N')) fun x y h ↦ MorphismProperty.Over.Hom.ext ?_
  exact congrArg (fun z : B' ⟶ N' ↦ z.left) h

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [QuasiCompact sX] [QuasiSeparated sX] [ConnectedSpace X]

/-- The direct image on `Spec k` of a covering `N` of a covering `A` of `X`. -/
lemma isLocallyConstantFiniteSheaf_pushforward_field (A : FEt X) (N : FEt A.left) :
    IsLocallyConstantFiniteSheaf ((etalePushforward (A.hom ≫ sX)).obj ((etaleYoneda A.left).obj (fEtObj N))) := by
  have hAf : IsFinite A.hom := A.prop.1
  have hAe : Etale A.hom := A.prop.2
  have hNf : IsFinite (fEtObj N).hom := N.prop.1
  have hcp := fieldCohomologicalPropernessStatement k (A.hom ≫ sX) ((etaleYoneda A.left).obj (fEtObj N))
  have hlc := (Scheme.isLocallyConstantFiniteSheaf_etaleYoneda (fEtObj N)).isLocallyConstantSheaf
  have hk : IsLocallyNoetherian (Spec (.of k)) := inferInstance
  refine isLocallyConstantFiniteSheaf_of_finite_fibres
    (isConstantAlongSpecializations_pushforward_of_isLocallyZeroAcyclic hlc hcp (isLocallyZeroAcyclic_of_field _)) fun Ω _ _ ξ ↦ ?_
  -- the fibre at `ξ`
  have hP : ConnectedSpace ↥(pullback sX ξ) := connectedSpace_pullback_of_isAlgClosed_of_connectedSpace sX ξ
  let B := pullback (A.hom ≫ sX) ξ
  let b : B ⟶ A.left := pullback.fst (A.hom ≫ sX) ξ
  let q : B ⟶ pullback sX ξ := pullback.lift (b ≫ A.hom) (pullback.snd _ _) (by rw [Category.assoc]; exact pullback.condition)
  have hq : IsPullback b q A.hom (pullback.fst sX ξ) := by
    refine IsPullback.of_bot (h₃₁ := ξ) (v₂₁ := pullback.snd sX ξ) (v₂₂ := sX) ?_ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback sX ξ)
    rw [pullback.lift_snd]
    exact IsPullback.of_hasPullback (A.hom ≫ sX) ξ
  have hqf : finiteEtaleHom q := MorphismProperty.of_isPullback hq A.prop
  let N' : FEt B := (ExposeV.FEt.pullback b).obj N
  have h₁ : Finite (((etaleYoneda B).obj (fEtObj N')).obj.obj (op (Scheme.Etale.top B))) := finite_sections q hqf N'
  have hsq : IsPullback b (pullback.snd (A.hom ≫ sX) ξ) (A.hom ≫ sX) ξ := .of_hasPullback _ _
  have hiso : IsIso ((etaleBaseChangeMap hsq.w).app ((etaleYoneda A.left).obj (fEtObj N))) := hcp.isIso_etaleBaseChangeMap hsq
  let G := (etalePullback b).obj ((etaleYoneda A.left).obj (fEtObj N))
  have e : G ≅ (etaleYoneda B).obj (fEtObj N') := Scheme.etalePullbackYonedaIso b (fEtObj N)
  have h₂ : Finite (G.obj.obj (op (Scheme.Etale.top B))) := @Finite.of_injective _ _ h₁ _ (Scheme.RestrictsBijectively.bijective_hom_app e _).1
  have h₃ : Finite (G.obj.obj (op ((Scheme.Etale.pullback (pullback.snd (A.hom ≫ sX) ξ)).obj (Scheme.Etale.top (Spec (.of Ω)))))) :=
    Finite.of_injective _ ((G.obj.mapIso (Scheme.Etale.pullbackTopIso (pullback.snd (A.hom ≫ sX) ξ)).symm.op).toEquiv.injective)
  exact @Finite.of_injective _ _ h₃ _
    (Scheme.RestrictsBijectively.bijective_hom_app (asIso ((etaleBaseChangeMap hsq.w).app ((etaleYoneda A.left).obj (fEtObj N)))) (op (Scheme.Etale.top _))).1

end Finite

section Sheaf

variable {k : Type u} [Field k] {X Y : Scheme.{u}} (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) (E : FEt (pullback sX sY)) (A : FEt X)

/-- The covering `A × Y` of `X × Y`. -/
noncomputable abbrev prodCov : Scheme.{u} := pullback A.hom (pullback.fst sX sY)

/-- The projection `A × Y ⟶ X × Y`. -/
noncomputable abbrev prodCovHom : prodCov sX sY A ⟶ pullback sX sY := pullback.snd _ _

/-- The projection `A × Y ⟶ A`. -/
noncomputable abbrev prodCovFst : prodCov sX sY A ⟶ A.left := pullback.fst _ _

/-- The projection `A × Y ⟶ Y`. -/
noncomputable abbrev prodCovSnd : prodCov sX sY A ⟶ Y := prodCovHom sX sY A ≫ pullback.snd sX sY

/-- The inverse image of `E` on `A × Y`. -/
noncomputable abbrev covOn : FEt (prodCov sX sY A) := (ExposeV.FEt.pullback (prodCovHom sX sY A)).obj E

/-- The sheaf on `Y` of the maps from `A × Y` to `E`, over `X × Y`. -/
noncomputable abbrev homSheaf : Sheaf Y.smallEtaleTopology (Type u) :=
  (etalePushforward (prodCovSnd sX sY A)).obj ((etaleYoneda _).obj (fEtObj (covOn sX sY E A)))

lemma isPullback_prodCov : IsPullback (prodCovFst sX sY A) (prodCovSnd sX sY A) (A.hom ≫ sX) sY :=
  (IsPullback.of_hasPullback A.hom (pullback.fst sX sY)).paste_vert (IsPullback.of_hasPullback sX sY)

variable [IsAlgClosed k] [QuasiCompact sX] [QuasiSeparated sX] [ConnectedSpace X]

/-- If `E` comes from a covering of `X` after the change of base by an étale morphism `v`, the restriction of the sheaf of maps is locally constant. -/
lemma isLocallyConstantFiniteSheaf_etalePullback_homSheaf {V : Scheme.{u}} (v : V ⟶ Y) [Etale v] (h : IsConstantAfter sX sY E.hom v) :
    IsLocallyConstantFiniteSheaf ((etalePullback v).obj (homSheaf sX sY E A)) := by
  obtain ⟨A', E', ε, e', ρ, h₁, h₂⟩ := h
  let g := prodCovSnd sX sY A
  let W := pullback g v
  let w₁ : W ⟶ prodCov sX sY A := pullback.fst g v
  let w₂ : W ⟶ V := pullback.snd g v
  let b : W ⟶ A.left := w₁ ≫ prodCovFst sX sY A
  have hW : IsPullback w₁ w₂ g v := .of_hasPullback g v
  have hB : IsPullback b w₂ (A.hom ≫ sX) (v ≫ sY) := hW.paste_horiz (isPullback_prodCov sX sY A)
  -- the two coverings over `W`
  let M := fEtObj (covOn sX sY E A)
  let N := (ExposeV.FEt.pullback A.hom).obj A'
  let P₁ := (Scheme.Etale.pullback w₁).obj M
  let P₂ := (Scheme.Etale.pullback b).obj (fEtObj N)
  have hP₁ : IsPullback (pullback.fst M.hom w₁ ≫ pullback.fst E.hom (prodCovHom sX sY A)) (pullback.snd M.hom w₁) E.hom (w₁ ≫ prodCovHom sX sY A) :=
    (IsPullback.of_hasPullback M.hom w₁).paste_horiz (IsPullback.of_hasPullback E.hom (prodCovHom sX sY A))
  have hP₂ : IsPullback (pullback.fst (fEtObj N).hom b ≫ pullback.fst A'.hom A.hom) (pullback.snd (fEtObj N).hom b) A'.hom (b ≫ A.hom) :=
    (IsPullback.of_hasPullback (fEtObj N).hom b).paste_horiz (IsPullback.of_hasPullback A'.hom A.hom)
  have hcw : (b ≫ A.hom) ≫ sX = w₂ ≫ v ≫ sY := by rw [Category.assoc]; exact hB.w
  let c : W ⟶ pullback sX (v ≫ sY) := pullback.lift (b ≫ A.hom) w₂ hcw
  have hc₁ : c ≫ pullback.fst sX (v ≫ sY) = b ≫ A.hom := pullback.lift_fst _ _ _
  have hc₂ : c ≫ pullback.snd sX (v ≫ sY) = w₂ := pullback.lift_snd _ _ _
  have hc : c ≫ prodMap sX sY v = w₁ ≫ prodCovHom sX sY A := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hc₁, Category.assoc, Category.assoc, pullback.condition]
    · rw [Category.assoc, pullback.lift_snd, reassoc_of% hc₂, Category.assoc]
      exact hW.w.symm
  have hl₁ : (pullback.fst M.hom w₁ ≫ pullback.fst E.hom (prodCovHom sX sY A)) ≫ E.hom = (pullback.snd M.hom w₁ ≫ c) ≫ prodMap sX sY v := by
    rw [hP₁.w, Category.assoc, hc]
  have hl₂ : (pullback.fst (fEtObj N).hom b ≫ pullback.fst A'.hom A.hom) ≫ A'.hom = (pullback.snd (fEtObj N).hom b ≫ c) ≫ pullback.fst sX (v ≫ sY) :=
    hP₂.w.trans ((congrArg (pullback.snd (fEtObj N).hom b ≫ ·) hc₁.symm).trans (Category.assoc _ _ _).symm)
  have hQ₁ : IsPullback (h₁.lift _ _ hl₁) (pullback.snd M.hom w₁) e' c :=
    IsPullback.of_right (by rw [h₁.lift_fst, hc]; exact hP₁) (h₁.lift_snd _ _ hl₁) h₁
  have hQ₂ : IsPullback (h₂.lift _ _ hl₂) (pullback.snd (fEtObj N).hom b) e' c :=
    IsPullback.of_right (by rw [h₂.lift_fst, hc₁]; exact hP₂) (h₂.lift_snd _ _ hl₂) h₂
  let φ : P₁ ≅ P₂ := MorphismProperty.Over.isoMk (hQ₁.isoIsPullback _ _ hQ₂) (hQ₁.isoIsPullback_hom_snd _ _ hQ₂)
  -- the sheaves
  let F := (etaleYoneda (prodCov sX sY A)).obj M
  let G := (etaleYoneda A.left).obj (fEtObj N)
  have i₁ : IsIso ((etaleBaseChangeMap hW.w).app F) := Scheme.isIso_etaleBaseChangeMap_of_etale v hW F
  have hcp := fieldCohomologicalPropernessStatement k (A.hom ≫ sX) G
  have hAf : IsFinite A.hom := A.prop.1
  have i₂ : IsIso ((etaleBaseChangeMap hB.w).app G) := hcp.isIso_etaleBaseChangeMap hB
  let j : (etalePullback w₁).obj F ≅ (etalePullback b).obj G :=
    Scheme.etalePullbackYonedaIso w₁ M ≪≫ (etaleYoneda W).mapIso φ ≪≫ (Scheme.etalePullbackYonedaIso b (fEtObj N)).symm
  let J : (etalePullback v).obj (homSheaf sX sY E A) ≅ (etalePullback (v ≫ sY)).obj ((etalePushforward (A.hom ≫ sX)).obj G) :=
    asIso ((etaleBaseChangeMap hW.w).app F) ≪≫ (etalePushforward w₂).mapIso j ≪≫ (asIso ((etaleBaseChangeMap hB.w).app G)).symm
  exact ((isLocallyConstantFiniteSheaf_pushforward_field sX A N).etalePullback (v ≫ sY)).of_iso J.symm

/-- The sheaf of maps is locally constant with finite values, if `E` comes locally from `X`. -/
lemma isLocallyConstantFiniteSheaf_homSheaf
    (h : ∀ y : Y, ∃ (V : Scheme.{u}) (v : V ⟶ Y) (_ : Etale v), y ∈ Set.range v ∧ IsConstantAfter sX sY E.hom v) :
    IsLocallyConstantFiniteSheaf (homSheaf sX sY E A) := by
  intro y
  obtain ⟨V, v, hv, ⟨z, hz⟩, hc⟩ := h y
  obtain ⟨W, e, he, w, hw, T, hT, ⟨i⟩⟩ := isLocallyConstantFiniteSheaf_etalePullback_homSheaf sX sY E A v hc z
  refine ⟨W, e ≫ v, inferInstance, w, by rw [Scheme.Hom.comp_apply, hw, hz], T, hT, ⟨?_⟩⟩
  exact ((Scheme.etalePullbackComp e v).app _).symm ≪≫ i

end Sheaf

end KunnethAnyBase

end SGA.SGA1.ExposeXIII
