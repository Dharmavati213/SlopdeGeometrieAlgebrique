/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.SectionMapRestrict
import SGA.Foundations.StrictlyHenselianLift

/-!
# Global sections over strictly henselian local schemes, and base change

* `RestrictsBijectively.of_isLocalHom`: let `A → A'` be a local homomorphism of strictly henselian local rings. For every sheaf `G`
  on `Spec A`, the sections of `G` on `Spec A` and of its inverse image on `Spec A'` are the same.
* `RestrictsBijectively.of_isIso_etaleBaseChangeMap`: if the base change map `g^* f_* F ⟶ f'_* h^* F` is an isomorphism and the
  sections of `f_* F` do not change along `g`, then the sections of `F` do not change along `h`.
-/

universe w u

open CategoryTheory Limits Opposite IsLocalRing

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.Scheme

/-- Two maps from a local scheme to a scheme étale over a base are equal, if they agree at a geometric point over the closed point. -/
lemma eq_of_etale_of_closedPoint_eq {A : CommRingCat.{u}} [IsLocalRing A] {V B : Scheme.{u}} (π : V ⟶ B) [Etale π]
    {a b : Spec A ⟶ V} (h : a ≫ π = b ≫ π) {Ω : Type u} [Field Ω] (α : A ⟶ .of Ω) [IsLocalHom α.hom]
    (hα : Spec.map α ≫ a = Spec.map α ≫ b) : a = b := by
  let l : Spec A ⟶ pullback π π := pullback.lift a b h
  let e := pullback.fst l (pullback.diagonal π)
  have hop : IsOpenImmersion e := inferInstance
  have w : Spec.map α ≫ l = (Spec.map α ≫ a) ≫ pullback.diagonal π := by
    apply pullback.hom_ext
    · simp [l]
    · simp [l, hα]
  have hc : closedPoint A ∈ Set.range e := by
    refine ⟨pullback.lift (Spec.map α) (Spec.map α ≫ a) w (closedPoint Ω), ?_⟩
    rw [← Scheme.Hom.comp_apply, pullback.lift_fst]
    exact Spec_closedPoint
  have hr : Set.range e = Set.univ := Set.eq_univ_of_forall fun x ↦
    (IsLocalRing.specializes_closedPoint (R := A) x).mem_open e.isOpenEmbedding.isOpen_range hc
  have hiso : IsIso e := isIso_of_isOpenImmersion_of_opensRange_eq_top e (TopologicalSpace.Opens.ext hr)
  rw [← cancel_epi e]
  have hc' : e ≫ l = pullback.snd l (pullback.diagonal π) ≫ pullback.diagonal π := pullback.condition
  have h₁ := congr($hc' ≫ pullback.fst π π)
  have h₂ := congr($hc' ≫ pullback.snd π π)
  simp only [l, Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.diagonal_fst, pullback.diagonal_snd] at h₁ h₂
  rw [h₁, h₂]

section StrictlyHenselian

variable {A A' : CommRingCat.{u}} [IsStrictlyHenselian A] [IsStrictlyHenselian A'] {φ : A ⟶ A'} [IsLocalHom φ.hom]
  {F : (Spec A).Etaleᵒᵖ ⥤ Type w} {F' : (Spec A').Etaleᵒᵖ ⥤ Type w} {Θ : SectionMap (Spec.map φ) F F'}

/-- The global sections of a sheaf on a strictly henselian local scheme and of its inverse image along a local map are the same. -/
theorem SectionMap.IsInverseImage.bijective_app_top_of_isLocalHom (H : Θ.IsInverseImage)
    (hm : Spec.map φ ≫ (Etale.top (Spec A)).hom = (Etale.top (Spec A')).hom ≫ Spec.map φ) :
    Function.Bijective (Θ.app (W := Etale.top (Spec A)) (V := Etale.top (Spec A')) (Spec.map φ) hm) := by
  let Ω := ResidueField A'
  let α' : A' ⟶ .of Ω := CommRingCat.ofHom (IsLocalRing.residue A')
  have hα'l : IsLocalHom α'.hom := inferInstanceAs (IsLocalHom (IsLocalRing.residue A'))
  have hαl : IsLocalHom (φ ≫ α').hom := inferInstanceAs (IsLocalHom (α'.hom.comp φ.hom))
  have hcl : Spec.map α' (closedPoint Ω) = closedPoint A' := Spec_closedPoint
  have hmα : Spec.map (φ ≫ α') = Spec.map α' ≫ Spec.map φ := Spec.map_comp _ _
  constructor
  · intro x y hxy
    obtain ⟨W, b, w₀, hw₀, hb⟩ := H.eq_local _ x y _ _ hm hxy (closedPoint A')
    have hW : Etale W.hom := W.prop
    have hbW : b.left = W.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w b)
    have h₁ : W.hom w₀ = Spec.map (φ ≫ α') (closedPoint Ω) := by
      rw [hmα, Scheme.Hom.comp_apply, hcl]
      exact congr($hbW.symm w₀).trans hw₀
    obtain ⟨l, hl, -⟩ := exists_fac_of_etale_of_isSepClosed W.hom (Spec.map (φ ≫ α')) w₀ (h₁.trans (congrArg _ (Subsingleton.elim _ _)))
    obtain ⟨g, hg, -⟩ := exists_lift_of_isStrictlyHenselian (φ ≫ α') (𝟙 (Spec A)) W.hom l (by rw [hl, Category.comp_id])
    let s : Etale.top (Spec A) ⟶ W := MorphismProperty.Over.homMk g hg
    have hs : s ≫ b = 𝟙 _ := (Etale.isTerminalTop (Spec A)).hom_ext _ _
    have h₂ := congrArg (F.map s.op) hb
    rwa [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, hs, op_id, Functor.map_id_apply,
      Functor.map_id_apply] at h₂
  · intro z
    obtain ⟨V, a, W, k, hk, x, ⟨v, hv⟩, hx⟩ := H.exists_local (Etale.top (Spec A')) z (closedPoint A')
    have hV : Etale V.hom := V.prop
    have hW : Etale W.hom := W.prop
    have haV : a.left = V.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w a)
    have h₁ : V.hom v = Spec.map α' (closedPoint Ω) := by
      rw [hcl]
      exact congr($haV.symm v).trans hv
    obtain ⟨l, hl, -⟩ := exists_fac_of_etale_of_isSepClosed V.hom (Spec.map α') v (h₁.trans (congrArg _ (Subsingleton.elim _ _)))
    obtain ⟨σ, hσ, hσl⟩ := exists_lift_of_isStrictlyHenselian α' (𝟙 (Spec A')) V.hom l (by rw [hl, Category.comp_id])
    have hlk : (l ≫ k) ≫ W.hom = Spec.map (φ ≫ α') ≫ 𝟙 (Spec A) := by
      rw [Category.assoc, hk, reassoc_of% hl, hmα, Category.comp_id]
    obtain ⟨τ, hτ, hτl⟩ := exists_lift_of_isStrictlyHenselian (φ ≫ α') (𝟙 (Spec A)) W.hom (l ≫ k) hlk
    have hστ : σ ≫ k = Spec.map φ ≫ τ := by
      refine eq_of_etale_of_closedPoint_eq W.hom ?_ α' ?_
      · rw [Category.assoc, hk, reassoc_of% hσ, Category.assoc, hτ, Category.comp_id]
      · rw [reassoc_of% hσl, ← Category.assoc, ← hmα, hτl]
    let s : Etale.top (Spec A') ⟶ V := MorphismProperty.Over.homMk σ hσ
    let t : Etale.top (Spec A) ⟶ W := MorphismProperty.Over.homMk τ hτ
    have hs : s ≫ a = 𝟙 _ := (Etale.isTerminalTop (Spec A')).hom_ext _ _
    have hkσ : (σ ≫ k) ≫ W.hom = (Etale.top (Spec A')).hom ≫ Spec.map φ := by
      rw [Category.assoc, hk, reassoc_of% hσ]
      exact (Category.id_comp _).symm
    refine ⟨F.map t.op x, ?_⟩
    refine (Θ.app_map (V := Etale.top (Spec A')) _ hm t (σ ≫ k) hkσ hστ.symm x).trans ?_
    refine (Θ.map_app k hk s (σ ≫ k) hkσ rfl x).symm.trans ?_
    rw [← hx, ← Functor.map_comp_apply, ← op_comp, hs, op_id, Functor.map_id_apply]

/-- Let `A → A'` be a local homomorphism of strictly henselian local rings. The sections of a sheaf on `Spec A` and of its inverse image
on `Spec A'` are the same. -/
theorem RestrictsBijectively.of_isLocalHom (φ : A ⟶ A') [IsLocalHom φ.hom] (G : Sheaf (Spec A).smallEtaleTopology (Type u)) :
    RestrictsBijectively (Spec.map φ) G :=
  (SectionMap.bijective_app_top_iff (Θ := SectionMap.ofFamily (etaleUnitApp (Spec.map φ) G)
    (isInverseImageMap_unit (Spec.map φ) G).naturality) (SectionMap.isInverseImage_ofFamily (isInverseImageMap_unit (Spec.map φ) G))
    ((Category.comp_id _).trans (Category.id_comp _).symm)).1 (SectionMap.IsInverseImage.bijective_app_top_of_isLocalHom
      (SectionMap.isInverseImage_ofFamily (isInverseImageMap_unit (Spec.map φ) G)) _)

end StrictlyHenselian

section BaseChange

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {h : X' ⟶ X} {f' : X' ⟶ Y'}

/-- If the base change map `g^* f_* F ⟶ f'_* h^* F` is an isomorphism, and the sections of `f_* F` do not change along `g`, then the
sections of `F` do not change along `h`. -/
theorem RestrictsBijectively.of_isIso_etaleBaseChangeMap (w : h ≫ f = f' ≫ g) (F : Sheaf X.smallEtaleTopology (Type u))
    [IsIso ((etaleBaseChangeMap w).app F)] (hg : RestrictsBijectively g ((etalePushforward f).obj F)) : RestrictsBijectively h F := by
  let β := (etaleBaseChangeMap w).app F
  have hβ : Function.Bijective (β.hom.app (op (Etale.top Y'))) := bijective_hom_app (asIso β) _
  let B := (etalePullback h).obj F
  have hf : Function.Bijective (F.obj.map (Etale.pullbackTopIso f).hom.op) :=
    (isIso_iff_bijective _).1 (inferInstanceAs (IsIso (F.obj.map (Etale.pullbackTopIso f).hom.op)))
  have hf' : Function.Bijective (B.obj.map (Etale.pullbackTopIso f').hom.op) :=
    (isIso_iff_bijective _).1 (inferInstanceAs (IsIso (B.obj.map (Etale.pullbackTopIso f').hom.op)))
  have key : B.obj.map (Etale.pullbackTopIso f').hom.op ∘ etaleSectionsRestrict h F =
      (β.hom.app (op (Etale.top Y')) ∘ etaleSectionsRestrict g ((etalePushforward f).obj F)) ∘
        F.obj.map (Etale.pullbackTopIso f).hom.op := by
    funext y
    simp only [Function.comp_apply]
    rw [etaleSectionsRestrict_eq, etaleSectionsRestrict_eq]
    let x := F.obj.map (Etale.pullbackTopIso f).hom.op y
    have h₁ : β.hom.app (op (Etale.top Y')) (((etalePullback g).obj ((etalePushforward f).obj F)).obj.map
        (Etale.pullbackTopIso g).inv.op (etaleUnitApp g ((etalePushforward f).obj F) (Etale.top Y) x)) =
          B.obj.map ((Etale.pullback f').map (Etale.pullbackTopIso g).inv).op
            (B.obj.map ((Etale.baseChangeComparison w).app (Etale.top Y)).op (etaleUnitApp h F _ x)) := by
      refine (NatTrans.naturality_apply β.hom (Etale.pullbackTopIso g).inv.op _).trans ?_
      exact congrArg (B.obj.map ((Etale.pullback f').map (Etale.pullbackTopIso g).inv).op) (etaleBaseChangeMap_app_unit w F _ x)
    have h₂ : etaleUnitApp h F _ x = B.obj.map ((Etale.pullback h).map (Etale.pullbackTopIso f).hom).op (etaleUnitApp h F _ y) :=
      ((isInverseImageMap_unit h F).naturality (Etale.pullbackTopIso f).hom y).symm
    refine Eq.trans ?_ h₁.symm
    rw [h₂]
    let z := etaleUnitApp h F (Etale.top X) y
    have e₁ : B.obj.map (Etale.pullbackTopIso f').hom.op (B.obj.map (Etale.pullbackTopIso h).inv.op z) =
        B.obj.map ((Etale.pullbackTopIso f').hom ≫ (Etale.pullbackTopIso h).inv).op z := by
      rw [op_comp, Functor.map_comp_apply]
    have e₂ : B.obj.map ((Etale.pullback f').map (Etale.pullbackTopIso g).inv).op (B.obj.map
        ((Etale.baseChangeComparison w).app (Etale.top Y)).op (B.obj.map ((Etale.pullback h).map (Etale.pullbackTopIso f).hom).op z)) =
          B.obj.map ((Etale.pullback f').map (Etale.pullbackTopIso g).inv ≫ (Etale.baseChangeComparison w).app (Etale.top Y) ≫
            (Etale.pullback h).map (Etale.pullbackTopIso f).hom).op z := by
      rw [op_comp, Functor.map_comp_apply]
      refine congrArg (B.obj.map ((Etale.pullback f').map (Etale.pullbackTopIso g).inv).op) ?_
      rw [op_comp]
      exact (Functor.map_comp_apply B.obj _ _ z).symm
    refine e₁.trans (Eq.trans ?_ e₂.symm)
    refine congrArg (fun r : (Etale.pullback f').obj (Etale.top Y') ⟶ (Etale.pullback h).obj (Etale.top X) ↦ B.obj.map r.op z) ?_
    exact ((Etale.isTerminalTop X').ofIso (Etale.pullbackTopIso h).symm).hom_ext _ _
  have h₃ := (hβ.comp hg).comp hf
  rw [← key] at h₃
  exact (Function.Bijective.of_comp_iff' hf' _).1 h₃

end BaseChange

end AlgebraicGeometry.Scheme
