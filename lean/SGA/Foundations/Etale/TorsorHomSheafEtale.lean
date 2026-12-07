/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import SGA.Foundations.Etale.Representable
import SGA.Foundations.Etale.TorsorHomSheaf

/-!
# The sheaf of morphisms between two torsors: direct images and the étale site

* `Torsor.homPushforwardIso`: `u_* Hom(R, R') ≅ Hom(u_* R, u_* R')` for torsors which are locally
  trivial along `u`.
* `Torsor.twistSheafIsoHomSheaf`, `Torsor.homSheafIsoOfIso`: `^P G ≅ Hom(P, P)` as sheaves of sets,
  and `Hom(P, Q)` depends only on the isomorphism classes of `P` and `Q`.
* On the small étale site of a scheme the sets of morphisms are small, and the morphisms
  `P|V ⟶ Q|V` for `V` étale over `Y` are the morphisms between the restrictions of `P` and `Q` to
  the étale site of `V` (`Scheme.overHomOfRestrict`, `Scheme.restrictHomOfOver`).
* `Scheme.nonempty_etalePushforward_homSheaf`: for a cartesian square, isomorphic restrictions give
  a section of the direct image of `Hom`.

## References

* [J. Giraud, *Cohomologie non abélienne*, III 1.4, 2.3][giraud1971]
* SGA 1 XIII 1.3.1, 1.7, 1.9
-/

universe w v u v' u'

open CategoryTheory Opposite Limits

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.Torsor

section Iso

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{w}}

/-- If there are few automorphisms of `P|T` there are few morphisms `P|T ⟶ Q|T`. -/
lemma small_hom_over (P Q : Torsor J G) (T : C) [Small.{w} (Aut (P.over T))] :
    Small.{w} (P.over T ⟶ Q.over T) := by
  by_cases h : Nonempty (P.over T ⟶ Q.over T)
  · obtain ⟨φ₀⟩ := h
    let a : (P.over T ⟶ Q.over T) → Aut (P.over T) := fun φ ↦ asIso (φ ≫ inv φ₀)
    refine small_of_injective (f := a) fun φ ψ h ↦ ?_
    have h' : φ ≫ inv φ₀ = ψ ≫ inv φ₀ := congr_arg Iso.hom h
    exact (cancel_mono (inv φ₀)).1 h'
  · have : IsEmpty (P.over T ⟶ Q.over T) := not_nonempty_iff.1 h
    infer_instance

/-- An isomorphism of sheaves of sets from bijections compatible with restriction. -/
noncomputable def sheafIsoOfEquiv {A B : Sheaf J (Type w)}
    (e : ∀ T : C, A.obj.obj (op T) ≃ B.obj.obj (op T))
    (h : ∀ ⦃T T' : C⦄ (f : T' ⟶ T) (a : A.obj.obj (op T)),
      e T' (A.obj.map f.op a) = B.obj.map f.op (e T a)) : A ≅ B :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun T ↦ Equiv.toIso (e T.unop))
    fun f ↦ ConcreteCategory.hom_ext _ _ fun a ↦ h f.unop a)

variable {P P' Q Q' : Torsor J G}
  [∀ T : C, Small.{w} (P.over T ⟶ Q.over T)] [∀ T : C, Small.{w} (P'.over T ⟶ Q'.over T)]

/-- `Hom(P, Q)` depends only on the isomorphism classes of `P` and `Q`. -/
noncomputable def homSheafIsoOfIso (e : P ≅ P') (e' : Q ≅ Q') : homSheaf P Q ≅ homSheaf P' Q' :=
  sheafIsoOfEquiv (fun T ↦ (homShrink P Q T).symm.trans
      ((Iso.homCongr (overIso e T) (overIso e' T)).trans (homShrink P' Q' T))) (by
    intro T T' f φ
    obtain ⟨φ, rfl⟩ := (homShrink P Q T).surjective φ
    have h₁ := homPresheaf_map P Q f φ
    have h₂ := homPresheaf_map P' Q' f ((overIso e T).homCongr (overIso e' T) φ)
    change homShrink P' Q' T' ((overIso e T').homCongr (overIso e' T') ((homShrink P Q T').symm
      ((homPresheaf P Q).map f.op (homShrink P Q T φ)))) = (homPresheaf P' Q').map f.op
        (homShrink P' Q' T ((overIso e T).homCongr (overIso e' T) ((homShrink P Q T).symm
          (homShrink P Q T φ))))
    rw [h₁, Equiv.symm_apply_apply, Equiv.symm_apply_apply, h₂]
    rfl)

omit [∀ T : C, Small.{w} (P.over T ⟶ Q.over T)] [∀ T : C, Small.{w} (P'.over T ⟶ Q'.over T)] in
/-- The twisted group `^P G` is `Hom(P, P)`, as a sheaf of sets. -/
noncomputable def twistSheafIsoHomSheaf (P : Torsor J G) [∀ T : C, Small.{w} (Aut (P.over T))]
    [∀ T : C, Small.{w} (P.over T ⟶ P.over T)] : twistSheaf P ≅ homSheaf P P :=
  sheafIsoOfEquiv (fun T ↦ (twistEquiv P T).toEquiv.trans
      ((Equiv.ofBijective (fun φ : Aut (P.over T) ↦ φ.hom)
        ⟨fun _ _ h ↦ Iso.ext h, fun φ ↦ ⟨asIso φ, rfl⟩⟩).trans (homShrink P P T))) (by
    intro T T' f φ
    obtain ⟨φ, rfl⟩ := (twistEquiv P T).symm.surjective φ
    have h₁ : (twistEquiv P T') ((twist P).map f.op ((twistEquiv P T).symm φ)) =
        autRestrict P f φ := by
      change (twistEquiv P T') ((twistEquiv P T').symm (autRestrict P f ((twistEquiv P T)
        ((twistEquiv P T).symm φ)))) = _
      rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    have h₂ := homPresheaf_map P P f φ.hom
    change homShrink P P T' ((twistEquiv P T') ((twist P).map f.op ((twistEquiv P T).symm φ))).hom
      = (homPresheaf P P).map f.op (homShrink P P T ((twistEquiv P T)
        ((twistEquiv P T).symm φ)).hom)
    rw [h₁, MulEquiv.apply_symm_apply, h₂]
    rfl)

end Iso

section Pushforward

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D} (u : C ⥤ D) [u.IsContinuous J K]
  {G : Cᵒᵖ ⥤ GrpCat.{w}} {F : Dᵒᵖ ⥤ GrpCat.{w}} (ι : G ≅ u.op ⋙ F)
  {R R' : Torsor K F} (hR : R.IsLocallyTrivialAlong J u) (hR' : R'.IsLocallyTrivialAlong J u)

/-- A morphism `R|u(T) ⟶ R'|u(T)` gives a morphism `(u_* R)|T ⟶ (u_* R')|T`. -/
def overPushHom {T : C} (β : R.over (u.obj T) ⟶ R'.over (u.obj T)) :
    (R.pushforward u ι hR).over T ⟶ (R'.pushforward u ι hR').over T where
  hom := Functor.whiskerLeft (Over.post u).op β.hom
  map_smul Y g x := β.map_smul (op ((Over.post u).obj Y.unop)) (ι.hom.app _ g) x

lemma homEvalAt_overPushHom {T : C} (β : R.over (u.obj T) ⟶ R'.over (u.obj T))
    (r : R.obj.obj (op (u.obj T))) :
    homEvalAt (P := R.pushforward u ι hR) (Q := R'.pushforward u ι hR')
      (overPushHom u ι hR hR' β) r = homEvalAt β r := by
  have h : β.hom.app (op ((Over.post u).obj (Over.mk (𝟙 T))))
      (R.obj.map (𝟙 (u.obj T)).op r) = R'.obj.map (𝟙 (u.obj T)).op
        (β.hom.app (op (Over.mk (𝟙 (u.obj T)))) r) :=
    over_hom_app_naturality β (Over.homMk (𝟙 _) (by
      change 𝟙 _ ≫ 𝟙 _ = u.map (𝟙 T)
      rw [Category.id_comp, u.map_id]) :
    (Over.post u).obj (Over.mk (𝟙 T)) ⟶ Over.mk (𝟙 (u.obj T))) r
  have e₁ : R.obj.map (𝟙 (u.obj T)).op r = r := Functor.map_id_apply R.obj _ r
  have e₂ (z : R'.obj.obj (op (u.obj T))) : R'.obj.map (𝟙 (u.obj T)).op z = z :=
    Functor.map_id_apply R'.obj _ z
  exact (congr_arg _ e₁.symm).trans (h.trans (e₂ _))

lemma overPushHom_bijective {T : C} (r : R.obj.obj (op (u.obj T))) :
    Function.Bijective (overPushHom u ι hR hR' (T := T)) := by
  have h₁ := homEvalAt_bijective (P := R.pushforward u ι hR) (Q := R'.pushforward u ι hR') r
  have h₂ := homEvalAt_bijective (P := R) (Q := R') r
  have hcomp : (fun φ ↦ homEvalAt (P := R.pushforward u ι hR) (Q := R'.pushforward u ι hR') φ r) ∘
      overPushHom u ι hR hR' (T := T) = fun φ ↦ homEvalAt φ r :=
    funext fun β ↦ homEvalAt_overPushHom u ι hR hR' β r
  rw [← hcomp] at h₂
  exact (Function.Bijective.of_comp_iff' h₁ _).1 h₂

lemma overPushHom_homRestrict {T T' : C} (f : T' ⟶ T)
    (β : R.over (u.obj T) ⟶ R'.over (u.obj T)) :
    overPushHom u ι hR hR' (homRestrict R R' (u.map f) β) =
      homRestrict _ _ f (overPushHom u ι hR hR' β) := by
  refine Torsor.hom_ext (NatTrans.ext (funext fun Y ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_))
  change β.hom.app (op ((Over.map (u.map f)).obj ((Over.post u).obj Y.unop))) x =
    β.hom.app (op ((Over.post u).obj ((Over.map f).obj Y.unop))) x
  have h : β.hom.app (op ((Over.post u).obj ((Over.map f).obj Y.unop)))
      (R.obj.map (𝟙 (u.obj Y.unop.left)).op x) = R'.obj.map (𝟙 (u.obj Y.unop.left)).op
        (β.hom.app (op ((Over.map (u.map f)).obj ((Over.post u).obj Y.unop))) x) :=
    over_hom_app_naturality β (Over.homMk (𝟙 _) (by
      change 𝟙 _ ≫ u.map Y.unop.hom ≫ u.map f = u.map (Y.unop.hom ≫ f)
      rw [Category.id_comp, u.map_comp]) :
    (Over.post u).obj ((Over.map f).obj Y.unop) ⟶
      (Over.map (u.map f)).obj ((Over.post u).obj Y.unop)) x
  have e₁ : R.obj.map (𝟙 (u.obj Y.unop.left)).op x = x := Functor.map_id_apply R.obj _ x
  have e₂ (z : R'.obj.obj (op (u.obj Y.unop.left))) :
      R'.obj.map (𝟙 (u.obj Y.unop.left)).op z = z := Functor.map_id_apply R'.obj _ z
  exact ((congr_arg _ e₁.symm).trans (h.trans (e₂ _))).symm

variable (R R') [∀ T : D, Small.{w} (R.over T ⟶ R'.over T)]
  [∀ T : C, Small.{w} ((R.pushforward u ι hR).over T ⟶ (R'.pushforward u ι hR').over T)]

/-- `u_* Hom(R, R') ⟶ Hom(u_* R, u_* R')`. -/
noncomputable def homPushforwardHom :
    (u.sheafPushforwardContinuous (Type w) J K).obj (homSheaf R R') ⟶
      homSheaf (R.pushforward u ι hR) (R'.pushforward u ι hR') :=
  ObjectProperty.homMk
    { app T := ↾fun φ ↦ homShrink (R.pushforward u ι hR) (R'.pushforward u ι hR') T.unop
        (overPushHom u ι hR hR' ((homShrink R R' (u.obj T.unop)).symm φ))
      naturality T T' f := by
        refine ConcreteCategory.hom_ext _ _ fun φ ↦ ?_
        obtain ⟨φ, rfl⟩ := (homShrink R R' (u.obj T.unop)).surjective φ
        have h₁ := homPresheaf_map R R' (u.map f.unop) φ
        have h₂ := homPresheaf_map (R.pushforward u ι hR) (R'.pushforward u ι hR') f.unop
          (overPushHom u ι hR hR' φ)
        change homShrink _ _ T'.unop (overPushHom u ι hR hR' ((homShrink R R' _).symm
          ((homPresheaf R R').map (u.map f.unop).op (homShrink R R' _ φ)))) =
            (homPresheaf _ _).map f.unop.op (homShrink _ _ T.unop (overPushHom u ι hR hR'
              ((homShrink R R' _).symm (homShrink R R' _ φ))))
        rw [h₁, Equiv.symm_apply_apply, Equiv.symm_apply_apply, h₂, overPushHom_homRestrict] }

lemma bijective_homPushforwardHom_app (T : C) :
    Function.Bijective ((homPushforwardHom u ι R R' hR hR').hom.app (op T)) := by
  refine bijective_app_of_forall_mem
    (u.op_comp_isSheaf_of_isSheaf_type J (isSheaf_homPresheaf R R'))
    (isSheaf_homPresheaf (R.pushforward u ι hR) (R'.pushforward u ι hR')) _ (hR T)
    fun V f hf ↦ ?_
  obtain ⟨r⟩ := hf
  exact ((homShrink _ _ V).bijective.comp (overPushHom_bijective u ι hR hR' r)).comp
    (homShrink R R' (u.obj V)).symm.bijective

/-- `u_* Hom(R, R') ≅ Hom(u_* R, u_* R')` for torsors which are locally trivial along `u`. -/
noncomputable def homPushforwardIso :
    (u.sheafPushforwardContinuous (Type w) J K).obj (homSheaf R R') ≅
      homSheaf (R.pushforward u ι hR) (R'.pushforward u ι hR') :=
  have : IsIso (homPushforwardHom u ι R R' hR hR').hom := by
    rw [NatTrans.isIso_iff_isIso_app]
    exact fun T ↦ (isIso_iff_bijective _).2
      (bijective_homPushforwardHom_app u ι R R' hR hR' T.unop)
  have : IsIso ((sheafToPresheaf J (Type w)).map (homPushforwardHom u ι R R' hR hR')) := this
  have := isIso_of_fully_faithful (sheafToPresheaf J (Type w))
    (homPushforwardHom u ι R R' hR hR')
  asIso (homPushforwardHom u ι R R' hR hR')

end Pushforward

end CategoryTheory.Torsor

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}} {G : Y.Etaleᵒᵖ ⥤ GrpCat.{u}}

instance (P Q : Torsor Y.smallEtaleTopology G) (T : Y.Etale) :
    Small.{u} (P.over T ⟶ Q.over T) :=
  Torsor.small_hom_over P Q T

section Restrict

variable {V : Scheme.{u}} (v : V ⟶ Y) [Etale v] {P Q : Torsor Y.smallEtaleTopology G}

/-- A morphism `P|V ⟶ Q|V`, for `V` étale over `Y`, restricts to a morphism of torsors on the
étale site of `V`. -/
noncomputable def restrictHomOfOver (φ : P.over (Etale.mk v) ⟶ Q.over (Etale.mk v)) :
    etaleRestrictTorsor v P ⟶ etaleRestrictTorsor v Q where
  hom :=
    { app W := φ.hom.app (op (Over.mk (MorphismProperty.Over.homMk W.unop.hom rfl :
        (Etale.map v).obj W.unop ⟶ Etale.mk v)))
      naturality W W' f := by
        refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
        exact Torsor.over_hom_app_naturality φ (Over.homMk ((Etale.map v).map f.unop)
          (MorphismProperty.Over.Hom.ext (MorphismProperty.Over.w f.unop)) :
            Over.mk (MorphismProperty.Over.homMk W'.unop.hom rfl :
              (Etale.map v).obj W'.unop ⟶ Etale.mk v) ⟶
            Over.mk (MorphismProperty.Over.homMk W.unop.hom rfl :
              (Etale.map v).obj W.unop ⟶ Etale.mk v)) x }
  map_smul W g x := φ.map_smul (op (Over.mk (MorphismProperty.Over.homMk W.unop.hom rfl :
        (Etale.map v).obj W.unop ⟶ Etale.mk v))) g x

/-- An object of the étale site of `Y` over `V`, as an object of the étale site of `V`. -/
noncomputable def etaleOfOver (T : Over (Etale.mk v)) : V.Etale :=
  haveI : Etale (T.hom.left ≫ v) := by
    have h : T.hom.left ≫ v = T.left.hom := MorphismProperty.Over.w T.hom
    rw [h]
    exact T.left.prop
  haveI : Etale T.hom.left := Etale.of_comp T.hom.left v
  Etale.mk T.hom.left

/-- The identification of `etaleOfOver v T`, regarded over `Y`, with `T`. -/
noncomputable def etaleOfOverHom (T : Over (Etale.mk v)) :
    (Etale.map v).obj (etaleOfOver v T) ⟶ T.left :=
  MorphismProperty.Over.homMk (𝟙 _)
    ((Category.id_comp _).trans (MorphismProperty.Over.w T.hom).symm)

/-- The inverse of `etaleOfOverHom`. -/
noncomputable def etaleOfOverInv (T : Over (Etale.mk v)) :
    T.left ⟶ (Etale.map v).obj (etaleOfOver v T) :=
  MorphismProperty.Over.homMk (𝟙 _) ((Category.id_comp _).trans (MorphismProperty.Over.w T.hom))

@[reassoc (attr := simp)]
lemma etaleOfOverHom_inv (T : Over (Etale.mk v)) :
    etaleOfOverHom v T ≫ etaleOfOverInv v T = 𝟙 _ :=
  MorphismProperty.Over.Hom.ext (Category.id_comp _)

@[reassoc (attr := simp)]
lemma etaleOfOverInv_hom (T : Over (Etale.mk v)) :
    etaleOfOverInv v T ≫ etaleOfOverHom v T = 𝟙 _ :=
  MorphismProperty.Over.Hom.ext (Category.id_comp _)

/-- A morphism over `V`, as a morphism of the étale site of `V`. -/
noncomputable def etaleOfOverMap {T T' : Over (Etale.mk v)} (a : T' ⟶ T) :
    etaleOfOver v T' ⟶ etaleOfOver v T :=
  MorphismProperty.Over.homMk a.left.left
    (congr_arg (fun m : T'.left ⟶ Etale.mk v ↦ m.left) (Over.w a))

@[reassoc]
lemma etaleOfOverMap_hom {T T' : Over (Etale.mk v)} (a : T' ⟶ T) :
    (Etale.map v).map (etaleOfOverMap v a) ≫ etaleOfOverHom v T =
      etaleOfOverHom v T' ≫ a.left :=
  MorphismProperty.Over.Hom.ext (by
    change a.left.left ≫ 𝟙 _ = 𝟙 _ ≫ a.left.left
    rw [Category.comp_id, Category.id_comp])

@[reassoc]
lemma etaleOfOverInv_map {T T' : Over (Etale.mk v)} (a : T' ⟶ T) :
    etaleOfOverInv v T' ≫ (Etale.map v).map (etaleOfOverMap v a) =
      a.left ≫ etaleOfOverInv v T :=
  MorphismProperty.Over.Hom.ext (by
    change 𝟙 _ ≫ a.left.left = a.left.left ≫ 𝟙 _
    rw [Category.comp_id, Category.id_comp])

/-- A morphism between the restrictions of two torsors to the étale site of `V`, with `V` étale
over `Y`, is a morphism `P|V ⟶ Q|V` (on the étale site of `Y` over `V`). -/
noncomputable def overHomOfRestrict (φ : etaleRestrictTorsor v P ⟶ etaleRestrictTorsor v Q) :
    P.over (Etale.mk v) ⟶ Q.over (Etale.mk v) where
  hom :=
    { app T := ↾fun x ↦ Q.obj.map (etaleOfOverInv v T.unop).op
        (φ.hom.app (op (etaleOfOver v T.unop)) (P.obj.map (etaleOfOverHom v T.unop).op x))
      naturality T T' a := by
        refine ConcreteCategory.hom_ext _ _ fun (x : P.obj.obj (op T.unop.left)) ↦ ?_
        change Q.obj.map (etaleOfOverInv v T'.unop).op (φ.hom.app (op (etaleOfOver v T'.unop))
            (P.obj.map (etaleOfOverHom v T'.unop).op (P.obj.map a.unop.left.op x))) =
          Q.obj.map a.unop.left.op (Q.obj.map (etaleOfOverInv v T.unop).op
            (φ.hom.app (op (etaleOfOver v T.unop)) (P.obj.map (etaleOfOverHom v T.unop).op x)))
        rw [← Functor.map_comp_apply, ← op_comp, ← etaleOfOverMap_hom, op_comp,
          Functor.map_comp_apply, ← Functor.map_comp_apply Q.obj, ← op_comp,
          ← etaleOfOverInv_map, op_comp, Functor.map_comp_apply]
        exact congr_arg _ (NatTrans.naturality_apply φ.hom (etaleOfOverMap v a.unop).op
          (P.obj.map (etaleOfOverHom v T.unop).op x)) }
  map_smul T g x := by
    let g' : G.obj (op T.unop.left) := g
    let x' : P.obj.obj (op T.unop.left) := x
    have h₁ : P.obj.map (etaleOfOverHom v T.unop).op (g' • x') =
        G.map (etaleOfOverHom v T.unop).op g' • P.obj.map (etaleOfOverHom v T.unop).op x' :=
      P.map_smul' _ g' x'
    let z : Q.obj.obj (op ((Etale.map v).obj (etaleOfOver v T.unop))) :=
      φ.hom.app (op (etaleOfOver v T.unop)) (P.obj.map (etaleOfOverHom v T.unop).op x')
    have h₂ : φ.hom.app (op (etaleOfOver v T.unop)) (G.map (etaleOfOverHom v T.unop).op g' •
        P.obj.map (etaleOfOverHom v T.unop).op x' :
          P.obj.obj (op ((Etale.map v).obj (etaleOfOver v T.unop)))) =
        (G.map (etaleOfOverHom v T.unop).op g' • z) :=
      φ.map_smul (op (etaleOfOver v T.unop)) (G.map (etaleOfOverHom v T.unop).op g')
        (P.obj.map (etaleOfOverHom v T.unop).op x')
    have h₃ : Q.obj.map (etaleOfOverInv v T.unop).op (G.map (etaleOfOverHom v T.unop).op g' • z) =
        G.map (etaleOfOverInv v T.unop).op (G.map (etaleOfOverHom v T.unop).op g') •
          Q.obj.map (etaleOfOverInv v T.unop).op z := Q.map_smul' _ _ z
    have h₄ : G.map (etaleOfOverInv v T.unop).op (G.map (etaleOfOverHom v T.unop).op g') = g' := by
      rw [← Functor.map_comp_apply, ← op_comp, etaleOfOverInv_hom, op_id]
      exact Functor.map_id_apply G _ g'
    rw [h₄] at h₃
    exact (congr_arg (fun y ↦ Q.obj.map (etaleOfOverInv v T.unop).op
      (φ.hom.app (op (etaleOfOver v T.unop)) y)) h₁).trans ((congr_arg _ h₂).trans h₃)

end Restrict

/-- The sections of a sheaf over isomorphic objects: if two étale `Y`-schemes are isomorphic over
`Y` and one has a section of `F`, so has the other. -/
lemma nonempty_obj_of_hom (F : Sheaf Y.smallEtaleTopology (Type u)) {W W' : Y.Etale} (f : W' ⟶ W)
    (h : Nonempty (F.obj.obj (op W))) : Nonempty (F.obj.obj (op W')) :=
  h.map (F.obj.map f.op)

/-- For `f : X ⟶ Y` and `V` étale over `Y`, isomorphic restrictions of `P` and `Q` to `X ×_Y V`
amount to a section over `V` of the direct image of `Hom(P, Q)`. -/
theorem nonempty_etalePushforward_homSheaf_iff {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (f : X ⟶ Y)
    (P Q : Torsor X.smallEtaleTopology G) {V : Scheme.{u}} (v : V ⟶ Y) [Etale v] :
    Nonempty (((etalePushforward f).obj (Torsor.homSheaf P Q)).obj.obj (op (Etale.mk v))) ↔
      Nonempty (etaleRestrictTorsor (pullback.fst f v) P ≅
        etaleRestrictTorsor (pullback.fst f v) Q) := by
  let a : (Etale.pullback f).obj (Etale.mk v) ⟶ Etale.mk (pullback.fst f v) :=
    MorphismProperty.Over.homMk (pullbackSymmetry _ _).hom (pullbackSymmetry_hom_comp_fst _ _)
  let b : Etale.mk (pullback.fst f v) ⟶ (Etale.pullback f).obj (Etale.mk v) :=
    MorphismProperty.Over.homMk (pullbackSymmetry _ _).inv (pullbackSymmetry_inv_comp_snd _ _)
  constructor
  · intro h
    have h' : Nonempty ((Torsor.homSheaf P Q).obj.obj (op (Etale.mk (pullback.fst f v)))) :=
      nonempty_obj_of_hom _ b h
    exact h'.map fun φ ↦ asIso (restrictHomOfOver (pullback.fst f v)
      (Torsor.homSheafEquiv P Q _ φ))
  · rintro ⟨e⟩
    exact nonempty_obj_of_hom (Torsor.homSheaf P Q) a
      ⟨(Torsor.homSheafEquiv P Q _).symm (overHomOfRestrict (pullback.fst f v) e.hom)⟩

/-- For `h : X' ⟶ X` and `f' : X' ⟶ Y'`, if the inverse images of two torsors `P`, `Q` on `X` become
isomorphic on `X' ×_{Y'} V'`, then `f'_* h^* Hom(P, Q)` has a section over `V'`. -/
theorem nonempty_etalePushforward_etalePullback_homSheaf {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat))
    {X' Y' : Scheme.{u}} (h : X' ⟶ X) (f' : X' ⟶ Y') (P Q : Torsor X.smallEtaleTopology G)
    {V' : Scheme.{u}} (v' : V' ⟶ Y') [Etale v']
    (H : Nonempty (etaleRestrictTorsor (pullback.fst f' v') (etalePullbackTorsor h hG P) ≅
      etaleRestrictTorsor (pullback.fst f' v') (etalePullbackTorsor h hG Q))) :
    Nonempty (((etalePushforward f').obj ((etalePullback h).obj (Torsor.homSheaf P Q))).obj.obj
      (op (Etale.mk v'))) := by
  let a : (Etale.pullback f').obj (Etale.mk v') ⟶ Etale.mk (pullback.fst f' v') :=
    MorphismProperty.Over.homMk (pullbackSymmetry _ _).hom (pullbackSymmetry_hom_comp_fst _ _)
  obtain ⟨e⟩ := H
  exact nonempty_obj_of_hom ((etalePullback h).obj (Torsor.homSheaf P Q)) a
    (Torsor.exists_section_map_homSheaf P Q (etalePullback h) hG
    (overHomOfRestrict (pullback.fst f' v') e.hom))

/-- For `h : X' ⟶ X` and `f' : X' ⟶ Y'`, a section of `f'_* h^* Hom(P, Q)` over `V'` makes the
inverse images of `P` and `Q` isomorphic on `X' ×_{Y'} V'`. -/
theorem nonempty_etaleRestrictTorsor_iso_of_etalePushforward {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat))
    {X' Y' : Scheme.{u}} (h : X' ⟶ X) (f' : X' ⟶ Y') (P Q : Torsor X.smallEtaleTopology G)
    {V' : Scheme.{u}} (v' : V' ⟶ Y') [Etale v']
    (H : Nonempty (((etalePushforward f').obj ((etalePullback h).obj
      (Torsor.homSheaf P Q))).obj.obj (op (Etale.mk v')))) :
    Nonempty (etaleRestrictTorsor (pullback.fst f' v') (etalePullbackTorsor h hG P) ≅
      etaleRestrictTorsor (pullback.fst f' v') (etalePullbackTorsor h hG Q)) := by
  let b : Etale.mk (pullback.fst f' v') ⟶ (Etale.pullback f').obj (Etale.mk v') :=
    MorphismProperty.Over.homMk (pullbackSymmetry _ _).inv (pullbackSymmetry_inv_comp_snd _ _)
  have H' : Nonempty (((etalePullback h).obj (Torsor.homSheaf P Q)).obj.obj
      (op (Etale.mk (pullback.fst f' v')))) := nonempty_obj_of_hom _ b H
  obtain ⟨σ⟩ := H'
  obtain ⟨φ⟩ := Torsor.nonempty_hom_of_section_map_homSheaf P Q (etalePullback h) hG σ
  exact ⟨asIso (restrictHomOfOver (pullback.fst f' v') φ)⟩

/-- If `g^* F` has a section over an étale neighbourhood of `y'`, then `F` has a section over an
étale neighbourhood of `g y'`. -/
theorem exists_nonempty_of_nonempty_etalePullback {Y' : Scheme.{u}} (g : Y' ⟶ Y)
    (F : Sheaf Y.smallEtaleTopology (Type u)) {V' : Scheme.{u}} (v' : V' ⟶ Y') [Etale v']
    (H : Nonempty (((etalePullback g).obj F).obj.obj (op (Etale.mk v')))) {y' : Y'}
    (hy' : y' ∈ Set.range v') :
    ∃ (V : Scheme.{u}) (v : V ⟶ Y) (_ : Etale v), g y' ∈ Set.range v ∧
      Nonempty (F.obj.obj (op (Etale.mk v))) := by
  -- the open subset of `Y` over which `F` has sections locally
  have hopen : IsOpen {y : Y | ∃ (V : Scheme.{u}) (v : V ⟶ Y) (_ : Etale v),
      Nonempty (F.obj.obj (op (Etale.mk v))) ∧ y ∈ Set.range v} := by
    rw [isOpen_iff_forall_mem_open]
    rintro y ⟨V, v, hv, hF, hy⟩
    exact ⟨Set.range v, fun z hz ↦ ⟨V, v, hv, hF, hz⟩, v.isOpenMap.isOpen_range, hy⟩
  let O : Y.Opens := ⟨_, hopen⟩
  let O' : Y'.Opens := g ⁻¹ᵁ O
  -- `F` maps to the direct image of the sheaf represented by `O'`
  have hlift : ∀ (V : Scheme.{u}) (v : V ⟶ Y) [Etale v],
      Nonempty (F.obj.obj (op (Etale.mk v))) →
      Set.range (pullback.snd v g) ⊆ Set.range O'.ι := by
    intro V v hv hV
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    change g (pullback.snd v g z) ∈ O
    rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]
    exact ⟨V, v, hv, hV, _, rfl⟩
  let l : ∀ V : Y.Etale, F.obj.obj (op V) → ((Etale.pullback g).obj V ⟶ Etale.mk O'.ι) :=
    fun V x ↦
      haveI : Etale V.hom := V.prop
      MorphismProperty.Over.homMk
        (IsOpenImmersion.lift O'.ι (pullback.snd V.hom g) (hlift V.left V.hom ⟨x⟩))
        (IsOpenImmersion.lift_fac _ _ _)
  have hl : ∀ (W : Y'.Etale) (m m' : W ⟶ Etale.mk O'.ι), m = m' := by
    intro W m m'
    refine MorphismProperty.Over.Hom.ext ?_
    have h₁ : m.left ≫ O'.ι = W.hom := MorphismProperty.Over.w m
    have h₂ : m'.left ≫ O'.ι = W.hom := MorphismProperty.Over.w m'
    exact (cancel_mono O'.ι).1 (h₁.trans h₂.symm)
  let σ : F ⟶ (etalePushforward g).obj (Y'.smallEtaleTopology.yoneda.obj (Etale.mk O'.ι)) :=
    ObjectProperty.homMk
      { app V := ↾fun x ↦ l V.unop x
        naturality V W f := ConcreteCategory.hom_ext _ _ fun x ↦ hl _ _ _ }
  let τ : (etalePullback g).obj F ⟶ Y'.smallEtaleTopology.yoneda.obj (Etale.mk O'.ι) :=
    ((etaleAdjunction g).homEquiv _ _).symm σ
  obtain ⟨x⟩ := H
  let m : Etale.mk v' ⟶ Etale.mk O'.ι := τ.hom.app (op (Etale.mk v')) x
  let n : V' ⟶ O' := m.left
  have hm : n ≫ O'.ι = v' := MorphismProperty.Over.w m
  obtain ⟨z, rfl⟩ := hy'
  have hz : v' z ∈ O' := by
    have h : O'.ι (n z) = v' z := by rw [← Scheme.Hom.comp_apply, hm]
    rw [← h]
    exact (n z).2
  obtain ⟨V, v, hv, hV, hy⟩ := hz
  exact ⟨V, v, hv, hy, hV⟩

section Local

variable {A B : Sheaf Y.smallEtaleTopology (Type u)} (φ : A ⟶ B)

/-- A morphism of étale sheaves whose restriction to an étale `V` is an isomorphism is bijective on
the sections over the étale schemes over `V`. -/
lemma bijective_app_of_isIso_etalePullback {V : Scheme.{u}} (v : V ⟶ Y) [Etale v]
    [H : IsIso ((etalePullback v).map φ)] {T : Y.Etale} (t : T ⟶ Etale.mk v) :
    Function.Bijective (φ.hom.app (op T)) := by
  have h₁ : IsIso ((etaleRestrict v).map φ) := (NatIso.isIso_map_iff
    (etalePullbackIsoRestrict v) φ).1 H
  let W := etaleOfOver v (Over.mk t)
  have h₂ : Function.Bijective (((etaleRestrict v).map φ).hom.app (op W)) :=
    Torsor.bijective_hom_app_of_isIso _ _
  have h₃ : Function.Bijective (φ.hom.app (op ((Etale.map v).obj W))) := h₂
  let i : (Etale.map v).obj W ≅ T :=
    ⟨etaleOfOverHom v (Over.mk t), etaleOfOverInv v (Over.mk t),
      etaleOfOverHom_inv v (Over.mk t), etaleOfOverInv_hom v (Over.mk t)⟩
  have hi (C : Sheaf Y.smallEtaleTopology (Type u)) : Function.Bijective (C.obj.map i.hom.op) :=
    (isIso_iff_bijective _).1 (C.obj.mapIso i.op).isIso_hom
  have e : φ.hom.app (op ((Etale.map v).obj W)) ∘ A.obj.map i.hom.op =
      B.obj.map i.hom.op ∘ φ.hom.app (op T) :=
    funext fun x ↦ NatTrans.naturality_apply φ.hom i.hom.op x
  have h₄ := h₃.comp (hi A)
  rw [e] at h₄
  exact (Function.Bijective.of_comp_iff' (hi B) _).1 h₄

/-- A morphism of étale sheaves whose restriction to an étale `V` is a monomorphism is injective on
the sections over the étale schemes over `V`. -/
lemma injective_app_of_mono_etalePullback {V : Scheme.{u}} (v : V ⟶ Y) [Etale v]
    [H : Mono ((etalePullback v).map φ)] {T : Y.Etale} (t : T ⟶ Etale.mk v) :
    Function.Injective (φ.hom.app (op T)) := by
  have h₁ : Mono ((etaleRestrict v).map φ) := by
    have e : (etaleRestrict v).map φ = (etalePullbackIsoRestrict v).inv.app A ≫
        (etalePullback v).map φ ≫ (etalePullbackIsoRestrict v).hom.app B := by simp
    rw [e]
    infer_instance
  let W := etaleOfOver v (Over.mk t)
  have h₂ : Function.Injective (((etaleRestrict v).map φ).hom.app (op W)) := by
    have : Mono ((sheafToPresheaf _ _).map ((etaleRestrict v).map φ)) := inferInstance
    exact (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 this (op W))
  have h₃ : Function.Injective (φ.hom.app (op ((Etale.map v).obj W))) := h₂
  let i : (Etale.map v).obj W ≅ T :=
    ⟨etaleOfOverHom v (Over.mk t), etaleOfOverInv v (Over.mk t),
      etaleOfOverHom_inv v (Over.mk t), etaleOfOverInv_hom v (Over.mk t)⟩
  have hi (C : Sheaf Y.smallEtaleTopology (Type u)) : Function.Bijective (C.obj.map i.hom.op) :=
    (isIso_iff_bijective _).1 (C.obj.mapIso i.op).isIso_hom
  intro x y hxy
  apply (hi A).1
  apply h₃
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hxy]

/-- The étale neighbourhoods `V` with a property cover `W` if the points of the image of `W` have
such neighbourhoods. -/
lemma sieve_mem_smallEtaleTopology_of_forall_exists (p : ∀ ⦃V : Scheme.{u}⦄ (v : V ⟶ Y) [Etale v], Prop)
    (W : Y.Etale) (H : ∀ w : W.left, ∃ (V : Scheme.{u}) (v : V ⟶ Y) (_ : Etale v),
      W.hom w ∈ Set.range v ∧ p v) :
    (⟨fun T _ ↦ ∃ (V : Scheme.{u}) (v : V ⟶ Y) (_ : Etale v), p v ∧ Nonempty (T ⟶ Etale.mk v),
      fun ⟨V, v, hv, hp, ⟨t⟩⟩ g ↦ ⟨V, v, hv, hp, ⟨g ≫ t⟩⟩⟩ : Sieve W) ∈
        Y.smallEtaleTopology W := by
  rw [mem_smallEtaleTopology_iff]
  intro w
  obtain ⟨V, v, hv, ⟨z, hz⟩, hp⟩ := H w
  have : Etale W.hom := W.prop
  let q : pullback W.hom v ⟶ Y := pullback.fst W.hom v ≫ W.hom
  obtain ⟨y, hy, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := W.hom) (g := v) w z hz.symm
  exact ⟨Etale.mk q, MorphismProperty.Over.homMk (pullback.fst W.hom v) rfl, y,
    ⟨V, v, hv, hp, ⟨MorphismProperty.Over.homMk (pullback.snd W.hom v)
      pullback.condition.symm⟩⟩, hy⟩

/-- A morphism of étale sheaves `A ⟶ B` is an isomorphism if every point in the image of an étale
`W` over which `B` has a section has an étale neighbourhood on which it is an isomorphism. -/
theorem isIso_of_forall_exists_isIso_etalePullback
    (H : ∀ (W : Y.Etale), Nonempty (B.obj.obj (op W)) → ∀ w : W.left,
      ∃ (V : Scheme.{u}) (v : V ⟶ Y) (_ : Etale v), W.hom w ∈ Set.range v ∧
        IsIso ((etalePullback v).map φ)) : IsIso φ := by
  have hb : ∀ W : Y.Etale, Function.Bijective (φ.hom.app (op W)) := by
    intro W
    by_cases hW : Nonempty (B.obj.obj (op W))
    · refine bijective_app_of_forall_mem ((isSheaf_iff_isSheaf_of_type _ _).1 A.property)
        ((isSheaf_iff_isSheaf_of_type _ _).1 B.property) _
        (sieve_mem_smallEtaleTopology_of_forall_exists (fun V v _ ↦ IsIso ((etalePullback v).map φ)) W
          (H W hW)) ?_
      rintro T f ⟨V, v, hv, hp, ⟨t⟩⟩
      exact bijective_app_of_isIso_etalePullback φ v t
    · have : IsEmpty (B.obj.obj (op W)) := not_nonempty_iff.1 hW
      have : IsEmpty (A.obj.obj (op W)) := Function.isEmpty (φ.hom.app (op W))
      exact ⟨fun x ↦ isEmptyElim x, fun y ↦ isEmptyElim y⟩
  have : IsIso φ.hom := by
    rw [NatTrans.isIso_iff_isIso_app]
    exact fun W ↦ (isIso_iff_bijective _).2 (hb W.unop)
  have : IsIso ((sheafToPresheaf _ (Type u)).map φ) := this
  exact isIso_of_fully_faithful (sheafToPresheaf _ (Type u)) φ

/-- A morphism of étale sheaves `A ⟶ B` is a monomorphism if every point in the image of an étale
`W` over which `A` has a section has an étale neighbourhood on which it is a monomorphism. -/
theorem mono_of_forall_exists_mono_etalePullback
    (H : ∀ (W : Y.Etale), Nonempty (A.obj.obj (op W)) → ∀ w : W.left,
      ∃ (V : Scheme.{u}) (v : V ⟶ Y) (_ : Etale v), W.hom w ∈ Set.range v ∧
        Mono ((etalePullback v).map φ)) : Mono φ := by
  have hb : ∀ W : Y.Etale, Function.Injective (φ.hom.app (op W)) := by
    intro W x y hxy
    refine (((isSheaf_iff_isSheaf_of_type _ _).1 A.property) _
      (sieve_mem_smallEtaleTopology_of_forall_exists (fun V v _ ↦ Mono ((etalePullback v).map φ)) W
        (H W ⟨x⟩))).isSeparatedFor.ext ?_
    rintro T f ⟨V, v, hv, hp, ⟨t⟩⟩
    apply injective_app_of_mono_etalePullback φ v t
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hxy]
  have : Mono φ.hom := by
    rw [NatTrans.mono_iff_mono_app]
    exact fun W ↦ (mono_iff_injective _).2 (hb W.unop)
  have : Mono ((sheafToPresheaf _ (Type u)).map φ) := this
  exact (sheafToPresheaf _ (Type u)).mono_of_mono_map this

end Local

section OverIso

variable {P Q : Torsor Y.smallEtaleTopology G}

/-- If `P` and `Q` become isomorphic on an étale `V`, then `Hom(P, Q)` and `^P G` become isomorphic
on `V`. -/
theorem nonempty_etalePullback_homSheaf_iso {V : Scheme.{u}} (v : V ⟶ Y) [Etale v]
    (e : etaleRestrictTorsor v P ≅ etaleRestrictTorsor v Q) :
    Nonempty ((etalePullback v).obj (Torsor.homSheaf P Q) ≅
      (etalePullback v).obj (Torsor.twistSheaf P)) := by
  let φ₀ : P.over (Etale.mk v) ≅ Q.over (Etale.mk v) := asIso (overHomOfRestrict v e.hom)
  let c : ∀ W : V.Etale, (Etale.map v).obj W ⟶ Etale.mk v := fun W ↦
    MorphismProperty.Over.homMk W.hom rfl
  let φ : ∀ W : V.Etale, P.over ((Etale.map v).obj W) ⟶ Q.over ((Etale.map v).obj W) := fun W ↦
    Torsor.homRestrict P Q (c W) φ₀.hom
  have hφ : ∀ ⦃W W' : V.Etale⦄ (f : W' ⟶ W),
      Torsor.homRestrict P Q ((Etale.map v).map f) (φ W) = φ W' := by
    intro W W' f
    have hc : (Etale.map v).map f ≫ c W = c W' :=
      MorphismProperty.Over.Hom.ext (MorphismProperty.Over.w f)
    have h := Functor.map_comp_apply (Torsor.homLargePresheaf P Q) (c W).op
      ((Etale.map v).map f).op φ₀.hom
    rw [← op_comp, hc] at h
    exact h.symm
  have j : (etaleRestrict v).obj (Torsor.homSheaf P Q) ≅
      (etaleRestrict v).obj (Torsor.homSheaf P P) :=
    Torsor.sheafIsoOfEquiv (fun W ↦ (Torsor.homShrink P Q ((Etale.map v).obj W)).symm.trans
      ((Iso.homToEquiv (asIso (φ W)).symm).trans
        (Torsor.homShrink P P ((Etale.map v).obj W)))) (by
      intro W W' f ψ
      obtain ⟨ψ, rfl⟩ := (Torsor.homShrink P Q ((Etale.map v).obj W)).surjective ψ
      have h₁ := Torsor.homPresheaf_map P Q ((Etale.map v).map f) ψ
      have h₂ := Torsor.homPresheaf_map P P ((Etale.map v).map f) (ψ ≫ inv (φ W))
      have h₃ : Torsor.homRestrict P P ((Etale.map v).map f) (ψ ≫ inv (φ W)) =
          Torsor.homRestrict P Q ((Etale.map v).map f) ψ ≫ inv (φ W') := by
        rw [IsIso.eq_comp_inv, ← hφ f]
        change (Torsor.overMapFunctor _ G ((Etale.map v).map f)).map (ψ ≫ inv (φ W)) ≫
          (Torsor.overMapFunctor _ G ((Etale.map v).map f)).map (φ W) =
            (Torsor.overMapFunctor _ G ((Etale.map v).map f)).map ψ
        rw [← Functor.map_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      change Torsor.homShrink P P _ ((Torsor.homShrink P Q _).symm
          ((Torsor.homPresheaf P Q).map ((Etale.map v).map f).op (Torsor.homShrink P Q _ ψ)) ≫
            inv (φ W')) =
        (Torsor.homPresheaf P P).map ((Etale.map v).map f).op (Torsor.homShrink P P _
          ((Torsor.homShrink P Q _).symm (Torsor.homShrink P Q _ ψ) ≫ inv (φ W)))
      rw [h₁, Equiv.symm_apply_apply, Equiv.symm_apply_apply, h₂, h₃])
  exact ⟨(etalePullbackIsoRestrict v).app _ ≪≫ j ≪≫ ((etalePullbackIsoRestrict v).app _).symm ≪≫
    (etalePullback v).mapIso (Torsor.twistSheafIsoHomSheaf P).symm⟩

end OverIso

end AlgebraicGeometry.Scheme
