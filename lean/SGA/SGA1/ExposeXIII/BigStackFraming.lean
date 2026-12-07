/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.BigStackDescent
import SGA.SGA1.ExposeXIII.ProperCompositionAffine

/-!
# SGA 1, Exposé XIII, 1.4: framed objects

Let `l` be an object of a stack `𝓕` over an `X`-scheme `u : Λ ⟶ X`. A framing of an object `z` over an étale `X`-scheme is an arrow from the inverse image of `l` over
`Λ ×_X z` to `z`.

* `framing hp l`: the framings, as a decoration.
* `framingGroup hp l`: the direct image on `X` of the sheaf of automorphisms of `l`. It acts on framings.
* `framingDiff`: the difference of two framings.
* `isRigid_framing`: if `u` is surjective, a framed object has no automorphisms.

(The direct image is written in two steps, by the identity of `X` and by `u`. This is the form which is used for torsors in `ProperCompositionAffine`.)
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry Opposite

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SGA.SGA1.ExposeXIII.BigStack

variable {X : Scheme.{u}} {𝓕 : Type w} [Category.{u} 𝓕] {p : 𝓕 ⥤ Over X} (hp : p.IsFiberedInGroupoids) (l : 𝓕)

section Base

/-- The part of `Λ` over an étale `X`-scheme. -/
abbrev framingBase (U : X.Etale) : (p.obj l).left.Etale := (Scheme.Etale.pullback (p.obj l).hom).obj ((Scheme.Etale.pullback (𝟙 X)).obj U)

/-- The map between two parts of `Λ`. -/
abbrev framingBaseMap {U V : X.Etale} (m : V ⟶ U) : framingBase (p := p) l V ⟶ framingBase (p := p) l U :=
  (Scheme.Etale.pullback (p.obj l).hom).map ((Scheme.Etale.pullback (𝟙 X)).map m)

/-- The projection from the part of `Λ` to the étale `X`-scheme. -/
def framingPr (U : X.Etale) : (framingBase (p := p) l U).left ⟶ U.left :=
  pullback.fst ((Scheme.Etale.pullback (𝟙 X)).obj U).hom (p.obj l).hom ≫ pullback.fst U.hom (𝟙 X)

lemma framingPr_hom (U : X.Etale) : framingPr (p := p) l U ≫ U.hom = (framingBase (p := p) l U).hom ≫ (p.obj l).hom := by
  have h₁ : pullback.fst U.hom (𝟙 X) ≫ U.hom = ((Scheme.Etale.pullback (𝟙 X)).obj U).hom := pullback.condition.trans (Category.comp_id _)
  rw [framingPr, Category.assoc, h₁]
  exact pullback.condition

lemma framingBaseMap_pr {U V : X.Etale} (m : V ⟶ U) :
    (framingBaseMap (p := p) l m).left ≫ framingPr (p := p) l U = framingPr (p := p) l V ≫ m.left := by
  have h₁ := Scheme.Etale.pullback_map_left_fst (𝟙 X) m
  have h₂ := Scheme.Etale.pullback_map_left_fst (p.obj l).hom ((Scheme.Etale.pullback (𝟙 X)).map m)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst U.hom (𝟙 X)) h₂).trans ((Category.assoc _ _ _).trans ?_))
  exact (congrArg (pullback.fst ((Scheme.Etale.pullback (𝟙 X)).obj V).hom (p.obj l).hom ≫ ·) h₁).trans (Category.assoc _ _ _).symm

instance surjective_framingPr [Surjective (p.obj l).hom] (U : X.Etale) : Surjective (framingPr (p := p) l U) := by
  have h₁ : Surjective (pullback.fst ((Scheme.Etale.pullback (𝟙 X)).obj U).hom (p.obj l).hom) := inferInstance
  have h₂ : Surjective (pullback.fst U.hom (𝟙 X)) := inferInstance
  exact MorphismProperty.comp_mem _ _ _ h₁ h₂

/-- The inverse image of `l` over the part of `Λ`. -/
abbrev framingObj (U : X.Etale) : 𝓕 := res hp l (framingBase l U)

/-- The inverse images of `l`, as a functor. -/
abbrev framingMap {U V : X.Etale} (m : V ⟶ U) : framingObj hp l V ⟶ framingObj hp l U := resMap hp l (framingBaseMap l m)

/-- The projection from the base of the inverse image of `l`. -/
def framingProj (U : X.Etale) : (p.obj (framingObj hp l U)).left ⟶ U.left := resLeft hp l (framingBase l U) ≫ framingPr (p := p) l U

instance [Surjective (p.obj l).hom] (U : X.Etale) : Surjective (framingProj hp l U) :=
  MorphismProperty.comp_mem _ _ _ (inferInstanceAs (Surjective (resLeft hp l (framingBase l U)))) (surjective_framingPr (p := p) l U)

lemma framingProj_hom (U : X.Etale) : framingProj hp l U ≫ U.hom = (p.obj (framingObj hp l U)).hom := by
  rw [framingProj, Category.assoc, framingPr_hom, resLeft_hom]

lemma framingMap_proj {U V : X.Etale} (m : V ⟶ U) : (p.map (framingMap hp l m)).left ≫ framingProj hp l U = framingProj hp l V ≫ m.left := by
  rw [framingProj, framingProj, ← Category.assoc, resMap_left, Category.assoc, Category.assoc, framingBaseMap_pr]

lemma framingMap_id (U : X.Etale) : framingMap hp l (𝟙 U) = 𝟙 _ := by
  rw [framingMap, framingBaseMap, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, resMap_id]

lemma framingMap_comp {U V W : X.Etale} (m : V ⟶ U) (m' : W ⟶ V) : framingMap hp l m' ≫ framingMap hp l m = framingMap hp l (m' ≫ m) := by
  rw [framingMap, framingMap, framingMap, resMap_comp, framingBaseMap, framingBaseMap, framingBaseMap, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp]

end Base

section Framing

/-- A framing of `z`: an arrow from the inverse image of `l` over `Λ ×_X z` to `z`. -/
def Framing (z : EtObj p) : Type u := {ω : framingObj hp l z.U ⟶ z.obj // (p.map ω).left = framingProj hp l z.U}

variable {hp l}

include hp in
lemma Framing.ext_of_comp {z z' : EtObj p} {ω ω' : Framing hp l z'} {a : z'.obj ⟶ z.obj} (h : ω.1 ≫ a = ω'.1 ≫ a) : ω = ω' :=
  Subtype.ext (hom_ext_of_groupoid hp a (Over.OverMorphism.ext (ω.2.trans ω'.2.symm)) h)

lemma Framing.exists_pull {z z' : EtObj p} (a : z'.obj ⟶ z.obj) (ω : Framing hp l z) :
    ∃ ω' : Framing hp l z', ω'.1 ≫ a = framingMap hp l (EtObj.mapU a) ≫ ω.1 := by
  let b : p.obj (framingObj hp l z'.U) ⟶ p.obj z'.obj := Over.homMk (framingProj hp l z'.U) (framingProj_hom hp l z'.U)
  have hb : b ≫ p.map a = p.map (framingMap hp l (EtObj.mapU a) ≫ ω.1) := by
    refine Over.OverMorphism.ext ?_
    rw [p.map_comp, Over.comp_left, Over.comp_left, ω.2, framingMap_proj]
    rfl
  obtain ⟨χ, ⟨hχ, hχ'⟩, -⟩ := hp.unique_lift a (framingMap hp l (EtObj.mapU a) ≫ ω.1) b hb
  exact ⟨⟨χ, by rw [hχ]; rfl⟩, hχ'⟩

/-- The inverse image of a framing. -/
def Framing.pull {z z' : EtObj p} (a : z'.obj ⟶ z.obj) (ω : Framing hp l z) : Framing hp l z' := (exists_pull a ω).choose

lemma Framing.pull_comp {z z' : EtObj p} (a : z'.obj ⟶ z.obj) (ω : Framing hp l z) :
    (pull a ω).1 ≫ a = framingMap hp l (EtObj.mapU a) ≫ ω.1 := (exists_pull a ω).choose_spec

lemma EtObj.mapU_id (z : EtObj p) : EtObj.mapU (z := z) (r := z) (𝟙 z.obj) = 𝟙 z.U :=
  MorphismProperty.Over.Hom.ext (congrArg (fun r ↦ r.left) (p.map_id z.obj))

lemma EtObj.mapU_comp {z z' z'' : EtObj p} (a : z'.obj ⟶ z.obj) (b : z''.obj ⟶ z'.obj) :
    EtObj.mapU (z := z) (r := z'') (b ≫ a) = EtObj.mapU b ≫ EtObj.mapU a :=
  MorphismProperty.Over.Hom.ext (congrArg (fun r ↦ r.left) (p.map_comp b a))

variable (hp l)

/-- The framings, as a decoration. -/
def framing : Decoration p where
  D z := Framing hp l z
  pull a ω := ω.pull a
  pull_id {z} ω := Framing.ext_of_comp (z := z) (a := 𝟙 z.obj) (by
    rw [Framing.pull_comp, EtObj.mapU_id, framingMap_id, Category.id_comp, Category.comp_id])
  pull_pull {z z' z''} a b ω := Framing.ext_of_comp (z := z) (a := b ≫ a) (by
    rw [← Category.assoc, Framing.pull_comp, Category.assoc, Framing.pull_comp, Framing.pull_comp, EtObj.mapU_comp, ← framingMap_comp, Category.assoc])

lemma framing_pull {z z' : EtObj p} (a : z'.obj ⟶ z.obj) (ω : Framing hp l z) : (framing hp l).pull a ω = ω.pull a := rfl

/-- A framed object has no automorphisms, if `Λ` is surjective over `X`. -/
theorem isRigid_framing [Surjective (p.obj l).hom] (H : IsEtalePrestack p) (Hf : IsFaithfulUnder (𝟙 X) p) : (framing hp l).IsRigid := by
  intro z z' i j ω hij h
  have h' : Framing.pull i (show Framing hp l z from ω) = Framing.pull j (show Framing hp l z from ω) := h
  let η := Framing.pull i (show Framing hp l z from ω)
  have hU : EtObj.mapU (z := z) (r := z') i = EtObj.mapU j := MorphismProperty.Over.Hom.ext (congrArg (fun r ↦ r.left) hij)
  have h₁ : η.1 ≫ i = η.1 ≫ j := by
    rw [Framing.pull_comp]
    change _ = (Framing.pull i (show Framing hp l z from ω)).1 ≫ j
    rw [h', Framing.pull_comp, hU]
  refine H.ext i j hij fun y ↦ ?_
  obtain ⟨y₀, hy₀⟩ := (framingProj hp l z'.U).surjective y
  obtain ⟨t', ρ, hρ, ⟨q, hq⟩, z₁, i₁, ω₁, hz₁, h₂, h₃⟩ := Hf i j z'.etale z.etale hij η.1 (etaleOverBaseChange_id _) h₁ y₀
  refine ⟨z₁, i₁, etale_map_left hz₁ z'.etale i₁, ⟨(p.map ω₁).left q, ?_⟩, h₂⟩
  have h₄ : (p.map ω₁).left ≫ (p.map i₁).left = (p.map ρ).left ≫ framingProj hp l z'.U := by
    rw [← Over.comp_left, ← p.map_comp, h₃, p.map_comp, Over.comp_left, η.2]
  rw [← Scheme.Hom.comp_apply, h₄, Scheme.Hom.comp_apply, hq]
  exact hy₀

end Framing

section Group

/-- The direct image on `X` of the sheaf of automorphisms of `l`. -/
abbrev framingGroup : X.Etaleᵒᵖ ⥤ GrpCat.{u} := pushforwardGroup (𝟙 X) (pushforwardGroup (p.obj l).hom (autGroup hp l))

variable {hp l}

lemma framingGroup_map {U V : X.Etale} (m : V ⟶ U) (κ : VertEnd hp (framingObj hp l U)) :
    (framingGroup hp l).map m.op κ = VertEnd.pull (framingMap hp l m) κ := rfl

lemma exists_framingDiff {z : EtObj p} (ω ω' : Framing hp l z) : ∃ κ : VertEnd hp (framingObj hp l z.U), κ.1 ≫ ω'.1 = ω.1 := by
  have h : 𝟙 _ ≫ p.map ω'.1 = p.map ω.1 := by
    rw [Category.id_comp]
    exact Over.OverMorphism.ext (ω'.2.trans ω.2.symm)
  exact ⟨⟨liftHom hp ω'.1 ω.1 (𝟙 _) h, map_liftHom hp _ _ _ h⟩, liftHom_comp hp _ _ _ h⟩

/-- The difference of two framings. -/
def framingDiff {z : EtObj p} (ω ω' : Framing hp l z) : VertEnd hp (framingObj hp l z.U) := (exists_framingDiff ω ω').choose

lemma framingDiff_comp {z : EtObj p} (ω ω' : Framing hp l z) : (framingDiff ω ω').1 ≫ ω'.1 = ω.1 := (exists_framingDiff ω ω').choose_spec

lemma framingDiff_eq {z : EtObj p} {ω ω' : Framing hp l z} {κ : VertEnd hp (framingObj hp l z.U)} (h : κ.1 ≫ ω'.1 = ω.1) : framingDiff ω ω' = κ :=
  VertEnd.ext_of_comp (m := ω'.1) ((framingDiff_comp ω ω').trans h.symm)

lemma framingDiff_mul {z : EtObj p} (ω ω' ω'' : Framing hp l z) : framingDiff ω ω' * framingDiff ω' ω'' = framingDiff ω ω'' :=
  (framingDiff_eq (by rw [VertEnd.mul_val, Category.assoc, framingDiff_comp, framingDiff_comp])).symm

/-- The difference of the inverse images of two framings. -/
lemma framingDiff_pull {z z' : EtObj p} (a : z'.obj ⟶ z.obj) (ω ω' : Framing hp l z) :
    framingDiff (ω.pull a) (ω'.pull a) = VertEnd.pull (framingMap hp l (EtObj.mapU a)) (framingDiff ω ω') := by
  refine framingDiff_eq (Subtype.ext_iff.1 (Framing.ext_of_comp (z := z) (a := a) (ω := ⟨_, ?_⟩) (ω' := ω.pull a) ?_))
  · rw [p.map_comp, Over.comp_left, (VertEnd.pull (framingMap hp l (EtObj.mapU a)) (framingDiff ω ω')).2, (ω'.pull a).2]
    exact Category.id_comp _
  · change (_ ≫ (ω'.pull a).1) ≫ a = _
    rw [Category.assoc, Framing.pull_comp, Framing.pull_comp, ← Category.assoc, VertEnd.pull_comp, Category.assoc, framingDiff_comp]

/-- The change of a framing by an automorphism. -/
def framingAct {z : EtObj p} (κ : VertEnd hp (framingObj hp l z.U)) (ω : Framing hp l z) : Framing hp l z :=
  ⟨κ.1 ≫ ω.1, by
    rw [p.map_comp, κ.2, Category.id_comp]
    exact ω.2⟩

lemma framingDiff_act {z : EtObj p} (κ : VertEnd hp (framingObj hp l z.U)) (ω : Framing hp l z) : framingDiff (framingAct κ ω) ω = κ :=
  framingDiff_eq rfl

lemma framingAct_pull {z z' : EtObj p} (a : z'.obj ⟶ z.obj) (κ : VertEnd hp (framingObj hp l z.U)) (ω : Framing hp l z) :
    (framingAct κ ω).pull a = framingAct (VertEnd.pull (framingMap hp l (EtObj.mapU a)) κ) (ω.pull a) := by
  refine Framing.ext_of_comp (z := z) (a := a) ?_
  change _ = (_ ≫ (ω.pull a).1) ≫ a
  rw [Framing.pull_comp, Category.assoc, Framing.pull_comp, ← Category.assoc, VertEnd.pull_comp, Category.assoc]
  rfl

/-- Two framings with a trivial difference are equal. -/
lemma eq_of_framingDiff_eq_one {z : EtObj p} {ω ω' : Framing hp l z} (h : framingDiff ω ω' = 1) : ω = ω' := by
  have h₁ := framingDiff_comp ω ω'
  rw [h, VertEnd.one_val, Category.id_comp] at h₁
  exact Subtype.ext h₁.symm

end Group

end SGA.SGA1.ExposeXIII.BigStack
