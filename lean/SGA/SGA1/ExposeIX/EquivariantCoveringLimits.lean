/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.QuotientCoverings

/-!
# SGA 1, IX.5.8: limits and colimits of equivariant coverings

Let a group `Γ` act on a scheme `S'`. We show that limits and colimits of étale coverings of `S'`
with a compatible action of `Γ` are computed on the underlying étale coverings:

* `EquivariantCovering.forget`: the functor which forgets the action;
* `EquivariantCovering.hasLimit`, `EquivariantCovering.preservesLimit_forget`, and the same for
  colimits.

A map `X ⟶ Y` over the automorphism `T γ` of `S'` is the same as a map `X_γ ⟶ Y` over `S'`, where
`X_γ` is `X` with the structure map `X ⟶ S'` followed by `T γ`. It is also the same as a map
`X ⟶ Y_{γ⁻¹}`. So an action of `Γ` on a limit, or on a colimit, is given by the universal property.
-/

universe u v w

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA1.ExposeIX

open ExposeV

variable {S' : Scheme.{u}} {Γ : Type u} [Group Γ] {T : Γ → (S' ⟶ S')}

namespace EquivariantCovering

variable (T) in
/-- The functor which forgets the action. -/
@[simps]
def forget : EquivariantCovering T ⥤ FEt S' where
  obj E := E.X
  map f := Hom.hom f

instance : (forget T).Faithful where
  map_injective h := Hom.ext h

instance : (forget T).ReflectsIsomorphisms where
  reflects {E E'} f h := by
    let e : E.X ≅ E'.X := @asIso _ _ _ _ (Hom.hom f) h
    have : f = (isoMk e fun γ ↦ Hom.act_comp f γ).hom := Hom.ext rfl
    rw [this]
    infer_instance

section Twist

/-- The covering `X ⟶ S'` followed by the automorphism `T γ` of `S'`. -/
def twist (hT : IsRightAction T) (γ : Γ) (X : FEt S') : FEt S' where
  left := X.left
  right := X.right
  hom := X.hom ≫ T γ
  prop := by
    have : IsIso (T γ) := ⟨T γ⁻¹, by rw [← hT.map_mul, mul_inv_cancel, hT.map_one],
      by rw [← hT.map_mul, inv_mul_cancel, hT.map_one]⟩
    exact MorphismProperty.RespectsIso.postcomp (P := finiteEtaleHom) (T γ) X.hom X.prop

variable (hT : IsRightAction T) {X Y : FEt S'} {γ : Γ}

/-- A map over `T γ` is a map from the twist by `γ`. -/
def twistHom (f : X.left ⟶ Y.left) (hf : f ≫ Y.hom = X.hom ≫ T γ) : twist hT γ X ⟶ Y :=
  MorphismProperty.Over.homMk f hf

/-- A map over `T γ` is a map to the twist by `γ⁻¹`. -/
def homTwist (f : X.left ⟶ Y.left) (hf : f ≫ Y.hom = X.hom ≫ T γ) : X ⟶ twist hT γ⁻¹ Y :=
  MorphismProperty.Over.homMk f (by
    change f ≫ Y.hom ≫ T γ⁻¹ = X.hom
    have h : T γ ≫ T γ⁻¹ = 𝟙 S' := by rw [← hT.map_mul, mul_inv_cancel, hT.map_one]
    calc f ≫ Y.hom ≫ T γ⁻¹ = (f ≫ Y.hom) ≫ T γ⁻¹ := (Category.assoc _ _ _).symm
      _ = (X.hom ≫ T γ) ≫ T γ⁻¹ := by rw [hf]
      _ = X.hom ≫ T γ ≫ T γ⁻¹ := Category.assoc _ _ _
      _ = X.hom := by rw [h]; exact Category.comp_id _)

lemma left_comp_hom_of_homTwist (f : X ⟶ twist hT γ⁻¹ Y) :
    (show X.left ⟶ Y.left from f.left) ≫ Y.hom = X.hom ≫ T γ := by
  have h : T γ⁻¹ ≫ T γ = 𝟙 S' := by rw [← hT.map_mul, inv_mul_cancel, hT.map_one]
  have hw : (show X.left ⟶ Y.left from f.left) ≫ Y.hom ≫ T γ⁻¹ = X.hom :=
    MorphismProperty.Over.w f
  rw [← hw, Category.assoc, Category.assoc, h]
  exact congrArg _ (Category.comp_id _).symm

end Twist

section Limits

variable {J : Type v} [Category.{w} J] (K : J ⥤ EquivariantCovering T)

/-- The projection of a cone, as a morphism of schemes. -/
def proj (c : Cone (K ⋙ forget T)) (j : J) : c.pt.left ⟶ (K.obj j).X.left := (c.π.app j).left

lemma proj_hom (c : Cone (K ⋙ forget T)) (j : J) : proj K c j ≫ (K.obj j).X.hom = c.pt.hom :=
  MorphismProperty.Over.w (c.π.app j)

lemma proj_comp (c : Cone (K ⋙ forget T)) {i j : J} (φ : i ⟶ j) :
    proj K c i ≫ (Hom.hom (K.map φ)).left = proj K c j :=
  congrArg (fun k ↦ k.left) (c.w φ)

variable (hT : IsRightAction T)

/-- The cone which defines the action of `γ` on a limit. -/
def actCone (c : Cone (K ⋙ forget T)) (γ : Γ) : Cone (K ⋙ forget T) where
  pt := twist hT γ c.pt
  π :=
    { app := fun j ↦ twistHom hT (Y := (K.obj j).X) (proj K c j ≫ (K.obj j).act γ) (by
        rw [Category.assoc, (K.obj j).act_hom, ← Category.assoc, proj_hom])
      naturality := fun i j φ ↦ by
        apply MorphismProperty.Over.Hom.ext
        change 𝟙 _ ≫ proj K c j ≫ (K.obj j).act γ =
          (proj K c i ≫ (K.obj i).act γ) ≫ (Hom.hom (K.map φ)).left
        rw [Category.id_comp, Category.assoc, Hom.act_comp, ← Category.assoc, proj_comp] }

variable {c : Cone (K ⋙ forget T)} (hc : IsLimit c)

/-- The action of `γ` on a limit of equivariant coverings. -/
def limitAct (γ : Γ) : c.pt.left ⟶ c.pt.left := (hc.lift (actCone K hT c γ)).left

lemma limitAct_comp (γ : Γ) (j : J) :
    limitAct K hT hc γ ≫ proj K c j = proj K c j ≫ (K.obj j).act γ :=
  congrArg (fun k ↦ k.left) (hc.fac (actCone K hT c γ) j)

lemma limitAct_hom (γ : Γ) : limitAct K hT hc γ ≫ c.pt.hom = c.pt.hom ≫ T γ :=
  MorphismProperty.Over.w (hc.lift (actCone K hT c γ))

include hc hT in
/-- Two maps over `T γ` to a limit are equal if their projections are equal. -/
lemma limit_hom_ext {X : FEt S'} (γ : Γ) {f f' : X.left ⟶ c.pt.left}
    (hf : f ≫ c.pt.hom = X.hom ≫ T γ) (hf' : f' ≫ c.pt.hom = X.hom ≫ T γ)
    (h : ∀ j, f ≫ proj K c j = f' ≫ proj K c j) : f = f' := by
  have h1 : twistHom hT f hf = twistHom hT f' hf' := hc.hom_ext fun j ↦
    MorphismProperty.Over.Hom.ext (h j)
  exact congrArg (fun k ↦ k.left) h1

/-- The limit of equivariant coverings. -/
def limitObj : EquivariantCovering T where
  X := c.pt
  act := limitAct K hT hc
  isRightAction :=
    { map_one := by
        refine limit_hom_ext K hT hc (X := c.pt) 1 (limitAct_hom K hT hc 1) ?_ fun j ↦ ?_
        · rw [hT.map_one]
          exact (Category.id_comp _).trans (Category.comp_id _).symm
        · rw [limitAct_comp, (K.obj j).isRightAction.map_one]
          exact (Category.comp_id _).trans (Category.id_comp _).symm
      map_mul := fun γ δ ↦ by
        refine limit_hom_ext K hT hc (X := c.pt) (γ * δ) (limitAct_hom K hT hc _) ?_ fun j ↦ ?_
        · rw [Category.assoc, limitAct_hom, ← Category.assoc, limitAct_hom, hT.map_mul,
            Category.assoc]
        · rw [limitAct_comp, (K.obj j).isRightAction.map_mul, Category.assoc, limitAct_comp,
            ← Category.assoc, ← Category.assoc, limitAct_comp] }
  act_hom := limitAct_hom K hT hc

/-- The limit cone. -/
def limitCone : Cone K where
  pt := limitObj K hT hc
  π :=
    { app := fun j ↦ ⟨c.π.app j, fun γ ↦ limitAct_comp K hT hc γ j⟩
      naturality := fun _ _ φ ↦ Hom.ext (c.π.naturality φ) }

/-- The limit cone is a limit. -/
def limitConeIsLimit : IsLimit (limitCone K hT hc) where
  lift s := ⟨hc.lift ((forget T).mapCone s), fun γ ↦ by
    let l : s.pt.X.left ⟶ c.pt.left := (hc.lift ((forget T).mapCone s)).left
    have hl : l ≫ c.pt.hom = s.pt.X.hom := MorphismProperty.Over.w (hc.lift ((forget T).mapCone s))
    have hj (j : J) : l ≫ proj K c j = (Hom.hom (s.π.app j)).left :=
      congrArg (fun k ↦ k.left) (hc.fac ((forget T).mapCone s) j)
    change s.pt.act γ ≫ l = l ≫ limitAct K hT hc γ
    refine limit_hom_ext K hT hc (X := s.pt.X) γ ?_ ?_ fun j ↦ ?_
    · rw [Category.assoc, hl, s.pt.act_hom]
    · rw [Category.assoc, limitAct_hom, ← Category.assoc, hl]
    · rw [Category.assoc, hj, Category.assoc, limitAct_comp, ← Category.assoc, hj,
        Hom.act_comp]⟩
  fac s j := Hom.ext (hc.fac ((forget T).mapCone s) j)
  uniq s m hm := Hom.ext (hc.uniq ((forget T).mapCone s) (Hom.hom m) fun j ↦
    congrArg Hom.hom (hm j))

include hT

lemma hasLimit [HasLimit (K ⋙ forget T)] : HasLimit K :=
  ⟨⟨_, limitConeIsLimit K hT (limit.isLimit (K ⋙ forget T))⟩⟩

lemma preservesLimit_forget [HasLimit (K ⋙ forget T)] : PreservesLimit K (forget T) :=
  preservesLimit_of_preserves_limit_cone
    (limitConeIsLimit K hT (limit.isLimit (K ⋙ forget T)))
    ((limit.isLimit (K ⋙ forget T)).ofIsoLimit (Cone.ext (Iso.refl _) fun j ↦
      (Category.id_comp ((limit.cone (K ⋙ forget T)).π.app j)).symm))

end Limits

section Colimits

variable {J : Type v} [Category.{w} J] (K : J ⥤ EquivariantCovering T)

/-- The inclusion in a cocone, as a morphism of schemes. -/
def incl (c : Cocone (K ⋙ forget T)) (j : J) : (K.obj j).X.left ⟶ c.pt.left := (c.ι.app j).left

lemma incl_hom (c : Cocone (K ⋙ forget T)) (j : J) : incl K c j ≫ c.pt.hom = (K.obj j).X.hom :=
  MorphismProperty.Over.w (c.ι.app j)

lemma comp_incl (c : Cocone (K ⋙ forget T)) {i j : J} (φ : i ⟶ j) :
    (Hom.hom (K.map φ)).left ≫ incl K c j = incl K c i :=
  congrArg (fun k ↦ k.left) (c.w φ)

variable (hT : IsRightAction T)

/-- The cocone which defines the action of `γ` on a colimit. -/
def actCocone (c : Cocone (K ⋙ forget T)) (γ : Γ) : Cocone (K ⋙ forget T) where
  pt := twist hT γ⁻¹ c.pt
  ι :=
    { app := fun j ↦ homTwist hT (X := (K.obj j).X) (Y := c.pt) ((K.obj j).act γ ≫ incl K c j)
        (by rw [Category.assoc, incl_hom, (K.obj j).act_hom])
      naturality := fun i j φ ↦ by
        apply MorphismProperty.Over.Hom.ext
        change (Hom.hom (K.map φ)).left ≫ (K.obj j).act γ ≫ incl K c j =
          ((K.obj i).act γ ≫ incl K c i) ≫ 𝟙 _
        rw [Category.comp_id, ← Category.assoc, ← Hom.act_comp, Category.assoc, comp_incl] }

variable {c : Cocone (K ⋙ forget T)} (hc : IsColimit c)

/-- The action of `γ` on a colimit of equivariant coverings. -/
def colimitAct (γ : Γ) : c.pt.left ⟶ c.pt.left := (hc.desc (actCocone K hT c γ)).left

lemma comp_colimitAct (γ : Γ) (j : J) :
    incl K c j ≫ colimitAct K hT hc γ = (K.obj j).act γ ≫ incl K c j :=
  congrArg (fun k ↦ k.left) (hc.fac (actCocone K hT c γ) j)

lemma colimitAct_hom (γ : Γ) : colimitAct K hT hc γ ≫ c.pt.hom = c.pt.hom ≫ T γ :=
  left_comp_hom_of_homTwist hT (hc.desc (actCocone K hT c γ))

include hc hT in
/-- Two maps over `T γ` from a colimit are equal if their restrictions are equal. -/
lemma colimit_hom_ext {Y : FEt S'} (γ : Γ) {f f' : c.pt.left ⟶ Y.left}
    (hf : f ≫ Y.hom = c.pt.hom ≫ T γ) (hf' : f' ≫ Y.hom = c.pt.hom ≫ T γ)
    (h : ∀ j, incl K c j ≫ f = incl K c j ≫ f') : f = f' := by
  have h1 : homTwist hT f hf = homTwist hT f' hf' := hc.hom_ext fun j ↦
    MorphismProperty.Over.Hom.ext (h j)
  exact congrArg (fun k ↦ k.left) h1

/-- The colimit of equivariant coverings. -/
def colimitObj : EquivariantCovering T where
  X := c.pt
  act := colimitAct K hT hc
  isRightAction :=
    { map_one := by
        refine colimit_hom_ext K hT hc (Y := c.pt) 1 (colimitAct_hom K hT hc 1) ?_ fun j ↦ ?_
        · rw [hT.map_one]
          exact (Category.id_comp _).trans (Category.comp_id _).symm
        · rw [comp_colimitAct, (K.obj j).isRightAction.map_one]
          exact (Category.id_comp _).trans (Category.comp_id _).symm
      map_mul := fun γ δ ↦ by
        refine colimit_hom_ext K hT hc (Y := c.pt) (γ * δ) (colimitAct_hom K hT hc _) ?_ fun j ↦ ?_
        · rw [Category.assoc, colimitAct_hom, ← Category.assoc, colimitAct_hom, hT.map_mul,
            Category.assoc]
        · rw [comp_colimitAct, (K.obj j).isRightAction.map_mul, ← Category.assoc, comp_colimitAct,
            Category.assoc, Category.assoc, comp_colimitAct] }
  act_hom := colimitAct_hom K hT hc

/-- The colimit cocone. -/
def colimitCocone : Cocone K where
  pt := colimitObj K hT hc
  ι :=
    { app := fun j ↦ ⟨c.ι.app j, fun γ ↦ (comp_colimitAct K hT hc γ j).symm⟩
      naturality := fun _ _ φ ↦ Hom.ext (c.ι.naturality φ) }

/-- The colimit cocone is a colimit. -/
def colimitCoconeIsColimit : IsColimit (colimitCocone K hT hc) where
  desc s := ⟨hc.desc ((forget T).mapCocone s), fun γ ↦ by
    let l : c.pt.left ⟶ s.pt.X.left := (hc.desc ((forget T).mapCocone s)).left
    have hl : l ≫ s.pt.X.hom = c.pt.hom :=
      MorphismProperty.Over.w (hc.desc ((forget T).mapCocone s))
    have hj (j : J) : incl K c j ≫ l = (Hom.hom (s.ι.app j)).left :=
      congrArg (fun k ↦ k.left) (hc.fac ((forget T).mapCocone s) j)
    change colimitAct K hT hc γ ≫ l = l ≫ s.pt.act γ
    refine colimit_hom_ext K hT hc (Y := s.pt.X) γ ?_ ?_ fun j ↦ ?_
    · rw [Category.assoc, hl, colimitAct_hom]
    · rw [Category.assoc, s.pt.act_hom, ← Category.assoc, hl]
    · rw [← Category.assoc, comp_colimitAct, Category.assoc, hj, ← Category.assoc, hj,
        Hom.act_comp]
      rfl⟩
  fac s j := Hom.ext (hc.fac ((forget T).mapCocone s) j)
  uniq s m hm := Hom.ext (hc.uniq ((forget T).mapCocone s) (Hom.hom m) fun j ↦
    congrArg Hom.hom (hm j))

include hT

lemma hasColimit [HasColimit (K ⋙ forget T)] : HasColimit K :=
  ⟨⟨_, colimitCoconeIsColimit K hT (colimit.isColimit (K ⋙ forget T))⟩⟩

lemma preservesColimit_forget [HasColimit (K ⋙ forget T)] : PreservesColimit K (forget T) :=
  preservesColimit_of_preserves_colimit_cocone
    (colimitCoconeIsColimit K hT (colimit.isColimit (K ⋙ forget T)))
    ((colimit.isColimit (K ⋙ forget T)).ofIsoColimit (Cocone.ext (Iso.refl _) fun j ↦
      Category.comp_id ((colimit.cocone (K ⋙ forget T)).ι.app j)))

end Colimits

end EquivariantCovering

end SGA.SGA1.ExposeIX
