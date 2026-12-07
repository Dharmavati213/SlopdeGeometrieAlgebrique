/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Gluing

/-!
# Gluing schemes along open subschemes

A family of schemes `Xᵢ`, open subschemes `Vᵢⱼ ⊆ Xᵢ` with `Vᵢᵢ = Xᵢ`, and isomorphisms
`tᵢⱼ : Vᵢⱼ ≅ Vⱼᵢ` satisfying the cocycle condition on the triple overlaps `Vᵢⱼ ∩ Vᵢₖ` glue to a
scheme (Stacks Project, Tag 01JA; EGA I 2.3.1). Mathlib's `AlgebraicGeometry.Scheme.GlueData` asks
for the overlaps as abstract schemes with open immersions and for the transition maps on triple
overlaps in the pullback presentation; `Scheme.OpensGlueData` asks for open subschemes and for
the transition maps on the infima `Vᵢⱼ ⊓ Vᵢₖ`, which is the form in which gluing data arise from
open covers (e.g. in SGA 1 III.6.3, gluing local lifts of a scheme along a cocycle).

## Main definitions and results

* `AlgebraicGeometry.Scheme.OpensGlueData`, `OpensGlueData.toGlueData`, `OpensGlueData.glued`,
  `OpensGlueData.ι`;
* `OpensGlueData.t_ι`: the charts are compatible with the transition maps;
* `OpensGlueData.desc`, `OpensGlueData.ι_desc`, `OpensGlueData.hom_ext`: morphisms out of the
  glued scheme are compatible families of morphisms out of the charts;
* `OpensGlueData.mem_V_of_ι_eq`: two points of charts with the same image lie in the overlaps.
-/

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme

/-- Gluing data for schemes along open subschemes: schemes `obj i`, open subschemes `V i j` of
`obj i` with `V i i = ⊤`, transition morphisms `t i j : V i j ⟶ V j i` with `t i i = 𝟙`, their
restrictions `t' i j k` to the triple overlaps, and the cocycle condition. -/
structure OpensGlueData where
  /-- The index type. -/
  J : Type u
  /-- The schemes to glue. -/
  obj : J → Scheme.{u}
  /-- The overlap of `obj i` with `obj j`, an open subscheme of `obj i`. -/
  V : ∀ i, J → (obj i).Opens
  V_self : ∀ i, V i i = ⊤
  /-- The transition morphisms. -/
  t : ∀ i j, (V i j).toScheme ⟶ (V j i).toScheme
  t_self : ∀ i, t i i = 𝟙 _
  /-- The transition morphisms on triple overlaps. -/
  t' : ∀ i j k, (V i j ⊓ V i k).toScheme ⟶ (V j k ⊓ V j i).toScheme
  t'_fac : ∀ i j k, t' i j k ≫ (obj j).homOfLE inf_le_right =
    (obj i).homOfLE inf_le_left ≫ t i j
  cocycle : ∀ i j k, t' i j k ≫ t' j k i ≫ t' k i j = 𝟙 _

namespace OpensGlueData

variable (D : OpensGlueData.{u})

instance isIso_V_self_ι (i : D.J) : IsIso (D.V i i).ι :=
  isIso_of_isOpenImmersion_of_opensRange_eq_top _ <| by
    rw [Opens.opensRange_ι, D.V_self]

/-- The intersection of two overlaps inside `obj i`, as a pullback. -/
noncomputable def infIso (i j k : D.J) :
    (D.V i j ⊓ D.V i k).toScheme ≅ pullback (D.V i j).ι (D.V i k).ι :=
  (isPullback_opens_inf (D.V i j) (D.V i k)).isoPullback

@[reassoc (attr := simp)]
lemma infIso_inv_homOfLE_left (i j k : D.J) :
    (D.infIso i j k).inv ≫ (D.obj i).homOfLE inf_le_left =
      pullback.fst (D.V i j).ι (D.V i k).ι :=
  (isPullback_opens_inf (D.V i j) (D.V i k)).isoPullback_inv_fst

@[reassoc (attr := simp)]
lemma infIso_hom_snd (i j k : D.J) :
    (D.infIso i j k).hom ≫ pullback.snd (D.V i j).ι (D.V i k).ι =
      (D.obj i).homOfLE inf_le_right :=
  (isPullback_opens_inf (D.V i j) (D.V i k)).isoPullback_hom_snd

/-- The gluing data in mathlib's sense. -/
@[implicit_reducible] noncomputable def toGlueData : Scheme.GlueData.{u} where
  J := D.J
  U := D.obj
  V ij := (D.V ij.1 ij.2).toScheme
  f i j := (D.V i j).ι
  f_id i := D.isIso_V_self_ι i
  t := D.t
  t_id := D.t_self
  t' i j k := (D.infIso i j k).inv ≫ D.t' i j k ≫ (D.infIso j k i).hom
  t_fac i j k := by
    rw [Category.assoc, Category.assoc, D.infIso_hom_snd, D.t'_fac, ← Category.assoc,
      D.infIso_inv_homOfLE_left]
  cocycle i j k := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (D.t' j k i), ← Category.assoc (D.t' i j k), D.cocycle i j k,
      Category.id_comp, Iso.inv_hom_id]
  f_open _ _ := inferInstance

/-- The glued scheme. -/
noncomputable abbrev glued : Scheme.{u} := D.toGlueData.glued

/-- The charts of the glued scheme. -/
noncomputable abbrev ι (i : D.J) : D.obj i ⟶ D.glued := D.toGlueData.ι i

instance isOpenImmersion_ι (i : D.J) : IsOpenImmersion (D.ι i) :=
  D.toGlueData.ι_isOpenImmersion i

lemma ι_jointly_surjective (x : D.glued) : ∃ (i : D.J) (y : D.obj i), D.ι i y = x :=
  D.toGlueData.ι_jointly_surjective x

@[reassoc]
lemma t_ι (i j : D.J) : D.t i j ≫ (D.V j i).ι ≫ D.ι j = (D.V i j).ι ≫ D.ι i :=
  D.toGlueData.glue_condition i j

/-- A morphism out of the glued scheme, from morphisms out of the charts compatible with the
transition morphisms. -/
noncomputable def desc {Y : Scheme.{u}} (g : ∀ i, D.obj i ⟶ Y)
    (hg : ∀ i j, D.t i j ≫ (D.V j i).ι ≫ g j = (D.V i j).ι ≫ g i) : D.glued ⟶ Y :=
  Multicoequalizer.desc D.toGlueData.diagram Y g fun ij ↦ (hg ij.1 ij.2).symm

@[reassoc (attr := simp)]
lemma ι_desc {Y : Scheme.{u}} (g : ∀ i, D.obj i ⟶ Y)
    (hg : ∀ i j, D.t i j ≫ (D.V j i).ι ≫ g j = (D.V i j).ι ≫ g i) (i : D.J) :
    D.ι i ≫ D.desc g hg = g i :=
  Multicoequalizer.π_desc _ _ _ _ _

lemma hom_ext {Y : Scheme.{u}} {a b : D.glued ⟶ Y} (h : ∀ i, D.ι i ≫ a = D.ι i ≫ b) : a = b :=
  Multicoequalizer.hom_ext _ _ _ h

/-- Two points of charts with the same image in the glued scheme lie in the overlaps, and the
transition morphism carries one to the other. -/
lemma exists_of_ι_eq {i j : D.J} {x : D.obj i} {y : D.obj j} (h : D.ι i x = D.ι j y) :
    ∃ z : D.V i j, (D.V i j).ι z = x ∧ (D.V j i).ι (D.t i j z) = y :=
  (D.toGlueData.ι_eq_iff i j x y).mp h

lemma mem_V_of_ι_eq {i j : D.J} {x : D.obj i} {y : D.obj j} (h : D.ι i x = D.ι j y) :
    x ∈ D.V i j := by
  obtain ⟨z, rfl, -⟩ := D.exists_of_ι_eq h
  exact z.2

end OpensGlueData

end AlgebraicGeometry.Scheme
