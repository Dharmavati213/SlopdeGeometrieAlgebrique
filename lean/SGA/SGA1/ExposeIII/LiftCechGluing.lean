/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIII.LiftCechBand
import SGA.SGA1.ExposeIII.LiftGluing

/-!
# Gluing local lifts along transitions satisfying the cocycle condition (III.6.3)

SGA 1 III.6.3: "if one had the cocycle condition (1), the `Xⁱ` would glue by the `f_{ji}`, and
hence define a solution `Xₙ₊₁` of the problem". Given local flat lifts `D i` of the members `Uᵢ`
of an open cover of `X` and transition isomorphisms `β` of the band `liftCechBand`
(`LiftCechBand.lean`) satisfying the cocycle condition, this file builds the gluing data
`liftGlueData` (`Scheme.OpensGlueData`: the `D i` glued along their open subschemes over
`Uᵢ ∩ Uⱼ`) and proves `exists_smooth_lift_of_cocycleCondition`: if the `D i` are smooth, the
glued scheme is a smooth lift of `X`.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Stacks.Thickenings

namespace SGA.SGA1.ExposeIII

variable {X S S' : Scheme.{u}} {t : S ⟶ S'} [IsClosedImmersion t] (hst : t.ker ^ 2 = ⊥)
  {f : X ⟶ S}

section Opens

variable {ι : Type*} {U : ι → X.Opens} (D : ∀ i, FlatDeformation t ((U i).ι ≫ f))

lemma preimage_localOpen {i : ι} {V : X.Opens} (hV : V ≤ U i) :
    (D i).i ⁻¹ᵁ localOpen hst D hV = (U i).ι ⁻¹ᵁ V := by
  rw [localOpen, preimage_deformationOpen, Scheme.opensRange_homOfLE]

include hst in
/-- Opens of a flat lift are determined by their preimages in `X` (`D.i` is a homeomorphism). -/
lemma eq_of_preimage_eq (i : ι) {A B : (D i).X'.Opens} (h : (D i).i ⁻¹ᵁ A = (D i).i ⁻¹ᵁ B) :
    A = B := by
  have := (D i).isIso_base hst
  rw [← FlatDeformation.toAmbient_preimage (D i).i A, h, FlatDeformation.toAmbient_preimage]

lemma localOpen_inf {i : ι} {V W : X.Opens} (hV : V ≤ U i) (hW : W ≤ U i) (hVW : V ⊓ W ≤ U i) :
    localOpen hst D hV ⊓ localOpen hst D hW = localOpen hst D hVW := by
  refine eq_of_preimage_eq hst D i ?_
  rw [Scheme.Hom.preimage_inf, preimage_localOpen, preimage_localOpen, preimage_localOpen]
  rfl

lemma localOpen_congr {i : ι} {V W : X.Opens} (hV : V ≤ U i) (hW : W ≤ U i) (h : V = W) :
    localOpen hst D hV = localOpen hst D hW := by
  subst h
  rfl

lemma localOpen_eq_top {i : ι} {V : X.Opens} (hV : V ≤ U i) (h : U i ≤ V) :
    localOpen hst D hV = ⊤ := by
  refine eq_of_preimage_eq hst D i ?_
  rw [preimage_localOpen, Scheme.Hom.preimage_top, eq_top_iff, ← Scheme.Opens.ι_preimage_self]
  exact Scheme.Hom.preimage_mono _ h

lemma localOpen_le {i : ι} {V W : X.Opens} (hV : V ≤ U i) (hW : W ≤ U i) (h : W ≤ V) :
    localOpen hst D hW ≤ localOpen hst D hV :=
  localOpen_mono hst D hV h

end Opens

section Transitions

variable {ι : Type*} {U : ι → X.Opens} {D : ∀ i, FlatDeformation t ((U i).ι ≫ f)}
  (β : (liftCechBand hst D).Transitions)

lemma liftCechBand_res {a b : ι} {V W : X.Opens} {ha : V ≤ U a} {hb : V ≤ U b} (h : W ≤ V)
    (φ : FlatDeformation.Iso (localLift hst D ha) (localLift hst D hb)) :
    (liftCechBand hst D).res h φ = isoRestrict hst D h φ :=
  rfl

/-- The transition isomorphism from the `a`-th to the `b`-th local lift over `W ≤ Uₐ ∩ U_b`. -/
noncomputable abbrev trIso (a b : ι) {W : X.Opens} (ha : W ≤ U a) (hb : W ≤ U b) :
    FlatDeformation.Iso (localLift hst D ha) (localLift hst D hb) :=
  CechBand.tr β a b ha hb

/-- The transition isomorphism over `W`, followed by the inclusion into the `b`-th lift. -/
noncomputable def trι (a b : ι) {W : X.Opens} (ha : W ≤ U a) (hb : W ≤ U b) :
    (localOpen hst D ha).toScheme ⟶ (D b).X' :=
  (trIso hst β a b ha hb).e.hom ≫ (localOpen hst D hb).ι

lemma homOfLE_trι (a b : ι) {W W' : X.Opens} (ha : W ≤ U a) (hb : W ≤ U b) (ha' : W' ≤ U a)
    (hb' : W' ≤ U b) (h : W' ≤ W) (p : localOpen hst D ha' ≤ localOpen hst D ha) :
    (D a).X'.homOfLE p ≫ trι hst β a b ha hb = trι hst β a b ha' hb' := by
  have e : trIso hst β a b ha' hb' = isoRestrict hst D h (trIso hst β a b ha hb) :=
    (CechBand.res_tr β a b ha hb h).symm.trans (liftCechBand_res hst h _)
  have e' := isoRestrict_e_hom_comp hst D h (trIso hst β a b ha hb)
  calc (D a).X'.homOfLE p ≫ (trIso hst β a b ha hb).e.hom ≫ (localOpen hst D hb).ι
      = (localIncl hst D ha h ≫ (trIso hst β a b ha hb).e.hom) ≫ (localOpen hst D hb).ι :=
        (Category.assoc _ _ _).symm
    _ = ((isoRestrict hst D h (trIso hst β a b ha hb)).e.hom ≫ localIncl hst D hb h) ≫
        (localOpen hst D hb).ι := by rw [e']
    _ = (isoRestrict hst D h (trIso hst β a b ha hb)).e.hom ≫ (localOpen hst D hb').ι := by
        rw [Category.assoc, Scheme.homOfLE_ι]
    _ = trι hst β a b ha' hb' := by rw [trι, e]

variable {β} (hβ : CechBand.CocycleCondition β)
include hβ

lemma trIso_e_hom_trι (a b c : ι) {W : X.Opens} (ha : W ≤ U a) (hb : W ≤ U b) (hc : W ≤ U c) :
    (trIso hst β a b ha hb).e.hom ≫ trι hst β b c hb hc = trι hst β a c ha hc := by
  have e := congrArg (fun φ : FlatDeformation.Iso (localLift hst D ha) (localLift hst D hc) ↦
    φ.e.hom) (hβ a b c ha hb hc)
  rw [trι, trι, ← Category.assoc]
  exact congrArg (· ≫ (localOpen hst D hc).ι) e

lemma trIso_self_e_hom (a : ι) {W : X.Opens} (ha : W ≤ U a) :
    (trIso hst β a a ha ha).e.hom = 𝟙 _ := by
  have e := congrArg (fun φ : FlatDeformation.Iso (localLift hst D ha) (localLift hst D ha) ↦
    φ.e.hom) (hβ a a a ha ha ha)
  change (trIso hst β a a ha ha).e.hom ≫ (trIso hst β a a ha ha).e.hom =
    (trIso hst β a a ha ha).e.hom at e
  rw [← cancel_epi (trIso hst β a a ha ha).e.hom, e, Category.comp_id]

lemma trι_self (a : ι) {W : X.Opens} (ha : W ≤ U a) :
    trι hst β a a ha ha = (localOpen hst D ha).ι := by
  rw [trι, trIso_self_e_hom hst hβ, Category.id_comp]

end Transitions

section Glue

variable {ι : Type} {U : ι → X.Opens} (D : ∀ i, FlatDeformation t ((U i).ι ≫ f))
  {β : (liftCechBand hst D).Transitions} (hβ : CechBand.CocycleCondition β)

/-- The overlap of the `i`-th local lift with the `j`-th: its open subscheme over `Uᵢ ∩ Uⱼ`. -/
noncomputable abbrev glueV (i j : ι) : (D i).X'.Opens :=
  localOpen hst D (inf_le_left : U i ⊓ U j ≤ U i)

lemma glueV_inf (i j k : ι) :
    glueV hst D i j ⊓ glueV hst D i k =
      localOpen hst D (inf_le_left.trans inf_le_left : U i ⊓ U j ⊓ U k ≤ U i) := by
  refine (localOpen_inf hst D _ _ (inf_le_left.trans inf_le_left)).trans
    (localOpen_congr hst D _ _ ?_)
  exact le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_right))
    (le_inf inf_le_left (le_inf (inf_le_left.trans inf_le_left) inf_le_right))

lemma glueV_inf' (i j k : ι) :
    localOpen hst D (inf_le_left.trans inf_le_right : U i ⊓ U j ⊓ U k ≤ U j) ≤
      glueV hst D j k ⊓ glueV hst D j i := by
  rw [glueV_inf]
  exact localOpen_le hst D _ _ (le_inf (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
    (inf_le_left.trans inf_le_left))

variable (β) in
/-- The transition maps of the gluing data. -/
noncomputable def glueT (i j : ι) : (glueV hst D i j).toScheme ⟶ (glueV hst D j i).toScheme :=
  (trIso hst β i j inf_le_left inf_le_right).e.hom ≫
    (D j).X'.homOfLE (localOpen_le hst D (inf_le_left : U j ⊓ U i ≤ U j) inf_le_right
      (inf_comm (U i) (U j)).le)

lemma glueT_ι (i j : ι) : glueT hst D β i j ≫ (glueV hst D j i).ι =
    trι hst β i j inf_le_left inf_le_right := by
  rw [glueT, Category.assoc, Scheme.homOfLE_ι]
  rfl

variable (β) in
/-- The transition maps of the gluing data on triple overlaps. -/
noncomputable def glueT' (i j k : ι) :
    (glueV hst D i j ⊓ glueV hst D i k).toScheme ⟶ (glueV hst D j k ⊓ glueV hst D j i).toScheme :=
  (D i).X'.homOfLE (glueV_inf hst D i j k).le ≫
    (trIso hst β i j (inf_le_left.trans inf_le_left : U i ⊓ U j ⊓ U k ≤ U i)
      (inf_le_left.trans inf_le_right)).e.hom ≫
    (D j).X'.homOfLE (glueV_inf' hst D i j k)

lemma glueT'_ι (i j k : ι) : glueT' hst D β i j k ≫ (glueV hst D j k ⊓ glueV hst D j i).ι =
    (D i).X'.homOfLE (glueV_inf hst D i j k).le ≫
      trι hst β i j (inf_le_left.trans inf_le_left : U i ⊓ U j ⊓ U k ≤ U i)
        (inf_le_left.trans inf_le_right) := by
  rw [glueT', Category.assoc, Category.assoc, Scheme.homOfLE_ι]
  rfl

include hβ in
lemma glueT_self (i : ι) : glueT hst D β i i = 𝟙 _ := by
  rw [glueT, trIso_self_e_hom hst hβ, Category.id_comp]
  exact Scheme.homOfLE_rfl _ _

lemma glueT'_fac (i j k : ι) :
    glueT' hst D β i j k ≫ (D j).X'.homOfLE inf_le_right =
      (D i).X'.homOfLE inf_le_left ≫ glueT hst D β i j := by
  refine (cancel_mono (glueV hst D j i).ι).mp ?_
  rw [Category.assoc, Scheme.homOfLE_ι, glueT'_ι, Category.assoc, glueT_ι,
    ← homOfLE_trι hst β i j (inf_le_left : U i ⊓ U j ≤ U i) inf_le_right
      (inf_le_left.trans inf_le_left : U i ⊓ U j ⊓ U k ≤ U i) (inf_le_left.trans inf_le_right)
      inf_le_left (localOpen_le hst D _ _ inf_le_left), Scheme.homOfLE_homOfLE_assoc]

include hβ in
/-- The triple-overlap transition followed by a transition from `j`, through any open `W'`
containing `Uᵢ ∩ Uⱼ ∩ U_k`, is the transition from `i`. -/
lemma glueT'_homOfLE_trι (i j k c : ι) {W' : X.Opens} (hj : W' ≤ U j) (hc : W' ≤ U c)
    (hW' : U i ⊓ U j ⊓ U k ≤ W')
    (p : glueV hst D j k ⊓ glueV hst D j i ≤ localOpen hst D hj) :
    glueT' hst D β i j k ≫ (D j).X'.homOfLE p ≫ trι hst β j c hj hc =
      (D i).X'.homOfLE (glueV_inf hst D i j k).le ≫
        trι hst β i c (inf_le_left.trans inf_le_left : U i ⊓ U j ⊓ U k ≤ U i)
          (hW'.trans hc) := by
  rw [glueT', Category.assoc, Category.assoc, Scheme.homOfLE_homOfLE_assoc,
    homOfLE_trι hst β j c hj hc (inf_le_left.trans inf_le_right) (hW'.trans hc) hW',
    trIso_e_hom_trι hst hβ]

include hβ in
lemma glueT'_cocycle (i j k : ι) :
    glueT' hst D β i j k ≫ glueT' hst D β j k i ≫ glueT' hst D β k i j = 𝟙 _ := by
  refine (cancel_mono (glueV hst D i j ⊓ glueV hst D i k).ι).mp ?_
  rw [Category.assoc, Category.assoc, glueT'_ι,
    glueT'_homOfLE_trι hst D hβ j k i i (W' := U k ⊓ U i ⊓ U j) (inf_le_left.trans inf_le_left)
      (inf_le_left.trans inf_le_right) (le_inf (le_inf (inf_le_left.trans inf_le_right)
        inf_le_right) (inf_le_left.trans inf_le_left)),
    glueT'_homOfLE_trι hst D hβ i j k i (W' := U j ⊓ U k ⊓ U i) (inf_le_left.trans inf_le_left)
      inf_le_right (le_inf (le_inf (inf_le_left.trans inf_le_right)
        inf_le_right) (inf_le_left.trans inf_le_left)),
    trι_self hst hβ, Scheme.homOfLE_ι, Category.id_comp]

variable (β) in
include hβ in
/-- III.6.3, gluing data: the local flat lifts `D i` glued along their open subschemes over
`Uᵢ ∩ Uⱼ` by transition isomorphisms `β` satisfying the cocycle condition. (The index type is
lifted to the universe of the schemes.) -/
noncomputable abbrev liftGlueData : Scheme.OpensGlueData.{u} where
  J := ULift.{u} ι
  obj i := (D i.down).X'
  V i j := glueV hst D i.down j.down
  V_self _ := localOpen_eq_top hst D _ (le_inf le_rfl le_rfl)
  t i j := glueT hst D β i.down j.down
  t_self i := glueT_self hst D hβ i.down
  t' i j k := glueT' hst D β i.down j.down k.down
  t'_fac i j k := glueT'_fac hst D i.down j.down k.down
  cocycle i j k := glueT'_cocycle hst D hβ i.down j.down k.down

include hβ in
lemma liftGlueData_hkt (i l : ι) :
    X.homOfLE (inf_le_left : U i ⊓ U l ≤ U i) ≫ (D i).i ≫ (liftGlueData hst D β hβ).ι ⟨i⟩ =
      X.homOfLE inf_le_right ≫ (D l).i ≫ (liftGlueData hst D β hβ).ι ⟨l⟩ := by
  have e := (liftGlueData hst D β hβ).t_ι ⟨i⟩ ⟨l⟩
  change glueT hst D β i l ≫ (glueV hst D l i).ι ≫ (liftGlueData hst D β hβ).ι ⟨l⟩ =
      (glueV hst D i l).ι ≫ (liftGlueData hst D β hβ).ι ⟨i⟩ at e
  have e2 := (trIso hst β i l inf_le_left inf_le_right).comm_i
  have e3 := glueT_ι hst D (β := β) i l
  calc X.homOfLE (inf_le_left : U i ⊓ U l ≤ U i) ≫ (D i).i ≫ (liftGlueData hst D β hβ).ι ⟨i⟩
      = (localLift hst D (inf_le_left : U i ⊓ U l ≤ U i)).i ≫ (glueV hst D i l).ι ≫
          (liftGlueData hst D β hβ).ι ⟨i⟩ := (localLift_i_ι_assoc hst D _ _).symm
    _ = (localLift hst D (inf_le_left : U i ⊓ U l ≤ U i)).i ≫ (glueT hst D β i l ≫
          (glueV hst D l i).ι) ≫ (liftGlueData hst D β hβ).ι ⟨l⟩ := by
        rw [Category.assoc, e]
    _ = ((localLift hst D (inf_le_left : U i ⊓ U l ≤ U i)).i ≫
          (trIso hst β i l inf_le_left inf_le_right).e.hom) ≫
          (localOpen hst D (inf_le_right : U i ⊓ U l ≤ U l)).ι ≫
          (liftGlueData hst D β hβ).ι ⟨l⟩ := by
        rw [e3, trι, Category.assoc, Category.assoc]
    _ = X.homOfLE inf_le_right ≫ (D l).i ≫ (liftGlueData hst D β hβ).ι ⟨l⟩ := by
        rw [e2, localLift_i_ι_assoc]

lemma liftGlueData_hq (i l : ι) :
    glueT hst D β i l ≫ (glueV hst D l i).ι ≫ (D l).f' = (glueV hst D i l).ι ≫ (D i).f' := by
  rw [← Category.assoc, glueT_ι, trι, Category.assoc, ← localLift_f',
    (trIso hst β i l inf_le_left inf_le_right).comm_f', localLift_f']

lemma liftGlueData_hV (i l : ι) :
    (D i).i ⁻¹ᵁ glueV hst D i l = (U i).ι ⁻¹ᵁ U l := by
  rw [preimage_localOpen, Scheme.Hom.preimage_inf, Scheme.Opens.ι_preimage_self, top_inf_eq]

include hβ in
/-- III.6.3, gluing step: local smooth lifts `D i` of the members of an open cover `(Uᵢ)` of `X`,
with transition isomorphisms of lifts over the `Uᵢ ∩ Uⱼ` satisfying the cocycle condition, glue
to a smooth lift of `X`: a smooth `S'`-scheme `Y` with a cartesian square `X ⟶ Y`, `X ⟶ S`,
`Y ⟶ S'`, `S ⟶ S'`. -/
theorem exists_smooth_lift_of_cocycleCondition (hU : ⨆ i, U i = ⊤)
    [∀ i, Smooth (D i).f'] :
    ∃ (Y : Scheme.{u}) (g : Y ⟶ S') (_ : Smooth g) (k : X ⟶ Y), IsPullback k f g t := by
  have hU' : ⨆ i : ULift.{u} ι, U i.down = ⊤ :=
    le_antisymm le_top (hU ▸ iSup_le fun i ↦ le_iSup (fun j : ULift.{u} ι ↦ U j.down) ⟨i⟩)
  have hsm : ∀ i : ULift.{u} ι, Smooth (D i.down).f' := fun i ↦ inferInstance
  exact @exists_smooth_lift_of_opensGlueData _ _ _ t f (liftGlueData hst D β hβ)
    (fun i ↦ U i.down) hU' (fun i ↦ (D i.down).f') hsm (fun i ↦ (D i.down).i)
    (fun i ↦ (D i.down).isPullback) (fun i l ↦ liftGlueData_hV hst D i.down l.down)
    (fun i l ↦ liftGlueData_hq hst D i.down l.down)
    (fun i l ↦ liftGlueData_hkt hst D hβ i.down l.down)

end Glue

end SGA.SGA1.ExposeIII
