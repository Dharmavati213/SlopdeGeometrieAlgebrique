/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIII.LiftCechGluing

/-!
# Gluing local flat lifts, with their charts (III.6.3)

`LiftCechGluing.lean` glues local smooth lifts `D i` of the members of an open cover of `X`, along
transition isomorphisms satisfying the cocycle condition (formula (1) of III.6.3), to a smooth lift
of `X`; its index set is in `Type`, and the isomorphisms of the glued lift with the `D i` are not
recorded. Here the index set is in the universe of the schemes (so that the cover need not be
finite), the lifts are flat, and the charts are part of the result:

* `exists_flatDeformation_of_cocycleCondition`: there is a flat lift `B` of `X` with open immersions
  `c i : (D i).X' ⟶ B.X'`, compatible with the closed immersions of the `Uᵢ` and with the
  transition isomorphisms;
* `exists_iso_of_chart`: such a chart is an isomorphism of `D i` with the restriction of `B`;
* `exists_hom_of_compatible`: isomorphisms between the restrictions of two flat lifts to the members
  of an open cover, which agree on the overlaps, glue (III.6.2, the isomorphisms form a sheaf).
-/

universe w u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Stacks.Thickenings

namespace SGA.SGA1.ExposeIII

variable {X S S' : Scheme.{u}} {t : S ⟶ S'} [IsClosedImmersion t] (hst : t.ker ^ 2 = ⊥)
  {f : X ⟶ S}

section Glued

omit [IsClosedImmersion t] in
-- as in `LiftGluing.lean`: needed for the open-cover and `isoOfRangeEq` steps below
set_option backward.isDefEq.respectTransparency false in
/-- III.6.3, gluing step, with charts (compare `exists_smooth_lift_of_opensGlueData`): gluing data
whose pieces are flat lifts of the members `Uᵢ` of an open cover of `X`, with overlaps lying exactly
over `Uᵢ ∩ Uⱼ`, transition maps over `S'` and closed immersions compatible in the glued scheme,
define a flat lift `B` of `X`, and the pieces are open subschemes of `B`. -/
theorem exists_flatDeformation_of_opensGlueData
    (D : Scheme.OpensGlueData.{u}) (U : D.J → X.Opens) (hU : ⨆ i, U i = ⊤)
    (q : ∀ i, D.obj i ⟶ S') [∀ i, Flat (q i)] (k : ∀ i, (U i).toScheme ⟶ D.obj i)
    (hk : ∀ i, IsPullback (k i) ((U i).ι ≫ f) (q i) t)
    (hV : ∀ i l, k i ⁻¹ᵁ D.V i l = (U i).ι ⁻¹ᵁ U l)
    (hq : ∀ i l, D.t i l ≫ (D.V l i).ι ≫ q l = (D.V i l).ι ≫ q i)
    (hkt : ∀ i l, X.homOfLE (inf_le_left : U i ⊓ U l ≤ U i) ≫ k i ≫ D.ι i =
      X.homOfLE inf_le_right ≫ k l ≫ D.ι l) :
    ∃ (B : FlatDeformation t f) (c : ∀ i, D.obj i ⟶ B.X'), (∀ i, IsOpenImmersion (c i)) ∧
      (∀ i, c i ≫ B.f' = q i) ∧ (∀ i, k i ≫ c i = (U i).ι ≫ B.i) ∧
      ∀ i l, D.t i l ≫ (D.V l i).ι ≫ c l = (D.V i l).ι ≫ c i := by
  let f' : D.glued ⟶ S' := D.desc q hq
  have hf (i : D.J) : D.ι i ≫ f' = q i := D.ι_desc q hq i
  have hcov : ⊤ ≤ ⨆ i, U i := hU.ge
  let kX : X ⟶ D.glued :=
    X.topIso.inv ≫ glueOpensOfLE U (fun _ ↦ le_top) hcov (fun i ↦ k i ≫ D.ι i) hkt
  have hkX (i : D.J) : (U i).ι ≫ kX = k i ≫ D.ι i := by
    have e : (U i).ι ≫ X.topIso.inv = X.homOfLE le_top := by
      rw [← cancel_mono (⊤ : X.Opens).ι, Category.assoc, Scheme.toIso_inv_ι, Category.comp_id,
        Scheme.homOfLE_ι]
    rw [← Category.assoc, e]
    exact homOfLE_glueOpensOfLE U (fun _ ↦ le_top) hcov (fun i ↦ k i ≫ D.ι i) hkt i
  have hfl : Flat f' := IsZariskiLocalAtSource.of_openCover D.toGlueData.openCover fun i ↦ by
    change Flat (D.ι i ≫ f')
    rw [hf]
    infer_instance
  have hpre (i : D.J) : kX ⁻¹ᵁ (D.ι i).opensRange = U i := by
    ext x
    refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun hx ↦ ⟨k i ⟨x, hx⟩, ?_⟩⟩
    · obtain ⟨l, hl⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcov (Set.mem_univ x))
      have e : kX x = D.ι l (k l ⟨x, hl⟩) := by
        rw [← Scheme.Hom.comp_apply, ← hkX]
        rfl
      have hmem := D.mem_V_of_ι_eq (e.symm.trans hz.symm)
      have : (⟨x, hl⟩ : (U l).toScheme) ∈ k l ⁻¹ᵁ D.V l i := hmem
      rw [hV] at this
      exact this
    · rw [← Scheme.Hom.comp_apply, ← hkX]
      rfl
  have hQ (i : D.J) : IsPullback (U i).ι (k i) kX (D.ι i) := by
    let eY := IsOpenImmersion.isoOfRangeEq (D.ι i).opensRange.ι (D.ι i) (by simp)
    refine (isPullback_morphismRestrict kX (D.ι i).opensRange).flip.of_iso (X.isoOfEq (hpre i))
      (Iso.refl _) eY (Iso.refl _) (by simp) ?_ (by simp) (by simp [eY])
    rw [← cancel_mono (D.ι i), Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac,
      morphismRestrict_ι, Category.assoc, ← hkX, Scheme.isoOfEq_hom_ι_assoc]
  have hpb : IsPullback kX f f' t := by
    refine Scheme.isPullback_of_openCover kX f f' t D.toGlueData.openCover fun i ↦ ?_
    change IsPullback (pullback.snd kX (D.ι i)) (pullback.fst kX (D.ι i) ≫ f) (D.ι i ≫ f') t
    exact (hk i).of_iso (hQ i).isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp)
      (by simp) (by simp [hf]) (by simp)
  exact ⟨{ X' := D.glued, f' := f', i := kX, isPullback := hpb }, D.ι,
    fun i ↦ inferInstance, hf, fun i ↦ (hkX i).symm, fun i l ↦ D.t_ι i l⟩

end Glued

section Glue

/-! The gluing data of `LiftCechGluing.lean`, with index set in the universe of the schemes. -/

variable {ι : Type u} {U : ι → X.Opens} (D : ∀ i, FlatDeformation t ((U i).ι ≫ f))
  {β : (liftCechBand hst D).Transitions} (hβ : CechBand.CocycleCondition β)

/-- The overlap of the `i`-th local lift with the `j`-th: its open subscheme over `Uᵢ ∩ Uⱼ`. -/
noncomputable abbrev chartV (i j : ι) : (D i).X'.Opens :=
  localOpen hst D (inf_le_left : U i ⊓ U j ≤ U i)

lemma chartV_inf (i j k : ι) :
    chartV hst D i j ⊓ chartV hst D i k =
      localOpen hst D (inf_le_left.trans inf_le_left : U i ⊓ U j ⊓ U k ≤ U i) := by
  refine (localOpen_inf hst D _ _ (inf_le_left.trans inf_le_left)).trans
    (localOpen_congr hst D _ _ ?_)
  exact le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_right))
    (le_inf inf_le_left (le_inf (inf_le_left.trans inf_le_left) inf_le_right))

lemma chartV_inf' (i j k : ι) :
    localOpen hst D (inf_le_left.trans inf_le_right : U i ⊓ U j ⊓ U k ≤ U j) ≤
      chartV hst D j k ⊓ chartV hst D j i := by
  rw [chartV_inf]
  exact localOpen_le hst D _ _ (le_inf (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
    (inf_le_left.trans inf_le_left))

variable (β) in
/-- The transition maps of the gluing data. -/
noncomputable def chartT (i j : ι) : (chartV hst D i j).toScheme ⟶ (chartV hst D j i).toScheme :=
  (trIso hst β i j inf_le_left inf_le_right).e.hom ≫
    (D j).X'.homOfLE (localOpen_le hst D (inf_le_left : U j ⊓ U i ≤ U j) inf_le_right
      (inf_comm (U i) (U j)).le)

lemma chartT_ι (i j : ι) : chartT hst D β i j ≫ (chartV hst D j i).ι =
    trι hst β i j inf_le_left inf_le_right := by
  rw [chartT, Category.assoc, Scheme.homOfLE_ι]
  rfl

variable (β) in
/-- The transition maps of the gluing data on triple overlaps. -/
noncomputable def chartT' (i j k : ι) :
    (chartV hst D i j ⊓ chartV hst D i k).toScheme ⟶
      (chartV hst D j k ⊓ chartV hst D j i).toScheme :=
  (D i).X'.homOfLE (chartV_inf hst D i j k).le ≫
    (trIso hst β i j (inf_le_left.trans inf_le_left : U i ⊓ U j ⊓ U k ≤ U i)
      (inf_le_left.trans inf_le_right)).e.hom ≫
    (D j).X'.homOfLE (chartV_inf' hst D i j k)

lemma chartT'_ι (i j k : ι) : chartT' hst D β i j k ≫ (chartV hst D j k ⊓ chartV hst D j i).ι =
    (D i).X'.homOfLE (chartV_inf hst D i j k).le ≫
      trι hst β i j (inf_le_left.trans inf_le_left : U i ⊓ U j ⊓ U k ≤ U i)
        (inf_le_left.trans inf_le_right) := by
  rw [chartT', Category.assoc, Category.assoc, Scheme.homOfLE_ι]
  rfl

include hβ in
lemma chartT_self (i : ι) : chartT hst D β i i = 𝟙 _ := by
  rw [chartT, trIso_self_e_hom hst hβ, Category.id_comp]
  exact Scheme.homOfLE_rfl _ _

lemma chartT'_fac (i j k : ι) :
    chartT' hst D β i j k ≫ (D j).X'.homOfLE inf_le_right =
      (D i).X'.homOfLE inf_le_left ≫ chartT hst D β i j := by
  refine (cancel_mono (chartV hst D j i).ι).mp ?_
  rw [Category.assoc, Scheme.homOfLE_ι, chartT'_ι, Category.assoc, chartT_ι,
    ← homOfLE_trι hst β i j (inf_le_left : U i ⊓ U j ≤ U i) inf_le_right
      (inf_le_left.trans inf_le_left : U i ⊓ U j ⊓ U k ≤ U i) (inf_le_left.trans inf_le_right)
      inf_le_left (localOpen_le hst D _ _ inf_le_left), Scheme.homOfLE_homOfLE_assoc]

include hβ in
/-- The triple-overlap transition followed by a transition from `j`, through any open `W'`
containing `Uᵢ ∩ Uⱼ ∩ U_k`, is the transition from `i`. -/
lemma chartT'_homOfLE_trι (i j k c : ι) {W' : X.Opens} (hj : W' ≤ U j) (hc : W' ≤ U c)
    (hW' : U i ⊓ U j ⊓ U k ≤ W')
    (p : chartV hst D j k ⊓ chartV hst D j i ≤ localOpen hst D hj) :
    chartT' hst D β i j k ≫ (D j).X'.homOfLE p ≫ trι hst β j c hj hc =
      (D i).X'.homOfLE (chartV_inf hst D i j k).le ≫
        trι hst β i c (inf_le_left.trans inf_le_left : U i ⊓ U j ⊓ U k ≤ U i)
          (hW'.trans hc) := by
  rw [chartT', Category.assoc, Category.assoc, Scheme.homOfLE_homOfLE_assoc,
    homOfLE_trι hst β j c hj hc (inf_le_left.trans inf_le_right) (hW'.trans hc) hW',
    trIso_e_hom_trι hst hβ]

include hβ in
lemma chartT'_cocycle (i j k : ι) :
    chartT' hst D β i j k ≫ chartT' hst D β j k i ≫ chartT' hst D β k i j = 𝟙 _ := by
  refine (cancel_mono (chartV hst D i j ⊓ chartV hst D i k).ι).mp ?_
  rw [Category.assoc, Category.assoc, chartT'_ι,
    chartT'_homOfLE_trι hst D hβ j k i i (W' := U k ⊓ U i ⊓ U j) (inf_le_left.trans inf_le_left)
      (inf_le_left.trans inf_le_right) (le_inf (le_inf (inf_le_left.trans inf_le_right)
        inf_le_right) (inf_le_left.trans inf_le_left)),
    chartT'_homOfLE_trι hst D hβ i j k i (W' := U j ⊓ U k ⊓ U i) (inf_le_left.trans inf_le_left)
      inf_le_right (le_inf (le_inf (inf_le_left.trans inf_le_right)
        inf_le_right) (inf_le_left.trans inf_le_left)),
    trι_self hst hβ, Scheme.homOfLE_ι, Category.id_comp]

variable (β) in
include hβ in
/-- III.6.3, gluing data: the local flat lifts `D i` glued along their open subschemes over
`Uᵢ ∩ Uⱼ` by transition isomorphisms `β` satisfying the cocycle condition. -/
noncomputable abbrev chartGlueData : Scheme.OpensGlueData.{u} where
  J := ι
  obj i := (D i).X'
  V i j := chartV hst D i j
  V_self _ := localOpen_eq_top hst D _ (le_inf le_rfl le_rfl)
  t i j := chartT hst D β i j
  t_self i := chartT_self hst D hβ i
  t' i j k := chartT' hst D β i j k
  t'_fac i j k := chartT'_fac hst D i j k
  cocycle i j k := chartT'_cocycle hst D hβ i j k

include hβ in
lemma chartGlueData_hkt (i l : ι) :
    X.homOfLE (inf_le_left : U i ⊓ U l ≤ U i) ≫ (D i).i ≫ (chartGlueData hst D β hβ).ι i =
      X.homOfLE inf_le_right ≫ (D l).i ≫ (chartGlueData hst D β hβ).ι l := by
  have e := (chartGlueData hst D β hβ).t_ι i l
  change chartT hst D β i l ≫ (chartV hst D l i).ι ≫ (chartGlueData hst D β hβ).ι l =
      (chartV hst D i l).ι ≫ (chartGlueData hst D β hβ).ι i at e
  have e2 := (trIso hst β i l inf_le_left inf_le_right).comm_i
  have e3 := chartT_ι hst D (β := β) i l
  calc X.homOfLE (inf_le_left : U i ⊓ U l ≤ U i) ≫ (D i).i ≫ (chartGlueData hst D β hβ).ι i
      = (localLift hst D (inf_le_left : U i ⊓ U l ≤ U i)).i ≫ (chartV hst D i l).ι ≫
          (chartGlueData hst D β hβ).ι i := (localLift_i_ι_assoc hst D _ _).symm
    _ = (localLift hst D (inf_le_left : U i ⊓ U l ≤ U i)).i ≫ (chartT hst D β i l ≫
          (chartV hst D l i).ι) ≫ (chartGlueData hst D β hβ).ι l := by
        rw [Category.assoc, e]
    _ = ((localLift hst D (inf_le_left : U i ⊓ U l ≤ U i)).i ≫
          (trIso hst β i l inf_le_left inf_le_right).e.hom) ≫
          (localOpen hst D (inf_le_right : U i ⊓ U l ≤ U l)).ι ≫
          (chartGlueData hst D β hβ).ι l := by
        rw [e3, trι, Category.assoc, Category.assoc]
    _ = X.homOfLE inf_le_right ≫ (D l).i ≫ (chartGlueData hst D β hβ).ι l := by
        rw [e2, localLift_i_ι_assoc]

lemma chartGlueData_hq (i l : ι) :
    chartT hst D β i l ≫ (chartV hst D l i).ι ≫ (D l).f' = (chartV hst D i l).ι ≫ (D i).f' := by
  rw [← Category.assoc, chartT_ι, trι, Category.assoc, ← localLift_f',
    (trIso hst β i l inf_le_left inf_le_right).comm_f', localLift_f']

lemma chartGlueData_hV (i l : ι) :
    (D i).i ⁻¹ᵁ chartV hst D i l = (U i).ι ⁻¹ᵁ U l := by
  rw [preimage_localOpen, Scheme.Hom.preimage_inf, Scheme.Opens.ι_preimage_self, top_inf_eq]

include hβ in
/-- III.6.3, gluing step, with charts: local flat lifts `D i` of the members of an open cover `(Uᵢ)`
of `X`, with transition isomorphisms over the `Uᵢ ∩ Uⱼ` satisfying the cocycle condition, glue to a
flat lift `B` of `X`; the `D i` are open subschemes of `B`, compatibly with the closed immersions of
the `Uᵢ` and with the transition isomorphisms. -/
theorem exists_flatDeformation_of_cocycleCondition (hU : ⨆ i, U i = ⊤) :
    ∃ (B : FlatDeformation t f) (c : ∀ i, (D i).X' ⟶ B.X'), (∀ i, IsOpenImmersion (c i)) ∧
      (∀ i, c i ≫ B.f' = (D i).f') ∧ (∀ i, (D i).i ≫ c i = (U i).ι ≫ B.i) ∧
      ∀ (i j : ι) {V : X.Opens} (hi : V ≤ U i) (hj : V ≤ U j),
        trι hst β i j hi hj ≫ c j = (localOpen hst D hi).ι ≫ c i := by
  obtain ⟨B, c, h₁, h₂, h₃, h₄⟩ := exists_flatDeformation_of_opensGlueData (t := t) (f := f)
    (chartGlueData hst D β hβ) U hU (fun i ↦ (D i).f') (fun i ↦ (D i).i)
    (fun i ↦ (D i).isPullback) (fun i l ↦ chartGlueData_hV hst D i l)
    (fun i l ↦ chartGlueData_hq hst D i l) (fun i l ↦ chartGlueData_hkt hst D hβ i l)
  refine ⟨B, c, h₁, h₂, h₃, fun i j V hi hj ↦ ?_⟩
  have e : chartT hst D β i j ≫ (chartV hst D j i).ι ≫ c j = (chartV hst D i j).ι ≫ c i := h₄ i j
  have e' : trι hst β i j (inf_le_left : U i ⊓ U j ≤ U i) inf_le_right ≫ c j =
      (chartV hst D i j).ι ≫ c i := by
    rw [← chartT_ι, Category.assoc, e]
  rw [← homOfLE_trι hst β i j (inf_le_left : U i ⊓ U j ≤ U i) inf_le_right hi hj (le_inf hi hj)
    (localOpen_le hst D _ _ (le_inf hi hj)), Category.assoc, e', Scheme.homOfLE_ι_assoc]

end Glue

section Compatible

/-- A flat lift of `X`, as a flat lift of the open subscheme `⊤` of `X`. -/
noncomputable abbrev atTop (A : FlatDeformation t f) : FlatDeformation t ((⊤ : X.Opens).ι ≫ f) where
  X' := A.X'
  f' := A.f'
  i := (⊤ : X.Opens).ι ≫ A.i
  isPullback := A.isPullback.of_iso (X.topIso).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)

variable {J : Type w} {U : J → X.Opens} (D : ∀ j, FlatDeformation t ((U j).ι ≫ f))

/-- An open immersion `c` of the local lift `D a` into the local lift `D b` over `S'`, compatible
with the closed immersions over `Uₐ ⊆ U_b`, is an isomorphism of `D a` with the restriction of
`D b`, over every open of `Uₐ`. -/
theorem exists_iso_of_chart {a b : J} (hab : U a ≤ U b) (c : (D a).X' ⟶ (D b).X')
    [IsOpenImmersion c] (hc : c ≫ (D b).f' = (D a).f')
    (hi : (D a).i ≫ c = X.homOfLE hab ≫ (D b).i) {V : X.Opens} (hV : V ≤ U a) :
    ∃ φ : FlatDeformation.Iso (localLift hst D hV) (localLift hst D (hV.trans hab)),
      φ.e.hom ≫ (localOpen hst D (hV.trans hab)).ι = (localOpen hst D hV).ι ≫ c :=
  ⟨isoAlong hst ((localOpen hst D hV).ι ≫ c) (localOpen hst D (hV.trans hab)).ι (D b).f'
    (by rw [Category.assoc, hc]) rfl
    (by rw [localLift_i_ι_assoc, hi, localLift_i_ι, Scheme.homOfLE_homOfLE_assoc]),
    isoAlong_e_hom_comp hst _ _ _ _ _ _⟩

lemma iSup_localOpen {a : J} {κ : Type*} {V : κ → X.Opens} (hV : ∀ k, V k ≤ U a)
    (hcov : U a ≤ ⨆ k, V k) : ⊤ ≤ ⨆ k, localOpen hst D (hV k) := by
  intro x _
  have := (D a).surjective hst
  obtain ⟨z, rfl⟩ := (D a).i.surjective x
  obtain ⟨k, hk⟩ := Opens.mem_iSup.mp (hcov z.2)
  refine Opens.mem_iSup.mpr ⟨k, ?_⟩
  have h : z ∈ (D a).i ⁻¹ᵁ localOpen hst D (hV k) := by
    rw [preimage_localOpen]
    exact hk
  exact h

/-- III.6.2 (the isomorphisms of flat lifts form a sheaf): isomorphisms between the restrictions of
two local lifts `D a`, `D b`, with `Uₐ ⊆ U_b`, to the members of an open cover of `Uₐ`, which agree
on the overlaps, glue to a morphism of `D a` to `D b` over `S'`, compatible with the closed
immersions. -/
theorem exists_hom_of_compatible {a b : J} (hab : U a ≤ U b) {κ : Type u} {V : κ → X.Opens}
    (hV : ∀ k, V k ≤ U a) (hcov : U a ≤ ⨆ k, V k)
    (φ : ∀ k, FlatDeformation.Iso (localLift hst D (hV k)) (localLift hst D ((hV k).trans hab)))
    (hφ : ∀ (k l : κ) {W : X.Opens} (hk : W ≤ V k) (hl : W ≤ V l),
      isoRestrict hst D hk (φ k) = isoRestrict hst D hl (φ l)) :
    ∃ g : (D a).X' ⟶ (D b).X', g ≫ (D b).f' = (D a).f' ∧
      (D a).i ≫ g = X.homOfLE hab ≫ (D b).i := by
  let O (k : κ) : (D a).X'.Opens := localOpen hst D (hV k)
  let ψ (k : κ) : (O k).toScheme ⟶ (D b).X' :=
    (φ k).e.hom ≫ (localOpen hst D ((hV k).trans hab)).ι
  have hOinf (k l : κ) : O k ⊓ O l = localOpen hst D (inf_le_left.trans (hV k) : V k ⊓ V l ≤ U a) :=
    localOpen_inf hst D _ _ _
  have hres (k : κ) {W : X.Opens} (hW : W ≤ V k) :
      (D a).X'.homOfLE (localOpen_le hst D (hV k) (hW.trans (hV k)) hW) ≫ ψ k =
        (isoRestrict hst D hW (φ k)).e.hom ≫
          (localOpen hst D (hW.trans ((hV k).trans hab))).ι := by
    have e := isoRestrict_e_hom_comp hst D hW (φ k)
    calc (D a).X'.homOfLE (localOpen_le hst D (hV k) (hW.trans (hV k)) hW) ≫ ψ k
        = (localIncl hst D (hV k) hW ≫ (φ k).e.hom) ≫
            (localOpen hst D ((hV k).trans hab)).ι := (Category.assoc _ _ _).symm
      _ = ((isoRestrict hst D hW (φ k)).e.hom ≫ localIncl hst D ((hV k).trans hab) hW) ≫
            (localOpen hst D ((hV k).trans hab)).ι := by rw [e]
      _ = _ := by rw [Category.assoc, Scheme.homOfLE_ι]
  have hψ (k l : κ) : (D a).X'.homOfLE (inf_le_left : O k ⊓ O l ≤ O k) ≫ ψ k =
      (D a).X'.homOfLE inf_le_right ≫ ψ l := by
    have : IsIso ((D a).X'.homOfLE (hOinf k l).ge) :=
      ⟨(D a).X'.homOfLE (hOinf k l).le, by rw [Scheme.homOfLE_homOfLE, Scheme.homOfLE_rfl],
        by rw [Scheme.homOfLE_homOfLE, Scheme.homOfLE_rfl]⟩
    rw [← cancel_epi ((D a).X'.homOfLE (hOinf k l).ge), Scheme.homOfLE_homOfLE_assoc,
      Scheme.homOfLE_homOfLE_assoc]
    refine (hres k (inf_le_left : V k ⊓ V l ≤ V k)).trans ?_
    refine Eq.trans ?_ (hres l (inf_le_right : V k ⊓ V l ≤ V l)).symm
    rw [hφ k l inf_le_left inf_le_right]
  have hO := iSup_localOpen hst D hV hcov
  let g : (D a).X' ⟶ (D b).X' :=
    (D a).X'.topIso.inv ≫ glueOpensOfLE O (fun _ ↦ le_top) hO ψ hψ
  have hg (k : κ) : (O k).ι ≫ g = ψ k := by
    have e : (O k).ι ≫ (D a).X'.topIso.inv = (D a).X'.homOfLE le_top := by
      rw [← cancel_mono (⊤ : (D a).X'.Opens).ι, Category.assoc, Scheme.toIso_inv_ι,
        Category.comp_id, Scheme.homOfLE_ι]
    rw [← Category.assoc, e]
    exact homOfLE_glueOpensOfLE O (fun _ ↦ le_top) hO ψ hψ k
  refine ⟨g, ?_, ?_⟩
  · refine (cancel_epi (D a).X'.topIso.hom).mp ?_
    refine hom_ext_of_le_iSup O (fun _ ↦ le_top) hO fun k ↦ ?_
    have e1 {Z : Scheme.{u}} (h : (D a).X' ⟶ Z) :
        (D a).X'.homOfLE (le_top : O k ≤ ⊤) ≫ (D a).X'.topIso.hom ≫ h = (O k).ι ≫ h := by
      rw [← Category.assoc]
      exact congrArg (· ≫ h) (Scheme.homOfLE_ι _ _)
    rw [e1, e1, ← Category.assoc, hg, Category.assoc]
    exact (φ k).comm_f'
  · refine hom_ext_of_le_iSup V hV hcov fun k ↦ ?_
    calc X.homOfLE (hV k) ≫ (D a).i ≫ g
        = (localLift hst D (hV k)).i ≫ (localOpen hst D (hV k)).ι ≫ g :=
          (localLift_i_ι_assoc hst D _ _).symm
      _ = ((localLift hst D (hV k)).i ≫ (φ k).e.hom) ≫
            (localOpen hst D ((hV k).trans hab)).ι :=
          (congrArg ((localLift hst D (hV k)).i ≫ ·) (hg k)).trans (Category.assoc _ _ _).symm
      _ = X.homOfLE (hV k) ≫ X.homOfLE hab ≫ (D b).i := by
          rw [(φ k).comm_i, localLift_i_ι, Scheme.homOfLE_homOfLE_assoc]

end Compatible

end SGA.SGA1.ExposeIII
