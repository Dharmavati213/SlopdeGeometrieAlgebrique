/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIII.LiftObstructionGeneral

/-!
# Gluing lifts over an open subscheme (III.6.3, III.6.5)

`LiftTorsor.lean` glues lifts of the members of an open cover of `X`. Here the open sets cover an open
subset `O` of `X`, and the result is a lift of `O` (`exists_gluedLiftOn`).
-/

universe w u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Stacks.Thickenings

namespace SGA.SGA1.ExposeIII

variable {X S S' : Scheme.{u}} {t : S ⟶ S'} [IsClosedImmersion t] (hst : t.ker ^ 2 = ⊥)
  {f : X ⟶ S}

/-- An open subset `W ≤ O`, as an open subset of the scheme `O`. -/
noncomputable def opensPreimageIso {O W : X.Opens} (h : W ≤ O) :
    (O.ι ⁻¹ᵁ W).toScheme ≅ W.toScheme :=
  IsOpenImmersion.isoOfRangeEq ((O.ι ⁻¹ᵁ W).ι ≫ O.ι) W.ι (by
    rw [Scheme.Opens.range_ι]
    ext x
    refine ⟨?_, fun hx ↦ ⟨⟨⟨x, h hx⟩, hx⟩, rfl⟩⟩
    rintro ⟨y, rfl⟩
    exact y.2)

lemma opensPreimageIso_hom_ι {O W : X.Opens} (h : W ≤ O) :
    (opensPreimageIso h).hom ≫ W.ι = (O.ι ⁻¹ᵁ W).ι ≫ O.ι :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

lemma opensPreimageIso_inv_ι {O W : X.Opens} (h : W ≤ O) :
    (opensPreimageIso h).inv ≫ (O.ι ⁻¹ᵁ W).ι = X.homOfLE h := by
  rw [← cancel_mono O.ι, Category.assoc, ← opensPreimageIso_hom_ι h, Iso.inv_hom_id_assoc,
    Scheme.homOfLE_ι]

section Glue

variable {ι : Type u} {U : ι → X.Opens} (D : ∀ i, FlatDeformation t ((U i).ι ≫ f))
  {β : (liftCechBand hst D).Transitions} (hβ : CechBand.CocycleCondition β)

include hβ in
/-- III.6.3, gluing step, over an open subset `O`: local flat lifts `D i` of the members of an open
cover of `O`, with transition isomorphisms that satisfy the cocycle condition, glue to a flat lift of
`O`. -/
theorem exists_flatDeformation_of_cocycleCondition_on {O : X.Opens} (hU : ⨆ i, U i = O) :
    ∃ (B : FlatDeformation t (O.ι ≫ f)) (c : ∀ i, (D i).X' ⟶ B.X'), (∀ i, IsOpenImmersion (c i)) ∧
      (∀ i, c i ≫ B.f' = (D i).f') ∧
      (∀ i, (D i).i ≫ c i = X.homOfLE ((le_iSup U i).trans hU.le) ≫ B.i) ∧
      ∀ (i j : ι) {V : X.Opens} (hi : V ≤ U i) (hj : V ≤ U j),
        trι hst β i j hi hj ≫ c j = (localOpen hst D hi).ι ≫ c i := by
  have hle (i : ι) : U i ≤ O := (le_iSup U i).trans hU.le
  let e (i : ι) := opensPreimageIso (hle i)
  have hcov : ⨆ i, O.ι ⁻¹ᵁ U i = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    have hx : x.1 ∈ ⨆ i, U i := hU.ge x.2
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    exact Opens.mem_iSup.mpr ⟨i, hi⟩
  have hpb (i : ι) : IsPullback ((e i).hom ≫ (D i).i) ((O.ι ⁻¹ᵁ U i).ι ≫ O.ι ≫ f) (D i).f' t :=
    (D i).isPullback.of_iso (e i).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp)
      (by
        rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, ← Category.assoc (e i).inv,
          opensPreimageIso_inv_ι, Scheme.homOfLE_ι_assoc]) (by simp) (by simp)
  have hV (i l : ι) : ((e i).hom ≫ (D i).i) ⁻¹ᵁ chartV hst D i l =
      (O.ι ⁻¹ᵁ U i).ι ⁻¹ᵁ (O.ι ⁻¹ᵁ U l) := by
    rw [Scheme.Hom.comp_preimage, chartGlueData_hV hst D i l, ← Scheme.Hom.comp_preimage,
      opensPreimageIso_hom_ι, Scheme.Hom.comp_preimage]
  have hkt (i l : ι) : O.toScheme.homOfLE (inf_le_left : O.ι ⁻¹ᵁ U i ⊓ O.ι ⁻¹ᵁ U l ≤ O.ι ⁻¹ᵁ U i) ≫
      ((e i).hom ≫ (D i).i) ≫ (chartGlueData hst D β hβ).ι i =
      O.toScheme.homOfLE inf_le_right ≫ ((e l).hom ≫ (D l).i) ≫ (chartGlueData hst D β hβ).ι l := by
    let e' : (O.ι ⁻¹ᵁ U i ⊓ O.ι ⁻¹ᵁ U l).toScheme ⟶ (U i ⊓ U l).toScheme :=
      IsOpenImmersion.lift (U i ⊓ U l).ι ((O.ι ⁻¹ᵁ U i ⊓ O.ι ⁻¹ᵁ U l).ι ≫ O.ι) (by
        rintro _ ⟨y, rfl⟩
        rw [Scheme.Opens.range_ι]
        exact y.2)
    have he' : e' ≫ (U i ⊓ U l).ι = (O.ι ⁻¹ᵁ U i ⊓ O.ι ⁻¹ᵁ U l).ι ≫ O.ι := IsOpenImmersion.lift_fac _ _ _
    have h₁ : O.toScheme.homOfLE (inf_le_left : O.ι ⁻¹ᵁ U i ⊓ O.ι ⁻¹ᵁ U l ≤ O.ι ⁻¹ᵁ U i) ≫ (e i).hom =
        e' ≫ X.homOfLE inf_le_left := by
      rw [← cancel_mono (U i).ι, Category.assoc, opensPreimageIso_hom_ι, Scheme.homOfLE_ι_assoc,
        Category.assoc, Scheme.homOfLE_ι, he']
    have h₂ : O.toScheme.homOfLE (inf_le_right : O.ι ⁻¹ᵁ U i ⊓ O.ι ⁻¹ᵁ U l ≤ O.ι ⁻¹ᵁ U l) ≫ (e l).hom =
        e' ≫ X.homOfLE inf_le_right := by
      rw [← cancel_mono (U l).ι, Category.assoc, opensPreimageIso_hom_ι, Scheme.homOfLE_ι_assoc,
        Category.assoc, Scheme.homOfLE_ι, he']
    rw [Category.assoc, Category.assoc, reassoc_of% h₁, reassoc_of% h₂,
      chartGlueData_hkt hst D hβ i l]
  obtain ⟨B, c, h₁, h₂, h₃, h₄⟩ := exists_flatDeformation_of_opensGlueData (t := t) (f := O.ι ≫ f)
    (chartGlueData hst D β hβ) (fun i ↦ O.ι ⁻¹ᵁ U i) hcov (fun i ↦ (D i).f')
    (fun i ↦ (e i).hom ≫ (D i).i) hpb hV (fun i l ↦ chartGlueData_hq hst D i l) hkt
  refine ⟨B, c, h₁, h₂, fun i ↦ ?_, fun i j V hi hj ↦ ?_⟩
  · have e₃ : ((e i).hom ≫ (D i).i) ≫ c i = (O.ι ⁻¹ᵁ U i).ι ≫ B.i := h₃ i
    rw [← opensPreimageIso_inv_ι (hle i), Category.assoc, ← e₃, Category.assoc,
      Iso.inv_hom_id_assoc]
  · have e : chartT hst D β i j ≫ (chartV hst D j i).ι ≫ c j = (chartV hst D i j).ι ≫ c i := h₄ i j
    have e' : trι hst β i j (inf_le_left : U i ⊓ U j ≤ U i) inf_le_right ≫ c j =
        (chartV hst D i j).ι ≫ c i := by
      rw [← chartT_ι, Category.assoc, e]
    rw [← homOfLE_trι hst β i j (inf_le_left : U i ⊓ U j ≤ U i) inf_le_right hi hj (le_inf hi hj)
      (localOpen_le hst D _ _ (le_inf hi hj)), Category.assoc, e', Scheme.homOfLE_ι_assoc]

end Glue

/-- Local lifts over a cover of `O`, glued along transition isomorphisms that satisfy the cocycle
condition, in the local category: the glued lift is isomorphic to the given ones, compatibly with the
transition isomorphisms. -/
theorem exists_gluedLiftOn {O : X.Opens} {κ : Type u} (D : κ → LocalLiftIndex f t)
    (hD : ⨆ k, (D k).1 = O)
    {β : ((localLiftBand hst f).reindex D (fun k ↦ (D k).1) fun _ ↦ le_rfl).Transitions}
    (hβ : CechBand.CocycleCondition β) :
    ∃ (B : FlatDeformation t (O.ι ≫ f)) (ψ : ∀ k, FlatDeformation.Iso
        (localLift hst (fun j : LocalLiftIndex f t ↦ j.2) (i := D k) le_rfl)
        (localLift hst (fun j : LocalLiftIndex f t ↦ j.2) (i := ⟨O, B⟩)
          ((le_iSup (fun k ↦ (D k).1) k).trans hD.le))),
      ((∀ k, Smooth (D k).2.f') → Smooth B.f') ∧
      ∀ (a b : κ) {W : X.Opens} (ha : W ≤ (D a).1) (hb : W ≤ (D b).1),
        (localLiftBand hst f).comp (CechBand.tr β a b ha hb)
          ((localLiftBand hst f).res hb (ψ b)) = (localLiftBand hst f).res ha (ψ a) := by
  obtain ⟨B, c, hc, hcf, hci, hcc⟩ := exists_flatDeformation_of_cocycleCondition_on hst
    (fun k ↦ (D k).2) (β := β) hβ hD
  have hψ (k : κ) := exists_iso_of_chart hst (fun j : LocalLiftIndex f t ↦ j.2)
    (a := D k) (b := ⟨O, B⟩) ((le_iSup (fun k ↦ (D k).1) k).trans hD.le) (c k) (hcf k) (hci k)
    (V := (D k).1) le_rfl
  refine ⟨B, fun k ↦ (hψ k).choose, fun hs ↦ ?_, fun a b W ha hb ↦ ?_⟩
  · have : IsZariskiLocalAtSource @Smooth.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
    refine IsZariskiLocalAtSource.of_iSup_eq_top (fun k ↦ (c k).opensRange) ?_ fun k ↦ ?_
    · refine eq_top_iff.mpr fun y _ ↦ ?_
      obtain ⟨x, rfl⟩ := (B.surjective hst).surj y
      have hx : x.1 ∈ ⨆ k, (D k).1 := hD.ge x.2
      obtain ⟨k, hk⟩ := Opens.mem_iSup.mp hx
      let z : (D k).1.toScheme := ⟨x.1, hk⟩
      refine Opens.mem_iSup.mpr ⟨k, (D k).2.i z, ?_⟩
      have e := congrArg (fun g : (D k).1.toScheme ⟶ B.X' ↦ g z) (hci k)
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at e
      refine e.trans (congrArg B.i ?_)
      apply O.ι.injective
      rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
      rfl
    · have e : (c k).opensRange.ι ≫ B.f' = (c k).isoOpensRange.inv ≫ (D k).2.f' := by
        rw [← hcf, ← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]
      rw [e]
      have := hs k
      infer_instance
  · refine iso_ext_of_comp_ι hst (fun j : LocalLiftIndex f t ↦ j.2) ?_
    have eb := isoRestrict_chart hst (fun j : LocalLiftIndex f t ↦ j.2) hb (hψ b).choose (c b)
      (hψ b).choose_spec
    have ea := isoRestrict_chart hst (fun j : LocalLiftIndex f t ↦ j.2) ha (hψ a).choose (c a)
      (hψ a).choose_spec
    refine Eq.trans ?_ ea.symm
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) eb).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (hcc a b ha hb)

end SGA.SGA1.ExposeIII
