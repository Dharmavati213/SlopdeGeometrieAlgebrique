/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Limits.EtaleSectionsGluing
import SGA.Foundations.Limits.FiniteEtale
import SGA.SGA1.ExposeXIII.FiniteEtaleSpecializesProper
import SGA.SGA1.ExposeXIII.KunnethConstantCoverings
import SGA.SGA1.ExposeXIII.TamePrimeToPProper

/-!
# SGA 1, Exposé XIII, 4.6 in characteristic `0`: coverings of `X × Y` are locally constant along `Y`

Let `k` be an algebraically closed field of characteristic `0`, `X` a connected, quasi-compact and quasi-separated `k`-scheme, and `Y` any `k`-scheme.

* `exists_etale_isConstantAfter`: every étale covering of `X × Y` comes from a covering of `X`, locally for the étale topology on `Y`.

This is the first half of 4.6 for any connected `Y`. The second half is in `KunnethAnyBaseMain`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV (FEt)

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Scheme.{u}} (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) [QuasiCompact sX]
  [QuasiSeparated sX] [ConnectedSpace X]

/-- The étale coverings of `X` and of `P = X × Spec O` are the same, if `O` is strictly henselian. -/
lemma isEquivalence_pullback_of_isStrictlyHenselian {O : CommRingCat.{u}} [IsStrictlyHenselian O] {r : Spec O ⟶ Spec (.of k)} {P : Scheme.{u}} {a : P ⟶ X}
    {b : P ⟶ Spec O} (hP : IsPullback a b sX r) : (ExposeV.FEt.pullback a).IsEquivalence := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective r
  let _ : Algebra k O := φ.hom.toAlgebra
  have hO := (isStrictlyHenselian_iff O).1 ‹_›
  have := hO.1
  have := hO.2
  have h₁ : (ExposeV.FEt.pullback (pullback.fst sX (Spec.map φ))).IsEquivalence := isEquivalence_pullback_of_henselianLocalRing sX O
  have e₁ : hP.isoPullback.hom ≫ pullback.fst sX (Spec.map φ) = a := hP.isoPullback_hom_fst
  rw [← e₁]
  exact ExposeV.FEt.isEquivalence_pullback_comp _ _

/-- **Towards XIII 4.6**, in characteristic `0`: let `k` be an algebraically closed field of characteristic `0`, `X` a connected, quasi-compact and quasi-separated
`k`-scheme, and `Y` any `k`-scheme. Every étale covering `E` of `X × Y` comes from an étale covering of `X`, locally for the étale topology on `Y`. -/
theorem exists_etale_isConstantAfter (E : FEt (pullback sX sY)) (y : Y) :
    ∃ (V : Scheme.{u}) (v : V ⟶ Y) (_ : Etale v), y ∈ Set.range v ∧ IsConstantAfter sX sY E.hom v := by
  let f := pullback.snd sX sY
  have hEf : IsFinite E.hom := E.prop.1
  have hEe : Etale E.hom := E.prop.2
  let η := Y.fromSpecAlgClosure y
  let C := η.affineEtaleNbhdPullbackCone f
  let D := η.affineEtaleNbhdPullbackDiagram f
  have hc : IsLimit C := η.isLimitAffineEtaleNbhdPullbackCone f
  have : IsStrictlyHenselian η.strictLocalization := inferInstance
  -- the covering over the strict localization
  let g : C.pt ⟶ pullback sX sY := pullback.snd η.fromSpecStrictLocalization f
  let a : C.pt ⟶ X := g ≫ pullback.fst sX sY
  have hP : IsPullback a (pullback.fst η.fromSpecStrictLocalization f) sX (η.fromSpecStrictLocalization ≫ sY) :=
    (IsPullback.of_hasPullback η.fromSpecStrictLocalization f).flip.paste_horiz (IsPullback.of_hasPullback sX sY)
  have := isEquivalence_pullback_of_isStrictlyHenselian sX hP
  let A : FEt X := (ExposeV.FEt.pullback a).objPreimage ((ExposeV.FEt.pullback g).obj E)
  let i : (ExposeV.FEt.pullback a).obj A ≅ (ExposeV.FEt.pullback g).obj E := (ExposeV.FEt.pullback a).objObjPreimageIso _
  have hAf : IsFinite A.hom := A.prop.1
  have hAe : Etale A.hom := A.prop.2
  -- two schemes over a neighbourhood
  obtain ⟨k₀⟩ : Nonempty η.AffineEtaleNbhd := IsCofiltered.nonempty
  have hg (j : η.AffineEtaleNbhd) : C.π.app j ≫ pullback.snd j.nbhd.hom f = g := by
    refine (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  let p₁ : pullback E.hom (pullback.snd k₀.nbhd.hom f) ⟶ D.obj k₀ := pullback.snd _ _
  let p₂ : pullback A.hom (pullback.snd k₀.nbhd.hom f ≫ pullback.fst sX sY) ⟶ D.obj k₀ := pullback.snd _ _
  let q : pullback E.hom g ⟶ C.pt := pullback.snd _ _
  have hiw : i.inv.left ≫ pullback.snd A.hom a = q := MorphismProperty.Over.w i.inv
  have hii : IsIso i.inv.left := ⟨i.hom.left, congrArg (fun m ↦ m.left) i.inv_hom_id, congrArg (fun m ↦ m.left) i.hom_inv_id⟩
  have ha : C.π.app k₀ ≫ pullback.snd k₀.nbhd.hom f ≫ pullback.fst sX sY = a := by rw [reassoc_of% hg k₀]
  let e₁ : pullback E.hom g ⟶ pullback E.hom (pullback.snd k₀.nbhd.hom f) :=
    pullback.lift (pullback.fst E.hom g) (q ≫ C.π.app k₀) (by rw [Category.assoc, hg, pullback.condition])
  let e₂ : pullback E.hom g ⟶ pullback A.hom (pullback.snd k₀.nbhd.hom f ≫ pullback.fst sX sY) :=
    pullback.lift (i.inv.left ≫ pullback.fst A.hom a) (q ≫ C.π.app k₀) (by
      rw [Category.assoc, Category.assoc, ha, pullback.condition, reassoc_of% hiw])
  have h₁ : IsPullback e₁ q p₁ (C.π.app k₀) := by
    refine IsPullback.of_right (h₁₂ := pullback.fst E.hom _) (h₂₂ := pullback.snd k₀.nbhd.hom f) (v₁₃ := E.hom) ?_ (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback E.hom _)
    rw [pullback.lift_fst, hg]
    exact IsPullback.of_hasPullback E.hom g
  have h₂ : IsPullback e₂ q p₂ (C.π.app k₀) := by
    refine IsPullback.of_right (h₁₂ := pullback.fst A.hom _) (h₂₂ := pullback.snd k₀.nbhd.hom f ≫ pullback.fst sX sY) (v₁₃ := A.hom) ?_ (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback A.hom _)
    rw [pullback.lift_fst, ha]
    exact IsPullback.of_iso_pullback ⟨by rw [Category.assoc, pullback.condition, reassoc_of% hiw]⟩ (asIso i.inv.left) rfl hiw
  obtain ⟨j, θ, hθ, -⟩ := Scheme.exists_iso_of_isPullback hc h₁ h₂
  -- the result over the neighbourhood
  let v := j.left.nbhd.hom
  have hv : Etale v := j.left.nbhd.prop
  let δ : pullback v f ⟶ pullback k₀.nbhd.hom f := D.map j.hom
  have hδ : δ ≫ pullback.snd k₀.nbhd.hom f = pullback.snd v f := (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have hV : IsPullback (pullback.snd v f ≫ pullback.fst sX sY) (pullback.fst v f) sX (v ≫ sY) :=
    (IsPullback.of_hasPullback v f).flip.paste_horiz (IsPullback.of_hasPullback sX sY)
  let τ : pullback v f ≅ pullback sX (v ≫ sY) := hV.isoPullback
  have hτ₁ : τ.hom ≫ pullback.fst sX (v ≫ sY) = pullback.snd v f ≫ pullback.fst sX sY := hV.isoPullback_hom_fst
  have hτ₂ : τ.hom ≫ pullback.snd sX (v ≫ sY) = pullback.fst v f := hV.isoPullback_hom_snd
  have hτ : τ.hom ≫ prodMap sX sY v = pullback.snd v f := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hτ₁]
    · rw [Category.assoc, pullback.lift_snd, reassoc_of% hτ₂]
      exact pullback.condition
  have h₃ : IsPullback (pullback.fst p₁ δ ≫ pullback.fst E.hom (pullback.snd k₀.nbhd.hom f)) (pullback.snd p₁ δ) E.hom (pullback.snd v f) := by
    rw [← hδ]
    exact (IsPullback.of_hasPullback p₁ δ).paste_horiz (IsPullback.of_hasPullback E.hom _)
  have h₄ : IsPullback (pullback.fst p₂ δ ≫ pullback.fst A.hom (pullback.snd k₀.nbhd.hom f ≫ pullback.fst sX sY)) (pullback.snd p₂ δ) A.hom
      (pullback.snd v f ≫ pullback.fst sX sY) := by
    have h := (IsPullback.of_hasPullback p₂ δ).paste_horiz (IsPullback.of_hasPullback A.hom (pullback.snd k₀.nbhd.hom f ≫ pullback.fst sX sY))
    rwa [reassoc_of% hδ] at h
  have h₅ : IsPullback (θ.hom ≫ pullback.fst p₂ δ ≫ pullback.fst A.hom (pullback.snd k₀.nbhd.hom f ≫ pullback.fst sX sY)) (pullback.snd p₁ δ) A.hom
      (pullback.snd v f ≫ pullback.fst sX sY) :=
    IsPullback.of_iso h₄ θ.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by
      rw [Iso.symm_hom, Iso.refl_hom, Category.comp_id, Iso.eq_inv_comp]
      exact hθ) (by simp) (by simp)
  have h₆ : IsPullback (pullback.fst p₁ δ ≫ pullback.fst E.hom (pullback.snd k₀.nbhd.hom f)) (pullback.snd p₁ δ ≫ τ.hom) E.hom (prodMap sX sY v) :=
    IsPullback.of_iso h₃ (Iso.refl _) (Iso.refl _) τ (Iso.refl _) (by simp) (by simp) (by simp) ((Category.comp_id _).trans hτ.symm)
  have h₇ : IsPullback (θ.hom ≫ pullback.fst p₂ δ ≫ pullback.fst A.hom (pullback.snd k₀.nbhd.hom f ≫ pullback.fst sX sY)) (pullback.snd p₁ δ ≫ τ.hom) A.hom
      (pullback.fst sX (v ≫ sY)) :=
    IsPullback.of_iso h₅ (Iso.refl _) (Iso.refl _) τ (Iso.refl _) (by simp) (by simp) (by simp) ((Category.comp_id _).trans hτ₁.symm)
  refine ⟨j.left.nbhd.left, v, hv, ?_, A, _, _, _, _, h₆, h₇⟩
  have h₈ := imagePoint_mem_range_nbhd η j.left
  obtain ⟨z, hz⟩ : ∃ z, η z = y := ⟨_, Scheme.fromSpecAlgClosure_apply _ _⟩
  have h₉ : η.imagePoint = y := (Scheme.Hom.apply_eq_imagePoint η z).symm.trans hz
  obtain ⟨w, hw⟩ := h₈
  exact ⟨w, hw.trans h₉⟩

end SGA.SGA1.ExposeXIII
