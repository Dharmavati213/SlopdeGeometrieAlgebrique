/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Limits.PropertiesLimitFinite
import SGA.Foundations.Limits.PropertiesLimitSurjective

/-!
# A finite morphism over a limit comes from a finite stage, with its restriction to a closed subscheme of an open subscheme

Let `S'` be the limit of schemes `E i` over `S`. Let `Z` be a scheme over `S`, and `x : X ⟶ U` a closed immersion into an open subscheme of `Z`. Let `N ⟶ Z ×_S S'` be
finite, such that the inverse image of `U` in `N` lies over `X` and maps onto `X ×_S S'`.

* `exists_finite_model`: then `N` comes from a finite morphism over some `E k`, with the same properties.

This is the passage from the geometric generic point to an open subset in the proof of XIII 3.1.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Diagrams

/-- A fibre product over `Z`, after a change of base. -/
lemma isPullback_map_fst {N N' B B' Z Y : Scheme.{u}} {e : N' ⟶ N} {a : N' ⟶ B'} {p : N ⟶ B} {b : B' ⟶ B} (H : IsPullback e a p b) (n : N ⟶ Z) (y : Y ⟶ Z) :
    IsPullback (pullback.map (e ≫ n) y n y e (𝟙 Y) (𝟙 Z) (by simp) (by simp)) (pullback.fst (e ≫ n) y ≫ a) (pullback.fst n y ≫ p) b := by
  have h₁ : IsPullback (pullback.fst (e ≫ n) y) (pullback.map (e ≫ n) y n y e (𝟙 Y) (𝟙 Z) (by simp) (by simp)) e (pullback.fst n y) := by
    refine IsPullback.of_bot (v₂₁ := pullback.snd n y) (v₂₂ := n) (h₃₁ := y) ?_ (by simp) (IsPullback.of_hasPullback n y)
    have h₂ : pullback.map (e ≫ n) y n y e (𝟙 Y) (𝟙 Z) (by simp) (by simp) ≫ pullback.snd n y = pullback.snd (e ≫ n) y := by simp
    rw [h₂]
    exact IsPullback.of_hasPullback (e ≫ n) y
  exact h₁.flip.paste_vert H

/-- A property which is stable under change of base, on a smaller change of base. -/
lemma prop_of_isPullback_factor (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] {T W W₀ T' W' : Scheme.{u}} {u : T ⟶ W} (c₀ : W₀ ⟶ W)
    (h : P (pullback.snd u c₀)) (d : W' ⟶ W₀) {t : T' ⟶ T} {u' : T' ⟶ W'} (H : IsPullback t u' u (d ≫ c₀)) : P u' := by
  let l : T' ⟶ pullback u c₀ := pullback.lift t (u' ≫ d) (by rw [H.w, Category.assoc])
  have hl : IsPullback l u' (pullback.snd u c₀) d := by
    refine IsPullback.of_right (h₁₂ := pullback.fst u c₀) (h₂₂ := c₀) (v₁₃ := u) ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback u c₀)
    rw [pullback.lift_fst]
    exact H
  exact MorphismProperty.of_isPullback hl h

end Diagrams

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {E : I ⥤ Scheme.{u}} [∀ {i j} (f : i ⟶ j), IsAffineHom (E.map f)]
  [∀ i, CompactSpace (E.obj i)] [∀ i, QuasiSeparatedSpace (E.obj i)] {c : Cone E}

/-- Let `S'` be the limit of schemes `E i` over `S`, `Z` a scheme over `S`, and `x : X ⟶ U` a closed immersion into an open subscheme of `Z`. Let `ν : NK ⟶ Z ×_S S'` be
finite and of finite presentation, with the projection `nK` to `Z`. Suppose that the inverse image of `U` in `NK` lies over `X` and maps onto `X ×_S S'`. Then all this comes
from some `E k`. -/
theorem exists_finite_model (hc : IsLimit c) {S : Scheme.{u}} (s : ∀ i, E.obj i ⟶ S) (hs : ∀ {i i' : I} (g : i ⟶ i'), E.map g ≫ s i' = s i) (j₀ : I)
    {Z X : Scheme.{u}} (qZ : Z ⟶ S) [LocallyOfFinitePresentation qZ] [QuasiCompact qZ] [QuasiSeparated qZ] {U : Z.Opens} [QuasiCompact U.ι] (x : X ⟶ U)
    [IsClosedImmersion x] [LocallyOfFinitePresentation x] {ρ : c.pt ⟶ S} (hρ : c.π.app j₀ ≫ s j₀ = ρ) {NK : Scheme.{u}} (ν : NK ⟶ pullback qZ ρ) [IsFinite ν]
    [LocallyOfFinitePresentation ν] (nK : NK ⟶ Z) (hnK : ν ≫ pullback.fst qZ ρ = nK)
    (ha : IsIso (pullback.map nK (x ≫ U.ι) nK U.ι (𝟙 NK) x (𝟙 Z) (by simp) (by simp)))
    (hb : Surjective (pullback.lift (pullback.snd nK (x ≫ U.ι)) (pullback.fst nK (x ≫ U.ι) ≫ ν ≫ pullback.snd qZ ρ) (by
      rw [← pullback.condition_assoc, ← hnK, Category.assoc, Category.assoc, Category.assoc, pullback.condition]) :
        pullback nK (x ≫ U.ι) ⟶ pullback ((x ≫ U.ι) ≫ qZ) ρ))
    (hcl : IsClosedImmersion (pullback.lift (pullback.snd nK (x ≫ U.ι)) (pullback.fst nK (x ≫ U.ι) ≫ ν ≫ pullback.snd qZ ρ) (by
      rw [← pullback.condition_assoc, ← hnK, Category.assoc, Category.assoc, Category.assoc, pullback.condition]) :
        pullback nK (x ≫ U.ι) ⟶ pullback ((x ≫ U.ι) ≫ qZ) ρ)) :
    ∃ (k : I) (N : Scheme.{u}) (n : N ⟶ Z) (p : N ⟶ E.obj k) (hnp : n ≫ qZ = p ≫ s k) (e : NK ⟶ N),
      IsFinite (pullback.lift n p hnp : N ⟶ pullback qZ (s k)) ∧ LocallyOfFinitePresentation (pullback.lift n p hnp : N ⟶ pullback qZ (s k)) ∧
      IsIso (pullback.map n (x ≫ U.ι) n U.ι (𝟙 N) x (𝟙 Z) (by simp) (by simp)) ∧
      Surjective (pullback.lift (pullback.snd n (x ≫ U.ι)) (pullback.fst n (x ≫ U.ι) ≫ p) (by
        rw [← pullback.condition_assoc, Category.assoc, hnp]) : pullback n (x ≫ U.ι) ⟶ pullback ((x ≫ U.ι) ≫ qZ) (s k)) ∧
      IsClosedImmersion (pullback.lift (pullback.snd n (x ≫ U.ι)) (pullback.fst n (x ≫ U.ι) ≫ p) (by
        rw [← pullback.condition_assoc, Category.assoc, hnp]) : pullback n (x ≫ U.ι) ⟶ pullback ((x ≫ U.ι) ≫ qZ) (s k)) ∧
      e ≫ n = nK ∧ IsPullback e (ν ≫ pullback.snd qZ ρ) p (c.π.app k) := by
  let x₁ : X ⟶ Z := x ≫ U.ι
  let gK := pullback.fst qZ ρ
  let pK : pullback qZ ρ ⟶ c.pt := pullback.snd qZ ρ
  -- the diagram of the schemes `Z ×_S E i`
  let q₀ : pullback qZ (s j₀) ⟶ E.obj j₀ := pullback.snd qZ (s j₀)
  have hZ₀ : IsPullback (pullback.fst qZ (s j₀)) q₀ qZ (s j₀) := IsPullback.of_hasPullback _ _
  let e₀ : pullback qZ ρ ⟶ pullback qZ (s j₀) := hZ₀.lift gK (pK ≫ c.π.app j₀) (by rw [Category.assoc, hρ]; exact pullback.condition)
  have he₀ : e₀ ≫ pullback.fst qZ (s j₀) = gK := hZ₀.lift_fst _ _ _
  have he₀' : e₀ ≫ q₀ = pK ≫ c.π.app j₀ := hZ₀.lift_snd _ _ _
  have hK₀ : IsPullback e₀ pK q₀ (c.π.app j₀) := by
    refine IsPullback.of_right (h₁₂ := pullback.fst qZ (s j₀)) (h₂₂ := s j₀) (v₁₃ := qZ) ?_ he₀' hZ₀
    rw [he₀, hρ]
    exact IsPullback.of_hasPullback qZ ρ
  have := Scheme.compactSpace_baseChangeDiagram (E := E) q₀
  have := Scheme.quasiSeparatedSpace_baseChangeDiagram (E := E) q₀
  let D := Scheme.baseChangeDiagramOver E q₀
  let C := Scheme.baseChangeConeOver hK₀
  have hC : IsLimit C := Scheme.isLimitBaseChangeConeOver hc hK₀
  let ν' : NK ⟶ C.pt := ν
  have hν₁ : IsFinite ν' := ‹IsFinite ν›
  have hν₂ : LocallyOfFinitePresentation ν' := ‹LocallyOfFinitePresentation ν›
  obtain ⟨o, N₀, ν₀, eN₀, _, _, _, hN₀⟩ := Scheme.exists_isPullback_of_isLimit_of_locallyOfFinitePresentation hC ν'
  obtain ⟨o₁, g₁, hfin⟩ := Scheme.limitDescends_isFinite D C hC ν₀ eN₀ ν' hN₀ hν₁
  let M₀ : Scheme.LimitModel C ν' o := { obj := N₀, hom := ν₀, proj := eN₀, isPullback := hN₀ }
  let M₁ := M₀.lower g₁
  let j := o₁.left
  let N₁ := M₁.obj
  let ν₁ : N₁ ⟶ D.obj o₁ := M₁.hom
  have hν₁f : IsFinite ν₁ := hfin
  have hν₁p : LocallyOfFinitePresentation ν₁ := M₁.locallyOfFinitePresentation
  let pD : D.obj o₁ ⟶ E.obj j := pullback.snd q₀ (E.map o₁.hom)
  let gD : D.obj o₁ ⟶ Z := pullback.fst q₀ (E.map o₁.hom) ≫ pullback.fst qZ (s j₀)
  have hD : IsPullback gD pD qZ (s j) := by
    have h₁ := (IsPullback.of_hasPullback q₀ (E.map o₁.hom)).paste_horiz hZ₀
    rwa [hs o₁.hom] at h₁
  let n₁ : N₁ ⟶ Z := ν₁ ≫ gD
  let p₁ : N₁ ⟶ E.obj j := ν₁ ≫ pD
  have hnp₁ : n₁ ≫ qZ = p₁ ≫ s j := by rw [Category.assoc, hD.w, Category.assoc]
  let e₁ : NK ⟶ N₁ := M₁.proj
  have hXD : IsPullback (C.π.app o₁) pK pD (c.π.app j) := Scheme.isPullback_baseChangeCone hK₀ o₁
  have hN₁ : IsPullback e₁ (ν ≫ pK) p₁ (c.π.app j) := M₁.isPullback.paste_vert hXD
  have hCg : C.π.app o₁ ≫ gD = gK := by
    have h₁ : C.π.app o₁ ≫ pullback.fst q₀ (E.map o₁.hom) = e₀ := by
      simp only [C, Scheme.baseChangeConeOver_π_app]
      exact pullback.lift_fst _ _ _
    rw [reassoc_of% h₁, he₀]
  have hen₁ : e₁ ≫ n₁ = nK := by
    have h₁ : e₁ ≫ n₁ = ν' ≫ C.π.app o₁ ≫ gD :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ gD) M₁.isPullback.w).trans (Category.assoc _ _ _))
    rw [h₁, hCg]
    exact hnK
  subst hen₁
  -- the inverse image of `U` lies over `X`
  let T₁ := pullback n₁ x₁
  let W₁ := pullback n₁ U.ι
  let pT : T₁ ⟶ E.obj j := pullback.fst n₁ x₁ ≫ p₁
  let pW : W₁ ⟶ E.obj j := pullback.fst n₁ U.ι ≫ p₁
  let u₁ : T₁ ⟶ W₁ := pullback.map n₁ x₁ n₁ U.ι (𝟙 N₁) x (𝟙 Z) (by simp) (by simp [x₁])
  have hu₁ : IsPullback (pullback.snd n₁ x₁) u₁ x (pullback.snd n₁ U.ι) := by
    refine IsPullback.of_bot (v₂₁ := pullback.fst n₁ U.ι) (v₂₂ := U.ι) (h₃₁ := n₁) ?_ (by simp [u₁]) (IsPullback.of_hasPullback n₁ U.ι).flip
    have h₁ : u₁ ≫ pullback.fst n₁ U.ι = pullback.fst n₁ x₁ := by simp [u₁]
    rw [h₁]
    exact (IsPullback.of_hasPullback n₁ x₁).flip
  have hu₁f : LocallyOfFinitePresentation u₁ := MorphismProperty.of_isPullback hu₁ inferInstance
  have hu₁c : IsClosedImmersion u₁ := MorphismProperty.of_isPullback hu₁ inferInstance
  have hpWT : u₁ ≫ pW = pT := by simp [u₁, pW, pT]
  have hqD₁ : QuasiCompact pD := MorphismProperty.pullback_snd _ _ inferInstance
  have hqD₂ : QuasiSeparated pD := MorphismProperty.pullback_snd _ _ inferInstance
  have hqp₁ : QuasiCompact p₁ := inferInstanceAs (QuasiCompact (ν₁ ≫ pD))
  have hqp₂ : QuasiSeparated p₁ := inferInstanceAs (QuasiSeparated (ν₁ ≫ pD))
  have hTK := isPullback_map_fst hN₁ n₁ x₁
  have hWK := isPullback_map_fst hN₁ n₁ U.ι
  let uK : pullback (e₁ ≫ n₁) x₁ ⟶ pullback (e₁ ≫ n₁) U.ι := pullback.map (e₁ ≫ n₁) x₁ (e₁ ≫ n₁) U.ι (𝟙 NK) x (𝟙 Z) (by simp) (by simp [x₁])
  have hTW : IsPullback (pullback.map (e₁ ≫ n₁) x₁ n₁ x₁ e₁ (𝟙 X) (𝟙 Z) (by simp) (by simp)) uK u₁
      (pullback.map (e₁ ≫ n₁) U.ι n₁ U.ι e₁ (𝟙 _) (𝟙 Z) (by simp) (by simp)) := by
    refine IsPullback.of_bot (v₂₁ := pullback.fst (e₁ ≫ n₁) U.ι ≫ ν ≫ pK) (v₂₂ := pW) (h₃₁ := c.π.app j) ?_ ?_ hWK
    · have h₀ : uK ≫ pullback.fst (e₁ ≫ n₁) U.ι = pullback.fst (e₁ ≫ n₁) x₁ := (pullback.lift_fst _ _ _).trans (Category.comp_id _)
      have h₁ : uK ≫ pullback.fst (e₁ ≫ n₁) U.ι ≫ ν ≫ pK = pullback.fst (e₁ ≫ n₁) x₁ ≫ ν ≫ pK := by
        rw [reassoc_of% h₀]
      rw [h₁, hpWT]
      exact hTK
    · refine pullback.hom_ext ?_ ?_
      · have h₀ : uK ≫ pullback.fst (e₁ ≫ n₁) U.ι = pullback.fst (e₁ ≫ n₁) x₁ := (pullback.lift_fst _ _ _).trans (Category.comp_id _)
        simp only [u₁, Category.assoc, pullback.map, pullback.lift_fst, Category.comp_id]
        rw [reassoc_of% h₀]
      · have h₀ : uK ≫ pullback.snd (e₁ ≫ n₁) U.ι = pullback.snd (e₁ ≫ n₁) x₁ ≫ x := pullback.lift_snd _ _ _
        simp only [u₁, Category.assoc, pullback.map, pullback.lift_snd, pullback.lift_snd_assoc, Category.comp_id, Category.id_comp]
        rw [h₀]
  obtain ⟨ka, hka⟩ := Scheme.limitDescends_relative Scheme.limitDescends_isIso hc pW u₁ hWK hTW ha
  -- it maps onto `X`
  let Xj := pullback (x₁ ≫ qZ) (s j)
  let u₂ : T₁ ⟶ Xj := pullback.lift (pullback.snd n₁ x₁) pT (by
    rw [← pullback.condition_assoc, hnp₁]
    exact (Category.assoc _ _ _).symm)
  have hu₂s : u₂ ≫ pullback.snd (x₁ ≫ qZ) (s j) = pT := pullback.lift_snd _ _ _
  let xj : Xj ⟶ D.obj o₁ := hD.lift (pullback.fst (x₁ ≫ qZ) (s j) ≫ x₁) (pullback.snd (x₁ ≫ qZ) (s j)) (by rw [Category.assoc]; exact pullback.condition)
  have hxj₁ : xj ≫ gD = pullback.fst (x₁ ≫ qZ) (s j) ≫ x₁ := hD.lift_fst _ _ _
  have hxj₂ : xj ≫ pD = pullback.snd (x₁ ≫ qZ) (s j) := hD.lift_snd _ _ _
  have hxj : IsPullback (pullback.fst (x₁ ≫ qZ) (s j)) xj x₁ gD := by
    refine IsPullback.of_bot (v₂₁ := pD) (v₂₂ := qZ) (h₃₁ := s j) ?_ hxj₁.symm hD
    rw [hxj₂]
    exact IsPullback.of_hasPullback _ _
  have hu₂ : IsPullback (pullback.fst n₁ x₁) u₂ ν₁ xj := by
    refine IsPullback.of_bot (v₂₁ := pullback.fst (x₁ ≫ qZ) (s j)) (v₂₂ := gD) (h₃₁ := x₁) ?_ ?_ hxj.flip
    · have h₁ : u₂ ≫ pullback.fst (x₁ ≫ qZ) (s j) = pullback.snd n₁ x₁ := pullback.lift_fst _ _ _
      rw [h₁]
      exact IsPullback.of_hasPullback n₁ x₁
    · refine hD.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, hxj₁]
        have h₁ : u₂ ≫ pullback.fst (x₁ ≫ qZ) (s j) = pullback.snd n₁ x₁ := pullback.lift_fst _ _ _
        rw [reassoc_of% h₁]
        exact pullback.condition
      · rw [Category.assoc, Category.assoc, hxj₂, hu₂s]
  have hu₂f : LocallyOfFinitePresentation u₂ := MorphismProperty.of_isPullback hu₂ inferInstance
  have hu₂i : IsFinite u₂ := MorphismProperty.of_isPullback hu₂ inferInstance
  have hρj : c.π.app j ≫ s j = ρ := by
    rw [← hρ, ← hs o₁.hom, ← Category.assoc, c.w]
  have hXK : IsPullback (pullback.map (x₁ ≫ qZ) ρ (x₁ ≫ qZ) (s j) (𝟙 X) (c.π.app j) (𝟙 S) (by simp) (by simp [hρj])) (pullback.snd (x₁ ≫ qZ) ρ)
      (pullback.snd (x₁ ≫ qZ) (s j)) (c.π.app j) := by
    refine IsPullback.of_right (h₁₂ := pullback.fst (x₁ ≫ qZ) (s j)) (h₂₂ := s j) (v₁₃ := x₁ ≫ qZ) ?_ (by simp) (IsPullback.of_hasPullback _ _)
    have h₁ : pullback.map (x₁ ≫ qZ) ρ (x₁ ≫ qZ) (s j) (𝟙 X) (c.π.app j) (𝟙 S) (by simp) (by simp [hρj]) ≫ pullback.fst (x₁ ≫ qZ) (s j) =
        pullback.fst (x₁ ≫ qZ) ρ := by simp
    rw [h₁, hρj]
    exact IsPullback.of_hasPullback _ _
  let vK : pullback (e₁ ≫ n₁) x₁ ⟶ pullback (x₁ ≫ qZ) ρ := pullback.lift (pullback.snd (e₁ ≫ n₁) x₁) (pullback.fst (e₁ ≫ n₁) x₁ ≫ ν ≫ pullback.snd qZ ρ) (by
    rw [← pullback.condition_assoc, ← hnK, Category.assoc, Category.assoc, Category.assoc, pullback.condition])
  have hvK : Surjective vK := hb
  have hTX : IsPullback (pullback.map (e₁ ≫ n₁) x₁ n₁ x₁ e₁ (𝟙 X) (𝟙 Z) (by simp) (by simp)) vK u₂
      (pullback.map (x₁ ≫ qZ) ρ (x₁ ≫ qZ) (s j) (𝟙 X) (c.π.app j) (𝟙 S) (by simp) (by simp [hρj])) := by
    refine IsPullback.of_bot (v₂₁ := pullback.snd (x₁ ≫ qZ) ρ) (v₂₂ := pullback.snd (x₁ ≫ qZ) (s j)) (h₃₁ := c.π.app j) ?_ ?_ hXK
    · have h₁ : vK ≫ pullback.snd (x₁ ≫ qZ) ρ = pullback.fst (e₁ ≫ n₁) x₁ ≫ ν ≫ pK := pullback.lift_snd _ _ _
      rw [h₁, hu₂s]
      exact hTK
    · refine pullback.hom_ext ?_ ?_
      · simp [u₂, vK]
      · have h₁ : vK ≫ pullback.snd (x₁ ≫ qZ) ρ = pullback.fst (e₁ ≫ n₁) x₁ ≫ ν ≫ pK := pullback.lift_snd _ _ _
        refine (Category.assoc _ _ _).trans ((congrArg _ hu₂s).trans (hTK.w.trans ?_))
        refine Eq.trans ?_ (Category.assoc _ _ _).symm
        refine Eq.trans ?_ (congrArg (vK ≫ ·) (pullback.lift_snd _ _ _).symm)
        rw [reassoc_of% h₁, Category.assoc, Category.assoc]
  have hqX₁ : QuasiCompact (x₁ ≫ qZ) := inferInstance
  have hqX₂ : QuasiSeparated (x₁ ≫ qZ) := inferInstance
  obtain ⟨kb, hkb⟩ := Scheme.limitDescends_relative Scheme.limitDescends_surjective hc (pullback.snd (x₁ ≫ qZ) (s j)) u₂ hXK hTX hvK
  have hvKc : IsClosedImmersion vK := hcl
  obtain ⟨kc, hkc⟩ := Scheme.limitDescends_relative Scheme.limitDescends_isClosedImmersion hc (pullback.snd (x₁ ≫ qZ) (s j)) u₂ hXK hTX hvKc
  -- a common stage
  let k := IsCofiltered.min ka (IsCofiltered.min kb kc)
  let γa : k ⟶ ka := IsCofiltered.minToLeft _ _
  let γb : k ⟶ kb := IsCofiltered.minToRight _ _ ≫ IsCofiltered.minToLeft _ _
  let γc : k ⟶ kc := IsCofiltered.minToRight _ _ ≫ IsCofiltered.minToRight _ _
  let m : k.left ⟶ j := k.hom
  have hγ {k' : Over j} (γ : k ⟶ k') : E.map γ.left ≫ E.map k'.hom = E.map m := by
    rw [← E.map_comp]
    exact congrArg E.map (Over.w γ)
  let N := pullback p₁ (E.map m)
  let r : N ⟶ N₁ := pullback.fst p₁ (E.map m)
  have hN : IsPullback r (pullback.snd p₁ (E.map m)) p₁ (E.map m) := IsPullback.of_hasPullback _ _
  let n : N ⟶ Z := r ≫ n₁
  let p : N ⟶ E.obj k.left := pullback.snd p₁ (E.map m)
  have hnp : n ≫ qZ = p ≫ s k.left := by
    rw [Category.assoc, hnp₁, ← Category.assoc, hN.w, Category.assoc, hs]
  have hTk := isPullback_map_fst hN n₁ x₁
  have hWk := isPullback_map_fst hN n₁ U.ι
  let e : NK ⟶ N := hN.lift e₁ ((ν ≫ pK) ≫ c.π.app k.left) (by rw [hN₁.w]; simp only [Category.assoc, c.w])
  have he₁ : e ≫ r = e₁ := hN.lift_fst _ _ _
  have he₂ : e ≫ p = (ν ≫ pK) ≫ c.π.app k.left := hN.lift_snd _ _ _
  have hZk : IsPullback (pullback.map qZ (s k.left) qZ (s j) (𝟙 Z) (E.map m) (𝟙 S) (by simp) (by simp [hs])) (pullback.snd qZ (s k.left))
      (pullback.snd qZ (s j)) (E.map m) := by
    refine IsPullback.of_right (h₁₂ := pullback.fst qZ (s j)) (h₂₂ := s j) (v₁₃ := qZ) ?_ (by simp) (IsPullback.of_hasPullback _ _)
    have h₁ : pullback.map qZ (s k.left) qZ (s j) (𝟙 Z) (E.map m) (𝟙 S) (by simp) (by simp [hs]) ≫ pullback.fst qZ (s j) = pullback.fst qZ (s k.left) := by simp
    rw [h₁, hs]
    exact IsPullback.of_hasPullback _ _
  -- the morphism to `Z ×_S E k` is the change of base of `ν₁`
  let lam₁ : N₁ ⟶ pullback qZ (s j) := pullback.lift n₁ p₁ hnp₁
  have hlam₁ : lam₁ = ν₁ ≫ hD.isoPullback.hom := by
    refine pullback.hom_ext ?_ ?_
    · rw [pullback.lift_fst, Category.assoc, hD.isoPullback_hom_fst]
    · rw [pullback.lift_snd, Category.assoc, hD.isoPullback_hom_snd]
  have hlam₁f : IsFinite lam₁ := by rw [hlam₁]; infer_instance
  have hlam₁p : LocallyOfFinitePresentation lam₁ := by rw [hlam₁]; infer_instance
  let lam : N ⟶ pullback qZ (s k.left) := pullback.lift n p hnp
  have hlam : IsPullback r lam lam₁ (pullback.map qZ (s k.left) qZ (s j) (𝟙 Z) (E.map m) (𝟙 S) (by simp) (by simp [hs])) := by
    refine IsPullback.of_bot (v₂₁ := pullback.snd qZ (s k.left)) (v₂₂ := pullback.snd qZ (s j)) (h₃₁ := E.map m) ?_ ?_ hZk
    · rw [pullback.lift_snd, pullback.lift_snd]
      exact hN
    · refine pullback.hom_ext (by simp [lam₁, lam, n]) ?_
      rw [Category.assoc, pullback.lift_snd, hN.w]
      simp [lam, p]
  have hvk (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] (k' : Over j) (γ : k ⟶ k')
      (hP : P (pullback.snd u₂ (pullback.fst (pullback.snd (x₁ ≫ qZ) (s j)) (E.map k'.hom)))) :
      P (pullback.lift (pullback.snd n x₁) (pullback.fst n x₁ ≫ p) (by
        rw [← pullback.condition_assoc, Category.assoc]
        exact congrArg (pullback.fst n x₁ ≫ ·) hnp) : pullback n x₁ ⟶ pullback (x₁ ≫ qZ) (s k.left)) := by
    let v : pullback n x₁ ⟶ pullback (x₁ ≫ qZ) (s k.left) := pullback.lift (pullback.snd n x₁) (pullback.fst n x₁ ≫ p) (by
      rw [← pullback.condition_assoc, Category.assoc]
      exact congrArg (pullback.fst n x₁ ≫ ·) hnp)
    have hv : v ≫ pullback.snd (x₁ ≫ qZ) (s k.left) = pullback.fst n x₁ ≫ p := pullback.lift_snd _ _ _
    let w : pullback (x₁ ≫ qZ) (s k.left) ⟶ Xj := pullback.map (x₁ ≫ qZ) (s k.left) (x₁ ≫ qZ) (s j) (𝟙 X) (E.map m) (𝟙 S) (by simp) (by simp [hs])
    have hw : IsPullback w (pullback.snd (x₁ ≫ qZ) (s k.left)) (pullback.snd (x₁ ≫ qZ) (s j)) (E.map m) := by
      refine IsPullback.of_right (h₁₂ := pullback.fst (x₁ ≫ qZ) (s j)) (h₂₂ := s j) (v₁₃ := x₁ ≫ qZ) ?_ (by simp [w]) (IsPullback.of_hasPullback _ _)
      have h₁ : w ≫ pullback.fst (x₁ ≫ qZ) (s j) = pullback.fst (x₁ ≫ qZ) (s k.left) := by simp [w]
      rw [h₁, hs]
      exact IsPullback.of_hasPullback _ _
    have h₁ : IsPullback (pullback.map (r ≫ n₁) x₁ n₁ x₁ r (𝟙 X) (𝟙 Z) (by simp) (by simp)) v u₂ w := by
      refine IsPullback.of_bot (v₂₁ := pullback.snd (x₁ ≫ qZ) (s k.left)) (v₂₂ := pullback.snd (x₁ ≫ qZ) (s j)) (h₃₁ := E.map m) ?_ ?_ hw
      · rw [hv, hu₂s]
        exact hTk
      · refine pullback.hom_ext ?_ ?_
        · simp [u₂, v, w, n]
        · refine (Category.assoc _ _ _).trans ((congrArg _ hu₂s).trans (hTk.w.trans ?_))
          refine Eq.trans ?_ (Category.assoc _ _ _).symm
          refine Eq.trans ?_ (congrArg (v ≫ ·) hw.w.symm)
          exact (congrArg (· ≫ E.map m) hv.symm).trans (Category.assoc _ _ _)
    let d : pullback (x₁ ≫ qZ) (s k.left) ⟶ pullback (pullback.snd (x₁ ≫ qZ) (s j)) (E.map k'.hom) :=
      pullback.lift w (pullback.snd (x₁ ≫ qZ) (s k.left) ≫ E.map γ.left) (by
        rw [hw.w]
        simp only [Category.assoc, hγ γ])
    have hd : d ≫ pullback.fst (pullback.snd (x₁ ≫ qZ) (s j)) (E.map k'.hom) = w := pullback.lift_fst _ _ _
    exact prop_of_isPullback_factor P (pullback.fst (pullback.snd (x₁ ≫ qZ) (s j)) (E.map k'.hom)) hP d (hd.symm ▸ h₁)
  refine ⟨k.left, N, n, p, hnp, e, MorphismProperty.of_isPullback hlam hlam₁f, MorphismProperty.of_isPullback hlam hlam₁p, ?_, hvk _ kb γb hkb,
    hvk _ kc γc hkc, ?_, ?_⟩
  · -- the inverse image of `U` lies over `X`
    let u : pullback n x₁ ⟶ pullback n U.ι := pullback.map n x₁ n U.ι (𝟙 N) x (𝟙 Z) (by simp) (by simp [x₁])
    let w : pullback n U.ι ⟶ W₁ := pullback.map (r ≫ n₁) U.ι n₁ U.ι r (𝟙 _) (𝟙 Z) (by simp) (by simp)
    have h₁ : IsPullback (pullback.map (r ≫ n₁) x₁ n₁ x₁ r (𝟙 X) (𝟙 Z) (by simp) (by simp)) u u₁ w := by
      refine IsPullback.of_bot (v₂₁ := pullback.fst (r ≫ n₁) U.ι ≫ p) (v₂₂ := pW) (h₃₁ := E.map m) ?_ ?_ hWk
      · have h₁ : u ≫ pullback.fst (r ≫ n₁) U.ι ≫ p = pullback.fst (r ≫ n₁) x₁ ≫ p := by
          rw [← Category.assoc]
          congr 1
          simp [u, n]
        rw [h₁, hpWT]
        exact hTk
      · refine pullback.hom_ext ?_ ?_ <;> simp [u, u₁, w, n]
    let d : pullback n U.ι ⟶ pullback pW (E.map ka.hom) := pullback.lift w (pullback.fst (r ≫ n₁) U.ι ≫ p ≫ E.map γa.left) (by
      rw [hWk.w]
      simp only [Category.assoc, hγ γa]
      rfl)
    have hd : d ≫ pullback.fst pW (E.map ka.hom) = w := pullback.lift_fst _ _ _
    exact prop_of_isPullback_factor (MorphismProperty.isomorphisms _) (pullback.fst pW (E.map ka.hom)) hka d (hd.symm ▸ h₁)
  · rw [← Category.assoc, he₁]
  · refine IsPullback.of_right (h₁₂ := r) (h₂₂ := E.map m) (v₁₃ := p₁) ?_ he₂ hN
    rw [he₁, c.w]
    exact hN₁

end SGA.SGA1.ExposeXIII
