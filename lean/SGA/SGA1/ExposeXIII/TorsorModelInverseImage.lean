/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TorsorMonodromy

/-!
# SGA 1, Exposé XIII, 1.14: the covering of an inverse image of a torsor

Let `C` be a finite group and `m : X' ⟶ X` a morphism. A torsor `P` under the constant group `C` on `X` is represented by a covering `E`
of `X`, with an action of `C` (`TorsorModel`). Let `P'` be the inverse image of `P` on `X'`, represented by `E'`.

* `isIso_of_comp_rho_eq`: a map between coverings with an action of `C` is an isomorphism, if `C` acts simply transitively on the
  geometric fibres.
* `exists_isPullback_of_isEquivariant`: `E'` is the inverse image of `E`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite PreGaloisCategory IsLocalRing
open AlgebraicGeometry.Scheme (ConstantGroup SectionMap locConstGroup locConstConstantGroup isSheaf_locConstGroup)
open AlgebraicGeometry.Scheme.ConstantGroup (IsTorsorAction)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Iso

variable {T : Scheme.{u}} {C : Type u} [Group C] {A E : T.Etale} {r : C → (A ⟶ A)} {ρ : C → (E ⟶ E)}

/-- Let `A` and `E` be étale schemes with actions of `C`. Suppose that `C` acts transitively on the geometric fibres of `A`, and that `E`
is a torsor. A map `A ⟶ E` which is compatible with the actions is an isomorphism, if `A` is surjective over the base. -/
theorem isIso_of_comp_rho_eq (hA : Surjective A.hom)
    (htr : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (x y : Spec (.of Ω) ⟶ A.left), x ≫ A.hom = y ≫ A.hom → ∃ c, x ≫ (r c).left = y)
    (hρ : IsTorsorAction E ρ) (d : A ⟶ E) (hd : ∀ c, r c ≫ d = d ≫ ρ c) : IsIso d.left := by
  have hAe : Etale A.hom := A.prop
  have hEe : Etale E.hom := E.prop
  have hw : d.left ≫ E.hom = A.hom := MorphismProperty.Over.w d
  have hde : Etale d.left := by
    have h₁ : Etale (d.left ≫ E.hom) := by rw [hw]; exact hAe
    exact Etale.of_comp d.left E.hom
  have hdl (c : C) : (r c).left ≫ d.left = d.left ≫ (ρ c).left := congrArg (fun z : A ⟶ E ↦ z.left) (hd c)
  -- injective on geometric points
  have hinj (Ω : Type u) [Field Ω] [IsSepClosed Ω] (x y : Spec (.of Ω) ⟶ A.left) (h : x ≫ d.left = y ≫ d.left) : x = y := by
    have h₁ : x ≫ A.hom = y ≫ A.hom := by rw [← hw, reassoc_of% h]
    obtain ⟨c, hc⟩ := htr Ω x y h₁
    have h₂ : (x ≫ d.left) ≫ (ρ c).left = x ≫ d.left := by
      rw [Category.assoc, ← hdl, reassoc_of% hc, h]
    have h₃ : c = 1 := eq_one_of_comp_rho_eq hρ (x ≫ d.left) h₂
    subst h₃
    -- the point `y` is the image of `x` by `r 1`
    obtain ⟨c', hc'⟩ := htr Ω y x h₁.symm
    have h₄ : (y ≫ d.left) ≫ (ρ c').left = y ≫ d.left := by
      rw [Category.assoc, ← hdl, reassoc_of% hc', h]
    have h₅ : c' = 1 := eq_one_of_comp_rho_eq hρ (y ≫ d.left) h₄
    subst h₅
    obtain ⟨c'', hc''⟩ := htr Ω x x rfl
    have h₆ : (x ≫ d.left) ≫ (ρ c'').left = x ≫ d.left := by
      rw [Category.assoc, ← hdl, reassoc_of% hc'']
    have h₇ : c'' = 1 := eq_one_of_comp_rho_eq hρ (x ≫ d.left) h₆
    subst h₇
    exact hc''.symm.trans hc
  have hui : UniversallyInjective d.left := by
    rw [UniversallyInjective.iff_diagonal]
    refine ⟨fun z ↦ ?_⟩
    let ζ := ExposeV.geometricPointAt (pullback d.left d.left) z
    have hζ : ζ (closedPoint _) = z := (Scheme.Hom.comp_apply _ _ _).trans (Scheme.fromSpecResidueField_apply z _)
    have h₁ : ζ ≫ pullback.fst d.left d.left = ζ ≫ pullback.snd d.left d.left :=
      hinj _ _ _ (by rw [Category.assoc, Category.assoc, pullback.condition])
    have h₂ : (ζ ≫ pullback.fst d.left d.left) ≫ pullback.diagonal d.left = ζ := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id]
      · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id, h₁]
    exact ⟨(ζ ≫ pullback.fst d.left d.left) (closedPoint _),
      (Scheme.Hom.comp_apply _ _ _).symm.trans (congr($h₂ (closedPoint _)).trans hζ)⟩
  have hs : Surjective d.left := by
    refine ⟨fun e ↦ ?_⟩
    let ε := ExposeV.geometricPointAt E.left e
    have hε : ε (closedPoint _) = e := (Scheme.Hom.comp_apply _ _ _).trans (Scheme.fromSpecResidueField_apply e _)
    obtain ⟨a₀, ha₀⟩ := hA.surj ((ε ≫ E.hom) (closedPoint _))
    obtain ⟨a, ha, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed A.hom (ε ≫ E.hom) a₀ (ha₀.trans
      (congrArg (ε ≫ E.hom) (Subsingleton.elim (α := ↥(Spec (.of _))) _ _)))
    obtain ⟨c, hc⟩ := exists_comp_rho_eq hρ (a ≫ d.left) ε (by rw [Category.assoc, hw, ha])
    refine ⟨(a ≫ (r c).left) (closedPoint _), ?_⟩
    rw [← Scheme.Hom.comp_apply, Category.assoc, hdl, ← Category.assoc, hc, hε]
  exact ExposeIX.isIso_of_etale_of_universallyInjective_of_surjective d.left

end Iso

section InverseImage

variable {X X' : Scheme.{u}} {C : Type u} [Group C] {m : X' ⟶ X} {P : Torsor X.smallEtaleTopology (locConstGroup X C)}
  {P' : Torsor X'.smallEtaleTopology (locConstGroup X' C)} (M : TorsorModel P) (M' : TorsorModel P') {Θ : SectionMap m P.obj P'.obj}

/-- Let `P'` be the inverse image of the torsor `P` by `m : X' ⟶ X`. The covering of `P'` is the inverse image of the covering of `P`. -/
theorem exists_isPullback_of_isEquivariant (hΘ : (lcMap C m).IsEquivariant Θ) :
    ∃ d : M'.E.left ⟶ M.E.left, IsPullback d M'.E.hom M.E.hom m := by
  let A : X'.Etale := (Scheme.Etale.pullback m).obj M.E
  let x : P'.obj.obj (op A) := Θ.app (W := M.E) (V := A) (pullback.fst M.E.hom m) pullback.condition (M.ε M.E (𝟙 _))
  let δ : A ⟶ M'.E := (M'.ε A).symm x
  have hδ : M'.ε A δ = x := (M'.ε A).apply_symm_apply x
  let r (c : C) : A ⟶ A := (Scheme.Etale.pullback m).map (M.ρ c)
  have hr (c : C) : (r c).left ≫ pullback.fst M.E.hom m = pullback.fst M.E.hom m ≫ (M.ρ c).left := pullback.lift_fst _ _ _
  have hr' (c : C) : (r c).left ≫ pullback.snd M.E.hom m = pullback.snd M.E.hom m := MorphismProperty.Over.w (r c)
  have hcomp (c : C) : r c ≫ δ = δ ≫ M'.ρ c := by
    apply (M'.ε A).injective
    have h₀ : (pullback.fst M.E.hom m ≫ (M.ρ c).left) ≫ M.E.hom = A.hom ≫ m := by
      rw [Category.assoc, MorphismProperty.Over.w (M.ρ c)]
      exact pullback.condition
    calc M'.ε A (r c ≫ δ) = P'.obj.map (r c).op (M'.ε A δ) := (M'.map_ε (r c) δ).symm
      _ = P'.obj.map (r c).op x := by rw [hδ]
      _ = Θ.app (W := M.E) (V := A) (pullback.fst M.E.hom m ≫ (M.ρ c).left) h₀ (M.ε M.E (𝟙 _)) :=
        Θ.map_app _ _ (r c) _ h₀ (hr c) _
      _ = Θ.app (W := M.E) (V := A) (pullback.fst M.E.hom m) pullback.condition (P.obj.map (M.ρ c).op (M.ε M.E (𝟙 _))) :=
        (Θ.app_map _ _ (M.ρ c) _ h₀ rfl _).symm
      _ = Θ.app (W := M.E) (V := A) (pullback.fst M.E.hom m) pullback.condition (M.ε M.E (𝟙 _ ≫ M.ρ c)) := by
        rw [M.map_ε, Category.comp_id, Category.id_comp]
      _ = (locConstConstantGroup X' C).γ A c • x := by
        rw [M.ε_rho]
        exact hΘ _ _ _ _
      _ = M'.ε A (δ ≫ M'.ρ c) := by rw [M'.ε_rho, hδ]
  have hsurj : Surjective M.E.hom := M.isTorsorAction.surjective
  have hAs : Surjective A.hom := inferInstanceAs (Surjective (pullback.snd M.E.hom m))
  have hiso : IsIso δ.left := by
    refine isIso_of_comp_rho_eq (r := r) hAs (fun Ω _ _ a b hab ↦ ?_) M'.isTorsorAction δ hcomp
    have hab' : a ≫ pullback.snd M.E.hom m = b ≫ pullback.snd M.E.hom m := hab
    obtain ⟨c, hc⟩ := exists_comp_rho_eq M.isTorsorAction (a ≫ pullback.fst M.E.hom m) (b ≫ pullback.fst M.E.hom m) (by
      rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hab'])
    refine ⟨c, pullback.hom_ext ?_ ?_⟩
    · rw [Category.assoc, hr, ← Category.assoc, hc]
    · rw [Category.assoc, hr', hab']
  have hδw : δ.left ≫ M'.E.hom = pullback.snd M.E.hom m := MorphismProperty.Over.w δ
  refine ⟨inv δ.left ≫ pullback.fst M.E.hom m, IsPullback.of_iso (IsPullback.of_hasPullback M.E.hom m) (asIso δ.left) (Iso.refl _) (Iso.refl _)
    (Iso.refl _) ?_ ?_ ?_ ?_⟩
  · simp
  · simpa using hδw.symm
  · simp
  · simp

end InverseImage

end SGA.SGA1.ExposeXIII
