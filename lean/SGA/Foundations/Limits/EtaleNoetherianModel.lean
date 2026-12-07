/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.Functoriality
import SGA.Foundations.Limits.PropertiesLimitEtale
import SGA.Foundations.Limits.SpreadingOutGluing
import StacksFrontier.AlgebraicGeometry.Limits.NoetherianApproximation.Absolute

/-!
# Noetherian models of étale schemes

* `exists_etaleNoetherianModel`: let `X` be quasi-compact and quasi-separated, and `a, b, c : N ⟶ U` three maps of
  quasi-compact, quasi-separated étale schemes over `X`. They are the inverse image of maps of étale schemes over a noetherian
  scheme `X₀`, by some morphism `X ⟶ X₀`.

## References

* [Stacks Project, Tag 01ZA](https://stacks.math.columbia.edu/tag/01ZA)
* [EGA, IV₃ 8.8.2, IV₄ 17.7.8][ega]
-/

universe u

open CategoryTheory Limits Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme

section Model

variable {I : Type u} [Category.{u} I] {E : I ⥤ Scheme.{u}} {c : Cone E} [IsCofiltered I]
  [∀ {i j} (f : i ⟶ j), IsAffineHom (E.map f)] [∀ i, CompactSpace (E.obj i)] [∀ i, QuasiSeparatedSpace (E.obj i)]
  (hc : IsLimit c)

include hc

/-- An étale scheme of finite presentation over a limit has an étale model. -/
theorem exists_etale_limitModel {X : Scheme.{u}} (q : X ⟶ c.pt) [Etale q] [QuasiCompact q] [QuasiSeparated q] :
    ∃ (j : I) (M : LimitModel c q j), Etale M.hom := by
  obtain ⟨j, Xj, qj, e, _, _, _, h⟩ := exists_isPullback_of_isLimit_of_locallyOfFinitePresentation hc q
  obtain ⟨k, g, hk⟩ := limitDescends_etale E c hc qj e q h inferInstance
  let M : LimitModel c q j := { obj := Xj, hom := qj, proj := e, isPullback := h }
  exact ⟨k, M.lower g, hk⟩

omit [IsCofiltered I] [∀ {i j} (f : i ⟶ j), IsAffineHom (E.map f)] [∀ i, CompactSpace (E.obj i)]
  [∀ i, QuasiSeparatedSpace (E.obj i)] hc in
lemma LimitModel.etale_lower_hom {X : Scheme.{u}} {q : X ⟶ c.pt} {j : I} (M : LimitModel c q j) (h : Etale M.hom)
    {k : I} (g : k ⟶ j) : Etale (M.lower g).hom :=
  inferInstanceAs (Etale (Limits.pullback.snd M.hom (E.map g)))

/-- Maps between schemes with models over `E j` come from maps between the models over a smaller member of the diagram. -/
theorem exists_lower_hom {X Y : Scheme.{u}} {p : X ⟶ c.pt} {q : Y ⟶ c.pt} {j : I} (M : LimitModel c p j)
    (N : LimitModel c q j) (a₁ a₂ a₃ : Y ⟶ X) (h₁ : a₁ ≫ p = q) (h₂ : a₂ ≫ p = q) (h₃ : a₃ ≫ p = q) :
    ∃ (k : I) (g : k ⟶ j) (b₁ b₂ b₃ : (N.lower g).obj ⟶ (M.lower g).obj),
      (b₁ ≫ (M.lower g).hom = (N.lower g).hom ∧ (N.lower g).proj ≫ b₁ = a₁ ≫ (M.lower g).proj) ∧
      (b₂ ≫ (M.lower g).hom = (N.lower g).hom ∧ (N.lower g).proj ≫ b₂ = a₂ ≫ (M.lower g).proj) ∧
      (b₃ ≫ (M.lower g).hom = (N.lower g).hom ∧ (N.lower g).proj ≫ b₃ = a₃ ≫ (M.lower g).proj) := by
  -- the three maps, as one map to the product
  let P₂ := pullback M.hom M.hom
  let π₂ : P₂ ⟶ E.obj j := pullback.fst M.hom M.hom ≫ M.hom
  let P₃ := pullback π₂ M.hom
  let π₃ : P₃ ⟶ E.obj j := pullback.fst π₂ M.hom ≫ π₂
  have ha {a : Y ⟶ X} (h : a ≫ p = q) : (a ≫ M.proj) ≫ M.hom = q ≫ c.π.app j := by
    rw [Category.assoc, M.isPullback.w, reassoc_of% h]
  let e₂ : Y ⟶ P₂ := pullback.lift (a₁ ≫ M.proj) (a₂ ≫ M.proj) ((ha h₁).trans (ha h₂).symm)
  have he₂ : e₂ ≫ π₂ = q ≫ c.π.app j := by rw [pullback.lift_fst_assoc, ha h₁]
  let e₃ : Y ⟶ P₃ := pullback.lift e₂ (a₃ ≫ M.proj) (he₂.trans (ha h₃).symm)
  have he₃ : e₃ ≫ π₃ = q ≫ c.π.app j := by rw [pullback.lift_fst_assoc, he₂]
  obtain ⟨k, b, hb, hbe⟩ := exists_hom_of_isPullback hc π₃ N.isPullback e₃ he₃
  let b₀ : (N.lower k.hom).obj ⟶ P₃ := b
  have key {r : P₃ ⟶ M.obj} (hr : r ≫ M.hom = π₃) {a : Y ⟶ X} (ha : e₃ ≫ r = a ≫ M.proj) (hap : a ≫ p = q) :
      ∃ b' : (N.lower k.hom).obj ⟶ (M.lower k.hom).obj,
        b' ≫ (M.lower k.hom).hom = (N.lower k.hom).hom ∧ (N.lower k.hom).proj ≫ b' = a ≫ (M.lower k.hom).proj := by
    have hbr : (b₀ ≫ r) ≫ M.hom = (N.lower k.hom).hom ≫ E.map k.hom := by
      rw [Category.assoc, hr]
      exact hb
    refine ⟨pullback.lift (b₀ ≫ r) (N.lower k.hom).hom hbr, pullback.lift_snd _ _ _, ?_⟩
    refine pullback.hom_ext (f := M.hom) (g := E.map k.hom) ?_ ?_
    · have h₄ : (N.lower k.hom).proj ≫ b₀ = e₃ := hbe
      have h₅ : (M.lower k.hom).proj ≫ pullback.fst M.hom (E.map k.hom) = M.proj := M.lower_proj_fst k.hom
      refine (Category.assoc _ _ _).trans ((congrArg ((N.lower k.hom).proj ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r) h₄).trans (ha.trans ?_))
      exact ((Category.assoc _ _ _).trans (congrArg (a ≫ ·) h₅)).symm
    · have h₄ : (N.lower k.hom).proj ≫ (N.lower k.hom).hom = q ≫ c.π.app k.left := (N.lower k.hom).isPullback.w
      have h₅ : (M.lower k.hom).proj ≫ pullback.snd M.hom (E.map k.hom) = p ≫ c.π.app k.left :=
        (M.lower k.hom).isPullback.w
      refine (Category.assoc _ _ _).trans ((congrArg ((N.lower k.hom).proj ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      refine h₄.trans ((congrArg (· ≫ c.π.app k.left) hap).symm.trans ?_)
      exact (Category.assoc _ _ _).trans (((Category.assoc _ _ _).trans (congrArg (a ≫ ·) h₅)).symm)
  have hc₂ : pullback.snd M.hom M.hom ≫ M.hom = π₂ := pullback.condition.symm
  obtain ⟨b₁, hb₁, hb₁'⟩ := key (r := pullback.fst π₂ M.hom ≫ pullback.fst M.hom M.hom) (by rw [Category.assoc])
    (a := a₁) (by rw [pullback.lift_fst_assoc, pullback.lift_fst]) h₁
  obtain ⟨b₂, hb₂, hb₂'⟩ := key (r := pullback.fst π₂ M.hom ≫ pullback.snd M.hom M.hom) (by rw [Category.assoc, hc₂])
    (a := a₂) (by rw [pullback.lift_fst_assoc, pullback.lift_snd]) h₂
  obtain ⟨b₃, hb₃, hb₃'⟩ := key (r := pullback.snd π₂ M.hom) pullback.condition.symm
    (a := a₃) (pullback.lift_snd _ _ _) h₃
  exact ⟨k.left, k.hom, b₁, b₂, b₃, ⟨hb₁, hb₁'⟩, ⟨hb₂, hb₂'⟩, ⟨hb₃, hb₃'⟩⟩

end Model

set_option backward.isDefEq.respectTransparency false in
/-- Three maps between quasi-compact and quasi-separated étale schemes over a quasi-compact and quasi-separated scheme come
from maps between étale schemes over a noetherian scheme. -/
theorem exists_etaleNoetherianModel {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X] (U N : X.Etale)
    (hU : CompactSpace U.left) (hUs : QuasiSeparatedSpace U.left) (hN : CompactSpace N.left)
    (hNs : QuasiSeparatedSpace N.left) (a b c : N ⟶ U) :
    ∃ (X₀ : Scheme.{u}) (_ : IsNoetherian X₀) (π : X ⟶ X₀) (_ : QuasiCompact π) (U₀ N₀ : X₀.Etale)
      (_ : CompactSpace U₀.left) (a₀ b₀ c₀ : N₀ ⟶ U₀) (u : U ≅ (Etale.pullback π).obj U₀)
      (v : N ≅ (Etale.pullback π).obj N₀), a ≫ u.hom = v.hom ≫ (Etale.pullback π).map a₀ ∧
        b ≫ u.hom = v.hom ≫ (Etale.pullback π).map b₀ ∧ c ≫ u.hom = v.hom ≫ (Etale.pullback π).map c₀ := by
  obtain ⟨I, _, _, _, D, κ, hD, hft, hqc, hno, hDc, hDs, ⟨hκ⟩, rfl⟩ := exists_isLimit_finiteType_isNoetherian X
  let qU : U.left ⟶ κ.pt := U.hom
  let qN : N.left ⟶ κ.pt := N.hom
  have hqU : Etale qU := U.prop
  have hqN : Etale qN := N.prop
  obtain ⟨i, MU, hMU⟩ := exists_etale_limitModel hκ qU
  obtain ⟨j, MN, hMN⟩ := exists_etale_limitModel hκ qN
  obtain ⟨k, g₁, g₂, -⟩ := IsCofilteredOrEmpty.cone_objs i j
  obtain ⟨l, g, a₀, b₀, c₀, ⟨ha₀, ha₁⟩, ⟨hb₀, hb₁⟩, ⟨hc₀, hc₁⟩⟩ := exists_lower_hom hκ (MU.lower g₁) (MN.lower g₂)
    a.left b.left c.left (MorphismProperty.Over.w a) (MorphismProperty.Over.w b) (MorphismProperty.Over.w c)
  let MU' := (MU.lower g₁).lower g
  let MN' := (MN.lower g₂).lower g
  have hMU' : Etale MU'.hom := (MU.lower g₁).etale_lower_hom (MU.etale_lower_hom hMU g₁) g
  have hMN' : Etale MN'.hom := (MN.lower g₂).etale_lower_hom (MN.etale_lower_hom hMN g₂) g
  let π := κ.π.app l
  let U₀ : (D.obj l).Etale := Etale.mk MU'.hom
  let N₀ : (D.obj l).Etale := Etale.mk MN'.hom
  let u : U ≅ (Etale.pullback π).obj U₀ := MorphismProperty.Over.isoMk MU'.isPullback.isoPullback
    MU'.isPullback.isoPullback_hom_snd
  let v : N ≅ (Etale.pullback π).obj N₀ := MorphismProperty.Over.isoMk MN'.isPullback.isoPullback
    MN'.isPullback.isoPullback_hom_snd
  have hUc : CompactSpace U₀.left := QuasiCompact.compactSpace_of_compactSpace MU'.hom
  have hπ : QuasiCompact π := by
    have : IsAffineHom π := isAffineHom_π_app D κ hκ l
    infer_instance
  have key {x : N ⟶ U} {x₀ : MN'.obj ⟶ MU'.obj} (h₀ : x₀ ≫ MU'.hom = MN'.hom)
      (h₁ : MN'.proj ≫ x₀ = x.left ≫ MU'.proj) :
      x ≫ u.hom = v.hom ≫ (Etale.pullback π).map (MorphismProperty.Over.homMk x₀ h₀ : N₀ ⟶ U₀) := by
    refine MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_)
    · refine (Category.assoc _ _ _).trans ((congrArg (x.left ≫ ·) MU'.isPullback.isoPullback_hom_fst).trans ?_)
      refine h₁.symm.trans ?_
      refine Eq.trans ?_ ((congrArg (v.hom.left ≫ ·) (pullback.lift_fst _ _ _).symm).trans
        (Category.assoc _ _ _).symm)
      exact (congrArg (· ≫ x₀) MN'.isPullback.isoPullback_hom_fst.symm).trans (Category.assoc _ _ _)
    · exact (MorphismProperty.Over.w (x ≫ u.hom)).trans
        (MorphismProperty.Over.w (v.hom ≫ (Etale.pullback π).map (MorphismProperty.Over.homMk x₀ h₀ : N₀ ⟶ U₀))).symm
  exact ⟨D.obj l, hno l, π, hπ, U₀, N₀, hUc, MorphismProperty.Over.homMk a₀ ha₀, MorphismProperty.Over.homMk b₀ hb₀,
    MorphismProperty.Over.homMk c₀ hc₀, u, v, key ha₀ ha₁, key hb₀ hb₁, key hc₀ hc₁⟩

end AlgebraicGeometry.Scheme
