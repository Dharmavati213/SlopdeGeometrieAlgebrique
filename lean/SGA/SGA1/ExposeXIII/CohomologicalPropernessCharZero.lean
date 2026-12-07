/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.FiniteEtaleSpecializesField
import SGA.SGA1.ExposeXIII.IndFiniteGroupProper

/-!
# SGA 1, Exposé XIII, 3.2 2) in characteristic `0`

Let `k` be a field of characteristic `0`, and `X` any quasi-compact and quasi-separated scheme over `k`.

* `isCohomologicallyProperLEZero_of_etale_field`: XIII 3.2 1), over a scheme which is étale over a field (of any characteristic).
* `isCohomologicallyProperLEOneGroup_of_field_charZero`: XIII 3.2 2) in characteristic `0`. Every ind-finite sheaf of groups on `X` is cohomologically proper in dimension `≤ 1`.
  Resolution of singularities is not used.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (IsIndFiniteGroup)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section DimensionZero

variable {k : Type u} [Field k] {Y Y' X X' : Scheme.{u}} (e : Y ⟶ Spec (.of k)) [Etale e]

include e in
/-- Over a scheme étale over a field, the maps between strict localizations are flat, with connected geometric fibres. -/
lemma flat_geometricallyConnected_strictLocalizationMap_of_etale (g : Y' ⟶ Y) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ Y') :
    Flat (g.strictLocalizationMap y) ∧ GeometricallyConnected (g.strictLocalizationMap y) := by
  obtain ⟨h₁, -, h₃⟩ := flat_quasiCompact_geometricallyConnected_strictLocalizationMap (g ≫ e) y
  let i : Spec (y ≫ g).strictLocalization ⟶ Spec (y ≫ g ≫ e).strictLocalization :=
    e.strictLocalizationMap (y ≫ g) ≫ (Scheme.Hom.strictLocalizationIsoOfEq (Category.assoc y g e)).hom
  have hi : IsIso i := inferInstance
  have h : (g ≫ e).strictLocalizationMap y = g.strictLocalizationMap y ≫ i := Scheme.Hom.strictLocalizationMap_comp e g y
  rw [h] at h₁ h₃
  exact ⟨(MorphismProperty.cancel_right_of_respectsIso (P := @Flat) _ i).1 h₁, (MorphismProperty.cancel_right_of_respectsIso (P := @GeometricallyConnected) _ i).1 h₃⟩

include e in
/-- **XIII 3.2 1)** over a scheme `Y` étale over a field: for `f : X ⟶ Y` quasi-compact and quasi-separated, every sheaf of sets is cohomologically proper in dimension `≤ 0`. -/
theorem isCohomologicallyProperLEZero_of_etale_field {S : Scheme.{u}} (s : Y ⟶ S) (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    (F : Sheaf X.smallEtaleTopology (Type u)) : IsCohomologicallyProperLEZero s f F := by
  intro S' Y₁ X₁ t s' g h f' _ hX
  refine Scheme.isIso_etaleBaseChangeMap_of_forall_bijective_of_quasiSeparated F hX fun Ω _ _ y ↦ ?_
  obtain ⟨h₁, h₂⟩ := flat_geometricallyConnected_strictLocalizationMap_of_etale e g y
  exact Scheme.bijective_etaleSquareRestrict_of_flat_of_geometricallyConnected y hX F

end DimensionZero

section DimensionOne

variable {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} {V : Scheme.{u}} (j : V ⟶ Spec (.of k)) [IsOpenImmersion j] [QuasiCompact j]

include j in
/-- The surjectivity of `a₁` for a sheaf of groups that embeds in the direct image, by an integral morphism, of a constant sheaf of finite groups. -/
theorem isSurjectiveBaseChangeR1_of_embedding_of_charZero {S : Scheme.{u}} (s : V ⟶ S) (f : X ⟶ V) [QuasiCompact f] [QuasiSeparated f]
    {E : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (hE : Presieve.IsSheaf X.smallEtaleTopology (E ⋙ forget GrpCat)) (h : EmbedsInConstant E) : IsSurjectiveBaseChangeR1 s f hE := by
  obtain ⟨Z, p, _, K, hK, C, _, _, φ, ⟨γ⟩, hφ⟩ := h
  have hpf : FiniteEtaleSpecializes (p ≫ f) := by
    have h₁ : FiniteEtaleSpecializes ((p ≫ f) ≫ j) := finiteEtaleSpecializes_of_field ((p ≫ f) ≫ j)
    exact finiteEtaleSpecializes_of_comp_mono h₁
  have h₁ : IsSurjectiveBaseChangeR1 s (p ≫ f) hK := isSurjectiveBaseChangeR1_of_constantGroup _ hpf γ
  refine isSurjectiveBaseChangeR1_of_injective hE (φ := φ) hφ (isSurjectiveBaseChangeR1_pushforward_of_isIntegralHom h₁) ?_
  intro Y₁ X₁ e _ e' _ f₁ hsq Q A π _
  have : QuasiCompact f₁ := MorphismProperty.of_isPullback hsq inferInstance
  have : QuasiSeparated f₁ := MorphismProperty.of_isPullback hsq inferInstance
  exact isCohomologicallyProperLEZero_of_etale_field (e ≫ j) (e ≫ s) f₁ A

/-- **XIII 3.2 2) in characteristic `0`**: let `k` be a field of characteristic `0`, and `f : X ⟶ Spec k` a quasi-compact and quasi-separated morphism. Every ind-finite sheaf of groups
on `X` is cohomologically proper in dimension `≤ 1`.

In SGA the characteristic is `p ≥ 0`, and the sheaf is a sheaf of ind-`p'`-groups; in characteristic `0` these are the ind-finite groups. SGA supposes that schemes of finite type over an
algebraic closure of `k` can be strongly desingularized; this is not needed here. (Ind-finite means here that finitely many sections generate locally a finite group; see
`isCohomologicallyProperLEOneGroup_of_isProper`.) -/
theorem isCohomologicallyProperLEOneGroup_of_field_charZero (f : X ⟶ Spec (.of k)) [QuasiCompact f] [QuasiSeparated f] {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat)) (hfin : IsIndFiniteGroup F) :
    IsCohomologicallyProperLEOneGroup (𝟙 (Spec (.of k))) f hF := by
  refine isCohomologicallyProperLEOneGroup_iff_homSheaf.2 ⟨fun Y₁ X₁ e _ e' _ f₁ hsq P Q ↦ ?_, ?_⟩
  · have : QuasiCompact f₁ := MorphismProperty.of_isPullback hsq inferInstance
    have : QuasiSeparated f₁ := MorphismProperty.of_isPullback hsq inferInstance
    exact isCohomologicallyProperLEZero_of_etale_field e (e ≫ 𝟙 _) f₁ _
  · refine isSurjectiveBaseChangeR1_of_forall_exists fun V XV j _ _ j' _ fV hsq U N hU hN a b c σ hσ ↦ ?_
    have hfq : QuasiCompact fV := MorphismProperty.of_isPullback hsq inferInstance
    have hfs : QuasiSeparated fV := MorphismProperty.of_isPullback hsq inferInstance
    have hj : QuasiCompact j := (HasAffineProperty.iff_of_isAffine (P := @QuasiCompact)).2 inferInstance
    have hXc : CompactSpace XV := QuasiCompact.compactSpace_of_compactSpace fV
    have hXs : QuasiSeparatedSpace XV := quasiSeparatedSpace_of_quasiSeparated fV
    obtain ⟨E, hE, φ, t, ht, htr, hemb⟩ := exists_embedded_approximation (isSheaf_restrictGroup hF j') (hfin.restrict j') U N hU hN a b c σ hσ
    exact ⟨E, hE, φ, t, ht, htr, isSurjectiveBaseChangeR1_of_embedding_of_charZero j (j ≫ 𝟙 _) fV hE hemb⟩

end DimensionOne

end SGA.SGA1.ExposeXIII
