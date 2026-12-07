/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXIX.InvariantsBaseChange
import SGA.SGA3.ExposeXIX.ReductiveCentralizers

/-!
# SGA 3, Exposé XIX, 2.8 for a torus: the centralizer of a torus of a reductive group scheme is reductive

Let `G` be a reductive group over a scheme `S`, and `K` a subtorus of `G`.

* `rangeSections_baseChange_map`: the points of `G_{S'}` that come from the base change `C_{S'}` of a subgroup `C` are the points of `G` that
  come from `C`.
* `IsReductive.exists_centralizer`: XIX 2.8, for a torus. The centralizer of `K` is a closed subgroup scheme `C` of `G`, and `C` is reductive.

The proof is SGA's (2.2 and 1.6). The centralizer is a smooth closed subgroup scheme (XI 5.3, `exists_centralizerScheme`). Its geometric fibre at
`q : Spec Ω ⟶ S` is the centralizer of the torus `K_Ω` in `G_Ω`, which is reductive by 1.6.2 (i) (`IsReductiveGroup.isReductiveGroup_centralizer`).
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeXI SGA.SGA3.ExposeXII

namespace SGA.SGA3.ExposeXIX

section BaseChange

variable {S S' : Scheme.{u}} (q : S' ⟶ S) {G C : Grp (Over S)} (c : C ⟶ G)

/-- The points of `G_{S'}` that come from `C_{S'}` are the points of `G` that come from `C`. -/
lemma rangeSections_baseChange_map {X : Over S'} {T₀ : Over S} (d : (Over.map q).obj X ⟶ T₀) :
    rangeSections ((GroupScheme.baseChange q).map c) X = pushSubgroup q d (rangeSections c T₀) :=
  SubgroupSections.ext_mem fun Z t x ↦ by
    rw [mem_pushSubgroup, mem_rangeSections, mem_rangeSections]
    exact exists_comp_baseChange_iff q c x

end BaseChange

section Reductive

variable {S : Scheme.{u}} {G : Grp (Over S)}

/-- The geometric fibres of a centralizer: let `G` be smooth and affine over `S`, `K` a subtorus of `G`, and `c : C ⟶ G` a subgroup whose
points are the points of `G` that centralize `K`. Over `q : Spec Ω ⟶ S`, the points of `C_Ω` are the points of `G_Ω` that centralize the
torus `K_Ω`. -/
lemma exists_torus_rangeSections_baseChange [IsAffineHom G.X.hom] [Smooth G.X.hom] {K : SubgroupSections G (Over.mk (𝟙 S))}
    (hK : IsTorusSubgroup K) {C : Grp (Over S)} (c : C ⟶ G) (hc : rangeSections c (Over.mk (𝟙 S)) = centralizerSections K)
    {S' : Scheme.{u}} (q : S' ⟶ S) :
    ∃ L : SubgroupSections ((GroupScheme.baseChange q).obj G) (Over.mk (𝟙 S')), IsTorusSubgroup L ∧
      rangeSections ((GroupScheme.baseChange q).map c) (Over.mk (𝟙 S')) = centralizerSections L := by
  let d : (Over.map q).obj (Over.mk (𝟙 S')) ⟶ Over.mk (𝟙 S) := Over.homMk q (by simp)
  have hL : pullSubgroup q (pushSubgroup q d K) = K.res d := pullSubgroup_pushSubgroup q d K
  refine ⟨pushSubgroup q d K, (isTorusSubgroup_pullSubgroup_iff q).mp (hL ▸ hK.res d), pullSubgroup_injective q ?_⟩
  rw [pullSubgroup_centralizerSections, hL, rangeSections_baseChange_map q c d, pullSubgroup_pushSubgroup, hc, res_centralizerSections]

/-- XIX 2.8, for a torus: let `G` be a reductive group over `S` and `K` a subtorus of `G`. The centralizer of `K` is a closed subgroup scheme
`c : C ⟶ G` (its points are the points of `G` that centralize `K`), and `C` is reductive. (SGA also says that the centralizer of a maximal torus
is the torus itself; that part is not proved here.) -/
theorem IsReductive.exists_centralizer (hG : IsReductive G) {K : SubgroupSections G (Over.mk (𝟙 S))} (hK : IsTorusSubgroup K) :
    ∃ (C : Grp (Over S)) (c : C ⟶ G), IsClosedImmersion c.hom.hom.left ∧ rangeSections c (Over.mk (𝟙 S)) = centralizerSections K ∧
      IsReductive C := by
  have := hG.isAffineHom
  have := hG.smooth
  obtain ⟨C, c, hc, hs, e⟩ := exists_centralizerScheme hK.1
  let C' : Grp (Over S) := C
  let c₁ : C' ⟶ G := c ≫ (GroupScheme.baseChangeId G).hom
  have e₁ : rangeSections c₁ (Over.mk (𝟙 S)) = centralizerSections K := (image_eq_rangeSections c).symm.trans e
  have hc₁ : IsClosedImmersion c₁.hom.hom.left := by
    have : IsIso (GroupScheme.baseChangeId G).hom.hom.hom.left :=
      inferInstanceAs (IsIso ((Over.forget _).map ((Grp.forget _).mapIso (GroupScheme.baseChangeId G)).hom))
    have hc' : IsClosedImmersion c.hom.hom.left := hc
    exact inferInstanceAs (IsClosedImmersion (c.hom.hom.left ≫ (GroupScheme.baseChangeId G).hom.hom.hom.left))
  have hs' : Smooth C'.X.hom := hs
  have ha : IsAffineHom C'.X.hom := by
    rw [← Over.w c₁.hom.hom]
    infer_instance
  refine ⟨C', c₁, hc₁, e₁, ha, hs', fun Ω _ _ q ↦ ?_⟩
  -- the geometric fibre at `q`
  have hGq := hG.geometricFibre Ω q
  have := hGq.connectedSpace
  have : IsClosedImmersion ((GroupScheme.baseChange q).map c₁).hom.hom.left :=
    MorphismProperty.of_isPullback (isPullback_pullback_map_left q c₁.hom.hom) inferInstance
  obtain ⟨L, hL, eL⟩ := exists_torus_rangeSections_baseChange hK c₁ e₁ q
  exact hGq.isReductiveGroup_centralizer hL ((GroupScheme.baseChange q).map c₁) eL

end Reductive

end SGA.SGA3.ExposeXIX
