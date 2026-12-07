/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.EtaleDepthGroups
import SGA.SGA1.ExposeXIII.ProperComposition

/-!
# SGA 2, XIV.1.3: étale depth of sheaves of groups along a smaller closed set

Let `U ≤ V` be open subsets of `X`, with complements `Y ⊇ Z`, and `F` an étale sheaf of groups on `X`.

* `HasEtaleDepthGroup.of_le_opens` (XIV.1.3, groups): if `F` has étale `Y`-depth `≥ n`, it has étale `Z`-depth `≥ n`.

Proof for `n = 3`. Let `R` be a torsor on `V`. Its restriction to `U` is trivial locally on `X`. Sections of `R` extend
from `U` to `V`, because `F` has depth `≥ 2`. So `R` is trivial locally on `X`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
open SGA.SGA1.ExposeXIII (restrictGroup isSheaf_restrictGroup restrictGroupTwice)

namespace SGA.SGA2.ExposeXIV

-- As in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

section Torsors

variable {T : Scheme.{u}} {U V : T.Opens}

/-- For `N` étale over `T`, the map from the part of `N` over `U` to the part of `N` over `V`, as schemes étale over
`V`. -/
def openPartToOpenPart (hUV : U ≤ V) (N : T.Etale) :
    (Etale.map (T.homOfLE hUV)).obj ((Etale.pullback U.ι).obj N) ⟶ (Etale.pullback V.ι).obj N :=
  MorphismProperty.Over.homMk
    (pullback.lift (pullback.fst N.hom U.ι) (pullback.snd N.hom U.ι ≫ T.homOfLE hUV)
      ((pullback.condition).trans ((congrArg (pullback.snd N.hom U.ι ≫ ·) (T.homOfLE_ι hUV).symm).trans
        (Category.assoc _ _ _).symm)))
    (pullback.lift_snd _ _ _)

theorem openPartToOpenPart_left_fst (hUV : U ≤ V) (N : T.Etale) :
    (openPartToOpenPart hUV N).left ≫ pullback.fst N.hom V.ι = pullback.fst N.hom U.ι :=
  pullback.lift_fst _ _ _

/-- The image of this map is the part over `U`. -/
theorem isOpenPart_openPartToOpenPart (hUV : U ≤ V) (N : T.Etale) :
    IsOpenPart (V.ι ⁻¹ᵁ U) (openPartToOpenPart hUV N) where
  isOpenImmersion := by
    have h := openPartToOpenPart_left_fst hUV N
    have : IsOpenImmersion ((openPartToOpenPart hUV N).left ≫ pullback.fst N.hom V.ι) := by
      rw [h]
      infer_instance
    exact IsOpenImmersion.of_comp _ (pullback.fst N.hom V.ι)
  range_eq := by
    have h := openPartToOpenPart_left_fst hUV N
    ext z
    have hc : pullback.snd N.hom V.ι ≫ V.ι = pullback.fst N.hom V.ι ≫ N.hom := pullback.condition.symm
    have hz : V.ι (pullback.snd N.hom V.ι z) = N.hom (pullback.fst N.hom V.ι z) :=
      (Scheme.Hom.comp_apply _ _ _).symm.trans (congr($hc z).trans (Scheme.Hom.comp_apply _ _ _))
    have hU : Set.range (pullback.fst N.hom U.ι) = N.hom ⁻¹' (U : Set T) := by
      rw [IsOpenImmersion.range_pullbackFst, Scheme.Opens.opensRange_ι]
      rfl
    change _ ↔ V.ι (pullback.snd N.hom V.ι z) ∈ U
    rw [hz]
    constructor
    · rintro ⟨w, rfl⟩
      have h₁ : pullback.fst N.hom V.ι ((openPartToOpenPart hUV N).left w) = pullback.fst N.hom U.ι w :=
        (Scheme.Hom.comp_apply _ _ _).symm.trans congr($h w)
      rw [h₁]
      have h₂ : pullback.fst N.hom U.ι w ∈ Set.range (pullback.fst N.hom U.ι) := ⟨w, rfl⟩
      rw [hU] at h₂
      exact h₂
    · intro hw
      have h₂ : pullback.fst N.hom V.ι z ∈ Set.range (pullback.fst N.hom U.ι) := by
        rw [hU]
        exact hw
      obtain ⟨w, hw⟩ := h₂
      refine ⟨w, (pullback.fst N.hom V.ι).isOpenEmbedding.injective ?_⟩
      exact ((Scheme.Hom.comp_apply _ _ _).symm.trans congr($h w)).trans hw

/-- Let `G` have depth `≥ 2` along the complement of `U`. If all torsors on `U` are trivial locally on `T`, then all torsors on a
larger open set `V` are trivial locally on `T`. -/
theorem isLocallyTrivialAlong_of_le (hUV : U ≤ V) {G : T.Etaleᵒᵖ ⥤ GrpCat.{u}}
    {hG : Presieve.IsSheaf T.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat)}
    (hd : HasEtaleDepth U (PresheafOfGroups.toSheaf G hG) 2)
    (htriv : ∀ R : Torsor U.toScheme.smallEtaleTopology (restrictGroup G U.ι),
      R.IsLocallyTrivialAlong T.smallEtaleTopology (Etale.pullback U.ι))
    (R : Torsor V.toScheme.smallEtaleTopology (restrictGroup G V.ι)) :
    R.IsLocallyTrivialAlong T.smallEtaleTopology (Etale.pullback V.ι) := by
  let π := T.homOfLE hUV
  -- the restriction of `R` to `U`
  let R' : Torsor U.toScheme.smallEtaleTopology (restrictGroup G U.ι) :=
    R.pushforward (Etale.map π) (restrictGroupTwice G (T.homOfLE_ι hUV))
      fun M ↦ (R.restrict U.toScheme.smallEtaleTopology (Etale.map π)).nonemptySieve_mem M
  have hdV : HasEtaleDepth (V.ι ⁻¹ᵁ U) (PresheafOfGroups.toSheaf (restrictGroup G V.ι)
    (isSheaf_restrictGroup hG V.ι)) 2 := hd.etaleRestrict V.ι
  intro W
  refine T.smallEtaleTopology.superset_covering (fun N a hx ↦ ?_) (htriv R' W)
  obtain ⟨x⟩ := hx
  obtain ⟨y, -⟩ := (((hasEtaleDepth_torsor hdV R) _ (isOpenPart_openPartToOpenPart hUV N)).2 le_rfl).2 x
  exact ⟨y⟩

end Torsors

variable {X : Scheme.{u}} {U V : X.Opens}

/-- **XIV.1.3**, sheaves of groups: if `F` has étale `Y`-depth `≥ n`, it has étale `Z`-depth `≥ n` for every closed subset `Z` of `Y`;
here `V ⊇ U` are the complements of `Z ⊆ Y`. -/
theorem HasEtaleDepthGroup.of_le_opens (hUV : U ≤ V) {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
    {hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ CategoryTheory.forget GrpCat)} {n : ℕ}
    (h : HasEtaleDepthGroup U F hF n) : HasEtaleDepthGroup V F hF n := by
  rw [hasEtaleDepthGroup_iff_locallyTrivial] at h ⊢
  refine ⟨h.1.of_le hUV, fun hn W ↦ ?_⟩
  intro _ R
  have hd : HasEtaleDepth (W.hom ⁻¹ᵁ U) (PresheafOfGroups.toSheaf (restrictGroup F W.hom)
    (isSheaf_restrictGroup hF W.hom)) 2 := (h.1.mono U _ (by lia)).etaleRestrict W.hom
  have hle : W.hom ⁻¹ᵁ U ≤ W.hom ⁻¹ᵁ V := fun _ hz ↦ hUV hz
  exact isLocallyTrivialAlong_of_le hle hd (h.2 hn W) R

end SGA.SGA2.ExposeXIV
