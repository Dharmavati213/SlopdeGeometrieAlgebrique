/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.ConstantSheafDepth
import SGA.SGA2.ExposeX.PureDescent
import StacksFrontier.RingTheory.Depth.FlatLocalHom
import StacksFrontier.RingTheory.Depth.Dimension
import StacksFrontier.RingTheory.LocalCompleteIntersection.FlatDescent
import StacksFrontier.RingTheory.LocalCompleteIntersection.FlatAscent

/-!
# SGA 2, XIV.1: depth of local rings and étale depth

Let `X` be a locally noetherian scheme and `U` an open subset with complement `Y`.

* `hasEtaleDepth_two_constantSheaf_of_two_le_depth` (XIV.1.12, `n = 2`): if the local rings at the points of `Y` have
  depth `≥ 2`, constant sheaves have étale `Y`-depth `≥ 2`.
* `hasEtaleDepth_one_constantSheaf_of_one_le_depth` (XIV.1.12, `n = 1`).
* `hasEtaleDepthGroup_three_of_isCompleteIntersectionRing_stalk`, `hasHomotopicalDepthThree_of_isCompleteIntersectionRing`
  (XIV.1.11, homotopical purity, complete intersections).
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme IsLocalRing
open SGA.SGA1.ExposeXIII

namespace SGA.SGA2.ExposeXIV

variable {X : Scheme.{u}} {U : X.Opens} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X)

omit [IsSepClosed Ω] in
/-- The depth of a local ring is at most the depth of its strict localization. (They are equal.) -/
theorem depth_stalk_le_depth_strictLocalization [IsNoetherianRing (X.presheaf.stalk ξ.imagePoint)] :
    Module.depth (X.presheaf.stalk ξ.imagePoint) (maximalIdeal (X.presheaf.stalk ξ.imagePoint))
        (X.presheaf.stalk ξ.imagePoint) ≤
      Module.depth ξ.strictLocalization (maximalIdeal ξ.strictLocalization) ξ.strictLocalization := by
  have hN : IsNoetherianRing ξ.strictLocalization := isNoetherianRing_strictLocalization ξ
  rw [Module.depth_self_eq_depth_self_add_depth_quotient_map_maximalIdeal
    (X.presheaf.stalk ξ.imagePoint) ξ.strictLocalization]
  exact self_le_add_right _ _

theorem bijective_presheaf_map_congr {V W W' : X.Opens} {i : W ⟶ V} {i' : W' ⟶ V}
    (hb : Function.Bijective (X.presheaf.map i.op)) (hW : W = W') :
    Function.Bijective (X.presheaf.map i'.op) := by
  subst hW
  rwa [Subsingleton.elim i' i]

/-- The punctured spectrum of a noetherian local ring of depth `≥ 2` is connected (III.3.6, for the closed point). -/
theorem isConnected_puncturedSpec (A : CommRingCat.{u}) [IsLocalRing A] [IsNoetherianRing A]
    (hA : 2 ≤ Module.depth A (maximalIdeal A) A) :
    _root_.IsConnected (puncturedSpec A : Set (Spec A)) := by
  have hb := Stacks.LocalCohomology.bijective_appTop_of_punctured_of_depth_ge_two A
    (puncturedSpec A).ι (by rw [Scheme.Opens.range_ι]; rfl) hA
  have hi : IsIso ((Scheme.ΓSpecIso A).inv ≫ (puncturedSpec A).ι.appTop) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hb
  have hi' : IsIso (puncturedSpec A).ι.appTop := IsIso.of_isIso_comp_left (Scheme.ΓSpecIso A).inv _
  have hb' : Function.Bijective (puncturedSpec A).ι.appTop :=
    (ConcreteCategory.isIso_iff_bijective _).1 hi'
  rw [Scheme.Opens.ι_appTop] at hb'
  have hc := (ExposeX.connectedSpace_iff_of_bijective_appTop (puncturedSpec A)
    (bijective_presheaf_map_congr hb' (Scheme.Opens.ι_image_top _))).1 (connectedSpace_spec A)
  exact isConnected_iff_connectedSpace.2 hc

/-- **XIV.1.12**, `n = 2` (Hartshorne): if `X` is locally noetherian and its local rings at the points of `Y` have depth
`≥ 2`, constant sheaves, with any set of values, have étale `Y`-depth `≥ 2`. -/
theorem hasEtaleDepth_two_constantSheaf_of_two_le_depth [IsLocallyNoetherian X] (E : Type u) [Nontrivial E]
    (h : ∀ y, y ∉ U → 2 ≤ Module.depth (X.presheaf.stalk y) (maximalIdeal (X.presheaf.stalk y))
      (X.presheaf.stalk y)) : HasEtaleDepth U (constSheaf X E) 2 := by
  refine (hasEtaleDepth_iff_hasEtaleDepthAt U _ 2).2 fun y hy ↦ (hasEtaleDepthAt_iff _ y 2).2 ?_
  intro Ω _ _ ξ hξ
  subst hξ
  have hN : IsNoetherianRing ξ.strictLocalization := isNoetherianRing_strictLocalization ξ
  have hc : ConnectedSpace (Spec ξ.strictLocalization) := connectedSpace_spec ξ.strictLocalization
  obtain ⟨κ⟩ := nonempty_constantValue_etalePullback ξ.fromSpecStrictLocalization E
  exact (hasSectionDepth_two_iff κ).2 (isConnected_puncturedSpec ξ.strictLocalization
    ((h _ hy).trans (depth_stalk_le_depth_strictLocalization ξ)))

/-- **XIV.1.12**, `n = 1`: if `X` is locally noetherian and its local rings at the points of `Y` have depth `≥ 1`,
constant sheaves have étale `Y`-depth `≥ 1`. -/
theorem hasEtaleDepth_one_constantSheaf_of_one_le_depth [IsLocallyNoetherian X] (E : Type u) [Nontrivial E]
    (h : ∀ y, y ∉ U → 1 ≤ Module.depth (X.presheaf.stalk y) (maximalIdeal (X.presheaf.stalk y))
      (X.presheaf.stalk y)) : HasEtaleDepth U (constSheaf X E) 1 := by
  refine hasEtaleDepth_one_of_hasEtaleDepthAt U _ fun y hy ↦ ?_
  -- a local ring of depth `≥ 1` has dimension `≥ 1`
  have h₁ : (1 : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk y) :=
    le_trans (WithBot.coe_le_coe.2 (h y hy)) (Module.depth_le_ringKrullDim (X.presheaf.stalk y))
  rw [ringKrullDim_stalk_eq_coheight] at h₁
  have h₂ : (1 : ℕ∞) ≤ Order.coheight y := WithBot.coe_le_coe.1 h₁
  have h₃ : ¬ IsMax y := fun hm ↦ by
    rw [Order.coheight_eq_zero.2 hm] at h₂
    exact absurd h₂ (by simp)
  obtain ⟨y', hy'⟩ := not_isMax_iff.1 h₃
  have hs : y' ⤳ y := hy'.le
  exact hasEtaleDepthAt_one_constantSheaf E hs fun he ↦ hy'.ne he.symm

/-! ### Complete intersections -/

omit [IsSepClosed Ω] in
/-- The strict localization of a complete intersection is a complete intersection (Stacks 09Q7). -/
theorem isCompleteIntersectionRing_strictLocalization [IsNoetherianRing (X.presheaf.stalk ξ.imagePoint)]
    [IsNoetherianRing ξ.strictLocalization]
    (h : LocalCompleteIntersection.IsCompleteIntersectionRing (X.presheaf.stalk ξ.imagePoint)) :
    LocalCompleteIntersection.IsCompleteIntersectionRing ξ.strictLocalization := by
  have hm := map_maximalIdeal_strictLocalization ξ
  let I := (maximalIdeal (X.presheaf.stalk ξ.imagePoint)).map
    (algebraMap (X.presheaf.stalk ξ.imagePoint) ξ.strictLocalization)
  have hI : I.IsMaximal := by
    change Ideal.IsMaximal (Ideal.map _ _)
    rw [hm]
    infer_instance
  let _ : Nontrivial (ξ.strictLocalization ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI.ne_top
  let _ : IsLocalHom (Ideal.Quotient.mk I) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  let _ : IsLocalRing (ξ.strictLocalization ⧸ I) := IsLocalRing.of_surjective _ Ideal.Quotient.mk_surjective
  refine (LocalCompleteIntersection.isCompleteIntersectionRing_iff_of_flat
    (X.presheaf.stalk ξ.imagePoint) ξ.strictLocalization).2 ⟨h, ?_⟩
  -- the closed fibre is a field
  have hf : IsField (ξ.strictLocalization ⧸ I) := (Ideal.Quotient.maximal_ideal_iff_isField_quotient I).1 hI
  have hreg : IsRegularLocalRing (ξ.strictLocalization ⧸ I) := by
    let _ := hf.toField
    infer_instance
  exact LocalCompleteIntersection.isCompleteIntersectionRing_of_isRegularLocalRing _

variable (U)

/-- **XIV.1.11, homotopical purity, complete intersections**: let `X` be locally noetherian and suppose that the local
rings of `X` at the points of `Y` are complete intersections of dimension `≥ 3`. Then every locally constant sheaf of
finite groups has étale `Y`-depth `≥ 3`. As in X.3.4, depth `≥ 2` of these local rings is assumed, although it follows
(complete intersections are Cohen–Macaulay); "complete intersection" is the notion of Stacks 09Q3. -/
theorem hasEtaleDepthGroup_three_of_isCompleteIntersectionRing_stalk [IsLocallyNoetherian X]
    (F : X.Etaleᵒᵖ ⥤ GrpCat.{u})
    (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ CategoryTheory.forget GrpCat))
    (hfin : IsLocallyConstantFiniteSheaf (PresheafOfGroups.toSheaf F hF))
    (h : ∀ y, y ∉ U → LocalCompleteIntersection.IsCompleteIntersectionRing (X.presheaf.stalk y) ∧
      3 ≤ ringKrullDim (X.presheaf.stalk y) ∧
      2 ≤ Module.depth (X.presheaf.stalk y) (maximalIdeal (X.presheaf.stalk y)) (X.presheaf.stalk y)) :
    HasEtaleDepthGroup U F hF 3 := by
  refine hasEtaleDepthGroup_three_of_isCompleteIntersectionRing U F hF hfin fun Ω _ _ ξ _ hξ ↦ ?_
  obtain ⟨h₁, h₂, h₃⟩ := h _ hξ
  refine ⟨isCompleteIntersectionRing_strictLocalization ξ h₁, ?_,
    h₃.trans (depth_stalk_le_depth_strictLocalization ξ)⟩
  rw [← SGA.SGA1.ExposeI.ringKrullDim_eq_of_flat_of_map_maximalIdeal (map_maximalIdeal_strictLocalization ξ)]
  exact h₂

/-- **XIV.1.11, homotopical purity, complete intersections**: `prof hop_Y(X) ≥ 3`, with the hypotheses of
`hasEtaleDepthGroup_three_of_isCompleteIntersectionRing_stalk`. -/
theorem hasHomotopicalDepthThree_of_isCompleteIntersectionRing [IsLocallyNoetherian X] (L : Set ℕ)
    (h : ∀ y, y ∉ U → LocalCompleteIntersection.IsCompleteIntersectionRing (X.presheaf.stalk y) ∧
      3 ≤ ringKrullDim (X.presheaf.stalk y) ∧
      2 ≤ Module.depth (X.presheaf.stalk y) (maximalIdeal (X.presheaf.stalk y)) (X.presheaf.stalk y)) :
    HasHomotopicalDepthThree U L := by
  rintro C _ ⟨hC, -⟩ G hG ⟨γ⟩
  exact hasEtaleDepthGroup_three_of_isCompleteIntersectionRing_stalk U G hG (γ.isLocallyConstantFiniteSheaf hG) h

end SGA.SGA2.ExposeXIV
