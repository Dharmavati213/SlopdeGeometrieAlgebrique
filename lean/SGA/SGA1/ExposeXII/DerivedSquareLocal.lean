/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.RelativeComparisonLocal

/-!
# Derived base change maps are local on the base

Let `f' ≫ b = a ≫ f` be a commutative square of locally ringed spaces, with `a^*` exact. For a module `F` on the source of
`f` there are maps `b^* Rᵖ f_* F ⟶ Rᵖ f'_* (a^* F)` (`derivedSquareMap`). For `a : X^an ⟶ X` and `b : Y^an ⟶ Y` these are
the maps `θ_p` of SGA 1, XII.4.1.

`isIso_pullback_map_derivedSquareMap`: over an open subset of the base, this map is an isomorphism if the map of the
restricted square is. This is `isIso_pullback_map_relativeMap` for an arbitrary cube; the proof is the same. It is used for
XII.4.2 when `X` and `Y` are not separated.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Topology AlgebraicGeometry

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

open Stacks.Cohomology.RightDerivedDelta

local notation "pf" => LocallyRingedSpace.Modules.pushforward
local notation "pb" => LocallyRingedSpace.Modules.pullback

section Square

variable {X Y X' Y' : LocallyRingedSpace.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {a : X' ⟶ X} {b : Y' ⟶ Y}
  (wf : f' ≫ b = a ≫ f) [PreservesFiniteLimits (pb a)] [PreservesFiniteLimits (pb b)]

/-- The map `b^* Rᵖ f_* F ⟶ Rᵖ f'_* (a^* F)` given by a commutative square `f' ≫ b = a ≫ f`. -/
def derivedSquareMap (F : X.Modules) (p : ℕ) :
    (pb b).obj (((pf f).rightDerived p).obj F) ⟶ ((pf f').rightDerived p).obj ((pb a).obj F) :=
  derivedBaseChange (pb a) (D := pb b) (baseChangeNatTrans wf) F p

/-- The same map, on the cohomology of an injective resolution. -/
abbrev squareMap (F : X.Modules) (p : ℕ) :=
  derivedComparison (baseChangeNatTrans wf) (injectiveResolution F) ((injectiveResolution F).isExactUnder (pb a)) (𝟙 _) p

lemma isIso_derivedSquareMap_iff (F : X.Modules) (p : ℕ) :
    IsIso (derivedSquareMap wf F p) ↔ IsIso (squareMap wf F p) :=
  isIso_derivedBaseChange_iff (baseChangeNatTrans wf) (injectiveResolution F) _ p

end Square

section Cube

variable {X Y U V X' Y' U' V' : LocallyRingedSpace.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {a : X' ⟶ X} {b : Y' ⟶ Y}
  (wf : f' ≫ b = a ≫ f) {g : V ⟶ U} {g' : V' ⟶ U'} {a₁ : V' ⟶ V} {b₁ : U' ⟶ U} (wg : g' ≫ b₁ = a₁ ≫ g)
  {j : U ⟶ Y} {k : V ⟶ X} (w : g ≫ j = k ≫ f) {j' : U' ⟶ Y'} {k' : V' ⟶ X'} (w' : g' ≫ j' = k' ≫ f')
  (wj : j' ≫ b = b₁ ≫ j) (wk : k' ≫ a = a₁ ≫ k)

/-- The two inverse images of a module along `j' ≫ b = b₁ ≫ j`. -/
def squareRestrict : pb b ⋙ pb j' ⟶ pb j ⋙ pb b₁ :=
  (conjugateEquiv ((pullbackPushforwardAdjunction j).comp (pullbackPushforwardAdjunction b₁))
    ((pullbackPushforwardAdjunction b).comp (pullbackPushforwardAdjunction j'))).symm
    (pushforwardSquareIso wj).hom

instance isIso_squareRestrict : IsIso (squareRestrict wj) := by
  unfold squareRestrict
  infer_instance

/-- The base change maps along the two ways from `U'` to `Y`. -/
lemma squareNatTrans_restrict (F : X.Modules) :
    (squareRestrict wj).app ((pf f).obj F) ≫
        (pb b₁).map (baseChangeMap w F) ≫
          (baseChangeNatTrans wg).app ((pb k).obj F) =
      (pb j').map ((baseChangeNatTrans wf).app F) ≫
        baseChangeMap w' ((pb a).obj F) ≫
          (pf g').map ((squareRestrict wk).app F) := by
  have h := baseChangeOfAdjunctions_change
    ((pullbackPushforwardAdjunction k).comp (pullbackPushforwardAdjunction (a₁)))
    ((pullbackPushforwardAdjunction a).comp (pullbackPushforwardAdjunction k'))
    ((pullbackPushforwardAdjunction j).comp (pullbackPushforwardAdjunction (b₁)))
    ((pullbackPushforwardAdjunction b).comp (pullbackPushforwardAdjunction j'))
    (I := pf f) (J := pf g')
    (squareComp (pushforwardSquareIso w).hom
      (pushforwardSquareIso wg).hom)
    (squareComp (pushforwardSquareIso wf).hom
      (pushforwardSquareIso w').hom)
    (pushforwardSquareIso wk).hom (pushforwardSquareIso wj).hom
    (pushforwardSquareIso_cube wf w' w
      wg wk wj) F
  rw [baseChangeOfAdjunctions_vertical, baseChangeOfAdjunctions_vertical] at h
  have e₁ := baseChangeMap_eq_of_adjunctions w F
  have e₂ := baseChangeMap_eq_of_adjunctions wg ((pb k).obj F)
  have e₃ := baseChangeMap_eq_of_adjunctions wf F
  have e₄ := baseChangeMap_eq_of_adjunctions w' ((pb a).obj F)
  rw [← e₁, ← e₂, ← e₃, ← e₄] at h
  exact h.trans (Category.assoc _ _ _)

section Derived

variable [PreservesFiniteLimits (pb a)] [PreservesFiniteLimits (pb b)] [PreservesFiniteLimits (pb a₁)]
  [PreservesFiniteLimits (pb b₁)] [LocallyRingedSpace.IsOpenImmersion j] [LocallyRingedSpace.IsOpenImmersion k]
  [LocallyRingedSpace.IsOpenImmersion j'] [LocallyRingedSpace.IsOpenImmersion k']
  (hr : f.base ⁻¹' Set.range j.base ⊆ Set.range k.base) (hr' : f'.base ⁻¹' Set.range j'.base ⊆ Set.range k'.base)

include w w' wj wk hr hr' in
/-- Let `j : U ⟶ Y` be an open immersion, `V = f⁻¹(U)`, and similarly for `f'`. If the derived base change map is an
isomorphism for `V ⟶ U` and the restriction of `F`, then the restriction to `U'` of the derived base change map for `f` and
`F` is an isomorphism. -/
theorem isIso_pullback_map_derivedSquareMap (F : X.Modules) (p : ℕ)
    (h : IsIso (squareMap wg ((pb k).obj F) p)) :
    IsIso ((pb j').map (squareMap wf F p)) := by
  have l₁ := preservesFiniteLimits_pullback_of_isOpenImmersion j'
  have l₂ := preservesFiniteLimits_pullback_of_isOpenImmersion k'
  have l₃ := preservesFiniteLimits_pullback_of_isOpenImmersion j
  have l₄ := preservesFiniteLimits_pullback_of_isOpenImmersion k
  let I := injectiveResolution F
  let J := injectiveResolution ((pb a).obj F)
  let L := injectiveResolution ((pb k).obj F)
  -- the base change maps to `U` and to `U'` are isomorphisms
  let bs : pf f ⋙ pb j ⟶ pb k ⋙ pf g :=
    baseChangeNatTrans w
  let ba : pf f' ⋙ pb j' ⟶ pb k' ⋙ pf g' :=
    baseChangeNatTrans w'
  have hbs (M : X.Modules) : IsIso (bs.app M) :=
    isIso_baseChangeMap_of_isOpenImmersion w hr M
  have hba (M : X'.Modules) : IsIso (ba.app M) :=
    isIso_baseChangeMap_of_isOpenImmersion w' hr' M
  have hbs' : IsIso bs := NatIso.isIso_of_isIso_app bs
  have hba' : IsIso ba := NatIso.isIso_of_isIso_app ba
  -- first way: restrict the map to `U'`
  let c : (pf f ⋙ pb b) ⋙ pb j' ⟶ pb a ⋙ pf f' ⋙ pb j' :=
    Functor.whiskerRight (baseChangeNatTrans wf) (pb j') ≫ (Functor.associator _ _ _).hom
  let γA : (pf f ⋙ pb b) ⋙ pb j' ⟶
      (pb a ⋙ pb k') ⋙ pf g' :=
    c ≫ Functor.whiskerLeft (pb a) ba ≫ (Functor.associator _ _ _).inv
  have hA := derivedComparison_comp c ba I (I.isExactUnder (pb a)) (𝟙 _) J (J.isExactUnder (pb k'))
    (𝟙 _) (I.isExactUnder (pb a ⋙ pb k')) p
  -- second way: restrict to `U`, then take the map
  let d : pf f ⋙ pb j ⋙ pb b₁ ⟶ pb k ⋙ pf g ⋙ pb b₁ :=
    Functor.whiskerRight bs (pb b₁)
  let γB : pf f ⋙ pb j ⋙ pb b₁ ⟶ (pb k ⋙ pb a₁) ⋙ pf g' :=
    d ≫ Functor.whiskerLeft (pb k) (baseChangeNatTrans wg) ≫ (Functor.associator _ _ _).inv
  have hB := derivedComparison_comp d (baseChangeNatTrans wg) I (I.isExactUnder (pb k)) (𝟙 _) L
    (L.isExactUnder (pb a₁)) (𝟙 _) (I.isExactUnder (pb k ⋙ pb a₁)) p
  -- comparison of the two ways
  let β : (pf f ⋙ pb b) ⋙ pb j' ⟶ pf f ⋙ pb j ⋙ pb b₁ :=
    Functor.whiskerLeft (pf f) (squareRestrict wj)
  have hβγ : β ≫ γB = γA ≫ Functor.whiskerRight (squareRestrict wk) (pf g') := by
    refine NatTrans.ext (funext fun M ↦ ?_)
    have h₀ := squareNatTrans_restrict wf wg w w' wj wk M
    have e₁ : (β ≫ γB).app M = (squareRestrict wj).app ((pf f).obj M) ≫
        (pb b₁).map (baseChangeMap w M) ≫
          (baseChangeNatTrans wg).app ((pb k).obj M) :=
      congrArg (fun t ↦ (squareRestrict wj).app ((pf f).obj M) ≫
        (pb b₁).map (baseChangeMap w M) ≫ t) (Category.comp_id _)
    have e₂ : (γA ≫ Functor.whiskerRight (squareRestrict wk) (pf g')).app M =
        (pb j').map ((baseChangeNatTrans wf).app M) ≫
          baseChangeMap w' ((pb a).obj M) ≫
            (pf g').map ((squareRestrict wk).app M) := by
      have e₃ : c.app M = (pb j').map ((baseChangeNatTrans wf).app M) := Category.comp_id _
      have e₄ : γA.app M = c.app M ≫ baseChangeMap w' ((pb a).obj M) :=
        congrArg (c.app M ≫ ·) (Category.comp_id _)
      refine (congrArg (· ≫ (pf g').map ((squareRestrict wk).app M)) (e₄.trans
        (congrArg (· ≫ baseChangeMap w' ((pb a).obj M)) e₃))).trans ?_
      exact Category.assoc _ _ _
    exact e₁.trans (h₀.trans e₂.symm)
  have hd : IsIso (derivedComparison d I (I.isExactUnder (pb k)) (𝟙 _) p) := by
    refine isIso_derivedComparison d (fun K _ q ↦ ?_) p I (I.isExactUnder (pb k))
    refine IsZero.of_iso ?_ (rightDerivedPostIso (F := pf g) (pb b₁)
      (injectiveResolution ((pb k).obj K)) (q + 1)).symm
    exact (pb b₁).map_isZero (isZero_rightDerived_pushforward_pullback k g K q)
  have hba₂ : IsIso (derivedComparison ba J (J.isExactUnder (pb k')) (𝟙 _) p) :=
    isIso_derivedComparison ba (fun K _ q ↦ isZero_rightDerived_pushforward_pullback k' g' K q)
      p J (J.isExactUnder (pb k'))
  have hone₁ : (pb a₁).map (𝟙 ((pb k).obj F)) ≫ 𝟙 _ = 𝟙 ((pb k ⋙ pb a₁).obj F) := by
    rw [CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  have hone₂ : (pb k').map (𝟙 ((pb a).obj F)) ≫ 𝟙 _ =
      𝟙 ((pb a ⋙ pb k').obj F) := by
    rw [CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  rw [hone₁] at hB
  rw [hone₂] at hA
  have hdB : IsIso (derivedComparison γB I (I.isExactUnder (pb k ⋙ pb a₁)) (𝟙 _) p) := by
    have h' : IsIso (derivedComparison d I (I.isExactUnder (pb k)) (𝟙 _) p ≫
        derivedComparison (baseChangeNatTrans wg) L (L.isExactUnder (pb a₁)) (𝟙 _) p) :=
      IsIso.comp_isIso' hd h
    rw [hB] at h'
    exact h'
  have hdA : IsIso (derivedComparison γA I (I.isExactUnder (pb a ⋙ pb k')) (𝟙 _) p) := by
    have hβ : IsIso ((NatTrans.rightDerived β p).app F) := isIso_rightDerived_app β p F
    have e₁ := rightDerived_comp_derivedComparison I (I.isExactUnder (pb k ⋙ pb a₁)) β γB (𝟙 _) p
    have e₂ := derivedComparison_whisker I (I.isExactUnder (pb a ⋙ pb k'))
      (I.isExactUnder (pb k ⋙ pb a₁)) γA (squareRestrict wk) (𝟙 _) p
    have e₃ := derivedComparison_map γA I (I.isExactUnder (pb a ⋙ pb k')) (𝟙 _)
      ((squareRestrict wk).app F ≫ 𝟙 _) p
    rw [Category.id_comp] at e₃
    have h' : IsIso ((NatTrans.rightDerived β p).app F ≫
        derivedComparison γB I (I.isExactUnder (pb k ⋙ pb a₁)) (𝟙 _) p) := IsIso.comp_isIso' hβ hdB
    rw [e₁, hβγ, e₂, ← e₃] at h'
    have hk : IsIso ((squareRestrict wk).app F ≫ 𝟙 ((pb k ⋙ pb a₁).obj F)) := inferInstance
    exact IsIso.of_isIso_comp_right _ (((pf g').rightDerived p).map
      ((squareRestrict wk).app F ≫ 𝟙 ((pb k ⋙ pb a₁).obj F)))
  have hc : IsIso (derivedComparison c I (I.isExactUnder (pb a)) (𝟙 _) p) := by
    have h' : IsIso (derivedComparison c I (I.isExactUnder (pb a)) (𝟙 _) p ≫
        derivedComparison ba J (J.isExactUnder (pb k')) (𝟙 _) p) := by
      rw [hA]
      exact hdA
    exact IsIso.of_isIso_comp_right _ (derivedComparison ba J (J.isExactUnder (pb k')) (𝟙 _) p)
  exact (isIso_derivedComparison_whiskerRight_iff (pb j') (baseChangeNatTrans wf) I
    (I.isExactUnder (pb a)) (𝟙 _) J p).mp hc

end Derived

end Cube

end AlgebraicGeometry.LocallyRingedSpace.Modules
