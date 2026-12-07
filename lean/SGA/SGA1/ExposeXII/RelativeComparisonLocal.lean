/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.MonomorphismComparison
import SGA.SGA1.ExposeXII.MorphismComparisonOpenImmersion
import SGA.SGA1.ExposeXII.OpenImmersionBaseChange

/-!
# SGA 1, XII.4.2 is local on the base

Let `f : X ⟶ Y` be a morphism of `ℂ`-schemes and `U ⊆ Y` open. The map `θ_p` for `f` and `F`, restricted to `U^an`, is an
isomorphism if the map `θ_p` for `f⁻¹(U) ⟶ U` and `F` restricted to `f⁻¹(U)` is
(`isIso_pullback_map_relativeMap`). So XII.4.2 can be checked on an open cover of `Y`
(`isRelativelyComparable_of_openCover`).
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology AlgebraicGeometry AnalyticGeometry

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

universe u

variable {X Y : LocallyRingedSpace.{u}}

/-- The inverse image along an open immersion is exact. -/
lemma preservesFiniteLimits_pullback_of_isOpenImmersion (j : X ⟶ Y) [LocallyRingedSpace.IsOpenImmersion j] :
    PreservesFiniteLimits (pullback j) :=
  preservesFiniteLimits_pullback_of_flat_stalkMap j fun x ↦
    RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso (j.stalkMap x))

variable {X₁ X₂ X₁' X₂' U₁ U₂ U₁' U₂' : LocallyRingedSpace.{u}}

/-- Compatibility of the direct images in a cube. -/
lemma pushforwardSquareIso_cube {f : X₁ ⟶ X₂} {fa : X₁' ⟶ X₂'} {φ₁ : X₁' ⟶ X₁} {φ₂ : X₂' ⟶ X₂} {g : U₁ ⟶ U₂}
    {ga : U₁' ⟶ U₂'} {ψ₁ : U₁' ⟶ U₁} {ψ₂ : U₂' ⟶ U₂} {j₁ : U₁ ⟶ X₁} {j₂ : U₂ ⟶ X₂} {k₁ : U₁' ⟶ X₁'} {k₂ : U₂' ⟶ X₂'}
    (wf : fa ≫ φ₂ = φ₁ ≫ f) (wk : ga ≫ k₂ = k₁ ≫ fa) (wj : g ≫ j₂ = j₁ ≫ f) (wg : ga ≫ ψ₂ = ψ₁ ≫ g)
    (w₁ : k₁ ≫ φ₁ = ψ₁ ≫ j₁) (w₂ : k₂ ≫ φ₂ = ψ₂ ≫ j₂) (N : U₁'.Modules) :
    (pushforward f).map ((pushforwardSquareIso w₁).hom.app N) ≫
        (squareComp (pushforwardSquareIso wf).hom (pushforwardSquareIso wk).hom).app N =
      (squareComp (pushforwardSquareIso wj).hom (pushforwardSquareIso wg).hom).app N ≫
        (pushforwardSquareIso w₂).hom.app ((pushforward ga).obj N) := by
  have key : ∀ (U₁ U₂ U₃ U₄ U₃' U₄' : (Opens U₁')ᵒᵖ) (a : U₁ ⟶ U₂) (b : U₂ ⟶ U₃) (c : U₃ ⟶ U₄) (a' : U₁ ⟶ U₃')
      (b' : U₃' ⟶ U₄') (c' : U₄' ⟶ U₄) (t : N.val.presheaf.obj U₁),
      N.val.presheaf.map c (N.val.presheaf.map b (N.val.presheaf.map a t)) =
        N.val.presheaf.map c' (N.val.presheaf.map b' (N.val.presheaf.map a' t)) := by
    intro _ _ _ _ _ _ a b c a' b' c' t
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    exact congrArg (fun u ↦ N.val.presheaf.map u t) (Subsingleton.elim _ _)
  ext V s
  have e₁ := pushforwardSquareIso_hom_app_val_app w₁ N (op ((Opens.map f.base).obj V.unop)) s
  have e₂ := pushforwardSquareIso_hom_app_val_app wf ((pushforward k₁).obj N) V
    (((pushforwardSquareIso w₁).hom.app N).val.app (op ((Opens.map f.base).obj V.unop)) s)
  have e₃ := pushforwardSquareIso_hom_app_val_app wk N (op ((Opens.map φ₂.base).obj V.unop))
    (((pushforwardSquareIso wf).hom.app ((pushforward k₁).obj N)).val.app V
      (((pushforwardSquareIso w₁).hom.app N).val.app (op ((Opens.map f.base).obj V.unop)) s))
  have e₁' := pushforwardSquareIso_hom_app_val_app wj ((pushforward ψ₁).obj N) V s
  have e₂' := pushforwardSquareIso_hom_app_val_app wg N (op ((Opens.map j₂.base).obj V.unop))
    (((pushforwardSquareIso wj).hom.app ((pushforward ψ₁).obj N)).val.app V s)
  have e₃' := pushforwardSquareIso_hom_app_val_app w₂ ((pushforward ga).obj N) V
    (((pushforwardSquareIso wg).hom.app N).val.app (op ((Opens.map j₂.base).obj V.unop))
      (((pushforwardSquareIso wj).hom.app ((pushforward ψ₁).obj N)).val.app V s))
  refine (e₃.trans (congrArg _ (e₂.trans (congrArg _ e₁)))).trans
    (Eq.trans ?_ (e₃'.trans (congrArg _ (e₂'.trans (congrArg _ e₁')))).symm)
  exact key _ _ _ _ _ _ _ _ _ _ _ _ s

end AlgebraicGeometry.LocallyRingedSpace.Modules

namespace SGA.SGA1.ExposeXII.AnalyticGluing

open LocallyRingedSpace.Modules Stacks.Cohomology.RightDerivedDelta

local notation "pf" => LocallyRingedSpace.Modules.pushforward
local notation "pb" => LocallyRingedSpace.Modules.pullback

lemma toLRSHom_square {X Y U V : Scheme.{0}} (f : X ⟶ Y) (g : V ⟶ U) (j : U ⟶ Y) (k : V ⟶ X) (w : g ≫ j = k ≫ f) :
    g.toLRSHom ≫ j.toLRSHom = k.toLRSHom ≫ f.toLRSHom :=
  congrArg Scheme.Hom.toLRSHom w

variable {X Y U V : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))] [Y.Over (Spec (.of ℂ))]
  [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))] [IsSeparated (Y ↘ Spec (.of ℂ))] [U.Over (Spec (.of ℂ))]
  [LocallyOfFiniteType (U ↘ Spec (.of ℂ))] [IsSeparated (U ↘ Spec (.of ℂ))] [V.Over (Spec (.of ℂ))]
  [LocallyOfFiniteType (V ↘ Spec (.of ℂ))] [IsSeparated (V ↘ Spec (.of ℂ))]
  (f : X ⟶ Y) [f.IsOver (Spec (.of ℂ))] (g : V ⟶ U) [g.IsOver (Spec (.of ℂ))] (j : U ⟶ Y) [j.IsOver (Spec (.of ℂ))]
  (k : V ⟶ X) [k.IsOver (Spec (.of ℂ))] (w : g ≫ j = k ≫ f)

include w in
lemma analyticMap_square : analyticMap g ≫ analyticMap j = analyticMap k ≫ analyticMap f := by
  rw [← analyticMap_comp, ← analyticMap_comp]
  congr 1

/-- Restriction to `U^an`, as the composition of `F ↦ F^an` and restriction along `j^an`, or as the composition of
restriction along `j` and `F ↦ F^an`. -/
def anRestrictNatTrans :
    modulesAn Y ⋙ pb (analyticMap j) ⟶ pb j.toLRSHom ⋙ modulesAn U :=
  (conjugateEquiv ((pullbackPushforwardAdjunction j.toLRSHom).comp (pullbackPushforwardAdjunction (toScheme U)))
    ((pullbackPushforwardAdjunction (toScheme Y)).comp (pullbackPushforwardAdjunction (analyticMap j)))).symm
    (pushforwardSquareIso (analyticMap_toScheme j)).hom

instance isIso_anRestrictNatTrans : IsIso (anRestrictNatTrans j) := by
  unfold anRestrictNatTrans
  infer_instance

/-- The base change maps along the two ways from `U^an` to `Y`. -/
lemma relativeNatTrans_restrict (F : X.toLocallyRingedSpace.Modules) :
    (anRestrictNatTrans j).app ((pf f.toLRSHom).obj F) ≫
        (modulesAn U).map (baseChangeMap (toLRSHom_square f g j k w) F) ≫
          (relativeNatTrans g).app ((pb k.toLRSHom).obj F) =
      (pb (analyticMap j)).map ((relativeNatTrans f).app F) ≫
        baseChangeMap (analyticMap_square f g j k w) ((modulesAn X).obj F) ≫
          (pf (analyticMap g)).map ((anRestrictNatTrans k).app F) := by
  have h := baseChangeOfAdjunctions_change
    ((pullbackPushforwardAdjunction k.toLRSHom).comp (pullbackPushforwardAdjunction (toScheme V)))
    ((pullbackPushforwardAdjunction (toScheme X)).comp (pullbackPushforwardAdjunction (analyticMap k)))
    ((pullbackPushforwardAdjunction j.toLRSHom).comp (pullbackPushforwardAdjunction (toScheme U)))
    ((pullbackPushforwardAdjunction (toScheme Y)).comp (pullbackPushforwardAdjunction (analyticMap j)))
    (I := pf f.toLRSHom) (J := pf (analyticMap g))
    (squareComp (pushforwardSquareIso (toLRSHom_square f g j k w)).hom
      (pushforwardSquareIso (analyticMap_toScheme g)).hom)
    (squareComp (pushforwardSquareIso (analyticMap_toScheme f)).hom
      (pushforwardSquareIso (analyticMap_square f g j k w)).hom)
    (pushforwardSquareIso (analyticMap_toScheme k)).hom (pushforwardSquareIso (analyticMap_toScheme j)).hom
    (pushforwardSquareIso_cube (analyticMap_toScheme f) (analyticMap_square f g j k w) (toLRSHom_square f g j k w)
      (analyticMap_toScheme g) (analyticMap_toScheme k) (analyticMap_toScheme j)) F
  rw [baseChangeOfAdjunctions_vertical, baseChangeOfAdjunctions_vertical] at h
  have e₁ := baseChangeMap_eq_of_adjunctions (toLRSHom_square f g j k w) F
  have e₂ := baseChangeMap_eq_of_adjunctions (analyticMap_toScheme g) ((pb k.toLRSHom).obj F)
  have e₃ := baseChangeMap_eq_of_adjunctions (analyticMap_toScheme f) F
  have e₄ := baseChangeMap_eq_of_adjunctions (analyticMap_square f g j k w) ((modulesAn X).obj F)
  rw [← e₁, ← e₂, ← e₃, ← e₄] at h
  exact h.trans (Category.assoc _ _ _)

section Derived

variable [IsOpenImmersion j] [IsOpenImmersion k] (hr : f ⁻¹' Set.range j ⊆ Set.range k)

include w hr in
/-- Let `U ⊆ Y` be open and `V = f⁻¹(U)`. If `θ_p` is an isomorphism for `V ⟶ U` and the restriction of `F`, then the
restriction to `U^an` of `θ_p` for `f` and `F` is an isomorphism. -/
theorem isIso_pullback_map_relativeMap (F : X.toLocallyRingedSpace.Modules) (p : ℕ)
    (h : IsIso (relativeMap g ((pb k.toLRSHom).obj F) p)) :
    IsIso ((pb (analyticMap j)).map (relativeMap f F p)) := by
  have hja : LocallyRingedSpace.IsOpenImmersion (analyticMap j) := isOpenImmersion_analyticMap j
  have hka : LocallyRingedSpace.IsOpenImmersion (analyticMap k) := isOpenImmersion_analyticMap k
  have hjs : LocallyRingedSpace.IsOpenImmersion j.toLRSHom := inferInstanceAs (IsOpenImmersion j)
  have hks : LocallyRingedSpace.IsOpenImmersion k.toLRSHom := inferInstanceAs (IsOpenImmersion k)
  have l₁ := preservesFiniteLimits_pullback_of_isOpenImmersion (analyticMap j)
  have l₂ := preservesFiniteLimits_pullback_of_isOpenImmersion (analyticMap k)
  have l₃ := preservesFiniteLimits_pullback_of_isOpenImmersion j.toLRSHom
  have l₄ := preservesFiniteLimits_pullback_of_isOpenImmersion k.toLRSHom
  let I := injectiveResolution F
  let J := injectiveResolution ((modulesAn X).obj F)
  let L := injectiveResolution ((pb k.toLRSHom).obj F)
  -- the base change maps to `U` and to `U^an` are isomorphisms
  let bs : pf f.toLRSHom ⋙ pb j.toLRSHom ⟶ pb k.toLRSHom ⋙ pf g.toLRSHom :=
    baseChangeNatTrans (toLRSHom_square f g j k w)
  let ba : pf (analyticMap f) ⋙ pb (analyticMap j) ⟶ pb (analyticMap k) ⋙ pf (analyticMap g) :=
    baseChangeNatTrans (analyticMap_square f g j k w)
  have hbs (M : X.toLocallyRingedSpace.Modules) : IsIso (bs.app M) :=
    isIso_baseChangeMap_of_isOpenImmersion (toLRSHom_square f g j k w) hr M
  have hba (M : (analyticSpace X).Modules) : IsIso (ba.app M) := by
    refine isIso_baseChangeMap_of_isOpenImmersion (analyticMap_square f g j k w) ?_ M
    intro x hx
    rw [range_analyticMap_base]
    have hx' : (analyticMap f).base x ∈ Set.range (analyticMap j).base := hx
    rw [range_analyticMap_base] at hx'
    have e : (toScheme Y).base ((analyticMap f).base x) = f ((toScheme X).base x) :=
      congrArg (fun t ↦ t.base x) (analyticMap_toScheme f)
    refine hr ?_
    change f ((toScheme X).base x) ∈ Set.range j
    rw [← e]
    exact hx'
  have hbs' : IsIso bs := NatIso.isIso_of_isIso_app bs
  have hba' : IsIso ba := NatIso.isIso_of_isIso_app ba
  -- first way: restrict `θ_p` to `U^an`
  let c : (pf f.toLRSHom ⋙ modulesAn Y) ⋙ pb (analyticMap j) ⟶ modulesAn X ⋙ pf (analyticMap f) ⋙ pb (analyticMap j) :=
    Functor.whiskerRight (relativeNatTrans f) (pb (analyticMap j)) ≫ (Functor.associator _ _ _).hom
  let γA : (pf f.toLRSHom ⋙ modulesAn Y) ⋙ pb (analyticMap j) ⟶
      (modulesAn X ⋙ pb (analyticMap k)) ⋙ pf (analyticMap g) :=
    c ≫ Functor.whiskerLeft (modulesAn X) ba ≫ (Functor.associator _ _ _).inv
  have hA := derivedComparison_comp c ba I (I.isExactUnder (modulesAn X)) (𝟙 _) J (J.isExactUnder (pb (analyticMap k)))
    (𝟙 _) (I.isExactUnder (modulesAn X ⋙ pb (analyticMap k))) p
  -- second way: restrict to `U`, then take `θ_p`
  let d : pf f.toLRSHom ⋙ pb j.toLRSHom ⋙ modulesAn U ⟶ pb k.toLRSHom ⋙ pf g.toLRSHom ⋙ modulesAn U :=
    Functor.whiskerRight bs (modulesAn U)
  let γB : pf f.toLRSHom ⋙ pb j.toLRSHom ⋙ modulesAn U ⟶ (pb k.toLRSHom ⋙ modulesAn V) ⋙ pf (analyticMap g) :=
    d ≫ Functor.whiskerLeft (pb k.toLRSHom) (relativeNatTrans g) ≫ (Functor.associator _ _ _).inv
  have hB := derivedComparison_comp d (relativeNatTrans g) I (I.isExactUnder (pb k.toLRSHom)) (𝟙 _) L
    (L.isExactUnder (modulesAn V)) (𝟙 _) (I.isExactUnder (pb k.toLRSHom ⋙ modulesAn V)) p
  -- comparison of the two ways
  let β : (pf f.toLRSHom ⋙ modulesAn Y) ⋙ pb (analyticMap j) ⟶ pf f.toLRSHom ⋙ pb j.toLRSHom ⋙ modulesAn U :=
    Functor.whiskerLeft (pf f.toLRSHom) (anRestrictNatTrans j)
  have hβγ : β ≫ γB = γA ≫ Functor.whiskerRight (anRestrictNatTrans k) (pf (analyticMap g)) := by
    refine NatTrans.ext (funext fun M ↦ ?_)
    have h₀ := relativeNatTrans_restrict f g j k w M
    have e₁ : (β ≫ γB).app M = (anRestrictNatTrans j).app ((pf f.toLRSHom).obj M) ≫
        (modulesAn U).map (baseChangeMap (toLRSHom_square f g j k w) M) ≫
          (relativeNatTrans g).app ((pb k.toLRSHom).obj M) :=
      congrArg (fun t ↦ (anRestrictNatTrans j).app ((pf f.toLRSHom).obj M) ≫
        (modulesAn U).map (baseChangeMap (toLRSHom_square f g j k w) M) ≫ t) (Category.comp_id _)
    have e₂ : (γA ≫ Functor.whiskerRight (anRestrictNatTrans k) (pf (analyticMap g))).app M =
        (pb (analyticMap j)).map ((relativeNatTrans f).app M) ≫
          baseChangeMap (analyticMap_square f g j k w) ((modulesAn X).obj M) ≫
            (pf (analyticMap g)).map ((anRestrictNatTrans k).app M) := by
      have e₃ : c.app M = (pb (analyticMap j)).map ((relativeNatTrans f).app M) := Category.comp_id _
      have e₄ : γA.app M = c.app M ≫ baseChangeMap (analyticMap_square f g j k w) ((modulesAn X).obj M) :=
        congrArg (c.app M ≫ ·) (Category.comp_id _)
      refine (congrArg (· ≫ (pf (analyticMap g)).map ((anRestrictNatTrans k).app M)) (e₄.trans
        (congrArg (· ≫ baseChangeMap (analyticMap_square f g j k w) ((modulesAn X).obj M)) e₃))).trans ?_
      exact Category.assoc _ _ _
    exact e₁.trans (h₀.trans e₂.symm)
  have hd : IsIso (derivedComparison d I (I.isExactUnder (pb k.toLRSHom)) (𝟙 _) p) := by
    refine isIso_derivedComparison d (fun K _ q ↦ ?_) p I (I.isExactUnder (pb k.toLRSHom))
    refine IsZero.of_iso ?_ (rightDerivedPostIso (F := pf g.toLRSHom) (modulesAn U)
      (injectiveResolution ((pb k.toLRSHom).obj K)) (q + 1)).symm
    exact (modulesAn U).map_isZero (isZero_rightDerived_pushforward_pullback k.toLRSHom g.toLRSHom K q)
  have hba₂ : IsIso (derivedComparison ba J (J.isExactUnder (pb (analyticMap k))) (𝟙 _) p) :=
    isIso_derivedComparison ba (fun K _ q ↦ isZero_rightDerived_pushforward_pullback (analyticMap k) (analyticMap g) K q)
      p J (J.isExactUnder (pb (analyticMap k)))
  have hone₁ : (modulesAn V).map (𝟙 ((pb k.toLRSHom).obj F)) ≫ 𝟙 _ = 𝟙 ((pb k.toLRSHom ⋙ modulesAn V).obj F) := by
    rw [CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  have hone₂ : (pb (analyticMap k)).map (𝟙 ((modulesAn X).obj F)) ≫ 𝟙 _ =
      𝟙 ((modulesAn X ⋙ pb (analyticMap k)).obj F) := by
    rw [CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  rw [hone₁] at hB
  rw [hone₂] at hA
  have hdB : IsIso (derivedComparison γB I (I.isExactUnder (pb k.toLRSHom ⋙ modulesAn V)) (𝟙 _) p) := by
    have h' : IsIso (derivedComparison d I (I.isExactUnder (pb k.toLRSHom)) (𝟙 _) p ≫
        derivedComparison (relativeNatTrans g) L (L.isExactUnder (modulesAn V)) (𝟙 _) p) :=
      IsIso.comp_isIso' hd h
    rw [hB] at h'
    exact h'
  have hdA : IsIso (derivedComparison γA I (I.isExactUnder (modulesAn X ⋙ pb (analyticMap k))) (𝟙 _) p) := by
    have hβ : IsIso ((NatTrans.rightDerived β p).app F) := isIso_rightDerived_app β p F
    have e₁ := rightDerived_comp_derivedComparison I (I.isExactUnder (pb k.toLRSHom ⋙ modulesAn V)) β γB (𝟙 _) p
    have e₂ := derivedComparison_whisker I (I.isExactUnder (modulesAn X ⋙ pb (analyticMap k)))
      (I.isExactUnder (pb k.toLRSHom ⋙ modulesAn V)) γA (anRestrictNatTrans k) (𝟙 _) p
    have e₃ := derivedComparison_map γA I (I.isExactUnder (modulesAn X ⋙ pb (analyticMap k))) (𝟙 _)
      ((anRestrictNatTrans k).app F ≫ 𝟙 _) p
    rw [Category.id_comp] at e₃
    have h' : IsIso ((NatTrans.rightDerived β p).app F ≫
        derivedComparison γB I (I.isExactUnder (pb k.toLRSHom ⋙ modulesAn V)) (𝟙 _) p) := IsIso.comp_isIso' hβ hdB
    rw [e₁, hβγ, e₂, ← e₃] at h'
    have hk : IsIso ((anRestrictNatTrans k).app F ≫ 𝟙 ((pb k.toLRSHom ⋙ modulesAn V).obj F)) := inferInstance
    exact IsIso.of_isIso_comp_right _ (((pf (analyticMap g)).rightDerived p).map
      ((anRestrictNatTrans k).app F ≫ 𝟙 ((pb k.toLRSHom ⋙ modulesAn V).obj F)))
  have hc : IsIso (derivedComparison c I (I.isExactUnder (modulesAn X)) (𝟙 _) p) := by
    have h' : IsIso (derivedComparison c I (I.isExactUnder (modulesAn X)) (𝟙 _) p ≫
        derivedComparison ba J (J.isExactUnder (pb (analyticMap k))) (𝟙 _) p) := by
      rw [hA]
      exact hdA
    exact IsIso.of_isIso_comp_right _ (derivedComparison ba J (J.isExactUnder (pb (analyticMap k))) (𝟙 _) p)
  exact (isIso_derivedComparison_whiskerRight_iff (pb (analyticMap j)) (relativeNatTrans f) I
    (I.isExactUnder (modulesAn X)) (𝟙 _) J p).mp hc

end Derived

/-- XII.4.2 is local on the base: if every point of `Y` has an open neighbourhood `U` such that XII.4.2 holds for
`f⁻¹(U) ⟶ U` and the restriction of `F`, then XII.4.2 holds for `f` and `F`. -/
theorem isRelativelyComparable_of_openCover (F : X.toLocallyRingedSpace.Modules)
    (h : ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧
      letI : (U : Scheme).Over (Spec (.of ℂ)) := ⟨U.ι ≫ Y ↘ Spec (.of ℂ)⟩
      letI : ((f ⁻¹ᵁ U : X.Opens) : Scheme).Over (Spec (.of ℂ)) := ⟨(f ⁻¹ᵁ U).ι ≫ X ↘ Spec (.of ℂ)⟩
      ∃ (_ : LocallyOfFiniteType ((U : Scheme) ↘ Spec (.of ℂ))) (_ : IsSeparated ((U : Scheme) ↘ Spec (.of ℂ)))
        (_ : LocallyOfFiniteType (((f ⁻¹ᵁ U : X.Opens) : Scheme) ↘ Spec (.of ℂ)))
        (_ : IsSeparated (((f ⁻¹ᵁ U : X.Opens) : Scheme) ↘ Spec (.of ℂ)))
        (_ : (f ∣_ U).IsOver (Spec (.of ℂ))),
        IsRelativelyComparable (f ∣_ U) ((pb (f ⁻¹ᵁ U).ι.toLRSHom).obj F)) :
    IsRelativelyComparable f F := by
  rw [isRelativelyComparable_iff]
  intro p
  choose U hyU hU using h
  let ov (y : Y) : (U y : Scheme).Over (Spec (.of ℂ)) := ⟨(U y).ι ≫ Y ↘ Spec (.of ℂ)⟩
  let ov' (y : Y) : ((f ⁻¹ᵁ U y : X.Opens) : Scheme).Over (Spec (.of ℂ)) := ⟨(f ⁻¹ᵁ U y).ι ≫ X ↘ Spec (.of ℂ)⟩
  choose a₁ a₂ a₃ a₄ a₅ hrel using hU
  have hι (y : Y) : (U y).ι.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have hι' (y : Y) : (f ⁻¹ᵁ U y).ι.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have hop (y : Y) : LocallyRingedSpace.IsOpenImmersion (analyticMap (U y).ι) := isOpenImmersion_analyticMap (U y).ι
  refine isIso_of_isIso_pullback (fun y : Y ↦ analyticMap (U y).ι) (fun x ↦ ⟨(toScheme Y).base x, ?_⟩) _ fun y ↦ ?_
  · rw [range_analyticMap_base]
    change (toScheme Y).base x ∈ Set.range (U ((toScheme Y).base x)).ι
    rw [Scheme.Opens.range_ι]
    exact hyU _
  · refine isIso_pullback_map_relativeMap f (f ∣_ U y) (U y).ι (f ⁻¹ᵁ U y).ι (morphismRestrict_ι f (U y)) ?_ F p
      ((isRelativelyComparable_iff (f ∣_ U y) _).mp (hrel y) p)
    intro x hx
    rw [Scheme.Opens.range_ι] at hx ⊢
    exact hx

end SGA.SGA1.ExposeXII.AnalyticGluing
