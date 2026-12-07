/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGAProperLocalLift
import SGA.Foundations.Analytic.ModulesHomCoherent

/-!
# SGA 1, Exposé XII, 4.4: the action of functions on analytic sheaves

Let `u : E → 𝒪_X` be a map of modules on a `ℂ`-scheme `X`. A germ `b` of `E^an` at `x ∈ X^an` has a
value `anEval u x b ∈ 𝒪_{X^an, x}`. Let `𝓕` be a module on `X^an`.

* `act u 𝓕 : 𝓕 → ℋom(E^an, 𝓕)` sends `t` to the map `b ↦ u(b) t`; a germ `t` is in the kernel if and
  only if `u(b) t = 0` for all `b` (`stalkMap_act_eq_zero_iff`).
* `KilledBy u 𝓕` (all `u(e)` kill `𝓕`) means that all `anEval u x b` kill the stalk at `x`
  (`killedBy_iff`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry CohomologyAux TensorProduct
open Stacks.AlgebraicGeometry.IdealPowerColimit

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

variable {X Y : LocallyRingedSpace.{0}} (f : X ⟶ Y)

/-- The germ at `x` of the inverse image of a section `s` of `M` over `V`. -/
def unitGerm (M : Y.Modules) {V : Opens Y} (s : M.presheaf.obj (op V)) (x : X)
    (hx : f.base x ∈ V) : ((pullback f).obj M).presheaf.stalk x :=
  ((pullback f).obj M).presheaf.germ ((Opens.map f.base).obj V) x hx
    (((pullbackPushforwardAdjunction f).unit.app M).val.app (op V) s)

/-- The germs of inverse images of sections span the stalk of the inverse image. -/
lemma span_unitGerm (M : Y.Modules) (x : X) :
    Submodule.span (X.presheaf.stalk x) {b | ∃ (V : Opens Y) (hx : f.base x ∈ V)
      (s : M.presheaf.obj (op V)), unitGerm f M s x hx = b} = ⊤ := by
  let := (f.stalkMap x).hom.toAlgebra
  refine eq_top_iff.mpr fun b _ ↦ ?_
  obtain ⟨z, rfl⟩ := (pullbackStalkLinearEquiv x f M).symm.surjective b
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | add a b ha hb => rw [map_add]; exact add_mem (ha trivial) (hb trivial)
  | tmul a m =>
    obtain ⟨V, hV, s, rfl⟩ := M.presheaf.exists_germ_eq m
    have e : a ⊗ₜ[Y.presheaf.stalk (f.base x)] (M.presheaf.germ V (f.base x) hV s) =
        a • ((1 : X.presheaf.stalk x) ⊗ₜ[Y.presheaf.stalk (f.base x)]
          (M.presheaf.germ V (f.base x) hV s)) := by
      rw [smul_tmul', smul_eq_mul, mul_one]
    rw [e, _root_.map_smul, ← pullbackStalkLinearEquiv_germ_unit f M x V hV s,
      LinearEquiv.symm_apply_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨V, hV, s, rfl⟩)

/-- Inverse image of maps, on germs of inverse images of sections. -/
lemma stalkMap_pullback_unitGerm {M N : Y.Modules} (g : M ⟶ N) {V : Opens Y}
    (s : M.presheaf.obj (op V)) (x : X) (hx : f.base x ∈ V) :
    stalkMap ((pullback f).map g) x (unitGerm f M s x hx) =
      unitGerm f N (g.val.app (op V) s) x hx := by
  refine (stalkMap_germ _ _ _ _ _).trans ?_
  exact congrArg _ (congrArg (fun k : M ⟶ (pushforward f).obj ((pullback f).obj N) ↦
    k.val.app (op V) s) ((pullbackPushforwardAdjunction f).unit.naturality g)).symm

/-- `f^* 𝒪_Y = 𝒪_X`, on germs of inverse images of functions. -/
lemma stalkUnit_pullbackObjUnitIso_unitGerm {V : Opens Y} (a : Y.presheaf.obj (op V)) (x : X)
    (hx : f.base x ∈ V) :
    stalkUnitLinearEquiv x (stalkMap (pullbackObjUnitIso f).hom x
      (unitGerm f (SheafOfModules.unit Y.ringCatSheaf) a x hx)) =
      (f.stalkMap x).hom (Y.presheaf.germ V (f.base x) hx a) := by
  have h₁ : (pullbackPushforwardAdjunction f).unit.app (SheafOfModules.unit Y.ringCatSheaf) ≫
      (pushforward f).map (pullbackObjUnitIso f).hom =
        SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom :=
    ((pullbackPushforwardAdjunction f).homEquiv_unit _ _ _).symm.trans
      (Equiv.apply_symm_apply _ _)
  have h₂ : (pullbackObjUnitIso f).hom.val.app (op ((Opens.map f.base).obj V))
      (((pullbackPushforwardAdjunction f).unit.app
        (SheafOfModules.unit Y.ringCatSheaf)).val.app (op V) a) = f.c.app (op V) a :=
    congrArg (fun k : SheafOfModules.unit Y.ringCatSheaf ⟶
      (pushforward f).obj (SheafOfModules.unit X.ringCatSheaf) ↦ k.val.app (op V) a) h₁
  have h₃ : stalkMap (pullbackObjUnitIso f).hom x
      (unitGerm f (SheafOfModules.unit Y.ringCatSheaf) a x hx) =
      (presheaf (X := X) (SheafOfModules.unit X.ringCatSheaf)).germ _ x hx (f.c.app (op V) a) :=
    (stalkMap_germ _ _ _ _ _).trans (congrArg _ h₂)
  rw [h₃, stalkUnitLinearEquiv_germ]
  exact (LocallyRingedSpace.stalkMap_germ_apply f V x hx a).symm

end AlgebraicGeometry.LocallyRingedSpace.Modules

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

open LocallyRingedSpace

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))] {E : X.Modules} (u : E ⟶ unitModule X)

/-- `u^an : E^an → 𝒪_{X^an}`. -/
def anUnitHom : (analytification X).obj E ⟶ SheafOfModules.unit (analyticSpace X).ringCatSheaf :=
  (analytification X).map u ≫ (Modules.pullbackObjUnitIso (toScheme X)).hom

/-- The value at `x` of a germ of `E^an`, under `u : E → 𝒪_X`. -/
def anEval (x : analyticSpace X) : ((analytification X).obj E).presheaf.stalk x
    →ₗ[(analyticSpace X).presheaf.stalk x] (analyticSpace X).presheaf.stalk x :=
  (Modules.stalkUnitLinearEquiv x).toLinearMap ∘ₗ Modules.stalkMap (anUnitHom u) x

/-- The value of the germ of a section `e` is the germ of `u(e)`. -/
lemma anEval_unitGerm (x : analyticSpace X) {V : X.Opens} (hx : (toScheme X).base x ∈ V)
    (e : Γ(E, V)) : anEval u x (Modules.unitGerm (toScheme X) (Y := X.toLocallyRingedSpace) E e x
        hx) =
      anGerm (show Γ(X, V) from u.app V e) x hx := by
  have h := congrArg (fun k ↦ k.hom (Modules.unitGerm (toScheme X) (Y := X.toLocallyRingedSpace)
    E e x hx)) ((Modules.stalkFunctor x).map_comp ((analytification X).map u)
      (Modules.pullbackObjUnitIso (toScheme X)).hom)
  refine (congrArg (Modules.stalkUnitLinearEquiv x) h).trans ?_
  refine (congrArg (fun z ↦ Modules.stalkUnitLinearEquiv x
    (Modules.stalkMap (Modules.pullbackObjUnitIso (toScheme X)).hom x z))
      (Modules.stalkMap_pullback_unitGerm (toScheme X) (Y := X.toLocallyRingedSpace) u e x
          hx)).trans ?_
  exact Modules.stalkUnit_pullbackObjUnitIso_unitGerm (toScheme X) (Y := X.toLocallyRingedSpace)
    (V := V) (u.app V e) x hx

/-- `KilledBy u 𝓕` on stalks. -/
lemma killedBy_iff (𝓕 : (analyticSpace X).Modules) : KilledBy u 𝓕 ↔
    ∀ (x : analyticSpace X) (b : ((analytification X).obj E).presheaf.stalk x)
      (t : 𝓕.presheaf.stalk x), anEval u x b • t = 0 := by
  constructor
  · intro h x b t
    have hb : b ∈ Submodule.span ((analyticSpace X).presheaf.stalk x) _ :=
      (Modules.span_unitGerm (toScheme X) (Y := X.toLocallyRingedSpace) E x).ge Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨V, hx, e, rfl⟩ := hb
      rw [anEval_unitGerm u x (V := V) hx e]
      exact h V e x hx t
    | zero => rw [map_zero, zero_smul]
    | add a b _ _ ha hb => rw [map_add, add_smul, ha, hb, add_zero]
    | smul r b _ hb => rw [map_smul, smul_eq_mul, mul_smul, hb, smul_zero]
  · intro h V e x hx t
    rw [← anEval_unitGerm u x hx e]
    exact h x _ t

/-- `𝓕 → ℋom(E^an, 𝓕)`, `t ↦ (b ↦ u(b) t)`. -/
def act (𝓕 : (analyticSpace X).Modules) :
    𝓕 ⟶ Modules.sheafHom ((analytification X).obj E) 𝓕 :=
  (Modules.sheafHomUnitIso 𝓕).inv ≫ Modules.sheafHomMap (anUnitHom u) (𝟙 𝓕)

/-- `act u 𝓕` on stalks. -/
lemma homStalkMap_act (𝓕 : (analyticSpace X).Modules) (x : analyticSpace X)
    (t : 𝓕.presheaf.stalk x) (b : ((analytification X).obj E).presheaf.stalk x) :
    Modules.homStalkMap _ _ x (Modules.stalkMap (act u 𝓕) x t) b = anEval u x b • t := by
  let g : (Modules.sheafHom (SheafOfModules.unit (analyticSpace X).ringCatSheaf) 𝓕).presheaf.stalk
      x :=
    Modules.stalkMap (Modules.sheafHomUnitIso 𝓕).inv x t
  have h₁ : Modules.stalkMap (act u 𝓕) x t =
      Modules.stalkMap (Modules.sheafHomMap (anUnitHom u) (𝟙 𝓕)) x g :=
    congrArg (fun k ↦ k.hom t) ((Modules.stalkFunctor x).map_comp
      (Modules.sheafHomUnitIso 𝓕).inv (Modules.sheafHomMap (anUnitHom u) (𝟙 𝓕)))
  have h₂ : Modules.homStalkMap _ _ x (Modules.stalkMap (Modules.sheafHomMap (anUnitHom u) (𝟙 𝓕)) x
      g) =
      (Modules.homStalkMap _ _ x g).comp (Modules.stalkMap (anUnitHom u) x) :=
    Modules.homStalkMap_precomp _ 𝓕 x (anUnitHom u) g
  have h₃ : Modules.homStalkUnitTargetEquiv 𝓕 x (Modules.homStalkMap _ _ x g) = t := by
    rw [Modules.homStalkUnitTargetEquiv_homStalkMap]
    exact congrArg (fun k ↦ k.hom t)
      (((Modules.stalkFunctor x).mapIso (Modules.sheafHomUnitIso 𝓕)).inv_hom_id)
  have h₄ : ∀ z, Modules.homStalkMap _ _ x g z = Modules.stalkUnitLinearEquiv x z • t := by
    intro z
    obtain ⟨a, rfl⟩ := (Modules.stalkUnitLinearEquiv x).symm.surjective z
    rw [LinearEquiv.apply_symm_apply]
    have h₅ : (Modules.homStalkMap _ _ x g) ((Modules.stalkUnitLinearEquiv x).symm 1) = t := h₃
    have h₆ : (Modules.stalkUnitLinearEquiv x).symm a =
        a • (Modules.stalkUnitLinearEquiv x).symm 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [h₆, map_smul, h₅]
  rw [h₁, h₂, LinearMap.comp_apply, h₄]
  rfl

/-- A germ is in the kernel of `act u 𝓕` if and only if all `u(b)` kill it. -/
lemma stalkMap_act_eq_zero_iff [((analytification X).obj E).IsFinitePresentation]
    (𝓕 : (analyticSpace X).Modules) (x : analyticSpace X) (t : 𝓕.presheaf.stalk x) :
    Modules.stalkMap (act u 𝓕) x t = 0 ↔ ∀ b, anEval u x b • t = 0 := by
  refine ⟨fun h b ↦ ?_, fun h ↦ (Modules.bijective_homStalkMap _ _ x).1 ?_⟩
  · rw [← homStalkMap_act u 𝓕 x t b, h, map_zero, LinearMap.zero_apply]
  · rw [map_zero]
    refine LinearMap.ext fun b ↦ ?_
    rw [homStalkMap_act, h]
    rfl

omit [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))] in
/-- Let `u, v : E → 𝒪_X` be two maps, `v` injective. Then `u(e) v(e') = v(e) u(e')`. -/
lemma app_mul_comm (u v : E ⟶ unitModule X) [Mono v] {V : X.Opens} (e e' : Γ(E, V)) :
    (show Γ(X, V) from u.app V e) * (show Γ(X, V) from v.app V e') =
      (show Γ(X, V) from v.app V e) * (show Γ(X, V) from u.app V e') := by
  have h₁ : (show Γ(X, V) from v.app V e) • e' = (show Γ(X, V) from v.app V e') • e := by
    apply CohomologyAux.app_injective_of_mono v V
    rw [Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul]
    exact mul_comm (show Γ(X, V) from v.app V e) (show Γ(X, V) from v.app V e')
  have h₂ := congrArg (u.app V) h₁
  rw [Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul] at h₂
  refine Eq.trans (mul_comm _ _) h₂.symm

/-- Let `u, v : E → 𝒪_X` be two maps, `v` injective. Then `u(b) v(b') = v(b) u(b')` for germs. -/
lemma anEval_mul_comm (u v : E ⟶ unitModule X) [Mono v] (x : analyticSpace X)
    (b b' : ((analytification X).obj E).presheaf.stalk x) :
    anEval u x b * anEval v x b' = anEval v x b * anEval u x b' := by
  have hb : b ∈ Submodule.span ((analyticSpace X).presheaf.stalk x) _ :=
    (Modules.span_unitGerm (toScheme X) (Y := X.toLocallyRingedSpace) E x).ge Submodule.mem_top
  have hb' : b' ∈ Submodule.span ((analyticSpace X).presheaf.stalk x) _ :=
    (Modules.span_unitGerm (toScheme X) (Y := X.toLocallyRingedSpace) E x).ge Submodule.mem_top
  induction hb using Submodule.span_induction with
  | zero => simp only [map_zero, zero_mul]
  | add a b _ _ ha hb => simp only [map_add, add_mul, ha, hb]
  | smul r b _ hb => simp only [_root_.map_smul, smul_eq_mul, mul_assoc, hb]
  | mem b hb =>
    obtain ⟨V, hx, e, rfl⟩ := hb
    induction hb' using Submodule.span_induction with
    | zero => simp only [map_zero, mul_zero]
    | add a b _ _ ha hb => simp only [map_add, mul_add, ha, hb]
    | smul r b _ hb => simp only [_root_.map_smul, smul_eq_mul, mul_left_comm _ r, hb]
    | mem b' hb' =>
      obtain ⟨V', hx', e', rfl⟩ := hb'
      change Opens X at V V'
      let W : X.Opens := V ⊓ V'
      have hW : (toScheme X).base x ∈ W := ⟨hx, hx'⟩
      have res : ∀ (w : E ⟶ unitModule X) (V : X.Opens) (hWV : W ≤ V)
          (hx : (toScheme X).base x ∈ V) (e : Γ(E, V)),
          anEval w x (Modules.unitGerm (toScheme X) (Y := X.toLocallyRingedSpace) E e x hx) =
            anGerm (show Γ(X, W) from w.app W (E.presheaf.map (homOfLE hWV).op e)) x hW := by
        intro w V hWV hx e
        rw [anEval_unitGerm w x hx e, ← anGerm_map hWV _ x hW]
        exact congrArg (fun a : Γ(X, W) ↦ anGerm a x hW)
          (congr($(w.mapPresheaf.naturality (homOfLE hWV).op) e)).symm
      have hV : W ≤ V := inf_le_left
      have hV' : W ≤ V' := inf_le_right
      rw [res u V hV hx e, res v V' hV' hx' e', res v V hV hx e, res u V' hV' hx' e', anGerm,
          anGerm,
        anGerm, anGerm, ← map_mul, ← map_mul, ← map_mul, ← map_mul, app_mul_comm]

end AnalyticGluing

end SGA.SGA1.ExposeXII
