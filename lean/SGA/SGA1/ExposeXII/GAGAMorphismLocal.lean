/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGAProperEssSurj

/-!
# SGA 1, Exposé XII, 4.5: functions pulled back along an analytic morphism are algebraic

Let `X` be proper over `ℂ`, `Y` a noetherian scheme and `h : X^an → Y` any morphism of locally ringed
spaces. We prove, from XII.4.4:

* `exists_opens_of_base_mem`: for `V ⊆ Y` open and `x` with `h(x) ∈ V`, there is an open `U ⊆ X`
  containing the image of `x` such that `h` maps `U^an` to `V`;
* `exists_section`: for a function `s` on `V`, there is moreover a function `s'` on `U` such that
  `h^♯ s = s'` on `U^an`.

Idea: there are a coherent `M` on `Y` and two maps `σ, τ : M → 𝒪_Y` such that `σ` is an isomorphism on
`V` and `τ = s σ` there. By XII.4.4, `h^* M` is `G^an` for a coherent `G`, and `h^* σ`, `h^* τ` come from
maps `σ', τ' : G → 𝒪_X`. So `h^♯ s = τ'/σ'` is algebraic. For the first point, do the same with the
ideal of `Y ∖ V`. No product of analytic spaces is used.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry CohomologyAux IsLocalRing
open Stacks.AlgebraicGeometry.IdealPowerColimit

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

variable {T Y : LocallyRingedSpace.{0}} (f : T ⟶ Y) {M : Y.Modules}
  (w : M ⟶ SheafOfModules.unit Y.ringCatSheaf)

/-- The value at `x` of a germ of `f^* M`, under `w : M → 𝒪_Y`. -/
def pullbackEval (x : T) : ((pullback f).obj M).presheaf.stalk x
    →ₗ[T.presheaf.stalk x] T.presheaf.stalk x :=
  (stalkUnitLinearEquiv x).toLinearMap ∘ₗ
    stalkMap ((pullback f).map w ≫ (pullbackObjUnitIso f).hom) x

/-- The value of the germ of a section `s` of `M` is the germ of the function `w(s)`. -/
lemma pullbackEval_unitGerm (x : T) {V : Opens Y} (hx : f.base x ∈ V) (s : M.presheaf.obj (op V)) :
    pullbackEval f w x (unitGerm f M s x hx) =
      (f.stalkMap x).hom (Y.presheaf.germ V (f.base x) hx (w.val.app (op V) s)) := by
  have h := congrArg (fun k ↦ k.hom (unitGerm f M s x hx))
    ((stalkFunctor x).map_comp ((pullback f).map w) (pullbackObjUnitIso f).hom)
  refine (congrArg (stalkUnitLinearEquiv x) h).trans ?_
  refine (congrArg (fun z ↦ stalkUnitLinearEquiv x (stalkMap (pullbackObjUnitIso f).hom x z))
    (stalkMap_pullback_unitGerm f w s x hx)).trans ?_
  exact stalkUnit_pullbackObjUnitIso_unitGerm f (V := V) (w.val.app (op V) s) x hx

/-- If all the germs at `f x` of functions `w(s)` lie in an ideal `J` of the local ring at `x`, so do
all values. -/
lemma pullbackEval_mem (x : T) (J : Ideal (T.presheaf.stalk x))
    (H : ∀ (V : Opens Y) (hx : f.base x ∈ V) (s : M.presheaf.obj (op V)),
      (f.stalkMap x).hom (Y.presheaf.germ V (f.base x) hx (w.val.app (op V) s)) ∈ J)
    (b : ((pullback f).obj M).presheaf.stalk x) : pullbackEval f w x b ∈ J := by
  have hb : b ∈ Submodule.span (T.presheaf.stalk x) _ :=
    (span_unitGerm f M x).ge Submodule.mem_top
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨V, hx, s, rfl⟩ := hb
    rw [pullbackEval_unitGerm]
    exact H V hx s
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r b _ hb => rw [_root_.map_smul]; exact Submodule.smul_mem _ _ hb

omit f w in
lemma stalkMap_id_apply {N : T.Modules} (x : T) (t : N.presheaf.stalk x) :
    stalkMap (𝟙 N) x t = t :=
  congrArg (fun k ↦ k.hom t) ((stalkFunctor x).map_id N)

end AlgebraicGeometry.LocallyRingedSpace.Modules

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

open LocallyRingedSpace Modules

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))]

/-- **Algebraization of a finite set of maps `h^* M → 𝒪_{X^an}`**: by XII.4.4, `h^* M` is `G^an` for a
coherent `G`, and the maps `h^* S`, `S : M → 𝒪_Y`, come from maps `G → 𝒪_X`. -/
lemma exists_algebraization {Y : LocallyRingedSpace.{0}} (h : analyticSpace X ⟶ Y) (M : Y.Modules)
    [M.IsFinitePresentation] : ∃ (G : X.Modules) (_ : G.IsCoherent)
      (e : (analytification X).obj G ≅ (pullback h).obj M),
        ∀ S : M ⟶ SheafOfModules.unit Y.ringCatSheaf, ∃ S' : G ⟶ unitModule X,
          ∀ (x : analyticSpace X) (b : ((analytification X).obj G).presheaf.stalk x),
            anEval S' x b = pullbackEval h S x (stalkMap e.hom x b) := by
  obtain ⟨G, hG, ⟨e⟩⟩ := allAlgebraic_of_isProper X _ (isFinitePresentation_pullback h M)
  refine ⟨G, hG, e, fun S ↦ ?_⟩
  obtain ⟨S', hS'⟩ := (bijective_analytification_map_of_isProper X G (unitModule X)).2
    (e.hom ≫ ((pullback h).map S ≫ (pullbackObjUnitIso h).hom) ≫
      (pullbackObjUnitIso (toScheme X)).inv)
  refine ⟨S', fun x b ↦ ?_⟩
  have h₁ : anUnitHom S' = e.hom ≫ ((pullback h).map S ≫ (pullbackObjUnitIso h).hom) := by
    rw [anUnitHom, hS']
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h₂ : stalkMap (anUnitHom S') x b =
      stalkMap ((pullback h).map S ≫ (pullbackObjUnitIso h).hom) x (stalkMap e.hom x b) := by
    rw [h₁, stalkMap_comp_apply]
  exact congrArg (stalkUnitLinearEquiv x) h₂

/-- If some germ of `G^an` at `x` has value `1` under `S' : G → 𝒪_X`, then some section `g` of `G` near
the image of `x` has an invertible value there. -/
lemma exists_isUnit_app {G : X.Modules} (S' : G ⟶ unitModule X) (x : analyticSpace X)
    (b : ((analytification X).obj G).presheaf.stalk x) (hb : anEval S' x b = 1) :
    ∃ (W : X.Opens) (_ : (toScheme X).base x ∈ W) (g : Γ(G, W)),
      IsUnit (show Γ(X, W) from S'.app W g) := by
  by_contra hcon
  push Not at hcon
  have hmem : anEval S' x b ∈ maximalIdeal ((analyticSpace X).presheaf.stalk x) := by
    refine pullbackEval_mem (toScheme X) (Y := X.toLocallyRingedSpace) S' x _
      (fun V hx s ↦ ?_) b
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have hu' : IsUnit (X.presheaf.germ V _ hx (show Γ(X, V) from S'.app V s)) :=
      (isUnit_map_iff ((toScheme X).stalkMap x).hom _).mp hu
    let r : Γ(X, V) := S'.app V s
    have hr : (toScheme X).base x ∈ X.basicOpen r := (Scheme.mem_basicOpen _ _ _ hx).mpr hu'
    have hle : X.basicOpen r ≤ V := X.basicOpen_le r
    refine hcon (X.basicOpen r) hr (G.presheaf.map (homOfLE hle).op s) ?_
    have hn : (show Γ(X, X.basicOpen r) from S'.app _ (G.presheaf.map (homOfLE hle).op s)) =
        X.presheaf.map (homOfLE hle).op r :=
      congr($(S'.mapPresheaf.naturality (homOfLE hle).op) s)
    rw [hn]
    exact RingedSpace.isUnit_res_basicOpen X.toRingedSpace r
  rw [hb] at hmem
  exact (Ideal.ne_top_iff_one _).mp (maximalIdeal.isMaximal _).ne_top hmem

variable {Y : Scheme.{0}} [AlgebraicGeometry.IsNoetherian Y] (h : analyticSpace X ⟶ Y.toLocallyRingedSpace)

omit [AlgebraicGeometry.IsNoetherian Y] [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))] in
/-- Coherent modules on a locally noetherian scheme are of finite presentation. -/
lemma isFinitePresentation_of_coherent {Y : Scheme.{0}} [IsLocallyNoetherian Y] (F : Y.Modules)
    (hF : F.IsCoherent) : F.IsFinitePresentation := by
  have := Scheme.Modules.IsCoherent.isQuasicoherent (M := F)
  have := Scheme.Modules.IsCoherent.isFiniteType (M := F)
  exact (Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_iff_isFinitePresentation F).mp
    (Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_of_isQuasicoherent_of_isFiniteType F)

/-- For `V ⊆ Y` open and `x ∈ X^an` with `h(x) ∈ V`, some open `U ⊆ X` around the image of `x` is such
that `h` maps all points of `U^an` to `V`. -/
theorem exists_opens_of_base_mem (V : Y.Opens) (x : analyticSpace X)
    (hx : h.base x ∈ V) : ∃ U : X.Opens, (toScheme X).base x ∈ U ∧
      ∀ x' : analyticSpace X, (toScheme X).base x' ∈ U → h.base x' ∈ V := by
  let I : Y.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal ⟨(V : Set Y)ᶜ,
    V.2.isClosed_compl⟩
  have hI : (I.support : Set Y) = (V : Set Y)ᶜ := by
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hc : (idealPow I 1).IsCoherent := isCoherent_idealPow I 1
  have hfp : (idealPow I 1).IsFinitePresentation := isFinitePresentation_of_coherent _ hc
  have hfp' : SheafOfModules.IsFinitePresentation.{0}
      (R := Y.toLocallyRingedSpace.ringCatSheaf) (idealPow I 1) := hfp
  obtain ⟨G, hG, e, he⟩ := @exists_algebraization X _ _ Y.toLocallyRingedSpace h (idealPow I 1) hfp'
  obtain ⟨S', hS'⟩ := he (powι I 1)
  -- near `x`, the ideal contains `1`
  obtain ⟨_, ⟨O, hO, rfl⟩, hxO, hOV⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (show h.base x ∈ (V : Set Y) from hx) V.2
  have hOtop : I.ideal ⟨O, hO⟩ = ⊤ :=
    Stacks.AlgebraicGeometry.IdealPower.ideal_eq_top_of_disjoint_support I (V := ⟨O, hO⟩)
      (by rw [hI]; exact Set.disjoint_left.mpr fun z hz hz' ↦ hz' (hOV hz))
  have hO1 := obj_idealPow_affineOpen I 1 ⟨O, hO⟩
  rw [hOtop, pow_one] at hO1
  let m : Γ(idealPow I 1, O) := ⟨(1 : Γ(Y, O)), hO1.ge (Submodule.mem_top)⟩
  have hb : pullbackEval h (powι I 1) x (unitGerm h (Y := Y.toLocallyRingedSpace)
      (idealPow I 1) m x hxO) = 1 := by
    rw [pullbackEval_unitGerm]
    have : (h.stalkMap x).hom (Y.presheaf.germ O _ hxO (1 : Γ(Y, O))) = 1 := by
      rw [map_one, map_one]
    exact this
  obtain ⟨W, hxW, g, hg⟩ := exists_isUnit_app S' x
    (stalkMap e.inv x (unitGerm h (Y := Y.toLocallyRingedSpace) (idealPow I 1) m x hxO)) (by
      rw [hS', ← stalkMap_comp_apply, e.inv_hom_id]
      refine Eq.trans ?_ hb
      exact congrArg _ (stalkMap_id_apply x _))
  refine ⟨W, hxW, fun x' hx' ↦ ?_⟩
  by_contra hV
  have hsup : h.base x' ∈ I.support := by
    have : h.base x' ∈ (I.support : Set Y) := by rw [hI]; exact hV
    exact this
  have hval := anEval_unitGerm S' x' hx' g
  rw [hS'] at hval
  have hmem : pullbackEval h (powι I 1) x' (stalkMap e.hom x' (unitGerm (toScheme X)
      (Y := X.toLocallyRingedSpace) G g x' hx')) ∈
        maximalIdeal ((analyticSpace X).presheaf.stalk x') := by
    refine pullbackEval_mem h (Y := Y.toLocallyRingedSpace) (powι I 1) x' _ (fun V' hV' s ↦ ?_) _
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨_, ⟨O', hO', rfl⟩, hxO', hOV'⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
      (show h.base x' ∈ ((show Y.Opens from V') : Set Y) from hV') (show Y.Opens from V').2
    have hOV'' : O' ≤ (show Y.Opens from V') := hOV'
    let s' : Γ(idealPow I 1, O') := (idealPow I 1).presheaf.map (homOfLE hOV'').op s
    have hs' : (show Γ(Y, O') from (powι I 1).app O' s') ∈ I.ideal ⟨O', hO'⟩ := by
      have := obj_idealPow_affineOpen I 1 ⟨O', hO'⟩
      rw [pow_one] at this
      exact this.le s'.2
    have hzero := (Scheme.IdealSheafData.mem_support_iff_of_mem (I := I) (U := ⟨O', hO'⟩)
      hxO').mp hsup
    rw [Scheme.mem_zeroLocus_iff] at hzero
    refine hzero _ hs' ((Scheme.mem_basicOpen _ _ _ hxO').mpr ?_)
    have hu' : IsUnit (Y.presheaf.germ V' _ hV' (show Γ(Y, V') from (powι I 1).app V' s)) :=
      (isUnit_map_iff (h.stalkMap x').hom _).mp hu
    have hn : (show Γ(Y, O') from (powι I 1).app O' s') =
        Y.presheaf.map (homOfLE hOV'').op (show Γ(Y, V') from (powι I 1).app V' s) :=
      congr($((powι I 1).mapPresheaf.naturality (homOfLE hOV'').op) s)
    rw [hn, TopCat.Presheaf.germ_res_apply]
    exact hu'
  rw [hval, mem_maximalIdeal, mem_nonunits_iff] at hmem
  exact hmem ((hg.map (X.presheaf.germ W _ hx').hom).map ((toScheme X).stalkMap x').hom)

/-- For a function `s` on `V ⊆ Y` open and `x ∈ X^an` with `h(x) ∈ V`, the function `h^♯ s` is algebraic
near the image of `x`. -/
theorem exists_section (V : Y.Opens) (s : Γ(Y, V)) (x : analyticSpace X)
    (hx : h.base x ∈ V) : ∃ (U : X.Opens) (_ : (toScheme X).base x ∈ U) (s' : Γ(X, U)),
      ∀ (x' : analyticSpace X) (hx' : (toScheme X).base x' ∈ U) (hV : h.base x' ∈ V),
        anGerm s' x' hx' = (h.stalkMap x').hom (Y.presheaf.germ V _ hV s) := by
  let M := mulMod (unitModule Y) V s
  let S : M ⟶ unitModule Y := mulS (unitModule Y) V s
  let T : M ⟶ unitModule Y := mulT (unitModule Y) V s
  have hc : M.IsCoherent := isCoherent_mulMod (unitModule Y) V s
  have hfp' : SheafOfModules.IsFinitePresentation.{0}
      (R := Y.toLocallyRingedSpace.ringCatSheaf) M := isFinitePresentation_of_coherent _ hc
  obtain ⟨G, hG, e, he⟩ := @exists_algebraization X _ _ Y.toLocallyRingedSpace h M hfp'
  obtain ⟨S', hS'⟩ := he S
  obtain ⟨T', hT'⟩ := he T
  -- `T = s S`
  have hTS : ∀ (x' : analyticSpace X) (hV : h.base x' ∈ V)
      (b : ((pullback h).obj M).presheaf.stalk x'), pullbackEval h T x' b =
        (h.stalkMap x').hom (Y.presheaf.germ V _ hV s) * pullbackEval h S x' b := by
    intro x' hV b
    have hb : b ∈ Submodule.span ((analyticSpace X).presheaf.stalk x') _ :=
      (span_unitGerm h (Y := Y.toLocallyRingedSpace) M x').ge Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨V', hV', m, rfl⟩ := hb
      rw [pullbackEval_unitGerm, pullbackEval_unitGerm, ← map_mul]
      refine congrArg (h.stalkMap x').hom ?_
      let O : Y.Opens := V ⊓ V'
      have hOV : O ≤ V := inf_le_left
      have hOV' : O ≤ V' := inf_le_right
      have hxO : h.base x' ∈ O := ⟨hV, hV'⟩
      have hnT : (show Γ(Y, O) from T.app O (M.presheaf.map (homOfLE hOV').op m)) =
          Y.presheaf.map (homOfLE hOV').op (show Γ(Y, V') from T.app V' m) :=
        congr($(T.mapPresheaf.naturality (homOfLE hOV').op) m)
      have hnS : (show Γ(Y, O) from S.app O (M.presheaf.map (homOfLE hOV').op m)) =
          Y.presheaf.map (homOfLE hOV').op (show Γ(Y, V') from S.app V' m) :=
        congr($(S.mapPresheaf.naturality (homOfLE hOV').op) m)
      have hmul : (show Γ(Y, O) from T.app O (M.presheaf.map (homOfLE hOV').op m)) =
          Y.presheaf.map (homOfLE hOV).op s *
            (show Γ(Y, O) from S.app O (M.presheaf.map (homOfLE hOV').op m)) :=
        mulT_app (unitModule Y) V s hOV _
      rw [hnT, hnS] at hmul
      have := congrArg (Y.presheaf.germ O _ hxO) hmul
      rw [map_mul, TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply,
        TopCat.Presheaf.germ_res_apply] at this
      exact this
    | zero => rw [map_zero, map_zero, mul_zero]
    | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, mul_add]
    | smul r b _ hb => rw [_root_.map_smul, _root_.map_smul, hb, smul_eq_mul, smul_eq_mul]; ring
  -- a germ with value `1` under `S`
  obtain ⟨m, hm⟩ := (mulS_app_bijective (unitModule Y) V s (le_refl V)).2
    (show Γ(unitModule Y, V) from (1 : Γ(Y, V)))
  have hb : pullbackEval h S x (unitGerm h (Y := Y.toLocallyRingedSpace) M m x hx) = 1 := by
    rw [pullbackEval_unitGerm]
    have h₁ : (h.stalkMap x).hom (Y.presheaf.germ V _ hx (1 : Γ(Y, V))) = 1 := by
      rw [map_one, map_one]
    refine Eq.trans ?_ h₁
    exact congrArg (fun a : Γ(Y, V) ↦ (h.stalkMap x).hom (Y.presheaf.germ V _ hx a)) hm
  obtain ⟨W, hxW, g, hg⟩ := exists_isUnit_app S' x
    (stalkMap e.inv x (unitGerm h (Y := Y.toLocallyRingedSpace) M m x hx)) (by
      rw [hS', ← stalkMap_comp_apply, e.inv_hom_id]
      refine Eq.trans ?_ hb
      exact congrArg _ (stalkMap_id_apply x _))
  let σ : Γ(X, W) := S'.app W g
  let τ : Γ(X, W) := T'.app W g
  obtain ⟨v, hv⟩ : ∃ v : Γ(X, W), v * σ = 1 := hg.exists_left_inv
  refine ⟨W, hxW, v * τ, fun x' hx' hV ↦ ?_⟩
  have e₁ : anGerm τ x' hx' = (h.stalkMap x').hom (Y.presheaf.germ V _ hV s) * anGerm σ x' hx' := by
    rw [← anEval_unitGerm S' x' hx' g, ← anEval_unitGerm T' x' hx' g, hS', hT', hTS x' hV]
  have e₂ : anGerm (v * τ) x' hx' = anGerm v x' hx' * anGerm τ x' hx' := by
    rw [anGerm, map_mul, map_mul]
    rfl
  have e₃ : anGerm v x' hx' * anGerm σ x' hx' = 1 := by
    have := congrArg (fun a : Γ(X, W) ↦ anGerm a x' hx') hv
    simp only [anGerm, map_mul, map_one] at this
    exact this
  rw [e₂, e₁, mul_left_comm, e₃, mul_one]

end AnalyticGluing

end SGA.SGA1.ExposeXII
