/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.ModulesBaseChange
import SGA.Foundations.Analytic.ModulesStalkFree
import SGA.Foundations.CommAlg.FlatSurjectiveBaseChange

/-!
# The base change morphism along closed embeddings is an isomorphism

For a commutative square of locally ringed spaces
```
X' --i'--> P'
|φX        |φP
v          v
X  --i-->  P
```
the base change morphism `φP^* (i_* F) ⟶ i'_* (φX^* F)` of `ModulesBaseChange.lean` is an
isomorphism when `i`, `i'` are closed embeddings with surjective stalk maps, `φP⁻¹(i(X)) ⊆ i'(X')`,
`φX` is flat on stalks, `𝔪_{P,φP x'} 𝒪_{P',x'} = 𝔪_{P',x'}` and the stalks of `P'` are noetherian
(`LocallyRingedSpace.Modules.isIso_baseChangeMap_of_isClosedEmbedding`). This is
`(i_* F)^an ≅ i^an_* F^an` (Serre, *GAGA*, §3, prop. 10; SGA 1 XII.4), for any `𝒪_X`-module `F`.

The proof is stalkwise. Stalks of a direct image along an inducing map are the stalks of the
module (`pushforwardStalkAddEquiv`, semilinear over the stalk map), and vanish off a closed image
(`subsingleton_pushforward_stalk`). The stalk formula `(f^* M)_x ≅ 𝒪_{X,x} ⊗ M_{f x}` is compatible
with the unit of `f^* ⊣ f_*` (`pullbackStalkLinearEquiv_germ_unit`). At `x' = i'(y)` the stalk of
the base change morphism becomes `A' ⊗_A F_q → B' ⊗_B F_q`, `a ⊗ s ↦ i'^#(a) ⊗ s`, which is
bijective since `B' = A' ⊗_A B` (`RingHom.ker_eq_map_ker_of_flat`,
`TensorProduct.bijective_of_tmul_eq_of_ker_le`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory Limits Opposite TopologicalSpace TensorProduct

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

section Stalks

variable {X Y : LocallyRingedSpace.{u}}

/-- The stalk formula for inverse images is compatible with the unit of `f^* ⊣ f_*`: the germ at
`x` of the image of a section `s` of `M` under `M ⟶ f_* f^* M` is `1 ⊗ s_{f x}`. -/
lemma pullbackStalkLinearEquiv_germ_unit (f : X ⟶ Y) (M : Y.Modules) (x : X) (V : Opens Y)
    (hx : f.base x ∈ V) (s : M.val.obj (op V)) :
    letI := (f.stalkMap x).hom.toAlgebra
    pullbackStalkLinearEquiv x f M
      (((pullback f).obj M).presheaf.germ ((Opens.map f.base).obj V) x hx
        (((pullbackPushforwardAdjunction f).unit.app M).val.app (op V) s)) =
      (1 : X.presheaf.stalk x) ⊗ₜ[Y.presheaf.stalk (f.base x)]
        M.presheaf.germ V (f.base x) hx s :=
  congrArg (fun φ ↦ φ.val.app (op V) s ⟨hx⟩)
    (Adjunction.unit_leftAdjointUniq_hom_app
      (((pullbackPushforwardAdjunction f).comp (stalkSkyscraperAdjunction x)).ofNatIsoRight
        (pushforwardSkyscraperNatIso x f))
      ((stalkSkyscraperAdjunction (f.base x)).comp
        (ModuleCat.extendRestrictScalarsAdj (f.stalkMap x).hom)) M)

/-- The stalk of a direct image `f_* M` at a point `p = f x` is the stalk of `M` at `x`, when the
underlying map of `f` is inducing (`TopCat.Presheaf.stalkPushforward`). -/
def pushforwardStalkAddEquiv (f : X ⟶ Y) (hf : Topology.IsInducing f.base) (M : X.Modules)
    (x : X) (p : Y) (hp : f.base x = p) :
    ((pushforward f).obj M).presheaf.stalk p ≃+ M.presheaf.stalk x := by
  subst hp
  haveI := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing AddCommGrpCat hf
    M.presheaf x
  exact (asIso (M.presheaf.stalkPushforward AddCommGrpCat f.base x)).addCommGroupIsoToAddEquiv

/-- If `f x = p ∈ V`, then `x ∈ f⁻¹ V`. -/
lemma mem_map_obj_of_eq {f : X ⟶ Y} {x : X} {p : Y} (hp : f.base x = p) {V : Opens Y}
    (hV : p ∈ V) : x ∈ (Opens.map f.base).obj V := by
  subst hp
  exact hV

lemma pushforwardStalkAddEquiv_germ (f : X ⟶ Y) (hf : Topology.IsInducing f.base)
    (M : X.Modules) (x : X) (p : Y) (hp : f.base x = p) (V : Opens Y) (hV : p ∈ V)
    (s : ((pushforward f).obj M).val.obj (op V)) :
    pushforwardStalkAddEquiv f hf M x p hp (((pushforward f).obj M).presheaf.germ V p hV s) =
      M.presheaf.germ ((Opens.map f.base).obj V) x (mem_map_obj_of_eq hp hV) s := by
  subst hp
  exact TopCat.Presheaf.stalkPushforward_germ_apply AddCommGrpCat f.base M.presheaf V x hV s

/-- `pushforwardStalkAddEquiv` is semilinear over any ring map `𝒪_{Y,p} → 𝒪_{X,x}` that is
compatible with `f^♯` on germs (e.g. the stalk map of `f`). -/
lemma pushforwardStalkAddEquiv_smul (f : X ⟶ Y) (hf : Topology.IsInducing f.base)
    (M : X.Modules) (x : X) (p : Y) (hp : f.base x = p)
    (h : Y.presheaf.stalk p →+* X.presheaf.stalk x)
    (hh : ∀ (V : Opens Y) (hV : p ∈ V) (r : Y.presheaf.obj (op V)),
      h (Y.presheaf.germ V p hV r) =
        X.presheaf.germ ((Opens.map f.base).obj V) x (mem_map_obj_of_eq hp hV) (f.c.app (op V) r))
    (r : Y.presheaf.stalk p) (t : ((pushforward f).obj M).presheaf.stalk p) :
    pushforwardStalkAddEquiv f hf M x p hp (r • t) =
      h r • pushforwardStalkAddEquiv f hf M x p hp t := by
  obtain ⟨U, hpU, r, rfl⟩ := Y.presheaf.exists_germ_eq r
  obtain ⟨V, hVU, hpV, t, rfl⟩ := ((pushforward f).obj M).presheaf.exists_le_germ_eq t hpU
  rw [← Y.presheaf.germ_res_apply (homOfLE hVU) p hpV r, ← germ_smul,
    pushforwardStalkAddEquiv_germ, pushforwardStalkAddEquiv_germ, hh]
  exact germ_smul M x _ _ _ _

/-- The stalks of a direct image along a morphism with closed image vanish off the image. -/
lemma subsingleton_pushforward_stalk (f : X ⟶ Y) (hf : IsClosed (Set.range f.base))
    (M : X.Modules) (p : Y) (hp : p ∉ Set.range f.base) :
    Subsingleton (((pushforward f).obj M).presheaf.stalk p) := by
  refine ⟨fun a b ↦ ?_⟩
  suffices H : ∀ t : ((pushforward f).obj M).presheaf.stalk p, t = 0 by rw [H a, H b]
  intro t
  obtain ⟨V, hpV, t, rfl⟩ := ((pushforward f).obj M).presheaf.exists_germ_eq t
  let W : Opens Y := V ⊓ ⟨(Set.range f.base)ᶜ, hf.isOpen_compl⟩
  have hpW : p ∈ W := ⟨hpV, hp⟩
  rw [← ((pushforward f).obj M).presheaf.germ_res_apply (homOfLE inf_le_left : W ⟶ V) p hpW t]
  have hW : (Opens.map f.base).obj W = ⊥ := by
    ext z
    simp only [Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
    exact fun hz ↦ hz.2 ⟨z, rfl⟩
  have hz : IsZero (M.toAbSheaf.obj.obj (op ((Opens.map f.base).obj W))) :=
    (TopCat.Sheaf.isTerminalOfEqEmpty M.toAbSheaf hW).isZero
  have h0 : ((pushforward f).obj M).presheaf.map (homOfLE inf_le_left : W ⟶ V).op t = 0 :=
    @Subsingleton.elim _ (AddCommGrpCat.subsingleton_of_isZero hz) _ _
  rw [h0, map_zero]

/-- `stalkSpecializes` along an equality of points is surjective. -/
lemma surjective_stalkSpecializes_of_eq {T : TopCat.{u}} (F : T.Presheaf CommRingCat.{u})
    {a b : T} (hab : a = b) :
    Function.Surjective (F.stalkSpecializes (specializes_of_eq hab)).hom := by
  subst hab
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  exact Function.surjective_id

end Stalks

section BaseChange

variable {X P X' P' : LocallyRingedSpace.{u}} {i : X ⟶ P} {φX : X' ⟶ X} {φP : P' ⟶ P}
  {i' : X' ⟶ P'} (w : i' ≫ φP = φX ≫ i)

/-- On the germ at `x'` of the image of a section `s` of `i_* F` under the unit of
`φP^* ⊣ φP_*`, the stalk of the base change morphism is the germ of its adjoint applied to `s`. -/
lemma stalkMap_baseChangeMap_germ_unit (F : X.Modules) (x' : P') (V : Opens P)
    (hx' : φP.base x' ∈ V)
    (s : ((pushforward i).obj F).val.obj (op V)) :
    stalkMap (baseChangeMap w F) x'
      (((pullback φP).obj ((pushforward i).obj F)).presheaf.germ ((Opens.map φP.base).obj V) x'
        hx' (((pullbackPushforwardAdjunction φP).unit.app ((pushforward i).obj F)).val.app
          (op V) s)) =
      ((pushforward i').obj ((pullback φX).obj F)).presheaf.germ ((Opens.map φP.base).obj V) x'
        hx' ((baseChangeAdjoint w F).val.app (op V) s) := by
  rw [stalkMap_germ]
  exact congrArg _ (congrArg (fun φ ↦ φ.val.app (op V) s)
    (unit_comp_pushforward_map_baseChangeMap w F))

/-- At a point `i'(y)`, the stalk of the base change morphism is bijective: it is
`A' ⊗_A F_q → B' ⊗_B F_q` for `A = 𝒪_{P,i q}`, `B = 𝒪_{X,q}`, `A' = 𝒪_{P',i' y}`,
`B' = 𝒪_{X',y}`, `q = φX y`, and `B' = A' ⊗_A B`. -/
theorem bijective_stalkMap_baseChangeMap_apply (hi : Topology.IsInducing i.base)
    (hi' : Topology.IsInducing i'.base)
    (hi_surj : ∀ x, Function.Surjective (i.stalkMap x).hom)
    (hi'_surj : ∀ x, Function.Surjective (i'.stalkMap x).hom)
    (hφX_flat : ∀ x, (φX.stalkMap x).hom.Flat)
    (hφP_max : ∀ x, (IsLocalRing.maximalIdeal _).map (φP.stalkMap x).hom =
      IsLocalRing.maximalIdeal (P'.presheaf.stalk x))
    (hP' : ∀ x, IsNoetherianRing (P'.presheaf.stalk x)) (F : X.Modules) (y : X') :
    Function.Bijective (stalkMap (baseChangeMap w F) (i'.base y)) := by
  set x' := i'.base y with hx'
  set q := φX.base y with hq
  have hp : i.base q = φP.base x' := (congrArg (fun f : X' ⟶ P ↦ f.base y) w).symm
  let _ := (φP.stalkMap x').hom.toAlgebra
  let _ := (φX.stalkMap y).hom.toAlgebra
  -- the ring maps `h : A → B` and `g : A' → B'`
  let h : P.presheaf.stalk (φP.base x') →+* X.presheaf.stalk q :=
    (P.presheaf.stalkSpecializes (specializes_of_eq hp) ≫ i.stalkMap q).hom
  let g : P'.presheaf.stalk x' →+* X'.presheaf.stalk y := (i'.stalkMap y).hom
  have hh_germ : ∀ (V : Opens P) (hV : φP.base x' ∈ V) (r : P.presheaf.obj (op V)),
      h (P.presheaf.germ V _ hV r) = X.presheaf.germ ((Opens.map i.base).obj V) q
        (mem_map_obj_of_eq hp hV) (i.c.app (op V) r) := by
    intro V hV r
    change (i.stalkMap q).hom ((P.presheaf.stalkSpecializes (specializes_of_eq hp)).hom
      (P.presheaf.germ V _ hV r)) = _
    rw [TopCat.Presheaf.germ_stalkSpecializes_apply]
    exact LocallyRingedSpace.stalkMap_germ_apply i V q _ r
  have hsq : φP.stalkMap x' ≫ i'.stalkMap y =
      (P.presheaf.stalkSpecializes (specializes_of_eq hp) ≫ i.stalkMap q) ≫ φX.stalkMap y := by
    rw [← LocallyRingedSpace.stalkMap_comp, LocallyRingedSpace.stalkMap_congr_hom _ _ w,
      LocallyRingedSpace.stalkMap_comp, Category.assoc]
  have hcomm : ∀ a, g (algebraMap _ _ a) = algebraMap _ _ (h a) := fun a ↦
    congrArg (fun φ ↦ φ.hom a) hsq
  have hh : Function.Surjective h :=
    (hi_surj q).comp (surjective_stalkSpecializes_of_eq P.presheaf hp)
  have hg : Function.Surjective g := hi'_surj y
  have hker : RingHom.ker g ≤ (RingHom.ker h).map (algebraMap _ _) := by
    have := hP' x'
    exact (RingHom.ker_eq_map_ker_of_flat (u := (φP.stalkMap x').hom)
      (v := (φX.stalkMap y).hom) (RingHom.ext hcomm) hh hg (hφX_flat y) (hφP_max x')).le
  -- the identifications of stalks
  let G := (pushforward i).obj F
  let N := (pullback φX).obj F
  let e₁ := pullbackStalkLinearEquiv x' φP G
  let e₂ := pushforwardStalkAddEquiv i hi F q (φP.base x') hp
  let e₃ := pushforwardStalkAddEquiv i' hi' N y x' rfl
  let e₄ := pullbackStalkLinearEquiv y φX F
  let β := stalkMap (baseChangeMap w F) x'
  have he₂ : ∀ (a : P.presheaf.stalk (φP.base x')) m, e₂ (a • m) = h a • e₂ m :=
    pushforwardStalkAddEquiv_smul i hi F q _ hp h hh_germ
  have he₃ : ∀ (a : P'.presheaf.stalk x') m, e₃ (a • m) = g a • e₃ m :=
    pushforwardStalkAddEquiv_smul i' hi' N y x' rfl g
      (fun V hV r ↦ LocallyRingedSpace.stalkMap_germ_apply i' V y hV r)
  let f := e₄.toAddMonoidHom.comp (e₃.toAddMonoidHom.comp
    (β.toAddMonoidHom.comp e₁.symm.toAddMonoidHom))
  have hf₁ : ∀ m, f (1 ⊗ₜ m) = 1 ⊗ₜ e₂ m := by
    intro m
    obtain ⟨V, hV, s, rfl⟩ := G.presheaf.exists_germ_eq m
    have h₁ := pullbackStalkLinearEquiv_germ_unit φP G x' V hV s
    rw [← LinearEquiv.eq_symm_apply] at h₁
    change e₄ (e₃ (β (e₁.symm _))) = _
    rw [← h₁]
    change e₄ (e₃ (stalkMap (baseChangeMap w F) x' _)) = _
    rw [stalkMap_baseChangeMap_germ_unit, pushforwardStalkAddEquiv_germ,
      baseChangeAdjoint_val_app]
    erw [TopCat.Presheaf.germ_res_apply]
    rw [pullbackStalkLinearEquiv_germ_unit, pushforwardStalkAddEquiv_germ]
  have hf : ∀ a m, f (a ⊗ₜ m) = g a ⊗ₜ e₂ m := by
    intro a m
    have : a ⊗ₜ[P.presheaf.stalk (φP.base x')] m = a • (1 ⊗ₜ m) := by
      rw [smul_tmul', smul_eq_mul, mul_one]
    rw [this]
    change e₄ (e₃ (β (e₁.symm (a • _)))) = _
    rw [map_smul, map_smul, he₃, map_smul]
    change g a • f (1 ⊗ₜ m) = _
    rw [hf₁, smul_tmul', smul_eq_mul, mul_one]
  have hbij := TensorProduct.bijective_of_tmul_eq_of_ker_le hcomm hh hg hker e₂ he₂ f hf
  have hβ : (β : _ → _) = e₃.symm ∘ e₄.symm ∘ f ∘ e₁ := by
    funext z
    change β z = e₃.symm (e₄.symm (e₄ (e₃ (β (e₁.symm (e₁ z))))))
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
  change Function.Bijective β
  rw [hβ]
  exact e₃.symm.bijective.comp (e₄.symm.bijective.comp (hbij.comp e₁.bijective))

/-- Off the image of `i'`, both stalks of the base change morphism vanish. -/
theorem bijective_stalkMap_baseChangeMap_of_notMem_range (hi : IsClosed (Set.range i.base))
    (hi' : IsClosed (Set.range i'.base))
    (hrange : ∀ x', φP.base x' ∈ Set.range i.base → x' ∈ Set.range i'.base)
    (F : X.Modules) (x' : P') (hx' : x' ∉ Set.range i'.base) :
    Function.Bijective (stalkMap (baseChangeMap w F) x') := by
  have hS₀ := subsingleton_pushforward_stalk i hi F (φP.base x') (fun h ↦ hx' (hrange x' h))
  have hT := subsingleton_pushforward_stalk i' hi' ((pullback φX).obj F) x' hx'
  let _ := (φP.stalkMap x').hom.toAlgebra
  have hS : Subsingleton (((pullback φP).obj ((pushforward i).obj F)).presheaf.stalk x') := by
    have H : ∀ z : P'.presheaf.stalk x' ⊗[P.presheaf.stalk (φP.base x')]
        ((pushforward i).obj F).presheaf.stalk (φP.base x'), z = 0 := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => rfl
      | tmul a m => rw [Subsingleton.elim m 0, tmul_zero]
      | add x y hx hy => rw [hx, hy, add_zero]
    refine ⟨fun a b ↦ (pullbackStalkLinearEquiv x' φP _).injective ?_⟩
    rw [H (pullbackStalkLinearEquiv x' φP _ a), H (pullbackStalkLinearEquiv x' φP _ b)]
  exact ⟨fun a b _ ↦ Subsingleton.elim a b, fun t ↦ ⟨0, Subsingleton.elim _ _⟩⟩

/-- Serre, *GAGA*, §3, prop. 10 (`(i_* F)^an ≅ i^an_* F^an`), for a commutative square
`i' ≫ φP = φX ≫ i` of locally ringed spaces: the base change morphism
`φP^* (i_* F) ⟶ i'_* (φX^* F)` is an isomorphism for every `𝒪_X`-module `F` when `i`, `i'` are
closed embeddings with surjective stalk maps, `φP⁻¹(i(X)) ⊆ i'(X')`, `φX` is flat on stalks,
`𝔪_{P,φP x'} 𝒪_{P',x'} = 𝔪_{P',x'}` and the stalks of `P'` are noetherian. These hold for `i` a
closed immersion of `ℂ`-schemes, `i' = i^an` and `φX`, `φP` the comparison morphisms
`X^an → X`, `P^an → P`. -/
theorem isIso_baseChangeMap_of_isClosedEmbedding
    (hi : Topology.IsClosedEmbedding i.base) (hi' : Topology.IsClosedEmbedding i'.base)
    (hrange : ∀ x', φP.base x' ∈ Set.range i.base → x' ∈ Set.range i'.base)
    (hi_surj : ∀ x, Function.Surjective (i.stalkMap x).hom)
    (hi'_surj : ∀ x, Function.Surjective (i'.stalkMap x).hom)
    (hφX_flat : ∀ x, (φX.stalkMap x).hom.Flat)
    (hφP_max : ∀ x, (IsLocalRing.maximalIdeal _).map (φP.stalkMap x).hom =
      IsLocalRing.maximalIdeal (P'.presheaf.stalk x))
    (hP' : ∀ x, IsNoetherianRing (P'.presheaf.stalk x)) (F : X.Modules) :
    IsIso (baseChangeMap w F) := by
  have hbij : ∀ x', Function.Bijective (stalkMap (baseChangeMap w F) x') := by
    intro x'
    by_cases hx' : x' ∈ Set.range i'.base
    · obtain ⟨y, rfl⟩ := hx'
      exact bijective_stalkMap_baseChangeMap_apply w hi.isInducing hi'.isInducing hi_surj
        hi'_surj hφX_flat hφP_max hP' F y
    · exact bijective_stalkMap_baseChangeMap_of_notMem_range w hi.isClosed_range
        hi'.isClosed_range hrange F x' hx'
  have : Mono (baseChangeMap w F) := (mono_iff_stalkFunctor_map_mono _).2 fun x' ↦
    (ModuleCat.mono_iff_injective _).2 (hbij x').1
  have : Epi (baseChangeMap w F) := (epi_iff_stalkFunctor_map_epi _).2 fun x' ↦
    (ModuleCat.epi_iff_surjective _).2 (hbij x').2
  exact isIso_of_mono_of_epi _

end BaseChange

end AlgebraicGeometry.LocallyRingedSpace.Modules
