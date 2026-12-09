/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeII.LieStabilizersSheaf


/-!
# SGA 3, Exposé II, 5.3.1 (ii): the normalizer of a good submodule

Let `G` be a very good group functor acting linearly on a good `O`-module `F`, and `E` a family of
submodules `E(T) ⊆ F(T)` stable under restriction.

* `linearNormalizer A E`: the normalizer `Norm_G(E)`, the `g` with `g x ∈ E ↔ x ∈ E` after every
  base change.
* `IsDualSaturated E`: `t d ∈ E(I_T)` implies `d ∈ E(T)`. It holds if `E` is good
  (`isDualSaturated_of_exists`), which is SGA's hypothesis (SGA's footnote: without it the
  statement fails, 6.5.1).
* `val_mem_linearNormalizer_iff`: **5.3.1 (ii)**, `Lie(Norm_G(E)/S) = Norm_{Lie(G/S)}(E)` for `E`
  saturated.
* `isGoodGroup_linearNormalizer`, `veryGoodGroup_linearNormalizer`: `Norm_G(E)` is good and very
  good (SGA: good, very good if `G` is; here `G` is very good).

Only the direction `Lie(Norm_G(E)) ⊆ Norm_{Lie(G)}(E)` uses saturation. The other direction is
the argument of `LinearAction.mem_centralizer_iff_derive`: a point of `G` over `V → I(T)` is the
value of `X` at the section `LieCentralizer.section'` of `I(V) → V`.
-/

universe s t' w v u

open Opposite CategoryTheory SquareZero

namespace SGA.SGA3.ExposeII

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}} [SquareZero O]
  {G : Cᵒᵖ ⥤ GrpCat.{s}}
  {F : PresheafOfModules.{t'} (O ⋙ forget₂ CommRingCat RingCat)}
  (A : LinearAction G F) (E : ∀ T : C, Submodule (O.obj (op T)) (F.obj (op T)))

/-- The normalizer `Norm_G(E)` of a family `E` of submodules of `F`: the `g` such that, after every
base change `V`, `g` maps `F(V)` to itself with `g x ∈ E(V) ↔ x ∈ E(V)`. -/
def linearNormalizer : SubgroupFunctor G where
  obj U :=
    { carrier := {g | ∀ ⦃V : Cᵒᵖ⦄ (f : U ⟶ V) (x : F.obj V),
        A.act V ((G.map f).hom g) x ∈ E V.unop ↔ x ∈ E V.unop}
      mul_mem' {g h} hg hh V f x := by
        rw [_root_.map_mul, _root_.map_mul, Module.End.mul_apply, hg f, hh f]
      one_mem' V f x := by rw [_root_.map_one, _root_.map_one, Module.End.one_apply]
      inv_mem' {g} hg V f x := by
        have e : A.act V ((G.map f).hom g) (A.act V ((G.map f).hom g⁻¹) x) = x := by
          rw [← Module.End.mul_apply, ← _root_.map_mul, ← _root_.map_mul, mul_inv_cancel,
            _root_.map_one, _root_.map_one, Module.End.one_apply]
        rw [← hg f, e] }
  map_mem {U V} i g hg W f x := by
    have := hg (i ≫ f) x
    rwa [Functor.map_comp, GrpCat.hom_comp, MonoidHom.comp_apply] at this

variable {A E}

/-- `E` is saturated in `F`: if `t d` lies in `E(I_T)`, then `d ∈ E(T)`. -/
def IsDualSaturated (E : ∀ T : C, Submodule (O.obj (op T)) (F.obj (op T))) : Prop :=
  ∀ {T : C} (d : F.obj (op T)), t O T • mres O F (ρ O T (O.obj (op T))) d ∈ E (dual O T) → d ∈ E T

/-- If `F` is good and `E` is good (every section of `E` over `I_T` vanishing on `T` is `t z` with
`z ∈ E(T)`), `E` is saturated in `F`. -/
lemma isDualSaturated_of_exists [IsDualSplit O F]
    (hE : ∀ {T : C}, ∀ y ∈ E (dual O T), mres O F (zero O T (O.obj (op T))) y = 0 →
      ∃ z ∈ E T, t O T • mres O F (ρ O T (O.obj (op T))) z = y) : IsDualSaturated E := by
  intro T d hd
  obtain ⟨z, hz, e⟩ := hE _ hd (by rw [mres_smul, res_zero_t, zero_smul])
  have h0 : t O T • mres O F (ρ O T (O.obj (op T))) (d - z) = 0 := by
    rw [map_sub, smul_sub, e, sub_self]
  rw [sub_eq_zero.mp (IsDualSplit.eq_zero (O := O) (F := F) h0)]
  exact hz

section Lie

variable [VeryGoodGroup O G] [IsDualSplit O F]
  (hE : ∀ {T T' : C} (f : T' ⟶ T), ∀ e ∈ E T, F.map f.op e ∈ E T')

/-- If `X ∈ Norm_{Lie(G)}(E)`, then every restriction of `X.val` maps `E` into `E`. -/
lemma act_mem_of_mem_lieNormalizer {T : C} {X : Lie O G T (O.obj (op T))}
    (hX : X ∈ lieNormalizer A E T) {V : Cᵒᵖ} (f : op (dual O T) ⟶ V) {x : F.obj V}
    (hx : x ∈ E V.unop) : A.act V ((G.map f).hom X.val) x ∈ E V.unop := by
  have h₂ := A.act_toDual (Lie.dualRestrict (f.unop ≫ ρ O T (O.obj (op T))) X) (𝟙 V.unop)
    (res O f.unop (t O T)) (by rw [← _root_.map_mul, t_mul_t, map_zero]) x
  simp only [mres_id] at h₂
  have h₄ := LieCentralizer.gres_eq f.unop X
  change A.act V (gres G f.unop X.val) x ∈ _
  rw [h₄]
  change A.act (op V.unop) (gres G (toDual O (𝟙 V.unop) (res O f.unop (t O T)) _) _) x ∈ _
  rw [h₂]
  exact add_mem hx (Submodule.smul_mem _ _ (hX (f.unop ≫ ρ O T _) x hx))

include hE in
/-- **II 5.3.1 (ii)**: if `E` is stable under restriction and saturated (for instance good), the Lie
algebra of `Norm_G(E)` is `Norm_{Lie(G/S)}(E)`: `X ∈ Lie(G/S)(T)` lies in `Lie(Norm_G(E)/S)(T)` if
and only if `X ∈ lieNormalizer A E T`. -/
theorem val_mem_linearNormalizer_iff (hs : IsDualSaturated E) {T : C}
    (X : Lie O G T (O.obj (op T))) :
    X.val ∈ (linearNormalizer A E).obj (op (dual O T)) ↔ X ∈ lieNormalizer A E T := by
  constructor
  · intro h T' f e he
    apply hs
    have h₁ := (h (dualMap O f).op (mres O F (ρ O T' (O.obj (op T'))) e)).mpr (hE _ e he)
    change A.act _ (Lie.dualRestrict f X).val _ ∈ E (dual O T') at h₁
    rw [A.act_val_eq] at h₁
    have h₃ : mres O F (ρ O T' (O.obj (op T'))) e ∈ E (dual O T') :=
      hE (ρ O T' (O.obj (op T'))) e he
    have h₄ := sub_mem h₁ h₃
    rwa [add_sub_cancel_left] at h₄
  · intro h V f x
    refine ⟨fun hx ↦ ?_, fun hx ↦ act_mem_of_mem_lieNormalizer h f hx⟩
    have := act_mem_of_mem_lieNormalizer (neg_mem h) f hx
    rwa [Lie.val_neg, _root_.map_inv, ← Module.End.mul_apply, ← _root_.map_mul, inv_mul_cancel,
      _root_.map_one, Module.End.one_apply] at this

include hE in
/-- The normalizer is saturated in the sense of `isDualSplit_lieModule_subgroupFunctor`. -/
lemma mem_lieNormalizer_of_smul (hs : IsDualSaturated E) {T : C} (z : Lie O G T (O.obj (op T)))
    (h : t O T • Lie.dualRestrict (ρ O T (O.obj (op T))) z ∈ lieNormalizer A E (dual O T)) :
    z ∈ lieNormalizer A E T := by
  intro T' f e he
  apply hs
  have h' := h (dualMap O f) (mres O F (ρ O T' (O.obj (op T'))) e) (hE _ e he)
  rwa [dualRestrict_dualMap_smul, map_smul, LinearMap.smul_apply, ← LinearAction.mres_derive] at h'

include hE in
/-- **II 5.3.1 (ii)**: for `E` saturated (for instance good), `Norm_G(E)` is a good group
functor. -/
theorem isGoodGroup_linearNormalizer (hs : IsDualSaturated E) :
    IsGoodGroup O (linearNormalizer A E).toPresheaf :=
  (isGoodGroup_iff O).mpr ⟨inferInstance, isDualSplit_lieModule_subgroupFunctor _ fun z h ↦
    (val_mem_linearNormalizer_iff hE hs z).mpr (mem_lieNormalizer_of_smul hE hs z
      ((val_mem_linearNormalizer_iff hE hs _).mp h))⟩

include hE in
/-- **II 5.3.1 (ii)**: for `E` saturated, `Norm_G(E)` is very good (`G` is very good here). -/
theorem veryGoodGroup_linearNormalizer (hs : IsDualSaturated E) :
    VeryGoodGroup O (linearNormalizer A E).toPresheaf :=
  have := (isGoodGroup_linearNormalizer (A := A) hE hs).isGoodModule.isDualSplit
  VeryGoodGroup.of_injective (SubgroupFunctor.incl _) fun _ _ _ h ↦ Subtype.ext h

end Lie

end SGA.SGA3.ExposeII
