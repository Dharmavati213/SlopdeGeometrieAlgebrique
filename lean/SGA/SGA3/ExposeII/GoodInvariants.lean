/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.LieGood

/-!
# SGA 3, Exposé II, 5.2.2 (ii): the invariants of a good module are good

Let a group functor `G` act linearly on an `O`-module `F` (`LinearAction`).

* `invariantModule`: the `O`-module `F^G` of invariants: the sections fixed by `G` after every
  base change (I 2.3.2).
* `isGoodModule_invariantModule`: **5.2.2 (ii)**, if `F` is good, so is `F^G`.

(E) for `F^G` (`conditionE_invariantModule`) needs only (E) for `F`: the lift of `x` and `y` is
`inl^* x + inr^* y - ρ^* x₀`, which is invariant when `x` and `y` are. For the second condition
(`isDualSplit_invariantModule`): if `t z` is invariant, base change along `I(T') → I(T)` and the
action of `ρ^* g` give `t (g z) = t z` on `I(T')`, so `g z = z`. SGA instead writes the elements of
`F(I(M))` in a basis of `O(I(M))`.
-/

universe s t' w v u

open CategoryTheory Opposite SquareZero

namespace SGA.SGA3.ExposeII

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}} [SquareZero O]
  {G : Cᵒᵖ ⥤ GrpCat.{s}} {F : PresheafOfModules.{t'} (O ⋙ forget₂ CommRingCat RingCat)}

/-- The sections of `F` over `U` that are fixed by `G` after every base change, as a submodule. -/
def invariantSubmodule (a : LinearAction G F) (U : Cᵒᵖ) : Submodule (O.obj U) (F.obj U) where
  carrier := {x | ∀ ⦃V : Cᵒᵖ⦄ (f : U ⟶ V) (g : G.obj V),
    a.act V g (F.restrictₛₗ f x) = F.restrictₛₗ f x}
  add_mem' {x y} hx hy V f g := by rw [map_add, map_add, hx f g, hy f g]
  zero_mem' V f g := by rw [map_zero, map_zero]
  smul_mem' r x hx V f g := by rw [LinearMap.map_smulₛₗ, map_smul, hx f g]

/-- The `O`-module `F^G` of invariants of a linear action. -/
noncomputable def invariantModule (a : LinearAction G F) :
    PresheafOfModules.{t'} (O ⋙ forget₂ CommRingCat RingCat) where
  obj U := ModuleCat.of (O.obj U) (invariantSubmodule a U)
  map {U V} f := ModuleCat.ofHom (Y := (ModuleCat.restrictScalars (O.map f).hom).obj
      (ModuleCat.of (O.obj V) (invariantSubmodule a V)))
    { toFun x := ⟨F.restrictₛₗ f x.1, fun W f' g ↦ by
        have e : F.restrictₛₗ f' (F.restrictₛₗ f x.1) = F.restrictₛₗ (f ≫ f') x.1 :=
          (PresheafOfModules.map_comp_apply F f f' x.1).symm
        rw [e]
        exact x.2 (f ≫ f') g⟩
      map_add' x y := Subtype.ext (map_add (F.map f).hom x.1 y.1)
      map_smul' r x := Subtype.ext (F.map_smul f r x.1) }
  map_id U := by
    ext x
    refine Subtype.ext ?_
    change F.map (𝟙 U) x.1 = x.1
    rw [PresheafOfModules.map_id]
    rfl
  map_comp f g := by
    ext x
    exact Subtype.ext (PresheafOfModules.map_comp_apply F f g x.1)

variable (a : LinearAction G F)

omit [SquareZero O] in
lemma val_mres {T T' : C} (f : T' ⟶ T) (x : (invariantModule a).obj (op T)) :
    (mres O (invariantModule a) f x).1 = mres O F f x.1 := rfl

/-- If `F` satisfies (E), so does `F^G`. The lift is `inl^* x + inr^* y - ρ^* x₀`, which is
invariant if `x` and `y` are. -/
instance conditionE_invariantModule [ConditionE O (PresheafOfModules.typeFunctor O F)] :
    ConditionE O (PresheafOfModules.typeFunctor O (invariantModule a)) where
  ext {T M N _ _ _ _ _ _ _ _ x y} h₁ h₂ :=
    Subtype.ext (ConditionE.ext (O := O) (X := PresheafOfModules.typeFunctor O F)
      (congrArg Subtype.val h₁) (congrArg Subtype.val h₂))
  exists_lift {T M N _ _ _ _ _ _ _ _} x y h := by
    have h' : mres O F (zero O T M) x.1 = mres O F (zero O T N) y.1 := congrArg Subtype.val h
    refine ⟨mres O (invariantModule a) (mapLin O (LinearMap.inl (O.obj (op T)) M N)) x +
      mres O (invariantModule a) (mapLin O (LinearMap.inr (O.obj (op T)) M N)) y -
      mres O (invariantModule a) (ρ O T (M × N))
        (mres O (invariantModule a) (zero O T M) x), Subtype.ext ?_, Subtype.ext ?_⟩
    · change mres O F (mapLin O (LinearMap.fst (O.obj (op T)) M N))
        (mres O F (mapLin O (LinearMap.inl (O.obj (op T)) M N)) x.1 +
          mres O F (mapLin O (LinearMap.inr (O.obj (op T)) M N)) y.1 -
          mres O F (ρ O T (M × N)) (mres O F (zero O T M) x.1)) = x.1
      rw [map_sub, map_add, ← mres_comp, ← mres_comp, ← mres_comp, ← mapLin_comp,
        ← mapLin_comp, LinearMap.fst_comp_inl, LinearMap.fst_comp_inr, mapLin_id, mapLin_zero,
        mapLin_ρ, mres_id, mres_comp, h', add_sub_cancel_right]
    · change mres O F (mapLin O (LinearMap.snd (O.obj (op T)) M N))
        (mres O F (mapLin O (LinearMap.inl (O.obj (op T)) M N)) x.1 +
          mres O F (mapLin O (LinearMap.inr (O.obj (op T)) M N)) y.1 -
          mres O F (ρ O T (M × N)) (mres O F (zero O T M) x.1)) = y.1
      rw [map_sub, map_add, ← mres_comp, ← mres_comp, ← mres_comp, ← mapLin_comp,
        ← mapLin_comp, LinearMap.snd_comp_inl, LinearMap.snd_comp_inr, mapLin_id, mapLin_zero,
        mapLin_ρ, mres_id, mres_comp, add_sub_cancel_left]

/-- If `F` has the splitting `F(I(T)) ⊃ t F(T)` of a good module, so does `F^G`: if `t z` is
invariant, so is `z`, by base change along `I(T') → I(T)` and `ρ : I(T') → T'`. -/
instance isDualSplit_invariantModule [IsDualSplit O F] : IsDualSplit O (invariantModule a) where
  eq_zero {T z} h := Subtype.ext (IsDualSplit.eq_zero (O := O) (F := F) (congrArg Subtype.val h))
  exists_eq {T} y hy := by
    obtain ⟨z, hz⟩ := IsDualSplit.exists_eq (O := O) (F := F) y.1 (congrArg Subtype.val hy)
    refine ⟨⟨z, fun V f g ↦ ?_⟩, Subtype.ext hz⟩
    let φ : V.unop ⟶ T := f.unop
    have hy' := y.2 (dualMap O φ).op ((G.map (ρ O V.unop (O.obj V)).op).hom g)
    have e₁ : F.restrictₛₗ (dualMap O φ).op y.1 =
        t O V.unop • mres O F (ρ O V.unop (O.obj (op V.unop))) (mres O F φ z) := by
      change mres O F (dualMap O φ) y.1 = _
      rw [← hz, mres_smul, res_dualMap_t, ← mres_comp, dualMap_ρ, mres_comp]
    have e₂ : a.act (op (dual O V.unop)) ((G.map (ρ O V.unop (O.obj V)).op).hom g)
        (mres O F (ρ O V.unop (O.obj (op V.unop))) (mres O F φ z)) =
        mres O F (ρ O V.unop (O.obj (op V.unop))) (a.act V g (mres O F φ z)) :=
      (a.map_act (ρ O V.unop (O.obj V)).op g (mres O F φ z)).symm
    rw [e₁, map_smul, e₂] at hy'
    exact IsDualSplit.eq_of_smul_eq O hy'

/-- **II 5.2.2 (ii)**: let `G` act linearly on a good `O`-module `F`. Then the module of invariants
`F^G` is good. -/
theorem isGoodModule_invariantModule (hF : IsGoodModule O F) : IsGoodModule O (invariantModule a) :=
  haveI := hF.conditionE
  haveI := hF.isDualSplit
  ⟨inferInstance, inferInstance⟩

end SGA.SGA3.ExposeII
