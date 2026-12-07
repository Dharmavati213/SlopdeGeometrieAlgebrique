/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import SGA.Foundations.GroupScheme.LieConstructions

/-!
# Good modules and good groups

* `IsGoodModule O F`: the `O`-module `F` is good (SGA 3 II 4.4): it satisfies (E), and every
  element of `F(I(T))` that vanishes on `T` is `t z` for a unique `z ∈ F(T)`.
* `conditionE_lieModule`: if the group functor `G` satisfies (E), so does the functor `T ↦
  Lie(G)(T)` (SGA 3 II 4.6.2).
* `IsGoodGroup O G`: the group functor `G` is good (SGA 3 II 4.6). By the previous point this only
  means that `G` satisfies (E) and that `Lie(G)` has the second property (`isGoodGroup_iff`).

The proof of 4.6.2 uses that `I(I(T, M))` (dual numbers over `I(T, M)`) is also `I(I(T), M')`,
where `M'` is the base change of `M` to the dual numbers over `T`.

## References

* SGA 3, Exposé II, 4.4, 4.6, 4.6.2.
-/

set_option linter.unusedSectionVars false

universe s t' w v u

open Opposite

namespace CategoryTheory

open SquareZero

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ CommRingCat.{w}) [SquareZero O]

/-- The presheaf of sets of an `O`-module. -/
noncomputable abbrev PresheafOfModules.typeFunctor
    (F : PresheafOfModules.{t'} (O ⋙ forget₂ CommRingCat RingCat)) : Cᵒᵖ ⥤ Type t' :=
  F.presheaf ⋙ forget _

/-- A good `O`-module (SGA 3 II 4.4, in the form 4.4.1 (ii)). -/
structure IsGoodModule (F : PresheafOfModules.{t'} (O ⋙ forget₂ CommRingCat RingCat)) : Prop where
  conditionE : ConditionE O (PresheafOfModules.typeFunctor O F)
  isDualSplit : IsDualSplit O F

namespace SquareZero

section Basis

variable {O}
variable {T T' : C} {M N : Type w} [AddCommGroup M] [Module (O.obj (op T)) M] [AddCommGroup N]
  [Module (O.obj (op T)) N] {ι κ : Type w} [Finite ι] [Finite κ] (f : T' ⟶ T)
  (b : Module.Basis ι (O.obj (op T)) M) (c : Module.Basis κ (O.obj (op T)) N)

/-- The restriction of a free module with basis `ι` along `f : T' ⟶ T`. -/
noncomputable def restrictBasis : M →+ (ι → O.obj (op T')) where
  toFun m i := res O f (b.repr m i)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

omit [Finite ι] in
lemma restrictBasis_smul (a : O.obj (op T)) (m : M) :
    restrictBasis f b (a • m) = res O f a • restrictBasis f b m := by
  ext i
  simp [restrictBasis]

open Classical in
lemma restrictBasis_basis (i : ι) :
    restrictBasis f b (b i) = Pi.basisFun (O.obj (op T')) ι i := by
  have := Fintype.ofFinite ι
  ext j
  simp only [restrictBasis, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Module.Basis.repr_self,
    Pi.basisFun_apply, Finsupp.single_apply, Pi.single_apply]
  by_cases h : i = j <;> simp [h, eq_comm]

omit [Finite ι] [Finite κ] in
lemma restrictBasis_prodMap_smul (a : O.obj (op T)) (m : M × N) :
    ((restrictBasis f b).prodMap (restrictBasis f c)) (a • m) =
      res O f a • ((restrictBasis f b).prodMap (restrictBasis f c)) m :=
  Prod.ext (restrictBasis_smul f b a m.1) (restrictBasis_smul f c a m.2)

lemma restrictBasis_prodMap_basis (i : ι ⊕ κ) :
    ((restrictBasis f b).prodMap (restrictBasis f c)) (b.prod c i) =
      (Pi.basisFun (O.obj (op T')) ι).prod (Pi.basisFun (O.obj (op T')) κ) i := by
  rcases i with i | i
  · simp only [Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply]
    exact Prod.ext (restrictBasis_basis f b i) (map_zero (restrictBasis f c))
  · simp only [Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply]
    exact Prod.ext (map_zero (restrictBasis f b)) (restrictBasis_basis f c i)

end Basis

section Swap

variable {O}
variable {T : C} {M N M' N' : Type w} [AddCommGroup M] [Module (O.obj (op T)) M]
  [AddCommGroup N] [Module (O.obj (op T)) N]
  [AddCommGroup M'] [Module (O.obj (op (dual O T))) M']
  [AddCommGroup N'] [Module (O.obj (op (dual O T))) N']

variable (T) in
/-- A module `M'` over the dual numbers that is the base change of `M`. -/
structure IsDualBaseChange (g : M →+ M') : Prop where
  map_smul : ∀ (a : O.obj (op T)) m, g (a • m) = res O (ρ O T (O.obj (op T))) a • g m
  isPullback : IsPullback (map O (ρ O T (O.obj (op T))) g map_smul) (ρ O (dual O T) M') (ρ O T M)
    (ρ O T (O.obj (op T)))

namespace IsDualBaseChange

variable {g : M →+ M'} (hg : IsDualBaseChange (O := O) T g) {k : N →+ N'}
  (hk : IsDualBaseChange (O := O) T k)

/-- `I(I(T), M') = I(I(T, M))`. -/
noncomputable def iso : I O (dual O T) M' ≅ dual O (I O T M) :=
  hg.isPullback.flip.isoIsPullback _ _ (isPullback_dualMap O (ρ O T M))

lemma iso_hom_dualMap : hg.iso.hom ≫ dualMap O (ρ O T M) = ρ O (dual O T) M' :=
  IsPullback.isoIsPullback_hom_fst ..

lemma iso_hom_ρ : hg.iso.hom ≫ ρ O (I O T M) (O.obj (op (I O T M))) =
    map O (ρ O T (O.obj (op T))) g hg.map_smul :=
  IsPullback.isoIsPullback_hom_snd ..

lemma mapLin_iso (h : M →ₗ[O.obj (op T)] N) (h' : M' →ₗ[O.obj (op (dual O T))] N')
    (w : ∀ m, k (h m) = h' (g m)) :
    mapLin O h' ≫ hg.iso.hom = hk.iso.hom ≫ dualMap O (mapLin O h) := by
  refine (isPullback_dualMap O (ρ O T M)).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, iso_hom_dualMap, mapLin_ρ, ← dualMap_comp, mapLin_ρ,
      iso_hom_dualMap]
  · rw [Category.assoc, Category.assoc, iso_hom_ρ, dualMap_ρ, ← Category.assoc, iso_hom_ρ,
      map_mapLin O _ g hg.map_smul k hk.map_smul h h' w]

lemma zero_iso : zero O (dual O T) M' ≫ hg.iso.hom = dualMap O (zero O T M) := by
  refine (isPullback_dualMap O (ρ O T M)).hom_ext ?_ ?_
  · rw [Category.assoc, iso_hom_dualMap, zero_ρ, ← dualMap_comp, zero_ρ, dualMap_id]
  · rw [Category.assoc, iso_hom_ρ, SquareZero.zero_map, dualMap_ρ]

end IsDualBaseChange

end Swap

end SquareZero

open SquareZero.IsDualBaseChange

variable (G : Cᵒᵖ ⥤ GrpCat.{s}) [ConditionE O (G ⋙ forget GrpCat)]

/-- If `G` satisfies (E), so does the functor `T ↦ Lie(G)(T)` (SGA 3 II 4.6.2). -/
instance conditionE_lieModule : ConditionE O (PresheafOfModules.typeFunctor O (lieModule O G)) where
  ext {T M N _ _ _ _ _ _ _ _ x y} h₁ h₂ := by
    let x' : Lie O G (I O T (M × N)) (O.obj (op (I O T (M × N)))) := x
    let y' : Lie O G (I O T (M × N)) (O.obj (op (I O T (M × N)))) := y
    let b := Module.Free.chooseBasis (O.obj (op T)) M
    let c := Module.Free.chooseBasis (O.obj (op T)) N
    let f := ρ O T (O.obj (op T))
    have hb : IsDualBaseChange (O := O) T (restrictBasis f b) := ⟨restrictBasis_smul f b,
      isPullback_map O f _ _ b (Pi.basisFun _ _) (restrictBasis_basis f b)⟩
    have hc : IsDualBaseChange (O := O) T (restrictBasis f c) := ⟨restrictBasis_smul f c,
      isPullback_map O f _ _ c (Pi.basisFun _ _) (restrictBasis_basis f c)⟩
    have hbc : IsDualBaseChange (O := O) T ((restrictBasis f b).prodMap (restrictBasis f c)) :=
      ⟨restrictBasis_prodMap_smul f b c, isPullback_map O f _ _ (b.prod c)
        ((Pi.basisFun _ _).prod (Pi.basisFun _ _)) (restrictBasis_prodMap_basis f b c)⟩
    have k₁ : gres G (dualMap O (mapLin O (LinearMap.fst (O.obj (op T)) M N))) x'.val =
        gres G (dualMap O (mapLin O (LinearMap.fst (O.obj (op T)) M N))) y'.val :=
      congrArg Lie.val h₁
    have k₂ : gres G (dualMap O (mapLin O (LinearMap.snd (O.obj (op T)) M N))) x'.val =
        gres G (dualMap O (mapLin O (LinearMap.snd (O.obj (op T)) M N))) y'.val :=
      congrArg Lie.val h₂
    have hi : Function.Injective (gres G hbc.iso.hom) := Function.LeftInverse.injective
      (g := gres G hbc.iso.inv) fun z ↦ by rw [← gres_comp, Iso.inv_hom_id, gres_id]
    refine Lie.ext (x := x') (y := y') (hi ?_)
    refine ConditionE.ext (O := O) (X := G ⋙ forget GrpCat) (T := dual O T)
      (M := Module.Free.ChooseBasisIndex (O.obj (op T)) M → O.obj (op (dual O T)))
      (N := Module.Free.ChooseBasisIndex (O.obj (op T)) N → O.obj (op (dual O T))) ?_ ?_
    · change gres G (mapLin O _) _ = gres G (mapLin O _) _
      rw [← gres_comp, ← gres_comp, mapLin_iso hbc hb (LinearMap.fst _ M N)
        (LinearMap.fst _ _ _) (fun _ ↦ rfl), gres_comp, gres_comp, k₁]
    · change gres G (mapLin O _) _ = gres G (mapLin O _) _
      rw [← gres_comp, ← gres_comp, mapLin_iso hbc hc (LinearMap.snd _ M N)
        (LinearMap.snd _ _ _) (fun _ ↦ rfl), gres_comp, gres_comp, k₂]
  exists_lift {T M N _ _ _ _ _ _ _ _} x y h := by
    let x' : Lie O G (I O T M) (O.obj (op (I O T M))) := x
    let y' : Lie O G (I O T N) (O.obj (op (I O T N))) := y
    let b := Module.Free.chooseBasis (O.obj (op T)) M
    let c := Module.Free.chooseBasis (O.obj (op T)) N
    let f := ρ O T (O.obj (op T))
    have hb : IsDualBaseChange (O := O) T (restrictBasis f b) := ⟨restrictBasis_smul f b,
      isPullback_map O f _ _ b (Pi.basisFun _ _) (restrictBasis_basis f b)⟩
    have hc : IsDualBaseChange (O := O) T (restrictBasis f c) := ⟨restrictBasis_smul f c,
      isPullback_map O f _ _ c (Pi.basisFun _ _) (restrictBasis_basis f c)⟩
    have hbc : IsDualBaseChange (O := O) T ((restrictBasis f b).prodMap (restrictBasis f c)) :=
      ⟨restrictBasis_prodMap_smul f b c, isPullback_map O f _ _ (b.prod c)
        ((Pi.basisFun _ _).prod (Pi.basisFun _ _)) (restrictBasis_prodMap_basis f b c)⟩
    have hxy : gres G (dualMap O (zero O T M)) x'.val = gres G (dualMap O (zero O T N)) y'.val :=
      congrArg Lie.val h
    obtain ⟨z, hz₁, hz₂⟩ := ConditionE.exists_lift (O := O) (X := G ⋙ forget GrpCat) (T := dual O T)
      (M := Module.Free.ChooseBasisIndex (O.obj (op T)) M → O.obj (op (dual O T)))
      (N := Module.Free.ChooseBasisIndex (O.obj (op T)) N → O.obj (op (dual O T)))
      (gres G hb.iso.hom x'.val) (gres G hc.iso.hom y'.val) (by
        change gres G (zero O _ _) _ = gres G (zero O _ _) _
        rw [← gres_comp, ← gres_comp, zero_iso, zero_iso, hxy])
    let z' : G.obj (op (I O (dual O T)
      ((Module.Free.ChooseBasisIndex (O.obj (op T)) M → O.obj (op (dual O T))) ×
        (Module.Free.ChooseBasisIndex (O.obj (op T)) N → O.obj (op (dual O T)))))) := z
    have hz₁' : gres G (mapLin O (LinearMap.fst _ _ _)) z' = gres G hb.iso.hom x'.val := hz₁
    have hz₂' : gres G (mapLin O (LinearMap.snd _ _ _)) z' = gres G hc.iso.hom y'.val := hz₂
    -- the restrictions of the new element
    have n₁ : gres G (dualMap O (mapLin O (LinearMap.fst (O.obj (op T)) M N)))
        (gres G hbc.iso.inv z') = x'.val := by
      have := mapLin_iso hbc hb (LinearMap.fst _ M N) (LinearMap.fst _ _ _) (fun _ ↦ rfl)
      rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv] at this
      rw [← gres_comp, ← this, gres_comp, hz₁', ← gres_comp, Iso.inv_hom_id, gres_id]
    have n₂ : gres G (dualMap O (mapLin O (LinearMap.snd (O.obj (op T)) M N)))
        (gres G hbc.iso.inv z') = y'.val := by
      have := mapLin_iso hbc hc (LinearMap.snd _ M N) (LinearMap.snd _ _ _) (fun _ ↦ rfl)
      rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv] at this
      rw [← gres_comp, ← this, gres_comp, hz₂', ← gres_comp, Iso.inv_hom_id, gres_id]
    have hz : gres G (zero O (I O T (M × N)) _) (gres G hbc.iso.inv z') = 1 := by
      refine ConditionE.ext (O := O) (X := G ⋙ forget GrpCat) ?_ ?_
      · change gres G (mapLin O _) _ = gres G (mapLin O _) _
        rw [map_one, ← gres_comp, ← SquareZero.zero_dualMap, gres_comp, n₁, x'.res_zero_val]
      · change gres G (mapLin O _) _ = gres G (mapLin O _) _
        rw [map_one, ← gres_comp, ← SquareZero.zero_dualMap, gres_comp, n₂, y'.res_zero_val]
    exact ⟨toLieModule O G (Lie.mk _ hz), congrArg (toLieModule O G) (Lie.ext n₁),
      congrArg (toLieModule O G) (Lie.ext n₂)⟩

/-- A good group functor (SGA 3 II 4.6): it satisfies (E), and its Lie functor is a good module. -/
structure IsGoodGroup (G : Cᵒᵖ ⥤ GrpCat.{s}) : Prop where
  conditionE : ConditionE O (G ⋙ forget GrpCat)
  isGoodModule : IsGoodModule O (lieModule O G)

variable {G}

omit [ConditionE O (G ⋙ forget GrpCat)] in
/-- A group functor is good if and only if it satisfies (E) and the map `z ↦ t z` from `Lie(G)` to
the elements of `Lie(G)(I(T))` that vanish on `T` is bijective (SGA 3 II 4.6.2). -/
lemma isGoodGroup_iff : IsGoodGroup O G ↔
    ∃ _ : ConditionE O (G ⋙ forget GrpCat), IsDualSplit O (lieModule O G) :=
  ⟨fun h ↦ ⟨h.conditionE, h.isGoodModule.isDualSplit⟩, fun ⟨h, h'⟩ ↦ ⟨h, ⟨inferInstance, h'⟩⟩⟩

omit [ConditionE O (G ⋙ forget GrpCat)] in
/-- A very good group functor is good. -/
lemma VeryGoodGroup.isGoodGroup [VeryGoodGroup O G] : IsGoodGroup O G :=
  (isGoodGroup_iff O).mpr ⟨inferInstance, inferInstance⟩

end CategoryTheory
