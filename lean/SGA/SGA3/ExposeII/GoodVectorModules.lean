/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.LieGood
import SGA.Foundations.GroupScheme.LieAffine
import SGA.Foundations.GroupScheme.LieUnits


/-!
# SGA 3, Exposé II, 4.4.2 for `V(E)`: the vector module of `E` is good

`C` is a category with a ring functor `O` with values in `R`-algebras and split square-zero
thickenings (`OverRing`, `SquareZero`, `IsSplit`), for example schemes over `Spec R`. For an
`R`-module `E` (a quasi-coherent module on `Spec R`), `V(E)` is the `O`-module
`T ↦ Hom_R(E, O(T))` (I 4.6.1; as a scheme, `ExposeI/VectorGroups`).

* `isGoodModule_vModule`: **II 4.4.2** for `V(E)`. It satisfies (E) (`conditionE_vModule`) and
  every element of `V(E)(I(T))` which vanishes on `T` is `t z` for a unique `z ∈ V(E)(T)`
  (`isDualSplit_vModule`).
* `splitInv`: the two components `(b, m)` of a function `b + m` on `I(T, M)`.

`W(E)`, `T ↦ O(T) ⊗_R E`, is in `GoodTensorModules`. Missing: a base that is not affine.
-/

universe w v u

open Opposite CategoryTheory SquareZero

namespace SGA.SGA3.ExposeII

variable {C : Type u} [Category.{v} C] (R : Type w) [CommRing R] (O : Cᵒᵖ ⥤ CommRingCat.{w})
  [OverRing R O] (E : Type w) [AddCommGroup E] [Module R E]

/-- I 4.6.1 over an `R`-algebra `O`: the `O`-module `V(E)`, `T ↦ Hom_R(E, O(T))`. -/
noncomputable def vModule : PresheafOfModules.{w} (O ⋙ forget₂ CommRingCat RingCat) where
  obj U := ModuleCat.of (O.obj U) (E →ₗ[R] O.obj U)
  map {U V} f := ModuleCat.ofHom (Y := (ModuleCat.restrictScalars (O.map f).hom).obj
      (ModuleCat.of (O.obj V) (E →ₗ[R] O.obj V)))
    { toFun l := (OverRing.map R O f).toLinearMap ∘ₗ l
      map_add' l l' := LinearMap.comp_add _ _ _
      map_smul' r l := LinearMap.ext fun e ↦ map_mul (O.map f).hom r (l e) }
  map_id U := by
    ext l
    exact LinearMap.ext fun e ↦ congr(($(O.map_id U)).hom (l e))
  map_comp f g := by
    ext l
    exact LinearMap.ext fun e ↦ congr(($(O.map_comp f g)).hom (l e))

variable {R O E}

/-- An element of `V(E)(T)`, as a linear map. -/
def vLin {U : Cᵒᵖ} (l : (vModule R O E).obj U) : E →ₗ[R] O.obj U := l

lemma vLin_map {U V : Cᵒᵖ} (f : U ⟶ V) (l : (vModule R O E).obj U) (e : E) :
    vLin ((vModule R O E).map f l) e = (O.map f).hom (vLin l e) := rfl

section Split

variable [SquareZero O] [IsSplit O] {T : C} (M : Type w) [AddCommGroup M]
  [Module (O.obj (op T)) M] [Module.Free (O.obj (op T)) M] [Module.Finite (O.obj (op T)) M]

/-- The two components `(b, m)` of a function `b + m` on `I(T, M)`. -/
noncomputable def splitInv : O.obj (op (I O T M)) → O.obj (op T) × M :=
  (Equiv.ofBijective _ (IsSplit.bijective (O := O) T M)).symm

variable {M}

lemma split_splitInv (c : O.obj (op (I O T M))) :
    res O (ρ O T M) (splitInv M c).1 + coord T M (splitInv M c).2 = c :=
  (Equiv.ofBijective _ (IsSplit.bijective (O := O) T M)).apply_symm_apply c

lemma splitInv_eq {c : O.obj (op (I O T M))} {b : O.obj (op T)} {m : M}
    (h : res O (ρ O T M) b + coord T M m = c) : splitInv M c = (b, m) :=
  (Equiv.ofBijective _ (IsSplit.bijective (O := O) T M)).symm_apply_eq.2 h.symm

lemma splitInv_add (c c' : O.obj (op (I O T M))) :
    splitInv M (c + c') = splitInv M c + splitInv M c' := by
  refine splitInv_eq ?_
  conv_rhs => rw [← split_splitInv c, ← split_splitInv c']
  rw [map_add, map_add]
  abel

lemma splitInv_fst (c : O.obj (op (I O T M))) :
    (splitInv M c).1 = res O (zero O T M) c := by
  conv_rhs => rw [← split_splitInv c]
  rw [map_add, res_zero_ρ, res_zero_coord, add_zero]

lemma splitInv_mul (a : O.obj (op T)) (c : O.obj (op (I O T M))) :
    splitInv M (res O (ρ O T M) a * c) = (a * (splitInv M c).1, a • (splitInv M c).2) := by
  refine splitInv_eq ?_
  conv_rhs => rw [← split_splitInv c]
  rw [map_mul, coord_smul, mul_add]

lemma splitInv_algebraMap_mul (r : R) (c : O.obj (op (I O T M))) :
    splitInv M (algebraMap R _ r * c) =
      (algebraMap R _ r * (splitInv M c).1, algebraMap R (O.obj (op T)) r • (splitInv M c).2) := by
  rw [← splitInv_mul, AffineLie.res_algebraMap]

end Split

section Good

variable [SquareZero O] [IsSplit O]

/-- **II 4.4.2**, for `V(E)`, second condition: every element of `V(E)(I(T))` which vanishes on `T`
is `t z` for a unique `z ∈ V(E)(T)`. -/
instance isDualSplit_vModule : IsDualSplit O (vModule R O E) where
  eq_zero {T z} h := by
    refine (show vLin z = 0 from LinearMap.ext fun e ↦ ?_)
    have h1 : t O T * res O (ρ O T _) (vLin z e) = 0 := congr(vLin $h e)
    rw [mul_comm, ← coord_eq] at h1
    exact AffineLie.coord_injective (h1.trans (map_zero _).symm)
  exists_eq {T} y hy := by
    let z : E →ₗ[R] O.obj (op T) :=
      { toFun e := (splitInv (O.obj (op T)) (vLin y e)).2
        map_add' e e' := by rw [map_add, splitInv_add, Prod.snd_add]
        map_smul' r e := by
          rw [map_smul, Algebra.smul_def, splitInv_algebraMap_mul, RingHom.id_apply]
          exact algebraMap_smul (O.obj (op T)) r _ }
    refine ⟨z, show vLin _ = vLin y from LinearMap.ext fun e ↦ ?_⟩
    change t O T * res O (ρ O T _) (z e) = vLin y e
    have hb : (splitInv (O.obj (op T)) (vLin y e)).1 = 0 := by
      rw [splitInv_fst]
      exact congr(vLin $hy e)
    conv_rhs => rw [← split_splitInv (vLin y e), hb, map_zero, zero_add]
    rw [mul_comm, ← coord_eq]
    rfl

/-- **II 4.4.2**, for `V(E)`, first condition: `V(E)` satisfies (E). -/
instance conditionE_vModule :
    ConditionE O (PresheafOfModules.typeFunctor O (vModule R O E)) where
  ext {T M N _ _ _ _ _ _ _ _ x y} h₁ h₂ := by
    refine (show vLin x = vLin y from LinearMap.ext fun e ↦ ?_)
    exact ConditionE.ext (O := O) (X := O ⋙ forget CommRingCat) (x := vLin x e) (y := vLin y e)
      congr(vLin $h₁ e) congr(vLin $h₂ e)
  exists_lift {T M N _ _ _ _ _ _ _ _} a b h := by
    have hfst (e : E) : (splitInv M (vLin a e)).1 = (splitInv N (vLin b e)).1 := by
      rw [splitInv_fst, splitInv_fst]
      exact congr(vLin $h e)
    let c : E →ₗ[R] O.obj (op (I O T (M × N))) :=
      { toFun e := res O (ρ O T (M × N)) (splitInv M (vLin a e)).1 +
          coord T (M × N) ((splitInv M (vLin a e)).2, (splitInv N (vLin b e)).2)
        map_add' e e' := by
          simp only [map_add, splitInv_add, Prod.fst_add, Prod.snd_add, ← Prod.mk_add_mk]
          abel
        map_smul' r e := by
          simp only [map_smul, Algebra.smul_def, splitInv_algebraMap_mul, RingHom.id_apply]
          rw [mul_add, map_mul, AffineLie.res_algebraMap, ← Prod.smul_mk, coord_smul,
            AffineLie.res_algebraMap] }
    refine ⟨c, show vLin _ = vLin a from LinearMap.ext fun e ↦ ?_,
      show vLin _ = vLin b from LinearMap.ext fun e ↦ ?_⟩
    · change res O (mapLin O (LinearMap.fst _ M N)) (c e) = vLin a e
      change res O _ (res O (ρ O T (M × N)) _ + coord T (M × N) _) = _
      rw [map_add, res_mapLin_ρ, res_mapLin_coord]
      exact split_splitInv _
    · change res O (mapLin O (LinearMap.snd _ M N)) (c e) = vLin b e
      change res O _ (res O (ρ O T (M × N)) _ + coord T (M × N) _) = _
      rw [map_add, res_mapLin_ρ, res_mapLin_coord, hfst]
      exact split_splitInv _

/-- **II 4.4.2**, for `V(E)`: the `O`-module `V(E)`, `T ↦ Hom_R(E, O(T))`, is good. -/
theorem isGoodModule_vModule : IsGoodModule O (vModule R O E) :=
  ⟨inferInstance, inferInstance⟩

end Good

end SGA.SGA3.ExposeII
