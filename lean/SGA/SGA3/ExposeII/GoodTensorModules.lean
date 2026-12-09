/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeII.GoodVectorModules


/-!
# SGA 3, Exposé II, 4.4.2 for `W(E)`: the module `O ⊗ E` is good

In the setting of `GoodVectorModules` (`OverRing`, `SquareZero`, `IsSplit`), for an `R`-module `E`
(a quasi-coherent module on `Spec R`), `W(E)` is the `O`-module `T ↦ O(T) ⊗_R E` (I 4.6.1).

* `isGoodModule_wModule`: **II 4.4.2** for `W(E)`. It satisfies (E) (`conditionE_wModule`), and
  every element of `W(E)(I(T))` which vanishes on `T` is `t z` for a unique `z`
  (`isDualSplit_wModule`).

`E` need not be flat: the decompositions of functions on `I(T, M)` are given by `R`-linear maps
with left inverses (`sndLin_comp_coordLin`, `prodPsi_comp_prodRes`), which stay injective after
`⊗ E`.
-/

universe w v u

open Opposite CategoryTheory SquareZero TensorProduct

namespace SGA.SGA3.ExposeII

variable {C : Type u} [Category.{v} C] (R : Type w) [CommRing R] (O : Cᵒᵖ ⥤ CommRingCat.{w})
  [OverRing R O] (E : Type w) [AddCommGroup E] [Module R E]

/-- I 4.6.1 over an `R`-algebra `O`: the `O`-module `W(E)`, `T ↦ O(T) ⊗_R E`. -/
noncomputable def wModule : PresheafOfModules.{w} (O ⋙ forget₂ CommRingCat RingCat) where
  obj U := ModuleCat.of (O.obj U) (O.obj U ⊗[R] E)
  map {U V} f := ModuleCat.ofHom (Y := (ModuleCat.restrictScalars (O.map f).hom).obj
      (ModuleCat.of (O.obj V) (O.obj V ⊗[R] E)))
    { toFun x := (OverRing.map R O f).toLinearMap.rTensor E x
      map_add' x y := map_add _ x y
      map_smul' a x := by
        change (OverRing.map R O f).toLinearMap.rTensor E (a • x) =
          (O.map f).hom a • (OverRing.map R O f).toLinearMap.rTensor E x
        induction x using TensorProduct.induction_on with
        | zero => rw [smul_zero, map_zero, smul_zero]
        | tmul b e =>
          rw [smul_tmul', LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, smul_tmul', smul_eq_mul,
            smul_eq_mul]
          exact congrArg (· ⊗ₜ e) (map_mul (O.map f).hom a b)
        | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add] }
  map_id U := by
    ext x
    change (OverRing.map R O (𝟙 U)).toLinearMap.rTensor E x = x
    have : OverRing.map R O (𝟙 U) = AlgHom.id R _ := AlgHom.ext fun a ↦ congr(($(O.map_id U)).hom a)
    rw [this, AlgHom.toLinearMap_id, LinearMap.rTensor_id, LinearMap.id_apply]
  map_comp f g := by
    ext x
    change (OverRing.map R O (f ≫ g)).toLinearMap.rTensor E x =
      (OverRing.map R O g).toLinearMap.rTensor E ((OverRing.map R O f).toLinearMap.rTensor E x)
    have : OverRing.map R O (f ≫ g) = (OverRing.map R O g).comp (OverRing.map R O f) :=
      AlgHom.ext fun a ↦ congr(($(O.map_comp f g)).hom a)
    rw [this, AlgHom.comp_toLinearMap, LinearMap.rTensor_comp, LinearMap.comp_apply]

variable {R O E}

/-- An element of `W(E)(T)`, as a tensor. -/
def wTen {U : Cᵒᵖ} (x : (wModule R O E).obj U) : O.obj U ⊗[R] E := x

lemma wTen_map {U V : Cᵒᵖ} (f : U ⟶ V) (x : (wModule R O E).obj U) :
    wTen ((wModule R O E).map f x) = (OverRing.map R O f).toLinearMap.rTensor E (wTen x) := rfl

section Lin

variable [SquareZero O] [IsSplit O] (T : C)

/-- `t a = coord a`, as an `R`-linear map `O(T) → O(I(T))`. -/
noncomputable def coordLin : O.obj (op T) →ₗ[R] O.obj (op (dual O T)) where
  toFun := coord T (O.obj (op T))
  map_add' := map_add _
  map_smul' r a := by
    rw [Algebra.smul_def, ← smul_eq_mul, coord_smul, AffineLie.res_algebraMap, RingHom.id_apply,
      Algebra.smul_def]

/-- The coefficient of `t`, as an `R`-linear map `O(I(T)) → O(T)`. -/
noncomputable def sndLin : O.obj (op (dual O T)) →ₗ[R] O.obj (op T) where
  toFun c := (splitInv (O.obj (op T)) c).2
  map_add' c c' := by rw [splitInv_add, Prod.snd_add]
  map_smul' r c := by
    rw [Algebra.smul_def, splitInv_algebraMap_mul, RingHom.id_apply]
    exact algebraMap_smul (O.obj (op T)) r _

/-- The restriction along `I(T) ⟶ T`, as an `R`-linear map. -/
noncomputable abbrev rhoLin : O.obj (op T) →ₗ[R] O.obj (op (dual O T)) :=
  (OverRing.map R O (ρ O T (O.obj (op T))).op).toLinearMap

/-- The restriction along `T ⟶ I(T)`, as an `R`-linear map. -/
noncomputable abbrev zeroLin : O.obj (op (dual O T)) →ₗ[R] O.obj (op T) :=
  (OverRing.map R O (zero O T (O.obj (op T))).op).toLinearMap

lemma sndLin_comp_coordLin : sndLin (R := R) (O := O) T ∘ₗ coordLin T = LinearMap.id :=
  LinearMap.ext fun a ↦ by
    change (splitInv _ (coord T _ a)).2 = a
    rw [splitInv_eq (b := 0) (m := a) (by rw [map_zero, zero_add])]

lemma rhoLin_zeroLin_add_coordLin_sndLin :
    rhoLin (R := R) (O := O) T ∘ₗ zeroLin T + coordLin T ∘ₗ sndLin T = LinearMap.id :=
  LinearMap.ext fun c ↦ by
    change res O (ρ O T _) (res O (zero O T _) c) + coord T _ (splitInv _ c).2 = c
    rw [← splitInv_fst, split_splitInv]

omit [IsSplit O] in
lemma t_smul_rTensor_rho (z : O.obj (op T) ⊗[R] E) :
    t O T • (rhoLin (R := R) (O := O) T).rTensor E z = (coordLin T).rTensor E z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, smul_zero]
  | tmul a e =>
    rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, smul_tmul', smul_eq_mul]
    congr 1
    change t O T * res O (ρ O T _) a = coord T _ a
    rw [mul_comm, coord_eq]
  | add x y hx hy => rw [map_add, map_add, smul_add, hx, hy]

end Lin

section Good

variable [SquareZero O] [IsSplit O]

/-- **II 4.4.2**, for `W(E)`, second condition: every element of `W(E)(I(T))` which vanishes on
`T` is `t z` for a unique `z ∈ W(E)(T)`. -/
instance isDualSplit_wModule : IsDualSplit O (wModule R O E) where
  eq_zero {T z} h := by
    have h1 : (coordLin T).rTensor E (wTen z) = 0 :=
      (t_smul_rTensor_rho T (wTen z)).symm.trans h
    have h2 := congrArg ((sndLin (R := R) (O := O) T).rTensor E) h1
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, sndLin_comp_coordLin,
      LinearMap.rTensor_id, LinearMap.id_apply, map_zero] at h2
    exact h2
  exists_eq {T} y hy := by
    refine ⟨(sndLin (R := R) (O := O) T).rTensor E (wTen y), ?_⟩
    change t O T • (rhoLin T).rTensor E ((sndLin T).rTensor E (wTen y)) = wTen y
    rw [t_smul_rTensor_rho]
    have h := congrArg (fun φ ↦ φ.rTensor E (wTen y))
      (rhoLin_zeroLin_add_coordLin_sndLin (R := R) (O := O) T)
    have hy' : (zeroLin (R := R) (O := O) T).rTensor E (wTen y) = 0 := hy
    simp only [LinearMap.rTensor_add, LinearMap.add_apply, LinearMap.rTensor_id,
      LinearMap.id_apply, LinearMap.rTensor_comp, LinearMap.comp_apply, hy', map_zero,
      zero_add] at h
    exact h

section CondE

variable {T : C} {M N : Type w} [AddCommGroup M] [Module (O.obj (op T)) M] [AddCommGroup N]
  [Module (O.obj (op T)) N] [Module.Free (O.obj (op T)) M] [Module.Finite (O.obj (op T)) M]
  [Module.Free (O.obj (op T)) N] [Module.Finite (O.obj (op T)) N]

variable (R O T M N) in
/-- The two restrictions `O(I(T, M × N)) → O(I(T, M)) × O(I(T, N))`. -/
noncomputable abbrev prodRes : O.obj (op (I O T (M × N))) →ₗ[R]
    O.obj (op (I O T M)) × O.obj (op (I O T N)) :=
  (OverRing.map R O (mapLin O (LinearMap.fst _ M N)).op).toLinearMap.prod
    (OverRing.map R O (mapLin O (LinearMap.snd _ M N)).op).toLinearMap

variable (R O T M N) in
/-- A left inverse of `prodRes`: `(b + m, b' + n) ↦ b + (m, n)`. -/
noncomputable def prodPsi : O.obj (op (I O T M)) × O.obj (op (I O T N)) →ₗ[R]
    O.obj (op (I O T (M × N))) where
  toFun p := res O (ρ O T (M × N)) (splitInv M p.1).1 +
    coord T (M × N) ((splitInv M p.1).2, (splitInv N p.2).2)
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, splitInv_add, ← Prod.mk_add_mk]
    abel
  map_smul' r p := by
    change res O (ρ O T (M × N)) (splitInv M (r • p.1)).1 +
        coord T (M × N) ((splitInv M (r • p.1)).2, (splitInv N (r • p.2)).2) =
      r • (res O (ρ O T (M × N)) (splitInv M p.1).1 +
        coord T (M × N) ((splitInv M p.1).2, (splitInv N p.2).2))
    rw [Algebra.smul_def r p.1, Algebra.smul_def r p.2, splitInv_algebraMap_mul,
      splitInv_algebraMap_mul, Algebra.smul_def, mul_add, map_mul, AffineLie.res_algebraMap]
    dsimp only
    rw [← Prod.smul_mk, coord_smul, AffineLie.res_algebraMap]

lemma prodPsi_apply (p : O.obj (op (I O T M)) × O.obj (op (I O T N))) :
    prodPsi R O T M N p = res O (ρ O T (M × N)) (splitInv M p.1).1 +
      coord T (M × N) ((splitInv M p.1).2, (splitInv N p.2).2) := rfl

lemma prodPsi_comp_prodRes : prodPsi R O T M N ∘ₗ prodRes R O T M N = LinearMap.id := by
  refine LinearMap.ext fun d ↦ ?_
  rw [LinearMap.comp_apply, prodPsi_apply, LinearMap.id_apply]
  have h₁ : splitInv M (res O (mapLin O (LinearMap.fst _ M N)) d) =
      ((splitInv (M × N) d).1, (splitInv (M × N) d).2.1) := by
    refine splitInv_eq ?_
    conv_rhs => rw [← split_splitInv d]
    rw [map_add, res_mapLin_ρ, res_mapLin_coord]
    rfl
  have h₂ : splitInv N (res O (mapLin O (LinearMap.snd _ M N)) d) =
      ((splitInv (M × N) d).1, (splitInv (M × N) d).2.2) := by
    refine splitInv_eq ?_
    conv_rhs => rw [← split_splitInv d]
    rw [map_add, res_mapLin_ρ, res_mapLin_coord]
    rfl
  change res O (ρ O T (M × N)) (splitInv M (res O (mapLin O (LinearMap.fst _ M N)) d)).1 +
    coord T (M × N) ((splitInv M (res O (mapLin O (LinearMap.fst _ M N)) d)).2,
      (splitInv N (res O (mapLin O (LinearMap.snd _ M N)) d)).2) = d
  rw [h₁, h₂]
  exact split_splitInv d

lemma fst_comp_prodPsi : (OverRing.map R O (mapLin O (LinearMap.fst _ M N)).op).toLinearMap ∘ₗ
    prodPsi R O T M N = LinearMap.fst _ _ _ := by
  refine LinearMap.ext fun p ↦ ?_
  change res O (mapLin O _) (prodPsi R O T M N p) = p.1
  rw [prodPsi_apply, map_add, res_mapLin_ρ, res_mapLin_coord]
  exact split_splitInv p.1

lemma snd_comp_prodPsi : (OverRing.map R O (mapLin O (LinearMap.snd _ M N)).op).toLinearMap ∘ₗ
    prodPsi R O T M N = LinearMap.snd _ _ _ +
      (OverRing.map R O (ρ O T N).op).toLinearMap ∘ₗ
        ((OverRing.map R O (zero O T M).op).toLinearMap ∘ₗ LinearMap.fst _ _ _ -
          (OverRing.map R O (zero O T N).op).toLinearMap ∘ₗ LinearMap.snd _ _ _) := by
  refine LinearMap.ext fun p ↦ ?_
  change res O (mapLin O _) (prodPsi R O T M N p) =
    p.2 + res O (ρ O T N) (res O (zero O T M) p.1 - res O (zero O T N) p.2)
  rw [prodPsi_apply, map_add, res_mapLin_ρ, res_mapLin_coord, ← splitInv_fst, ← splitInv_fst,
    map_sub]
  have h := split_splitInv p.2
  change _ + coord T N (splitInv N p.2).2 = _
  linear_combination h

omit [IsSplit O] [Module.Free (O.obj (op T)) M] [Module.Finite (O.obj (op T)) M]
  [Module.Free (O.obj (op T)) N] [Module.Finite (O.obj (op T)) N] in
lemma inl_add_inr_eq_prodRes :
    LinearMap.inl R _ _ ∘ₗ (OverRing.map R O (mapLin O (LinearMap.fst _ M N)).op).toLinearMap +
      LinearMap.inr R _ _ ∘ₗ (OverRing.map R O (mapLin O (LinearMap.snd _ M N)).op).toLinearMap =
      prodRes R O T M N :=
  LinearMap.ext fun d ↦ Prod.ext (by simp) (by simp)

lemma snd_comp_prodPsi_inl :
    ((OverRing.map R O (mapLin O (LinearMap.snd _ M N)).op).toLinearMap ∘ₗ
      prodPsi R O T M N) ∘ₗ LinearMap.inl R _ _ =
      (OverRing.map R O (ρ O T N).op).toLinearMap ∘ₗ
        (OverRing.map R O (zero O T M).op).toLinearMap := by
  rw [snd_comp_prodPsi]
  exact LinearMap.ext fun c ↦ by simp

lemma snd_comp_prodPsi_inr :
    ((OverRing.map R O (mapLin O (LinearMap.snd _ M N)).op).toLinearMap ∘ₗ
      prodPsi R O T M N) ∘ₗ LinearMap.inr R _ _ =
      LinearMap.id - (OverRing.map R O (ρ O T N).op).toLinearMap ∘ₗ
        (OverRing.map R O (zero O T N).op).toLinearMap := by
  rw [snd_comp_prodPsi]
  exact LinearMap.ext fun c ↦ by simp [sub_eq_add_neg]

end CondE

/-- **II 4.4.2**, for `W(E)`, first condition: `W(E)` satisfies (E). -/
instance conditionE_wModule :
    ConditionE O (PresheafOfModules.typeFunctor O (wModule R O E)) where
  ext {T M N _ _ _ _ _ _ _ _ x y} h₁ h₂ := by
    have key (z : O.obj (op (I O T (M × N))) ⊗[R] E) : z = (prodPsi R O T M N).rTensor E
        ((LinearMap.inl R _ _).rTensor E
          ((OverRing.map R O (mapLin O (LinearMap.fst _ M N)).op).toLinearMap.rTensor E z) +
        (LinearMap.inr R _ _).rTensor E
          ((OverRing.map R O (mapLin O (LinearMap.snd _ M N)).op).toLinearMap.rTensor E z)) := by
      rw [← LinearMap.comp_apply (LinearMap.rTensor E (LinearMap.inl R _ _)),
        ← LinearMap.rTensor_comp,
        ← LinearMap.comp_apply (LinearMap.rTensor E (LinearMap.inr R _ _)),
        ← LinearMap.rTensor_comp, ← LinearMap.add_apply, ← LinearMap.rTensor_add,
        inl_add_inr_eq_prodRes, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
        prodPsi_comp_prodRes, LinearMap.rTensor_id, LinearMap.id_apply]
    have h₁' : (OverRing.map R O (mapLin O (LinearMap.fst _ M N)).op).toLinearMap.rTensor E
        (wTen x) = (OverRing.map R O (mapLin O (LinearMap.fst _ M N)).op).toLinearMap.rTensor E
        (wTen y) := h₁
    have h₂' : (OverRing.map R O (mapLin O (LinearMap.snd _ M N)).op).toLinearMap.rTensor E
        (wTen x) = (OverRing.map R O (mapLin O (LinearMap.snd _ M N)).op).toLinearMap.rTensor E
        (wTen y) := h₂
    change wTen x = wTen y
    rw [key (wTen x), key (wTen y), h₁', h₂']
  exists_lift {T M N _ _ _ _ _ _ _ _} a b h := by
    have h' : (OverRing.map R O (zero O T M).op).toLinearMap.rTensor E (wTen a) =
        (OverRing.map R O (zero O T N).op).toLinearMap.rTensor E (wTen b) := h
    refine ⟨(prodPsi R O T M N).rTensor E ((LinearMap.inl R _ _).rTensor E (wTen a) +
      (LinearMap.inr R _ _).rTensor E (wTen b)), ?_, ?_⟩
    · change (OverRing.map R O (mapLin O (LinearMap.fst _ M N)).op).toLinearMap.rTensor E
        ((prodPsi R O T M N).rTensor E _) = wTen a
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, fst_comp_prodPsi, map_add,
        ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, ← LinearMap.comp_apply,
        ← LinearMap.rTensor_comp, LinearMap.fst_comp_inl, LinearMap.fst_comp_inr,
        LinearMap.rTensor_id, LinearMap.rTensor_zero, LinearMap.id_apply, LinearMap.zero_apply,
        add_zero]
    · change (OverRing.map R O (mapLin O (LinearMap.snd _ M N)).op).toLinearMap.rTensor E
        ((prodPsi R O T M N).rTensor E _) = wTen b
      have e₁ := congr($(snd_comp_prodPsi_inl (R := R) (O := O) (T := T) (M := M) (N := N)).rTensor
        E (wTen a))
      have e₂ := congr($(snd_comp_prodPsi_inr (R := R) (O := O) (T := T) (M := M) (N := N)).rTensor
        E (wTen b))
      simp only [LinearMap.rTensor_comp, LinearMap.comp_apply, LinearMap.rTensor_sub,
        LinearMap.rTensor_id, LinearMap.sub_apply, LinearMap.id_apply] at e₁ e₂
      rw [map_add, map_add, e₁, e₂, h']
      abel

/-- **II 4.4.2**, for `W(E)`: the `O`-module `W(E)`, `T ↦ O(T) ⊗_R E`, is good. -/
theorem isGoodModule_wModule : IsGoodModule O (wModule R O E) :=
  ⟨inferInstance, inferInstance⟩

end Good

end SGA.SGA3.ExposeII
