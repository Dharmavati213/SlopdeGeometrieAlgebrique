/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeII.DiagonalizableLie


/-!
# SGA 3, Exposé II, 5.1 for the `𝒪_S`-module `𝓛ie`

`Examples` and `DiagonalizableLie` give 5.1 and 5.1.1 on sections over each `T`. Here the
isomorphism of `𝒪_S`-modules on `Sch/S`.

* `lieCharModuleIso`: for a category with split square-zero thickenings, the `O`-module `𝓛ie` of the
  functor of characters of `M` is `Hom(M, O)` (`LieChar.equiv_dualRestrict`: naturality).
* `lieDiagonalizableModuleIso`: **II 5.1**, `𝓛ie(D_S(M)/S) ≅ ℋom(M, 𝒪_S)` as `𝒪_S`-modules.
* `lieModuleIsoOfIso`: isomorphic group functors have isomorphic `𝓛ie`.
* `lieDiagonalizableModuleIsoTensor`: **II 5.1.1**, `𝓛ie(D_S(M)/S) ≅ M^∨ ⊗ 𝒪_S` for `M` free of
  finite type (`homModuleIsoTensor`: `ℋom(M, O) ≅ O ⊗ M^∨`, natural in `T`).
-/

universe w v u

open CategoryTheory Opposite SquareZero TensorProduct

namespace SGA.SGA3.ExposeII

section General

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ CommRingCat.{w}) [SquareZero O]
  (M : Type w) [CommGroup M]

/-- The `O`-module `T ↦ Hom(M, O(T))`. -/
noncomputable def homModule : PresheafOfModules.{w} (O ⋙ forget₂ CommRingCat RingCat) where
  obj U := ModuleCat.of (O.obj U) (Additive M →+ O.obj U)
  map {U V} f := ModuleCat.ofHom (Y := (ModuleCat.restrictScalars (O.map f).hom).obj
      (ModuleCat.of (O.obj V) (Additive M →+ O.obj V)))
    { toFun φ := (O.map f).hom.toAddMonoidHom.comp φ
      map_add' φ ψ := AddMonoidHom.ext fun m ↦ by
        change (O.map f).hom (φ m + ψ m) = (O.map f).hom (φ m) + (O.map f).hom (ψ m)
        exact map_add _ _ _
      map_smul' a φ := AddMonoidHom.ext fun m ↦ by
        change (O.map f).hom (a * φ m) = (O.map f).hom a * (O.map f).hom (φ m)
        exact map_mul _ _ _ }
  map_id U := by
    ext φ
    exact AddMonoidHom.ext fun m ↦ congr(($(O.map_id U)).hom (φ m))
  map_comp f g := by
    ext φ
    exact AddMonoidHom.ext fun m ↦ congr(($(O.map_comp f g)).hom (φ m))

variable {O M} [IsSplit O]

lemma LieChar.equiv_dualRestrict [ConditionE O (charFunctor O M ⋙ forget GrpCat)] {T T' : C}
    (f : T' ⟶ T) (x : Lie O (charFunctor O M) T (O.obj (op T))) (m : Additive M) :
    LieChar.equiv (Lie.dualRestrict f x) m = res O f (LieChar.equiv x m) := by
  apply LieChar.fun'_eq
  change res O (dualMap O f) (LieChar.value x m.toMul) = _
  rw [LieChar.value_eq_equiv, map_add, map_one, dualMap, res_map_coord]
  rfl

variable (O M) in
/-- **II 5.1** for `𝓛ie`: the `O`-module `𝓛ie` of the functor of characters of `M` is
`Hom(M, O)`, as an isomorphism of `O`-modules (`LieChar.equiv`, natural in `T`). -/
noncomputable def lieCharModuleIso [ConditionE O (charFunctor O M ⋙ forget GrpCat)] :
    lieModule O (charFunctor O M) ≅ homModule O M :=
  PresheafOfModules.isoMk (fun U ↦ (LieChar.equiv (T := U.unop)).toModuleIso) (fun U V f ↦ by
    ext x
    exact AddMonoidHom.ext fun m ↦ LieChar.equiv_dualRestrict f.unop x m)

/-- Isomorphic group functors have isomorphic `O`-modules `𝓛ie`. -/
noncomputable def lieModuleIsoOfIso {G H : Cᵒᵖ ⥤ GrpCat.{w}} [ConditionE O (G ⋙ forget GrpCat)]
    [ConditionE O (H ⋙ forget GrpCat)] (e : G ≅ H) : lieModule O G ≅ lieModule O H :=
  PresheafOfModules.isoMk (fun U ↦ (Lie.mapEquiv (T := U.unop) e).toModuleIso) (fun U V f ↦ by
    ext x
    exact Lie.mapHom_dualRestrict e.hom f.unop x)

end General

section Schemes

open AlgebraicGeometry

variable (S : Scheme.{w}) (M : Type w) [CommGroup M]

/-- **II 5.1**, the isomorphism of sheaves: `𝓛ie(D_S(M)/S) ≅ ℋom(M, 𝒪_S)` as `𝒪_S`-modules on
`Sch/S` (SGA: `≅ M^∨ ⊗ 𝒪_S` if `M` is free of finite type; `lieDiagonalizableEquivTensorDual` on
sections). -/
noncomputable def lieDiagonalizableModuleIso :
    lieModule (structureRing S) (yonedaGrpObj (diagonalizableGroup S M)) ≅
      homModule (structureRing S) M :=
  lieModuleIsoOfIso (diagonalizablePointsIso S M) ≪≫ lieCharModuleIso (structureRing S) M

end Schemes

lemma tensorDualEquiv_apply_tmul {A : Type*} [CommRing A] {L : Type*} [AddCommGroup L]
    [Module.Free ℤ L] [Module.Finite ℤ L] (a : A) (f : Module.Dual ℤ L) (m : L) :
    tensorDualEquiv A L (a ⊗ₜ f) m = f m • a := rfl

lemma tensorDualEquiv_naturality {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    {L : Type*} [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
    (x : A ⊗[ℤ] Module.Dual ℤ L) :
    tensorDualEquiv B L (φ.toIntAlgHom.toLinearMap.rTensor _ x) =
      φ.toAddMonoidHom.comp (tensorDualEquiv A L x) := by
  induction x using TensorProduct.induction_on with
  | zero => ext; simp
  | tmul a f =>
    ext m
    rw [LinearMap.rTensor_tmul, tensorDualEquiv_apply_tmul, AddMonoidHom.comp_apply,
      tensorDualEquiv_apply_tmul]
    simp
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, AddMonoidHom.comp_add]

section Tensor

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ CommRingCat.{w})

/-- The `O`-module `T ↦ O(T) ⊗_ℤ E`, for an abelian group `E` (`W(E ⊗ 𝒪)`). -/
noncomputable def intTensorModule (E : Type w) [AddCommGroup E] :
    PresheafOfModules.{w} (O ⋙ forget₂ CommRingCat RingCat) where
  obj U := ModuleCat.of (O.obj U) (O.obj U ⊗[ℤ] E)
  map {U V} f := ModuleCat.ofHom (Y := (ModuleCat.restrictScalars (O.map f).hom).obj
      (ModuleCat.of (O.obj V) (O.obj V ⊗[ℤ] E)))
    { toFun x := (O.map f).hom.toIntAlgHom.toLinearMap.rTensor E x
      map_add' x y := map_add _ x y
      map_smul' a x := by
        change (O.map f).hom.toIntAlgHom.toLinearMap.rTensor E (a • x) =
          (O.map f).hom a • (O.map f).hom.toIntAlgHom.toLinearMap.rTensor E x
        induction x using TensorProduct.induction_on with
        | zero => rw [smul_zero, map_zero, smul_zero]
        | tmul b e =>
          rw [smul_tmul', LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, smul_tmul', smul_eq_mul,
            smul_eq_mul]
          exact congrArg (· ⊗ₜ e) (map_mul (O.map f).hom a b)
        | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add] }
  map_id U := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    change (O.map (𝟙 U)).hom.toIntAlgHom.toLinearMap.rTensor E x = x
    have : (O.map (𝟙 U)).hom.toIntAlgHom = AlgHom.id ℤ _ :=
      AlgHom.ext fun a ↦ congr(($(O.map_id U)).hom a)
    rw [this, AlgHom.toLinearMap_id, LinearMap.rTensor_id, LinearMap.id_apply]
  map_comp f g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    change (O.map (f ≫ g)).hom.toIntAlgHom.toLinearMap.rTensor E x =
      (O.map g).hom.toIntAlgHom.toLinearMap.rTensor E
        ((O.map f).hom.toIntAlgHom.toLinearMap.rTensor E x)
    have : (O.map (f ≫ g)).hom.toIntAlgHom =
        (O.map g).hom.toIntAlgHom.comp (O.map f).hom.toIntAlgHom :=
      AlgHom.ext fun a ↦ congr(($(O.map_comp f g)).hom a)
    rw [this, AlgHom.comp_toLinearMap, LinearMap.rTensor_comp, LinearMap.comp_apply]

variable (M : Type w) [CommGroup M] [Module.Free ℤ (Additive M)] [Module.Finite ℤ (Additive M)]

/-- `ℋom(M, O) ≅ O ⊗ M^∨` as `O`-modules, for `M` free of finite type. -/
noncomputable def homModuleIsoTensor :
    homModule O M ≅ intTensorModule O (Module.Dual ℤ (Additive M)) :=
  PresheafOfModules.isoMk (fun U ↦ (tensorDualEquiv (O.obj U) (Additive M)).symm.toModuleIso)
    (fun U V f ↦ by
      ext φ
      apply (tensorDualEquiv (O.obj V) (Additive M)).injective
      change tensorDualEquiv _ _ ((tensorDualEquiv _ _).symm
          ((O.map f).hom.toAddMonoidHom.comp φ)) =
        tensorDualEquiv _ _ ((O.map f).hom.toIntAlgHom.toLinearMap.rTensor _
          ((tensorDualEquiv _ _).symm φ))
      rw [LinearEquiv.apply_symm_apply, tensorDualEquiv_naturality]
      congr 1
      exact ((tensorDualEquiv (O.obj U) (Additive M)).apply_symm_apply φ).symm)

end Tensor

section SchemesTensor

open AlgebraicGeometry

variable (S : Scheme.{w}) (M : Type w) [CommGroup M] [Module.Free ℤ (Additive M)]
  [Module.Finite ℤ (Additive M)]

/-- **II 5.1.1**, the isomorphism of sheaves: if `M` is free of finite type (`D_S(M)` is a split
torus), `𝓛ie(D_S(M)/S) ≅ M^∨ ⊗ 𝒪_S` as `𝒪_S`-modules on `Sch/S`. -/
noncomputable def lieDiagonalizableModuleIsoTensor :
    lieModule (structureRing S) (yonedaGrpObj (diagonalizableGroup S M)) ≅
      intTensorModule (structureRing S) (Module.Dual ℤ (Additive M)) :=
  lieDiagonalizableModuleIso S M ≪≫ homModuleIsoTensor (structureRing S) M

end SchemesTensor

end SGA.SGA3.ExposeII
