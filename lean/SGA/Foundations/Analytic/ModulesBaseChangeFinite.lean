/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.LinearAlgebra.TensorProduct.Pi
import SGA.Foundations.Analytic.ModulesBaseChange
import SGA.Foundations.Analytic.ModulesDirectImageComparison

/-!
# The base change map `φP^* (i_* F) → i'_* (φX^* F)` for a finite map `i'`

For a commutative square of locally ringed spaces
```
X' --i'--> P'
|φX        |φP
v          v
X  --i-->  P
```
and an `𝒪_X`-module `F` there is the base change map `baseChangeMap w F`. Suppose that `i'` is closed with
finite fibres and that `X'` is Hausdorff. Then the stalk of `i'_* (φX^* F)` at `x'` is the product of the stalks
of `φX^* F` at the points over `x'`. If moreover, for some open `V ∋ φP(x')`,
* the stalks of `φP^* (i_* F)` at `x'` and of `φX^* F` at the points over `x'` are base changes of
  `Γ(V, i_* F)`, and
* `𝒪_{P',x'} ⊗ Γ(i⁻¹ V, 𝒪_X) = ∏ 𝒪_{X',y}`, the product over the points `y` over `x'`,

then the base change map is an isomorphism (`isIso_baseChangeMap`). For `F = 𝒪_X` this is in
`SGA.Foundations.Analytic.ModulesDirectImageComparison`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory Limits Opposite TopologicalSpace TensorProduct

/-- Let `K ⊗_A B = ∏ L_y`, a finite product, let `M` be a `B`-module, `P = K ⊗_A M` and
`N_y = L_y ⊗_B M`. A map `P → ∏ N_y` that is compatible with the maps from `M` is bijective. -/
lemma Function.Bijective.of_isBaseChange_pi {A B K : Type*} [CommRing A] [CommRing B] [CommRing K]
    [Algebra A B] [Algebra A K] {J : Type*} [Finite J] {L : J → Type*} [∀ y, CommRing (L y)]
    [∀ y, Algebra A (L y)] [∀ y, Algebra B (L y)] [∀ y, IsScalarTower A B (L y)]
    [Algebra K (∀ y, L y)] [IsScalarTower A K (∀ y, L y)] [Algebra.IsPushout A K B (∀ y, L y)]
    {M : Type*} [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    {P : Type*} [AddCommGroup P] [Module A P] [Module K P] [IsScalarTower A K P]
    {N : J → Type*} [∀ y, AddCommGroup (N y)] [∀ y, Module B (N y)] [∀ y, Module (L y) (N y)]
    [∀ y, IsScalarTower B (L y) (N y)]
    {g : M →ₗ[A] P} (hg : IsBaseChange K g) {h : ∀ y, M →ₗ[B] N y}
    (hh : ∀ y, IsBaseChange (L y) (h y)) (F : P →+ ∀ y, N y)
    (hF : ∀ (k : K) (m : M) (y : J), F (k • g m) y = algebraMap K (∀ y, L y) k y • h y m) :
    Function.Bijective F := by
  classical
  have := Fintype.ofFinite J
  let e₁ : K ⊗[A] M ≃ (∀ y, L y) ⊗[B] M :=
    (Algebra.IsPushout.cancelBaseChange A K B (∀ y, L y) M).symm.toEquiv
  let e₂ : (∀ y, L y) ⊗[B] M ≃ ∀ y, L y ⊗[B] M := (TensorProduct.piLeft B M L).toEquiv
  let e₃ : (∀ y, L y ⊗[B] M) ≃ ∀ y, N y := Equiv.piCongrRight fun y ↦ (hh y).equiv.toEquiv
  let E : K ⊗[A] M →+ ∀ y, N y :=
    { toFun z := e₃ (e₂ (e₁ z))
      map_zero' := by
        funext y
        change (hh y).equiv (TensorProduct.piLeft B M L
          ((Algebra.IsPushout.cancelBaseChange A K B (∀ y, L y) M).symm 0) y) = 0
        rw [map_zero, map_zero]
        exact map_zero _
      map_add' a b := by
        funext y
        change (hh y).equiv (TensorProduct.piLeft B M L
          ((Algebra.IsPushout.cancelBaseChange A K B (∀ y, L y) M).symm (a + b)) y) = _
        rw [map_add, map_add]
        exact map_add _ _ _ }
  have key' : F.comp (hg.equiv : K ⊗[A] M →+ P) = E := by
    refine DFunLike.ext _ _ fun z ↦ ?_
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul k m =>
      funext y
      change F (hg.equiv (k ⊗ₜ m)) y = (hh y).equiv (TensorProduct.piLeft B M L
        ((Algebra.IsPushout.cancelBaseChange A K B (∀ y, L y) M).symm (k ⊗ₜ m)) y)
      rw [hg.equiv_tmul, hF, Algebra.IsPushout.cancelBaseChange_symm_tmul]
      have h₁ : TensorProduct.piLeft B M L (algebraMap K (∀ y, L y) k ⊗ₜ m) y =
          algebraMap K (∀ y, L y) k y ⊗ₜ[B] m := by
        simp
      rw [h₁, (hh y).equiv_tmul]
  have key (z : K ⊗[A] M) : F (hg.equiv z) = e₃ (e₂ (e₁ z)) := DFunLike.congr_fun key' z
  have hcomp : (F : P → ∀ y, N y) = e₃ ∘ e₂ ∘ e₁ ∘ hg.equiv.symm := by
    funext p
    simp only [Function.comp_apply, ← key, LinearEquiv.apply_symm_apply]
  rw [hcomp]
  exact e₃.bijective.comp (e₂.bijective.comp (e₁.bijective.comp hg.equiv.symm.bijective))

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

section Stalk

variable {X Y : LocallyRingedSpace.{u}} (f : X ⟶ Y) (M : X.Modules)

/-- The map from the stalk of `f_* M` to the product of the stalks of `M` over the point is compatible with
the action of the local ring. -/
lemma stalkPushforwardToPiAb_smul (x : Y) (a : Y.presheaf.stalk x)
    (t : ((pushforward f).obj M).presheaf.stalk x) (y : f.base ⁻¹' {x}) :
    (TopCat.Presheaf.stalkPushforwardToPiAb f.base M.presheaf x).hom (a • t) y =
      (show X.presheaf.stalk y.1 from fiberStalkMap f x a y) •
        (show M.presheaf.stalk y.1 from
          (TopCat.Presheaf.stalkPushforwardToPiAb f.base M.presheaf x).hom t y) := by
  obtain ⟨W, hW, a, rfl⟩ := Y.presheaf.exists_germ_eq a
  obtain ⟨W', hle, hW', t, rfl⟩ :=
    ((pushforward f).obj M).presheaf.exists_le_germ_eq t hW
  rw [← Y.presheaf.germ_res_apply (homOfLE hle) x hW' a, ← germ_smul]
  erw [TopCat.Presheaf.stalkPushforwardToPiAb_germ, TopCat.Presheaf.stalkPushforwardToPiAb_germ]
  rw [fiberStalkMap_germ]
  exact germ_smul M y.1 _ _ _ _

end Stalk

variable {X P X' P' : LocallyRingedSpace.{u}} {i : X ⟶ P} {φX : X' ⟶ X} {φP : P' ⟶ P}
  {i' : X' ⟶ P'} (w : i' ≫ φP = φX ≫ i) (F : X.Modules)

include w in
/-- A point over `x'` is mapped into `i⁻¹ V` if `φP(x') ∈ V`. -/
lemma mem_preimage_of_mem_fiber (x' : P') (V : Opens P) (hV : φP.base x' ∈ V) (y : i'.base ⁻¹' {x'}) :
    φX.base y.1 ∈ (Opens.map i.base).obj V := by
  change i.base (φX.base y.1) ∈ V
  have h := congrArg (fun k : X' ⟶ P ↦ k.base y.1) w
  change φP.base (i'.base y.1) = i.base (φX.base y.1) at h
  rw [← h, Set.mem_singleton_iff.mp y.2]
  exact hV

/-- **Stalkwise criterion for the base change map.** At `x'`, the stalk of `φP^* (i_* F) → i'_* (φX^* F)` is
bijective if `i'` is closed with finite fibres, `X'` is Hausdorff, and for some open `V ∋ φP(x')`:
* `Γ(V, i_* F) → (φP^* i_* F)_{x'}` and `Γ(i⁻¹ V, F) → (φX^* F)_y`, for the points `y` over `x'`, are base
  changes;
* `𝒪_{P',x'} ⊗ Γ(i⁻¹ V, 𝒪_X) = ∏ 𝒪_{X',y}`. -/
theorem bijective_stalkMap_baseChangeMap [T2Space X'.toPresheafedSpace]
    (hi' : IsClosedMap i'.base) (x' : P') (hfin : (i'.base ⁻¹' {x'}).Finite) (V : Opens P)
    (hV : φP.base x' ∈ V)
    (hg : IsBaseChangePullbackUnitGerm φP ((pushforward i).obj F) x' V hV)
    (hh : ∀ y : i'.base ⁻¹' {x'}, IsBaseChangePullbackUnitGerm φX F y.1 ((Opens.map i.base).obj V)
      (mem_preimage_of_mem_fiber w x' V hV y))
    (hp : IsPushout (i.c.app (op V)) (φP.c.app (op V) ≫ P'.presheaf.germ _ x' hV)
      (fiberSectionGerms w x' V hV) (fiberStalkMap i' x')) :
    Function.Bijective (stalkMap (baseChangeMap w F) x') := by
  let W := (Opens.map i.base).obj V
  let A := P.presheaf.obj (op V)
  let K := P'.presheaf.stalk x'
  let B := X.presheaf.obj (op W)
  let J := i'.base ⁻¹' {x'}
  let L (y : J) : Type u := X'.presheaf.stalk y.1
  let N (y : J) : Type u := ((pullback φX).obj F).presheaf.stalk y.1
  let M := F.val.obj (op W)
  let G := (pushforward i).obj F
  let Px : Type u := ((pullback φP).obj G).presheaf.stalk x'
  let _ (y : J) : CommRing (L y) := inferInstanceAs (CommRing (X'.presheaf.stalk y.1))
  let _ (y : J) : AddCommGroup (N y) :=
    inferInstanceAs (AddCommGroup (((pullback φX).obj F).presheaf.stalk y.1))
  let _ (y : J) : Module (L y) (N y) :=
    inferInstanceAs (Module (X'.presheaf.stalk y.1) (((pullback φX).obj F).presheaf.stalk y.1))
  let _ : AddCommGroup Px :=
    inferInstanceAs (AddCommGroup (((pullback φP).obj G).presheaf.stalk x'))
  let _ : Module K Px :=
    inferInstanceAs (Module (P'.presheaf.stalk x') (((pullback φP).obj G).presheaf.stalk x'))
  have : Finite J := hfin
  let _ : Algebra A K := stalkSectionsAlgebra φP x' V hV
  let _ : Algebra A B := (i.c.app (op V)).hom.toAlgebra
  let _ (y : J) : Algebra B (L y) :=
    stalkSectionsAlgebra φX y.1 W (mem_preimage_of_mem_fiber w x' V hV y)
  let _ (y : J) : Algebra A (L y) := ((algebraMap B (L y)).comp (algebraMap A B)).toAlgebra
  have (y : J) : IsScalarTower A B (L y) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra K (∀ y, L y) := (fiberStalkMap i' x').hom.toAlgebra
  have : IsScalarTower A K (∀ y, L y) := IsScalarTower.of_algebraMap_eq fun a ↦
    congrArg (fun φ ↦ φ.hom a) hp.w
  have hp' : IsPushout (CommRingCat.ofHom (algebraMap A B)) (CommRingCat.ofHom (algebraMap A K))
      (CommRingCat.ofHom (algebraMap B (∀ y, L y))) (CommRingCat.ofHom (algebraMap K (∀ y, L y))) := hp
  have : Algebra.IsPushout A K B (∀ y, L y) := (CommRingCat.isPushout_iff_isPushout.mp hp').symm
  let _ : Module A M := Module.compHom _ (algebraMap A B)
  have : IsScalarTower A B M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : Module A Px := Module.compHom _ (algebraMap A K)
  have : IsScalarTower A K Px := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ (y : J) : Module B (N y) := Module.compHom _ (algebraMap B (L y))
  have (y : J) : IsScalarTower B (L y) (N y) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let e : M ≃ₗ[A] G.val.obj (op V) :=
    { toFun b := b
      invFun b := b
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv _ := rfl
      right_inv _ := rfl }
  have hg' : IsBaseChange K ((pullbackUnitGerm φP G x' V hV) ∘ₗ e.toLinearMap) :=
    IsBaseChange.comp_equiv e _ hg
  let T : Px →+ ∀ y, N y :=
    { toFun p := (TopCat.Presheaf.stalkPushforwardToPiAb i'.base
        ((pullback φX).obj F).presheaf x').hom (stalkMap (baseChangeMap w F) x' p)
      map_zero' := by rw [map_zero, map_zero]
      map_add' p p' := by rw [map_add, map_add] }
  have hT : Function.Bijective T := by
    let h (y : J) : M →ₗ[B] N y :=
      pullbackUnitGerm φX F y.1 W (mem_preimage_of_mem_fiber w x' V hV y)
    have hh' (y : J) : IsBaseChange (L y) (h y) := hh y
    refine Function.Bijective.of_isBaseChange_pi (A := A) (B := B) (K := K) (L := L) (N := N) hg' hh' T
      fun k m y ↦ ?_
    change (TopCat.Presheaf.stalkPushforwardToPiAb i'.base ((pullback φX).obj F).presheaf x').hom
      (stalkMap (baseChangeMap w F) x' (k • pullbackUnitGerm φP G x' V hV m)) y = _
    rw [map_smul, stalkPushforwardToPiAb_smul]
    refine congrArg (fun n : N y ↦ (show L y from fiberStalkMap i' x' k y) • n) ?_
    rw [pullbackUnitGerm_apply, stalkMap_baseChangeMap_germ_unit]
    erw [TopCat.Presheaf.stalkPushforwardToPiAb_germ]
    rw [baseChangeAdjoint_val_app]
    erw [TopCat.Presheaf.germ_res_apply]
    rfl
  have he := TopCat.Presheaf.bijective_stalkPushforwardToPiAb i'.base
    ((pullback φX).obj F).presheaf x' hi' hfin ((pullback φX).obj F).isSheaf
  exact (Function.Bijective.of_comp_iff' he _).mp hT

/-- **Stalkwise criterion for the base change map.** `φP^* (i_* F) → i'_* (φX^* F)` is an isomorphism if `i'` is
closed with finite fibres, `X'` is Hausdorff, and at every point of `P'` the hypotheses of
`bijective_stalkMap_baseChangeMap` hold for some open set `V`. -/
theorem isIso_baseChangeMap [T2Space X'.toPresheafedSpace] (hi' : IsClosedMap i'.base)
    (hfin : ∀ x', (i'.base ⁻¹' {x'}).Finite)
    (H : ∀ x' : P', ∃ (V : Opens P) (hV : φP.base x' ∈ V),
      IsBaseChangePullbackUnitGerm φP ((pushforward i).obj F) x' V hV ∧
      (∀ y : i'.base ⁻¹' {x'}, IsBaseChangePullbackUnitGerm φX F y.1 ((Opens.map i.base).obj V)
        (mem_preimage_of_mem_fiber w x' V hV y)) ∧
      IsPushout (i.c.app (op V)) (φP.c.app (op V) ≫ P'.presheaf.germ _ x' hV)
        (fiberSectionGerms w x' V hV) (fiberStalkMap i' x')) :
    IsIso (baseChangeMap w F) := by
  have hbij (x' : P') : Function.Bijective (stalkMap (baseChangeMap w F) x') := by
    obtain ⟨V, hV, hg, hh, hp⟩ := H x'
    exact bijective_stalkMap_baseChangeMap w F hi' x' (hfin x') V hV hg hh hp
  have : Mono (baseChangeMap w F) := (mono_iff_stalkFunctor_map_mono _).2 fun x' ↦
    (ModuleCat.mono_iff_injective _).2 (hbij x').1
  have : Epi (baseChangeMap w F) := (epi_iff_stalkFunctor_map_epi _).2 fun x' ↦
    (ModuleCat.epi_iff_surjective _).2 (hbij x').2
  exact isIso_of_mono_of_epi _

end AlgebraicGeometry.LocallyRingedSpace.Modules
