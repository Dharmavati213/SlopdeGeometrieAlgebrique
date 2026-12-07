/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXII.RelativeExistence
import StacksFrontier.AlgebraicGeometry.Chow.ZeroCyclesCotangentCut

/-!
# The layers of a formal module

Let `F̂ = (F_n)` be a coherent module on the formal completion of `X` along `X₀ = V(t)`, where `t` is a section of an
invertible module `L`. Suppose that `t` is `F̂`-regular (`IsRegularAlong`). Then multiplication by `t^{j+1}` gives exact
sequences `0 → F_n(-(j+1)) → F_{n+j+1} → F_j → 0` (`exists_shortExact_transition`).
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TensorProduct
open Stacks.ModuleSkyscraper (modulesStalkFunctor)
open Stacks.Divisors (twistPow)
open Stacks.Algebraization (tensorPowScheme)
open Stacks.SheafOfModules.Invertible (sectionPow' sectionsDegreeOne tensorPowerModule')

namespace SGA.SGA2.ExposeXII

section Stalk

variable {X : Scheme.{u}} {I : X.IdealSheafData} (F : Stacks.Coherent.CoherentAdicSystems I)

/-- The stalk of a transition map of a formal module. -/
abbrev stalkTransition (x : X) {a b : ℕ} (h : a ≤ b) :
    (modulesStalkFunctor X x).obj (F.obj.obj (op b)) →ₗ[X.presheaf.stalk x]
      (modulesStalkFunctor X x).obj (F.obj.obj (op a)) :=
  ((modulesStalkFunctor X x).map (C := X.Modules) (F.obj.map (homOfLE h).op)).hom

theorem stalkTransition_comp (x : X) {a b c : ℕ} (h : a ≤ b) (h' : b ≤ c)
    (y : (modulesStalkFunctor X x).obj (F.obj.obj (op c))) :
    stalkTransition F x h (stalkTransition F x h' y) = stalkTransition F x (h.trans h') y := by
  have h1 : F.obj.map (homOfLE (h.trans h')).op = F.obj.map (homOfLE h').op ≫ F.obj.map (homOfLE h).op := by
    rw [← Functor.map_comp]
    rfl
  have h2 := congrArg (fun χ ↦ (modulesStalkFunctor X x).map (C := X.Modules) χ) h1
  rw [Functor.map_comp] at h2
  exact (congrArg (fun χ ↦ χ.hom y) h2).symm

theorem stalkTransition_self (x : X) {a : ℕ} (y : (modulesStalkFunctor X x).obj (F.obj.obj (op a))) :
    stalkTransition F x le_rfl y = y := by
  have h1 : F.obj.map (homOfLE (le_refl a)).op = 𝟙 _ := F.obj.map_id _
  have h2 := congrArg (fun χ ↦ (modulesStalkFunctor X x).map (C := X.Modules) χ) h1
  rw [CategoryTheory.Functor.map_id] at h2
  exact congrArg (fun χ ↦ χ.hom y) h2

theorem surjective_stalkTransition (x : X) {a b : ℕ} (h : a ≤ b) : Function.Surjective (stalkTransition F x h) := by
  have : Epi (F.obj.map (homOfLE h).op) := F.property.epi_map h
  have : Epi ((modulesStalkFunctor X x).map (C := X.Modules) (F.obj.map (homOfLE h).op)) := Functor.map_epi _ _
  exact (ModuleCat.epi_iff_surjective _).mp inferInstance

/-- The kernel of `F_b → F_a` is `I^{a+1} F_b`, on stalks. -/
theorem ker_stalkTransition (x : X) {a b : ℕ} (h : a ≤ b) :
    LinearMap.ker (stalkTransition F x h) =
      IdealSheafData.stalk I x ^ (a + 1) • (⊤ : Submodule (X.presheaf.stalk x) _) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  induction c with
  | zero =>
    refine le_antisymm (fun y hy ↦ ?_) ?_
    · have h0 : y = 0 := (stalkTransition_self F x y).symm.trans hy
      rw [h0]
      exact zero_mem _
    · -- `I^{a+1}` kills `F_a`
      have hker := Stacks.Algebraization.ker_stalk_coherentAdicTransition F x a
      have hsurj := Stacks.Algebraization.surjective_stalk_coherentAdicTransition F x a
      have h1 : IdealSheafData.stalk I x ^ (a + 1) •
          (⊤ : Submodule (X.presheaf.stalk x) ((modulesStalkFunctor X x).obj (F.obj.obj (op a)))) = ⊥ := by
        rw [← LinearMap.range_eq_top.2 hsurj, ← Submodule.map_top, ← Submodule.map_smul'', ← hker, eq_bot_iff]
        rintro _ ⟨z, hz, rfl⟩
        exact hz
      exact h1.trans_le bot_le
  | succ c ih =>
    have hker := Stacks.Algebraization.ker_stalk_coherentAdicTransition F x (a + c)
    have hsurj := Stacks.Algebraization.surjective_stalk_coherentAdicTransition F x (a + c)
    have hcomp : stalkTransition F x h =
        (stalkTransition F x (Nat.le_add_right a c)).comp (stalkTransition F x (Nat.le_succ (a + c))) :=
      LinearMap.ext fun y ↦ (stalkTransition_comp F x (Nat.le_add_right a c) (Nat.le_succ (a + c)) y).symm
    rw [hcomp, LinearMap.ker_comp, ih (Nat.le_add_right a c), ← LinearMap.range_eq_top.2 hsurj, ← Submodule.map_top,
      ← Submodule.map_smul'']
    refine (Submodule.comap_map_eq _ _).trans (sup_eq_left.2 ?_)
    refine hker.trans_le (Submodule.smul_mono_left (Ideal.pow_le_pow_right ?_))
    omega

variable {F}

/-- If `t` is `F̂`-regular, an element of `F_{n+k}` killed by `t^k` is zero in `F_n`. -/
theorem stalkTransition_eq_zero_of_pow_smul {x : X} {a : X.presheaf.stalk x}
    (hreg : ∀ (n : ℕ) (y : (modulesStalkFunctor X x).obj (F.obj.obj (op (n + 1)))), a • y = 0 →
      stalkTransition F x (Nat.le_succ n) y = 0)
    (n k : ℕ) (y : (modulesStalkFunctor X x).obj (F.obj.obj (op (n + k)))) (hy : a ^ k • y = 0) :
    stalkTransition F x (Nat.le_add_right n k) y = 0 := by
  induction k with
  | zero =>
    rw [pow_zero, one_smul] at hy
    rw [hy, map_zero]
  | succ k ih =>
    rw [pow_succ', mul_smul] at hy
    have h1 := hreg (n + k) (a ^ k • y) hy
    rw [map_smul] at h1
    exact (stalkTransition_comp F x (Nat.le_add_right n k) (Nat.le_succ (n + k)) y).symm.trans (ih _ h1)

end Stalk

section Layers

variable {X : Scheme.{u}}

/-- On stalks, tensoring with an invertible module `N` on the left does not change a module. -/
theorem exists_tensorLeft_stalk (N : X.Modules) [Stacks.Ample.IsInvertibleModule X N] (x : X) :
    ∃ α : ∀ M : X.Modules, (modulesStalkFunctor X x).obj (Scheme.Modules.tensorObj N M) ≃ₗ[X.presheaf.stalk x]
        (modulesStalkFunctor X x).obj M,
      ∀ {M M' : X.Modules} (g : M ⟶ M') (z : (modulesStalkFunctor X x).obj (Scheme.Modules.tensorObj N M)),
        α M' (((modulesStalkFunctor X x).map (Scheme.Modules.tensorLeftMap N g)).hom z) =
          ((modulesStalkFunctor X x).map g).hom (α M z) := by
  obtain ⟨U, hxU, e, hβ⟩ := Stacks.Chow.exists_affineOpen_linearEquiv_isStalkBasis N x
  let c : N.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] X.presheaf.stalk x := hβ.coord
  refine ⟨fun M ↦ (tensorStalkEquiv N M x).trans
    ((TensorProduct.congr c (LinearEquiv.refl _ _)).trans (TensorProduct.lid _ _)), fun {M M'} g z ↦ ?_⟩
  have h1 : tensorStalkEquiv N M' x (((modulesStalkFunctor X x).map (Scheme.Modules.tensorLeftMap N g)).hom z) =
      LinearMap.lTensor (N.presheaf.stalk x) (AlgebraicGeometry.stalkLinearMap M M' g x) (tensorStalkEquiv N M x z) :=
    (congrArg (tensorStalkEquiv N M' x)
      (Stacks.Coherent.modulesStalkFunctor_map_eq_stalkLinearMap (Scheme.Modules.tensorLeftMap N g) x z)).trans
      (Stacks.EnriquesSeveriZariski.tensorStalkEquiv_tensorLeftMap N g x z)
  have h2 : ∀ w : N.presheaf.stalk x ⊗[X.presheaf.stalk x] M.presheaf.stalk x,
      TensorProduct.lid _ _ (TensorProduct.congr c (LinearEquiv.refl _ _)
        (LinearMap.lTensor (N.presheaf.stalk x) (AlgebraicGeometry.stalkLinearMap M M' g x) w)) =
      AlgebraicGeometry.stalkLinearMap M M' g x
        (TensorProduct.lid _ _ (TensorProduct.congr c (LinearEquiv.refl _ (M.presheaf.stalk x)) w)) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      rw [LinearMap.lTensor_tmul, TensorProduct.congr_tmul, TensorProduct.congr_tmul, TensorProduct.lid_tmul,
        TensorProduct.lid_tmul, LinearEquiv.refl_apply, LinearEquiv.refl_apply, map_smul]
  refine Eq.trans ?_ (Stacks.Coherent.modulesStalkFunctor_map_eq_stalkLinearMap g x _).symm
  exact (congrArg (fun w ↦ TensorProduct.lid _ _ (TensorProduct.congr c (LinearEquiv.refl _ _) w)) h1).trans
    (h2 (tensorStalkEquiv N M x z))

/-- On stalks, multiplication by a section `s` of an invertible module `N` is multiplication by an equation of the zero
scheme of `s`. -/
theorem exists_tensorSection_stalk (N : X.Modules) [Stacks.Ample.IsInvertibleModule X N] (s : Γ(N, ⊤)) (M : X.Modules)
    (x : X) :
    ∃ (b : X.presheaf.stalk x) (β : (modulesStalkFunctor X x).obj
        (Scheme.Modules.tensorObj M (Stacks.Ample.unitModule X)) ≃ₗ[X.presheaf.stalk x]
        (modulesStalkFunctor X x).obj (Scheme.Modules.tensorObj M N)),
      IdealSheafData.stalk (zeroScheme X N s) x = Ideal.span {b} ∧
      ∀ z, ((modulesStalkFunctor X x).map (Scheme.Modules.tensorLeftMap M
        (Stacks.EnriquesSeveriZariski.sectionHom N s))).hom z = b • β z := by
  obtain ⟨U, hxU, e, hβ⟩ := Stacks.Chow.exists_affineOpen_linearEquiv_isStalkBasis N x
  obtain ⟨a, ha⟩ : ∃ a, e (N.presheaf.map (homOfLE le_top).op s) = a := ⟨_, rfl⟩
  let g₀ : N.presheaf.stalk x := N.presheaf.germ U.1 x hxU (e.symm 1)
  let b : X.presheaf.stalk x := (X.presheaf.germ U.1 x hxU).hom a
  have hres : N.presheaf.map (homOfLE (le_top : (U : X.Opens) ≤ ⊤)).op s = a • e.symm 1 := by
    rw [← ha]
    conv_lhs => rw [← e.symm_apply_apply (N.presheaf.map (homOfLE le_top).op s)]
    simpa using e.symm.map_smul (e (N.presheaf.map (homOfLE le_top).op s)) (1 : Γ(X, U.1))
  have hgerm : (N.presheaf.Γgerm x).hom s = b • g₀ := by
    rw [← TopCat.Presheaf.Γgerm_res_apply (i := homOfLE (le_top : (U : X.Opens) ≤ ⊤)) N.presheaf x hxU s, hres]
    exact Stacks.ModuleStalk.germ_smul N x U.1 hxU _ _
  let c : N.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] X.presheaf.stalk x := hβ.coord
  let γ : (Stacks.Ample.unitModule X).presheaf.stalk x ≃ₗ[X.presheaf.stalk x] N.presheaf.stalk x :=
    (Stacks.Ample.unitStalkEquiv X x).trans c.symm
  have hγ : ∀ w, γ w = Stacks.Ample.unitStalkEquiv X x w • g₀ := fun w ↦ rfl
  let g := Stacks.EnriquesSeveriZariski.sectionHom N s
  have hg : ∀ w, AlgebraicGeometry.stalkLinearMap _ _ g x w = b • γ w := fun w ↦ by
    rw [hγ, smul_comm, ← hgerm]
    exact Stacks.EnriquesSeveriZariski.stalkLinearMap_sectionHom N s x w
  refine ⟨b, (tensorStalkEquiv M (Stacks.Ample.unitModule X) x).trans
    ((LinearEquiv.lTensor (M.presheaf.stalk x) γ).trans (tensorStalkEquiv M N x).symm),
    Stacks.Divisors.stalk_zeroScheme_eq_span_germ N s U e a ha x hxU, fun z ↦ ?_⟩
  have h1 : tensorStalkEquiv M N x (((modulesStalkFunctor X x).map (Scheme.Modules.tensorLeftMap M g)).hom z) =
      LinearMap.lTensor (M.presheaf.stalk x) (AlgebraicGeometry.stalkLinearMap _ _ g x)
        (tensorStalkEquiv M _ x z) :=
    (congrArg (tensorStalkEquiv M N x)
      (Stacks.Coherent.modulesStalkFunctor_map_eq_stalkLinearMap (Scheme.Modules.tensorLeftMap M g) x z)).trans
      (Stacks.EnriquesSeveriZariski.tensorStalkEquiv_tensorLeftMap M g x z)
  have h2 : AlgebraicGeometry.stalkLinearMap _ _ g x = b • γ.toLinearMap := LinearMap.ext hg
  refine (tensorStalkEquiv M N x).injective (h1.trans ?_)
  have h3 : ∀ y, tensorStalkEquiv M N x (b • (tensorStalkEquiv M N x).symm y) = b • y := fun y ↦ by
    rw [map_smul, LinearEquiv.apply_symm_apply]
  rw [h2, LinearMap.lTensor_smul]
  exact (h3 (LinearMap.lTensor _ γ.toLinearMap (tensorStalkEquiv M _ x z))).symm

/-- A map of modules is zero if it is zero on stalks. -/
theorem hom_eq_zero_of_stalk {A B : X.Modules} (f : A ⟶ B)
    (h : ∀ (x : X) (z : (modulesStalkFunctor X x).obj A), ((modulesStalkFunctor X x).map f).hom z = 0) : f = 0 := by
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
  refine ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
  refine TopCat.Presheaf.section_ext ⟨B.presheaf, B.isSheaf⟩ U _ _ fun x hx ↦ ?_
  have h1 := h x (A.presheaf.germ U x hx σ)
  have h2 := (Stacks.ModuleSkyscraper.modulesStalkFunctor_map_germ x f U hx σ).symm.trans h1
  exact h2.trans (map_zero (B.presheaf.germ U x hx).hom).symm

/-- Let `π : A → B` and `ρ : A → C` be surjective, and let `s` be a section of an invertible module `N`, with equation `a`
at `x`. Suppose that at each `x` the kernel of `ρ` is `aA`, and that the kernel of `π` is the set of elements killed by
`a`. Then multiplication by `s` gives an exact sequence `0 → N⁻¹ ⊗ B → A → C → 0`. -/
theorem exists_shortExact_of_stalk [IsLocallyNoetherian X] (N' N : X.Modules) [Stacks.Ample.IsInvertibleModule X N']
    [Stacks.Ample.IsInvertibleModule X N] (s : Γ(N, ⊤)) {A B C : X.Modules} (π : A ⟶ B) (ρ : A ⟶ C) [Epi π] [Epi ρ]
    (κ : Scheme.Modules.tensorObj (Scheme.Modules.tensorObj N' A) N ≅ A)
    (hstalk : ∀ x : X, ∃ a : X.presheaf.stalk x, IdealSheafData.stalk (zeroScheme X N s) x = Ideal.span {a} ∧
      LinearMap.ker ((modulesStalkFunctor X x).map ρ).hom = Ideal.span {a} • (⊤ : Submodule (X.presheaf.stalk x) _) ∧
      ∀ y, a • y = 0 ↔ ((modulesStalkFunctor X x).map π).hom y = 0) :
    ∃ (ψ : Scheme.Modules.tensorObj N' B ⟶ A) (w : ψ ≫ ρ = 0), (ShortComplex.mk ψ ρ w).ShortExact := by
  let Φ (x : X) := modulesStalkFunctor X x
  let ru := Stacks.SheafOfModules.Invertible.tensorProductRightUnitor X.presheaf
    (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) (Scheme.Modules.tensorObj N' A)
  let φ : Scheme.Modules.tensorObj N' A ⟶ A := ru.inv ≫
    Scheme.Modules.tensorLeftMap (Scheme.Modules.tensorObj N' A) (Stacks.EnriquesSeveriZariski.sectionHom N s) ≫ κ.hom
  let q : Scheme.Modules.tensorObj N' A ⟶ Scheme.Modules.tensorObj N' B := Scheme.Modules.tensorLeftMap N' π
  -- `φ` on stalks
  have hφ : ∀ x, ∃ (a : X.presheaf.stalk x) (β : (Φ x).obj (Scheme.Modules.tensorObj N' A) ≃ₗ[X.presheaf.stalk x]
      (Φ x).obj A), LinearMap.ker ((Φ x).map ρ).hom = Ideal.span {a} • (⊤ : Submodule (X.presheaf.stalk x) _) ∧
      (∀ y, a • y = 0 ↔ ((Φ x).map π).hom y = 0) ∧ ∀ z, ((Φ x).map φ).hom z = a • β z := by
    intro x
    obtain ⟨b, β, hb, hβ⟩ := exists_tensorSection_stalk N s (Scheme.Modules.tensorObj N' A) x
    obtain ⟨a, ha, hker, hreg⟩ := hstalk x
    have hab : Ideal.span {a} = Ideal.span {b} := ha.symm.trans hb
    refine ⟨b, ((Φ x).mapIso ru.symm).toLinearEquiv.trans (β.trans ((Φ x).mapIso κ).toLinearEquiv), hab ▸ hker,
      fun y ↦ (Iff.trans ?_ (hreg y)), fun z ↦ ?_⟩
    · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hab ▸ Ideal.mem_span_singleton_self a : a ∈ Ideal.span {b})
      obtain ⟨c', hc'⟩ := Ideal.mem_span_singleton'.1 (hab ▸ Ideal.mem_span_singleton_self b : b ∈ Ideal.span {a})
      exact ⟨fun h ↦ by rw [← hc, mul_smul, h, smul_zero], fun h ↦ by rw [← hc', mul_smul, h, smul_zero]⟩
    · have h1 : (Φ x).map φ = (Φ x).map ru.inv ≫ (Φ x).map (Scheme.Modules.tensorLeftMap
          (Scheme.Modules.tensorObj N' A) (Stacks.EnriquesSeveriZariski.sectionHom N s)) ≫ (Φ x).map κ.hom :=
        ((Φ x).map_comp ru.inv _).trans (congrArg ((Φ x).map ru.inv ≫ ·) ((Φ x).map_comp _ κ.hom))
      refine (congrArg (fun χ ↦ χ.hom z) h1).trans ?_
      refine (congrArg ((Φ x).map κ.hom).hom (hβ _)).trans ?_
      rw [map_smul]
      rfl
  -- `q` on stalks
  have hq : ∀ x, ∃ (α : (Φ x).obj (Scheme.Modules.tensorObj N' A) ≃ₗ[X.presheaf.stalk x] (Φ x).obj A)
      (α' : (Φ x).obj (Scheme.Modules.tensorObj N' B) ≃ₗ[X.presheaf.stalk x] (Φ x).obj B),
      ∀ z, α' (((Φ x).map q).hom z) = ((Φ x).map π).hom (α z) := by
    intro x
    obtain ⟨α, hα⟩ := exists_tensorLeft_stalk N' x
    exact ⟨α A, α B, fun z ↦ hα π z⟩
  have hπs : ∀ x, Function.Surjective ((Φ x).map π).hom := fun x ↦
    (ModuleCat.epi_iff_surjective _).mp (Functor.map_epi (Φ x) π)
  have hqs : ∀ x, Function.Surjective ((Φ x).map q).hom := fun x y ↦ by
    obtain ⟨α, α', h⟩ := hq x
    obtain ⟨z, hz⟩ := hπs x (α' y)
    refine ⟨α.symm z, α'.injective ?_⟩
    rw [h, α.apply_symm_apply, hz]
  have : Epi q := (AlgebraicGeometry.SheafOfModules.epi_iff_surjective_stalkMap (O := X.ringCatSheaf) q).2 hqs
  have hiff : ∀ (x : X) z, ((Φ x).map φ).hom z = 0 ↔ ((Φ x).map q).hom z = 0 := by
    intro x z
    obtain ⟨a, β, -, hreg, hβ⟩ := hφ x
    obtain ⟨α, α', h⟩ := hq x
    rw [hβ, ← map_smul, LinearEquiv.map_eq_zero_iff, ← LinearEquiv.map_eq_zero_iff α, map_smul, hreg, ← h,
      LinearEquiv.map_eq_zero_iff]
  have hzero : kernel.ι q ≫ φ = 0 := hom_eq_zero_of_stalk _ fun x z ↦ by
    have h1 : ((Φ x).map q).hom (((Φ x).map (kernel.ι q)).hom z) = 0 := by
      have h2 := congrArg (fun χ ↦ ((Φ x).map χ).hom z) (kernel.condition q)
      rw [Functor.map_comp, Functor.map_zero] at h2
      exact h2
    have h3 := (hiff x _).2 h1
    rw [Functor.map_comp]
    exact h3
  let ψ : Scheme.Modules.tensorObj N' B ⟶ A := Abelian.epiDesc q φ hzero
  have hψ : q ≫ ψ = φ := Abelian.comp_epiDesc q φ hzero
  have hψs : ∀ (x : X) z, ((Φ x).map ψ).hom (((Φ x).map q).hom z) = ((Φ x).map φ).hom z := fun x z ↦ by
    have h2 := congrArg (fun χ ↦ ((Φ x).map χ).hom z) hψ
    rw [Functor.map_comp] at h2
    exact h2
  have hcomp : ψ ≫ ρ = 0 := hom_eq_zero_of_stalk _ fun x z ↦ by
    obtain ⟨z', rfl⟩ := hqs x z
    obtain ⟨a, β, hker, -, hβ⟩ := hφ x
    rw [Functor.map_comp]
    refine (congrArg ((Φ x).map ρ).hom (hψs x z')).trans ?_
    rw [← LinearMap.mem_ker, hker, hβ]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self a) trivial
  refine ⟨ψ, hcomp, ?_⟩
  refine (AlgebraicGeometry.SheafOfModules.shortExact_iff_stalkFunctor_map_shortExact (O := X.ringCatSheaf) _).2
    fun x ↦ ?_
  have hinj : Function.Injective ((Φ x).map ψ).hom := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    obtain ⟨z, rfl⟩ := hqs x y
    exact (hiff x z).1 ((hψs x z).symm.trans hy)
  have hexact : LinearMap.ker ((Φ x).map ρ).hom ≤ LinearMap.range ((Φ x).map ψ).hom := by
    obtain ⟨a, β, hker, -, hβ⟩ := hφ x
    rw [hker, Submodule.smul_le]
    intro r hr y _
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    refine ⟨((Φ x).map q).hom (c • β.symm y), ?_⟩
    rw [hψs, hβ, map_smul, β.apply_symm_apply, mul_comm, mul_smul]
  refine ShortComplex.ShortExact.mk' ?_ ((ModuleCat.mono_iff_injective _).2 hinj)
    ((ModuleCat.epi_iff_surjective _).2 ((ModuleCat.epi_iff_surjective ((Φ x).map ρ)).mp (Functor.map_epi (Φ x) ρ)))
  exact (ShortComplex.moduleCat_exact_iff_ker_sub_range _).2 hexact

end Layers

section Formal

variable {X : Scheme.{u}} [IsLocallyNoetherian X] (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (t : Γ(L, ⊤))
  (F : Stacks.Coherent.CoherentAdicSystems (zeroScheme X L t)) (hF : IsRegularAlong (zeroScheme X L t) F.obj)

include hF in
/-- Let `F̂ = (F_n)` be a coherent module on the completion of `X` along `V(t)`, and suppose that `t` is `F̂`-regular. Then
multiplication by `t^{j+1}` gives an exact sequence `0 → F_n(-(j+1)) → F_{n+j+1} → F_j → 0`. -/
theorem exists_shortExact_transition (n j : ℕ) :
    ∃ (T : ShortComplex X.Modules) (_ : T.ShortExact)
      (_ : T.X₁ ≅ twistPow L (F.obj.obj (op n)) (-((j + 1 : ℕ) : ℤ)))
      (e₂ : T.X₂ ≅ F.obj.obj (op (n + (j + 1)))) (e₃ : T.X₃ ≅ F.obj.obj (op j)),
      T.g ≫ e₃.hom = e₂.hom ≫ F.obj.map (homOfLE (by omega : j ≤ n + (j + 1))).op := by
  have hinv : AlgebraicGeometry.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L :=
    Stacks.RelativeVeryAmple.stacksIsInvertible X L
  let N : X.Modules := tensorPowerModule' L ((1 * (j + 1) : ℕ) : ℤ)
  have : Stacks.Ample.IsInvertibleModule X N :=
    Stacks.Algebraization.isInvertibleModule_tensorPowScheme X L ((1 * (j + 1) : ℕ) : ℤ)
  let s : Γ(N, ⊤) := (sectionPow' L (sectionsDegreeOne L t) (j + 1)).eval (op ⊤)
  have hZ : zeroScheme X N s = zeroScheme X L t ^ (j + 1) := zeroScheme_sectionPow'_degreeOne L t (j + 1)
  let N' : X.Modules := tensorPowScheme X L (-((1 * (j + 1) : ℕ) : ℤ))
  have : Stacks.Ample.IsInvertibleModule X N' := Stacks.Algebraization.isInvertibleModule_tensorPowScheme X L _
  let A := F.obj.obj (op (n + (j + 1)))
  let κ : Scheme.Modules.tensorObj (Scheme.Modules.tensorObj N' A) N ≅ A :=
    Stacks.SheafOfModules.Invertible.tensorProductIso X.presheaf
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X)
      (Stacks.Algebraization.tensorModulesBraidingIso X N' A) (Iso.refl N) ≪≫
      twistNegTensorIso L A ((1 * (j + 1) : ℕ) : ℤ)
  have : Epi (F.obj.map (homOfLE (Nat.le_add_right n (j + 1))).op) := F.property.epi_map _
  have hjn : j ≤ n + (j + 1) := by omega
  have : Epi (F.obj.map (homOfLE hjn).op) := F.property.epi_map _
  obtain ⟨ψ, w, h⟩ := exists_shortExact_of_stalk N' N s (F.obj.map (homOfLE (Nat.le_add_right n (j + 1))).op)
    (F.obj.map (homOfLE hjn).op) κ (fun x ↦ by
      have hstalk : IdealSheafData.stalk (zeroScheme X N s) x =
          IdealSheafData.stalk (zeroScheme X L t) x ^ (j + 1) := by
        rw [hZ, IdealSheafData.stalk_pow]
      have hker := ker_stalkTransition F x hjn
      by_cases hx : x ∈ (zeroScheme X L t).support
      · obtain ⟨a, ha, hreg⟩ := hF x hx
        have hpow : IdealSheafData.stalk (zeroScheme X L t) x ^ (j + 1) = Ideal.span {a ^ (j + 1)} := by
          rw [ha, Ideal.span_singleton_pow]
        refine ⟨a ^ (j + 1), hstalk.trans hpow, hpow ▸ hker, fun y ↦
          ⟨stalkTransition_eq_zero_of_pow_smul hreg n (j + 1) y, fun hy ↦ ?_⟩⟩
        -- an element that is zero in `F_n` is in `I^{n+1} F_{n+j+1}`, so `t^{j+1}` kills it
        have h1 : y ∈ IdealSheafData.stalk (zeroScheme X L t) x ^ (n + 1) • (⊤ : Submodule (X.presheaf.stalk x) _) :=
          (ker_stalkTransition F x (Nat.le_add_right n (j + 1))).le hy
        have h2 : a ^ (j + 1) • y ∈ IdealSheafData.stalk (zeroScheme X L t) x ^ (n + (j + 1) + 1) •
            (⊤ : Submodule (X.presheaf.stalk x) ((modulesStalkFunctor X x).obj (F.obj.obj (op (n + (j + 1)))))) := by
          have h3 := Submodule.smul_mem_smul (hpow ▸ Ideal.mem_span_singleton_self (a ^ (j + 1))) h1
          rw [← Submodule.mul_smul, ← pow_add] at h3
          rwa [show n + (j + 1) + 1 = j + 1 + (n + 1) by omega]
        rw [← ker_stalkTransition F x (le_refl (n + (j + 1)))] at h2
        exact (stalkTransition_self F x _).symm.trans h2
      · have htop : IdealSheafData.stalk (zeroScheme X L t) x = ⊤ :=
          (IdealSheafData.stalk_eq_top_iff_notMem_support _ x).2 hx
        have hzero : ∀ (m : ℕ) (y : (modulesStalkFunctor X x).obj (F.obj.obj (op m))), y = 0 :=
          Stacks.Algebraization.eq_zero_stalk_of_notMem_support F hx
        have h1 : Ideal.span {(1 : X.presheaf.stalk x)} = ⊤ := Ideal.span_singleton_one
        have h2 : IdealSheafData.stalk (zeroScheme X L t) x ^ (j + 1) = Ideal.span {1} := by
          rw [htop, Ideal.top_pow, h1]
        refine ⟨1, hstalk.trans h2, h2 ▸ hker, fun y ↦ ?_⟩
        exact ⟨fun _ ↦ by rw [hzero _ y, map_zero], fun _ ↦ by rw [hzero _ y, smul_zero]⟩)
  refine ⟨_, h, Stacks.Algebraization.tensorModulesBraidingIso X N' (F.obj.obj (op n)) ≪≫ eqToIso (by
      change twistPow L (F.obj.obj (op n)) (-((1 * (j + 1) : ℕ) : ℤ)) = _
      rw [one_mul]),
    Iso.refl _, Iso.refl _, ?_⟩
  exact (Category.comp_id _).trans (Category.id_comp _).symm

end Formal

end SGA.SGA2.ExposeXII
