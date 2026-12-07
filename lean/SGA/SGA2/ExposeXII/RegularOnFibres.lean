/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIV.LocalCriterion
import SGA.SGA2.ExposeXII.RelativeLefschetz
import SGA.SGA2.ExposeXII.ConeShortExact
import StacksFrontier.AlgebraicGeometry.Algebraization.BootstrapCokernel
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionCriteria.FiniteLocallyFreeAdicFreeStalks

/-!
# An equation that is regular on the fibres

Let `f : X → W` be flat and let `I` be an ideal sheaf on `X`. SGA 2 XII asks, for a section `t` of a line bundle, that
`t_s` be regular on every fibre `X_s`. Here this is the condition `IsRegularOnFibres f I`, for the ideal `I` of `V(t)`: at
every point of `V(I)`, the ideal has one generator `a`, and `a` is regular on the local ring of the fibre.

* `isSMulRegular_and_flat_of_fibre`: then `a` is regular on the local ring `B` of `X`, and `B/aB` is flat over `W`
  (SGA 1 IV.5.7).
* `fibreDepth_quotient_add_one`: the depth of `B/aB` on the fibre is the depth of `B` on the fibre, minus one.
* `isRegularAlong_of_fibres`: the same for a formal module `F̂`: if its terms are flat over `W` and if `a` is regular on
  the fibres of `F̂`, then `a` is regular on `F̂`.
* `IsRegularOnFibres.notMem_support`: no associated point of `X` lies on `V(I)`.
* `IsRegularOnFibres.isRegularAlong`: a locally free module `F̂` on the completion of `X` along `V(I)` is regular.
* `IsRegularOnFibres.isFlatOver_zero`, `IsRegularOnFibres.hasRelativeDepthGT_zero`: `F₀` is flat over `W`, and its depth on
  the fibres is the one of `𝒪_X`, minus one.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TensorProduct Opposite
open scoped Pointwise

namespace SGA.SGA2.ExposeXII

section Algebra

variable {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] [Algebra A B]

/-- If `a` is regular on `B/𝔪B`, then it is regular on `B`, and `B/aB` is flat over `A`. -/
theorem isSMulRegular_and_flat_of_fibre [IsNoetherianRing A] [IsNoetherianRing B] [IsLocalHom (algebraMap A B)]
    [Module.Flat A B] (a : B) (ha : IsSMulRegular (B ⧸ fibreIdeal A B) a) :
    IsSMulRegular B a ∧ Module.Flat A (B ⧸ Ideal.span {a}) := by
  let v : B →ₗ[B] B := LinearMap.lsmul B B a
  have hmem : ∀ x : B, x ∈ (maximalIdeal A • (⊤ : Submodule A B)) ↔ x ∈ fibreIdeal A B := fun x ↦ by
    rw [Ideal.smul_top_eq_map]
    rfl
  let e := TensorProduct.tensorQuotEquivQuotSMul B (maximalIdeal A)
  have he : ∀ b : B, e (b ⊗ₜ[A] (1 : A ⧸ maximalIdeal A)) = Submodule.Quotient.mk b := fun b ↦ by
    have h := TensorProduct.tensorQuotEquivQuotSMul_tmul_mk (M := B) (maximalIdeal A) b 1
    rwa [one_smul, map_one] at h
  have hinj : Function.Injective ((v.restrictScalars A).rTensor (A ⧸ maximalIdeal A)) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (e z)
    have hzb : z = b ⊗ₜ[A] (1 : A ⧸ maximalIdeal A) := e.injective (hb.symm.trans (he b).symm)
    have h1 : e ((a * b) ⊗ₜ[A] (1 : A ⧸ maximalIdeal A)) = 0 := by
      rw [hzb, LinearMap.rTensor_tmul] at hz
      exact (congrArg e hz).trans (map_zero e)
    rw [he, Submodule.Quotient.mk_eq_zero, hmem] at h1
    have h2 : (Ideal.Quotient.mk (fibreIdeal A B) b) = 0 := by
      refine ha ?_
      change a • (Ideal.Quotient.mk (fibreIdeal A B) b) = a • 0
      rw [smul_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.2 h1
    rw [hzb]
    refine e.injective ?_
    rw [he, map_zero, Submodule.Quotient.mk_eq_zero, hmem]
    exact Ideal.Quotient.eq_zero_iff_mem.1 h2
  obtain ⟨h1, h2⟩ := (SGA.SGA1.ExposeIV.injective_and_flat_coker_iff v).2 hinj
  refine ⟨h1, ?_⟩
  have hr : LinearMap.range v = Ideal.span {a} := by
    ext x
    rw [LinearMap.mem_range, Ideal.mem_span_singleton']
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, by rw [← hy]; exact mul_comm _ _⟩, fun ⟨y, hy⟩ ↦ ⟨y, by rw [← hy]; exact mul_comm _ _⟩⟩
  rwa [hr] at h2

/-- Dividing by two submodules gives the same module in both orders. -/
def quotientSwap {M : Type u} [AddCommGroup M] [Module B M] (I J : Ideal B) :
    ((M ⧸ (I • (⊤ : Submodule B M))) ⧸ (J • (⊤ : Submodule B (M ⧸ (I • (⊤ : Submodule B M)))))) ≃ₗ[B]
      ((M ⧸ (J • (⊤ : Submodule B M))) ⧸ (I • (⊤ : Submodule B (M ⧸ (J • (⊤ : Submodule B M)))))) :=
  have key : ∀ I J : Ideal B, J • (⊤ : Submodule B (M ⧸ (I • (⊤ : Submodule B M)))) =
      (J • (⊤ : Submodule B M)).map (I • (⊤ : Submodule B M)).mkQ := fun I J ↦ by
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
  (Submodule.quotEquivOfEq _ _ (key I J)).trans
    ((Submodule.quotientQuotientEquivQuotientSup _ _).trans
      ((Submodule.quotEquivOfEq _ _ (sup_comm _ _)).trans
        ((Submodule.quotientQuotientEquivQuotientSup _ _).symm.trans (Submodule.quotEquivOfEq _ _ (key J I).symm))))

/-- If `a` is regular on `B/𝔪B`, dividing by `a` lowers the fibre depth by one. -/
theorem fibreDepth_quotient_add_one [IsNoetherianRing B] (a : B) (hm : a ∈ maximalIdeal B)
    (ha : IsSMulRegular (B ⧸ fibreIdeal A B) a) :
    fibreDepth A B (B ⧸ (Ideal.span {a} • (⊤ : Submodule B B))) + 1 = fibreDepth A B B := by
  have hreg : IsSMulRegular (B ⧸ (fibreIdeal A B • (⊤ : Submodule B B))) a := by
    have h : (fibreIdeal A B • (⊤ : Submodule B B)) = fibreIdeal A B := by
      rw [smul_eq_mul, Ideal.mul_top]
    rw [h]
    exact ha
  rw [fibreDepth, fibreDepth, ← (Module.depth_quotSMulTop_succ_eq_depth_and_exists_isRegular_append
    (maximalIdeal B) (B ⧸ (fibreIdeal A B • (⊤ : Submodule B B)))).1 a hm hreg]
  congr 1
  let Q := B ⧸ (fibreIdeal A B • (⊤ : Submodule B B))
  let e : (Q ⧸ (Ideal.span {a} • (⊤ : Submodule B Q))) ≃ₗ[B] QuotSMulTop a Q :=
    Submodule.quotEquivOfEq _ _ (Submodule.ideal_span_singleton_smul a _)
  exact Module.depth_eq_depth_of_linearEquiv _
    ((quotientSwap (M := B) (Ideal.span {a}) (fibreIdeal A B)).trans e)

/-- The fibre depth of `N^r` is at least the fibre depth of `N`. -/
theorem fibreDepth_le_fibreDepth_pi [IsNoetherianRing B] (N : Type u) [AddCommGroup N] [Module B N]
    [Module.Finite B N] (r : ℕ) : fibreDepth A B N ≤ fibreDepth A B (Fin r → N) := by
  let I := fibreIdeal A B
  let e : ((Fin r → N) ⧸ (I • (⊤ : Submodule B (Fin r → N)))) ≃ₗ[B] (Fin r → (N ⧸ (I • (⊤ : Submodule B N)))) :=
    (TensorProduct.quotTensorEquivQuotSMul (Fin r → N) I).symm.trans
      ((TensorProduct.piRight B B (B ⧸ I) (fun _ : Fin r ↦ N)).trans
        (LinearEquiv.piCongrRight fun _ ↦ TensorProduct.quotTensorEquivQuotSMul N I))
  rw [fibreDepth, fibreDepth, Module.depth_eq_depth_of_linearEquiv _ e]
  exact Stacks.Algebraization.depth_le_depth_pi (maximalIdeal B) _ (Fin r)

/-- Let `π : M₁ → M₀` be a surjective map of finite modules, with `M₁` flat over `A`, and suppose that `a` kills the kernel
of `π`. If `ay ∈ 𝔪M₁` implies `π(y) ∈ 𝔪M₀`, then `ay = 0` implies `π(y) = 0`. -/
theorem map_eq_zero_of_fibre [IsNoetherianRing A] [IsNoetherianRing B] [IsLocalHom (algebraMap A B)]
    {M₁ M₀ : Type u} [AddCommGroup M₁] [AddCommGroup M₀] [Module A M₁] [Module B M₁] [IsScalarTower A B M₁]
    [Module A M₀] [Module B M₀] [IsScalarTower A B M₀] [Module.Finite B M₁] [Module.Finite B M₀] [Module.Flat A M₁]
    (π : M₁ →ₗ[B] M₀) (hπ : Function.Surjective π) (a : B) (hker : ∀ y, π y = 0 → a • y = 0)
    (h : ∀ y, a • y ∈ fibreIdeal A B • (⊤ : Submodule B M₁) → π y ∈ fibreIdeal A B • (⊤ : Submodule B M₀))
    (y : M₁) (hy : a • y = 0) : π y = 0 := by
  have hmem : ∀ {M : Type u} [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M] (x : M),
      x ∈ (maximalIdeal A • (⊤ : Submodule A M)) ↔ x ∈ fibreIdeal A B • (⊤ : Submodule B M) := by
    intro M _ _ _ _ x
    have h := Ideal.smul_restrictScalars (maximalIdeal A) (⊤ : Submodule B M)
    rw [Submodule.restrictScalars_top] at h
    rw [← h]
    rfl
  have he : ∀ {M : Type u} [AddCommGroup M] [Module A M] (b : M),
      TensorProduct.tensorQuotEquivQuotSMul M (maximalIdeal A) (b ⊗ₜ[A] (1 : A ⧸ maximalIdeal A)) =
        Submodule.Quotient.mk b := by
    intro M _ _ b
    have h := TensorProduct.tensorQuotEquivQuotSMul_tmul_mk (M := M) (maximalIdeal A) b 1
    rwa [one_smul, map_one] at h
  -- `v(π(y)) = ay`
  have hle : LinearMap.ker π ≤ LinearMap.ker (LinearMap.lsmul B M₁ a) := fun z hz ↦ hker z hz
  let v : M₀ →ₗ[B] M₁ := ((LinearMap.ker π).liftQ (LinearMap.lsmul B M₁ a) hle).comp
    (π.quotKerEquivOfSurjective hπ).symm.toLinearMap
  have hv : ∀ z, v (π z) = a • z := fun z ↦ by
    have h1 : (π.quotKerEquivOfSurjective hπ).symm (π z) = Submodule.Quotient.mk z :=
      (LinearEquiv.symm_apply_eq _).2 rfl
    change (LinearMap.ker π).liftQ (LinearMap.lsmul B M₁ a) hle ((π.quotKerEquivOfSurjective hπ).symm (π z)) = _
    rw [h1]
    rfl
  have hinj : Function.Injective ((v.restrictScalars A).rTensor (A ⧸ maximalIdeal A)) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (TensorProduct.tensorQuotEquivQuotSMul M₀ (maximalIdeal A) z)
    obtain ⟨w, rfl⟩ := hπ b
    have hzb : z = π w ⊗ₜ[A] (1 : A ⧸ maximalIdeal A) :=
      (TensorProduct.tensorQuotEquivQuotSMul M₀ (maximalIdeal A)).injective (hb.symm.trans (he _).symm)
    rw [hzb, LinearMap.rTensor_tmul] at hz
    have h1 := (he (v (π w))).symm.trans
      ((congrArg (TensorProduct.tensorQuotEquivQuotSMul M₁ (maximalIdeal A)) hz).trans (map_zero _))
    rw [Submodule.Quotient.mk_eq_zero, hmem, hv] at h1
    rw [hzb]
    refine (TensorProduct.tensorQuotEquivQuotSMul M₀ (maximalIdeal A)).injective ?_
    rw [he, map_zero, Submodule.Quotient.mk_eq_zero, hmem]
    exact h w h1
  obtain ⟨h1, -⟩ := (SGA.SGA1.ExposeIV.injective_and_flat_coker_iff v).2 hinj
  exact h1 ((hv y).trans (hy.trans (map_zero v).symm))

omit [IsLocalRing A] [IsLocalRing B] [Algebra A B] in
/-- If `M` is isomorphic to `B`, an associated prime of `M` contains no element that is regular on `B`. -/
theorem notMem_of_isAssociatedPrime {M : Type u} [AddCommGroup M] [Module B M] (e : B ≃ₗ[B] M) {p : Ideal B}
    (hp : IsAssociatedPrimeStacks B M p) {a : B} (ha : a ∈ nonZeroDivisors B) : a ∉ p := by
  obtain ⟨hprime, m, rfl⟩ := hp
  intro hmem
  have hmem' : ∀ b : B, b ∈ (⊥ : Submodule B M).colon (Submodule.span B {m}) ↔ b • m = 0 := fun b ↦ by
    rw [Submodule.mem_colon]
    refine ⟨fun h ↦ (Submodule.mem_bot B).1 (h m (Submodule.mem_span_singleton_self m)), fun h x hx ↦ ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [smul_comm, h, smul_zero]
    exact zero_mem _
  rw [hmem'] at hmem
  have h1 : e.symm m * a = 0 := by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, hmem, map_zero]
  have h2 : e.symm m = 0 := mem_nonZeroDivisors_iff_right.1 ha _ h1
  refine hprime.ne_top ((Ideal.eq_top_iff_one _).2 ((hmem' 1).2 ?_))
  rw [one_smul, ← e.apply_symm_apply m, h2, map_zero]

omit [IsLocalRing A] [IsLocalRing B] in
/-- A module isomorphic to a finite sum of copies of a flat module is flat. -/
theorem flat_of_linearEquiv_pi {M N : Type u} [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N] [Module.Flat A N] {r : ℕ}
    (e : M ≃ₗ[B] (Fin r → N)) : Module.Flat A M := by
  have h : Module.Flat A (Fin r → N) :=
    Module.Flat.of_linearEquiv (DirectSum.linearEquivFunOnFintype A (Fin r) fun _ ↦ N).symm
  exact Module.Flat.of_linearEquiv (e.restrictScalars A)

end Algebra

section Scheme

open Stacks.Algebraization (sheafDepthAt IsFiniteLocallyFreeAdic)
open Stacks.Divisors (associatedPoints)
open Stacks.ModuleSkyscraper (modulesStalkFunctor)

variable {X W : Scheme.{u}} (f : X ⟶ W) (I : X.IdealSheafData)

/-- SGA's condition "for every `s`, the section `t_s` is `𝒪_{X_s}`-regular", for the ideal `I` of `V(t)`: at every point
`x` of `V(I)` the ideal has one generator `a`, and `a` is regular on the local ring `𝒪_x/𝔪𝒪_x` of the fibre. -/
def IsRegularOnFibres : Prop :=
  ∀ x ∈ I.support, ∃ a : X.presheaf.stalk x, IdealSheafData.stalk I x = Ideal.span {a} ∧
    letI : Algebra (W.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
    IsSMulRegular (X.presheaf.stalk x ⧸ fibreIdeal (W.presheaf.stalk (f x)) (X.presheaf.stalk x)) a

variable {f I} [IsLocallyNoetherian X] [IsLocallyNoetherian W] [Flat f]

omit [IsLocallyNoetherian X] [IsLocallyNoetherian W] [Flat f] in
/-- A generator of the ideal at a point of `V(I)` lies in the maximal ideal. -/
theorem mem_maximalIdeal_of_stalk_eq_span {x : X} (hx : x ∈ I.support) {a : X.presheaf.stalk x}
    (ha : IdealSheafData.stalk I x = Ideal.span {a}) : a ∈ maximalIdeal (X.presheaf.stalk x) := by
  have hne : IdealSheafData.stalk I x ≠ ⊤ := fun h ↦ (IdealSheafData.stalk_eq_top_iff_notMem_support I x).1 h hx
  exact IsLocalRing.le_maximalIdeal hne (ha ▸ Ideal.mem_span_singleton_self a)

/-- The generators are regular on `X`, and `V(I)` is flat over `W`. -/
theorem IsRegularOnFibres.exists_generator (h : IsRegularOnFibres f I) {x : X} (hx : x ∈ I.support) :
    letI : Algebra (W.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
    ∃ a : X.presheaf.stalk x, IdealSheafData.stalk I x = Ideal.span {a} ∧ a ∈ maximalIdeal (X.presheaf.stalk x) ∧
      IsSMulRegular (X.presheaf.stalk x ⧸ fibreIdeal (W.presheaf.stalk (f x)) (X.presheaf.stalk x)) a ∧
      a ∈ nonZeroDivisors (X.presheaf.stalk x) ∧
      Module.Flat (W.presheaf.stalk (f x)) (X.presheaf.stalk x ⧸ Ideal.span {a}) := by
  let A := W.presheaf.stalk (f x)
  let B := X.presheaf.stalk x
  let : Algebra A B := (f.stalkMap x).hom.toAlgebra
  have : IsLocalHom (algebraMap A B) := inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  have : Module.Flat A B := Flat.stalkMap f x
  obtain ⟨a, ha, hreg⟩ := h x hx
  obtain ⟨h1, h2⟩ := isSMulRegular_and_flat_of_fibre (A := A) (B := B) a hreg
  refine ⟨a, ha, mem_maximalIdeal_of_stalk_eq_span hx ha, hreg, ?_, h2⟩
  refine mem_nonZeroDivisors_iff_right.2 fun y hy ↦ h1 ?_
  change a * y = a * 0
  rw [mul_zero, mul_comm, hy]

/-- No associated point of `X` lies on `V(I)`. -/
theorem IsRegularOnFibres.notMem_support (h : IsRegularOnFibres f I) :
    ∀ x ∈ associatedPoints (Stacks.Ample.unitModule X), x ∉ I.support := by
  intro x hx hxI
  obtain ⟨a, -, ham, -, ha, -⟩ := h.exists_generator hxI
  exact notMem_of_isAssociatedPrime (ExposeVII.unitStalkIso X x).toLinearEquiv hx ha ham

omit [Flat f] in
/-- The local form of SGA's hypotheses a) and b) of XII.3.1: let `F̂ = (F_n)` be a coherent module on the completion of `X`
along `V(I)` such that the `F_n` are flat over `W`. Suppose that, at every point of `V(I)`, a generator `a` of the ideal is
regular on the fibres of `F̂`: if `ay = 0` on the fibre of `F_{n+1}`, then `y = 0` on the fibre of `F_n`. Then `a` is
regular on `F̂`. -/
theorem isRegularAlong_of_fibres (F : Stacks.Coherent.CoherentAdicSystems I)
    (hflat : ∀ n : ℕ, IsFlatOver f.toLRSHom.toShHom (F.obj.obj (op n)))
    (hreg : ∀ x ∈ I.support, ∃ a : X.presheaf.stalk x, IdealSheafData.stalk I x = Ideal.span {a} ∧
      letI : Algebra (W.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
      ∀ (n : ℕ) (y : (modulesStalkFunctor X x).obj (F.obj.obj (op (n + 1)))),
        a • y ∈ fibreIdeal (W.presheaf.stalk (f x)) (X.presheaf.stalk x) •
          (⊤ : Submodule (X.presheaf.stalk x) ((modulesStalkFunctor X x).obj (F.obj.obj (op (n + 1))))) →
        ((modulesStalkFunctor X x).map (C := X.Modules) (F.obj.map (homOfLE (Nat.le_succ n)).op)).hom y ∈
          fibreIdeal (W.presheaf.stalk (f x)) (X.presheaf.stalk x) •
            (⊤ : Submodule (X.presheaf.stalk x) ((modulesStalkFunctor X x).obj (F.obj.obj (op n))))) :
    IsRegularAlong I F.obj := by
  intro x hx
  obtain ⟨a, ha, h⟩ := hreg x hx
  refine ⟨a, ha, fun n y hy ↦ ?_⟩
  let A := W.presheaf.stalk (f x)
  let B := X.presheaf.stalk x
  let : Algebra A B := (f.stalkMap x).hom.toAlgebra
  have : IsLocalHom (algebraMap A B) := inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  let M : ℕ → ModuleCat.{u} B := fun n ↦ (modulesStalkFunctor X x).obj (F.obj.obj (op n))
  let (n : ℕ) : Module A (M n) := Module.compHom _ (algebraMap A B)
  have (n : ℕ) : IsScalarTower A B (M n) := .of_algebraMap_smul fun _ _ ↦ rfl
  have (n : ℕ) : Module.Flat A (M n) := hflat n x
  have (n : ℕ) : Module.Finite B (M n) :=
    have : SheafOfModules.IsCoherent (F.obj.obj (op n)) := F.property.isCoherent n
    AlgebraicGeometry.Scheme.Modules.finite_stalk_of_isCoherent (F.obj.obj (op n)) x
  let π : M (n + 1) →ₗ[B] M n :=
    ((modulesStalkFunctor X x).map (C := X.Modules) (F.obj.map (homOfLE (Nat.le_succ n)).op)).hom
  have hπ : Function.Surjective π := Stacks.Algebraization.surjective_stalk_coherentAdicTransition F x n
  have hker : LinearMap.ker π = IdealSheafData.stalk I x ^ (n + 1) • (⊤ : Submodule B (M (n + 1))) :=
    Stacks.Algebraization.ker_stalk_coherentAdicTransition F x n
  -- `I^{n+2}` kills `F_{n+1}`
  have hzero : IdealSheafData.stalk I x ^ (n + 1 + 1) • (⊤ : Submodule B (M (n + 1))) = ⊥ := by
    let π' : M (n + 1 + 1) →ₗ[B] M (n + 1) :=
      ((modulesStalkFunctor X x).map (C := X.Modules) (F.obj.map (homOfLE (Nat.le_succ (n + 1))).op)).hom
    have hπ' : Function.Surjective π' := Stacks.Algebraization.surjective_stalk_coherentAdicTransition F x (n + 1)
    have hker' : LinearMap.ker π' = IdealSheafData.stalk I x ^ (n + 1 + 1) • (⊤ : Submodule B (M (n + 1 + 1))) :=
      Stacks.Algebraization.ker_stalk_coherentAdicTransition F x (n + 1)
    rw [← LinearMap.range_eq_top.2 hπ', ← Submodule.map_top, ← Submodule.map_smul'', ← hker', eq_bot_iff]
    rintro _ ⟨z, hz, rfl⟩
    exact hz
  refine map_eq_zero_of_fibre (A := A) (B := B) π hπ a (fun z hz ↦ ?_) (fun z hz ↦ h n z hz) y hy
  have hz' : z ∈ IdealSheafData.stalk I x ^ (n + 1) • (⊤ : Submodule B (M (n + 1))) := hker ▸ hz
  have haz : a • z ∈ IdealSheafData.stalk I x • (IdealSheafData.stalk I x ^ (n + 1) • (⊤ : Submodule B (M (n + 1)))) :=
    Submodule.smul_mem_smul (ha ▸ Ideal.mem_span_singleton_self a) hz'
  rw [← Submodule.mul_smul, ← pow_succ', hzero] at haz
  exact haz

variable (F : Stacks.Coherent.CoherentAdicSystems I) (hF : IsFiniteLocallyFreeAdic I F)

include hF in
/-- A locally free module on the completion of `X` along `V(I)` is regular. -/
theorem IsRegularOnFibres.isRegularAlong (h : IsRegularOnFibres f I) : IsRegularAlong I F.obj := by
  intro x hx
  obtain ⟨a, ha, -, -, hreg, -⟩ := h.exists_generator hx
  refine ⟨a, ha, fun n y hy ↦ ?_⟩
  obtain ⟨N, hN, ⟨e⟩⟩ := hF (n + 1)
  obtain ⟨r, ⟨e'⟩⟩ := Stacks.Algebraization.exists_linearEquiv_pi_stalk_of_pushforward_iso I
    (Nat.succ_ne_zero (n + 1)) _ N hN e x
  have hJ : IdealSheafData.stalk I x ^ (n + 1 + 1) = Ideal.span {a ^ (n + 1 + 1)} := by
    rw [ha, Ideal.span_singleton_pow]
  obtain ⟨w, hw⟩ := Stacks.AdicTorsion.exists_eq_pow_smul_of_smul_eq_zero_of_linearEquiv hreg (n + 1) r hJ e' hy
  have hker := Stacks.Algebraization.ker_stalk_coherentAdicTransition F x n
  refine LinearMap.mem_ker.1 (hker.ge ?_)
  rw [hw]
  refine Submodule.smul_mem_smul ?_ Submodule.mem_top
  rw [ha, Ideal.span_singleton_pow]
  exact Ideal.mem_span_singleton_self _

include hF in
omit [IsLocallyNoetherian X] [IsLocallyNoetherian W] [Flat f] in
/-- The stalks of `F₀` are free over `𝒪_x/I_x`. -/
theorem exists_linearEquiv_stalk_zero {x : X} {a : X.presheaf.stalk x}
    (ha : IdealSheafData.stalk I x = Ideal.span {a}) :
    ∃ r : ℕ, Nonempty ((modulesStalkFunctor X x).obj (F.obj.obj (op 0)) ≃ₗ[X.presheaf.stalk x]
      (Fin r → (X.presheaf.stalk x ⧸ Ideal.span {a}))) := by
  obtain ⟨N, hN, ⟨e⟩⟩ := hF 0
  obtain ⟨r, ⟨e'⟩⟩ := Stacks.Algebraization.exists_linearEquiv_pi_stalk_of_pushforward_iso I
    (Nat.succ_ne_zero 0) _ N hN e x
  have hJ : IdealSheafData.stalk I x ^ (0 + 1) = Ideal.span {a} := by rw [zero_add, pow_one, ha]
  exact ⟨r, ⟨e'.trans (LinearEquiv.piCongrRight fun _ ↦ Submodule.quotEquivOfEq _ _ hJ)⟩⟩

include hF in
omit [IsLocallyNoetherian X] [IsLocallyNoetherian W] [Flat f] in
/-- The stalks of `F₀` outside `V(I)` are zero. -/
theorem subsingleton_stalk_zero {x : X} (hx : x ∉ I.support) :
    Subsingleton ((F.obj.obj (op 0)).presheaf.stalk x) := by
  obtain ⟨N, hN, ⟨e⟩⟩ := hF 0
  obtain ⟨r, ⟨e'⟩⟩ := Stacks.Algebraization.exists_linearEquiv_pi_stalk_of_pushforward_iso I
    (Nat.succ_ne_zero 0) _ N hN e x
  have hJ : IdealSheafData.stalk I x ^ (0 + 1) = ⊤ := by
    rw [(IdealSheafData.stalk_eq_top_iff_notMem_support I x).2 hx, Ideal.top_pow]
  have : Subsingleton (X.presheaf.stalk x ⧸ IdealSheafData.stalk I x ^ (0 + 1)) :=
    Ideal.Quotient.subsingleton_iff.2 hJ
  exact e'.toEquiv.subsingleton

omit [IsLocallyNoetherian X] [IsLocallyNoetherian W] [Flat f] in
/-- A module is flat over `W` if each of its stalks is zero, or a finite sum of copies of a flat module `𝒪_x/a`. -/
theorem isFlatOver_of_stalk (G : X.Modules)
    (hG : ∀ x : X, Subsingleton (G.presheaf.stalk x) ∨
      letI : Algebra (W.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
      ∃ (a : X.presheaf.stalk x) (r : ℕ), Module.Flat (W.presheaf.stalk (f x)) (X.presheaf.stalk x ⧸ Ideal.span {a}) ∧
        Nonempty ((G.presheaf.stalk x) ≃ₗ[X.presheaf.stalk x] (Fin r → (X.presheaf.stalk x ⧸ Ideal.span {a})))) :
    IsFlatOver f.toLRSHom.toShHom G := by
  intro x
  let A := W.presheaf.stalk (f x)
  let B := X.presheaf.stalk x
  let : Algebra A B := (f.stalkMap x).hom.toAlgebra
  let : Module A (G.presheaf.stalk x) := Module.compHom _ (algebraMap A B)
  have : IsScalarTower A B (G.presheaf.stalk x) := .of_algebraMap_smul fun _ _ ↦ rfl
  rcases hG x with h | ⟨a, r, hflat, ⟨e⟩⟩
  · have : Module.Free A (G.presheaf.stalk x) := Module.Free.of_subsingleton A _
    exact (inferInstance : Module.Flat A (G.presheaf.stalk x))
  · have hG' : Module.Flat A (G.presheaf.stalk x) :=
      flat_of_linearEquiv_pi (A := A) (B := B) (M := G.presheaf.stalk x) e
    exact hG'

include hF in
/-- `F₀` is flat over `W`. -/
theorem IsRegularOnFibres.isFlatOver_zero (h : IsRegularOnFibres f I) :
    IsFlatOver f.toLRSHom.toShHom (F.obj.obj (op 0)) := by
  refine isFlatOver_of_stalk (F.obj.obj (op 0)) fun x ↦ ?_
  by_cases hx : x ∈ I.support
  · obtain ⟨a, ha, -, -, -, hflat⟩ := h.exists_generator hx
    obtain ⟨r, ⟨e⟩⟩ := exists_linearEquiv_stalk_zero F hF ha
    exact Or.inr ⟨a, r, hflat, ⟨e⟩⟩
  · exact Or.inl (subsingleton_stalk_zero F hF hx)

include hF in
/-- If the depth of `𝒪_X` on the fibres is greater than `n + 1` at the points of `V(I)` that are closed in their fibre,
the depth of `F₀` on the fibres is greater than `n`. -/
theorem IsRegularOnFibres.hasRelativeDepthGT_zero (h : IsRegularOnFibres f I) (n : ℕ)
    (hdepth : ∀ (s : W) (z : f.fiber s), IsClosed ({z} : Set (f.fiber s)) → f.fiberι s z ∈ I.support →
      ((n + 1 : ℕ) : ℕ∞) < sheafDepthAt ((Scheme.Modules.pullback (f.fiberι s)).obj (Stacks.Ample.unitModule X)) z) :
    HasRelativeDepthGT f (F.obj.obj (op 0)) n := by
  intro s z hz
  rw [sheafDepthAt_pullback_fiberι]
  by_cases hx : f.fiberι s z ∈ I.support
  · have hd := hdepth s z hz hx
    rw [sheafDepthAt_pullback_fiberι] at hd
    generalize f.fiberι s z = x at hx hd
    let A := W.presheaf.stalk (f x)
    let B := X.presheaf.stalk x
    let : Algebra A B := (f.stalkMap x).hom.toAlgebra
    obtain ⟨a, ha, ham, hreg, -, -⟩ := h.exists_generator hx
    obtain ⟨r, ⟨e⟩⟩ := exists_linearEquiv_stalk_zero F hF ha
    let e₁ : ((F.obj.obj (op 0)).presheaf.stalk x) ≃ₗ[B] (Fin r → (B ⧸ Ideal.span {a})) := e
    let e₂ : B ≃ₗ[B] ((Stacks.Ample.unitModule X).presheaf.stalk x) := (ExposeVII.unitStalkIso X x).toLinearEquiv
    have h1 : ((n + 1 : ℕ) : ℕ∞) < fibreDepth A B B := hd.trans_eq (fibreDepth_congr e₂).symm
    have h2 : fibreDepth A B (B ⧸ Ideal.span {a}) + 1 = fibreDepth A B B := by
      rw [← fibreDepth_quotient_add_one (A := A) (B := B) a ham hreg]
      congr 1
      refine fibreDepth_congr (Submodule.quotEquivOfEq _ _ ?_)
      rw [smul_eq_mul, Ideal.mul_top]
    have h3 : (n : ℕ∞) < fibreDepth A B (B ⧸ Ideal.span {a}) := by
      rw [← h2] at h1
      push_cast at h1
      exact (ENat.add_lt_add_iff_right ENat.one_ne_top).1 h1
    exact (h3.trans_le (fibreDepth_le_fibreDepth_pi (A := A) (B := B) (B ⧸ Ideal.span {a}) r)).trans_eq
      (fibreDepth_congr e₁).symm
  · rw [sheafFibreDepth_eq_top f _ _ (subsingleton_stalk_zero F hF hx)]
    exact ENat.natCast_lt_top n

end Scheme

end SGA.SGA2.ExposeXII
