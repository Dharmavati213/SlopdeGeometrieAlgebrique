/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeIV.MacaulayContinuousDual

/-!
# SGA 2, IV.5.5: maps into `A'` are linear forms that are continuous on submodules of finite type

In IV.5.5, before the residue form, SGA says: an `A`-linear map `w : M → A'` is the same as a `K`-linear form
`w' : M → K` that is continuous on the submodules of finite type. Here `A'` is the module of continuous linear forms
on `A` (`adicContinuousDual`; by IV.5.2 it is Macaulay's module, `macaulayModuleIsoContinuousDual`).

* `finiteTypeContinuousForms`: the linear forms that are continuous on every submodule `N` of finite type. On `N` the
  topology is the `I`-adic one, so this means: the form is zero on `IⁿN` for some `n`.
* `homContinuousDualEquiv`: the bijection `w ↦ w(-)(1)`. It is additive.

This is more general than SGA: `A` is any commutative `K`-algebra and `I` any ideal of `A`. SGA takes `A` complete,
regular and local, `K` a field of representatives and `I = 𝔪`.
-/

noncomputable section

universe u

namespace SGA.SGA2.ExposeIV

set_option backward.isDefEq.respectTransparency false

variable {K A : Type u} [Field K] [CommRing A] [Algebra K A] (I : Ideal A)

/-- A continuous linear form on `A` is zero on some power of `I`. -/
theorem adicContinuousDual_exists_pow (ψ : adicContinuousDual (K := K) I) :
    ∃ n : ℕ, ∀ a ∈ I ^ n, ψ a = 0 := by
  let : TopologicalSpace A := I.adicTopology
  let : TopologicalSpace K := ⊥
  exact (continuous_linearForm_adic_iff I (ψ : A →ₗ[K] K)).mp ψ.cont

/-- Two continuous linear forms on `A` with the same values are equal. -/
theorem adicContinuousDual_ext {ψ ψ' : adicContinuousDual (K := K) I} (h : ∀ a, ψ a = ψ' a) :
    ψ = ψ' := by
  let : TopologicalSpace A := I.adicTopology
  let : TopologicalSpace K := ⊥
  exact ContinuousLinearMap.ext h

/-- A linear form on `A` that is zero on a power of `I`, as a continuous linear form. -/
def adicContinuousDualMk (φ : A →ₗ[K] K) (h : ∃ n : ℕ, ∀ a ∈ I ^ n, φ a = 0) :
    adicContinuousDual (K := K) I := by
  letI : TopologicalSpace A := I.adicTopology
  letI : TopologicalSpace K := ⊥
  exact ⟨φ, (continuous_linearForm_adic_iff I φ).mpr h⟩

@[simp]
theorem adicContinuousDualMk_apply (φ : A →ₗ[K] K) (h : ∃ n : ℕ, ∀ a ∈ I ^ n, φ a = 0) (a : A) :
    adicContinuousDualMk I φ h a = φ a := rfl

variable {M : Type*} [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]

/-- The `K`-linear forms on `M` that are continuous on every submodule `N` of finite type, for the `I`-adic topology
of `N`: such a form is zero on `IⁿN` for some `n`. -/
def finiteTypeContinuousForms : Submodule K (M →ₗ[K] K) where
  carrier := {w | ∀ N : Submodule A M, N.FG → ∃ n : ℕ, ∀ x ∈ I ^ n • N, w x = 0}
  add_mem' := by
    intro v w hv hw N hN
    obtain ⟨n, hn⟩ := hv N hN
    obtain ⟨k, hk⟩ := hw N hN
    refine ⟨max n k, fun x hx => ?_⟩
    have h₁ : x ∈ I ^ n • N := Submodule.smul_mono_left (Ideal.pow_le_pow_right (le_max_left n k)) hx
    have h₂ : x ∈ I ^ k • N := Submodule.smul_mono_left (Ideal.pow_le_pow_right (le_max_right n k)) hx
    simp [hn x h₁, hk x h₂]
  zero_mem' := fun _ _ => ⟨0, fun _ _ => rfl⟩
  smul_mem' := by
    intro c w hw N hN
    obtain ⟨n, hn⟩ := hw N hN
    exact ⟨n, fun x hx => by simp [hn x hx]⟩

/-- The form `m ↦ w(m)(1)` attached to an `A`-linear map `w : M → A'`. -/
def homToForm (w : M →ₗ[A] adicContinuousDual (K := K) I) : M →ₗ[K] K where
  toFun m := w m 1
  map_add' m m' := by simp
  map_smul' c m := by
    change w (c • m) 1 = c • w m 1
    rw [← algebraMap_smul A c m, map_smul, adicContinuousDual_smul_apply, one_mul,
      Algebra.algebraMap_eq_smul_one, map_smul]

theorem homToForm_smul (w : M →ₗ[A] adicContinuousDual (K := K) I) (a : A) (m : M) :
    homToForm I w (a • m) = w m a := by
  change w (a • m) 1 = w m a
  rw [map_smul, adicContinuousDual_smul_apply, one_mul]

theorem homToForm_mem (w : M →ₗ[A] adicContinuousDual (K := K) I) :
    homToForm I w ∈ finiteTypeContinuousForms (K := K) (M := M) I := by
  classical
  intro N hN
  obtain ⟨S, rfl⟩ := hN
  let f : M → ℕ := fun m => Classical.choose (adicContinuousDual_exists_pow I (w m))
  -- The `m` such that `w m` is zero on `I ^ (S.sup f)` form a submodule, which contains `S`.
  let D : Submodule A M :=
    { carrier := {m | ∀ a ∈ I ^ S.sup f, w m a = 0}
      add_mem' := fun {m m'} hm hm' a ha => by simp [hm a ha, hm' a ha]
      zero_mem' := fun a _ => by simp
      smul_mem' := fun b m hm a ha => by
        simp only [map_smul, adicContinuousDual_smul_apply]
        exact hm _ (Ideal.mul_mem_right b _ ha) }
  have hS : Submodule.span A (S : Set M) ≤ D := by
    rw [Submodule.span_le]
    intro m hm a ha
    exact Classical.choose_spec (adicContinuousDual_exists_pow I (w m)) a
      (Ideal.pow_le_pow_right (Finset.le_sup (f := f) hm) ha)
  refine ⟨S.sup f, fun x hx => ?_⟩
  refine Submodule.smul_induction_on (p := fun x => homToForm I w x = 0) hx ?_ ?_
  · intro a ha m hm
    rw [homToForm_smul]
    exact hS hm a ha
  · intro x y hx hy
    rw [map_add, hx, hy, add_zero]

/-- The map `M → A'`, `m ↦ (a ↦ w'(am))`, attached to a form `w'` that is continuous on the submodules of finite
type. -/
def formToHom (w : finiteTypeContinuousForms (K := K) (M := M) I) :
    M →ₗ[A] adicContinuousDual (K := K) I where
  toFun m := adicContinuousDualMk I ((w : M →ₗ[K] K).comp
      ((LinearMap.toSpanSingleton A M m).restrictScalars K)) (by
    obtain ⟨n, hn⟩ := w.2 (Submodule.span A {m}) (Submodule.fg_span_singleton m)
    exact ⟨n, fun a ha => hn _ (Submodule.smul_mem_smul ha (Submodule.mem_span_singleton_self m))⟩)
  map_add' m m' := adicContinuousDual_ext I fun a => by simp [smul_add]
  map_smul' b m := adicContinuousDual_ext I fun a => by simp [mul_smul]

@[simp]
theorem formToHom_apply (w : finiteTypeContinuousForms (K := K) (M := M) I) (m : M) (a : A) :
    formToHom I w m a = (w : M →ₗ[K] K) (a • m) := rfl

/-- IV.5.5, before the residue form: an `A`-linear map `w : M → A'` is the same as a `K`-linear form `w' : M → K` that
is continuous on the submodules of finite type; `w' = w(-)(1)`. Here `A'` is the module of linear forms on `A` that are
continuous for the `I`-adic topology (`adicContinuousDual`), and a form is continuous on a submodule `N` of finite type
when it is zero on some `IⁿN`. More general than SGA, which takes `A` complete, regular and local, `K` a field of
representatives and `I = 𝔪`. -/
def homContinuousDualEquiv :
    (M →ₗ[A] adicContinuousDual (K := K) I) ≃+ finiteTypeContinuousForms (K := K) (M := M) I where
  toFun w := ⟨homToForm I w, homToForm_mem I w⟩
  invFun := formToHom I
  left_inv w := LinearMap.ext fun m => adicContinuousDual_ext I fun a => by
    rw [formToHom_apply]
    exact homToForm_smul I w a m
  right_inv w := Subtype.ext (LinearMap.ext fun m => by
    change formToHom I w m 1 = (w : M →ₗ[K] K) m
    rw [formToHom_apply, one_smul])
  map_add' v w := Subtype.ext (LinearMap.ext fun m => by
    change (v + w) m 1 = v m 1 + w m 1
    simp)

@[simp]
theorem homContinuousDualEquiv_apply (w : M →ₗ[A] adicContinuousDual (K := K) I) (m : M) :
    (homContinuousDualEquiv I w : M →ₗ[K] K) m = w m 1 := rfl

end SGA.SGA2.ExposeIV
