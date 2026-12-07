/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Comparing two cohomology theories by an eigenvalue argument

Let `a : A^q(M) → B^q(M)` be a comparison map between two cohomology theories on an abelian
category (`DeltaPair`): both have long exact sequences, and `a` commutes with the connecting maps.
The case to keep in mind: `A^q(M) = H^q(X, M)` and `B^q(M) = H^q(X^an, M^an)`.

Call `u : M → N` *good* if `a` is bijective, in all degrees, on the kernel and the cokernel of `u`
(`DeltaPair.Good`). Suppose that every object `N` of some class has finite-dimensional `A^q` and
`B^q`, and receives two maps `s, t : M → N` from an object `M` of the class such that `s` and all the
`t - λ s`, `λ ∈ ℂ`, are good. Then `a` is bijective in degrees `≥ 1` and onto in degree `0`
(`DeltaPair.bij_of_pencil`).

The reason: a good map changes neither the cokernel of `a^q` nor the kernel of `a^{q+1}` too much;
after choosing `M` well, `s` and the `t - λ s` give bijections between finite-dimensional spaces
`V → W`. If `V` is not zero, `s⁻¹ t` has an eigenvalue `λ`, and then `t - λ s` is not injective. So
`V = 0` (`LinearMap.subsingleton_of_pencil`).
-/

universe v u

noncomputable section

open CategoryTheory Limits

/-- Let `s, t : V → W` be linear maps between complex vector spaces of the same finite dimension.
If `s` and all the `t - λ s`, `λ ∈ ℂ`, are injective, then `W = 0`. -/
theorem LinearMap.subsingleton_of_pencil {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ V] [Module.Finite ℂ W]
    (hd : Module.finrank ℂ V = Module.finrank ℂ W) (s t : V →ₗ[ℂ] W)
    (hs : Function.Injective s) (h : ∀ c : ℂ, Function.Injective (t - c • s)) :
    Subsingleton W := by
  have hb : Function.Bijective s :=
    ⟨hs, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hs⟩
  let e : V ≃ₗ[ℂ] W := LinearEquiv.ofBijective s hb
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact e.symm.toEquiv.subsingleton
  · exfalso
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (e.symm.toLinearMap ∘ₗ t)
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    have h₁ : e.symm (t v) = c • v := hv.apply_eq_smul
    have h₂ : t v = c • s v := by
      have := congrArg e h₁
      rw [e.apply_symm_apply, map_smul] at this
      exact this
    refine hv.2 (h c ?_)
    rw [LinearMap.sub_apply, LinearMap.smul_apply, h₂, sub_self, map_zero]

/-- A comparison `a : A^q → B^q` of two cohomology theories on an abelian category, with values in
complex vector spaces: both have long exact sequences and `a` commutes with the connecting maps. -/
structure DeltaPair (𝒞 : Type u) [Category.{v} 𝒞] [Abelian 𝒞] where
  /-- The first theory. -/
  A : ℕ → 𝒞 ⥤ ModuleCat.{0} ℂ
  /-- The second theory. -/
  B : ℕ → 𝒞 ⥤ ModuleCat.{0} ℂ
  /-- The comparison map. -/
  a : ∀ q, A q ⟶ B q
  /-- The connecting maps of the first theory. -/
  δA : ∀ {S : ShortComplex 𝒞}, S.ShortExact → ∀ q, (A q).obj S.X₃ →ₗ[ℂ] (A (q + 1)).obj S.X₁
  /-- The connecting maps of the second theory. -/
  δB : ∀ {S : ShortComplex 𝒞}, S.ShortExact → ∀ q, (B q).obj S.X₃ →ₗ[ℂ] (B (q + 1)).obj S.X₁
  exactA₂ : ∀ {S : ShortComplex 𝒞}, S.ShortExact → ∀ q,
    Function.Exact ((A q).map S.f).hom ((A q).map S.g).hom
  exactA₃ : ∀ {S : ShortComplex 𝒞} (hS : S.ShortExact) q,
    Function.Exact ((A q).map S.g).hom (δA hS q)
  exactA₁ : ∀ {S : ShortComplex 𝒞} (hS : S.ShortExact) q,
    Function.Exact (δA hS q) ((A (q + 1)).map S.f).hom
  exactB₂ : ∀ {S : ShortComplex 𝒞}, S.ShortExact → ∀ q,
    Function.Exact ((B q).map S.f).hom ((B q).map S.g).hom
  exactB₃ : ∀ {S : ShortComplex 𝒞} (hS : S.ShortExact) q,
    Function.Exact ((B q).map S.g).hom (δB hS q)
  exactB₁ : ∀ {S : ShortComplex 𝒞} (hS : S.ShortExact) q,
    Function.Exact (δB hS q) ((B (q + 1)).map S.f).hom
  injA₀ : ∀ {S : ShortComplex 𝒞}, S.ShortExact → Function.Injective ((A 0).map S.f).hom
  injB₀ : ∀ {S : ShortComplex 𝒞}, S.ShortExact → Function.Injective ((B 0).map S.f).hom
  a_δ : ∀ {S : ShortComplex 𝒞} (hS : S.ShortExact) q (x : (A q).obj S.X₃),
    ((a (q + 1)).app S.X₁).hom (δA hS q x) = δB hS q (((a q).app S.X₃).hom x)

namespace DeltaPair

variable {𝒞 : Type u} [Category.{v} 𝒞] [Abelian 𝒞] (P : DeltaPair 𝒞)

lemma a_map (q : ℕ) {M N : 𝒞} (u : M ⟶ N) (x : (P.A q).obj M) :
    ((P.a q).app N).hom (((P.A q).map u).hom x) = ((P.B q).map u).hom (((P.a q).app M).hom x) :=
  congrArg (fun k ↦ k.hom x) ((P.a q).naturality u)

/-- `a^q` is onto at `M`. -/
def Sur (q : ℕ) (M : 𝒞) : Prop := Function.Surjective ((P.a q).app M).hom

/-- `a^q` is injective at `M`. -/
def Inj (q : ℕ) (M : 𝒞) : Prop := ∀ x, ((P.a q).app M).hom x = 0 → x = 0

/-- `a` is bijective at `M` in all degrees. -/
def Bij (M : 𝒞) : Prop := ∀ q, P.Sur q M ∧ P.Inj q M

/-- `a^q` is onto and `a^{q+1}` is injective at `M`. -/
def T (q : ℕ) (M : 𝒞) : Prop := P.Sur q M ∧ P.Inj (q + 1) M

section ShortExact

variable {S : ShortComplex 𝒞} (hS : S.ShortExact) (q : ℕ)

include hS

/-- If `a` is bijective at `X₃`, the kernel of `B^q(X₁) → B^q(X₂)` comes from `A^q(X₁)`. -/
lemma exists_of_map_f_eq_zero (h : P.Bij S.X₃) (y : (P.B q).obj S.X₁)
    (hy : ((P.B q).map S.f).hom y = 0) :
    ∃ x, ((P.a q).app S.X₁).hom x = y ∧ ((P.A q).map S.f).hom x = 0 := by
  cases q with
  | zero =>
    have : y = 0 := P.injB₀ hS (hy.trans (map_zero _).symm)
    exact ⟨0, by rw [map_zero, this], map_zero _⟩
  | succ q =>
    obtain ⟨z, rfl⟩ := (P.exactB₁ hS q _).mp hy
    obtain ⟨z', rfl⟩ := (h q).1 z
    exact ⟨P.δA hS q z', P.a_δ hS q z', (P.exactA₁ hS q).apply_apply_eq_zero z'⟩

/-- Cokernels of `a^q`: `coker(X₁) → coker(X₂)` is injective if `a` is bijective at `X₃`. -/
lemma coker_f_injective (h : P.Bij S.X₃) (y : (P.B q).obj S.X₁) (x : (P.A q).obj S.X₂)
    (hx : ((P.a q).app S.X₂).hom x = ((P.B q).map S.f).hom y) :
    ∃ x', ((P.a q).app S.X₁).hom x' = y := by
  have h₀ : ((P.A q).map S.g).hom x = 0 := by
    apply (h q).2
    rw [P.a_map, hx]
    exact (P.exactB₂ hS q).apply_apply_eq_zero y
  obtain ⟨x₁, rfl⟩ := (P.exactA₂ hS q _).mp h₀
  rw [P.a_map, ← sub_eq_zero, ← map_sub] at hx
  obtain ⟨x₂, hx₂, -⟩ := P.exists_of_map_f_eq_zero hS q h _ hx
  exact ⟨x₁ - x₂, by rw [map_sub, hx₂, sub_sub_cancel]⟩

/-- Cokernels of `a^q`: `coker(X₂) → coker(X₃)` is injective if `a` is bijective at `X₁`. -/
lemma coker_g_injective (h : P.Bij S.X₁) (y : (P.B q).obj S.X₂) (x : (P.A q).obj S.X₃)
    (hx : ((P.a q).app S.X₃).hom x = ((P.B q).map S.g).hom y) :
    ∃ x', ((P.a q).app S.X₂).hom x' = y := by
  have h₀ : P.δA hS q x = 0 := by
    apply (h (q + 1)).2
    rw [P.a_δ, hx]
    exact (P.exactB₃ hS q).apply_apply_eq_zero y
  obtain ⟨x₁, rfl⟩ := (P.exactA₃ hS q _).mp h₀
  rw [P.a_map, ← sub_eq_zero, ← map_sub] at hx
  obtain ⟨z, hz⟩ := (P.exactB₂ hS q _).mp hx
  obtain ⟨z', rfl⟩ := (h q).1 z
  exact ⟨x₁ - ((P.A q).map S.f).hom z', by rw [map_sub, P.a_map, hz, sub_sub_cancel]⟩

/-- Kernels of `a^{q+1}`: `ker(X₁) → ker(X₂)` is onto if `a` is bijective at `X₃`. -/
lemma ker_f_surjective (h : P.Bij S.X₃) (x : (P.A (q + 1)).obj S.X₂)
    (hx : ((P.a (q + 1)).app S.X₂).hom x = 0) :
    ∃ x', ((P.a (q + 1)).app S.X₁).hom x' = 0 ∧ ((P.A (q + 1)).map S.f).hom x' = x := by
  have h₀ : ((P.A (q + 1)).map S.g).hom x = 0 := by
    apply (h (q + 1)).2
    rw [P.a_map, hx, map_zero]
  obtain ⟨x₁, rfl⟩ := (P.exactA₂ hS (q + 1) _).mp h₀
  rw [P.a_map] at hx
  obtain ⟨x₂, hx₂, hx₂'⟩ := P.exists_of_map_f_eq_zero hS (q + 1) h _ hx
  exact ⟨x₁ - x₂, by rw [map_sub, hx₂, sub_self], by rw [map_sub, hx₂', sub_zero]⟩

/-- Kernels of `a^{q+1}`: `ker(X₂) → ker(X₃)` is onto if `a` is bijective at `X₁`. -/
lemma ker_g_surjective (h : P.Bij S.X₁) (x : (P.A (q + 1)).obj S.X₃)
    (hx : ((P.a (q + 1)).app S.X₃).hom x = 0) :
    ∃ x', ((P.a (q + 1)).app S.X₂).hom x' = 0 ∧ ((P.A (q + 1)).map S.g).hom x' = x := by
  have h₀ : P.δA hS (q + 1) x = 0 := by
    apply (h (q + 2)).2
    rw [P.a_δ, hx, map_zero]
  obtain ⟨x₁, rfl⟩ := (P.exactA₃ hS (q + 1) _).mp h₀
  rw [P.a_map] at hx
  obtain ⟨z, hz⟩ := (P.exactB₂ hS (q + 1) _).mp hx
  obtain ⟨z', rfl⟩ := (h (q + 1)).1 z
  refine ⟨x₁ - ((P.A (q + 1)).map S.f).hom z', by rw [map_sub, P.a_map, hz, sub_self], ?_⟩
  rw [map_sub, (P.exactA₂ hS (q + 1)).apply_apply_eq_zero, sub_zero]

/-- Kernels of `a^{q+1}`: `ker(X₁) → ker(X₂)` is injective if `a` is bijective at `X₃` and `a^q` is
onto at `X₂`. -/
lemma ker_f_injective (h : P.Bij S.X₃) (h₂ : P.Sur q S.X₂) (x : (P.A (q + 1)).obj S.X₁)
    (hx : ((P.a (q + 1)).app S.X₁).hom x = 0) (hx' : ((P.A (q + 1)).map S.f).hom x = 0) :
    x = 0 := by
  obtain ⟨z, rfl⟩ := (P.exactA₁ hS q _).mp hx'
  rw [P.a_δ] at hx
  obtain ⟨w, hw⟩ := (P.exactB₃ hS q _).mp hx
  obtain ⟨w', rfl⟩ := h₂ w
  rw [← P.a_map, ← sub_eq_zero, ← map_sub] at hw
  have : z = ((P.A q).map S.g).hom w' := (sub_eq_zero.mp ((h q).2 _ hw)).symm
  rw [this]
  exact (P.exactA₃ hS q).apply_apply_eq_zero w'

/-- Kernels of `a^{q+1}`: `ker(X₂) → ker(X₃)` is injective if `a` is bijective at `X₁` and `a^q` is
onto at `X₃`. -/
lemma ker_g_injective (h : P.Bij S.X₁) (h₃ : P.Sur q S.X₃) (x : (P.A (q + 1)).obj S.X₂)
    (hx : ((P.a (q + 1)).app S.X₂).hom x = 0) (hx' : ((P.A (q + 1)).map S.g).hom x = 0) :
    x = 0 := by
  obtain ⟨z, rfl⟩ := (P.exactA₂ hS (q + 1) _).mp hx'
  rw [P.a_map] at hx
  obtain ⟨w, hw⟩ := (P.exactB₁ hS q _).mp hx
  obtain ⟨w', rfl⟩ := h₃ w
  rw [← P.a_δ, ← sub_eq_zero, ← map_sub] at hw
  have : z = P.δA hS q w' := (sub_eq_zero.mp ((h (q + 1)).2 _ hw)).symm
  rw [this]
  exact (P.exactA₁ hS q).apply_apply_eq_zero w'

/-- `T^q` passes from `X₂` to `X₃` if `a` is bijective at `X₁`. -/
lemma T_X₃ (h : P.Bij S.X₁) (h₂ : P.T q S.X₂) : P.T q S.X₃ := by
  refine ⟨fun y ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨k, hk⟩ := (h (q + 1)).1 (P.δB hS q y)
    have h₀ : ((P.A (q + 1)).map S.f).hom k = 0 := by
      apply h₂.2
      rw [P.a_map, hk]
      exact (P.exactB₁ hS q).apply_apply_eq_zero y
    obtain ⟨z, rfl⟩ := (P.exactA₁ hS q _).mp h₀
    rw [P.a_δ, eq_comm, ← sub_eq_zero, ← map_sub] at hk
    obtain ⟨w, hw⟩ := (P.exactB₃ hS q _).mp hk
    obtain ⟨w', rfl⟩ := h₂.1 w
    exact ⟨z + ((P.A q).map S.g).hom w', by rw [map_add, P.a_map, hw, add_sub_cancel]⟩
  · obtain ⟨x', hx', rfl⟩ := P.ker_g_surjective hS q h x hx
    rw [h₂.2 x' hx', map_zero]

/-- `T^q` passes from `X₁` and `X₃` to `X₂`. -/
lemma T_X₂ (h₁ : P.T q S.X₁) (h₃ : P.T q S.X₃) : P.T q S.X₂ := by
  refine ⟨fun y ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨z, hz⟩ := h₃.1 (((P.B q).map S.g).hom y)
    have h₀ : P.δA hS q z = 0 := by
      apply h₁.2
      rw [P.a_δ, hz]
      exact (P.exactB₃ hS q).apply_apply_eq_zero y
    obtain ⟨x, rfl⟩ := (P.exactA₃ hS q _).mp h₀
    rw [P.a_map, eq_comm, ← sub_eq_zero, ← map_sub] at hz
    obtain ⟨w, hw⟩ := (P.exactB₂ hS q _).mp hz
    obtain ⟨w', rfl⟩ := h₁.1 w
    exact ⟨x + ((P.A q).map S.f).hom w', by rw [map_add, P.a_map, hw, add_sub_cancel]⟩
  · have h₀ : ((P.A (q + 1)).map S.g).hom x = 0 := by
      apply h₃.2
      rw [P.a_map, hx, map_zero]
    obtain ⟨z, rfl⟩ := (P.exactA₂ hS (q + 1) _).mp h₀
    rw [P.a_map] at hx
    obtain ⟨w, hw⟩ := (P.exactB₁ hS q _).mp hx
    obtain ⟨w', rfl⟩ := h₃.1 w
    rw [← P.a_δ, ← sub_eq_zero, ← map_sub] at hw
    have : z = P.δA hS q w' := (sub_eq_zero.mp (h₁.2 _ hw)).symm
    rw [this]
    exact (P.exactA₁ hS q).apply_apply_eq_zero w'

/-- Extensions: if `a` is bijective at `X₁` and `X₃`, it is bijective at `X₂`. -/
lemma bij_X₂ (h₁ : P.Bij S.X₁) (h₃ : P.Bij S.X₃) : P.Bij S.X₂ := by
  have hT : ∀ q, P.T q S.X₂ := fun q ↦
    P.T_X₂ hS q ⟨(h₁ q).1, (h₁ (q + 1)).2⟩ ⟨(h₃ q).1, (h₃ (q + 1)).2⟩
  intro q
  refine ⟨(hT q).1, ?_⟩
  cases q with
  | zero =>
    intro x hx
    have h₀ : ((P.A 0).map S.g).hom x = 0 := by
      apply (h₃ 0).2
      rw [P.a_map, hx, map_zero]
    obtain ⟨z, rfl⟩ := (P.exactA₂ hS 0 _).mp h₀
    rw [P.a_map] at hx
    have hz : ((P.a 0).app S.X₁).hom z = 0 := P.injB₀ hS (hx.trans (map_zero _).symm)
    rw [(h₁ 0).2 z hz, map_zero]
  | succ q => exact (hT q).2

end ShortExact

/-- A map is *good* if `a` is bijective, in all degrees, on its kernel and its cokernel. -/
def Good {M N : 𝒞} (u : M ⟶ N) : Prop :=
  P.Bij (kernel (Abelian.factorThruImage u)) ∧ P.Bij (cokernel u)

section Good

variable {M N : 𝒞} (u : M ⟶ N)

lemma shortExact_kernel_factorThruImage :
    (ShortComplex.kernelSequence (Abelian.factorThruImage u)).ShortExact :=
  { exact := ShortComplex.kernelSequence_exact _
    mono_f := equalizer.ι_mono
    epi_g := inferInstanceAs (Epi (Abelian.factorThruImage u)) }

/-- The short exact sequence `0 → im u → N → coker u → 0`. -/
lemma shortExact_image :
    (ShortComplex.mk (Abelian.image.ι u) (cokernel.π u) (kernel.condition _)).ShortExact :=
  { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel (cokernel.π u))
    mono_f := inferInstanceAs (Mono (kernel.ι _))
    epi_g := inferInstanceAs (Epi (cokernel.π u)) }

lemma map_factor (F : 𝒞 ⥤ ModuleCat.{0} ℂ) (x : F.obj M) :
    (F.map (Abelian.image.ι u)).hom ((F.map (Abelian.factorThruImage u)).hom x) =
      (F.map u).hom x := by
  have h : F.map (Abelian.factorThruImage u) ≫ F.map (Abelian.image.ι u) = F.map u := by
    rw [← F.map_comp, Abelian.image.fac]
  exact congrArg (fun k ↦ k.hom x) h

variable {P u} (hu : P.Good u) (q : ℕ)

include hu

lemma Good.coker_injective (y : (P.B q).obj M) (x : (P.A q).obj N)
    (hx : ((P.a q).app N).hom x = ((P.B q).map u).hom y) :
    ∃ x', ((P.a q).app M).hom x' = y := by
  rw [← map_factor u] at hx
  obtain ⟨x₁, hx₁⟩ := P.coker_f_injective (shortExact_image u) q hu.2 _ x hx
  exact P.coker_g_injective (shortExact_kernel_factorThruImage u) q hu.1 y x₁ hx₁

lemma Good.sur (h : P.Sur q N) : P.Sur q M := fun y ↦ by
  obtain ⟨x, hx⟩ := h (((P.B q).map u).hom y)
  exact hu.coker_injective q y x hx

lemma Good.ker_surjective (x : (P.A (q + 1)).obj N) (hx : ((P.a (q + 1)).app N).hom x = 0) :
    ∃ x', ((P.a (q + 1)).app M).hom x' = 0 ∧ ((P.A (q + 1)).map u).hom x' = x := by
  obtain ⟨x₁, hx₁, rfl⟩ := P.ker_f_surjective (shortExact_image u) q hu.2 x hx
  obtain ⟨x₂, hx₂, rfl⟩ :=
    P.ker_g_surjective (shortExact_kernel_factorThruImage u) q hu.1 x₁ hx₁
  exact ⟨x₂, hx₂, (map_factor u _ x₂).symm⟩

lemma Good.ker_injective (h : P.Sur q N) (x : (P.A (q + 1)).obj M)
    (hx : ((P.a (q + 1)).app M).hom x = 0) (hx' : ((P.A (q + 1)).map u).hom x = 0) : x = 0 := by
  have hI : P.Sur q (Abelian.image u) := fun y ↦ by
    obtain ⟨z, hz⟩ := h (((P.B q).map (Abelian.image.ι u)).hom y)
    exact P.coker_f_injective (shortExact_image u) q hu.2 y z hz
  refine P.ker_g_injective (shortExact_kernel_factorThruImage u) q hu.1 hI x hx ?_
  refine P.ker_f_injective (shortExact_image u) q hu.2 h _ ?_ ?_
  · exact (P.a_map (q + 1) (Abelian.factorThruImage u) x).trans (by rw [hx, map_zero])
  · exact (map_factor u _ x).trans hx'

lemma Good.T_of_T (h : P.T q M) : P.T q N :=
  P.T_X₂ (shortExact_image u) q (P.T_X₃ (shortExact_kernel_factorThruImage u) q hu.1 h)
    ⟨(hu.2 q).1, (hu.2 (q + 1)).2⟩

end Good

/-! ### The eigenvalue argument -/

variable (K : 𝒞 → Prop)
  (hA : ∀ N, K N → ∀ q, Module.Finite ℂ ((P.A q).obj N))
  (hB : ∀ N, K N → ∀ q, Module.Finite ℂ ((P.B q).obj N))
  (hK : ∀ N, K N → ∃ (M : 𝒞) (s t : M ⟶ N) (u : ℂ → (M ⟶ N)), K M ∧ P.Good s ∧
    (∀ c, P.Good (u c)) ∧
    (∀ c q, ((P.A q).map (u c)).hom = ((P.A q).map t).hom - c • ((P.A q).map s).hom) ∧
    (∀ c q, ((P.B q).map (u c)).hom = ((P.B q).map t).hom - c • ((P.B q).map s).hom))

/-- The map on cokernels of `a^q` induced by `u`. -/
def cokerMap (q : ℕ) {M N : 𝒞} (u : M ⟶ N) :
    ((P.B q).obj M ⧸ LinearMap.range ((P.a q).app M).hom) →ₗ[ℂ]
      ((P.B q).obj N ⧸ LinearMap.range ((P.a q).app N).hom) :=
  Submodule.mapQ _ _ ((P.B q).map u).hom (by
    rintro _ ⟨x, rfl⟩
    exact ⟨((P.A q).map u).hom x, P.a_map q u x⟩)

lemma Good.cokerMap_injective {q : ℕ} {M N : 𝒞} {u : M ⟶ N} (hu : P.Good u) :
    Function.Injective (P.cokerMap q u) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).mp hy
  obtain ⟨x', rfl⟩ := hu.coker_injective q y x hx
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x', rfl⟩

/-- The map on kernels of `a^q` induced by `u`. -/
def kerMap (q : ℕ) {M N : 𝒞} (u : M ⟶ N) :
    LinearMap.ker ((P.a q).app M).hom →ₗ[ℂ] LinearMap.ker ((P.a q).app N).hom :=
  (((P.A q).map u).hom.comp (LinearMap.ker ((P.a q).app M).hom).subtype).codRestrict _ fun x ↦ by
    rw [LinearMap.mem_ker]
    exact (P.a_map q u x.1).trans (by rw [LinearMap.mem_ker.mp x.2, map_zero])

include hA hB hK in
/-- **The eigenvalue argument**: under the hypotheses above, `a^q` is onto and `a^{q+1}` is injective
at every object `N` of the class, for every `q`. -/
theorem T_of_pencil (N : 𝒞) (hN : K N) (q : ℕ) : P.T q N := by
  classical
  let d : 𝒞 → ℕ := fun M ↦
    Module.finrank ℂ ((P.B q).obj M ⧸ LinearMap.range ((P.a q).app M).hom)
  -- an object `M` of the class, with `T^q(M) → T^q(N)` and `coker a^q` as small as possible
  let S : Set ℕ := {n | ∃ M, K M ∧ (P.T q M → P.T q N) ∧ d M = n}
  have hSne : S.Nonempty := ⟨d N, N, hN, id, rfl⟩
  obtain ⟨M, hM, hMN, hdM⟩ := Nat.sInf_mem hSne
  refine hMN ?_
  obtain ⟨M₁, s, t, u, hM₁, hs, hu, huA, huB⟩ := hK M hM
  have : Module.Finite ℂ ((P.B q).obj M) := hB M hM q
  have : Module.Finite ℂ ((P.B q).obj M₁) := hB M₁ hM₁ q
  have : Module.Finite ℂ ((P.A (q + 1)).obj M) := hA M hM (q + 1)
  have : Module.Finite ℂ ((P.A (q + 1)).obj M₁) := hA M₁ hM₁ (q + 1)
  have hle : d M ≤ d M₁ := by
    rw [hdM]
    exact Nat.sInf_le ⟨M₁, hM₁, fun h ↦ hMN (hs.T_of_T q h), rfl⟩
  have hge : d M₁ ≤ d M := LinearMap.finrank_le_finrank_of_injective (f := P.cokerMap q s)
    hs.cokerMap_injective
  have hsub := LinearMap.subsingleton_of_pencil (le_antisymm hge hle) (P.cokerMap q s)
    (P.cokerMap q t) hs.cokerMap_injective fun c ↦ by
      have e : P.cokerMap q t - c • P.cokerMap q s = P.cokerMap q (u c) := by
        refine LinearMap.ext fun y ↦ ?_
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, cokerMap, Submodule.mapQ_apply, huB]
        rfl
      rw [e]
      exact (hu c).cokerMap_injective
  have hsur : P.Sur q M := by
    intro y
    have h₀ : (Submodule.Quotient.mk y : (P.B q).obj M ⧸ LinearMap.range ((P.a q).app M).hom) = 0 :=
      Subsingleton.elim _ _
    exact (Submodule.Quotient.mk_eq_zero _).mp h₀
  refine ⟨hsur, ?_⟩
  have hbij : ∀ {v : M₁ ⟶ M}, P.Good v → Function.Bijective (P.kerMap (q + 1) v) := by
    intro v hv
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      exact Subtype.ext (hv.ker_injective q hsur x.1 x.2 (congrArg Subtype.val hx))
    · intro x
      obtain ⟨x', hx', hx''⟩ := hv.ker_surjective q x.1 x.2
      exact ⟨⟨x', hx'⟩, Subtype.ext hx''⟩
  have hsub' := LinearMap.subsingleton_of_pencil
    (LinearEquiv.finrank_eq (LinearEquiv.ofBijective _ (hbij hs))) (P.kerMap (q + 1) s)
    (P.kerMap (q + 1) t) (hbij hs).1 fun c ↦ by
      have e : P.kerMap (q + 1) t - c • P.kerMap (q + 1) s = P.kerMap (q + 1) (u c) := by
        refine LinearMap.ext fun x ↦ Subtype.ext ?_
        change ((P.A (q + 1)).map t).hom x.1 - c • ((P.A (q + 1)).map s).hom x.1 =
          ((P.A (q + 1)).map (u c)).hom x.1
        rw [huA]
        rfl
      rw [e]
      exact (hbij (hu c)).1
  intro x hx
  exact congrArg Subtype.val (Subsingleton.elim
    (⟨x, hx⟩ : LinearMap.ker ((P.a (q + 1)).app M).hom) 0)

include hA hB hK in
/-- Under the hypotheses above, `a` is bijective in all degrees at the objects of the class where
`a⁰` is injective. -/
theorem bij_of_pencil (N : 𝒞) (hN : K N) (h₀ : P.Inj 0 N) : P.Bij N := fun q ↦
  ⟨(P.T_of_pencil K hA hB hK N hN q).1, match q with
    | 0 => h₀
    | q + 1 => (P.T_of_pencil K hA hB hK N hN q).2⟩

end DeltaPair
