/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# SGA 4, Exposé XVII, 5.5.23: Tor-dimension at residue fields

Let `A` be a noetherian ring and `P` a complex of flat `A`-modules. If the complexes `k(x) ⊗ P` have
no cohomology in degrees `< m`, for every point `x` of `Spec A`, then neither has `N ⊗ P`, for every
`A`-module `N` (`tensorExactAt_of_residueField`).

A complex bounded above is isomorphic, in the derived category, to a bounded above complex of flat
modules, and then the derived tensor product with `N` is the ordinary one. So this is SGA's
statement, for complexes which are given by flat modules.
-/

universe u v

open TensorProduct

namespace SGA.SGA4.ExposeXVII

variable {A : Type u} [CommRing A] {P : ℤ → Type v} [∀ i, AddCommGroup (P i)]
  [∀ i, Module A (P i)] (d : ∀ i, P i →ₗ[A] P (i + 1))

/-- The complex `N ⊗ P` is exact at `N ⊗ P (i + 1)`. -/
def TensorExactAt (N : Type*) [AddCommGroup N] [Module A N] (i : ℤ) : Prop :=
  ∀ z : N ⊗[A] P (i + 1), (d (i + 1)).lTensor N z = 0 → ∃ y : N ⊗[A] P i, (d i).lTensor N y = z

section

variable {d} {N N₁ N₂ N₃ : Type*} [AddCommGroup N] [Module A N] [AddCommGroup N₁] [Module A N₁]
  [AddCommGroup N₂] [Module A N₂] [AddCommGroup N₃] [Module A N₃]

theorem lTensor_rTensor (f : N₁ →ₗ[A] N₂) (i : ℤ) (y : N₁ ⊗[A] P i) :
    (d i).lTensor N₂ (f.rTensor (P i) y) = f.rTensor (P (i + 1)) ((d i).lTensor N₁ y) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
    LinearMap.rTensor_comp_lTensor]

theorem tensorExactAt_of_subsingleton [Subsingleton N] (i : ℤ) : TensorExactAt d N i := fun z _ =>
  ⟨0, by rw [Subsingleton.elim z 0, map_zero]⟩

theorem TensorExactAt.of_linearEquiv (e : N₁ ≃ₗ[A] N₂) {i : ℤ} (h : TensorExactAt d N₁ i) :
    TensorExactAt d N₂ i := by
  intro z hz
  obtain ⟨y, hy⟩ := h ((e.symm : N₂ →ₗ[A] N₁).rTensor _ z) (by rw [lTensor_rTensor, hz, map_zero])
  refine ⟨(e : N₁ →ₗ[A] N₂).rTensor _ y, ?_⟩
  rw [lTensor_rTensor, hy, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  simp

variable [∀ i, Module.Flat A (P i)]

/-- Exactness for `N₁` and `N₃` gives exactness for an extension `N₂` of `N₃` by `N₁`. -/
theorem TensorExactAt.of_exact (hd : ∀ i, d (i + 1) ∘ₗ d i = 0) {f : N₁ →ₗ[A] N₂}
    {g : N₂ →ₗ[A] N₃} (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) {i : ℤ} (h₁ : TensorExactAt d N₁ i) (h₃ : TensorExactAt d N₃ i) :
    TensorExactAt d N₂ i := by
  intro z hz
  obtain ⟨y₃, hy₃⟩ := h₃ (g.rTensor _ z) (by rw [lTensor_rTensor, hz, map_zero])
  obtain ⟨y, rfl⟩ := LinearMap.rTensor_surjective (P i) hg y₃
  have hker : g.rTensor (P (i + 1)) (z - (d i).lTensor N₂ y) = 0 := by
    rw [map_sub, ← lTensor_rTensor, hy₃, sub_self]
  obtain ⟨z₁, hz₁⟩ := (rTensor_exact (P (i + 1)) hfg hg _).1 hker
  have hzero : (d (i + 1)).lTensor N₁ z₁ = 0 := by
    apply Module.Flat.rTensor_preserves_injective_linearMap (M := P (i + 1 + 1)) f hf
    rw [← lTensor_rTensor, hz₁, map_sub, hz, map_zero, ← LinearMap.comp_apply,
      ← LinearMap.lTensor_comp, hd]
    simp
  obtain ⟨y₁, rfl⟩ := h₁ z₁ hzero
  refine ⟨f.rTensor _ y₁ + y, ?_⟩
  rw [map_add, lTensor_rTensor, hz₁, sub_add_cancel]

/-- Exactness for `N₂`, and for `N₃` one step before, gives exactness for the kernel `N₁` of
`N₂ → N₃`. -/
theorem TensorExactAt.of_exact_left (hd : ∀ i, d (i + 1) ∘ₗ d i = 0) {f : N₁ →ₗ[A] N₂}
    {g : N₂ →ₗ[A] N₃} (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) {i : ℤ} (h₂ : TensorExactAt d N₂ (i + 1))
    (h₃ : TensorExactAt d N₃ i) : TensorExactAt d N₁ (i + 1) := by
  intro z hz
  obtain ⟨y, hy⟩ := h₂ (f.rTensor _ z) (by rw [lTensor_rTensor, hz, map_zero])
  have h0 : (d (i + 1)).lTensor N₃ (g.rTensor _ y) = 0 := by
    rw [lTensor_rTensor, hy, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
      hfg.linearMap_comp_eq_zero]
    simp
  obtain ⟨w₃, hw₃⟩ := h₃ _ h0
  obtain ⟨w, rfl⟩ := LinearMap.rTensor_surjective (P i) hg w₃
  have hker : g.rTensor (P (i + 1)) (y - (d i).lTensor N₂ w) = 0 := by
    rw [map_sub, ← lTensor_rTensor, hw₃, sub_self]
  obtain ⟨t, ht⟩ := (rTensor_exact (P (i + 1)) hfg hg _).1 hker
  refine ⟨t, Module.Flat.rTensor_preserves_injective_linearMap (M := P (i + 1 + 1)) f hf ?_⟩
  rw [← lTensor_rTensor, ht, map_sub, hy, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hd]
  simp

/-- It is enough to know exactness for the finitely generated submodules. -/
theorem tensorExactAt_of_fg {i : ℤ}
    (h : ∀ J : Submodule A N, J.FG → TensorExactAt d J i) : TensorExactAt d N i := by
  intro z hz
  obtain ⟨J, hJ, z₀, rfl⟩ := Submodule.exists_fg_le_eq_rTensor_subtype z
  have hz₀ : (d (i + 1)).lTensor J z₀ = 0 := by
    apply Module.Flat.rTensor_preserves_injective_linearMap (M := P (i + 1 + 1)) J.subtype
      J.injective_subtype
    rw [← lTensor_rTensor, hz, map_zero]
  obtain ⟨y, rfl⟩ := h J hJ z₀ hz₀
  exact ⟨J.subtype.rTensor _ y, lTensor_rTensor _ _ _⟩

end

variable [IsNoetherianRing A] [∀ i, Module.Flat A (P i)]

/-- The case of the modules `A/p`, by noetherian induction on `p`. -/
theorem tensorExactAt_quotient (hd : ∀ i, d (i + 1) ∘ₗ d i = 0) (m : ℤ)
    (h : ∀ p : PrimeSpectrum A, ∀ i < m, TensorExactAt d p.asIdeal.ResidueField i)
    (p : PrimeSpectrum A) : ∀ i < m, TensorExactAt d (A ⧸ p.asIdeal) i := by
  obtain ⟨I, hI⟩ : ∃ I, I = p.asIdeal := ⟨_, rfl⟩
  induction I using WellFoundedGT.induction generalizing p with
  | ind I ih' =>
    subst hI
    have ih : ∀ q : PrimeSpectrum A, p < q → ∀ i < m, TensorExactAt d (A ⧸ q.asIdeal) i :=
      fun q hq => ih' q.asIdeal hq q rfl
    intro i hi
    let K := p.asIdeal.ResidueField
    let f : A ⧸ p.asIdeal →ₗ[A] K := (IsScalarTower.toAlgHom A (A ⧸ p.asIdeal) K).toLinearMap
    have hf : Function.Injective f := Ideal.injective_algebraMap_quotient_residueField p.asIdeal
    let M := K ⧸ LinearMap.range f
    -- the modules killed by `p` and by an element outside `p`
    have key : ∀ (N : Type u) [AddCommGroup N] [Module A N] [Module.Finite A N],
        ((∀ a ∈ p.asIdeal, ∀ n : N, a • n = 0) ∧ ∃ s ∉ p.asIdeal, ∀ n : N, s • n = 0) →
        ∀ i < m, TensorExactAt d N i := by
      intro N _ _ hN
      refine IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime A (M := N) hN
        (motive := fun N _ _ _ => ((∀ a ∈ p.asIdeal, ∀ n : N, a • n = 0) ∧
          ∃ s ∉ p.asIdeal, ∀ n : N, s • n = 0) → ∀ i < m, TensorExactAt d N i) ?_ ?_ ?_
      · intro N _ _ _ _ _ i _
        exact tensorExactAt_of_subsingleton i
      · intro N _ _ _ q e ⟨h1, s, hs, h2⟩ i hi
        have hmem : ∀ a : A, (∀ n : N, a • n = 0) → a ∈ q.asIdeal := fun a ha => by
          have h0 := congrArg e (ha (e.symm 1))
          rw [map_smul, LinearEquiv.apply_symm_apply, map_zero, Algebra.smul_def, mul_one] at h0
          exact Ideal.Quotient.eq_zero_iff_mem.1 h0
        have hlt : p < q := lt_of_le_of_ne (fun a ha => hmem a (h1 a ha)) fun hpq => hs (by
          rw [hpq]; exact hmem s h2)
        exact (ih q hlt i hi).of_linearEquiv e.symm
      · intro N₁ _ _ _ N₂ _ _ _ N₃ _ _ _ f g hf hg hfg ih₁ ih₃ ⟨h1, s, hs, h2⟩ i hi
        refine TensorExactAt.of_exact hd hf hg hfg (ih₁ ⟨fun a ha n => hf ?_, s, hs, fun n => hf ?_⟩
          i hi) (ih₃ ⟨fun a ha n => ?_, s, hs, fun n => ?_⟩ i hi)
        · rw [map_smul, h1 a ha, map_zero]
        · rw [map_smul, h2, map_zero]
        · obtain ⟨n, rfl⟩ := hg n
          rw [← map_smul, h1 a ha, map_zero]
        · obtain ⟨n, rfl⟩ := hg n
          rw [← map_smul, h2, map_zero]
    have hM : TensorExactAt d M (i - 1) := by
      refine tensorExactAt_of_fg fun J hJ => ?_
      have : Module.Finite A J := Module.Finite.iff_fg.2 hJ
      refine key J ⟨fun a ha n => ?_, ?_⟩ (i - 1) (by omega)
      · obtain ⟨y, hy⟩ := Submodule.mkQ_surjective _ (n : M)
        apply Subtype.ext
        have hay : a • y = 0 := by
          rw [Algebra.smul_def, Ideal.algebraMap_residueField_eq_zero.2 ha, zero_mul]
        rw [Submodule.coe_smul, ← hy, ← map_smul, hay, map_zero]
        rfl
      · obtain ⟨S, hS⟩ := hJ
        -- each element of `M` is killed by an element outside `p`
        have hel : ∀ n : M, ∃ s ∉ p.asIdeal, s • n = 0 := by
          intro n
          obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ n
          obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (A ⧸ p.asIdeal)) y
          obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (b : A ⧸ p.asIdeal)
          refine ⟨s, fun hsp => nonZeroDivisors.ne_zero b.2 ?_, ?_⟩
          · rw [← hs]; exact Ideal.Quotient.eq_zero_iff_mem.2 hsp
          · rw [← map_smul]
            refine (Submodule.Quotient.mk_eq_zero _).2 ⟨a, ?_⟩
            change algebraMap (A ⧸ p.asIdeal) K a = _
            rw [← hab, ← hs, mul_comm]
            rw [Algebra.smul_def]
            rfl
        classical
        choose s hs hs0 using hel
        refine ⟨∏ n ∈ S, s n, fun hp => ?_, fun n => ?_⟩
        · obtain ⟨n, -, hn⟩ := (p.isPrime.prod_mem_iff).1 hp
          exact hs n hn
        · apply Subtype.ext
          have hn : (n : M) ∈ Submodule.span A (S : Set M) := hS ▸ n.2
          have hle : Submodule.span A (S : Set M) ≤
              LinearMap.ker (LinearMap.lsmul A M (∏ n ∈ S, s n)) := by
            rw [Submodule.span_le]
            intro n hn
            simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.lsmul_apply]
            rw [← Finset.prod_erase_mul S s hn, mul_smul, hs0, smul_zero]
          exact hle hn
    have h1 : TensorExactAt d K (i - 1 + 1) := by rw [sub_add_cancel]; exact h p i hi
    have h2 := TensorExactAt.of_exact_left hd hf (Submodule.mkQ_surjective (LinearMap.range f))
      (LinearMap.exact_map_mkQ_range f) h1 hM
    rwa [sub_add_cancel] at h2

/-- XVII.5.5.23: let `A` be noetherian and `P` a complex of flat `A`-modules. If `k(x) ⊗ P` has no
cohomology in degrees `≤ m` for every `x ∈ Spec A`, then the same holds for `N ⊗ P`, for every
`A`-module `N`.

Differences with SGA. SGA has a complex `K` of `D⁻(A)`, which is isomorphic to a bounded above complex
of flat modules; here the complex of flat modules is given, and need not be bounded. The condition
"`N ⊗ P` has no cohomology in degree `i + 1`" is `TensorExactAt d N i`. Only the direction (ii) ⇒ (i)
is stated; the other one is the case `N = k(x)`. -/
theorem tensorExactAt_of_residueField (hd : ∀ i, d (i + 1) ∘ₗ d i = 0) (m : ℤ)
    (h : ∀ p : PrimeSpectrum A, ∀ i < m, TensorExactAt d p.asIdeal.ResidueField i)
    (N : Type u) [AddCommGroup N] [Module A N] : ∀ i < m, TensorExactAt d N i := by
  intro i hi
  refine tensorExactAt_of_fg fun J hJ => ?_
  have hfin : Module.Finite A J := Module.Finite.iff_fg.2 hJ
  refine IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime A (M := J) hfin
    (motive := fun N _ _ _ => TensorExactAt d N i) ?_ ?_ ?_
  · intro N _ _ _ _
    exact tensorExactAt_of_subsingleton i
  · intro N _ _ _ q e
    exact (tensorExactAt_quotient d hd m h q i hi).of_linearEquiv e.symm
  · intro N₁ _ _ _ N₂ _ _ _ N₃ _ _ _ f g hf hg hfg h₁ h₃
    exact TensorExactAt.of_exact hd hf hg hfg h₁ h₃

/-- XVII.5.5.24, for one complex: if all the complexes `k(x) ⊗ P` are exact, then `P` is exact. In
SGA `P` is the cone of a morphism `K → L`, and the conclusion is that `K → L` is an isomorphism in the
derived category. -/
theorem exact_of_residueField (hd : ∀ i, d (i + 1) ∘ₗ d i = 0)
    (h : ∀ p : PrimeSpectrum A, ∀ i, TensorExactAt d p.asIdeal.ResidueField i) (i : ℤ) :
    Function.Exact (d i) (d (i + 1)) := by
  have h1 := tensorExactAt_of_residueField d hd (i + 1) (fun p j _ => h p j) A i (by omega)
  intro z
  constructor
  · intro hz
    obtain ⟨y, hy⟩ := h1 (1 ⊗ₜ z) (by rw [LinearMap.lTensor_tmul, hz, tmul_zero])
    refine ⟨TensorProduct.lid A _ y, ?_⟩
    have h2 := congrArg (TensorProduct.lid A _) hy
    rw [TensorProduct.lid_tmul, one_smul] at h2
    have h3 : (TensorProduct.lid A _).toLinearMap ∘ₗ (d i).lTensor A =
        d i ∘ₗ (TensorProduct.lid A _).toLinearMap := TensorProduct.ext' fun a b => by simp
    rw [← h2]
    exact (LinearMap.congr_fun h3 y).symm
  · rintro ⟨y, rfl⟩
    exact LinearMap.congr_fun (hd i) y

end SGA.SGA4.ExposeXVII
