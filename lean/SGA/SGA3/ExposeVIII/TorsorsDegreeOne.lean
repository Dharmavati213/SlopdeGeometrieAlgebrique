/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIII.Torsors


/-!
# SGA 3, Exposé VIII, 4.3, over an affine base: torsors under `𝔾_m` are determined by `A₁`

Over `Spec R`, a torsor under `𝔾_m = D(ℤ)` is the spectrum of a unit-graded `ℤ`-algebra
`A = ⨁ Aₙ` (`GradedTorsor.IsUnitGraded`, VIII 4.1, 4.6), and VIII 4.3 associates with it the
invertible module `A₁`.

* `eqOn_neg`, `eqOn_add`: two algebra maps out of a unit-graded algebra that agree on `Aₘ` agree on
  `A₋ₘ` (as `1 ∈ Aₘ A₋ₘ` and `A₀ = R`), and agreeing on `Aₘ`, `Aₙ` they agree on `Aₘ₊ₙ`.
* `algHom_ext_of_eqOn_one`: the faithfulness in 4.3. An algebra map out of `A` (graded or not) is
  determined by its values on `A₁`.

Missing from 4.3: the fullness (a map `A₁ → A'₁` extends) and the essential surjectivity (every
invertible module is an `A₁`, with `A = ⨁ L^{⊗n}`).
-/

open GradedTorsor DirectSum

namespace SGA.SGA3.ExposeVIII

variable {R A A' ι : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing A'] [Algebra R A']
  [DecidableEq ι] [AddCommGroup ι] {𝒜 : ι → Submodule R A} [GradedAlgebra 𝒜]

/-- Two algebra maps agreeing on `Aₘ` agree on `A₋ₘ`, for a unit-graded algebra. -/
lemma eqOn_neg (h : IsUnitGraded 𝒜) {f g : A →ₐ[R] A'} {m : ι}
    (hm : ∀ x ∈ 𝒜 m, f x = g x) : ∀ x ∈ 𝒜 (-m), f x = g x := by
  intro x hx
  obtain ⟨s, a, b, hab⟩ := h.exists_sum_eq_one m
  have h0 (i : ℕ) : f (x * a i) = g (x * a i) := by
    have hmem : x * a i ∈ 𝒜 0 := by
      have := SetLike.mul_mem_graded hx (a i).2
      rwa [neg_add_cancel] at this
    obtain ⟨r, hr⟩ := h.exists_algebraMap_eq hmem
    rw [← hr, f.commutes, g.commutes]
  calc f x = f x * g 1 := by rw [map_one, mul_one]
    _ = ∑ i ∈ s, f x * f (a i) * g (b i) := by
        rw [← hab, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, hm _ (a i).2, mul_assoc]
    _ = ∑ i ∈ s, g (x * a i) * g (b i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← map_mul, h0]
    _ = g x := by
        simp_rw [← map_mul, ← map_sum, mul_assoc, ← Finset.mul_sum, hab, mul_one]

/-- Two algebra maps agreeing on `Aₘ` and on `Aₙ` agree on `Aₘ₊ₙ`, for a unit-graded algebra. -/
lemma eqOn_add (h : IsUnitGraded 𝒜) {f g : A →ₐ[R] A'} {m n : ι}
    (hm : ∀ x ∈ 𝒜 m, f x = g x) (hn : ∀ x ∈ 𝒜 n, f x = g x) :
    ∀ x ∈ 𝒜 (m + n), f x = g x := by
  intro x hx
  obtain ⟨t, ht⟩ := (h.bijective_mulMap m n).2 ⟨x, hx⟩
  have e : f.toLinearMap ∘ₗ (𝒜 (m + n)).subtype ∘ₗ mulMap 𝒜 m n =
      g.toLinearMap ∘ₗ (𝒜 (m + n)).subtype ∘ₗ mulMap 𝒜 m n := by
    refine TensorProduct.ext' fun a b ↦ ?_
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, coe_mulMap_tmul,
      AlgHom.toLinearMap_apply, map_mul, hm _ a.2, hn _ b.2]
  have := congr($e t)
  simp only [LinearMap.comp_apply, ht, Submodule.subtype_apply, AlgHom.toLinearMap_apply] at this
  exact this

/-- **VIII 4.3**, over an affine base, the faithfulness: an algebra map out of the algebra of a
torsor under `𝔾_m` (a unit-graded `ℤ`-algebra) is determined by its values on `A₁`. In particular
a morphism of torsors is determined by the map of the invertible modules `A₁`. -/
theorem algHom_ext_of_eqOn_one {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] (h : IsUnitGraded 𝒜)
    {f g : A →ₐ[R] A'} (h1 : ∀ x ∈ 𝒜 1, f x = g x) : f = g := by
  have h0 : ∀ x ∈ 𝒜 0, f x = g x := fun x hx ↦ by
    obtain ⟨r, rfl⟩ := h.exists_algebraMap_eq hx
    rw [f.commutes, g.commutes]
  have hnat : ∀ n : ℕ, ∀ x ∈ 𝒜 (n : ℤ), f x = g x := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      have := eqOn_add h ih h1
      push_cast
      exact this
  have hall : ∀ n : ℤ, ∀ x ∈ 𝒜 n, f x = g x := by
    intro n
    rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
    · exact hnat k
    · exact eqOn_neg h (hnat k)
  classical
  refine AlgHom.ext fun a ↦ ?_
  rw [← sum_support_decompose 𝒜 a, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hall i _ (decompose 𝒜 a i).2

end SGA.SGA3.ExposeVIII
