/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXIX.RootSpaces

/-!
# SGA 3, Exposé XII, 4.7 d): the kernel of the adjoint action of a torus

Let `T = D(Γ) → G = Spec A` be given by a map of bialgebras `φ : A → R[Γ]`. A point `t` of `T`
with values in `B` acts on the Lie algebra `𝔤` of `G` by `D ↦ (t ∘ φ) D (t ∘ φ)⁻¹` (II 4.1).

* `conj_eq_self_of_roots`: over any ring, with `A` of finite type: if `α(t) = 1` for every root
  `α`, then `t` acts trivially on `𝔤`. The reason is that `𝔤` is the sum of the `𝔤^α`.
* `eq_one_of_conj_eq_self`: over a field, the converse.
* `conj_eq_self_iff_roots`: **4.7 d)** over a field, on points. The kernel of `θ : T → GL(𝔤)` is
  `⋂_{α ∈ R} Ker(α)`. By XII 4.8 this is the reductive centre of `G` when `T` is a maximal torus.

Differences from SGA:
* SGA works over any base, with `G` smooth, affine and with connected fibres. Here the base is a
  field for the converse, and the statement is on the points of `T`.
* SGA proves d) with the centralizer of `Ker θ` (XI 5.3) and deduces 4.8 from it. Here 4.8 is
  already proved (`isReductiveCentre_of_roots_of_field`), and d) is read off the weights.
-/

universe u

open WithConv HopfAdjoint

namespace SGA.SGA3.ExposeXII

variable {R A Γ : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A] [CommGroup Γ]
  (φ : A →ₐc[R] MonoidAlgebra R Γ)

/-- **XII 4.7 d)** over a ring, one direction: a point `t` of `T = D(Γ)` with `α(t) = 1` for every
root `α` acts trivially on the Lie algebra `𝔤` of `G`. -/
theorem conj_eq_self_of_roots [Algebra.FiniteType R A] {B : Type u} [CommRing B] [Algebra R B]
    (t : MonoidAlgebra R Γ →ₐ[R] B)
    (ht : ∀ α ∈ ExposeXIX.roots φ, t (MonoidAlgebra.single α 1) = 1)
    (X : pointDerivations R A R) :
    conj (t.comp (φ : A →ₐ[R] MonoidAlgebra R Γ)) (Algebra.linearMap R B ∘ₗ X.1) =
      Algebra.linearMap R B ∘ₗ X.1 := by
  classical
  have hX : X ∈ ⨆ α, weightSpace φ α :=
    (isInternal_weightSpace φ).submodule_iSup_eq_top ▸ Submodule.mem_top
  induction hX using Submodule.iSup_induction' with
  | mem α Y hY =>
    rw [(mem_weightSpace_iff φ α Y).1 hY B t]
    by_cases h1 : α = 1
    · subst h1
      rw [← MonoidAlgebra.one_def, map_one, one_smul]
    by_cases h0 : weightSpace φ α = ⊥
    · have : Y = 0 := by simpa [h0] using hY
      subst this
      simp
    · rw [ht α ⟨h1, h0⟩, one_smul]
  | zero => simp
  | add Y Z _ _ hY hZ =>
    rw [Submodule.coe_add, LinearMap.comp_add, map_add, hY, hZ]

/-- **XII 4.7 d)** over a field, the other direction: a point `t` of `T` acting trivially on `𝔤`
satisfies `α(t) = 1` for every root `α`. -/
theorem eq_one_of_conj_eq_self {k : Type u} [Field k] [HopfAlgebra k A]
    (ψ : A →ₐc[k] MonoidAlgebra k Γ) {B : Type u} [CommRing B] [Algebra k B]
    (t : MonoidAlgebra k Γ →ₐ[k] B)
    (ht : ∀ X : pointDerivations k A k,
      conj (t.comp (ψ : A →ₐ[k] MonoidAlgebra k Γ)) (Algebra.linearMap k B ∘ₗ X.1) =
        Algebra.linearMap k B ∘ₗ X.1)
    {α : Γ} (hα : α ∈ ExposeXIX.roots ψ) : t (MonoidAlgebra.single α 1) = 1 := by
  obtain ⟨X, hX, hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.2
  have h := (mem_weightSpace_iff ψ α X).1 hX B t
  rw [ht X] at h
  obtain ⟨a, ha⟩ : ∃ a, X.1 a ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hX0 (Subtype.ext (LinearMap.ext hcon))
  have h2 := congr($h a)
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, Algebra.linearMap_apply,
    smul_eq_mul] at h2
  have hu : IsUnit (algebraMap k B (X.1 a)) := (IsUnit.mk0 _ ha).map _
  have h3 : algebraMap k B (X.1 a) * t (MonoidAlgebra.single α 1) = algebraMap k B (X.1 a) * 1 := by
    rw [mul_one, mul_comm]
    exact h2.symm
  exact hu.mul_left_cancel h3

/-- **XII 4.7 d)** over a field, on points: a point `t` of `T = D(Γ)` (with values in any
`k`-algebra) acts trivially on the Lie algebra `𝔤` of `G` iff `α(t) = 1` for every root `α`. So the
kernel of `T → GL(𝔤)` is `⋂_{α ∈ R} Ker(α) = D(Γ / ⟨R⟩)`, which is the reductive centre of `G` by
XII 4.8 (`ExposeXIX.RootWeightsLie.isReductiveCentre_of_roots_of_field`) when `T` is a maximal
torus. -/
theorem conj_eq_self_iff_roots {k : Type u} [Field k] [HopfAlgebra k A] [Algebra.FiniteType k A]
    (ψ : A →ₐc[k] MonoidAlgebra k Γ) {B : Type u} [CommRing B] [Algebra k B]
    (t : MonoidAlgebra k Γ →ₐ[k] B) :
    (∀ X : pointDerivations k A k,
      conj (t.comp (ψ : A →ₐ[k] MonoidAlgebra k Γ)) (Algebra.linearMap k B ∘ₗ X.1) =
        Algebra.linearMap k B ∘ₗ X.1) ↔
      ∀ α ∈ ExposeXIX.roots ψ, t (MonoidAlgebra.single α 1) = 1 :=
  ⟨fun h _ hα ↦ eq_one_of_conj_eq_self ψ t h hα, fun h X ↦ conj_eq_self_of_roots ψ t h X⟩

end SGA.SGA3.ExposeXII
