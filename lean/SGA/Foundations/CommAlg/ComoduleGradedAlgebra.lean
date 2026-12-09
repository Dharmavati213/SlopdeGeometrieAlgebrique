/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.ComoduleGraded
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Comodule algebras over a group algebra are graded algebras

Let `R` be a commutative ring, `Γ` a monoid (written multiplicatively) and `B` a commutative
`R`-algebra with a comodule structure over `R[Γ]`, that is, a grading of `B` by `Γ`
(`Comodule.gradingEquiv`).

* `Comodule.isMultiplicative_iff`: the coaction `B ⟶ B ⊗ R[Γ]` is a morphism of rings iff the
  grading is an algebra grading (`1` has weight `1`, and weights multiply).
* `Comodule.isMultiplicative_ofGrading`: the comodule structure defined by an algebra grading is
  multiplicative.

The direction from coactions to gradings, for coactions given as algebra maps `B → B[Γ]`, is also
`GradedTorsor.IsCoaction.gradedAlgebra`; an action of `D(M)` on `Spec B` gives such a coaction
(`SGA.SGA3.ExposeIX.exists_coaction`).

## References

* SGA 3, Exposé I, 4.7.3.1 and the remark before it.
-/

open TensorProduct

namespace Comodule

variable {R Γ B : Type*} [CommRing R] [Monoid Γ] [CommRing B] [Algebra R B]
  (c : Comodule R (MonoidAlgebra R Γ) B)

/-- The coaction `B ⟶ B ⊗ R[Γ]` is a morphism of rings. -/
def IsMultiplicative : Prop :=
  c.coact 1 = 1 ∧ ∀ x y : B, c.coact (x * y) = c.coact x * c.coact y

/-- The grading of `B` by the weights is an algebra grading: `1` has weight `1`, and the product
of elements of weights `m` and `n` has weight `m n`. -/
def IsAlgebraGrading : Prop :=
  (1 : B) ∈ c.weight 1 ∧
    ∀ {m n : Γ} {x y : B}, x ∈ c.weight m → y ∈ c.weight n → x * y ∈ c.weight (m * n)

/-- SGA 3 I 4.7.3.1, over an affine base, on algebras: a comodule structure on an `R`-algebra `B`
over `R[Γ]` makes the coaction a morphism of algebras iff the grading by the weights is an algebra
grading. -/
theorem isMultiplicative_iff : c.IsMultiplicative ↔ c.IsAlgebraGrading := by
  classical
  constructor
  · rintro ⟨h1, hmul⟩
    refine ⟨?_, fun {m n x y} hx hy ↦ ?_⟩
    · rw [c.mem_weight, h1, Algebra.TensorProduct.one_def, MonoidAlgebra.one_def]
    · rw [c.mem_weight, hmul, hx, hy, Algebra.TensorProduct.tmul_mul_tmul,
        MonoidAlgebra.single_mul_single, mul_one]
  · rintro ⟨h1, hmul⟩
    refine ⟨?_, fun x y ↦ ?_⟩
    · rw [c.mem_weight.mp h1, Algebra.TensorProduct.one_def, MonoidAlgebra.one_def]
    have htop : ⨆ m, c.weight m = ⊤ := c.isInternal_weight.submodule_iSup_eq_top
    have hx : x ∈ ⨆ m, c.weight m := htop ▸ Submodule.mem_top
    have hy : y ∈ ⨆ m, c.weight m := htop ▸ Submodule.mem_top
    refine Submodule.iSup_induction _ (motive := fun x ↦ c.coact (x * y) = c.coact x * c.coact y)
      hx (fun m x hx ↦ ?_) (by simp) (fun x z hx hz ↦ by
        rw [add_mul, map_add, hx, hz, map_add, add_mul])
    refine Submodule.iSup_induction _ (motive := fun y ↦ c.coact (x * y) = c.coact x * c.coact y)
      hy (fun n y hy ↦ ?_) (by simp) (fun y z hy hz ↦ by
        rw [mul_add, map_add, hy, hz, map_add, mul_add])
    rw [c.mem_weight.mp (hmul hx hy), c.mem_weight.mp hx, c.mem_weight.mp hy,
      Algebra.TensorProduct.tmul_mul_tmul, MonoidAlgebra.single_mul_single, mul_one]

/-- SGA 3 I 4.7.3.1, over an affine base, on algebras: the comodule structure defined by an
algebra grading of `B` is multiplicative. -/
theorem isMultiplicative_ofGrading [DecidableEq Γ] (𝓜 : Γ → Submodule R B)
    [DirectSum.Decomposition 𝓜] (h1 : (1 : B) ∈ 𝓜 1)
    (hmul : ∀ {m n : Γ} {x y : B}, x ∈ 𝓜 m → y ∈ 𝓜 n → x * y ∈ 𝓜 (m * n)) :
    (ofGrading 𝓜).IsMultiplicative := by
  rw [isMultiplicative_iff, IsAlgebraGrading, weight_ofGrading]
  exact ⟨h1, hmul⟩

end Comodule
