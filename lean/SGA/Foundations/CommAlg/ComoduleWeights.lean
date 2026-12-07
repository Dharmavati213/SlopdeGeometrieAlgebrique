/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Projection
import SGA.Foundations.CommAlg.ComoduleGraded

/-!
# Weight spaces of a comodule over a group algebra

Let `R` be a commutative ring, `Γ` a set and `M` a comodule over the coalgebra `R[Γ]`. By SGA 3 I 4.7.3 (`Comodule.gradingEquiv`), this is
the same thing as a grading `M = ⨁ₘ Mₘ` by the weight spaces `Mₘ = Comodule.weight c m`. When `Γ` is a group, this is a linear action of
the diagonalizable group `D(Γ)` on `M`, over `Spec R`.

* `Comodule.isProj_component`: the component `μₘ` is a projection of `M` onto `Mₘ`. So `Mₘ` is a direct summand of `M`.
* `Comodule.projective_weight`, `Comodule.finite_weight`: if `M` is projective (resp. finite), so is each `Mₘ`.
* `Comodule.finite_weights`: if `M` is a finite module, only finitely many weight spaces are nonzero.

These are the module-theoretic part of SGA 3 XIX 3.1 (the lemma there) over an affine base, for a constant character: the weight module
`F^α` is a direct summand of `F`, so it is locally free when `F` is.
-/

open TensorProduct

namespace Comodule

variable {R Γ M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (c : Comodule R (MonoidAlgebra R Γ) M)

/-- The component `μₘ` is a projection of `M` onto the weight space `Mₘ`. -/
lemma isProj_component (m : Γ) : LinearMap.IsProj (c.weight m) (c.component m) :=
  ⟨c.component_mem m, fun x hx ↦ by rw [c.component_of_mem hx, Finsupp.single_eq_same]⟩

/-- The projection `μₘ`, as a map onto the weight space `Mₘ`. -/
noncomputable def weightRetraction (m : Γ) : M →ₗ[R] c.weight m :=
  (c.component m).codRestrict (c.weight m) (c.component_mem m)

lemma weightRetraction_comp_subtype (m : Γ) : (c.weightRetraction m).comp (c.weight m).subtype = LinearMap.id :=
  LinearMap.ext fun x ↦ Subtype.ext ((c.isProj_component m).map_id x x.2)

/-- A weight space of a projective comodule is projective: it is a direct summand. -/
theorem projective_weight [Module.Projective R M] (m : Γ) : Module.Projective R (c.weight m) :=
  Module.Projective.of_split (c.weight m).subtype (c.weightRetraction m) (c.weightRetraction_comp_subtype m)

/-- A weight space of a finite comodule is finite: it is a quotient. -/
theorem finite_weight [Module.Finite R M] (m : Γ) : Module.Finite R (c.weight m) :=
  Module.Finite.of_surjective (c.weightRetraction m) fun x ↦
    ⟨x, by simpa using congr($(c.weightRetraction_comp_subtype m) x)⟩

/-- The component of weight `m` of `x` is zero if `m` is not in the support of `μ(x)`. -/
lemma component_eq_zero_of_notMem {m : Γ} {x : M} (h : m ∉ (expand R Γ M (c.coact x)).support) : c.component m x = 0 := by
  rw [component_apply]
  exact Finsupp.notMem_support_iff.mp h

/-- A finite comodule over `R[Γ]` has only finitely many weights: all but finitely many weight spaces are zero. -/
theorem finite_weights [Module.Finite R M] : {m : Γ | c.weight m ≠ ⊥}.Finite := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  refine (s.biUnion fun x ↦ (expand R Γ M (c.coact x)).support).finite_toSet.subset fun m hm ↦ ?_
  by_contra hns
  refine hm (eq_bot_iff.mpr fun y hy ↦ ?_)
  have hker : (⊤ : Submodule R M) ≤ LinearMap.ker (c.component m) := by
    rw [← hs, Submodule.span_le]
    intro x hx
    refine c.component_eq_zero_of_notMem fun hmx ↦ hns ?_
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨x, hx, hmx⟩)
  have h1 : c.component m y = 0 := hker Submodule.mem_top
  rw [(c.isProj_component m).map_id y hy] at h1
  exact (Submodule.mem_bot R).mpr h1

end Comodule
