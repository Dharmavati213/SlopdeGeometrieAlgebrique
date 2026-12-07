/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.CohomologicalDimension
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.AffineCurveTorsionBound
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.FieldExtension
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.FieldExtensionTorsionBound

/-!
# SGA 4, Exposé X, 2.1: cohomological dimension of a field extension

Let `k'/k` be a field extension and `ℓ` a prime with `ℓ ≠ char k`. Then
`cd_ℓ k' ≤ cd_ℓ k + tr.deg(k'/k)`: `etaleCohomologicalDimensionAt_le_add_trdeg`.

Differences from SGA: SGA takes `k'/k` of finite type; here it is any extension. SGA also allows
`ℓ = char k`, and says when the inequality is strict; both are missing.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace SGA.SGA4.ExposeX

/-- A finitely generated `K`-subalgebra of a field `L`, of transcendence degree at most one over
`K`, has dimension at most one. -/
theorem topologicalKrullDim_spec_adjoin_le_one {K L : Type u} [Field K] [Field L] [Algebra K L]
    (h : Algebra.trdeg K L ≤ 1) (s : Finset L) :
    topologicalKrullDim (Spec (.of (Algebra.adjoin K (s : Set L)))) ≤ 1 := by
  refine (Scheme.topologicalKrullDim_spec_adjoin_le_trdeg K L s).trans ?_
  have : Cardinal.toENat (Algebra.trdeg K L) ≤ 1 := by
    simpa using Cardinal.toENat.monotone' h
  exact_mod_cast this

/-- X.2.1, the upper bound, for `ℓ ≠ char k`: `cd_ℓ k' ≤ cd_ℓ k + tr.deg(k'/k)`. The extension
`k'/k` need not be of finite type (then the transcendence degree may be infinite, and the bound says
nothing). `cd_ℓ` is computed with sheaves killed by a power of `ℓ`. -/
theorem etaleCohomologicalDimensionAt_le_add_trdeg (k k' : Type u) [Field k] [Field k']
    [Algebra k k'] (ℓ : ℕ) (hℓ : (ℓ : k) ≠ 0) :
    Scheme.etaleCohomologicalDimensionAt ℓ (Spec (.of k')) ≤
      Scheme.etaleCohomologicalDimensionAt ℓ (Spec (.of k)) +
        Cardinal.toENat (Algebra.trdeg k k') := by
  refine (Scheme.etaleCohomologicalDimensionAt_le_iff _).2 fun m => ?_
  have hm : IsUnit ((ℓ ^ m : ℕ) : k) := by
    rw [Nat.cast_pow]
    exact (isUnit_iff_ne_zero.2 hℓ).pow m
  have hstep : ∀ (K L : Type u) [Field K] [Field L] [Algebra K L], IsUnit ((ℓ ^ m : ℕ) : K) →
      Algebra.trdeg K L ≤ 1 → ∀ c : WithBot ℕ∞,
        Scheme.IsTorsionVanishingBound (Spec (.of K)) (ℓ ^ m) c →
          Scheme.IsTorsionVanishingBound (Spec (.of L)) (ℓ ^ m) (1 + c) := by
    intro K L _ _ _ hn hKL c hK
    have hpos : 0 < ℓ ^ m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hn
    refine Scheme.isTorsionVanishingBound_spec_of_forall_adjoin K L fun s => ?_
    have : Algebra.FiniteType K (Algebra.adjoin K (s : Set L)) :=
      (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_adjoin_finset s)
    have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
        (algebraMap K (Algebra.adjoin K (s : Set L))))) := by
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
      exact RingHom.finiteType_algebraMap.mpr inferInstance
    exact Scheme.isTorsionVanishingBound_one_add_of_topologicalKrullDim_le_one
      (Spec.map (CommRingCat.ofHom (algebraMap K (Algebra.adjoin K (s : Set L)))))
      (topologicalKrullDim_spec_adjoin_le_one hKL s) hpos hK
  have h := Scheme.isTorsionVanishingBound_add_trdeg_of_le_one_add hstep k k' hm _
    (Scheme.isTorsionVanishingBound_etaleCohomologicalDimensionAt m)
  exact_mod_cast h

end SGA.SGA4.ExposeX
