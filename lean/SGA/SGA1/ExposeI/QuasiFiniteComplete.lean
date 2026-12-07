/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.AdicCompletion.Noetherian
import SGA.Foundations.Formal.AdicRing

/-!
# SGA 1, I.2.2: over a complete local ring, quasi-finite is finite

This file proves I.2.2 for all noetherian local rings `B`, as in SGA. (`finite_of_quasiFinite_of_isAdicComplete` in `QuasiFinite` assumes that `B` is
essentially of finite type over `A`.)
-/

universe u

namespace SGA.SGA1.ExposeI

open IsLocalRing

/-- I.2.2: let `A → B` be a local homomorphism of noetherian local rings, and let `A` be complete. Then `B` is quasi-finite over `A` (that is, `B ⧸ 𝔪_A B` is
finite over `A`) if and only if `B` is finite over `A`. -/
theorem finite_quotient_iff_finite_of_isAdicComplete (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [IsLocalRing A] [IsLocalRing B]
    [IsLocalHom (algebraMap A B)] [IsNoetherianRing B] [IsAdicComplete (maximalIdeal A) A] :
    Module.Finite A (B ⧸ (maximalIdeal A).map (algebraMap A B)) ↔ Module.Finite A B := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  have hne : (maximalIdeal A).map (algebraMap A B) ≠ ⊤ := fun htop ↦ by
    have h1 : (maximalIdeal A).map (algebraMap A B) ≤ maximalIdeal B := by
      refine Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_
      rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
      exact fun h ↦ (mem_nonunits_iff.mp ((mem_maximalIdeal a).mp ha)) (isUnit_of_map_unit (algebraMap A B) a h)
    rw [htop, top_le_iff] at h1
    exact (maximalIdeal.isMaximal B).ne_top h1
  have h1 : IsHausdorff ((maximalIdeal A).map (algebraMap A B)) B := IsHausdorff.of_isLocalRing _ B hne
  have h2 : IsHausdorff (maximalIdeal A) B := IsHausdorff.map_algebraMap_iff.mp h1
  have h3 : Module.Finite A (B ⧸ ((maximalIdeal A) • ⊤ : Submodule A B)) := by
    have h4 : (((maximalIdeal A).map (algebraMap A B)).restrictScalars A : Submodule A B) = (maximalIdeal A) • ⊤ :=
      (Ideal.smul_top_eq_map (R := A) (S := B) (maximalIdeal A)).symm
    rw [← h4]
    exact h
  exact Module.Finite.of_isHausdorff_of_finite_quotient (I := maximalIdeal A)

end SGA.SGA1.ExposeI
