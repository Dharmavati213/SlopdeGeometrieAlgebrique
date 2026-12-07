/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.Depth
import StacksFrontier.RingTheory.Depth.Defs.Defs

/-!
# Comparison of the depth of `Foundations` with the depth of the Stacks Project in Lean

Three notions of depth are in use in this repository:

* `Ideal.depth I M` (`SGA.Foundations.CommAlg.Depth`): the supremum of the lengths of weakly
  regular sequences in `I` (`⊤` whenever arbitrarily long ones exist);
* Stacks' `Module.depth R I M` ([Stacks, Tag 00LI]): `⊤` if `I • M = M`, and otherwise the
  supremum of the lengths of regular sequences in `I` (weakly regular with `M/(rs)M ≠ 0`);
* SGA 2 III's Ext-theoretic `SGA.SGA2.ExposeIII.depth`, equal to `Ideal.depth` for finite modules
  over noetherian rings (`Ideal.depth_eq_sga2Depth`).

This file compares the first two:

* `Ideal.depth_eq_moduleDepth_of_smul_ne_top`: they agree whenever `I • M ≠ M`, with no
  hypothesis on `R` or `M` (a weakly regular sequence in `I` is then regular);
* `IsLocalRing.depth_eq_moduleDepth`: they agree for a finite module over a local ring and an
  ideal `I ⊆ 𝔪` (Nakayama for `M ≠ 0`; both are `⊤` for `M = 0`). This covers the
  depth of the stalks of coherent modules, the case used in SGA 2 VIII–XIV.
-/

universe u v

open IsLocalRing RingTheory.Sequence

namespace Ideal

variable {R : Type u} [CommRing R] (I : Ideal R) (M : Type v) [AddCommGroup M] [Module R M]

/-- The depth by weakly regular sequences agrees with Stacks' `Module.depth` when `I • M ≠ M`. -/
theorem depth_eq_moduleDepth_of_smul_ne_top (h : I • (⊤ : Submodule R M) ≠ ⊤) :
    I.depth M = Module.depth R I M := by
  simp only [Module.depth, h, ↓reduceIte]
  rw [depth]
  refine le_antisymm (iSup_le fun rs => iSup_le fun hmem => iSup_le fun hrs => ?_)
    (iSup₂_le fun rs hrs => ?_)
  · have hreg : IsRegular M rs := by
      refine ⟨hrs, fun htop => h (le_antisymm le_top (htop.le.trans ?_))⟩
      exact Submodule.smul_mono_left (Ideal.span_le.mpr fun r hr => hmem r hr)
    exact le_iSup₂_of_le (f := fun rs (_ : rs ∈ {rs : List R | (∀ r ∈ rs, r ∈ I) ∧
      IsRegular M rs}) => (rs.length : ℕ∞)) rs ⟨hmem, hreg⟩ le_rfl
  · exact length_le_depth hrs.1 hrs.2.toIsWeaklyRegular

end Ideal

namespace IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R]
  (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- Over a local ring, for a finite module `M` and an ideal `I ⊆ 𝔪`, the depth by weakly regular
sequences is Stacks' `Module.depth`. -/
theorem depth_eq_moduleDepth {I : Ideal R} (hI : I ≤ maximalIdeal R) :
    I.depth M = Module.depth R I M := by
  by_cases hM : Subsingleton M
  · rw [Module.depth_eq_top_of_subsingleton, Ideal.depth_eq_top_iff]
    intro n
    refine ⟨List.replicate n 0, by simp, fun r hr => ?_, ?_⟩
    · rw [(List.eq_of_mem_replicate hr)]; exact I.zero_mem
    · exact (isWeaklyRegular_iff_Fin M _).mpr fun i => by
        have : Subsingleton (M ⧸ (Ideal.ofList ((List.replicate n (0 : R)).take i) •
          ⊤ : Submodule R M)) := inferInstance
        exact fun a b _ => Subsingleton.elim a b
  · have : Nontrivial M := not_subsingleton_iff_nontrivial.mp hM
    refine Ideal.depth_eq_moduleDepth_of_smul_ne_top I M fun htop => ?_
    have hle : (maximalIdeal R • ⊤ : Submodule R M) = ⊤ :=
      le_antisymm le_top (htop.symm.le.trans (Submodule.smul_mono_left hI))
    exact top_ne_bot (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) ⊤
      Module.Finite.fg_top hle.ge (maximalIdeal_le_jacobson _))

end IsLocalRing
