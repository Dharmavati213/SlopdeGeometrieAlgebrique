/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeV.SourceHomComplex

/-!
# SGA 2, V.1.2: cycles and boundaries of the complex of homomorphisms

Let `F` and `G` be two complexes, and give `Hom^•(F, G)` the differential of SGA, `sourceHomδ`.

* `sourceHomδ_eq_zero_iff_comm`: a homomorphism of degree `n` is a cycle if and only if it commutes
  with the differentials up to the sign `(-1)ⁿ`.
* `exists_sourceHomδ_eq_iff_homotopy`: a cycle of degree `n` is a boundary if and only if it is
  homotopic to zero, as a map of complexes `F → G[n]`.
-/

noncomputable section
universe v u
open CategoryTheory Limits Preadditive CochainComplex
open CochainComplex.HomComplex

set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA2.ExposeV

variable {C : Type u} [Category.{v} C] [Preadditive C] {F G : CochainComplex C ℤ}

/-- V.1.2, the cycles: a homomorphism `z` of degree `n` is a cycle if and only if
`d ∘ z = (-1)ⁿ z ∘ d` (in Lean's order of composition: `z ≫ d = (-1)ⁿ d ≫ z`). So the cycles of even
degree commute with the differentials, and those of odd degree anticommute. -/
theorem sourceHomδ_eq_zero_iff_comm {n : ℤ} (z : Cochain F G n) :
    sourceHomδ n (n + 1) z = 0 ↔
      ∀ (p q : ℤ) (hpq : p + n = q),
        z.v p q hpq ≫ G.d q (q + 1) =
          n.negOnePow • (F.d p (p + 1) ≫ z.v (p + 1) (q + 1) (by omega)) := by
  have key (p q : ℤ) (hpq : p + n = q) :
      (sourceHomδ n (n + 1) z).v p (q + 1) (by omega) = 0 ↔
        z.v p q hpq ≫ G.d q (q + 1) =
          n.negOnePow • (F.d p (p + 1) ≫ z.v (p + 1) (q + 1) (by omega)) := by
    rw [sourceHomδ, Cochain.units_smul_v, smul_eq_zero_iff_eq, δ_v n (n + 1) rfl z p (q + 1)
      (by omega) q (p + 1) (by omega) rfl, Int.negOnePow_succ, Units.neg_smul, ← sub_eq_add_neg,
      sub_eq_zero]
  refine ⟨fun h p q hpq => (key p q hpq).mp (by rw [h]; simp), fun h => ?_⟩
  ext p r hpr
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  rw [(key p q (by omega)).mpr (h p q (by omega))]
  simp

/-- V.1.2, the boundaries: a cycle `z` of degree `n` is a boundary for the differential of SGA if and
only if the map of complexes `F → G[n]` that it defines is homotopic to zero. -/
theorem exists_sourceHomδ_eq_iff_homotopy {n : ℤ} (z : Cocycle F G n) :
    (∃ w : Cochain F G (n - 1), sourceHomδ (n - 1) n w = z.1) ↔
      Nonempty (Homotopy (Cocycle.equivHomShift.symm z) 0) := by
  rw [exists_sourceHomδ_eq_iff, ← HomotopyCategory.quotient_map_eq_zero_iff,
    ← CohomologyClass.toHom_mk, CohomologyClass.toHom_mk_eq_zero_iff,
    mem_coboundaries_iff z (n - 1) (by omega)]

/-- V.1.2 in degree `0`: a map of complexes `f : F → G` is a boundary of `Hom^•(F, G)` if and only if
it is homotopic to zero. -/
theorem exists_sourceHomδ_eq_ofHom_iff (f : F ⟶ G) :
    (∃ w : Cochain F G (-1), sourceHomδ (-1) 0 w = Cochain.ofHom f) ↔ Nonempty (Homotopy f 0) := by
  rw [exists_sourceHomδ_eq_iff]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨(Cochain.equivHomotopy f 0).symm ⟨w, by rw [hw]; simp⟩⟩
  · rintro ⟨h⟩
    exact ⟨Cochain.ofHomotopy h, by simp [δ_ofHomotopy]⟩

end SGA.SGA2.ExposeV
