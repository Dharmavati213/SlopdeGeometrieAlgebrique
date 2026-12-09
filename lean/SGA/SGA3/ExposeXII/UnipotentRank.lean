/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXII.NilpotentRank

/-!
# SGA 3, Exposé XII, 1.0, 1.5, 1.7 a): the unipotent rank

Let `G` be a smooth affine group over `S`.

* `unipotentRank G s`: 1.0, 1.5, the unipotent rank `ρ_u = ρ_n - ρ_r` of the geometric fibre at
  `s`.
* `upperSemicontinuous_unipotentRank`: 1.7 a), last part: `ρ_u` is upper semicontinuous, since
  `ρ_n` is upper and `ρ_r` lower semicontinuous. This needs no Borel theorem.
* `unipotentRank_eq_zero_iff`: with Borel's theorem, `ρ_u(s) = 0` iff `ρ_r(s) = ρ_n(s)` (1.9).

Not here: the semisimple rank (the reductive rank of `G / rad(G)`) and the infinitesimal rank (the
nilpotent rank of the Lie algebra) of 1.1.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace SGA.SGA3.ExposeXII

variable {S : Scheme.{u}} (G : Grp (Over S)) [IsAffineHom G.X.hom] [Smooth G.X.hom]

/-- XII 1.0, 1.5: the unipotent rank `ρ_u = ρ_n - ρ_r` of the geometric fibre of `G` at `s`, the
difference of the nilpotent rank and the reductive rank (the dimension of `C / T` for a Cartan
subgroup `C` with maximal torus `T`). -/
noncomputable def unipotentRank (s : S) : ℕ := nilpotentRank G s - reductiveRank G s

/-- **XII 1.7 a)**, last part: the unipotent rank is an upper semicontinuous function on `S`. -/
theorem upperSemicontinuous_unipotentRank : UpperSemicontinuous (unipotentRank G) := by
  intro s n hn
  have hU : IsOpen ({t : S | reductiveRank G s ≤ reductiveRank G t} ∩
      {t : S | nilpotentRank G t ≤ nilpotentRank G s}) :=
    (isOpen_setOf_le_reductiveRank G _).inter (isOpen_setOf_nilpotentRank_le G _)
  filter_upwards [hU.mem_nhds ⟨show reductiveRank G s ≤ reductiveRank G s from le_rfl,
    show nilpotentRank G s ≤ nilpotentRank G s from le_rfl⟩] with t ⟨h1, h2⟩
  have h1 : reductiveRank G s ≤ reductiveRank G t := h1
  have h2 : nilpotentRank G t ≤ nilpotentRank G s := h2
  have : unipotentRank G s < n := hn
  unfold unipotentRank at this ⊢
  omega

/-- XII 1.7 a): the points where the unipotent rank is `≤ n` form an open set. -/
theorem isOpen_setOf_unipotentRank_le (n : ℕ) : IsOpen {s : S | unipotentRank G s ≤ n} := by
  have := (upperSemicontinuous_iff_isOpen_preimage.mp (upperSemicontinuous_unipotentRank G)) (n + 1)
  convert this using 1
  ext s
  simp [Nat.lt_succ_iff]

/-- With Borel's theorem: the unipotent rank vanishes iff the reductive and nilpotent ranks agree
(the Cartan subgroups of the geometric fibre are tori). -/
theorem unipotentRank_eq_zero_iff (hB : MaximalToriConjugateStatement.{u}) (s : S) :
    unipotentRank G s = 0 ↔ reductiveRank G s = nilpotentRank G s := by
  have := reductiveRank_le_nilpotentRank (G := G) hB s
  unfold unipotentRank
  omega

end SGA.SGA3.ExposeXII
