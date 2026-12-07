/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.RingTheory.DiscreteValuationRing.EqualCharacteristicStructure

/-!
# SGA 1, X.2.14: complete discrete valuation rings of equal characteristic

Remark X.2.14 (added in the 2003 edition) considers a complete discrete valuation ring `R` with
algebraically closed residue field `κ` of characteristic `p > 0` and field of fractions `K`, and a
proper smooth curve over `R`. It recalls that when `K` is of characteristic `p`, the ring `R` is
isomorphic to the ring of formal power series `κ⟦T⟧`, and then quotes a theorem of Tamagawa on the
specialization homomorphism of the solvable quotients of the fundamental groups.

Only the sentence on the structure of `R` is recorded here; it is the structure theorem of
I. S. Cohen in equal characteristic, proved in the Stacks Project in Lean
(`Stacks.EppTheorem.exists_powerSeriesRingEquiv_of_ringChar`). Tamagawa's theorem is not formalized.
-/

namespace SGA.SGA1.ExposeX

open IsLocalRing

/-- X.2.14 (remark), the sentence "suppose `K` of characteristic `p`, so that `R` is isomorphic to
the ring of formal power series `κ⟦T⟧`": a complete discrete valuation ring `R` of characteristic
`p > 0` is isomorphic to the ring of formal power series over its residue field. (`R` and its
field of fractions `K` have the same characteristic; the residue field need not be algebraically
closed.) The theorem of Tamagawa quoted in the remark is not formalized. -/
theorem nonempty_ringEquiv_powerSeries_of_charP (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R] (p : ℕ) [hp : Fact p.Prime]
    [CharP R p] : Nonempty (R ≃+* PowerSeries (ResidueField R)) :=
  Stacks.EppTheorem.exists_powerSeriesRingEquiv_of_ringChar R hp.out.ne_zero (ringChar.eq R p)

end SGA.SGA1.ExposeX
