/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Projective.Dehomogenization
import SGA.Foundations.Cohomology.ProjectiveSpace
import StacksFrontier.RingTheory.MvPolynomial.RegularRing
import StacksFrontier.RingTheory.PseudoCoherentMap.PolynomialLocalizationFibre

/-!
# Global dimension of the rings of the standard affine opens of projective space

Let `k` be a field and `σ` a finite type with `r + 1` elements. For a non-empty `I ⊆ σ`, the ring
`Γ(D₊(x_I), 𝒪) = k[xᵢ]_{(x_I)}` of the standard affine open `D₊(x_I)`, `x_I = ∏_{i ∈ I} xᵢ`, of
`ℙʳ_k = Proj k[xᵢ : i ∈ σ]` has global dimension at most `r`
(`projectiveSpace.ringGlobalDimension_away_prodX_le`): for `i ∈ I`, `k[xᵢ]_{(xᵢ)}` is the
polynomial ring in the `r` variables `xⱼ / xᵢ` (`IndexedProjectiveSpace.awayEquiv`, EGA II 2.3.1),
of global dimension `r` by Hilbert's syzygy theorem ([Stacks, Tag 00OQ],
`MvPolynomial.isRegularRing_and_iSup_projectiveDimension_eq_and_isRegularLocalRing_localization`),
and `k[xᵢ]_{(x_I)}` is a localization of it (`HomogeneousLocalization.Away.isLocalization_mul`),
which does not raise the global dimension ([Stacks, Tag 00O8],
`RingHom.ringGlobalDimension_le_of_isLocalization`).

So every module over `k[xᵢ]_{(x_I)}` has projective dimension at most `r`
(`projectiveSpace.hasProjectiveDimensionLE_away_prodX`): this is the algebraic input of Serre's
proof of Theorem B for the analytifications of coherent sheaves on the charts of `ℙʳ_ℂ` (SGA 1
XII.4.3).
-/

universe u

open CategoryTheory MvPolynomial HomogeneousLocalization

namespace AlgebraicGeometry.projectiveSpace

attribute [local instance] MvPolynomial.gradedAlgebra

variable {σ : Type u} [Finite σ] (k : Type u) [Field k]

/-- The ring `k[xⱼ]_{(xᵢ)}` of the standard affine open `D₊(xᵢ)` of `ℙʳ_k`, `r + 1 = #σ`, has
global dimension at most `r`: it is a polynomial ring in `r` variables. -/
theorem ringGlobalDimension_away_X_le (i : σ) :
    ringGlobalDimension (Away (homogeneousSubmodule σ k) (X i)) ≤ (Nat.card σ - 1 : ℕ) := by
  have := Fintype.ofFinite σ
  classical
  refine RingHom.ringGlobalDimension_le_of_ringEquiv
    (IndexedProjectiveSpace.awayEquiv (R := k) i rfl) _ ?_
  have h :=
    (isRegularRing_and_iSup_projectiveDimension_eq_and_isRegularLocalRing_localization.{u, u, u}
      k {j // j ≠ i}).2.1
  refine le_of_eq (h.trans ?_)
  congr 1
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]

/-- The ring `k[xⱼ]_{(x_I)}` of the standard affine open `D₊(x_I)` of `ℙʳ_k`, `r + 1 = #σ`,
`I` non-empty, has global dimension at most `r`. -/
theorem ringGlobalDimension_away_prodX_le (I : Finset σ) (hI : I.Nonempty) :
    ringGlobalDimension (Away (homogeneousSubmodule σ k) (prodX σ k I)) ≤ (Nat.card σ - 1 : ℕ) := by
  classical
  obtain ⟨i, hi⟩ := hI
  have hx : prodX σ k I = X i * prodX σ k (I.erase i) := (Finset.mul_prod_erase I X hi).symm
  let := (awayMap (homogeneousSubmodule σ k) (prodX_mem (σ := σ) (A := k) (I.erase i)) hx).toAlgebra
  have hX : (X i : MvPolynomial σ k) ∈ homogeneousSubmodule σ k 1 :=
    isHomogeneous_X k i
  have := Away.isLocalization_mul hX (prodX_mem (σ := σ) (A := k) (I.erase i)) hx one_ne_zero
  exact RingHom.ringGlobalDimension_le_of_isLocalization
    (Submonoid.powers (Away.isLocalizationElem hX (prodX_mem (σ := σ) (A := k) (I.erase i)))) _ _
    (ringGlobalDimension_away_X_le k i)

/-- Every module over the ring `k[xⱼ]_{(x_I)}` of a standard affine open `D₊(x_I)` of `ℙʳ_k`,
`I` non-empty, has projective dimension at most `r`. -/
theorem hasProjectiveDimensionLE_away_prodX (I : Finset σ) (hI : I.Nonempty)
    (M : ModuleCat.{u} (Away (homogeneousSubmodule σ k) (prodX σ k I))) :
    HasProjectiveDimensionLE M (Nat.card σ - 1) :=
  (projectiveDimension_le_iff M _).mp
    ((le_iSup (fun N : ModuleCat.{u} _ ↦ projectiveDimension N) M).trans
      (ringGlobalDimension_away_prodX_le k I hI))

end AlgebraicGeometry.projectiveSpace
