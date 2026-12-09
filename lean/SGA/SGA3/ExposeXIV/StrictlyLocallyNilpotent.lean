/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.LinearAlgebra.TensorProduct.Tower
import SGA.SGA3.ExposeXIV.StrictlyNilpotent


/-!
# SGA 3, Exposé XIV, 2.2 and 2.3 for locally free Lie algebras

`StrictlyNilpotent` treats Lie algebras that are free modules. Here `L` is a Lie algebra over a
ring `A` which is a finite projective module, the affine case of SGA's locally free Lie algebras.
Its localizations `L_p` at the primes of `A` are free (`free_localization`).

* `IsStrictlyLocallyNilpotent`: **2.2**, every `L_p` is strictly nilpotent (its Killing polynomial
  is `t ^ r`).
* `IsStrictlyLocallyNilpotent.isNilpotent_fibre`: **2.3**, the fibres `κ(p) ⊗ L` of a strictly
  locally nilpotent Lie algebra are nilpotent.
* `isStrictlyLocallyNilpotent_of_fibres`: **2.3**, the converse when `A` is reduced.

The fibres of `L_p` are fibres of `L` (`isNilpotent_fibre_localization_iff`): Lie isomorphisms
`B ⊗_{A'} (A' ⊗_A L) ≅ B ⊗_A L` (`cancelBaseChangeLieEquiv`) and `K ⊗_A L ≅ K' ⊗_A L` for
`K ≅ K'` (`baseChangeLieEquivOfAlgEquiv`), and `κ(q ∩ A) ≅ κ(q)` for a prime `q` of `A_p`.

SGA's definition asks for `t ^ r` on the open subsets where `L` has constant rank `r`; the
condition at the primes used here is equivalent to it (not proved here).
-/

open TensorProduct

namespace SGA.SGA3.ExposeXIV

variable (A A' B L : Type*) [CommRing A] [CommRing A'] [CommRing B] [Algebra A A'] [Algebra A' B]
  [Algebra A B] [IsScalarTower A A' B] [LieRing L] [LieAlgebra A L]

/-- `B ⊗_{A'} (A' ⊗_A L) ≅ B ⊗_A L` as Lie algebras over `B`. -/
noncomputable def cancelBaseChangeLieEquiv :
    B ⊗[A'] (A' ⊗[A] L) ≃ₗ⁅B⁆ B ⊗[A] L :=
  { AlgebraTensorModule.cancelBaseChange A A' B B L with
    map_lie' := by
      intro x y
      let e := AlgebraTensorModule.cancelBaseChange A A' B B L
      change e ⁅x, y⁆ = ⁅e x, e y⁆
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x x' hx hx' => rw [add_lie, map_add, hx, hx', map_add, add_lie]
      | tmul b z =>
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add y y' hy hy' => rw [lie_add, map_add, hy, hy', map_add, lie_add]
        | tmul b' z' =>
          induction z using TensorProduct.induction_on with
          | zero => simp
          | add z₁ z₂ h₁ h₂ => rw [tmul_add, add_lie, map_add, h₁, h₂, map_add, add_lie]
          | tmul a l =>
            induction z' using TensorProduct.induction_on with
            | zero => simp
            | add z₁ z₂ h₁ h₂ => rw [tmul_add, lie_add, map_add, h₁, h₂, map_add, lie_add]
            | tmul a' l' =>
              simp only [e, LieAlgebra.ExtendScalars.bracket_tmul,
                AlgebraTensorModule.cancelBaseChange_tmul]
              rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul]
              congr 1
              ring }

variable {A L} in
/-- Base change of a Lie algebra along an isomorphism of `A`-algebras. -/
noncomputable def baseChangeLieEquivOfAlgEquiv {K K' : Type*} [CommRing K] [CommRing K']
    [Algebra A K] [Algebra A K'] (e : K ≃ₐ[A] K') : K ⊗[A] L ≃ₗ⁅A⁆ K' ⊗[A] L :=
  { TensorProduct.congr e.toLinearEquiv (LinearEquiv.refl A L) with
    map_lie' := by
      intro x y
      let f := TensorProduct.congr e.toLinearEquiv (LinearEquiv.refl A L)
      change f ⁅x, y⁆ = ⁅f x, f y⁆
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x x' hx hx' => rw [add_lie, map_add, hx, hx', map_add, add_lie]
      | tmul k l =>
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add y y' hy hy' => rw [lie_add, map_add, hy, hy', map_add, lie_add]
        | tmul k' l' =>
          simp only [f, LieAlgebra.ExtendScalars.bracket_tmul, TensorProduct.congr_tmul,
            AlgEquiv.toLinearEquiv_apply, LinearEquiv.refl_apply, map_mul] }

section Local

variable {A L} [Module.Finite A L] [Module.Projective A L]

/-- The localization of a finite projective module at a prime is free. -/
instance free_localization (p : Ideal A) [p.IsPrime] :
    Module.Free (Localization.AtPrime p) (Localization.AtPrime p ⊗[A] L) :=
  Module.free_of_flat_of_isLocalRing

variable (A L) in
/-- XIV 2.2, for a finite projective (locally free) Lie algebra over a ring `A`: it is strictly
locally nilpotent if its localization at every prime, a free Lie algebra, is strictly nilpotent.
(SGA asks this on the open sets where the rank is constant; the condition at the primes is
equivalent, and is the one used here.) -/
def IsStrictlyLocallyNilpotent : Prop :=
  ∀ (p : Ideal A) [p.IsPrime],
    letI := Classical.decEq (Module.Free.ChooseBasisIndex (Localization.AtPrime p)
      (Localization.AtPrime p ⊗[A] L))
    IsStrictlyNilpotent (Module.Free.chooseBasis (Localization.AtPrime p)
      (Localization.AtPrime p ⊗[A] L))

omit [Module.Finite A L] [Module.Projective A L] in
variable (L) in
/-- The fibres of the localization `L_p` are fibres of `L`: if `P = q ∩ A`, the fibre of `L_p` at
`q` is nilpotent iff the fibre of `L` at `P` is. -/
lemma isNilpotent_fibre_localization_iff (p : Ideal A) [p.IsPrime]
    (q : Ideal (Localization.AtPrime p)) [q.IsPrime] (P : Ideal A) [P.IsPrime]
    (hP : P = q.comap (algebraMap A (Localization.AtPrime p))) :
    LieRing.IsNilpotent (q.ResidueField ⊗[Localization.AtPrime p] (Localization.AtPrime p ⊗[A] L)) ↔
      LieRing.IsNilpotent (P.ResidueField ⊗[A] L) := by
  let A' := Localization.AtPrime p
  let e1 := cancelBaseChangeLieEquiv A A' q.ResidueField L
  let e2 : P.ResidueField ≃ₐ[A] q.ResidueField := AlgEquiv.ofBijective
    (Ideal.ResidueField.mapₐ P q (Algebra.ofId A A') hP)
    (RingHom.SurjectiveOnStalks.residueFieldMap_bijective
      (RingHom.surjectiveOnStalks_of_isLocalization p.primeCompl A') P q hP)
  let e3 := baseChangeLieEquivOfAlgEquiv (L := L) e2
  rw [LieEquiv.nilpotent_iff_equiv_nilpotent e1, ← LieEquiv.nilpotent_iff_equiv_nilpotent e3]

/-- XIV 2.3, first half: the fibres of a strictly locally nilpotent Lie algebra are nilpotent. -/
theorem IsStrictlyLocallyNilpotent.isNilpotent_fibre (h : IsStrictlyLocallyNilpotent A L)
    (P : Ideal A) [P.IsPrime] : LieRing.IsNilpotent (P.ResidueField ⊗[A] L) := by
  let q := IsLocalRing.maximalIdeal (Localization.AtPrime P)
  have hq := (h P).isNilpotent_fibre q
  exact (isNilpotent_fibre_localization_iff L P q P
    (IsLocalization.AtPrime.under_maximalIdeal _ P).symm).1 hq

/-- XIV 2.3, second half: over a reduced ring, a finite projective Lie algebra with nilpotent
fibres is strictly locally nilpotent. -/
theorem isStrictlyLocallyNilpotent_of_fibres [IsReduced A]
    (h : ∀ (P : Ideal A) [P.IsPrime], LieRing.IsNilpotent (P.ResidueField ⊗[A] L)) :
    IsStrictlyLocallyNilpotent A L := by
  intro p _
  refine isStrictlyNilpotent_of_fibres _ fun q _ ↦ ?_
  have : (q.comap (algebraMap A (Localization.AtPrime p))).IsPrime := Ideal.comap_isPrime _ _
  exact (isNilpotent_fibre_localization_iff L p q _ rfl).2 (h _)

end Local

end SGA.SGA3.ExposeXIV
