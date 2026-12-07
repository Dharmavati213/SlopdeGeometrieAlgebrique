/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.RootsOfUnity.Basic
import SGA.Foundations.GroupScheme.Diagonalizable
import StacksFrontier.AlgebraicGeometry.GroupScheme.Examples.Multiplicative

/-!
# The multiplicative group and the groups of roots of unity are diagonalizable

* `diagonalizableGroupIntIso`: `D_S(ℤ)` is the multiplicative group `𝔾_{m,S}` of the Stacks
  Project (`multiplicativeGroupBaseChange S`), as a group scheme.
* `diagonalizableGroupZModPoints`: the group of `T`-points of `D_S(ℤ/n)` is the group of `n`-th
  roots of unity in `Γ(T, 𝒪_T)`.

The groups `ℤ` and `ℤ/n` are lifted to the universe of `S` and written multiplicatively.

## References

* SGA 3, Exposé I, 4.4.4.
-/

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj

namespace AlgebraicGeometry

/-- Homomorphisms from the infinite cyclic group to a commutative group `H` are the elements of
`H`. -/
noncomputable def mulEquivOfIntHom (H : Type u) [CommGroup H] :
    (Multiplicative (ULift.{u} ℤ) →* H) ≃* H where
  __ := unitsHomEquiv H
  map_mul' _ _ := rfl

/-- The functor of characters of `ℤ` is the functor of invertible global functions. -/
noncomputable def characterFunctorIntIso (S : Scheme.{u}) :
    characterFunctor S (Multiplicative (ULift.{u} ℤ)) ≅ globalUnits S :=
  NatIso.ofComponents (fun T ↦ (mulEquivOfIntHom Γ(T.unop.left, ⊤)ˣ).toGrpIso) fun _ ↦ rfl

/-- `D_S(ℤ)` is the multiplicative group over `S` (SGA 3 I 4.4.4). -/
noncomputable def diagonalizableGroupIntIso (S : Scheme.{u}) :
    Grp.mk (diagonalizableGroup S (Multiplicative (ULift.{u} ℤ))) ≅
      Grp.mk (Scheme.asOver (multiplicativeGroupBaseChange S) S) :=
  yonedaGrpFullyFaithful.preimageIso (yonedaGrpDiagonalizableGroupIso S _ ≪≫
    characterFunctorIntIso S ≪≫ (baseChangePointsIsoGlobalUnits S).symm)

section ZMod

variable (n : ℕ) (H : Type u) [CommGroup H]

/-- The generator of `ℤ/n`, lifted and written multiplicatively. -/
def zmodGenerator : Multiplicative (ULift.{u} (ZMod n)) := .ofAdd ⟨1⟩

/-- A homomorphism from `ℤ/n` is sent to the image of the generator, which is killed by `n`. -/
def zmodHomToKer :
    (Multiplicative (ULift.{u} (ZMod n)) →* H) →* (powMonoidHom n : H →* H).ker where
  toFun χ := ⟨χ (zmodGenerator n), by
    rw [MonoidHom.mem_ker, powMonoidHom_apply, ← map_pow, ← map_one χ]
    congr 1
    refine Multiplicative.toAdd.injective (ULift.down_injective ?_)
    simp [zmodGenerator]⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Homomorphisms from `ℤ/n` to a commutative group are the elements killed by `n`. -/
noncomputable def zmodHomMulEquiv :
    (Multiplicative (ULift.{u} (ZMod n)) →* H) ≃* (powMonoidHom n : H →* H).ker :=
  MulEquiv.ofBijective (zmodHomToKer n H)
    (by
      constructor
      · intro χ ψ h
        have h' : χ (zmodGenerator n) = ψ (zmodGenerator n) := congrArg Subtype.val h
        refine MonoidHom.ext fun x ↦ ?_
        obtain ⟨k, hk⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x).down
        have : x = zmodGenerator n ^ k := by
          refine Multiplicative.toAdd.injective (ULift.down_injective ?_)
          simp [zmodGenerator, ← hk]
        rw [this, map_zpow, map_zpow, h']
      · rintro ⟨x, hx⟩
        let f : ZMod n →+ Additive H := ZMod.lift n ⟨zmultiplesHom _ (Additive.ofMul x), by
          simpa [← ofMul_pow] using hx⟩
        let g : ULift.{u} (ZMod n) →+ Additive H := f.comp AddEquiv.ulift.toAddMonoidHom
        refine ⟨AddMonoidHom.toMultiplicativeLeft g, Subtype.ext ?_⟩
        change (f 1).toMul = x
        have := ZMod.lift_coe n ⟨zmultiplesHom _ (Additive.ofMul x), by
          simpa [← ofMul_pow] using hx⟩ 1
        simpa [f] using congrArg Additive.toMul this)

end ZMod

/-- The `T`-points of `D_S(ℤ/n)` are the `n`-th roots of unity in `Γ(T, 𝒪_T)` (SGA 3 I 4.4.4). -/
noncomputable def diagonalizableGroupZModPoints (S : Scheme.{u}) (n : ℕ) (T : Over S) :
    (T ⟶ diagonalizableGroup S (Multiplicative (ULift.{u} (ZMod n)))) ≃*
      (powMonoidHom n : Γ(T.left, ⊤)ˣ →* Γ(T.left, ⊤)ˣ).ker :=
  (diagonalizableGroupPoints T).trans (zmodHomMulEquiv n _)

end AlgebraicGeometry
