/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Derivation.Lie
import SGA.Foundations.LieAlgebra.Jacobson

/-!
# Lie `p`-algebras

Let `R` be a commutative ring of characteristic `p`, and `L` a Lie algebra over `R`.

* `LieAlgebra.PStructure R p L`: a symbolic `p`-th power on `L`. With it, `L` is a Lie `p`-algebra (also
  called a restricted Lie algebra).
* `LieAlgebra.PStructure.ofAssociative`: `x ↦ x^p` on an associative algebra.
* `LieAlgebra.PStructure.ofInjective`: the induced structure on a Lie algebra with an injective homomorphism
  into a Lie `p`-algebra, whose image is stable under the `p`-th power.
* `LieAlgebra.PStructure.derivation`: `D ↦ D^p` on the derivations of a commutative algebra.
* `LieAlgebra.PStructure.ofLieSubalgebra`: Lie subalgebras which are stable under the `p`-th power.

## References

* SGA 3, Exposé VII_A, 5.2.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra

variable (R : Type*) [CommRing R] (p : ℕ) [CharP R p]

/-- VII_A 5.2: a symbolic `p`-th power on a Lie algebra `L` over a ring `R` of characteristic `p`. With it,
`L` is a Lie `p`-algebra. -/
structure PStructure (L : Type*) [LieRing L] [LieAlgebra R L] where
  /-- The symbolic `p`-th power. -/
  pow : L → L
  /-- `(c x)^(p) = c^p x^(p)`. -/
  pow_smul (c : R) (x : L) : pow (c • x) = c ^ p • pow x
  /-- `ad x^(p) = (ad x)^p`. -/
  ad_pow (x : L) : ad R L (pow x) = (ad R L x) ^ p
  /-- `(x + y)^(p) = x^(p) + y^(p) - Σ_{0 < r < p} (1/r) Σ_t [t(1), [… [t(p-1), y] … ]]`. -/
  pow_add (x y : L) : pow (x + y) = pow x + pow y - jacobsonSum R p x y

namespace PStructure

/-- VII_A 5.2: an associative algebra is a Lie `p`-algebra, with `x^(p) = x^p`. -/
def ofAssociative [Fact p.Prime] (A : Type*) [Ring A] [Algebra R A] : PStructure R p A where
  pow x := x ^ p
  pow_smul c x := smul_pow c x p
  ad_pow := ad_pow_char
  pow_add := add_pow_char R

variable {R p} {L L' : Type*} [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']

/-- A homomorphism commutes with the sum in the second Jacobson formula. -/
lemma map_jacobsonSum (f : L →ₗ⁅R⁆ L') (x y : L) :
    f (jacobsonSum R p x y) = jacobsonSum R p (f x) (f y) := by
  rw [jacobsonSum, jacobsonSum, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_smul]
  congr 1
  exact map_nestedBracket (f : L →+ L') (fun a b ↦ f.map_lie a b) x y _ _

/-- Let `f : L → L'` be an injective homomorphism of Lie algebras, with a symbolic `p`-th power on `L'` for
which the image of `L` is stable. Then `L` has a symbolic `p`-th power. -/
def ofInjective (P : PStructure R p L') (f : L →ₗ⁅R⁆ L') (hf : Function.Injective f) (q : L → L)
    (hq : ∀ x, f (q x) = P.pow (f x)) : PStructure R p L where
  pow := q
  pow_smul c x := hf (by rw [hq, map_smul, P.pow_smul, map_smul, hq])
  ad_pow x := by
    have key : ∀ (n : ℕ) (y : L), f (((ad R L x) ^ n) y) = ((ad R L' (f x)) ^ n) (f y) := by
      intro n
      induction n with
      | zero => exact fun y ↦ rfl
      | succ n ih =>
        intro y
        rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply, ad_apply, ad_apply,
          f.map_lie]
    ext y
    refine hf ?_
    rw [key, ← P.ad_pow, ad_apply, ad_apply, f.map_lie, hq]
  pow_add x y := hf (by rw [hq, map_add, P.pow_add, map_sub, map_add, hq, hq, map_jacobsonSum])

/-- A Lie subalgebra of a Lie `p`-algebra which is stable under the symbolic `p`-th power is a Lie
`p`-algebra. -/
def ofLieSubalgebra (P : PStructure R p L) (K : LieSubalgebra R L) (hK : ∀ x ∈ K, P.pow x ∈ K) :
    PStructure R p K :=
  ofInjective P K.incl Subtype.val_injective (fun x ↦ ⟨P.pow x.1, hK x.1 x.2⟩) fun _ ↦ rfl

/-- VII_A 5.2.1: a homomorphism of Lie `p`-algebras. -/
def IsHom (P : PStructure R p L) (P' : PStructure R p L') (f : L →ₗ⁅R⁆ L') : Prop :=
  ∀ x, f (P.pow x) = P'.pow (f x)

section Derivation

variable {B : Type*} [CommRing B] [Algebra R B]

/-- Iterated brackets of a derivation and a multiplication operator. -/
lemma ad_pow_mulLeft (D : Derivation R B B) (n : ℕ) (a : B) :
    ((ad R (Module.End R B) (D : B →ₗ[R] B)) ^ n) (LinearMap.mulLeft R a) =
      LinearMap.mulLeft R (((D : B →ₗ[R] B) ^ n) a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply, ad_apply, Ring.lie_def]
    ext b
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.mulLeft_apply,
      Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul]
    ring

/-- VII_A 5.2: in characteristic `p`, the `p`-th power of a derivation is a derivation. -/
def derivationPow [Fact p.Prime] (D : Derivation R B B) : Derivation R B B :=
  Derivation.mk' ((D : B →ₗ[R] B) ^ p) fun a b ↦ by
    have h1 := ad_pow_mulLeft D p a
    rw [← ad_pow_char] at h1
    have h2 := congrArg (fun φ : Module.End R B ↦ φ b) h1
    simp only [ad_apply, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply,
      LinearMap.mulLeft_apply] at h2
    rw [sub_eq_iff_eq_add] at h2
    rw [h2, smul_eq_mul, smul_eq_mul]
    ring

lemma derivationPow_coe [Fact p.Prime] (D : Derivation R B B) :
    ((derivationPow (p := p) D : Derivation R B B) : B →ₗ[R] B) = (D : B →ₗ[R] B) ^ p := rfl

/-- The inclusion of the derivations in the endomorphisms, as a homomorphism of Lie algebras. -/
def derivationToEnd : Derivation R B B →ₗ⁅R⁆ Module.End R B where
  toFun D := (D : B →ₗ[R] B)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {D E} := by
    ext b
    simp [Ring.lie_def]

variable (R p B) in
/-- VII_A 5.2: the derivations of a commutative `R`-algebra form a Lie `p`-algebra, with `D^(p) = D^p`. -/
def derivation [Fact p.Prime] : PStructure R p (Derivation R B B) :=
  ofInjective (ofAssociative R p (Module.End R B)) derivationToEnd
    (fun _ _ h ↦ Derivation.ext fun b ↦ congrArg (fun φ : Module.End R B ↦ φ b) h)
    (derivationPow (p := p)) fun _ ↦ rfl

end Derivation

end PStructure

end LieAlgebra
