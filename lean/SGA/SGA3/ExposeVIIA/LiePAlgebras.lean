/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.LieAffine
import SGA.Foundations.LieAlgebra.Restricted

/-!
# SGA 3, Exposé VII_A, 5.1, 5.2 and 6.1: Lie `p`-algebras, and the Lie algebra of an affine group

* 5.1: the Jacobson formulas (`Foundations/LieAlgebra/Jacobson.lean`).
* 5.2, 5.2.1: Lie `p`-algebras, for associative algebras and for derivations
  (`Foundations/LieAlgebra/Restricted.lean`).
* `rightInvariantPStructure`: the right invariant derivations of a commutative bialgebra over a ring of
  characteristic `p` form a Lie `p`-algebra, with `E^(p) = E^p`.
* `liePStructure`: let `G` be an affine group scheme over a ring `R` of characteristic `p`. Then `Lie(G)` is a
  Lie `p`-algebra. Here `Lie(G)` is the group of sections over the base, `Lie(G)(T)` with `O(T) = R`.
* `pointDerivation_pow`: the symbolic `p`-th power is the `p`-th power for the convolution product. (The
  convolution product is the product of `U(G)` in SGA, 2.1.)

SGA defines the structure for every group scheme, by the sheaf `U(G)` of differential operators at the unit
section (6.1), or by condition (F).
-/

universe s v u w

open CategoryTheory Opposite LieAlgebra TensorProduct Coalgebra WithConv SquareZero AffineLie

attribute [local instance 100] LieRing.ofAssociativeRing

namespace SGA.SGA3.ExposeVIIA

/-- VII_A 5.1 (i): the first Jacobson formula, `ad (x^p) = (ad x)^p`. -/
theorem ad_pow_char {p : ℕ} [Fact p.Prime] {R A : Type*} [CommRing R] [CharP R p] [Ring A] [Algebra R A]
    (x : A) : ad R A (x ^ p) = (ad R A x) ^ p :=
  LieAlgebra.ad_pow_char x

/-- VII_A 5.1 (ii): the second Jacobson formula,
`(x + y)^p = x^p + y^p - Σ_{0 < r < p} (1/r) Σ_t [t(1), [t(2), … [t(p-1), y] … ]]`, where `t` ranges over the
maps from `{1, …, p-1}` to `{x, y}` which take the value `x` exactly `r` times. -/
theorem add_pow_char {p : ℕ} [Fact p.Prime] (R : Type*) {A : Type*} [CommRing R] [CharP R p] [Ring A]
    [Algebra R A] (x y : A) : (x + y) ^ p = x ^ p + y ^ p - jacobsonSum R p x y :=
  LieAlgebra.add_pow_char R x y

/-- VII_A 5.2: an associative algebra is a Lie `p`-algebra. -/
noncomputable def associativePStructure (R : Type*) [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
    (A : Type*) [Ring A] [Algebra R A] : PStructure R p A := .ofAssociative R p A

/-- VII_A 5.2: the derivations of a commutative algebra form a Lie `p`-algebra. -/
noncomputable def derivationPStructure (R : Type*) [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
    (B : Type*) [CommRing B] [Algebra R B] : PStructure R p (Derivation R B B) := .derivation R p B

section Transport

variable {R R' L L' : Type*} [CommRing R] [CommRing R'] {p : ℕ} [CharP R p] [CharP R' p] [LieRing L]
  [LieAlgebra R' L] [LieRing L'] [LieAlgebra R L'] (e : R ≃+* R') (φ : L ≃+ L')
  (hsmul : ∀ (r : R) (x : L), φ (e r • x) = r • φ x) (hlie : ∀ x y, φ ⁅x, y⁆ = ⁅φ x, φ y⁆)

omit [LieRing L] [LieAlgebra R' L] [LieRing L'] [LieAlgebra R L'] in
lemma charInv_map (r : ℕ) : charInv R' p r = e (charInv R p r) := by
  have : (e : R →+* R').comp (ZMod.castHom (dvd_refl p) R) = ZMod.castHom (dvd_refl p) R' :=
    RingHom.ext_zmod _ _
  rw [charInv, charInv, ← this]
  rfl

include hsmul hlie in
lemma map_jacobsonSum (x y : L) : φ (jacobsonSum R' p x y) = jacobsonSum R p (φ x) (φ y) := by
  rw [jacobsonSum, jacobsonSum, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [charInv_map e, hsmul]
  congr 1
  exact map_nestedBracket (φ : L →+ L') hlie x y _ _

/-- The transport of a symbolic `p`-th power by an isomorphism of Lie algebras which is linear with respect
to an isomorphism of rings. -/
def transportPStructure (P : PStructure R p L') : PStructure R' p L where
  pow x := φ.symm (P.pow (φ x))
  pow_smul c x := by
    obtain ⟨r, rfl⟩ := e.surjective c
    refine φ.injective ?_
    rw [hsmul, P.pow_smul, ← map_pow, hsmul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  ad_pow x := by
    have key : ∀ (n : ℕ) (y : L), φ (((ad R' L x) ^ n) y) = ((ad R L' (φ x)) ^ n) (φ y) := by
      intro n
      induction n with
      | zero => exact fun y ↦ rfl
      | succ n ih =>
        intro y
        rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply, ad_apply, ad_apply, hlie]
    ext y
    refine φ.injective ?_
    rw [key, ← P.ad_pow, ad_apply, ad_apply, hlie, AddEquiv.apply_symm_apply]
  pow_add x y := by
    refine φ.injective ?_
    rw [AddEquiv.apply_symm_apply, map_add, P.pow_add, map_sub, map_add, AddEquiv.apply_symm_apply,
      AddEquiv.apply_symm_apply, map_jacobsonSum e φ hsmul hlie]

end Transport

section Bialgebra

variable (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Bialgebra R A] (p : ℕ) [CharP R p]
  [Fact p.Prime]

variable {R A} in
omit [CharP R p] in
/-- A power of a right invariant operator is right invariant. -/
lemma comul_comp_pow {E : A →ₗ[R] A} (hE : comul ∘ₗ E = E.rTensor A ∘ₗ comul) (n : ℕ) :
    (comul : A →ₗ[R] A ⊗[R] A) ∘ₗ ((E : Module.End R A) ^ n : Module.End R A) =
      ((E : Module.End R A) ^ n : Module.End R A).rTensor A ∘ₗ comul := by
  induction n with
  | zero =>
    ext a
    simp [Module.End.one_eq_id]
  | succ n ih =>
    have e : ((E : Module.End R A) ^ (n + 1) : Module.End R A) =
        E ∘ₗ ((E : Module.End R A) ^ n : Module.End R A) := by
      rw [pow_succ']
      rfl
    rw [e, LinearMap.rTensor_comp, ← LinearMap.comp_assoc, hE, LinearMap.comp_assoc, ih,
      LinearMap.comp_assoc]

/-- VII_A 6.1, on invariant derivations: the right invariant derivations of a commutative bialgebra over a
ring of characteristic `p` form a Lie `p`-algebra, with `E^(p) = E^p`. -/
noncomputable def rightInvariantPStructure : PStructure R p (rightInvariantDerivations R A) :=
  PStructure.ofLieSubalgebra (.derivation R p A) (rightInvariantDerivations R A) fun _ hE ↦
    comul_comp_pow hE p

variable {R A}

omit [CharP R p] [Fact p.Prime] in
/-- The operators `d_D` turn powers into convolution powers. -/
lemma convolveLeft_pow (D : A →ₗ[R] R) (n : ℕ) :
    ((convolveLeft D : Module.End R A) ^ n : Module.End R A) =
      convolveLeft ((toConv D) ^ n).ofConv := by
  induction n with
  | zero =>
    have h : ((toConv D) ^ 0).ofConv = (counit : A →ₗ[R] R) := by
      rw [pow_zero, LinearMap.convOne_def]
      ext a
      simp
    rw [pow_zero, h]
    ext a
    simp [convolveLeft]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ']
    exact convolveLeft_comp _ _

end Bialgebra

section LieAffine

variable {C : Type u} [Category.{v} C] {R A : Type w} [CommRing R] [CommRing A] [HopfAlgebra R A]
  {O : Cᵒᵖ ⥤ CommRingCat.{w}} [OverRing R O] {T : C} [SquareZero O] [IsSplit O]
  [VeryGoodGroup O (affinePoints R A O)] (e : R ≃ₐ[R] O.obj (op T)) (p : ℕ) [CharP R p]
  [CharP (O.obj (op T)) p] [Fact p.Prime]

/-- VII_A 6.1, for an affine group scheme `G` over a ring `R` of characteristic `p`: the Lie algebra of `G`
(over the base, `O(T) = R`) is a Lie `p`-algebra. (Every group functor represented by a scheme is very good,
II 4.11.2.) Under `x ↦ -d_x` the symbolic `p`-th power is the `p`-th
power of right invariant derivations. -/
noncomputable def liePStructure :
    PStructure (O.obj (op T)) p (Lie O (affinePoints R A O) T (O.obj (op T))) :=
  transportPStructure (e : R ≃+* O.obj (op T)) (lieEquivInvariant e)
    (fun r x ↦ lieEquivInvariant_smul e r x) (fun x y ↦ lieEquivInvariant_bracket e x y)
    (rightInvariantPStructure R A p)

/-- Under `x ↦ -d_x`, the symbolic `p`-th power on `Lie(G)` is the `p`-th power of derivations. -/
lemma lieEquivInvariant_pow (x : Lie O (affinePoints R A O) T (O.obj (op T))) :
    ((lieEquivInvariant e ((liePStructure (A := A) e p).pow x)).1 : A →ₗ[R] A) =
      ((lieEquivInvariant e x).1 : A →ₗ[R] A) ^ p := by
  have h : lieEquivInvariant e ((liePStructure (A := A) e p).pow x) =
      (rightInvariantPStructure R A p).pow (lieEquivInvariant e x) :=
    AddEquiv.apply_symm_apply _ _
  rw [h]
  rfl

/-- VII_A 6.1: the symbolic `p`-th power of `x` in `Lie(G)` is the `p`-th power, for the convolution product,
of the derivation `D_x` at the unit. -/
theorem pointDerivation_pow (x : Lie O (affinePoints R A O) T (O.obj (op T))) :
    (pointDerivationsBase _ e (pointDerivation ((liePStructure (A := A) e p).pow x))).1 =
      ((toConv (pointDerivationsBase _ e (pointDerivation x)).1) ^ p).ofConv := by
  let D := pointDerivationsBase _ e (pointDerivation x)
  let D' := pointDerivationsBase _ e (pointDerivation ((liePStructure (A := A) e p).pow x))
  have h1 := lieEquivInvariant_pow (A := A) e p x
  have h2 : ∀ y : Lie O (affinePoints R A O) T (O.obj (op T)),
      ((lieEquivInvariant e y).1 : A →ₗ[R] A) =
        -convolveLeft (pointDerivationsBase _ e (pointDerivation y)).1 := by
    intro y
    rw [lieEquivInvariant_apply]
    rfl
  rw [h2, h2] at h1
  -- the signs cancel in characteristic `p`
  have hneg : (-convolveLeft D.1 : Module.End R A) ^ p = -(convolveLeft D.1 : Module.End R A) ^ p := by
    have hp := (Fact.out : p.Prime)
    rcases hp.eq_two_or_odd' with h | h
    · subst h
      rw [neg_sq, eq_neg_iff_add_eq_zero, ← two_mul]
      have h3 : ((2 : ℕ) : Module.End R A) = 0 := natCast_end_eq_zero R A 2
      have h4 : (2 : Module.End R A) = 0 := by exact_mod_cast h3
      rw [h4, zero_mul]
    · exact h.neg_pow _
  have h5 : convolveLeft D'.1 = convolveLeft ((toConv D.1) ^ p).ofConv := by
    rw [← convolveLeft_pow]
    have h6 : (-convolveLeft D'.1 : Module.End R A) = -(convolveLeft D.1 : Module.End R A) ^ p :=
      h1.trans hneg
    exact neg_injective h6
  have h7 := congrArg (fun φ : A →ₗ[R] A ↦ (counit : A →ₗ[R] R) ∘ₗ φ) h5
  simpa only [counit_comp_convolveLeft] using h7

end LieAffine

end SGA.SGA3.ExposeVIIA
