/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.MvPolynomial.Groebner
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# Separating families of ring homomorphisms

A family of ring homomorphisms `φ j : B → C j` is separating (`RingHom.IsSeparatingFamily`) if for every `g` in `B`, an element of `B_g` is
zero as soon as its images in all `(C j)_g` are zero. In geometric terms: the family of the `Spec (C j)` is schematically dense in `Spec B`
(EGA IV 11.9, 11.10). For a finite family this says that the intersection of the kernels is zero. For an infinite family it says more,
because the power of `g` which kills an element of `C j` may depend on `j`.

* `IsSeparatingFamily.mvPolynomial`: the property is stable under passage to polynomial rings.
* `IsSeparatingFamily.tensor_of_isIntegral`: it is stable under base change `A → A'` if `A'` is integral and free over `A`.
* `IsSeparatingFamily.tensor_field`: over a field `k`, it is stable under every extension of fields `K / k`, without finiteness conditions.

## References

* EGA IV 11.9, 11.10.
* SGA 3, Exposé IX, 4.5.
-/

open TensorProduct

universe u

namespace RingHom

/-- A family of ring homomorphisms `φ j : B → C j` is separating if for every `g` in `B`, an element of `B_g` whose images in all `(C j)_g`
are zero is zero. -/
def IsSeparatingFamily {B : Type*} [CommRing B] {J : Type*} {C : J → Type*} [∀ j, CommRing (C j)] (φ : ∀ j, B →+* C j) : Prop :=
  ∀ g t : B, (∀ j, ∃ n : ℕ, φ j (g ^ n * t) = 0) → ∃ n : ℕ, g ^ n * t = 0

section Lemmas

/-- The elements which are nilpotent on `ψ t` are closed under addition. -/
lemma map_add_pow_mul_eq_zero {R T : Type*} [CommRing R] [CommRing T] (ψ : R →+* T) {x y t : R} {m n : ℕ} (hx : ψ (x ^ m * t) = 0)
    (hy : ψ (y ^ n * t) = 0) : ψ ((x + y) ^ (m + n) * t) = 0 := by
  let I : Ideal R := Submodule.comap (LinearMap.mulRight R t) (RingHom.ker ψ)
  have h (z : R) : z ∈ I ↔ ψ (z * t) = 0 := by
    rw [Submodule.mem_comap, LinearMap.mulRight_apply, RingHom.mem_ker]
  exact (h _).mp (I.add_pow_mem_of_pow_mem_of_le ((h _).mpr hx) ((h _).mpr hy) (by omega))

lemma add_pow_mul_eq_zero {R : Type*} [CommRing R] {x y t : R} {m n : ℕ} (hx : x ^ m * t = 0) (hy : y ^ n * t = 0) :
    (x + y) ^ (m + n) * t = 0 :=
  map_add_pow_mul_eq_zero (RingHom.id R) hx hy

lemma pow_mul_eq_zero_of_le {R : Type*} [CommRing R] {x t : R} {m n : ℕ} (hx : x ^ m * t = 0) (h : m ≤ n) : x ^ n * t = 0 := by
  rw [← Nat.sub_add_cancel h, pow_add, mul_assoc, hx, mul_zero]

lemma map_pow_mul_eq_zero_of_le {R T : Type*} [CommRing R] [CommRing T] (ψ : R →+* T) {x t : R} {m n : ℕ} (hx : ψ (x ^ m * t) = 0)
    (h : m ≤ n) : ψ (x ^ n * t) = 0 := by
  rw [← Nat.sub_add_cancel h, pow_add, mul_assoc, map_mul, hx, mul_zero]

end Lemmas

namespace IsSeparatingFamily

section Basic

variable {B : Type*} [CommRing B] {J : Type*} {C : J → Type*} [∀ j, CommRing (C j)] {φ : ∀ j, B →+* C j}

/-- Descent: let `e : B' → B` be injective, and suppose that every `φ j` extends a map `φ' j : B' → C' j`. If the family of the `φ j` is
separating, so is the family of the `φ' j`. -/
theorem of_injective (h : IsSeparatingFamily φ) {B' : Type*} [CommRing B'] {C' : J → Type*} [∀ j, CommRing (C' j)]
    {φ' : ∀ j, B' →+* C' j} (e : B' →+* B) (he : Function.Injective e) (ε : ∀ j, C' j →+* C j)
    (hε : ∀ j x, φ j (e x) = ε j (φ' j x)) : IsSeparatingFamily φ' := by
  intro g t hgt
  obtain ⟨n, hn⟩ := h (e g) (e t) fun j ↦ by
    obtain ⟨n, hn⟩ := hgt j
    exact ⟨n, by rw [← map_pow, ← map_mul, hε, hn, map_zero]⟩
  exact ⟨n, he (by rw [map_mul, map_pow, hn, map_zero])⟩

/-- A larger family of finer maps: if every `φ j` factors through some member of another family, that family is separating too. -/
theorem of_factor (h : IsSeparatingFamily φ) {I : Type*} {D : I → Type*} [∀ i, CommRing (D i)] {ψ : ∀ i, B →+* D i}
    (hψ : ∀ j, ∃ (i : I) (ε : D i →+* C j), ∀ x, φ j x = ε (ψ i x)) : IsSeparatingFamily ψ := by
  intro g t hgt
  refine h g t fun j ↦ ?_
  obtain ⟨i, ε, hε⟩ := hψ j
  obtain ⟨n, hn⟩ := hgt i
  exact ⟨n, by rw [hε, hn, map_zero]⟩

/-- Two separating families compose. -/
theorem comp (h : IsSeparatingFamily φ) {I : J → Type*} {D : ∀ j, I j → Type*} [∀ j i, CommRing (D j i)]
    {ψ : ∀ j i, C j →+* D j i} (hψ : ∀ j, IsSeparatingFamily (ψ j)) :
    IsSeparatingFamily (J := Σ j, I j) (C := fun x ↦ D x.1 x.2) fun x ↦ (ψ x.1 x.2).comp (φ x.1) := by
  intro g t hgt
  refine h g t fun j ↦ ?_
  obtain ⟨n, hn⟩ := hψ j (φ j g) (φ j t) fun i ↦ by
    obtain ⟨n, hn⟩ := hgt ⟨j, i⟩
    exact ⟨n, by rw [← map_pow, ← map_mul]; exact hn⟩
  exact ⟨n, by rw [map_mul, map_pow, hn]⟩

/-- For a family with one member, "separating" means "injective". -/
theorem of_injective_hom {D : Type*} [CommRing D] (ψ : B →+* D) (h : Function.Injective ψ) :
    IsSeparatingFamily (J := Unit) (C := fun _ ↦ D) fun _ ↦ ψ := by
  intro g t hgt
  obtain ⟨n, hn⟩ := hgt ()
  exact ⟨n, h (by rw [hn, map_zero])⟩

end Basic

section Polynomial

variable {B : Type*} [CommRing B] {J : Type*} {E : J → Type*} [∀ j, CommRing (E j)] {φ : ∀ j, B →+* E j}

open MvPolynomial

private lemma leadingCoeff_pow_mul_eq_zero {σ : Type*} (m : MonomialOrder σ) (h : IsSeparatingFamily φ) (g t : MvPolynomial σ B)
    (hgt : ∀ j, ∃ n : ℕ, MvPolynomial.map (φ j) (g ^ n * t) = 0) : ∃ n : ℕ, (C (m.leadingCoeff g)) ^ n * t = 0 := by
  induction hd : m.toSyn (m.degree t) using WellFoundedLT.induction generalizing t with
  | ind d ih =>
    obtain ⟨n₀, hn₀⟩ := h (m.leadingCoeff g) (m.leadingCoeff t) fun j ↦ by
      obtain ⟨n, hn⟩ := hgt j
      refine ⟨n, ?_⟩
      have h1 := congrArg (coeff (n • m.degree g + m.degree t)) hn
      rw [coeff_map, m.coeff_mul_of_add_of_degree_le (m.degree_pow_le n) le_rfl, m.coeff_pow_nsmul_degree,
        coeff_zero] at h1
      exact h1
    by_cases hdeg : m.degree t = 0
    · refine ⟨n₀, ?_⟩
      rw [m.eq_C_of_degree_eq_zero hdeg, ← C_pow, ← C_mul, hn₀, C_0]
    · have h1 : C (m.leadingCoeff g) ^ n₀ * t = C (m.leadingCoeff g ^ n₀) * m.subLTerm t := by
        rw [MonomialOrder.subLTerm, mul_sub, C_mul_monomial, hn₀, monomial_zero, sub_zero, C_pow]
      have h2 : m.toSyn (m.degree (C (m.leadingCoeff g) ^ n₀ * t)) < d := by
        rw [h1, C_mul', ← hd]
        exact lt_of_le_of_lt m.degree_smul_le (m.degree_sub_LTerm_lt hdeg)
      obtain ⟨n₁, hn₁⟩ := ih _ h2 (C (m.leadingCoeff g) ^ n₀ * t) (fun j ↦ by
        obtain ⟨n, hn⟩ := hgt j
        exact ⟨n, by rw [mul_left_comm, map_mul, hn, mul_zero]⟩) rfl
      exact ⟨n₁ + n₀, by rw [pow_add, mul_assoc, hn₁]⟩

private lemma mvPolynomial_of_order {σ : Type*} (m : MonomialOrder σ) (h : IsSeparatingFamily φ) :
    IsSeparatingFamily fun j ↦ MvPolynomial.map (σ := σ) (φ j) := by
  intro g t hgt
  induction hd : m.toSyn (m.degree g) using WellFoundedLT.induction generalizing g with
  | ind d ih =>
    obtain ⟨n₀, hn₀⟩ := leadingCoeff_pow_mul_eq_zero m h g t hgt
    by_cases hdeg : m.degree g = 0
    · exact ⟨n₀, by rwa [m.eq_C_of_degree_eq_zero hdeg]⟩
    · set y : MvPolynomial σ B := monomial (m.degree g) (m.leadingCoeff g) with hy
      have h1 : y ^ n₀ * t = 0 := by
        have e : y = monomial (m.degree g) 1 * C (m.leadingCoeff g) := by
          rw [mul_comm, C_mul_monomial, mul_one]
        rw [e, mul_pow, mul_assoc, hn₀, mul_zero]
      have h1' : (-y) ^ n₀ * t = 0 := by
        rw [neg_pow, mul_assoc, h1, mul_zero]
      have h2 : m.subLTerm g = g + -y := by rw [MonomialOrder.subLTerm, sub_eq_add_neg]
      obtain ⟨N, hN⟩ := ih _ (by rw [← hd]; exact m.degree_sub_LTerm_lt hdeg) (m.subLTerm g) (fun j ↦ by
        obtain ⟨n, hn⟩ := hgt j
        exact ⟨n + n₀, by rw [h2]; exact map_add_pow_mul_eq_zero _ hn (by rw [h1', map_zero])⟩) rfl
      refine ⟨N + n₀, ?_⟩
      have h3 : g = m.subLTerm g + y := by rw [h2, neg_add_cancel_right]
      conv_lhs => rw [h3]
      exact add_pow_mul_eq_zero hN h1

/-- A separating family stays separating after passage to polynomial rings. -/
theorem mvPolynomial (σ : Type*) (h : IsSeparatingFamily φ) : IsSeparatingFamily fun j ↦ MvPolynomial.map (σ := σ) (φ j) := by
  obtain ⟨_, _⟩ := exists_wellFoundedLT σ
  exact mvPolynomial_of_order (σ := σᵒᵈ) MonomialOrder.lex h

end Polynomial

section Tensor

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {J : Type*} {C : J → Type*} [∀ j, CommRing (C j)]
  [∀ j, Algebra A (C j)] {φ : ∀ j, B →ₐ[A] C j} (A' : Type*) [CommRing A'] [Algebra A A']

private lemma basis_repr_map {ι : Type*} (b : Module.Basis ι A A') {D : Type*} [CommRing D] [Algebra A D] (ψ : B →ₐ[A] D)
    (x : B ⊗[A] A') (i : ι) : (Algebra.TensorProduct.basis D b).repr (Algebra.TensorProduct.map ψ (AlgHom.id A A') x) i =
      ψ ((Algebra.TensorProduct.basis B b).repr x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul y z => simp [Algebra.TensorProduct.basis_repr_tmul]
  | add y z hy hz => rw [map_add, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, hy, hz, map_add]

private lemma detect {ι : Type*} (b : Module.Basis ι A A') (h : IsSeparatingFamily fun j ↦ (φ j).toRingHom) (c : B) (x : B ⊗[A] A')
    (hx : ∀ j, ∃ n : ℕ, Algebra.TensorProduct.map (φ j) (AlgHom.id A A') ((c ⊗ₜ 1) ^ n * x) = 0) :
    ∃ n : ℕ, (c ⊗ₜ[A] (1 : A')) ^ n * x = 0 := by
  have hsmul (n : ℕ) (y : B ⊗[A] A') : (c ⊗ₜ[A] (1 : A')) ^ n * y = c ^ n • y := by
    rw [Algebra.TensorProduct.tmul_pow, one_pow, Algebra.smul_def]
    rfl
  let r := (Algebra.TensorProduct.basis B b).repr
  have h1 (i : ι) : ∃ n : ℕ, c ^ n * r x i = 0 := h c (r x i) fun j ↦ by
    obtain ⟨n, hn⟩ := hx j
    refine ⟨n, ?_⟩
    have h2 := basis_repr_map A' b (φ j) ((c ⊗ₜ 1) ^ n * x) i
    rw [hn, map_zero, hsmul, map_smul, Finsupp.smul_apply, smul_eq_mul] at h2
    exact h2.symm
  choose N hN using h1
  refine ⟨(r x).support.sup N, ?_⟩
  rw [hsmul]
  refine r.injective (Finsupp.ext fun i ↦ ?_)
  rw [map_smul, map_zero, Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply]
  by_cases hi : i ∈ (r x).support
  · exact pow_mul_eq_zero_of_le (hN i) (Finset.le_sup hi)
  · rw [Finsupp.notMem_support_iff.mp hi, mul_zero]

private lemma tensor_right_of_isIntegral {ι : Type*} (b : Module.Basis ι A A') [Algebra.IsIntegral A A']
    (h : IsSeparatingFamily fun j ↦ (φ j).toRingHom) :
    IsSeparatingFamily fun j ↦ (Algebra.TensorProduct.map (φ j) (AlgHom.id A A')).toRingHom := by
  intro g t hgt
  -- the elements which act nilpotently on the image of `t` in the localization at `g`
  let I : Ideal (B ⊗[A] A') :=
    { carrier := {y | ∃ n a : ℕ, y ^ n * (g ^ a * t) = 0}
      zero_mem' := ⟨1, 0, by simp⟩
      add_mem' := by
        rintro x y ⟨n, a, hx⟩ ⟨n', a', hy⟩
        refine ⟨n + n', a + a', add_pow_mul_eq_zero ?_ ?_⟩
        · rw [pow_add, mul_comm (g ^ a), mul_assoc, mul_left_comm, hx, mul_zero]
        · rw [pow_add, mul_assoc, mul_left_comm, hy, mul_zero]
      smul_mem' := by
        rintro c x ⟨n, a, hx⟩
        exact ⟨n, a, by rw [smul_eq_mul, mul_pow, mul_assoc, hx, mul_zero]⟩ }
  have hI (y : B ⊗[A] A') : y ∈ I ↔ ∃ n a : ℕ, y ^ n * (g ^ a * t) = 0 := Iff.rfl
  have F1 (y : B ⊗[A] A') (hy : g * y ∈ I) : y ∈ I := by
    obtain ⟨n, a, hn⟩ := hy
    exact ⟨n, n + a, by rw [← hn, mul_pow, pow_add]; ring⟩
  have F2 (c : B) (y u : B ⊗[A] A') (hy : y ∈ I) (hc : c ⊗ₜ[A] (1 : A') = y + g * u) : c ⊗ₜ[A] (1 : A') ∈ I := by
    obtain ⟨n, a, hn⟩ := hy
    obtain ⟨N, hN⟩ := detect A' b h c (g ^ a * t) fun j ↦ by
      obtain ⟨m, hm⟩ := hgt j
      refine ⟨n + m, ?_⟩
      rw [hc]
      refine map_add_pow_mul_eq_zero (Algebra.TensorProduct.map (φ j) (AlgHom.id A A')).toRingHom ?_ ?_
      · rw [hn, map_zero]
      · rw [mul_pow, mul_comm (g ^ m), mul_assoc, mul_left_comm (g ^ m), map_mul, map_mul]
        rw [hm, mul_zero, mul_zero]
    exact ⟨N, a, hN⟩
  have F3 (N : ℕ) : ∀ p : Polynomial B, p.natDegree ≤ N → p.aeval g ∈ I → ∀ i, p.coeff i ⊗ₜ[A] (1 : A') ∈ I := by
    induction N with
    | zero =>
      intro p hp hp' i
      rw [Polynomial.eq_C_of_natDegree_le_zero hp, Polynomial.aeval_C] at hp'
      cases i with
      | zero => exact hp'
      | succ i =>
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), TensorProduct.zero_tmul]
        exact I.zero_mem
    | succ N ih =>
      intro p hp hp' i
      have h1 : p.aeval g = p.divX.aeval g * g + p.coeff 0 ⊗ₜ[A] (1 : A') := by
        conv_lhs => rw [← p.divX_mul_X_add, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
        rfl
      have h0 : p.coeff 0 ⊗ₜ[A] (1 : A') ∈ I := F2 _ (p.aeval g) (-p.divX.aeval g) hp' (by rw [h1]; ring)
      have h2 : p.divX.aeval g ∈ I := F1 _ (by
        have := I.sub_mem hp' h0
        rwa [h1, add_sub_cancel_right, mul_comm] at this)
      cases i with
      | zero => exact h0
      | succ i =>
        have := ih p.divX (by rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]; omega) h2 i
        rwa [Polynomial.coeff_divX] at this
  obtain ⟨p, hp, hpg⟩ : _root_.IsIntegral B g := Algebra.IsIntegral.isIntegral g
  have h1 := F3 p.natDegree p le_rfl (by rw [Polynomial.aeval_def, hpg]; exact I.zero_mem) p.natDegree
  rw [hp.coeff_natDegree] at h1
  obtain ⟨n, a, hn⟩ := h1
  refine ⟨a, ?_⟩
  rw [← hn]
  have : (1 : B) ⊗ₜ[A] (1 : A') = 1 := rfl
  rw [this, one_pow, one_mul]

/-- The base change of a family of homomorphisms of `A`-algebras. -/
abbrev baseChangeHom (A' : Type*) [CommRing A'] [Algebra A A'] {D : Type*} [CommRing D] [Algebra A D] (ψ : B →ₐ[A] D) :
    A' ⊗[A] B →ₐ[A'] A' ⊗[A] D := Algebra.TensorProduct.map (AlgHom.id A' A') ψ

/-- A separating family of homomorphisms of `A`-algebras stays separating after every base change `A → A'` such that `A'` is integral and
free over `A`. -/
theorem tensor_of_isIntegral [Algebra.IsIntegral A A'] [Module.Free A A'] (h : IsSeparatingFamily fun j ↦ (φ j).toRingHom) :
    IsSeparatingFamily fun j ↦ (baseChangeHom A' (φ j)).toRingHom := by
  refine (tensor_right_of_isIntegral A' (Module.Free.chooseBasis A A') h).of_injective
    (Algebra.TensorProduct.comm A A' B).toAlgHom.toRingHom (Algebra.TensorProduct.comm A A' B).injective
    (fun j ↦ (Algebra.TensorProduct.comm A A' (C j)).toAlgHom.toRingHom) fun j x ↦ ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul y z => rfl
  | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]

private noncomputable def polynomialEquiv (σ A D : Type*) [CommRing A] [CommRing D] [Algebra A D] :
    MvPolynomial σ A ⊗[A] D ≃+* MvPolynomial σ D :=
  (Algebra.TensorProduct.comm A (MvPolynomial σ A) D).toRingEquiv.trans (MvPolynomial.algebraTensorAlgEquiv A D).toRingEquiv

private lemma polynomialEquiv_tmul (σ A D : Type*) [CommRing A] [CommRing D] [Algebra A D] (y : MvPolynomial σ A) (z : D) :
    polynomialEquiv σ A D (y ⊗ₜ z) = z • MvPolynomial.map (algebraMap A D) y := MvPolynomial.algebraTensorAlgEquiv_tmul A D z y

/-- A separating family of homomorphisms of `A`-algebras stays separating after base change to a polynomial ring over `A`. -/
theorem tensor_mvPolynomial (σ : Type*) (h : IsSeparatingFamily fun j ↦ (φ j).toRingHom) :
    IsSeparatingFamily fun j ↦ (baseChangeHom (MvPolynomial σ A) (φ j)).toRingHom := by
  refine (h.mvPolynomial σ).of_injective (polynomialEquiv σ A B).toRingHom (polynomialEquiv σ A B).injective
    (fun j ↦ (polynomialEquiv σ A (C j)).toRingHom) fun j x ↦ ?_
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | tmul y z =>
    change MvPolynomial.map (φ j).toRingHom (polynomialEquiv σ A B (y ⊗ₜ z)) = polynomialEquiv σ A (C j) (y ⊗ₜ φ j z)
    rw [polynomialEquiv_tmul, polynomialEquiv_tmul]
    refine MvPolynomial.ext _ _ fun m ↦ ?_
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, MvPolynomial.coeff_map, MvPolynomial.coeff_map,
      smul_eq_mul, smul_eq_mul, map_mul]
    congr 1
    exact (φ j).commutes _
  | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]

/-- Transitivity: if the base change to `A'` is separating, and the base change of the result to the `A'`-algebra `A''` is separating, then
the base change to `A''` is separating. -/
lemma tensor_trans (A'' : Type*) [CommRing A''] [Algebra A A''] [Algebra A' A''] [IsScalarTower A A' A'']
    (h : IsSeparatingFamily fun j ↦ (baseChangeHom A'' (baseChangeHom A' (φ j))).toRingHom) :
    IsSeparatingFamily fun j ↦ (baseChangeHom A'' (φ j)).toRingHom := by
  refine h.of_injective (Algebra.TensorProduct.cancelBaseChange A A' A'' A'' B).symm.toRingEquiv.toRingHom
    (Algebra.TensorProduct.cancelBaseChange A A' A'' A'' B).symm.injective
    (fun j ↦ (Algebra.TensorProduct.cancelBaseChange A A' A'' A'' (C j)).symm.toRingEquiv.toRingHom) fun j x ↦ ?_
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | tmul y z => rfl
  | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]

/-- Conversely, the base change to `A''` is the base change to `A''` of the base change to `A'`. -/
lemma tensor_trans' (A'' : Type*) [CommRing A''] [Algebra A A''] [Algebra A' A''] [IsScalarTower A A' A'']
    (h : IsSeparatingFamily fun j ↦ (baseChangeHom A'' (φ j)).toRingHom) :
    IsSeparatingFamily fun j ↦ (baseChangeHom A'' (baseChangeHom A' (φ j))).toRingHom := by
  refine h.of_injective (Algebra.TensorProduct.cancelBaseChange A A' A'' A'' B).toRingEquiv.toRingHom
    (Algebra.TensorProduct.cancelBaseChange A A' A'' A'' B).injective
    (fun j ↦ (Algebra.TensorProduct.cancelBaseChange A A' A'' A'' (C j)).toRingEquiv.toRingHom) fun j x ↦ ?_
  obtain ⟨x, rfl⟩ := (Algebra.TensorProduct.cancelBaseChange A A' A'' A'' B).symm.surjective x
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero, map_zero]
  | tmul y z =>
    change baseChangeHom A'' (φ j) (Algebra.TensorProduct.cancelBaseChange A A' A'' A'' B (y ⊗ₜ (1 ⊗ₜ z))) =
      Algebra.TensorProduct.cancelBaseChange A A' A'' A'' (C j) (y ⊗ₜ (1 ⊗ₜ φ j z))
    rw [Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.TensorProduct.cancelBaseChange_tmul, one_smul]
    rfl
  | add y z hy hz => rw [map_add, map_add, map_add, map_add, map_add, hy, hz]

/-- Let `A ⊆ F` be a subring of an `A`-algebra such that every element of `F` can be multiplied into `A` by an element of `A` which is
invertible in `F`. If the algebras `C j` are flat over `A`, a separating family stays separating over `F`. (Without flatness this fails for
infinite families.) -/
theorem tensor_of_fractions (F : Type*) [CommRing F] [Algebra A F] (hF : Function.Injective (algebraMap A F))
    (hfrac : ∀ x : F, ∃ (s a : A), IsUnit (algebraMap A F s) ∧ algebraMap A F s * x = algebraMap A F a)
    [∀ j, Module.Flat A (C j)] (h : IsSeparatingFamily fun j ↦ (φ j).toRingHom) :
    IsSeparatingFamily fun j ↦ (baseChangeHom F (φ j)).toRingHom := by
  have hnum (x : F ⊗[A] B) : ∃ (s : A) (b : B), IsUnit (algebraMap A F s) ∧ algebraMap A F s • x = 1 ⊗ₜ b := by
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨1, 0, by simp, by simp⟩
    | tmul y z =>
      obtain ⟨s, a, hs, hsa⟩ := hfrac y
      refine ⟨s, a • z, hs, ?_⟩
      rw [TensorProduct.smul_tmul', smul_eq_mul, hsa, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    | add y z hy hz =>
      obtain ⟨s, b, hs, hsb⟩ := hy
      obtain ⟨s', b', hs', hsb'⟩ := hz
      refine ⟨s * s', s' • b + s • b', by rw [map_mul]; exact hs.mul hs', ?_⟩
      have hmove (a : A) (c : B) : algebraMap A F a • ((1 : F) ⊗ₜ[A] c) = 1 ⊗ₜ (a • c) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
      rw [smul_add, map_mul, mul_comm, mul_smul, hsb, mul_comm, mul_smul, hsb', TensorProduct.tmul_add, hmove, hmove]
  have hinj (j : J) : Function.Injective (Algebra.TensorProduct.includeRight : C j →ₐ[A] F ⊗[A] C j) :=
    Algebra.TensorProduct.includeRight_injective hF
  intro g t hgt
  obtain ⟨s, g₀, hs, hg₀⟩ := hnum g
  obtain ⟨s', t₀, hs', ht₀⟩ := hnum t
  have hz (n : ℕ) : (algebraMap A F s) ^ n • algebraMap A F s' • (g ^ n * t) = 1 ⊗ₜ (g₀ ^ n * t₀) := by
    have e1 : (1 : F) ⊗ₜ[A] (g₀ ^ n * t₀) = (1 ⊗ₜ g₀) ^ n * (1 ⊗ₜ t₀) := by
      rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul, one_pow, one_mul]
    rw [e1, ← hg₀, ← ht₀, smul_pow, smul_mul_assoc, mul_smul_comm]
  obtain ⟨n, hn⟩ := h g₀ t₀ fun j ↦ by
    obtain ⟨n, hn⟩ := hgt j
    refine ⟨n, hinj j ?_⟩
    rw [map_zero]
    have h1 := congrArg (baseChangeHom F (φ j)) (hz n)
    rw [map_smul, map_smul] at h1
    have h2 : baseChangeHom F (φ j) (g ^ n * t) = 0 := hn
    rw [h2, smul_zero, smul_zero] at h1
    exact h1.symm
  refine ⟨n, ?_⟩
  have h1 := hz n
  rw [hn, TensorProduct.tmul_zero, (hs.pow n).smul_eq_zero, hs'.smul_eq_zero] at h1
  exact h1

/-- Over a field `k`, a separating family of homomorphisms of `k`-algebras stays separating over every extension of `k`. (EGA IV 11.9.10 b);
SGA 3 IX 4.5, where `Spec B` is locally noetherian.) -/
theorem tensor_field {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B] {J : Type*} {C : J → Type*} [∀ j, CommRing (C j)]
    [∀ j, Algebra k (C j)] {φ : ∀ j, B →ₐ[k] C j} (K : Type*) [Field K] [Algebra k K]
    (h : IsSeparatingFamily fun j ↦ (φ j).toRingHom) : IsSeparatingFamily fun j ↦ (baseChangeHom K (φ j)).toRingHom := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k K
  let P := MvPolynomial s k
  let _ : Algebra P K := (MvPolynomial.aeval ((↑) : s → K)).toAlgebra
  have : IsScalarTower k P K := IsScalarTower.of_algebraMap_eq fun x ↦ ((MvPolynomial.aeval ((↑) : s → K)).commutes x).symm
  have hinj : Function.Injective (algebraMap P K) := hs.1
  have : FaithfulSMul P K := (faithfulSMul_iff_algebraMap_injective P K).mpr hinj
  let F := FractionRing P
  let _ : Algebra F K := FractionRing.liftAlgebra P K
  have : IsScalarTower P F K := FractionRing.isScalarTower_liftAlgebra P K
  have : IsScalarTower k F K := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply k P K, IsScalarTower.algebraMap_apply P F K, ← IsScalarTower.algebraMap_apply k P F]
  have halg : Algebra.IsAlgebraic P K := by
    have := hs.isAlgebraic
    let f : P →+* Algebra.adjoin k (Set.range ((↑) : s → K)) := hs.1.aevalEquiv.toRingEquiv.toRingHom
    have hf : (algebraMap (Algebra.adjoin k (Set.range ((↑) : s → K))) K).comp f = (RingHom.id K).comp (algebraMap P K) := rfl
    exact Algebra.IsAlgebraic.of_ringHom_of_comp_eq f (RingHom.id K) hs.1.aevalEquiv.surjective Function.injective_id hf
  have : Algebra.IsAlgebraic F K := IsFractionRing.comap_isAlgebraic_iff.mp halg
  have h1 : IsSeparatingFamily fun j ↦ (baseChangeHom P (φ j)).toRingHom := tensor_mvPolynomial s h
  have h2 : IsSeparatingFamily fun j ↦ (baseChangeHom F (φ j)).toRingHom :=
    tensor_trans P F (tensor_of_fractions F (IsFractionRing.injective P F) (fun x ↦ by
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := P) x
      have hb' : algebraMap P F b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
      exact ⟨b, a, hb'.isUnit, by rw [mul_div_cancel₀ _ hb']⟩) h1)
  exact tensor_trans F K (tensor_of_isIntegral K h2)

end Tensor

end IsSeparatingFamily

end RingHom
