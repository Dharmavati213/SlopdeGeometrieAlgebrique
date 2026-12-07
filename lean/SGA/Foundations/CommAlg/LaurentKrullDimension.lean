/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-!
# The Krull dimension of a ring of Laurent polynomials

Let `k` be a field and `ι` a finite type. The group algebra `k[ℤ ^ ι]` is the ring of Laurent
polynomials in the variables `x_i`, `i ∈ ι`.

* `ringKrullDim_monoidAlgebra_le`: `k[ℤ ^ ι]` has Krull dimension at most `|ι|`.

It is a quotient of `k[x_i, y] / (y ∏ x_i - 1)`: send `y` to `(∏ x_i)⁻¹`. The polynomial ring has
dimension `|ι| + 1`, and dividing by a nonzero element of a domain lowers the dimension by at least
one.
-/

open MvPolynomial

/-- The ring of Laurent polynomials `k[ℤ ^ ι]` in `|ι|` variables has Krull dimension at most
`|ι|`. -/
theorem ringKrullDim_monoidAlgebra_le (k : Type*) [Field k] (ι : Type*) [Finite ι] :
    ringKrullDim (MonoidAlgebra k (Multiplicative (ι → ℤ))) ≤ Nat.card ι := by
  classical
  have := Fintype.ofFinite ι
  let M := Multiplicative (ι → ℤ)
  let B := MonoidAlgebra k M
  let A := MvPolynomial (Option ι) k
  let e (i : ι) : M := Multiplicative.ofAdd (Pi.single i 1)
  let u : M := (∏ i, e i)⁻¹
  let g : Option ι → B := fun o ↦ o.elim (MonoidAlgebra.of k M u) fun i ↦ MonoidAlgebra.of k M (e i)
  let φ : A →ₐ[k] B := aeval g
  have hφs (i : ι) : φ (X (some i)) = MonoidAlgebra.of k M (e i) := aeval_X g (some i)
  have hφn : φ (X none) = MonoidAlgebra.of k M u := aeval_X g none
  let x : A := (∏ i, X (some i)) * X none - 1
  have hφx : φ x = 0 := by
    have h1 : φ ((∏ i, X (some i)) * X none) = 1 := by
      rw [map_mul, map_prod]
      simp only [hφs, hφn]
      rw [← map_prod, ← map_mul, mul_inv_cancel, map_one]
    rw [map_sub, h1, map_one, sub_self]
  have hx0 : x ≠ 0 := fun h ↦ by
    have h1 := congrArg constantCoeff h
    simp only [x, map_sub, map_mul, constantCoeff_X, mul_zero, map_one, zero_sub, map_zero,
      neg_eq_zero, one_ne_zero] at h1
  -- `φ` is surjective
  let N : Submonoid M :=
    { carrier := {m | MonoidAlgebra.of k M m ∈ φ.range}
      mul_mem' := fun {m m'} hm hm' ↦ by
        change MonoidAlgebra.of k M (m * m') ∈ φ.range
        rw [map_mul]
        exact Subalgebra.mul_mem _ hm hm'
      one_mem' := by
        change MonoidAlgebra.of k M 1 ∈ φ.range
        rw [map_one]
        exact Subalgebra.one_mem _ }
  have he (i : ι) : e i ∈ N := ⟨X (some i), hφs i⟩
  have hu : u ∈ N := ⟨X none, hφn⟩
  have he' (i : ι) : (e i)⁻¹ ∈ N := by
    have h1 : (e i)⁻¹ = u * ∏ j ∈ Finset.univ.erase i, e j := by
      simp only [u, ← Finset.mul_prod_erase Finset.univ e (Finset.mem_univ i)]
      rw [mul_inv, mul_assoc, inv_mul_cancel, mul_one]
    rw [h1]
    exact N.mul_mem hu (N.prod_mem fun j _ ↦ he j)
  have hz (i : ι) (n : ℤ) : e i ^ n ∈ N := by
    cases n with
    | ofNat n => simpa using N.pow_mem (he i) n
    | negSucc n =>
      rw [zpow_negSucc, ← inv_pow]
      exact N.pow_mem (he' i) (n + 1)
  have hpow (i : ι) (n : ℤ) : e i ^ n = Multiplicative.ofAdd (Pi.single i n) := by
    refine Multiplicative.toAdd.injective ?_
    change n • (Pi.single i 1 : ι → ℤ) = Pi.single i n
    ext j
    by_cases h : j = i
    · subst h
      simp
    · simp [h]
  have hgen (m : M) : m ∈ N := by
    have hm : m = ∏ i, Multiplicative.ofAdd (Pi.single i (Multiplicative.toAdd m i)) := by
      rw [← ofAdd_sum, Finset.univ_sum_single]
      rfl
    rw [hm]
    exact N.prod_mem fun i _ ↦ hpow i _ ▸ hz i _
  have hsurj : Function.Surjective φ := fun b ↦
    MonoidAlgebra.induction_on (motive := fun b ↦ b ∈ φ.range) b hgen
      (fun _ _ hb hb' ↦ Subalgebra.add_mem _ hb hb') (fun r _ hb ↦ Subalgebra.smul_mem _ hb r)
  -- the quotient `A / (x)`
  let π : A ⧸ Ideal.span {x} →+* B := Ideal.Quotient.lift _ φ.toRingHom fun a ha ↦ by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    change φ (c * x) = 0
    rw [map_mul, hφx, mul_zero]
  have hπ : Function.Surjective π := fun b ↦ by
    obtain ⟨a, rfl⟩ := hsurj b
    exact ⟨Ideal.Quotient.mk _ a, rfl⟩
  have h1 := ringKrullDim_le_of_surjective π hπ
  have h2 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hx0)
  have h3 : ringKrullDim A = (Nat.card ι : WithBot ℕ∞) + 1 := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
      Finite.card_option, zero_add]
    push_cast
    rfl
  rw [h3] at h2
  refine h1.trans ?_
  generalize ringKrullDim (A ⧸ Ideal.span {x}) = d at h2 ⊢
  induction d using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe d =>
    induction d using ENat.recTopCoe with
    | top =>
      exfalso
      have e1 : ((⊤ : ℕ∞) : WithBot ℕ∞) + 1 = ((⊤ : ℕ∞) : WithBot ℕ∞) := by
        rw [← WithBot.coe_one, ← WithBot.coe_add, top_add]
      rw [e1] at h2
      have h4 : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ (((Nat.card ι + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
        exact_mod_cast h2
      exact absurd (WithBot.coe_le_coe.mp h4) (by simp)
    | coe d =>
      have h4 : ((d + 1 : ℕ) : WithBot ℕ∞) ≤ ((Nat.card ι + 1 : ℕ) : WithBot ℕ∞) := by
        exact_mod_cast h2
      have h5 : d + 1 ≤ Nat.card ι + 1 := by exact_mod_cast h4
      exact_mod_cast (by omega : d ≤ Nat.card ι)
