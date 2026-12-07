/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.UnirationalFlagTrace
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.RingTheory.Trace.Basic

/-!
# The trace of a logarithmic form is positive (used for XI.1.4)

Let `E` be a finite extension of `K = k(x₀, …, x_n)`, `k` algebraically closed of characteristic
`0`, and `y₀, …, y_n ∈ E` integral over `k[x]` with `y_i` dividing `x_i`. Suppose that the `y_i`
have a common zero. If the trace of the coefficient of `dy₀/y₀ ∧ … ∧ dy_n/y_n` is a constant, then
this constant is not zero (`constant_ne_zero_of_trace_logDetN`).

The trace is the sum over the embeddings of `E` in a normal closure. By `flagStatement`, each term
specializes to a rational number `≥ 0`, and one of them is `> 0`.
-/

universe u

open MvPolynomial

namespace SGA.SGA1.ExposeXI

variable {k : Type u} [Field k] {N : ℕ}

section Embedding

variable {E M : Type u} [Field E] [Field M] [Algebra (RatN k N) E] [Algebra (RatN k N) M]
  (σ : E →ₐ[RatN k N] M)

lemma embedding_polToM (a : PolN k N) : σ (polToM k N E a) = polToM k N M a :=
  σ.commutes _

lemma embedding_isIntegralElem {x : E} (hx : (polToM k N E).IsIntegralElem x) :
    (polToM k N M).IsIntegralElem (σ x) := by
  obtain ⟨f, hf, hfx⟩ := hx
  refine ⟨f, hf, ?_⟩
  have h : polToM k N M = (σ : E →+* M).comp (polToM k N E) :=
    RingHom.ext fun a ↦ (embedding_polToM σ a).symm
  have h2 := Polynomial.hom_eval₂ f (polToM k N E) (σ : E →+* M) x
  rw [hfx, map_zero] at h2
  rw [h]
  exact h2.symm

lemma embedding_isAdmissible {y : Fin N → E} (hy : IsAdmissible k N E y) :
    IsAdmissible k N M (σ ∘ y) := by
  intro i
  obtain ⟨h0, hi, s, hs, hys⟩ := hy i
  refine ⟨?_, embedding_isIntegralElem σ hi, σ s, embedding_isIntegralElem σ hs, ?_⟩
  · rw [Function.comp_apply, Ne, map_eq_zero]
    exact h0
  · rw [Function.comp_apply, ← map_mul, hys]
    exact embedding_polToM σ _

variable [Algebra k E] [IsScalarTower k (RatN k N) E] [Algebra.IsSeparable (RatN k N) E]
  [Algebra k M] [IsScalarTower k (RatN k N) M] [Algebra.IsSeparable (RatN k N) M]

/-- An embedding commutes with the derivations `x_j ∂/∂x_j`. -/
lemma embedding_logN (j : Fin N) (x : E) : σ (logN k N E j x) = logN k N M j (σ x) := by
  let _ : Algebra E M := (σ : E →+* M).toAlgebra
  have : IsScalarTower (RatN k N) E M := IsScalarTower.of_algebraMap_eq fun a ↦ (σ.commutes a).symm
  have hkE : IsScalarTower k E M := IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k (RatN k N) E, IsScalarTower.algebraMap_apply k (RatN k N) M,
      ← IsScalarTower.algebraMap_apply (RatN k N) E M]
  let D₁ : Derivation k E M := (Algebra.linearMap E M).compDer (logN k N E j)
  let D₂ : Derivation k E M := (logN k N M j).compAlgebraMap E
  suffices h : D₁ = D₂ from congrArg (fun D : Derivation k E M ↦ D x) h
  -- both are determined by their values on the coordinates
  let _ : Algebra (PolN k N) E := (polToM k N E).toAlgebra
  have : IsScalarTower (PolN k N) (RatN k N) E := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower k (PolN k N) E := IsScalarTower.of_algebraMap_eq' (by
    rw [IsScalarTower.algebraMap_eq k (RatN k N) E, IsScalarTower.algebraMap_eq k (PolN k N)
      (RatN k N), ← RingHom.comp_assoc]
    rfl)
  have : Algebra.FormallyEtale (PolN k N) (RatN k N) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (PolN k N))
  have : Algebra.FormallyEtale (PolN k N) E := Algebra.FormallyEtale.comp _ (RatN k N) _
  have hl : D₁.liftKaehlerDifferential = D₂.liftKaehlerDifferential := by
    refine (ExposeII.basisKaehlerOfFormallyEtale (R := k) (S := E) (ULift.{u} (Fin N))).ext
      fun ⟨i⟩ ↦ ?_
    rw [ExposeII.basisKaehlerOfFormallyEtale_apply, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D]
    change σ (logN k N E j (coordN k N E i)) = logN k N M j (σ (coordN k N E i))
    have hc : σ (coordN k N E i) = coordN k N M i := embedding_polToM σ _
    rw [hc, logN_coordN, logN_coordN]
    by_cases hij : j = i
    · rw [ite_eq_left hij, ite_eq_left hij, hc]
    · rw [ite_eq_right hij, ite_eq_right hij, map_zero]
  ext z
  rw [← Derivation.liftKaehlerDifferential_comp_D, hl, Derivation.liftKaehlerDifferential_comp_D]

lemma embedding_logDetN (y : Fin N → E) : σ (logDetN k N E y) = logDetN k N M (σ ∘ y) := by
  have h := AlgHom.map_det σ (Matrix.of fun i j ↦ logN k N E j (y i) / y i)
  rw [logDetN, h, logDetN]
  congr 1
  ext i j
  change σ (logN k N E j (y i) / y i) = _
  rw [map_div₀, embedding_logN]
  rfl

end Embedding

section Trace

variable [IsAlgClosed k] [CharZero k] {E : Type u} [Field E] [Algebra (RatN k N) E] [Algebra k E]
  [IsScalarTower k (RatN k N) E] [FiniteDimensional (RatN k N) E]

/-- **The trace of a logarithmic form is not zero**: let `y_i` be integral over `k[x]`, dividing
`x_i`, and suppose that some valuation ring that contains `k[x]` contains all `y_i` as non-units. If
the trace of the coefficient of `dy₀/y₀ ∧ … ∧ dy_{N-1}/y_{N-1}` is a constant, this constant is not
zero. -/
theorem constant_ne_zero_of_trace_logDetN [Algebra.IsSeparable (RatN k N) E] {y : Fin N → E}
    (hy : IsAdmissible k N E y)
    (hV : ∃ V : ValuationSubring E, (∀ a, polToM k N E a ∈ V) ∧ ∀ i, y i ∈ V.nonunits) {c : k}
    (hc : Algebra.trace (RatN k N) E (logDetN k N E y) = algebraMap k (RatN k N) c) : c ≠ 0 := by
  have : CharZero (RatN k N) := charZero_of_injective_algebraMap (algebraMap k (RatN k N)).injective
  let Ω := AlgebraicClosure E
  let M := IntermediateField.normalClosure (RatN k N) E Ω
  let _ : Algebra k M := ((algebraMap (RatN k N) M).comp (algebraMap k (RatN k N))).toAlgebra
  have : IsScalarTower k (RatN k N) M := IsScalarTower.of_algebraMap_eq' rfl
  -- the embeddings
  let emb (τ : E →ₐ[RatN k N] Ω) : E →ₐ[RatN k N] M :=
    τ.codRestrict M.toSubalgebra fun x ↦ τ.fieldRange_le_normalClosure ⟨x, rfl⟩
  let τ₀ : E →ₐ[RatN k N] Ω := IsScalarTower.toAlgHom (RatN k N) E Ω
  -- the valuation ring of `M`
  obtain ⟨V, hVpol, hVy⟩ := hV
  let e : V →+* M := ((emb τ₀ : E →+* M)).comp V.subtype
  have he : Function.Injective e := (emb τ₀).injective.comp V.subtype_injective
  have hker : RingHom.ker e.rangeRestrict ≤ IsLocalRing.maximalIdeal V := by
    intro x hx
    rw [RingHom.mem_ker] at hx
    have h1 : e x = 0 := congrArg Subtype.val hx
    have h2 : x = 0 := he (h1.trans (map_zero _).symm)
    rw [h2]
    exact zero_mem _
  have hP : (Ideal.map e.rangeRestrict (IsLocalRing.maximalIdeal V)).IsPrime :=
    Ideal.map_isPrime_of_surjective e.rangeRestrict_surjective hker
  obtain ⟨V', hV'R, hV'P⟩ := exists_valuationSubring_of_prime e.range
    (Ideal.map e.rangeRestrict (IsLocalRing.maximalIdeal V))
  have hV'pol (a : PolN k N) : polToM k N M a ∈ V' := by
    rw [← embedding_polToM (emb τ₀)]
    exact hV'R _ ⟨⟨_, hVpol a⟩, rfl⟩
  have hV'y (i : Fin N) : (emb τ₀ ∘ y) i ∈ V'.nonunits := by
    obtain ⟨hi, hi'⟩ := (ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal).1 (hVy i)
    exact (hV'P (e.rangeRestrict ⟨_, hi⟩)).1 (Ideal.mem_map_of_mem _ hi')
  obtain ⟨S, sp, hconst, -, hmain⟩ := flagStatement N M (emb τ₀ ∘ y)
    (embedding_isAdmissible (emb τ₀) hy) ⟨V', hV'pol, hV'y⟩
  choose hS q hq hspq hqpos using fun τ : E →ₐ[RatN k N] Ω ↦
    hmain _ (embedding_isAdmissible (emb τ) hy)
  -- the trace as a sum
  have htr : algebraMap k M c = ∑ τ : E →ₐ[RatN k N] Ω, logDetN k N M (emb τ ∘ y) := by
    have h1 := trace_eq_sum_embeddings Ω (K := RatN k N) (x := logDetN k N E y)
    rw [hc] at h1
    apply (algebraMap M Ω).injective
    rw [map_sum]
    refine Eq.trans (Eq.trans ?_ h1) (Finset.sum_congr rfl fun τ _ ↦ ?_)
    · rw [IsScalarTower.algebraMap_apply k (RatN k N) M, ← IsScalarTower.algebraMap_apply]
    · rw [← embedding_logDetN]
      rfl
  obtain ⟨hcS, hspc⟩ := hconst c
  have hsum : (⟨algebraMap k M c, hcS⟩ : S) =
      ∑ τ : E →ₐ[RatN k N] Ω, ⟨logDetN k N M (emb τ ∘ y), hS τ⟩ := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    exact htr
  have hcq : c = ((∑ τ : E →ₐ[RatN k N] Ω, q τ : ℚ) : k) := by
    rw [← hspc, hsum, map_sum, Rat.cast_sum]
    exact Finset.sum_congr rfl fun τ _ ↦ hspq τ
  have hpos : 0 < ∑ τ : E →ₐ[RatN k N] Ω, q τ :=
    Finset.sum_pos' (fun τ _ ↦ hq τ) ⟨τ₀, Finset.mem_univ _, hqpos τ₀ rfl⟩
  rw [hcq]
  exact_mod_cast hpos.ne'

end Trace

end SGA.SGA1.ExposeXI
