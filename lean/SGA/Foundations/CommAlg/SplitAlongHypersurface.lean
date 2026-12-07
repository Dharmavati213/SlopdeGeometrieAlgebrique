/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Etale.Locus
import SGA.Foundations.CommAlg.EtaleSectionLifting
import SGA.Foundations.CommAlg.SplitCompletionEtale
import SGA.Foundations.CommAlg.TraceDualCodimOne
import StacksFrontier.RingTheory.AdicCompletion.Flat.LimitExactness

/-!
# Algebras that split along a hypersurface (SGA 4 XV 3.2, 3.3)

Let `B` be a noetherian normal domain, and `t` an element of its radical such that `B/t` is a domain. Let `E` be a finite normal
domain over `B`, of degree `n`, étale in codimension one. Suppose that there are `n` different maps `E → B/t`, and that
`E` is étale over `B` near the hypersurface `t = 0`, outside a part of depth two. Then `E` is étale over `B`.

SGA proves this with the completion of `B` and the "local Lefschetz theory" of SGA 2 X. Here is a shorter proof. Let `C` be the completion
of `B` for the powers of `t`. Each map `E → B/t` lifts to a map `E → C`: where `E` is étale there is exactly one lift, and the
rest does not matter, since `B/t` has depth two there. So we get `n` different maps `E → C`. The trace of `E` is their sum, and the trace
form of `E` is perfect, since `E` is étale in codimension one. It follows that `C ⊗ E = C^n`.

There is no hypothesis "excellent".
-/

open Module

namespace SplitAlongHypersurface

section Completion

variable {B : Type*} [CommRing B] [IsNoetherianRing B] (t : B)

/-- The completion of `B` for the powers of `t`. -/
abbrev tCompletion : Type _ := AdicCompletion (Ideal.span {t}) B

/-- The ideal of `t` in the completion is complete. -/
theorem isAdicComplete_tCompletion :
    IsAdicComplete (Ideal.span {algebraMap B (tCompletion t) t}) (tCompletion t) := by
  have h := AdicCompletion.isAdicComplete_self (Ideal.span {t}) (IsNoetherian.noetherian (Ideal.span {t}))
  rwa [Ideal.map_span, Set.image_singleton] at h

theorem ker_evalOne_tCompletion :
    RingHom.ker (AdicCompletion.evalOneₐ (Ideal.span {t})) = Ideal.span {algebraMap B (tCompletion t) t} := by
  have h := AdicCompletion.ker_evalOneₐ_eq_map (Ideal.span {t}) (IsNoetherian.noetherian (Ideal.span {t}))
  rw [Ideal.map_span, Set.image_singleton] at h
  exact h

/-- The completion modulo `t` is `B/t`. -/
noncomputable def tCompletionQuotient :
    (tCompletion t ⧸ Ideal.span {algebraMap B (tCompletion t) t}) ≃ₐ[B] B ⧸ Ideal.span {t} :=
  (Ideal.quotientEquivAlgOfEq B (ker_evalOne_tCompletion t).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (AdicCompletion.evalOneₐ_surjective (Ideal.span {t})))

theorem tCompletionQuotient_mk (c : tCompletion t) :
    tCompletionQuotient t (Ideal.Quotient.mk _ c) = AdicCompletion.evalOneₐ (Ideal.span {t}) c := rfl

/-- An element of `B` is divisible by `t` in the completion iff it is divisible by `t`. -/
theorem dvd_tCompletion_iff (x : B) :
    algebraMap B (tCompletion t) t ∣ algebraMap B (tCompletion t) x ↔ t ∣ x := by
  rw [← Ideal.mem_span_singleton, ← ker_evalOne_tCompletion, RingHom.mem_ker, ← Ideal.mem_span_singleton,
    ← Ideal.Quotient.eq_zero_iff_mem]
  exact Iff.of_eq (congrArg (· = 0) ((AdicCompletion.evalOneₐ (Ideal.span {t})).commutes x))

/-- Every element of the completion is the sum of an element of `B` and of a multiple of `t`. -/
theorem exists_dvd_sub_tCompletion (c : tCompletion t) :
    ∃ x : B, algebraMap B (tCompletion t) t ∣ c - algebraMap B (tCompletion t) x := by
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ (Ideal.span {t}) c)
  refine ⟨x, ?_⟩
  rw [← Ideal.mem_span_singleton, ← ker_evalOne_tCompletion, RingHom.mem_ker, map_sub, sub_eq_zero, ← hx]
  exact ((AdicCompletion.evalOneₐ (Ideal.span {t})).commutes x).symm

theorem flat_tCompletion (ht : t ∈ Ring.jacobson B) : Module.FaithfullyFlat B (tCompletion t) :=
  AdicCompletion.faithfullyFlat_of_le_ringJacobson _ ((Ideal.span_singleton_le_iff_mem _).2 ht)

/-- A regular `t` stays regular in the completion. -/
theorem eq_zero_of_mul_tCompletion (ht : t ∈ Ring.jacobson B) (hreg : ∀ x : B, t * x = 0 → x = 0)
    (c : tCompletion t) (h : algebraMap B (tCompletion t) t * c = 0) : c = 0 := by
  have := flat_tCompletion t ht
  have h1 : IsSMulRegular B t := fun x y hxy => by
    rw [← sub_eq_zero]
    refine hreg _ ?_
    rw [mul_sub, sub_eq_zero]
    exact hxy
  have h2 : IsSMulRegular (tCompletion t) t := IsSMulRegular.of_flat (S := tCompletion t) h1 |> fun h3 => by
    intro x y hxy
    refine h3 ?_
    change algebraMap B (tCompletion t) t * x = algebraMap B (tCompletion t) t * y
    rw [← Algebra.smul_def, ← Algebra.smul_def]
    exact hxy
  refine h2 ?_
  change t • c = t • 0
  rw [Algebra.smul_def, h, smul_zero]

/-- If `B/t` is a domain and `t` is regular, the completion is a domain. -/
theorem isDomain_tCompletion (ht : t ∈ Ring.jacobson B) (hreg : ∀ x : B, t * x = 0 → x = 0)
    [hp : (Ideal.span {t}).IsPrime] : IsDomain (tCompletion t) := by
  let t' := algebraMap B (tCompletion t) t
  have hcomp := isAdicComplete_tCompletion t
  have hprime : (Ideal.span {t'}).IsPrime := by
    rw [← ker_evalOne_tCompletion]
    exact RingHom.ker_isPrime _
  have hpow : ∀ (n : ℕ) (c : tCompletion t), t' ^ n * c = 0 → c = 0 := by
    intro n
    induction n with
    | zero => intro c h; simpa using h
    | succ n ih =>
      intro c h
      refine ih c (eq_zero_of_mul_tCompletion t ht hreg _ ?_)
      rw [← mul_assoc, ← pow_succ']
      exact h
  have hfac : ∀ c : tCompletion t, c ≠ 0 → ∃ (n : ℕ) (d : tCompletion t), c = t' ^ n * d ∧ ¬ t' ∣ d := by
    intro c hc
    have h1 : ∃ n, ¬ t' ^ n ∣ c := by
      by_contra hcon
      push Not at hcon
      refine hc (hcomp.haus c fun n => ?_)
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact hcon n
    classical
    obtain ⟨n, hn⟩ : ∃ n, Nat.find h1 = n + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h0 => Nat.find_spec h1 ?_
      rw [h0, pow_zero]
      exact one_dvd c
    have h2 : t' ^ n ∣ c := not_not.1 (Nat.find_min h1 (by omega))
    obtain ⟨d, rfl⟩ := h2
    refine ⟨n, d, rfl, fun hd => Nat.find_spec h1 ?_⟩
    rw [hn, pow_succ]
    exact mul_dvd_mul_left _ hd
  have hnt : Nontrivial (tCompletion t) := by
    refine ⟨0, 1, fun h01 => hprime.ne_top ?_⟩
    rw [Ideal.eq_top_iff_one, ← h01]
    exact Ideal.zero_mem _
  have : NoZeroDivisors (tCompletion t) := ⟨fun {x y} hxy => by
    by_contra hcon
    push Not at hcon
    obtain ⟨n, d, hd, hd'⟩ := hfac x hcon.1
    obtain ⟨m, e, he, he'⟩ := hfac y hcon.2
    have h1 : d * e = 0 := by
      refine hpow n _ (hpow m _ ?_)
      rw [hd, he] at hxy
      rw [← hxy]
      ring
    have h2 : d * e ∈ Ideal.span {t'} := by rw [h1]; exact Ideal.zero_mem _
    rcases hprime.mem_or_mem h2 with h3 | h3
    · exact hd' (Ideal.mem_span_singleton.1 h3)
    · exact he' (Ideal.mem_span_singleton.1 h3)⟩
  exact NoZeroDivisors.to_isDomain _

end Completion

section Trace

variable {B E C K L : Type*} [CommRing B] [CommRing E] [CommRing C] [Algebra B E] [Algebra B C] [IsDomain B] [IsDomain E]
  [IsDomain C] [FaithfulSMul B E] [Algebra.IsAlgebraic B E] [Field K] [Field L] [Algebra B K] [IsFractionRing B K]
  [Algebra E L] [IsFractionRing E L] [Algebra K L] [Algebra B L] [IsScalarTower B K L] [IsScalarTower B E L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]

omit [IsDomain B] in
/-- If there are as many maps `τ j : E → C` as the degree, then the trace is their sum. -/
theorem trace_eq_sum_of_card (hBC : Function.Injective (algebraMap B C)) {ι : Type*} [Fintype ι] (τ : ι → E →ₐ[B] C)
    (hτ : Function.Injective τ) (hcard : Fintype.card ι = finrank K L) (x : E) (y : B)
    (hy : algebraMap B K y = Algebra.trace K L (algebraMap E L x)) : algebraMap B C y = ∑ j, τ j x := by
  classical
  let Ω := AlgebraicClosure (FractionRing C)
  have hCΩ : Function.Injective (algebraMap C Ω) := by
    rw [IsScalarTower.algebraMap_eq C (FractionRing C) Ω]
    exact (algebraMap (FractionRing C) Ω).injective.comp (IsFractionRing.injective C _)
  have hBΩ : Function.Injective ((algebraMap C Ω).comp (algebraMap B C)) := hCΩ.comp hBC
  let : Algebra K Ω := (IsFractionRing.lift hBΩ).toAlgebra
  have hKΩ : ∀ b : B, algebraMap K Ω (algebraMap B K b) = algebraMap C Ω (algebraMap B C b) :=
    fun b => IsFractionRing.lift_algebraMap hBΩ b
  -- each `τ j` extends to `L`
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid E (nonZeroDivisors B)) L := inferInstance
  have hunit : ∀ (j : ι) (z : Algebra.algebraMapSubmonoid E (nonZeroDivisors B)),
      IsUnit (((algebraMap C Ω).comp (τ j : E →+* C)) z) := by
    rintro j ⟨_, r, hr, rfl⟩
    have h1 : ((algebraMap C Ω).comp (τ j : E →+* C)) (algebraMap B E r) = algebraMap K Ω (algebraMap B K r) := by
      rw [hKΩ]
      exact congrArg (algebraMap C Ω) ((τ j).commutes r)
    rw [h1]
    refine IsUnit.map _ (IsLocalization.map_units K (⟨r, hr⟩ : nonZeroDivisors B))
  let ρ' : ι → L →+* Ω := fun j => IsLocalization.lift (hunit j)
  have hρ' : ∀ (j : ι) (e : E), ρ' j (algebraMap E L e) = algebraMap C Ω (τ j e) := fun j e =>
    IsLocalization.lift_eq (hunit j) e
  let ρ : ι → L →ₐ[K] Ω := fun j =>
    { ρ' j with
      commutes' := fun k => by
        have h1 : (ρ' j).comp (algebraMap K L) = algebraMap K Ω := by
          refine IsLocalization.ringHom_ext (nonZeroDivisors B) (RingHom.ext fun b => ?_)
          change ρ' j (algebraMap K L (algebraMap B K b)) = algebraMap K Ω (algebraMap B K b)
          rw [← IsScalarTower.algebraMap_apply B K L, IsScalarTower.algebraMap_apply B E L, hρ', hKΩ, (τ j).commutes]
        exact RingHom.congr_fun h1 k }
  have hρ : ∀ (j : ι) (e : E), ρ j (algebraMap E L e) = algebraMap C Ω (τ j e) := hρ'
  have hinj : Function.Injective ρ := by
    intro i j hij
    refine hτ (AlgHom.ext fun e => hCΩ ?_)
    rw [← hρ, ← hρ, hij]
  have hbij : Function.Bijective ρ :=
    (Fintype.bijective_iff_injective_and_card ρ).2 ⟨hinj, by rw [hcard, AlgHom.card]⟩
  refine hCΩ ?_
  rw [← hKΩ, hy, trace_eq_sum_embeddings Ω, map_sum, ← Equiv.sum_comp (Equiv.ofBijective ρ hbij)]
  exact Finset.sum_congr rfl fun j _ => hρ j x

end Trace

variable {B E : Type*} [CommRing B] [CommRing E] [Algebra B E] [IsDomain B] [IsDomain E] [IsNoetherianRing B]
  [Module.Finite B E] [Module.IsTorsionFree B E] [IsIntegrallyClosed B] [IsIntegrallyClosed E]

/-- A form of SGA 4 XV.3.3. Let `B` be a noetherian normal domain, `t ≠ 0` an element of its radical such that `B/t` is a domain, and `E` a
finite normal domain over `B`, with separable fraction fields, étale over `B` at all primes of height one. Let `a, b` be a regular
sequence on `B/t` such that `E` is étale over `B` where `a` or `b` is invertible. If there are as many maps `E → B/t` as the degree of
`E` over `B`, then `E` is étale over `B`.

Differences from SGA: `B` need not be excellent or local. In SGA, `B` is local of dimension at least `3`, and `E/t` is completely
decomposed outside the closed point; then `E` is étale in codimension one. Here this is a hypothesis. Elements `a, b` exist if `B/t` is
normal, see `etale_of_split_along_normal`. -/
theorem etale_of_split_along (K L : Type*) [Field K] [Field L] [Algebra B K] [IsFractionRing B K] [Algebra E L] [IsFractionRing E L]
    [Algebra K L] [Algebra B L] [IsScalarTower B K L] [IsScalarTower B E L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (h1 : ∀ P : Ideal B, P.IsPrime → P.height = 1 →
      ∃ f ∉ P, Algebra.FormallyEtale B (Localization.Away (algebraMap B E f)))
    (t : B) (ht : t ∈ Ring.jacobson B) (ht0 : t ≠ 0) [hp : (Ideal.span {t}).IsPrime]
    (a b : B) (ha : ¬ t ∣ a) (hb : ¬ t ∣ b) (hab : ∀ x y : B, t ∣ b * x - a * y → ∃ z, t ∣ x - a * z)
    [Algebra.FormallyEtale B (Localization.Away (algebraMap B E a))]
    [Algebra.FormallyEtale B (Localization.Away (algebraMap B E b))]
    {ι : Type*} [Fintype ι] (σ : ι → E →ₐ[B] B ⧸ Ideal.span {t}) (hσ : Function.Injective σ)
    (hcard : Fintype.card ι = finrank K L) : Algebra.Etale B E := by
  let C := tCompletion t
  let t' := algebraMap B C t
  have hreg : ∀ x : B, t * x = 0 → x = 0 := fun x hx => (mul_eq_zero.1 hx).resolve_left ht0
  have hff : Module.FaithfullyFlat B C := flat_tCompletion t ht
  have hdom : IsDomain C := isDomain_tCompletion t ht hreg
  have hcomp : IsAdicComplete (Ideal.span {t'}) C := isAdicComplete_tCompletion t
  have hprime : Prime t := (Ideal.span_singleton_prime ht0).1 hp
  -- the hypotheses on `a` and `b`, in the completion
  have htrans : ∀ c : B, ¬ t ∣ c → ∀ x : C, t' ∣ algebraMap B C c * x → t' ∣ x := by
    intro c hc x hx
    obtain ⟨x₀, hx₀⟩ := exists_dvd_sub_tCompletion t x
    have h2 : t' ∣ algebraMap B C (c * x₀) := by
      rw [map_mul]
      have h3 := dvd_sub hx (hx₀.mul_left (algebraMap B C c))
      rwa [mul_sub, sub_sub_cancel] at h3
    have h3 : t' ∣ algebraMap B C x₀ :=
      (dvd_tCompletion_iff t x₀).2 ((hprime.dvd_or_dvd ((dvd_tCompletion_iff t _).1 h2)).resolve_left hc)
    have h4 := dvd_add hx₀ h3
    rwa [sub_add_cancel] at h4
  have habC : ∀ x y : C, t' ∣ algebraMap B C b * x - algebraMap B C a * y → ∃ z, t' ∣ x - algebraMap B C a * z := by
    intro x y hxy
    obtain ⟨x₀, hx₀⟩ := exists_dvd_sub_tCompletion t x
    obtain ⟨y₀, hy₀⟩ := exists_dvd_sub_tCompletion t y
    have h2 : t' ∣ algebraMap B C (b * x₀ - a * y₀) := by
      have h3 := dvd_add (dvd_sub hxy (hx₀.mul_left (algebraMap B C b))) (hy₀.mul_left (algebraMap B C a))
      rw [map_sub, map_mul, map_mul]
      convert! h3 using 1
      ring
    obtain ⟨z, hz⟩ := hab x₀ y₀ ((dvd_tCompletion_iff t _).1 h2)
    refine ⟨algebraMap B C z, ?_⟩
    have h3 := dvd_add hx₀ ((dvd_tCompletion_iff t _).2 hz)
    rw [map_sub, map_mul] at h3
    convert! h3 using 1
    ring
  -- lift the maps
  have hlift : ∀ j, ∃ τ : E →ₐ[B] C, (Ideal.Quotient.mkₐ B (Ideal.span {t'})).comp τ =
      ((tCompletionQuotient t).symm.toAlgHom).comp (σ j) := fun j =>
    Algebra.exists_algHom_lift_of_isAdicComplete (a := a) (b := b) (t := t')
      (eq_zero_of_mul_tCompletion t ht hreg) (htrans a ha) (htrans b hb) habC _
  choose τ hτ using hlift
  have hτinj : Function.Injective τ := by
    intro i j hij
    refine hσ (AlgHom.ext fun e => (tCompletionQuotient t).symm.injective ?_)
    have e1 := AlgHom.congr_fun (hτ i) e
    have e2 := AlgHom.congr_fun (hτ j) e
    rw [hij] at e1
    exact e1.symm.trans e2
  -- conclude with the trace form
  have : FaithfulSMul B E := inferInstance
  have : Algebra.IsAlgebraic B E := inferInstance
  have : Module.FinitePresentation B E := Module.finitePresentation_of_finite B E
  have hBC : Function.Injective (algebraMap B C) := FaithfulSMul.algebraMap_injective B C
  refine Algebra.etale_of_trace_eq_sum (C := C) (Algebra.intTrace B E)
    (Algebra.bijective_intTrace_of_etale_codimOne K L h1) τ hτinj fun x => ?_
  exact trace_eq_sum_of_card (K := K) (L := L) hBC τ hτinj hcard x _ (Algebra.algebraMap_intTrace x)

/-- The elements `f` of `B` such that `E` is étale over `B` where `f` is invertible form an ideal. -/
theorem exists_ideal_etale (B E : Type*) [CommRing B] [CommRing E] [Algebra B E] [Algebra.FinitePresentation B E] :
    ∃ I : Ideal B, ∀ f, f ∈ I ↔ Algebra.FormallyEtale B (Localization.Away (algebraMap B E f)) := by
  refine ⟨(PrimeSpectrum.vanishingIdeal (Algebra.etaleLocus B E)ᶜ).comap (algebraMap B E), fun f => ?_⟩
  rw [Ideal.mem_comap, PrimeSpectrum.mem_vanishingIdeal, ← Algebra.basicOpen_subset_etaleLocus_iff]
  constructor
  · intro h x hx
    by_contra hx'
    exact hx (h x hx')
  · intro h x hx
    by_contra hx'
    exact hx (h hx')

/-- SGA 4 XV.3.2. Let `B` be a noetherian normal domain, and `t ≠ 0` an element of its radical such that `B/t` is a normal domain. Let `E` be a
finite normal domain over `B`, of degree `n`, with separable fraction fields, such that

* (i) there are `n` different maps from `E` to the fraction field of `B/t`;
* (ii) `E` is étale over `B` at the points of codimension `≤ 1` of `Spec (B/t)`;
* (iii) `E` is étale over `B` at the points of codimension one of `Spec B`.

Then `E` is étale over `B`.

Differences from SGA: SGA takes `B` local and excellent; then (iii) follows from the other hypotheses. Here `B` is any noetherian normal domain with
`t` in its radical. (i) is what SGA calls "completely decomposed at the generic point of `Spec (B/t)`". The fraction fields are separable by (ii) in
SGA. -/
theorem etale_of_split_along_normal (K L : Type*) [Field K] [Field L] [Algebra B K] [IsFractionRing B K] [Algebra E L]
    [IsFractionRing E L] [Algebra K L] [Algebra B L] [IsScalarTower B K L] [IsScalarTower B E L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] (t : B) (ht : t ∈ Ring.jacobson B) (ht0 : t ≠ 0) [hp : (Ideal.span {t}).IsPrime]
    [IsIntegrallyClosed (B ⧸ Ideal.span {t})] (F : Type*) [Field F] [Algebra (B ⧸ Ideal.span {t}) F]
    [IsFractionRing (B ⧸ Ideal.span {t}) F] [Algebra B F] [IsScalarTower B (B ⧸ Ideal.span {t}) F]
    {ι : Type*} [Fintype ι] (σ : ι → E →ₐ[B] F) (hσ : Function.Injective σ) (hcard : Fintype.card ι = finrank K L)
    (h2 : ∀ P : Ideal (B ⧸ Ideal.span {t}), P.IsPrime → P.height ≤ 1 →
      ∃ f : B, Ideal.Quotient.mk _ f ∉ P ∧ Algebra.FormallyEtale B (Localization.Away (algebraMap B E f)))
    (h3 : ∀ P : Ideal B, P.IsPrime → P.height = 1 →
      ∃ f ∉ P, Algebra.FormallyEtale B (Localization.Away (algebraMap B E f))) :
    Algebra.Etale B E := by
  let R := B ⧸ Ideal.span {t}
  have hdomR : IsDomain R := Ideal.Quotient.isDomain _
  have : Algebra.FinitePresentation B E := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have hzero : ∀ x : B, Ideal.Quotient.mk (Ideal.span {t}) x = 0 ↔ t ∣ x := fun x => by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  obtain ⟨I, hI⟩ := exists_ideal_etale B E
  -- the element `a`
  obtain ⟨a, ha, hae⟩ := h2 ⊥ Ideal.isPrime_bot (by simp)
  have hat : ¬ t ∣ a := fun h => ha (by rw [(hzero a).2 h]; exact Ideal.zero_mem _)
  have ha0 : Ideal.Quotient.mk (Ideal.span {t}) a ≠ 0 := fun h => hat ((hzero a).1 h)
  -- the element `b`, which avoids the primes associated to `(t, a)` and is prime to `t`
  let A : Set (Ideal R) := associatedPrimes R (R ⧸ Ideal.span {Ideal.Quotient.mk (Ideal.span {t}) a})
  have hAfin : A.Finite := associatedPrimes.finite R _
  have hA : ∀ P ∈ insert ⊥ A, P.IsPrime ∧ P.height ≤ 1 := by
    rintro P (rfl | hP)
    · exact ⟨Ideal.isPrime_bot, by simp⟩
    · exact ⟨hP.isPrime, (IsIntegrallyClosed.height_eq_one_of_mem_associatedPrimes ha0 hP).le⟩
  have hfin : (insert ⊥ A).Finite := hAfin.insert ⊥
  have hb : ∃ b ∈ I, ∀ P ∈ insert ⊥ A, Ideal.Quotient.mk (Ideal.span {t}) b ∉ P := by
    by_contra hcon
    push Not at hcon
    have hsub : (I : Set B) ⊆ ⋃ P ∈ ((hfin.toFinset : Finset (Ideal R)) : Set (Ideal R)),
        ((P.comap (Ideal.Quotient.mk (Ideal.span {t})) : Ideal B) : Set B) := by
      intro b hbI
      obtain ⟨P, hP, hbP⟩ := hcon b hbI
      simp only [Set.mem_iUnion]
      exact ⟨P, by simpa using hP, hbP⟩
    obtain ⟨P, hP, hle⟩ := (Ideal.subset_union_prime (R := B) ⊥ ⊥ fun P hP _ _ =>
      Ideal.comap_isPrime (H := (hA P (by simpa using hP)).1) (Ideal.Quotient.mk (Ideal.span {t})) P).1 hsub
    have hP' : P ∈ insert ⊥ A := by simpa using hP
    obtain ⟨f, hf, hfe⟩ := h2 P (hA P hP').1 (hA P hP').2
    exact hf (hle ((hI f).2 hfe))
  obtain ⟨b, hbI, hb⟩ := hb
  have hbe := (hI b).1 hbI
  have hbt : ¬ t ∣ b := fun h => hb ⊥ (Set.mem_insert _ _) (by rw [(hzero b).2 h]; exact Ideal.zero_mem _)
  have hab : ∀ x y : B, t ∣ b * x - a * y → ∃ z, t ∣ x - a * z := by
    intro x y hxy
    let m := Ideal.Quotient.mk (Ideal.span {t})
    have e1 : m b * m x = m a * m y := by
      rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
      exact (hzero _).2 hxy
    have hreg : IsSMulRegular (R ⧸ Ideal.span {m a}) (m b) := by
      have hmem : m b ∈ (⋃ P ∈ associatedPrimes R (R ⧸ Ideal.span {m a}), (P : Set R))ᶜ := by
        simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
        exact fun P hP => hb P (Set.mem_insert_of_mem _ hP)
      rw [biUnion_associatedPrimes_eq_compl_regular R (R ⧸ Ideal.span {m a}), compl_compl] at hmem
      exact hmem
    have e2 : Ideal.Quotient.mk (Ideal.span {m a}) (m x) = 0 := by
      refine hreg ?_
      change m b • Ideal.Quotient.mk (Ideal.span {m a}) (m x) = m b • 0
      rw [smul_zero, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, e1, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at e2
    obtain ⟨w, hw⟩ := e2
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective w
    refine ⟨z, (hzero _).1 ?_⟩
    rw [map_sub, map_mul, sub_eq_zero]
    exact hw
  -- the maps go to `B/t`
  have hrange : ∀ j e, σ j e ∈ (IsScalarTower.toAlgHom B R F).range := by
    intro j e
    have h4 : IsIntegral R (σ j e) := ((Algebra.IsIntegral.isIntegral (R := B) e).map (σ j)).tower_top
    obtain ⟨r, hr⟩ := (IsIntegrallyClosed.isIntegral_iff (R := R) (K := F)).1 h4
    exact ⟨r, hr⟩
  have hRF : Function.Injective (IsScalarTower.toAlgHom B R F) := IsFractionRing.injective R F
  let e0 := AlgEquiv.ofInjective (IsScalarTower.toAlgHom B R F) hRF
  let σ' : ι → E →ₐ[B] R := fun j => e0.symm.toAlgHom.comp ((σ j).codRestrict _ (hrange j))
  have hσ' : ∀ j e, algebraMap R F (σ' j e) = σ j e := fun j e =>
    congrArg Subtype.val (e0.apply_symm_apply ⟨σ j e, hrange j e⟩)
  have hinj : Function.Injective σ' := by
    intro i j hij
    refine hσ (AlgHom.ext fun e => ?_)
    rw [← hσ', ← hσ', hij]
  exact etale_of_split_along K L h3 t ht ht0 a b hat hbt hab σ' hinj hcard

end SplitAlongHypersurface
