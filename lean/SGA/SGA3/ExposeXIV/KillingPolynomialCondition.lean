/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXIV.RegularLocus
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.LocalProperties.Basic


/-!
# SGA 3, Exposé XIV, 2.9 (C₃) ⇒ (C₂), and (C₀) ⇒ (C₃) for a reduced base, over an affine base

Condition (C₃) of 2.9 asks that, locally, the Killing polynomial of `L` be
`t ^ r (t ^ (n - r) + c₁ t ^ (n - r - 1) + ⋯ + c_{n-r})` with `c_{n-r}(s) ≠ 0` at every point.
Over `Spec A` with `L` free with basis `b`, the Killing polynomial is Mathlib's `polyCharpoly`;
`rank_eq_and_isRegularSection_of_polyCharpoly` shows that every fibre then has rank `r` and that,
over every `A'`, every quasi-regular section of `A' ⊗ L` is regular: this is (C₂).

The proof is SGA's argument made explicit. For a quasi-regular `a`, the coefficient of index `r`
of `charpoly(ad a)` is nonzero at every point, so it is a unit; the lower ones vanish. So
`charpoly(ad a) = X ^ r Q` with `Q(0)` a unit, `X ^ r` and `Q` are coprime, and by Cayley–Hamilton
`L = ker ad(a) ^ r ⊕ ker Q(ad a)` (`exists_isIdempotentElem_of_charpoly`). The first factor is
`Nil(a)`, and `ad(a)` is bijective on the second; by 2.6 `a` is regular
(`isRegularSection_of_coeff_charpoly`).

Also **(C₀) ⇒ (C₃) for a reduced base** (`polyCharpoly_of_rank_eq`), so that over a reduced base
with `L` free, constant rank implies (C₂) (`isRegularSection_of_isReduced`).

**2.15 b)** (`conditionC3_iff_forall_quotient`): over a noetherian base, (C₃) (`ConditionC3`) holds
if and only if it holds over the artinian quotients `A_p / m ^ (n + 1)` of the local rings: the low
coefficients by Krull's intersection theorem, the condition on `c_{n-r}` at `n = 0`.
-/

universe u

open TensorProduct Polynomial

namespace SGA.SGA3.ExposeXIV

/-- If the characteristic polynomial of an endomorphism `f` of a finite free module is
`X ^ r * Q` with `Q(0)` a unit, then `M = ker f ^ r ⊕ ker Q(f)`. The projection `π` onto the first
factor has range the elements killed by a power of `f`, and `f` induces an automorphism of the
second factor (`idempotentQuotMap π f` is bijective). -/
lemma exists_isIdempotentElem_of_charpoly {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Free R M] [Module.Finite R M] (f : Module.End R M) {r : ℕ}
    (hlow : ∀ i < r, f.charpoly.coeff i = 0) (hr : IsUnit (f.charpoly.coeff r)) :
    ∃ π : Module.End R M, IsIdempotentElem π ∧
      (∀ x, x ∈ LinearMap.range π ↔ ∃ n, (f ^ n) x = 0) ∧
      Function.Bijective (idempotentQuotMap π f) := by
  obtain ⟨Q, hQ⟩ := Polynomial.X_pow_dvd_iff.2 hlow
  have hQ0 : IsUnit (Q.coeff 0) := by
    have h := Polynomial.coeff_X_pow_mul Q r 0
    rw [zero_add] at h
    rwa [hQ, h] at hr
  obtain ⟨u, hu⟩ := hQ0
  obtain ⟨R1, hR1⟩ := Polynomial.X_dvd_sub_C (p := Q)
  rw [← hu] at hR1
  have hinv : C (↑u⁻¹ : R) * C (↑u : R) = 1 := by rw [← C_mul, Units.inv_mul, C_1]
  have hcop : IsCoprime (X : R[X]) Q :=
    ⟨-C (↑u⁻¹ : R) * R1, C (↑u⁻¹ : R), by linear_combination C (↑u⁻¹ : R) * hR1 + hinv⟩
  have hCH : aeval f (X ^ r * Q) = 0 := by rw [← hQ, LinearMap.aeval_self_charpoly]
  set K₁ := LinearMap.ker (aeval f (X ^ r : R[X]))
  set K₂ := LinearMap.ker (aeval f Q)
  have hsup : K₁ ⊔ K₂ = ⊤ := by
    rw [sup_ker_aeval_eq_ker_aeval_mul_of_coprime f hcop.pow_left, hCH, LinearMap.ker_zero]
  have hcompl : IsCompl K₁ K₂ :=
    ⟨disjoint_ker_aeval_of_isCoprime f hcop.pow_left, codisjoint_iff.2 hsup⟩
  have hK₁ (x : M) : x ∈ K₁ ↔ (f ^ r) x = 0 := by
    rw [LinearMap.mem_ker, map_pow, aeval_X]
  let π := K₁.projection K₂ hcompl
  have hπ₁ (x : M) (hx : x ∈ K₁) : π x = x := K₁.projection_apply_left hcompl ⟨x, hx⟩
  have hπ₂ (x : M) (hx : x ∈ K₂) : π x = 0 := K₁.projection_apply_right hcompl ⟨x, hx⟩
  refine ⟨π, Submodule.isIdempotentElem_projection hcompl, fun x ↦ ?_, ?_⟩
  · rw [Submodule.range_projection, hK₁]
    refine ⟨fun hx ↦ ⟨r, hx⟩, fun ⟨n, hn⟩ ↦ ?_⟩
    -- `y = f ^ r x` is killed by `Q(f)` and by `f ^ n`
    set y := (f ^ r) x
    have hfr : f ^ r = aeval f (X ^ r : R[X]) := by rw [map_pow, aeval_X]
    have hyQ : y ∈ K₂ := by
      rw [LinearMap.mem_ker, show y = (f ^ r) x from rfl, hfr, ← Module.End.mul_apply, ← map_mul,
        mul_comm, hCH, LinearMap.zero_apply]
    have hyn : y ∈ LinearMap.ker (aeval f (X ^ n : R[X])) := by
      rw [LinearMap.mem_ker, map_pow, aeval_X, ← Module.End.mul_apply, ← pow_add, add_comm,
        pow_add, Module.End.mul_apply, hn, map_zero]
    exact Submodule.disjoint_def.1 (disjoint_ker_aeval_of_isCoprime f (hcop.pow_left (m := n)))
      y hyn hyQ
  · refine OrzechProperty.bijective_of_surjective_endomorphism _ fun y ↦ ?_
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ :=
      Submodule.mem_sup.1 (show y ∈ K₁ ⊔ K₂ by rw [hsup]; trivial)
    -- `Q = u + X R1`, so on `K₂` the inverse of `f` is `-u⁻¹ R1(f)`
    set z := -((↑u⁻¹ : R) • aeval f R1 y₂)
    have hz : z ∈ K₂ := by
      rw [LinearMap.mem_ker, map_neg, map_smul, ← Module.End.mul_apply, ← map_mul, mul_comm,
        map_mul, Module.End.mul_apply, LinearMap.mem_ker.1 hy₂, map_zero, smul_zero, neg_zero]
    have hfz : f z = y₂ := by
      have h := congrArg (fun p ↦ aeval f p y₂) hR1
      simp only [map_sub, aeval_C, map_mul, aeval_X, LinearMap.sub_apply, Module.End.mul_apply,
        LinearMap.mem_ker.1 hy₂, Module.algebraMap_end_apply] at h
      rw [map_neg, map_smul, ← h, zero_sub, smul_neg, neg_neg, smul_smul, Units.inv_mul,
        one_smul]
    refine ⟨y₁ + z, ?_⟩
    have h1 : π (y₁ + z) = y₁ := by rw [map_add, hπ₁ y₁ hy₁, hπ₂ z hz, add_zero]
    simp only [idempotentQuotMap, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, h1, add_sub_cancel_left, hfz, hπ₂ y₂ hy₂, sub_zero]
    exact add_comm y₂ y₁


attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [CommRing A] {L : Type u} [LieRing L] [LieAlgebra A L]

/-- Let `L` be finite free over `A`, with fibres of constant rank `r`, and `a` a quasi-regular
section such that the coefficients of index `< r` of the characteristic polynomial of `ad(a)`
vanish. Then `a` is a regular section: `Nil(a) = ker ad(a) ^ r` is a direct summand, with a
complement on which `ad(a)` is bijective (2.6). -/
theorem isRegularSection_of_coeff_charpoly [Module.Free A L] [Module.Finite A L] {a : L}
    (ha : IsQuasiRegular A a) {r : ℕ}
    (hrank : ∀ s : PrimeSpectrum A,
      LieAlgebra.rank s.asIdeal.ResidueField (s.asIdeal.ResidueField ⊗[A] L) = r)
    (hlow : ∀ i < r, (LieAlgebra.ad A L a).charpoly.coeff i = 0) :
    IsRegularSection A a := by
  have hunit : IsUnit ((LieAlgebra.ad A L a).charpoly.coeff r) := by
    by_contra h
    obtain ⟨m, hm, hmem⟩ := exists_max_ideal_of_mem_nonunits h
    have := (isRegular_fibre_iff_coeff_notMem ⟨m, hm.isPrime⟩ a).1 (ha ⟨m, hm.isPrime⟩)
    rw [hrank] at this
    exact this hmem
  obtain ⟨π, hπ, hrange, hbij⟩ := exists_isIdempotentElem_of_charpoly _ hlow hunit
  refine (isRegularSection_iff ha).2 ⟨π, hπ, ?_, hbij⟩
  ext x
  rw [hrange, LieSubalgebra.mem_toSubmodule, ExposeXIII.mem_nil_iff]

/-- The adjoint representation of `A' ⊗ L` is the base change of that of `L`. -/
lemma ad_baseChange_eq (A' : Type u) [CommRing A'] [Algebra A A'] :
    (LieModule.toEnd A' (A' ⊗[A] L) (A' ⊗[A] L)).toLinearMap =
      LinearMap.tensorProduct A A' L L ∘ₗ (LieModule.toEnd A L L).toLinearMap.baseChange A' := by
  refine TensorProduct.AlgebraTensorModule.ext fun c x ↦ ?_
  have h : c ⊗ₜ[A] x = c • ((1 : A') ⊗ₜ[A] x) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.baseChange_tmul,
    LinearMap.tensorProduct_apply, LieHom.coe_toLinearMap]
  rw [h, map_smul, LieModule.toEnd_baseChange]
  rfl

/-- The Killing polynomial of `A' ⊗ L`, in the basis deduced from `b`, is that of `L` with its
coefficients mapped to `A'`. -/
lemma polyCharpoly_toEnd_baseChange [Module.Free A L] [Module.Finite A L] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι A L) (A' : Type u) [CommRing A'] [Algebra A A'] :
    LinearMap.polyCharpoly (LieModule.toEnd A' (A' ⊗[A] L) (A' ⊗[A] L)).toLinearMap
        (Algebra.TensorProduct.basis A' b) =
      (LinearMap.polyCharpoly (LieModule.toEnd A L L).toLinearMap b).map
        (MvPolynomial.map (algebraMap A A')) := by
  rw [ad_baseChange_eq, LinearMap.polyCharpoly_baseChange]

/-- The rank of the fibre `L(s)` is the trailing degree of the Killing polynomial at `s`. -/
lemma rank_fibre_eq_natTrailingDegree [Module.Free A L] [Module.Finite A L] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι A L) (s : PrimeSpectrum A) :
    LieAlgebra.rank s.asIdeal.ResidueField (s.asIdeal.ResidueField ⊗[A] L) =
      ((LinearMap.polyCharpoly (LieModule.toEnd A L L).toLinearMap b).map
        (MvPolynomial.map (algebraMap A s.asIdeal.ResidueField))).natTrailingDegree := by
  rw [LieAlgebra.rank, LieModule.rank, LinearMap.nilRank_eq_polyCharpoly_natTrailingDegree _
    (Algebra.TensorProduct.basis s.asIdeal.ResidueField b), polyCharpoly_toEnd_baseChange]

/-- **XIV 2.9, (C₃) ⇒ (C₂)** over an affine base on which `L` is free, with basis `b`. Suppose
the Killing polynomial of `L` (`polyCharpoly`, a polynomial over the symmetric algebra of the dual)
is `t ^ r (t ^ (n - r) + ⋯ + c_{n-r})`, where `c_{n-r}(s) ≠ 0` for every point `s`. Then every
fibre `L(s)` has rank `r` (so (C₀) holds), and for every `A'` over `A`, every quasi-regular section
of `A' ⊗ L` is regular. -/
theorem rank_eq_and_isRegularSection_of_polyCharpoly [Module.Free A L] [Module.Finite A L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι A L) {r : ℕ}
    (hlow : ∀ i < r, (LinearMap.polyCharpoly (LieModule.toEnd A L L).toLinearMap b).coeff i = 0)
    (hc : ∀ s : PrimeSpectrum A, MvPolynomial.map (algebraMap A s.asIdeal.ResidueField)
      ((LinearMap.polyCharpoly (LieModule.toEnd A L L).toLinearMap b).coeff r) ≠ 0) :
    (∀ s : PrimeSpectrum A,
      LieAlgebra.rank s.asIdeal.ResidueField (s.asIdeal.ResidueField ⊗[A] L) = r) ∧
    ∀ (A' : Type u) [CommRing A'] [Algebra A A'] (a : A' ⊗[A] L),
      IsQuasiRegular A' a → IsRegularSection A' a := by
  set P := LinearMap.polyCharpoly (LieModule.toEnd A L L).toLinearMap b
  have hrank (s : PrimeSpectrum A) :
      LieAlgebra.rank s.asIdeal.ResidueField (s.asIdeal.ResidueField ⊗[A] L) = r := by
    rw [rank_fibre_eq_natTrailingDegree b]
    have hr : (P.map (MvPolynomial.map (algebraMap A s.asIdeal.ResidueField))).coeff r ≠ 0 := by
      rw [Polynomial.coeff_map]
      exact hc s
    refine le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero hr)
      (Polynomial.le_natTrailingDegree (fun h ↦ hr (by rw [h, Polynomial.coeff_zero]))
        fun i hi ↦ ?_)
    rw [Polynomial.coeff_map, hlow i hi, map_zero]
  refine ⟨hrank, fun A' _ _ a ha ↦ ?_⟩
  refine isRegularSection_of_coeff_charpoly ha (r := r) (fun q ↦ ?_) fun i hi ↦ ?_
  · rw [rank_fibre_baseChange A' q]
    exact hrank ⟨q.asIdeal.comap (algebraMap A A'), Ideal.IsPrime.comap _⟩
  · have h := LinearMap.polyCharpoly_coeff_eval
      (LieModule.toEnd A' (A' ⊗[A] L) (A' ⊗[A] L)).toLinearMap
      (Algebra.TensorProduct.basis A' b) a i
    rw [polyCharpoly_toEnd_baseChange, Polynomial.coeff_map, hlow i hi, map_zero, map_zero] at h
    exact h.symm


/-- **XIV 2.9, (C₀) ⇒ (C₃)** for a reduced base: if `A` is reduced, `L` is free with basis `b`, and
every fibre `L(s)` has rank `r`, then the Killing polynomial of `L` is
`t ^ r (t ^ (n - r) + ⋯ + c_{n-r})` with `c_{n-r}(s) ≠ 0` at every point `s`. The coefficients of
index `< r` vanish at every point, so are nilpotent, so are zero. -/
theorem polyCharpoly_of_rank_eq [IsReduced A] [Module.Free A L] [Module.Finite A L] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι A L) {r : ℕ}
    (hrank : ∀ s : PrimeSpectrum A,
      LieAlgebra.rank s.asIdeal.ResidueField (s.asIdeal.ResidueField ⊗[A] L) = r) :
    (∀ i < r, (LinearMap.polyCharpoly (LieModule.toEnd A L L).toLinearMap b).coeff i = 0) ∧
    ∀ s : PrimeSpectrum A, MvPolynomial.map (algebraMap A s.asIdeal.ResidueField)
      ((LinearMap.polyCharpoly (LieModule.toEnd A L L).toLinearMap b).coeff r) ≠ 0 := by
  set P := LinearMap.polyCharpoly (LieModule.toEnd A L L).toLinearMap b
  have hmonic (s : PrimeSpectrum A) :
      (P.map (MvPolynomial.map (algebraMap A s.asIdeal.ResidueField))).Monic :=
    (LinearMap.polyCharpoly_monic _ b).map _
  refine ⟨fun i hi ↦ ?_, fun s ↦ ?_⟩
  · ext m
    rw [MvPolynomial.coeff_zero]
    refine IsNilpotent.eq_zero ((nilpotent_iff_mem_prime).2 fun p hp ↦ ?_)
    have h := Polynomial.coeff_eq_zero_of_lt_natTrailingDegree
      (p := P.map (MvPolynomial.map (algebraMap A (Ideal.ResidueField p)))) (n := i)
      (by rw [← rank_fibre_eq_natTrailingDegree b ⟨p, hp⟩, hrank]; exact hi)
    rw [Polynomial.coeff_map] at h
    have h' := congrArg (MvPolynomial.coeff m) h
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero,
      Ideal.algebraMap_residueField_eq_zero] at h'
    exact h'
  · have h := mt Polynomial.trailingCoeff_eq_zero.1 (hmonic s).ne_zero
    rwa [Polynomial.trailingCoeff, ← rank_fibre_eq_natTrailingDegree b s, hrank,
      Polynomial.coeff_map] at h

/-- **XIV 2.9** over a reduced base on which `L` is free: if every fibre has rank `r` (condition
(C₀)), then over every `A'` every quasi-regular section of `A' ⊗ L` is regular (condition (C₂)). -/
theorem isRegularSection_of_isReduced [IsReduced A] [Module.Free A L] [Module.Finite A L] {r : ℕ}
    (hrank : ∀ s : PrimeSpectrum A,
      LieAlgebra.rank s.asIdeal.ResidueField (s.asIdeal.ResidueField ⊗[A] L) = r)
    (A' : Type u) [CommRing A'] [Algebra A A'] (a : A' ⊗[A] L) (ha : IsQuasiRegular A' a) :
    IsRegularSection A' a := by
  let b := Module.Free.chooseBasis A L
  obtain ⟨hlow, hc⟩ := polyCharpoly_of_rank_eq b hrank
  exact (rank_eq_and_isRegularSection_of_polyCharpoly b hlow hc).2 A' a ha

section Infinitesimal

variable {A : Type u} [CommRing A]

/-- An element of a noetherian ring which vanishes in the quotients `A_p / m ^ (n + 1)` of all its
local rings at maximal ideals is zero (Krull's intersection theorem). -/
lemma eq_zero_of_forall_localization_quotient [IsNoetherianRing A] (c : A)
    (h : ∀ (p : Ideal A) [p.IsMaximal] (n : ℕ), algebraMap A (Localization.AtPrime p ⧸
      (IsLocalRing.maximalIdeal (Localization.AtPrime p)) ^ (n + 1)) c = 0) : c = 0 := by
  refine eq_zero_of_localization c fun p hp ↦ ?_
  set m := IsLocalRing.maximalIdeal (Localization.AtPrime p)
  have hmem (n : ℕ) : algebraMap A (Localization.AtPrime p) c ∈ m ^ n := by
    have h' := h p n
    rw [IsScalarTower.algebraMap_apply A (Localization.AtPrime p), Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem] at h'
    exact Ideal.pow_le_pow_right (Nat.le_succ n) h'
  have hK := Ideal.iInf_pow_eq_bot_of_isLocalRing m (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  rw [← Ideal.mem_bot, ← hK]
  exact Ideal.mem_iInf.2 hmem

variable {L : Type u} [LieRing L] [LieAlgebra A L] [Module.Free A L] [Module.Finite A L]

variable (A) in
/-- Condition (C₃) of 2.9 for `L` free with basis `b`, with a given `r`: the Killing polynomial
of `L` is `t ^ r (t ^ (n - r) + ⋯ + c_{n-r})` with `c_{n-r}(s) ≠ 0` at every point `s`. -/
def ConditionC3 {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι A L) (r : ℕ) :
    Prop :=
  (∀ i < r, (LinearMap.polyCharpoly (LieModule.toEnd A L L).toLinearMap b).coeff i = 0) ∧
    ∀ s : PrimeSpectrum A, MvPolynomial.map (algebraMap A s.asIdeal.ResidueField)
      ((LinearMap.polyCharpoly (LieModule.toEnd A L L).toLinearMap b).coeff r) ≠ 0

/-- (C₃) is stable under base change. -/
lemma ConditionC3.baseChange {ι : Type u} [Fintype ι] [DecidableEq ι] {b : Module.Basis ι A L}
    {r : ℕ} (h : ConditionC3 A b r) (A' : Type u) [CommRing A'] [Algebra A A'] :
    ConditionC3 A' (Algebra.TensorProduct.basis A' b) r := by
  refine ⟨fun i hi ↦ ?_, fun q ↦ ?_⟩
  · rw [polyCharpoly_toEnd_baseChange, Polynomial.coeff_map, h.1 i hi, map_zero]
  · set P : Ideal A := q.asIdeal.comap (algebraMap A A')
    let φ := Ideal.ResidueField.map P q.asIdeal (algebraMap A A') rfl
    have hφ : φ.comp (algebraMap A P.ResidueField) =
        (algebraMap A' q.asIdeal.ResidueField).comp (algebraMap A A') := by
      ext x
      exact Ideal.ResidueField.map_algebraMap _ _ _ _ x
    rw [polyCharpoly_toEnd_baseChange, Polynomial.coeff_map, MvPolynomial.map_map, ← hφ,
      ← MvPolynomial.map_map]
    exact fun h' ↦ h.2 ⟨P, Ideal.IsPrime.comap _⟩ ((MvPolynomial.map_injective _ φ.injective)
      (h'.trans (map_zero _).symm))

/-- **XIV 2.15 b)** over a noetherian affine base on which `L` is free: (C₃) is of infinitesimal
nature: it holds for `L` if (and only if) it holds after every base change to an artinian quotient
`A_p / m ^ (n + 1)` of a local ring of `A`. -/
theorem conditionC3_iff_forall_quotient [IsNoetherianRing A] {ι : Type u} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι A L) (r : ℕ) :
    ConditionC3 A b r ↔ ∀ (p : PrimeSpectrum A) (n : ℕ),
      ConditionC3 _ (Algebra.TensorProduct.basis (Localization.AtPrime p.asIdeal ⧸
        (IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal)) ^ (n + 1)) b) r := by
  refine ⟨fun h p n ↦ h.baseChange _, fun h ↦ ⟨fun i hi ↦ ?_, fun s ↦ ?_⟩⟩
  · refine MvPolynomial.ext _ _ fun m ↦ ?_
    rw [MvPolynomial.coeff_zero]
    refine eq_zero_of_forall_localization_quotient _ fun p hp n ↦ ?_
    have := congrArg (MvPolynomial.coeff m) ((h ⟨p, hp.isPrime⟩ n).1 i hi)
    rwa [polyCharpoly_toEnd_baseChange, Polynomial.coeff_map, MvPolynomial.coeff_map,
      MvPolynomial.coeff_zero] at this
  · set As := Localization.AtPrime s.asIdeal
    set m := IsLocalRing.maximalIdeal As
    set R' := As ⧸ m ^ (0 + 1)
    have : Nontrivial R' := Ideal.Quotient.nontrivial_iff.2 (by
      rw [zero_add, pow_one]
      exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top)
    obtain ⟨q⟩ : Nonempty (PrimeSpectrum R') := inferInstance
    have hq : s.asIdeal = q.asIdeal.comap (algebraMap A R') := by
      have h1 : q.asIdeal.comap (Ideal.Quotient.mk (m ^ (0 + 1))) = m := by
        refine ((IsLocalRing.maximalIdeal.isMaximal As).eq_of_le
          (Ideal.IsPrime.comap _).ne_top ?_).symm
        intro x hx
        rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 (by rwa [zero_add, pow_one])]
        exact q.asIdeal.zero_mem
      rw [IsScalarTower.algebraMap_eq A As R', ← Ideal.comap_comap, Ideal.Quotient.algebraMap_eq,
        h1]
      exact (IsLocalization.AtPrime.under_maximalIdeal As s.asIdeal).symm
    let φ := Ideal.ResidueField.map s.asIdeal q.asIdeal (algebraMap A R') hq
    have hφ : (algebraMap R' q.asIdeal.ResidueField).comp (algebraMap A R') =
        φ.comp (algebraMap A s.asIdeal.ResidueField) := by
      ext x
      exact (Ideal.ResidueField.map_algebraMap _ _ _ _ x).symm
    intro h0
    apply (h s 0).2 q
    rw [polyCharpoly_toEnd_baseChange, Polynomial.coeff_map, MvPolynomial.map_map, hφ,
      ← MvPolynomial.map_map, h0, map_zero]

end Infinitesimal

end SGA.SGA3.ExposeXIV
