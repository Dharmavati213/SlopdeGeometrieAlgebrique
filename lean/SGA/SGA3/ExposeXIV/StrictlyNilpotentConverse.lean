/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXIV.StrictlyLocallyNilpotentAway


/-!
# SGA 3, Exposé XIV, 2.15 a): a converse of 2.14

Let `L` be a Lie algebra over `A`, free of finite rank, whose fibres all have rank `r` (condition
(C₀)).

* `conditionC3_iff_forall_isStrictlyLocallyNilpotent`: **2.15 a)**, the equivalence; the direct
  part is `exists_isStrictlyLocallyNilpotent_of_conditionC3`.
* `conditionC3_of_forall_isStrictlyLocallyNilpotent`: the converse of 2.14. If over every `A'` every
  quasi-regular section of `A' ⊗ L` lies in a strictly locally nilpotent Cartan subalgebra, then
  (C₃) holds. With 2.9 ((C₃) ⇒ (C₂), `rank_eq_and_isRegularSection_of_polyCharpoly`) and 2.14
  (`isStrictlyLocallyNilpotent_of_isCartanSubalgebra`), this gives SGA's equivalences.
* `coeff_charpoly_ad_eq_zero`: the local step. For `x` in a strictly locally nilpotent Cartan
  subalgebra `D`, the characteristic polynomial of `ad(x)` is divisible by `t ^ r` at every
  localization `A_p`, where `D_p` is free of rank `r` and `ad(x)` has characteristic polynomial
  `t ^ r` on it (`exists_charpoly_ad_eq_mul`).
* `mul_eq_zero_of_forall_map_ne_zero`: a polynomial that does not vanish at any point of
  `Spec A` is not a zero divisor (McCoy's theorem,
  `SGA.Foundations.mvPolynomial_exists_smul_eq_zero`).

Difference with SGA: SGA does not state (C₀); it is assumed here (it is part of (C₃)).
-/

universe u

open TensorProduct Polynomial

namespace SGA.SGA3.ExposeXIV

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [CommRing A] {L : Type u} [LieRing L] [LieAlgebra A L]

/-- A section `x` of a strictly locally nilpotent Cartan subalgebra `D`, where every fibre has rank
`r`: the coefficients of degree `< r` of the characteristic polynomial of `ad(x)` vanish. -/
theorem coeff_charpoly_ad_eq_zero [Module.Free A L] [Module.Finite A L]
    {D : LieSubalgebra A L} (hD : IsCartanSubalgebra A D) [Module.Finite A D]
    [Module.Projective A D] (hSN : IsStrictlyLocallyNilpotent A D) {x : L} (hx : x ∈ D) {r : ℕ}
    (hrank : ∀ s : PrimeSpectrum A,
      LieAlgebra.rank s.asIdeal.ResidueField (s.asIdeal.ResidueField ⊗[A] L) = r) :
    ∀ i < r, (LieAlgebra.ad A L x).charpoly.coeff i = 0 := by
  intro i hi
  refine eq_zero_of_localization _ fun Q hQ ↦ ?_
  classical
  set Ap := Localization.AtPrime Q
  obtain ⟨π, hπ, hrange⟩ := hD.1
  have hcA : IsCompl D.toSubmodule (LinearMap.ker π) :=
    hrange ▸ LinearMap.IsIdempotentElem.isCompl hπ
  set Dp := lieSubalgebraBaseChange Ap D
  have hDp : IsCartanSubalgebra Ap Dp := hD.baseChange Ap
  have hπp := isIdempotentElem_baseChange hπ Ap
  have hrangep : LinearMap.range (π.baseChange Ap) = Dp.toSubmodule := by
    rw [← range_baseChange_eq, hrange]
    rfl
  have hcp' : IsCompl Dp.toSubmodule (LinearMap.ker (π.baseChange Ap)) :=
    hrangep ▸ LinearMap.IsIdempotentElem.isCompl hπp
  obtain ⟨_, _⟩ := finite_projective_of_isCompl hcp'
  obtain ⟨_, _⟩ := finite_projective_of_isCompl hcp'.symm
  have : Module.Free Ap Dp := Module.free_of_flat_of_isLocalRing
  have : Module.Free Ap (LinearMap.ker (π.baseChange Ap)) := Module.free_of_flat_of_isLocalRing
  have hSNp : IsStrictlyNilpotent (Module.Free.chooseBasis Ap Dp) :=
    (hSN Q).of_lieEquiv (lieEquivLieSubalgebraBaseChange hcA Ap) _
  -- the rank of `D_p` is `r`
  have hfin : Module.finrank Ap Dp = r := by
    let m : PrimeSpectrum Ap := ⟨IsLocalRing.maximalIdeal Ap, inferInstance⟩
    calc Module.finrank Ap Dp
        = Module.finrank m.asIdeal.ResidueField
            (lieSubalgebraBaseChange m.asIdeal.ResidueField Dp) := by
          rw [← (lieEquivLieSubalgebraBaseChange hcp'
            m.asIdeal.ResidueField).toLinearEquiv.finrank_eq, Module.finrank_baseChange]
      _ = _ := (hDp.2 m).finrank_eq
      _ = _ := rank_fibre_baseChange (A := A) (L := L) Ap m
      _ = r := hrank ⟨_, Ideal.IsPrime.comap _⟩
  let xD : Dp := ⟨(1 : Ap) ⊗ₜ[A] x, Submodule.tmul_mem_baseChange_of_mem (1 : Ap) hx⟩
  have hXD : (LieAlgebra.ad Ap Dp xD).charpoly = X ^ r := by
    have h := LinearMap.polyCharpoly_map_eq_charpoly
      (LieAlgebra.ad Ap Dp : Dp →ₗ[Ap] Module.End Ap Dp) (Module.Free.chooseBasis Ap Dp) xD
    have h' : (LieAlgebra.ad Ap Dp : Dp →ₗ[Ap] Module.End Ap Dp).polyCharpoly
        (Module.Free.chooseBasis Ap Dp) = X ^ Module.finrank Ap Dp := hSNp
    rw [h', Polynomial.map_pow, Polynomial.map_X, hfin] at h
    exact h.symm
  obtain ⟨G, hG⟩ := exists_charpoly_ad_eq_mul Dp hcp' Ap ((1 : Ap) ⊗ₜ[Ap] xD)
  have hL : (LieAlgebra.ad Ap (Ap ⊗[Ap] (Ap ⊗[A] L))
      (lieInclBaseChange Dp Ap ((1 : Ap) ⊗ₜ[Ap] xD))).charpoly =
      (LieAlgebra.ad A L x).charpoly.map (algebraMap A Ap) := by
    have e1 : lieInclBaseChange Dp Ap ((1 : Ap) ⊗ₜ[Ap] xD) =
        (1 : Ap) ⊗ₜ[Ap] ((1 : Ap) ⊗ₜ[A] x) := by
      rw [LinearMap.baseChange_tmul]
      rfl
    have h1 : LieAlgebra.ad Ap (Ap ⊗[Ap] (Ap ⊗[A] L)) ((1 : Ap) ⊗ₜ[Ap] ((1 : Ap) ⊗ₜ[A] x)) =
        (LieAlgebra.ad Ap (Ap ⊗[A] L) ((1 : Ap) ⊗ₜ[A] x)).baseChange Ap :=
      LieModule.toEnd_baseChange (R := Ap) (A := Ap) (L := Ap ⊗[A] L) (M := Ap ⊗[A] L) _
    have h2 : LieAlgebra.ad Ap (Ap ⊗[A] L) ((1 : Ap) ⊗ₜ[A] x) =
        (LieAlgebra.ad A L x).baseChange Ap :=
      LieModule.toEnd_baseChange (R := A) (A := Ap) (L := L) (M := L) x
    rw [e1, h1, LinearMap.charpoly_baseChange, Algebra.algebraMap_self, Polynomial.map_id, h2,
      LinearMap.charpoly_baseChange]
  have hDD : (LieAlgebra.ad Ap (Ap ⊗[Ap] Dp) ((1 : Ap) ⊗ₜ[Ap] xD)).charpoly =
      (LieAlgebra.ad Ap Dp xD).charpoly := by
    have h1 : LieAlgebra.ad Ap (Ap ⊗[Ap] Dp) ((1 : Ap) ⊗ₜ[Ap] xD) =
        (LieAlgebra.ad Ap Dp xD).baseChange Ap :=
      LieModule.toEnd_baseChange (R := Ap) (A := Ap) (L := Dp) (M := Dp) xD
    rw [h1, LinearMap.charpoly_baseChange, Algebra.algebraMap_self, Polynomial.map_id]
  rw [hL, hDD, hXD] at hG
  have h := congrArg (Polynomial.coeff · i) hG
  simp only [Polynomial.coeff_map, Polynomial.coeff_X_pow_mul', not_le.2 hi, ↓reduceIte] at h
  exact h

/-- Constant rank `r` gives the second half of (C₃): the coefficient `c_r` does not vanish at any
point. -/
lemma coeff_rank_map_ne_zero [Module.Free A L] [Module.Finite A L] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι A L) {r : ℕ}
    (hrank : ∀ s : PrimeSpectrum A,
      LieAlgebra.rank s.asIdeal.ResidueField (s.asIdeal.ResidueField ⊗[A] L) = r)
    (s : PrimeSpectrum A) : MvPolynomial.map (algebraMap A s.asIdeal.ResidueField)
      ((LinearMap.polyCharpoly (LieModule.toEnd A L L).toLinearMap b).coeff r) ≠ 0 := by
  have hmonic := (LinearMap.polyCharpoly_monic (LieModule.toEnd A L L).toLinearMap b).map
    (MvPolynomial.map (algebraMap A s.asIdeal.ResidueField))
  have h := mt Polynomial.trailingCoeff_eq_zero.1 hmonic.ne_zero
  rwa [Polynomial.trailingCoeff, ← rank_fibre_eq_natTrailingDegree b s, hrank,
    Polynomial.coeff_map] at h

/-- A polynomial whose coefficients generate the unit ideal (it is nonzero at every point) is not
a zero divisor (McCoy). -/
lemma mul_eq_zero_of_forall_map_ne_zero {ι : Type*} [Finite ι] {c : MvPolynomial ι A}
    (hc : ∀ s : PrimeSpectrum A, MvPolynomial.map (algebraMap A s.asIdeal.ResidueField) c ≠ 0)
    {q : MvPolynomial ι A} (hq : q * c = 0) : q = 0 := by
  by_contra hq0
  obtain ⟨a, ha0, ha⟩ := SGA.Foundations.mvPolynomial_exists_smul_eq_zero (T := {c}) hq0
    (by rintro P rfl; rwa [mul_comm])
  have hac : a • c = 0 := ha c rfl
  let J : Ideal A := LinearMap.ker (LinearMap.mulRight A a)
  have hJ : J ≠ ⊤ := fun h ↦ ha0 (by
    have : (1 : A) ∈ J := h ▸ Submodule.mem_top
    simpa [J] using this)
  obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal J hJ
  refine hc ⟨m, hm.isPrime⟩ (MvPolynomial.ext _ _ fun n ↦ ?_)
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, Ideal.algebraMap_residueField_eq_zero]
  refine hJm ?_
  have := congrArg (MvPolynomial.coeff n) hac
  rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_zero, smul_eq_mul] at this
  change c.coeff n * a = 0
  rw [mul_comm, this]

/-- **XIV 2.15 a)**, the converse of 2.14, over an affine base on which `L` is free (with basis
`b`) and has constant rank `r`: if over every `A'` every quasi-regular section of `A' ⊗ L` lies in
a strictly locally nilpotent Cartan subalgebra, then (C₃) holds. Take the generic section `x` over
`A' = R_c`, `R = A[t_j]`, `c = c_r` the coefficient of `t ^ r` of the Killing polynomial: `c` is
not a zero divisor (McCoy), `x` is quasi-regular, and the coefficients of degree `< r` of the
characteristic polynomial of `ad(x)`, the images of those of the Killing polynomial, vanish
(`coeff_charpoly_ad_eq_zero`). SGA states the equivalence without (C₀); here (C₀) is assumed. -/
theorem conditionC3_of_forall_isStrictlyLocallyNilpotent [Module.Free A L] [Module.Finite A L]
    {ι : Type u} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι A L) {r : ℕ}
    (hrank : ∀ s : PrimeSpectrum A,
      LieAlgebra.rank s.asIdeal.ResidueField (s.asIdeal.ResidueField ⊗[A] L) = r)
    (H : ∀ (A' : Type u) [CommRing A'] [Algebra A A'] (a : A' ⊗[A] L), IsQuasiRegular A' a →
      ∃ D : LieSubalgebra A' (A' ⊗[A] L), IsCartanSubalgebra A' D ∧ a ∈ D ∧
        ∀ [Module.Finite A' D] [Module.Projective A' D], IsStrictlyLocallyNilpotent A' D) :
    ConditionC3 A b r := by
  classical
  set P := LinearMap.polyCharpoly (LieModule.toEnd A L L).toLinearMap b
  have hc := coeff_rank_map_ne_zero b hrank
  refine ⟨fun i hi ↦ ?_, hc⟩
  set R := MvPolynomial ι A
  set c : R := P.coeff r
  have hnzd : c ∈ nonZeroDivisors R :=
    mem_nonZeroDivisors_iff_right.2 fun q hq ↦ mul_eq_zero_of_forall_map_ne_zero hc hq
  set A' := Localization.Away c
  have hinj : Function.Injective (algebraMap R A') :=
    IsLocalization.injective A' (Submonoid.powers_le.2 hnzd)
  let b' := Algebra.TensorProduct.basis A' b
  let x : A' ⊗[A] L :=
    b'.repr.symm (Finsupp.equivFunOnFinite.symm fun j ↦ algebraMap R A' (MvPolynomial.X j))
  have hcoeff : (LieAlgebra.ad A' (A' ⊗[A] L) x).charpoly = P.map (algebraMap R A') := by
    have h := LinearMap.polyCharpoly_map_eq_charpoly
      (LieModule.toEnd A' (A' ⊗[A] L) (A' ⊗[A] L)).toLinearMap b' x
    rw [polyCharpoly_toEnd_baseChange, Polynomial.map_map] at h
    refine h.symm.trans ?_
    congr 1
    refine MvPolynomial.ringHom_ext (fun a ↦ ?_) (fun j ↦ ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.map_C, MvPolynomial.eval_C,
        IsScalarTower.algebraMap_apply A R A']
      rfl
    · simp [x]
  have hq : IsQuasiRegular A' x := fun Q ↦ by
    have hr : LieAlgebra.rank (Q.asIdeal.comap (algebraMap A A')).ResidueField
        ((Q.asIdeal.comap (algebraMap A A')).ResidueField ⊗[A] L) = r :=
      hrank ⟨_, Ideal.IsPrime.comap _⟩
    rw [isRegular_fibre_iff_coeff_notMem (A := A') (L := A' ⊗[A] L) Q x,
      rank_fibre_baseChange (A := A) (L := L) A' Q, hr, hcoeff, Polynomial.coeff_map]
    exact fun hmem ↦ Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem
      (IsLocalization.Away.algebraMap_isUnit c))
  obtain ⟨D, hD, hxD, hSN⟩ := H A' x hq
  obtain ⟨π, hπ, hrange⟩ := hD.1
  have hcA : IsCompl D.toSubmodule (LinearMap.ker π) :=
    hrange ▸ LinearMap.IsIdempotentElem.isCompl hπ
  obtain ⟨_, _⟩ := finite_projective_of_isCompl hcA
  have hrank' (Q : PrimeSpectrum A') : LieAlgebra.rank Q.asIdeal.ResidueField
      (Q.asIdeal.ResidueField ⊗[A'] (A' ⊗[A] L)) = r :=
    (rank_fibre_baseChange (A := A) (L := L) A' Q).trans (hrank ⟨_, Ideal.IsPrime.comap _⟩)
  have h := coeff_charpoly_ad_eq_zero hD hSN hxD hrank' i hi
  rw [hcoeff, Polynomial.coeff_map] at h
  exact hinj (h.trans (map_zero _).symm)

/-- **XIV 2.15 a)**, the direct part: under (C₃), over every `A'` every quasi-regular section of
`A' ⊗ L` lies in a strictly locally nilpotent Cartan subalgebra (2.9 and 2.14). -/
theorem exists_isStrictlyLocallyNilpotent_of_conditionC3 [Module.Free A L] [Module.Finite A L]
    {ι : Type u} [Fintype ι] [DecidableEq ι] {b : Module.Basis ι A L} {r : ℕ}
    (h : ConditionC3 A b r) (A' : Type u) [CommRing A'] [Algebra A A'] (a : A' ⊗[A] L)
    (ha : IsQuasiRegular A' a) :
    ∃ D : LieSubalgebra A' (A' ⊗[A] L), IsCartanSubalgebra A' D ∧ a ∈ D ∧
      ∀ [Module.Finite A' D] [Module.Projective A' D], IsStrictlyLocallyNilpotent A' D := by
  obtain ⟨-, D, hD, haD⟩ := (rank_eq_and_isRegularSection_of_polyCharpoly b h.1 h.2).2 A' a ha
  have h' := h.baseChange A'
  exact ⟨D, hD, haD, fun {_ _} ↦
    isStrictlyLocallyNilpotent_of_isCartanSubalgebra _ h'.1 h'.2 hD⟩

/-- **XIV 2.15 a)** over an affine base where `L` is free with constant rank `r`: (C₃) holds if and
only if over every `A'` every quasi-regular section of `A' ⊗ L` lies in a strictly locally nilpotent
Cartan subalgebra. -/
theorem conditionC3_iff_forall_isStrictlyLocallyNilpotent [Module.Free A L] [Module.Finite A L]
    {ι : Type u} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι A L) {r : ℕ}
    (hrank : ∀ s : PrimeSpectrum A,
      LieAlgebra.rank s.asIdeal.ResidueField (s.asIdeal.ResidueField ⊗[A] L) = r) :
    ConditionC3 A b r ↔ ∀ (A' : Type u) [CommRing A'] [Algebra A A'] (a : A' ⊗[A] L),
      IsQuasiRegular A' a → ∃ D : LieSubalgebra A' (A' ⊗[A] L), IsCartanSubalgebra A' D ∧
        a ∈ D ∧ ∀ [Module.Finite A' D] [Module.Projective A' D],
          IsStrictlyLocallyNilpotent A' D :=
  ⟨fun h A' _ _ a ha ↦ exists_isStrictlyLocallyNilpotent_of_conditionC3 h A' a ha,
    conditionC3_of_forall_isStrictlyLocallyNilpotent b hrank⟩

end SGA.SGA3.ExposeXIV
