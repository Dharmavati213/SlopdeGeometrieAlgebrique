/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.InvariantDerivation
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic

/-!
# SGA 3, Exposé XVII, B.2.1 (ii): the Lie algebras of `𝔾_m`, `μ_p` and `D(M)`

`𝔾_m` over `Spec R` is `Spec R[T, T⁻¹]`, and its Lie algebra over the base is the module of
derivations at the unit, `pointDerivations` (II 4.11; `pointDerivationsBase`).

* `gmPointDerivationsEquiv`: `Lie(𝔾_m)` is free of rank one, with basis `gmDerivation`,
  `T^n ↦ n` (`eq_smul_gmDerivation`: a derivation at the unit is additive on the `T^n`).
* `convPow_gmDerivation`: **B.2.1 (ii)**, in characteristic `p` the basis satisfies `X^(p) = X`.
  The symbolic `p`-th power is the convolution power (VII_A 6.1, `pointDerivation_pow`); on a
  group-like element such as `T^n` a convolution power is the power of the value
  (`convPow_apply_of_isGroupLikeElem`), and `n ^ p = n` in characteristic `p`.

* `diagonalizablePointDerivationsEquiv`: more generally, `Lie(D(M))` is `Hom(M, R)`, and
  `convPow_charDerivation`: the `p`-map is `φ ↦ Frob ∘ φ`.
* `muAddHomEquiv`, `convPow_muDerivation`: B.2.1 (ii) for `μ_p = D(ℤ/p)`: free of rank one, with
  `X^(p) = X`; `bijective_comp_intCastAddHom`: `Lie(μ_p) = Lie(𝔾_m)` (restriction along `ℤ → ℤ/p`).

(i), for `α_p` and `𝔾_a`, is in `AdditiveLieAlgebra`.
-/

open Coalgebra TensorProduct WithConv LaurentPolynomial

namespace SGA.SGA3.ExposeXVII

variable {R : Type*} [CommRing R]

/-- On a group-like element, a convolution power is the power of the value. -/
lemma convPow_apply_of_isGroupLikeElem {A : Type*} [CommRing A] [Bialgebra R A]
    (f : A →ₗ[R] R) {g : A} (hg : IsGroupLikeElem R g) (k : ℕ) :
    ((toConv f) ^ k).ofConv g = f g ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, LinearMap.convOne_def]
    simp [hg.counit_eq_one]
  | succ k ih =>
    rw [pow_succ, LinearMap.convMul_def]
    simp [hg.comul_eq_tmul_self, ih, pow_succ]

lemma isGroupLikeElem_T (n : ℤ) : IsGroupLikeElem R (T n : R[T;T⁻¹]) :=
  AddMonoidAlgebra.isGroupLikeElem_single_one n

variable (R) in
/-- The derivation `T^n ↦ n` of `R[T, T⁻¹]` at the unit: the canonical generator of `Lie(𝔾_m)`. -/
noncomputable def gmDerivation : R[T;T⁻¹] →ₗ[R] R :=
  (Finsupp.linearCombination R (fun n : ℤ ↦ (n : R))).comp
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

@[simp]
lemma gmDerivation_single (n : ℤ) (r : R) :
    gmDerivation R (AddMonoidAlgebra.single n r) = r * n := by
  change Finsupp.linearCombination R (fun n : ℤ ↦ (n : R)) (Finsupp.single n r) = _
  rw [Finsupp.linearCombination_single, smul_eq_mul]

lemma gmDerivation_T (n : ℤ) : gmDerivation R (T n) = n := by
  rw [T, gmDerivation_single, one_mul]

/-- A linear map on `R[T, T⁻¹]` is determined by its values on the `T n`. -/
lemma linearMap_ext_T {N : Type*} [AddCommGroup N] [Module R N] {f g : R[T;T⁻¹] →ₗ[R] N}
    (h : ∀ n : ℤ, f (T n) = g (T n)) : f = g := by
  refine AddMonoidAlgebra.lhom_ext' fun n ↦ LinearMap.ext fun r ↦ ?_
  have e : AddMonoidAlgebra.lsingle (R := R) n r = r • (T n : R[T;T⁻¹]) := by
    rw [AddMonoidAlgebra.lsingle_apply, T, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  simp only [LinearMap.comp_apply, e, map_smul, h]

/-- `T ↦ n` is a derivation at the unit of `R[T, T⁻¹]`. -/
theorem gmDerivation_mem : gmDerivation R ∈ pointDerivations R R[T;T⁻¹] R := by
  have hC (r : R) (m : ℤ) : gmDerivation R (C r * T m) = r * m := by
    rw [← single_eq_C_mul_T, gmDerivation_single]
  have hε (r : R) (m : ℤ) : Coalgebra.counit (R := R) (C r * T m) = r := by
    rw [counit_C_mul_T]
    rfl
  intro a b
  refine LaurentPolynomial.induction_on' a ?_ ?_
  · intro f g hf hg
    simp only [add_mul, map_add, hf, hg]
    ring
  · intro m r
    refine LaurentPolynomial.induction_on' b ?_ ?_
    · intro f g hf hg
      simp only [mul_add, map_add, hf, hg]
      ring
    · intro n s
      have e : C r * T m * (C s * T n) = C (r * s) * T (m + n) := by
        rw [T_add, map_mul]
        ring
      rw [e, hC, hC, hC, hε, hε, Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply]
      push_cast
      ring

/-- Every derivation at the unit of `R[T, T⁻¹]` is a multiple of `gmDerivation`: `Lie(𝔾_m)` is free
of rank one. -/
theorem eq_smul_gmDerivation {D : R[T;T⁻¹] →ₗ[R] R} (hD : D ∈ pointDerivations R R[T;T⁻¹] R) :
    D = D (T 1) • gmDerivation R := by
  let ψ : ℤ →+ R := AddMonoidHom.mk' (fun n ↦ D (T n)) fun m n ↦ by
    rw [T_add, hD, (isGroupLikeElem_T m).counit_eq_one, (isGroupLikeElem_T n).counit_eq_one,
      map_one, one_mul, one_mul, add_comm]
  refine linearMap_ext_T fun n ↦ ?_
  have h : D (T n) = n * D (T 1) := by
    have e : ψ n = n • ψ 1 := by rw [← map_zsmul, smul_eq_mul, mul_one]
    change ψ n = _
    rw [e, zsmul_eq_mul]
    rfl
  rw [LinearMap.smul_apply, gmDerivation_T, h, smul_eq_mul, mul_comm]

variable (R) in
/-- `Lie(𝔾_m)` is free of rank one over `R`, with basis `gmDerivation`: `D ↦ D(T)`. -/
noncomputable def gmPointDerivationsEquiv : pointDerivations R R[T;T⁻¹] R ≃ₗ[R] R where
  toFun D := D.1 (T 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun r := r • ⟨gmDerivation R, gmDerivation_mem⟩
  left_inv D := Subtype.ext (eq_smul_gmDerivation D.2).symm
  right_inv r := by
    change r * gmDerivation R (T 1) = r
    rw [gmDerivation_T, Int.cast_one, mul_one]

/-- **XVII B.2.1 (ii)**, on the Hopf algebra of `𝔾_m`: in characteristic `p`, the canonical
generator `X` of `Lie(𝔾_m)` satisfies `X^(p) = X`. The symbolic `p`-th power is the convolution
power (VII_A 6.1, `pointDerivation_pow`), and on `T n` it is `n ^ p = n`. -/
theorem convPow_gmDerivation (p : ℕ) [Fact p.Prime] [CharP R p] :
    (toConv (gmDerivation R)) ^ p = toConv (gmDerivation R) := by
  have h : ((toConv (gmDerivation R)) ^ p).ofConv = gmDerivation R := by
    refine linearMap_ext_T fun n ↦ ?_
    rw [convPow_apply_of_isGroupLikeElem _ (isGroupLikeElem_T n), gmDerivation_T]
    -- Fermat: `n ^ p = n` in `R`
    let c := ZMod.castHom (dvd_refl p) R
    rw [← map_intCast c n, ← map_pow, ZMod.pow_card]
  exact congrArg toConv h

section Diagonalizable

variable {M : Type*} [AddCommGroup M]

/-- The derivation at the unit of `R[M]` defined by an additive map `φ : M → R`:
`single m r ↦ r φ(m)`. -/
noncomputable def charDerivation (φ : M →+ R) : AddMonoidAlgebra R M →ₗ[R] R :=
  (Finsupp.linearCombination R φ).comp (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

lemma charDerivation_single (φ : M →+ R) (m : M) (r : R) :
    charDerivation φ (AddMonoidAlgebra.single m r) = r * φ m := by
  change Finsupp.linearCombination R φ (Finsupp.single m r) = _
  rw [Finsupp.linearCombination_single, smul_eq_mul]

/-- A linear map on `R[M]` is determined by its values on the `single m 1`. -/
lemma linearMap_ext_single {N : Type*} [AddCommGroup N] [Module R N]
    {f g : AddMonoidAlgebra R M →ₗ[R] N}
    (h : ∀ m : M, f (AddMonoidAlgebra.single m 1) = g (AddMonoidAlgebra.single m 1)) : f = g := by
  refine AddMonoidAlgebra.lhom_ext' fun m ↦ LinearMap.ext fun r ↦ ?_
  have e : AddMonoidAlgebra.lsingle (R := R) m r = r • AddMonoidAlgebra.single m (1 : R) := by
    rw [AddMonoidAlgebra.lsingle_apply, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  simp only [LinearMap.comp_apply, e, map_smul, h]

omit [AddCommGroup M] in
/-- The counit of `R[M]` on `single m r` is `r`. -/
lemma counit_single_self [AddMonoid M] (m : M) (r : R) :
    Coalgebra.counit (R := R) (AddMonoidAlgebra.single m r) = r := by
  rw [AddMonoidAlgebra.counit_single]
  rfl

theorem charDerivation_mem (φ : M →+ R) :
    charDerivation φ ∈ pointDerivations R (AddMonoidAlgebra R M) R := by
  intro a b
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [add_mul, map_add, hf, hg]; ring
  | single m r =>
    induction b using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [mul_add, map_add, hf, hg]; ring
    | single n s =>
      rw [AddMonoidAlgebra.single_mul_single, charDerivation_single, charDerivation_single,
        charDerivation_single, counit_single_self, counit_single_self, map_add,
        Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply]
      ring

variable (R M) in
/-- The Lie algebra of `D(M)` over the base: the derivations at the unit of `R[M]` are the additive
maps `M → R`, by `D ↦ (m ↦ D(single m 1))`. -/
noncomputable def diagonalizablePointDerivationsEquiv :
    pointDerivations R (AddMonoidAlgebra R M) R ≃ₗ[R] (M →+ R) where
  toFun D := AddMonoidHom.mk' (fun m ↦ D.1 (AddMonoidAlgebra.single m 1)) fun m n ↦ by
    have h := D.2 (AddMonoidAlgebra.single m 1) (AddMonoidAlgebra.single n 1)
    rw [AddMonoidAlgebra.single_mul_single, one_mul, counit_single_self, counit_single_self,
      map_one, one_mul, one_mul] at h
    rw [h, add_comm]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun φ := ⟨charDerivation φ, charDerivation_mem φ⟩
  left_inv D := Subtype.ext (linearMap_ext_single fun m ↦ by
    change charDerivation _ _ = _
    rw [charDerivation_single, one_mul]
    rfl)
  right_inv φ := AddMonoidHom.ext fun m ↦ by
    change charDerivation φ (AddMonoidAlgebra.single m 1) = φ m
    rw [charDerivation_single, one_mul]

/-- The `p`-map on the Lie algebra of `D(M)`, in characteristic `p`: the convolution `p`-th power of
the derivation of `φ` is the derivation of `φ ^ p`, that is, of `Frob ∘ φ`. -/
theorem convPow_charDerivation (p : ℕ) [Fact p.Prime] [CharP R p] (φ : M →+ R) :
    (toConv (charDerivation φ)) ^ p =
      toConv (charDerivation ((frobenius R p).toAddMonoidHom.comp φ)) := by
  have h : ((toConv (charDerivation φ)) ^ p).ofConv =
      charDerivation ((frobenius R p).toAddMonoidHom.comp φ) := by
    refine linearMap_ext_single fun m ↦ ?_
    rw [convPow_apply_of_isGroupLikeElem _ (AddMonoidAlgebra.isGroupLikeElem_single_one m),
      charDerivation_single, charDerivation_single, one_mul, one_mul]
    rfl
  exact congrArg toConv h

section Mu

variable (p : ℕ) [Fact p.Prime] [CharP R p]

/-- The canonical generator of `Lie(μ_p)`, `μ_p = D(ℤ/p)`: the derivation of `ℤ/p → R`. -/
noncomputable def muDerivation : AddMonoidAlgebra R (ZMod p) →ₗ[R] R :=
  charDerivation (ZMod.castHom (dvd_refl p) R).toAddMonoidHom

/-- **XVII B.2.1 (ii)** for `μ_p`: in characteristic `p`, `Lie(μ_p)` is free of rank one, `φ ↦ φ(1)`
(every additive map `ℤ/p → R` is `x ↦ x φ(1)`). -/
noncomputable def muAddHomEquiv : (ZMod p →+ R) ≃ₗ[R] R where
  toFun φ := φ 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun r := (AddMonoidHom.mulRight r).comp (ZMod.castHom (dvd_refl p) R).toAddMonoidHom
  left_inv φ := by
    refine AddMonoidHom.ext fun x ↦ ?_
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective x
    change ZMod.castHom (dvd_refl p) R n * φ 1 = φ n
    rw [map_natCast, ← nsmul_eq_mul, ← map_nsmul, nsmul_one]
  right_inv r := by
    change ZMod.castHom (dvd_refl p) R 1 * r = r
    rw [map_one, one_mul]

/-- **XVII B.2.1 (ii)** for `μ_p`: the canonical generator satisfies `X^(p) = X`. -/
theorem convPow_muDerivation :
    (toConv (muDerivation (R := R) p)) ^ p = toConv (muDerivation p) := by
  rw [muDerivation, convPow_charDerivation]
  congr 2
  refine AddMonoidHom.ext fun x ↦ ?_
  change (ZMod.castHom (dvd_refl p) R x) ^ p = ZMod.castHom (dvd_refl p) R x
  rw [← map_pow, ZMod.pow_card]

/-- **XVII B.2.1 (ii)**, `Lie(μ_p) = Lie(𝔾_m)`: under `diagonalizablePointDerivationsEquiv`, the map
`Lie(μ_p) → Lie(𝔾_m)` induced by `μ_p ⊂ 𝔾_m` (dual to `ℤ → ℤ/p`) is restriction of additive maps
along `ℤ → ℤ/p`, which is bijective in characteristic `p`. -/
theorem bijective_comp_intCastAddHom :
    Function.Bijective fun φ : ZMod p →+ R ↦ φ.comp (Int.castAddHom (ZMod p)) := by
  refine ⟨fun φ ψ h ↦ (muAddHomEquiv (R := R) p).injective ?_, fun χ ↦ ?_⟩
  · have := DFunLike.congr_fun h 1
    change φ 1 = ψ 1
    simpa using this
  · refine ⟨(muAddHomEquiv (R := R) p).symm (χ 1), AddMonoidHom.ext_int ?_⟩
    change (muAddHomEquiv (R := R) p).symm (χ 1) (Int.castAddHom (ZMod p) 1) = χ 1
    rw [show Int.castAddHom (ZMod p) 1 = 1 from Int.cast_one]
    exact (muAddHomEquiv (R := R) p).apply_symm_apply (χ 1)

end Mu

end Diagonalizable

end SGA.SGA3.ExposeXVII
