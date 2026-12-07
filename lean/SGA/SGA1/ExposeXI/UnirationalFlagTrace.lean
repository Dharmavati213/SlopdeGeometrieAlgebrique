/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.UnirationalFlag
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Logarithmic forms at the vertex of a flag (used for XI.1.4)

Let `k` be algebraically closed of characteristic `0` and `M` a finite extension of
`k(x₀, …, x_{N-1})`. `FlagStatement` says: there is a specialization of `M` to `k` (a ring
homomorphism from a subring `S ⊆ M`) at which the coefficient of each form
`dy₀/y₀ ∧ … ∧ dy_{N-1}/y_{N-1}`, for `y_i` integral over `k[x]` and dividing `x_i`, is a rational
number `≥ 0`; for one given family `y`, whose members have a common zero, it is `> 0`.

The proof (`flagStatement`) is by induction on `N`: take a place of `M` over `x_{N-1} = 0`, and
the residue field of it.
-/

universe u

open MvPolynomial WithZero IsDedekindDomain
open SGA.SGA1.ExposeXI.RegularForms

namespace SGA.SGA1.ExposeXI

section Residue

variable {M : Type*} [Field M] (v : Valuation M ℤᵐ⁰)

lemma isUnit_valuationSubring_iff {x : M} (hx : v x ≤ 1) :
    IsUnit (⟨x, hx⟩ : v.valuationSubring) ↔ v x = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.1 h
    have hb' : x * (b : M) = 1 := congrArg Subtype.val hb
    have h1 := congrArg v hb'
    rw [map_mul, map_one] at h1
    refine le_antisymm hx ?_
    calc (1 : ℤᵐ⁰) = v x * v b := h1.symm
      _ ≤ v x * 1 := mul_le_mul' le_rfl b.2
      _ = v x := mul_one _
  · have hx0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero] at h
      exact zero_ne_one h
    refine IsUnit.of_mul_eq_one (⟨x⁻¹, ?_⟩ : v.valuationSubring)
      (Subtype.ext (mul_inv_cancel₀ hx0))
    rw [Valuation.mem_valuationSubring_iff, map_inv₀, h, inv_one]

lemma residue_eq_zero_iff_lt {x : M} (hx : v x ≤ 1) :
    IsLocalRing.residue v.valuationSubring ⟨x, hx⟩ = 0 ↔ v x < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    isUnit_valuationSubring_iff v hx]
  exact ⟨fun h ↦ lt_of_le_of_ne hx h, fun h ↦ h.ne⟩

/-- The residues of a form whose last column consists of non-units, except for the last entry. -/
lemma residue_det_last {n : ℕ} (N : Matrix (Fin (n + 1)) (Fin (n + 1)) v.valuationSubring)
    (h : ∀ i : Fin n, IsLocalRing.residue _ (N i.castSucc (Fin.last n)) = 0) :
    IsLocalRing.residue _ N.det = IsLocalRing.residue _ (N (Fin.last n) (Fin.last n)) *
      (Matrix.of fun i j : Fin n ↦ IsLocalRing.residue _ (N i.castSucc j.castSucc)).det := by
  rw [RingHom.map_det, Matrix.det_succ_column _ (Fin.last n), Fin.sum_univ_castSucc]
  rw [Finset.sum_eq_zero fun i _ ↦ ?_, zero_add]
  · rw [← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    congr 1
    congr 1
    ext i j
    rw [Matrix.submatrix_apply, Fin.succAbove_last, Matrix.of_apply]
    rfl
  · have : ((IsLocalRing.residue v.valuationSubring).mapMatrix N) i.castSucc (Fin.last n) = 0 := h i
    rw [this, mul_zero, zero_mul]

end Residue

section Statement

/-- The polynomial ring in `N` variables. -/
abbrev PolN (k : Type u) [Field k] (N : ℕ) : Type u := MvPolynomial (ULift.{u} (Fin N)) k

/-- The field of rational functions in `N` variables. -/
abbrev RatN (k : Type u) [Field k] (N : ℕ) : Type u := FractionRing (PolN k N)

variable (k : Type u) [Field k] (N : ℕ) (M : Type u) [Field M] [Algebra (RatN k N) M]

/-- The embedding of the polynomial ring in `M`. -/
noncomputable def polToM : PolN k N →+* M :=
  (algebraMap (RatN k N) M).comp (algebraMap (PolN k N) (RatN k N))

/-- The coordinate `x_j` in `M`. -/
noncomputable abbrev coordN (j : Fin N) : M := polToM k N M (X (ULift.up j))

lemma polToM_injective : Function.Injective (polToM k N M) :=
  (algebraMap (RatN k N) M).injective.comp (IsFractionRing.injective _ _)

variable [Algebra k M] [IsScalarTower k (RatN k N) M] [Algebra.IsSeparable (RatN k N) M]

instance formallyEtale_ratN : Algebra.FormallyEtale (RatN k N) M :=
  Algebra.FormallyEtale.of_isSeparable (RatN k N) M

/-- The derivation `x_j ∂/∂x_j` of `M`. -/
noncomputable def logN (j : Fin N) : Derivation k M M :=
  coordN k N M j • extPderiv k (ULift.{u} (Fin N)) M (ULift.up j)

lemma logN_coordN (j i : Fin N) :
    logN k N M j (coordN k N M i) = if j = i then coordN k N M i else 0 := by
  have h : extPderiv k (ULift.{u} (Fin N)) M (ULift.up j) (coordN k N M i) =
      Finsupp.single (ULift.up i) 1 (ULift.up j) := extPderiv_X _ _
  change coordN k N M j * extPderiv k (ULift.{u} (Fin N)) M (ULift.up j) (coordN k N M i) = _
  rw [h, Finsupp.single_apply]
  by_cases hij : j = i
  · simp [hij]
  · rw [ite_eq_right hij, ite_eq_right, mul_zero]
    rintro ⟨rfl⟩
    exact hij rfl

/-- Two derivations of `M` that agree on the coordinates are equal. -/
lemma derivation_ext_coordN {D D' : Derivation k M M}
    (h : ∀ i, D (coordN k N M i) = D' (coordN k N M i)) : D = D' := by
  let _ : Algebra (PolN k N) M := (polToM k N M).toAlgebra
  have : IsScalarTower (PolN k N) (RatN k N) M := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower k (PolN k N) M := IsScalarTower.of_algebraMap_eq' (by
    rw [IsScalarTower.algebraMap_eq k (RatN k N) M, IsScalarTower.algebraMap_eq k (PolN k N)
      (RatN k N), ← RingHom.comp_assoc]
    rfl)
  have : Algebra.FormallyEtale (PolN k N) (RatN k N) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (PolN k N))
  have : Algebra.FormallyEtale (PolN k N) M := Algebra.FormallyEtale.comp _ (RatN k N) _
  have hl : D.liftKaehlerDifferential = D'.liftKaehlerDifferential := by
    refine (ExposeII.basisKaehlerOfFormallyEtale (R := k) (S := M) (ULift.{u} (Fin N))).ext
      fun ⟨i⟩ ↦ ?_
    rw [ExposeII.basisKaehlerOfFormallyEtale_apply, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D]
    exact h i
  ext x
  rw [← Derivation.liftKaehlerDifferential_comp_D, hl, Derivation.liftKaehlerDifferential_comp_D]

/-- A family of elements that are integral over `k[x]` and divide the coordinates. -/
def IsAdmissible (y : Fin N → M) : Prop :=
  ∀ i, y i ≠ 0 ∧ (polToM k N M).IsIntegralElem (y i) ∧
    ∃ s, (polToM k N M).IsIntegralElem s ∧ y i * s = coordN k N M i

/-- The coefficient of the form `dy₀/y₀ ∧ … ∧ dy_{N-1}/y_{N-1}`. -/
noncomputable def logDetN (y : Fin N → M) : M :=
  (Matrix.of fun i j ↦ logN k N M j (y i) / y i : Matrix (Fin N) (Fin N) M).det

/-- The statement proved by induction in `flagStatement`: see the header. -/
def FlagStatement (k : Type u) [Field k] (N : ℕ) : Prop :=
  ∀ (M : Type u) [Field M] [Algebra (RatN k N) M] [Algebra k M] [IsScalarTower k (RatN k N) M]
    [FiniteDimensional (RatN k N) M] [Algebra.IsSeparable (RatN k N) M] (y₀ : Fin N → M),
    IsAdmissible k N M y₀ →
    (∃ V : ValuationSubring M, (∀ a, polToM k N M a ∈ V) ∧ ∀ i, y₀ i ∈ V.nonunits) →
    ∃ (S : Subring M) (sp : S →+* k), (∀ c : k, ∃ h : algebraMap k M c ∈ S, sp ⟨_, h⟩ = c) ∧
      (∀ x, (polToM k N M).IsIntegralElem x → x ∈ S) ∧
      ∀ y, IsAdmissible k N M y → ∃ (h : logDetN k N M y ∈ S) (q : ℚ), 0 ≤ q ∧
        sp ⟨_, h⟩ = (q : k) ∧ (y = y₀ → 0 < q)

end Statement

section Base

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- The case of no variable: `M = k`. -/
theorem flagStatement_zero : FlagStatement k 0 := by
  intro M _ _ _ _ _ _ y₀ _ _
  have hint : Algebra.IsIntegral k M := by
    have h1 : Function.Surjective (algebraMap k (RatN k 0)) := by
      intro x
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := PolN k 0) x
      refine ⟨coeff 0 a / coeff 0 b, ?_⟩
      have h (c : PolN k 0) : algebraMap k (RatN k 0) (coeff 0 c) =
          algebraMap (PolN k 0) (RatN k 0) c := by
        rw [IsScalarTower.algebraMap_apply k (PolN k 0), MvPolynomial.algebraMap_eq,
          ← eq_C_of_isEmpty c]
      rw [map_div₀, h, h]
    have h2 : Algebra.IsIntegral k (RatN k 0) := ⟨fun x ↦ by
      obtain ⟨c, rfl⟩ := h1 x
      exact isIntegral_algebraMap⟩
    exact Algebra.IsIntegral.trans (RatN k 0)
  have hsurj : Function.Surjective (algebraMap k M) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral.surjective
  let e : k ≃+* M := RingEquiv.ofBijective (algebraMap k M)
    ⟨(algebraMap k M).injective, hsurj⟩
  refine ⟨⊤, (e.symm : M →+* k).comp (Subring.subtype ⊤), fun c ↦ ⟨trivial, ?_⟩,
    fun _ _ ↦ trivial, fun y _ ↦ ⟨trivial, 1, zero_le_one, ?_, fun _ ↦ zero_lt_one⟩⟩
  · exact e.symm_apply_apply c
  · have : logDetN k 0 M y = 1 := Matrix.det_isEmpty
    change e.symm (logDetN k 0 M y) = _
    rw [this, map_one, Rat.cast_one]

end Base

section Step

-- All the statements below are about the same tower `k ⊆ k(x) ⊆ M` and the same place.
set_option linter.unusedSectionVars false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}
  {M : Type u} [Field M] [Algebra (RatN k (n + 1)) M] [Algebra k M]
  [IsScalarTower k (RatN k (n + 1)) M] [FiniteDimensional (RatN k (n + 1)) M]
  [Algebra.IsSeparable (RatN k (n + 1)) M] {v : Valuation M ℤᵐ⁰}

attribute [local instance 50] polRingAlgebra valuationSubringAlgebra

/-- The polynomials in the first `n` variables, among those in `n + 1` variables. -/
noncomputable def renameCastSucc (k : Type u) [Field k] (n : ℕ) : PolN k n →ₐ[k] PolN k (n + 1) :=
  rename fun j ↦ ULift.up j.down.castSucc

lemma not_dvd_renameCastSucc {p : PolN k n} (hp : p ≠ 0) :
    ¬ (X (ULift.up (Fin.last n)) : PolN k (n + 1)) ∣ renameCastSucc k n p := by
  rintro ⟨q, hq⟩
  -- put the last variable equal to `0`
  let φ : PolN k (n + 1) →ₐ[k] PolN k n :=
    aeval fun j ↦ Fin.lastCases (motive := fun _ ↦ PolN k n) 0 (fun i ↦ X (ULift.up i)) j.down
  have h1 : φ (renameCastSucc k n p) = p := by
    rw [renameCastSucc, aeval_rename]
    conv_rhs => rw [← aeval_X_left_apply p]
    congr 2
    funext ⟨i⟩
    simp
  have h2 : φ (X (ULift.up (Fin.last n))) = 0 := by simp [φ]
  rw [hq, map_mul, h2, zero_mul] at h1
  exact hp h1.symm

variable [IsDiscreteValuationRing (primeValuationSubring
    (X (ULift.up (Fin.last n)) : PolRing k n) (prime_coord (Fin.last n)))]
  (hv : v ∈ places (primeValuationSubring (X (ULift.up (Fin.last n)) : PolRing k n)
    (prime_coord (Fin.last n))) M)

include hv

lemma valuation_polToM_le_one (a : PolN k (n + 1)) : v (polToM k (n + 1) M a) ≤ 1 :=
  (valuation_algebraMap_le_one_iff hv).2 (algebraMap_mem_primeValuationSubring _ _ _)

lemma valuation_polToM_eq_one {a : PolN k (n + 1)} (ha : ¬ X (ULift.up (Fin.last n)) ∣ a) :
    v (polToM k (n + 1) M a) = 1 := by
  refine valuation_algebraMap_eq_one hv (algebraMap_mem_primeValuationSubring _ _ _)
    (inv_mem_primeValuationSubring _ ha) (algebraMap_ne_zero' ?_)
  rintro rfl
  exact ha (dvd_zero _)

lemma valuation_le_one_of_isIntegralElem {x : M} (hx : (polToM k (n + 1) M).IsIntegralElem x) :
    v x ≤ 1 := by
  obtain ⟨f, hf, hfx⟩ := hx
  have : IsIntegral v.valuationSubring x := by
    refine ⟨f.map ((polToM k (n + 1) M).codRestrict v.valuationSubring.toSubring
      (valuation_polToM_le_one hv)), hf.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hfx
  obtain ⟨c, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := v.valuationSubring) (K := M)).1 this
  exact c.2

/-- The polynomials in the first `n` variables, in the residue field. -/
noncomputable def polToResidue : PolN k n →+* IsLocalRing.ResidueField v.valuationSubring :=
  (IsLocalRing.residue v.valuationSubring).comp
    (((polToM k (n + 1) M).comp (renameCastSucc k n).toRingHom).codRestrict
      v.valuationSubring.toSubring fun _ ↦ valuation_polToM_le_one hv _)

lemma polToResidue_apply (p : PolN k n) : polToResidue hv p =
    IsLocalRing.residue v.valuationSubring
      ⟨polToM k (n + 1) M (renameCastSucc k n p), valuation_polToM_le_one hv _⟩ := rfl

lemma polToResidue_injective : Function.Injective (polToResidue hv) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra h0
  rw [polToResidue_apply, residue_eq_zero_iff_lt,
    valuation_polToM_eq_one hv (not_dvd_renameCastSucc h0)] at hp
  exact lt_irrefl _ hp

/-- The residue field is an extension of the field of rational functions in the first `n`
variables. -/
@[reducible] noncomputable def residueAlgebra :
    Algebra (RatN k n) (IsLocalRing.ResidueField v.valuationSubring) :=
  (IsFractionRing.lift (polToResidue_injective hv)).toAlgebra

/-- The residue field is an extension of `k`. -/
@[reducible] noncomputable def residueAlgebraBase :
    Algebra k (IsLocalRing.ResidueField v.valuationSubring) :=
  ((polToResidue hv).comp (algebraMap k (PolN k n))).toAlgebra

lemma residueAlgebra_algebraMap (p : PolN k n) :
    (residueAlgebra hv).algebraMap (algebraMap (PolN k n) (RatN k n) p) = polToResidue hv p :=
  IsFractionRing.lift_algebraMap _ _

/-- A constant, in the residue field. -/
lemma residueAlgebraBase_algebraMap (c : k) : (residueAlgebraBase hv).algebraMap c =
    IsLocalRing.residue v.valuationSubring ⟨algebraMap k M c, by
      rw [IsScalarTower.algebraMap_apply k (RatN k (n + 1)) M,
        IsScalarTower.algebraMap_apply k (PolN k (n + 1)) (RatN k (n + 1))]
      exact valuation_polToM_le_one hv _⟩ := by
  change polToResidue hv (algebraMap k (PolN k n) c) = _
  rw [polToResidue_apply]
  congr 2
  rw [renameCastSucc, MvPolynomial.algebraMap_eq, rename_C, IsScalarTower.algebraMap_apply k
    (RatN k (n + 1)) M, IsScalarTower.algebraMap_apply k (PolN k (n + 1)) (RatN k (n + 1))]
  rfl

lemma residue_isScalarTower :
    letI := residueAlgebra hv
    letI := residueAlgebraBase hv
    IsScalarTower k (RatN k n) (IsLocalRing.ResidueField v.valuationSubring) := by
  let _ := residueAlgebra hv
  let _ := residueAlgebraBase hv
  refine IsScalarTower.of_algebraMap_eq fun c ↦ ?_
  rw [IsScalarTower.algebraMap_apply k (PolN k n) (RatN k n)]
  exact (residueAlgebra_algebraMap hv _).symm

/-- The residue of an element of `K` lies in the field of rational functions in the first `n`
variables. -/
lemma exists_residueAlgebra_eq (a : primeValuationSubring
    (X (ULift.up (Fin.last n)) : PolRing k n) (prime_coord (Fin.last n)))
    (ha : v (algebraMap (RatN k (n + 1)) M a) ≤ 1) :
    ∃ b : RatN k n, (residueAlgebra hv).algebraMap b =
      IsLocalRing.residue v.valuationSubring ⟨algebraMap (RatN k (n + 1)) M a, ha⟩ := by
  let _ := residueAlgebra hv
  -- the case of a polynomial: put the last variable equal to `0`
  have hpol (p : PolN k (n + 1)) : ∃ q : PolN k n,
      IsLocalRing.residue v.valuationSubring
        ⟨polToM k (n + 1) M p, valuation_polToM_le_one hv p⟩ = polToResidue hv q := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      refine ⟨C c, ?_⟩
      rw [polToResidue_apply]
      congr 2
      rw [renameCastSucc, rename_C]
    | add p q hp hq =>
      obtain ⟨p', hp'⟩ := hp
      obtain ⟨q', hq'⟩ := hq
      refine ⟨p' + q', ?_⟩
      rw [RingHom.map_add (polToResidue hv), ← hp', ← hq', ← map_add]
      congr 1
      exact Subtype.ext (map_add _ _ _)
    | mul_X p i hp =>
      obtain ⟨p', hp'⟩ := hp
      obtain ⟨i⟩ := i
      have h1 : IsLocalRing.residue v.valuationSubring
          ⟨polToM k (n + 1) M (p * X (ULift.up i)), valuation_polToM_le_one hv _⟩ =
          polToResidue hv p' * IsLocalRing.residue v.valuationSubring
            ⟨polToM k (n + 1) M (X (ULift.up i)), valuation_polToM_le_one hv _⟩ := by
        rw [← hp', ← map_mul]
        congr 1
        exact Subtype.ext (map_mul _ _ _)
      rw [h1]
      induction i using Fin.lastCases with
      | last =>
        refine ⟨0, ?_⟩
        have h2 : IsLocalRing.residue v.valuationSubring
            ⟨polToM k (n + 1) M (X (ULift.up (Fin.last n))), valuation_polToM_le_one hv _⟩ = 0 := by
          rw [residue_eq_zero_iff_lt]
          refine (valuation_algebraMap_lt_one_iff hv ⟨_, algebraMap_mem_primeValuationSubring _ _
            (X (ULift.up (Fin.last n)))⟩).2 ?_
          rw [(isDiscreteValuationRing_primeValuationSubring _ _).2]
          exact Ideal.mem_span_singleton_self _
        rw [h2, mul_zero, map_zero]
      | cast i =>
        refine ⟨p' * X (ULift.up i), ?_⟩
        rw [map_mul]
        congr 1
        rw [polToResidue_apply]
        congr 2
        rw [renameCastSucc, rename_X]
  obtain ⟨p, q, hq, hpq⟩ := a.2
  obtain ⟨p', hp'⟩ := hpol p
  obtain ⟨q', hq'⟩ := hpol q
  have hq'0 : polToResidue hv q' ≠ 0 := by
    rw [← hq', Ne, residue_eq_zero_iff_lt, valuation_polToM_eq_one hv hq]
    exact lt_irrefl _
  refine ⟨algebraMap _ (RatN k n) p' / algebraMap _ (RatN k n) q', ?_⟩
  rw [map_div₀, residueAlgebra_algebraMap, residueAlgebra_algebraMap, div_eq_iff hq'0, ← hp',
    ← hq', ← map_mul]
  congr 1
  apply Subtype.ext
  change polToM k (n + 1) M p = algebraMap (RatN k (n + 1)) M a * polToM k (n + 1) M q
  change algebraMap (RatN k (n + 1)) M (algebraMap _ _ p) = algebraMap (RatN k (n + 1)) M a *
    algebraMap (RatN k (n + 1)) M (algebraMap _ _ q)
  rw [← map_mul]
  exact congrArg _ hpq.symm

lemma residue_finiteDimensional :
    letI := residueAlgebra hv
    FiniteDimensional (RatN k n) (IsLocalRing.ResidueField v.valuationSubring) := by
  let _ := residueAlgebra hv
  set A := primeValuationSubring (X (ULift.up (Fin.last n)) : PolRing k n)
    (prime_coord (Fin.last n)) with hA
  obtain ⟨w, hw⟩ := id hv
  replace hw : w.valuation M = v := hw
  have hfin : Module.Finite A (integralClosure A M) :=
    IsIntegralClosure.finite A (RatN k (n + 1)) M (integralClosure A M)
  obtain ⟨T, hT⟩ := hfin
  have hBle (b : integralClosure A M) : v (b : M) ≤ 1 := hw ▸ w.valuation_le_one b
  let r (b : integralClosure A M) : IsLocalRing.ResidueField v.valuationSubring :=
    IsLocalRing.residue _ ⟨(b : M), hBle b⟩
  have hspan (b : integralClosure A M) : r b ∈ Submodule.span (RatN k n) (r '' T) := by
    have hb : b ∈ Submodule.span A (T : Set (integralClosure A M)) := hT ▸ Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem b hb => exact Submodule.subset_span ⟨b, hb, rfl⟩
    | zero =>
      have : r 0 = 0 := by
        rw [residue_eq_zero_iff_lt]
        simp
      rw [this]
      exact zero_mem _
    | add b c _ _ hb hc =>
      have : r (b + c) = r b + r c := by
        rw [← map_add]
        exact congrArg _ (Subtype.ext rfl)
      rw [this]
      exact add_mem hb hc
    | smul a b _ hb =>
      have hale : v (algebraMap (RatN k (n + 1)) M a) ≤ 1 :=
        (valuation_algebraMap_le_one_iff hv).2 a.2
      obtain ⟨c, hc⟩ := exists_residueAlgebra_eq hv a hale
      have : r (a • b) = c • r b := by
        rw [Algebra.smul_def c, hc, ← map_mul]
        refine congrArg (IsLocalRing.residue v.valuationSubring) (Subtype.ext ?_)
        change ((a • b : integralClosure A M) : M) = algebraMap (RatN k (n + 1)) M a * (b : M)
        rw [Algebra.smul_def]
        rfl
      rw [this]
      exact Submodule.smul_mem _ _ hb
  refine ⟨⟨(T.finite_toSet.image r).toFinset, ?_⟩⟩
  rw [Set.Finite.coe_toFinset, eq_top_iff]
  intro z _
  obtain ⟨⟨x, hx⟩, rfl⟩ := IsLocalRing.residue_surjective z
  obtain ⟨b, hb⟩ := w.exists_valuation_sub_lt_of_integer (K := M) (x := x) (hw ▸ hx) 1
  rw [Units.val_one, hw] at hb
  have : IsLocalRing.residue v.valuationSubring ⟨x, hx⟩ = r b := by
    rw [← sub_eq_zero, ← map_sub]
    have hlt : v (x - (b : M)) < 1 := by
      rw [Valuation.map_sub_swap]
      exact hb
    exact (residue_eq_zero_iff_lt _ hlt.le).2 hlt
  rw [this]
  exact hspan b

/-- The derivations `x_j ∂/∂x_j` are logarithmic at the place. -/
lemma valuation_logN_le (j : Fin (n + 1)) (x : M) : v (logN k (n + 1) M j x) ≤ v x :=
  valuation_logPartial_prime (k := k) (E := M) (Fin.last n) (prime_coord (Fin.last n)) hv j x

/-- The derivation `x_n ∂/∂x_n` kills the residue field. -/
lemma valuation_logN_last_lt_one {x : M} (hx : v x ≤ 1) :
    v (logN k (n + 1) M (Fin.last n) x) < 1 := by
  have := charZero_fractionRing (k := k) (n := n)
  have hn := natCast_inv_mem _ (algebraMap_mem_prime (k := k) (X (ULift.up (Fin.last n)))
    (prime_coord (Fin.last n)))
  refine valuation_derivation_lt_one_of_mem_places hn hv
    (isDiscreteValuationRing_primeValuationSubring _ _).2 _ (fun a ↦ ?_) x hx
  refine ⟨⟨_, pderivF_mem_primeValuationSubring (ULift.up (Fin.last n)) _ _ a.2⟩, ?_⟩
  change logPartial k n M (Fin.last n) (algebraMap (RatField k n) M a) = _
  rw [logPartial_apply, extPderiv_algebraMap_fr, map_mul, mul_comm]

/-- The derivations `x_j ∂/∂x_j`, `j < n`, induce the derivations `x_j ∂/∂x_j` of the residue
field. -/
lemma residue_logN (j : Fin n) {x : M} (hx : v x ≤ 1) :
    letI := residueAlgebra hv
    letI := residueAlgebraBase hv
    haveI := residue_isScalarTower hv
    haveI := residue_finiteDimensional hv
    IsLocalRing.residue v.valuationSubring
      ⟨logN k (n + 1) M j.castSucc x, (valuation_logN_le hv _ x).trans hx⟩ =
      logN k n (IsLocalRing.ResidueField v.valuationSubring) j
        (IsLocalRing.residue v.valuationSubring ⟨x, hx⟩) := by
  let _ := residueAlgebra hv
  let _ := residueAlgebraBase hv
  have := residue_isScalarTower hv
  have := residue_finiteDimensional hv
  have : CharZero (RatN k n) := charZero_of_injective_algebraMap (algebraMap k (RatN k n)).injective
  let κ := IsLocalRing.ResidueField v.valuationSubring
  let L := logN k (n + 1) M j.castSucc
  let lift (z : κ) : v.valuationSubring := (IsLocalRing.residue_surjective z).choose
  have hlift (z : κ) : IsLocalRing.residue _ (lift z) = z :=
    (IsLocalRing.residue_surjective z).choose_spec
  have hLle (x : v.valuationSubring) : v (L x) ≤ 1 := (valuation_logN_le hv _ _).trans x.2
  let δ (z : κ) : κ := IsLocalRing.residue v.valuationSubring ⟨L (lift z), hLle _⟩
  have hδ (x : v.valuationSubring) : δ (IsLocalRing.residue _ x) =
      IsLocalRing.residue v.valuationSubring ⟨L x, hLle x⟩ := by
    rw [← sub_eq_zero]
    change IsLocalRing.residue v.valuationSubring ⟨L (lift _), hLle _⟩ - _ = 0
    rw [← map_sub]
    have h1 : v ((lift (IsLocalRing.residue _ x) : M) - x) < 1 := by
      have h2 : IsLocalRing.residue v.valuationSubring (lift (IsLocalRing.residue _ x) - x) = 0 := by
        rw [map_sub, hlift, sub_self]
      exact (residue_eq_zero_iff_lt v _).1 h2
    have h3 : v (L (lift (IsLocalRing.residue _ x)) - L x) < 1 := by
      rw [← map_sub]
      exact (valuation_logN_le hv _ _).trans_lt h1
    exact (residue_eq_zero_iff_lt v h3.le).2 h3
  have hadd (z w : κ) : δ (z + w) = δ z + δ w := by
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
    obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective w
    rw [← map_add, hδ, hδ, hδ, ← map_add]
    exact congrArg _ (Subtype.ext (map_add L _ _))
  have hmul (z w : κ) : δ (z * w) = z * δ w + w * δ z := by
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
    obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective w
    rw [← map_mul, hδ, hδ, hδ, ← map_mul, ← map_mul, ← map_add]
    refine congrArg _ (Subtype.ext ?_)
    exact L.leibniz _ _
  have hconst (c : k) : δ (algebraMap k κ c) = 0 := by
    rw [residueAlgebraBase_algebraMap hv, hδ]
    have : L (algebraMap k M c) = 0 := L.map_algebraMap c
    rw [residue_eq_zero_iff_lt, this, map_zero]
    exact zero_lt_one
  let Δ : Derivation k κ κ := Derivation.mk'
    { toFun := δ
      map_add' := hadd
      map_smul' := fun c z ↦ by
        rw [Algebra.smul_def, hmul, hconst, mul_zero, add_zero, RingHom.id_apply,
          Algebra.smul_def] }
    fun z w ↦ hmul z w
  have hΔ : Δ = logN k n κ j := by
    refine derivation_ext_coordN k n κ fun i ↦ ?_
    rw [logN_coordN]
    have hc : coordN k n κ i = IsLocalRing.residue v.valuationSubring
        ⟨coordN k (n + 1) M i.castSucc, valuation_polToM_le_one hv _⟩ := by
      change algebraMap (RatN k n) κ (algebraMap _ _ (X (ULift.up i))) = _
      rw [residueAlgebra_algebraMap hv, polToResidue_apply]
      congr 2
      rw [renameCastSucc, rename_X]
    change δ (coordN k n κ i) = _
    rw [hc, hδ]
    have hcoord := logN_coordN k (n + 1) M j.castSucc i.castSucc
    by_cases hij : j = i
    · rw [ite_eq_left hij]
      rw [ite_eq_left (congrArg Fin.castSucc hij)] at hcoord
      congr 2
    · rw [ite_eq_right hij, residue_eq_zero_iff_lt]
      rw [ite_eq_right (fun h ↦ hij (Fin.castSucc_injective n h))] at hcoord
      rw [hcoord, map_zero]
      exact zero_lt_one
  have hfinal := hδ ⟨x, hx⟩
  change Δ _ = _ at hfinal
  rw [hΔ] at hfinal
  exact hfinal.symm

/-- A rational function of the values: if `y` is an integer of the place, non-zero, the residue of
`x_n ∂_n(y) / y` is a rational number `≥ 0`, and it is `> 0` if `y` is a non-unit. -/
lemma exists_rat_residue_logN_last {y : M} (hy : v y ≤ 1) (hy0 : y ≠ 0) :
    ∃ (h : v (logN k (n + 1) M (Fin.last n) y / y) ≤ 1) (q : ℚ), 0 ≤ q ∧
      IsLocalRing.residue v.valuationSubring ⟨_, h⟩ =
        (residueAlgebraBase hv).algebraMap (q : k) ∧ (v y < 1 → 0 < q) := by
  have hvy : v y ≠ 0 := (v.ne_zero_iff).2 hy0
  have h1 : v (logN k (n + 1) M (Fin.last n) y / y) ≤ 1 := by
    rw [map_div₀]
    exact div_le_one_of_le₀ (valuation_logN_le hv _ y) zero_le
  let _ := residueAlgebraBase hv
  have : CharZero (IsLocalRing.ResidueField v.valuationSubring) :=
    charZero_of_injective_algebraMap (algebraMap k (IsLocalRing.ResidueField
      v.valuationSubring)).injective
  set ξ := coordN k (n + 1) M (Fin.last n) with hξ
  have hξlt : v ξ < 1 := by
    refine (valuation_algebraMap_lt_one_iff hv ⟨_, algebraMap_mem_primeValuationSubring _ _
      (X (ULift.up (Fin.last n)))⟩).2 ?_
    rw [(isDiscreteValuationRing_primeValuationSubring _ _).2]
    exact Ideal.mem_span_singleton_self _
  have hξ0 : ξ ≠ 0 := by
    intro h
    exact X_ne_zero _ (polToM_injective k (n + 1) M (h.trans (map_zero _).symm))
  have hvξ : v ξ ≠ 0 := (v.ne_zero_iff).2 hξ0
  -- the values are `exp (-a)` and `exp (-e)`
  set i := log (v ξ) with hi
  set j := log (v y) with hj
  have hi' : v ξ = exp i := (exp_log hvξ).symm
  have hj' : v y = exp j := (exp_log hvy).symm
  have hineg : i < 0 := by
    rw [hi', ← exp_zero, exp_lt_exp] at hξlt
    exact hξlt
  have hjneg : j ≤ 0 := by
    rw [hj', ← exp_zero, exp_le_exp] at hy
    exact hy
  set e := i.natAbs with he
  set a := j.natAbs with ha
  have he' : (e : ℤ) = -i := by rw [he, Int.natCast_natAbs, abs_of_neg hineg]
  have ha' : (a : ℤ) = -j := by rw [ha, Int.natCast_natAbs, abs_of_nonpos hjneg]
  have he0 : (e : ℚ) ≠ 0 := by
    have : e ≠ 0 := by omega
    exact_mod_cast this
  -- the unit `u = y ^ e / ξ ^ a`
  set u := y ^ e / ξ ^ a with hu
  have hvu : v u = 1 := by
    rw [hu, map_div₀, map_pow, map_pow, hi', hj', ← exp_nsmul, ← exp_nsmul, ← exp_sub]
    have : e • j - a • i = 0 := by
      rw [nsmul_eq_mul, nsmul_eq_mul, he', ha']
      ring
    rw [this, exp_zero]
  have hu0 : u ≠ 0 := (v.ne_zero_iff).1 (by rw [hvu]; exact one_ne_zero)
  have hyu : y ^ e = ξ ^ a * u := by
    rw [hu, mul_div_cancel₀ _ (pow_ne_zero _ hξ0)]
  -- logarithmic derivatives
  let L := logN k (n + 1) M (Fin.last n)
  have hLξ : L ξ = ξ := by
    have := logN_coordN k (n + 1) M (Fin.last n) (Fin.last n)
    rwa [ite_eq_left rfl] at this
  have hpow (x : M) (hx : x ≠ 0) (m : ℕ) : L (x ^ m) / x ^ m = m * (L x / x) := by
    rw [Derivation.leibniz_pow]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, pow_succ]
      field_simp
  have hmul (x z : M) (hx : x ≠ 0) (hz : z ≠ 0) : L (x * z) / (x * z) = L x / x + L z / z := by
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    field_simp
    ring
  have key : (e : M) * (L y / y) = a + L u / u := by
    rw [← hpow y hy0, hyu, hmul _ _ (pow_ne_zero _ hξ0) hu0, hpow ξ hξ0, hLξ, div_self hξ0, mul_one]
  have hLu : v (L u / u) < 1 := by
    rw [map_div₀, hvu, div_one]
    exact valuation_logN_last_lt_one hv hvu.le
  refine ⟨h1, (a : ℚ) / e, by positivity, ?_, fun hlt ↦ ?_⟩
  · have hres : (e : IsLocalRing.ResidueField v.valuationSubring) *
        IsLocalRing.residue v.valuationSubring ⟨_, h1⟩ = a := by
      have h2 : IsLocalRing.residue v.valuationSubring ⟨L u / u, hLu.le⟩ = 0 :=
        (residue_eq_zero_iff_lt v _).2 hLu
      have h3 : ((e : v.valuationSubring)) * ⟨_, h1⟩ = (a : v.valuationSubring) +
          ⟨L u / u, hLu.le⟩ := Subtype.ext (by simpa using key)
      have h4 := congrArg (IsLocalRing.residue v.valuationSubring) h3
      rw [map_mul, map_add, map_natCast, map_natCast, h2, add_zero] at h4
      exact h4
    have he0' : (e : IsLocalRing.ResidueField v.valuationSubring) ≠ 0 := by
      have : e ≠ 0 := by omega
      exact_mod_cast this
    change _ = algebraMap k (IsLocalRing.ResidueField v.valuationSubring) _
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, map_div₀, map_natCast, map_natCast,
      eq_div_iff he0', mul_comm]
    exact hres
  · have hjlt : j < 0 := by
      rw [hj', ← exp_zero, exp_lt_exp] at hlt
      exact hlt
    have ha0 : 0 < a := by omega
    have he1 : 0 < e := by omega
    positivity

/-- Put the last variable equal to `0`. -/
noncomputable def killLast (k : Type u) [Field k] (n : ℕ) : PolN k (n + 1) →ₐ[k] PolN k n :=
  aeval fun j ↦ Fin.lastCases (motive := fun _ ↦ PolN k n) 0 (fun i ↦ X (ULift.up i)) j.down

omit hv in
lemma killLast_renameCastSucc (p : PolN k n) : killLast k n (renameCastSucc k n p) = p := by
  rw [killLast, renameCastSucc, aeval_rename]
  conv_rhs => rw [← aeval_X_left_apply p]
  congr 2
  funext ⟨i⟩
  simp

/-- The residue of a polynomial: put the last variable equal to `0`. -/
lemma residue_polToM (p : PolN k (n + 1)) :
    IsLocalRing.residue v.valuationSubring
      ⟨polToM k (n + 1) M p, valuation_polToM_le_one hv p⟩ =
      polToResidue hv (killLast k n p) := by
  let φ : PolN k (n + 1) →+* IsLocalRing.ResidueField v.valuationSubring :=
    (IsLocalRing.residue v.valuationSubring).comp ((polToM k (n + 1) M).codRestrict
      v.valuationSubring.toSubring (valuation_polToM_le_one hv))
  have h : φ = (polToResidue hv).comp (killLast k n).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c ↦ ?_) fun ⟨i⟩ ↦ ?_
    · have h1 : killLast k n (C c) = C c := by
        rw [killLast, aeval_C, MvPolynomial.algebraMap_eq]
      change _ = polToResidue hv (killLast k n (C c))
      rw [h1, polToResidue_apply, renameCastSucc, rename_C]
      rfl
    · change _ = polToResidue hv (killLast k n (X (ULift.up i)))
      rw [killLast, aeval_X]
      induction i using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last, map_zero]
        refine (residue_eq_zero_iff_lt v _).2 ?_
        refine (valuation_algebraMap_lt_one_iff hv ⟨_, algebraMap_mem_primeValuationSubring _ _
          (X (ULift.up (Fin.last n)))⟩).2 ?_
        rw [(isDiscreteValuationRing_primeValuationSubring _ _).2]
        exact Ideal.mem_span_singleton_self _
      | cast i =>
        simp only [Fin.lastCases_castSucc]
        rw [polToResidue_apply, renameCastSucc, rename_X]
        rfl
  exact DFunLike.congr_fun h p

/-- An element integral over the polynomial ring has an integral residue. -/
lemma residue_isIntegralElem {x : M} (hx : (polToM k (n + 1) M).IsIntegralElem x) :
    (polToResidue hv).IsIntegralElem (IsLocalRing.residue v.valuationSubring
      ⟨x, valuation_le_one_of_isIntegralElem hv hx⟩) := by
  have hx' := valuation_le_one_of_isIntegralElem hv hx
  obtain ⟨f, hf, hfx⟩ := id hx
  refine ⟨f.map (killLast k n).toRingHom, hf.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  let g : PolN k (n + 1) →+* v.valuationSubring := (polToM k (n + 1) M).codRestrict
    v.valuationSubring.toSubring (valuation_polToM_le_one hv)
  have h1 : (polToResidue hv).comp (killLast k n).toRingHom =
      (IsLocalRing.residue v.valuationSubring).comp g :=
    RingHom.ext fun p ↦ (residue_polToM hv p).symm
  have h2 : Polynomial.eval₂ g ⟨x, hx'⟩ f = 0 := by
    apply Subtype.ext
    have h3 := Polynomial.hom_eval₂ f g v.valuationSubring.subtype ⟨x, hx'⟩
    exact h3.trans hfx
  rw [h1, ← Polynomial.hom_eval₂, h2, map_zero]

lemma valuation_admissible_le {y : Fin (n + 1) → M} (hy : IsAdmissible k (n + 1) M y)
    (i : Fin (n + 1)) : v (y i) ≤ 1 :=
  valuation_le_one_of_isIntegralElem hv (hy i).2.1

lemma valuation_admissible_eq_one {y : Fin (n + 1) → M} (hy : IsAdmissible k (n + 1) M y)
    (i : Fin n) : v (y i.castSucc) = 1 := by
  obtain ⟨-, -, t, ht, hyt⟩ := hy i.castSucc
  have h1 : v (coordN k (n + 1) M i.castSucc) = 1 := by
    refine valuation_polToM_eq_one hv ?_
    have := not_dvd_renameCastSucc (k := k) (n := n) (X_ne_zero (ULift.up i))
    rwa [renameCastSucc, rename_X] at this
  rw [← hyt, map_mul] at h1
  refine le_antisymm (valuation_admissible_le hv hy _) ?_
  calc (1 : ℤᵐ⁰) = v (y i.castSucc) * v t := h1.symm
    _ ≤ v (y i.castSucc) * 1 := mul_le_mul' le_rfl (valuation_le_one_of_isIntegralElem hv ht)
    _ = _ := mul_one _

/-- The residues of an admissible family. -/
noncomputable def residueFamily {y : Fin (n + 1) → M} (hy : IsAdmissible k (n + 1) M y)
    (i : Fin n) : IsLocalRing.ResidueField v.valuationSubring :=
  IsLocalRing.residue v.valuationSubring ⟨y i.castSucc, valuation_admissible_le hv hy _⟩

lemma residueFamily_ne_zero {y : Fin (n + 1) → M} (hy : IsAdmissible k (n + 1) M y) (i : Fin n) :
    residueFamily hv hy i ≠ 0 := by
  rw [residueFamily, Ne, residue_eq_zero_iff_lt, valuation_admissible_eq_one hv hy]
  exact lt_irrefl _

lemma polToM_residue :
    letI := residueAlgebra hv
    polToM k n (IsLocalRing.ResidueField v.valuationSubring) = polToResidue hv :=
  RingHom.ext fun p ↦ residueAlgebra_algebraMap hv p

lemma residueFamily_isAdmissible {y : Fin (n + 1) → M} (hy : IsAdmissible k (n + 1) M y) :
    letI := residueAlgebra hv
    IsAdmissible k n (IsLocalRing.ResidueField v.valuationSubring) (residueFamily hv hy) := by
  let _ := residueAlgebra hv
  intro i
  obtain ⟨-, hyi, t, ht, hyt⟩ := hy i.castSucc
  refine ⟨residueFamily_ne_zero hv hy i, ?_, IsLocalRing.residue v.valuationSubring
    ⟨t, valuation_le_one_of_isIntegralElem hv ht⟩, ?_, ?_⟩
  · rw [polToM_residue hv]
    exact residue_isIntegralElem hv hyi
  · rw [polToM_residue hv]
    exact residue_isIntegralElem hv ht
  · rw [residueFamily, ← map_mul]
    change _ = algebraMap (RatN k n) _ (algebraMap _ _ (X (ULift.up i)))
    rw [residueAlgebra_algebraMap hv, polToResidue_apply]
    refine congrArg (IsLocalRing.residue v.valuationSubring) (Subtype.ext ?_)
    change y i.castSucc * t = polToM k (n + 1) M (renameCastSucc k n (X (ULift.up i)))
    rw [hyt, renameCastSucc, rename_X]

/-- **The residue of a logarithmic form**: it is the product of a rational number `≥ 0` and of the
logarithmic form of the residues. -/
lemma residue_logDetN {y : Fin (n + 1) → M} (hy : IsAdmissible k (n + 1) M y) :
    letI := residueAlgebra hv
    letI := residueAlgebraBase hv
    haveI := residue_isScalarTower hv
    haveI := residue_finiteDimensional hv
    ∃ (h : v (logDetN k (n + 1) M y) ≤ 1) (q : ℚ), 0 ≤ q ∧ (v (y (Fin.last n)) < 1 → 0 < q) ∧
      IsLocalRing.residue v.valuationSubring ⟨_, h⟩ =
        algebraMap k (IsLocalRing.ResidueField v.valuationSubring) (q : k) *
          logDetN k n (IsLocalRing.ResidueField v.valuationSubring) (residueFamily hv hy) := by
  let _ := residueAlgebra hv
  let _ := residueAlgebraBase hv
  have := residue_isScalarTower hv
  have := residue_finiteDimensional hv
  have hle (i j : Fin (n + 1)) : v (logN k (n + 1) M j (y i) / y i) ≤ 1 := by
    rw [map_div₀]
    exact div_le_one_of_le₀ (valuation_logN_le hv _ _) zero_le
  let N : Matrix (Fin (n + 1)) (Fin (n + 1)) v.valuationSubring :=
    Matrix.of fun i j ↦ ⟨logN k (n + 1) M j (y i) / y i, hle i j⟩
  have hdet : ((N.det : v.valuationSubring) : M) = logDetN k (n + 1) M y := by
    have := RingHom.map_det v.valuationSubring.subtype N
    exact this
  have hdetle : v (logDetN k (n + 1) M y) ≤ 1 := hdet ▸ N.det.2
  obtain ⟨hl, q, hq, hqres, hqpos⟩ := exists_rat_residue_logN_last hv
    (valuation_admissible_le hv hy (Fin.last n)) (hy (Fin.last n)).1
  refine ⟨hdetle, q, hq, hqpos, ?_⟩
  have h1 : (⟨logDetN k (n + 1) M y, hdetle⟩ : v.valuationSubring) = N.det :=
    Subtype.ext hdet.symm
  rw [h1, residue_det_last v N fun i ↦ ?_]
  · rw [show IsLocalRing.residue v.valuationSubring (N (Fin.last n) (Fin.last n)) =
      algebraMap k (IsLocalRing.ResidueField v.valuationSubring) (q : k) from hqres]
    congr 1
    rw [logDetN]
    congr 1
    ext i j
    rw [Matrix.of_apply, Matrix.of_apply, eq_div_iff (residueFamily_ne_zero hv hy i)]
    have h2 := residue_logN hv j (valuation_admissible_le hv hy i.castSucc)
    refine Eq.trans ?_ h2
    rw [residueFamily, ← map_mul]
    refine congrArg (IsLocalRing.residue v.valuationSubring) (Subtype.ext ?_)
    exact div_mul_cancel₀ _ (hy i.castSucc).1
  · refine (residue_eq_zero_iff_lt v _).2 ?_
    rw [map_div₀, valuation_admissible_eq_one hv hy, div_one]
    exact valuation_logN_last_lt_one hv (valuation_admissible_le hv hy _)

end Step

section Induction

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}

attribute [local instance 50] polRingAlgebra valuationSubringAlgebra

/-- The step of the induction. -/
theorem flagStatement_succ (ih : FlagStatement k n) : FlagStatement k (n + 1) := by
  intro M _ _ _ _ _ _ y₀ hy₀ ⟨V, hVpol, hV⟩
  have := (isDiscreteValuationRing_primeValuationSubring (X (ULift.up (Fin.last n)) : PolRing k n)
    (prime_coord (Fin.last n))).1
  -- the centre of `V`
  let R := integralClosure (PolRing k n) M
  have hRV (x : R) : (x : M) ∈ V := by
    obtain ⟨f, hf, hfx⟩ := x.2
    have : IsIntegral V (x : M) := by
      refine ⟨f.map ((polToM k (n + 1) M).codRestrict V.toSubring hVpol), hf.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      exact hfx
    obtain ⟨c, hc⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V) (K := M)).1 this
    rw [← hc]
    exact c.2
  let 𝔪 : Ideal R := (IsLocalRing.maximalIdeal V).comap
    ((algebraMap R M).codRestrict V.toSubring hRV)
  have h𝔪 : 𝔪.IsPrime := Ideal.comap_isPrime _ _
  have hmem𝔪 (x : R) : x ∈ 𝔪 ↔ (x : M) ∈ V.nonunits := by
    rw [Ideal.mem_comap, ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal]
    exact ⟨fun h ↦ ⟨hRV x, h⟩, fun ⟨_, h⟩ ↦ h⟩
  obtain ⟨hyl0, hyli, t, ht, hyt⟩ := id hy₀ (Fin.last n)
  obtain ⟨v, hv, hvy, hcentre⟩ := exists_place_of_mem_prime (⟨_, hyli⟩ : R) (⟨t, ht⟩ : R)
    (fun h ↦ hyl0 (congrArg Subtype.val h)) (Fin.last n) (Subtype.ext hyt) 𝔪
    ((hmem𝔪 _).2 (hV (Fin.last n)))
  -- the residue field
  let _ := residueAlgebra hv
  let _ := residueAlgebraBase hv
  have := residue_isScalarTower hv
  have := residue_finiteDimensional hv
  have : CharZero (RatN k n) := charZero_of_injective_algebraMap (algebraMap k (RatN k n)).injective
  let κ := IsLocalRing.ResidueField v.valuationSubring
  -- a valuation ring of the residue field
  have hRv (x : R) : v (x : M) ≤ 1 := valuation_le_one_of_isIntegralElem hv x.2
  let ρ : R →+* κ := (IsLocalRing.residue v.valuationSubring).comp
    ((algebraMap R M).codRestrict v.valuationSubring.toSubring hRv)
  have hρ (x : R) : ρ x = IsLocalRing.residue v.valuationSubring ⟨(x : M), hRv x⟩ := rfl
  have hker : RingHom.ker ρ.rangeRestrict ≤ 𝔪 := by
    intro x hx
    rw [RingHom.mem_ker] at hx
    have h1 : ρ x = 0 := congrArg Subtype.val hx
    rw [hρ, residue_eq_zero_iff_lt] at h1
    exact hcentre x h1
  let P : Ideal ρ.range := 𝔪.map ρ.rangeRestrict
  have hP : P.IsPrime := Ideal.map_isPrime_of_surjective ρ.rangeRestrict_surjective hker
  obtain ⟨V', hV'R, hV'P⟩ := exists_valuationSubring_of_prime ρ.range P
  have hV'pol (a : PolN k n) : polToM k n κ a ∈ V' := by
    rw [polToM_residue hv]
    exact hV'R _ ⟨⟨_, isIntegral_algebraMap (x := renameCastSucc k n a)⟩, rfl⟩
  have hV'y (i : Fin n) : residueFamily hv hy₀ i ∈ V'.nonunits := by
    have hi : (⟨_, (hy₀ i.castSucc).2.1⟩ : R) ∈ 𝔪 := (hmem𝔪 _).2 (hV i.castSucc)
    exact (hV'P (ρ.rangeRestrict ⟨_, (hy₀ i.castSucc).2.1⟩)).1 (Ideal.mem_map_of_mem _ hi)
  obtain ⟨S', sp', hc', hint', hmain'⟩ := ih κ (residueFamily hv hy₀)
    (residueFamily_isAdmissible hv hy₀) ⟨V', hV'pol, hV'y⟩
  -- the specialization of `M`
  let S : Subring M :=
    { carrier := {x | ∃ h : v x ≤ 1, IsLocalRing.residue v.valuationSubring ⟨x, h⟩ ∈ S'}
      mul_mem' := by
        rintro x z ⟨hx, hx'⟩ ⟨hz, hz'⟩
        exact ⟨(map_mul v x z).le.trans (mul_le_one' hx hz), by
          have := mul_mem hx' hz'
          rwa [← map_mul] at this⟩
      one_mem' := ⟨(map_one v).le, by
        have : (⟨1, (map_one v).le⟩ : v.valuationSubring) = 1 := rfl
        rw [this, map_one]
        exact one_mem _⟩
      add_mem' := by
        rintro x z ⟨hx, hx'⟩ ⟨hz, hz'⟩
        exact ⟨(v.map_add x z).trans (max_le hx hz), by
          have := add_mem hx' hz'
          rwa [← map_add] at this⟩
      zero_mem' := ⟨(map_zero v).le.trans zero_le, by
        have : (⟨0, (map_zero v).le.trans zero_le⟩ : v.valuationSubring) = 0 := rfl
        rw [this, map_zero]
        exact zero_mem _⟩
      neg_mem' := by
        rintro x ⟨hx, hx'⟩
        exact ⟨(v.map_neg x).le.trans hx, by
          have := neg_mem hx'
          rwa [← map_neg] at this⟩ }
  let red (x : S) : S' := ⟨_, x.2.choose_spec⟩
  let sp : S →+* k := sp'.comp
    { toFun := red
      map_one' := Subtype.ext (map_one (IsLocalRing.residue v.valuationSubring))
      map_mul' := fun x z ↦ Subtype.ext (map_mul (IsLocalRing.residue v.valuationSubring)
        ⟨(x : M), x.2.choose⟩ ⟨(z : M), z.2.choose⟩)
      map_zero' := Subtype.ext (map_zero (IsLocalRing.residue v.valuationSubring))
      map_add' := fun x z ↦ Subtype.ext (map_add (IsLocalRing.residue v.valuationSubring)
        ⟨(x : M), x.2.choose⟩ ⟨(z : M), z.2.choose⟩) }
  have hsp (x : M) (hx : x ∈ S) : sp ⟨x, hx⟩ = sp' ⟨_, hx.choose_spec⟩ := rfl
  refine ⟨S, sp, fun c ↦ ?_, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨hc, hspc⟩ := hc' c
    have h1 := residueAlgebraBase_algebraMap hv c
    have hcv : v (algebraMap k M c) ≤ 1 := by
      rw [IsScalarTower.algebraMap_apply k (RatN k (n + 1)) M,
        IsScalarTower.algebraMap_apply k (PolN k (n + 1)) (RatN k (n + 1))]
      exact valuation_polToM_le_one hv _
    refine ⟨⟨hcv, ?_⟩, ?_⟩
    · rw [← h1]
      exact hc
    · rw [hsp]
      refine Eq.trans ?_ hspc
      exact congrArg sp' (Subtype.ext h1.symm)
  · refine ⟨valuation_le_one_of_isIntegralElem hv hx, hint' _ ?_⟩
    rw [polToM_residue hv]
    exact residue_isIntegralElem hv hx
  · obtain ⟨hle, q, hq, hqpos, hres⟩ := residue_logDetN hv hy
    obtain ⟨hS', q', hq', hspq', hq'pos⟩ := hmain' _ (residueFamily_isAdmissible hv hy)
    obtain ⟨hqS, hspq⟩ := hc' (q : k)
    have hmemS : IsLocalRing.residue v.valuationSubring ⟨logDetN k (n + 1) M y, hle⟩ ∈ S' := by
      rw [hres]
      exact mul_mem hqS hS'
    refine ⟨⟨hle, hmemS⟩, q * q', mul_nonneg hq hq', ?_, ?_⟩
    · rw [hsp]
      have h1 : (⟨_, hmemS⟩ : S') = ⟨_, hqS⟩ * ⟨_, hS'⟩ := Subtype.ext hres
      rw [h1, map_mul, hspq, hspq', Rat.cast_mul]
    · rintro rfl
      exact mul_pos (hqpos hvy) (hq'pos rfl)

/-- **Logarithmic forms at the vertex of a flag**: see the header of the file. -/
theorem flagStatement (N : ℕ) : FlagStatement k N := by
  induction N with
  | zero => exact flagStatement_zero
  | succ n ih => exact flagStatement_succ ih

end Induction

end SGA.SGA1.ExposeXI
