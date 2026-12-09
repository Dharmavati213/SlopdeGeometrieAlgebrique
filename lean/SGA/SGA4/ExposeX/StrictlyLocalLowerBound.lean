/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeX.HenselianDimensionOne
import SGA.SGA4.ExposeX.RationalFunctionDimension
import SGA.SGA2.ExposeIII.Equidimensionality
import SGA.Foundations.CommAlg.FlatDepth
import StacksFrontier.RingTheory.Branches.Completion.BranchCounts
import StacksFrontier.RingTheory.Henselian.Henselization.AlgebraicInCompletion
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianRings.HenselizationTower
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.FractionFieldVanishingBound

/-!
# SGA 4 X 2.4–2.5 for strictly local rings: `cd_ℓ κ(P) ≥ dim A/P`

Let `A` be a strictly henselian noetherian local ring and `ℓ` a prime invertible in `A`. For every
prime `P` of `A`, `cd_ℓ κ(P) ≥ dim A/P`
(`SGA.SGA4.ExposeX.le_etaleCohomologicalDimensionAt_residueField_of_strictlyHenselian`); so some
minimal prime `P` has `cd_ℓ κ(P) ≥ dim A`, which is SGA's `cd_ℓ R(A) ≥ dim A`
(`exists_mem_minimalPrimes_le_etaleCohomologicalDimensionAt`).

This is SGA's proof of 2.4, in the case `cd_ℓ k = 0` used for 2.5 and 3.1: induction on the
dimension of a domain `B`. Take `0 ≠ x ∈ 𝔪`, and a prime `Q` minimal over `x` with
`dim B/Q = dim B - 1`. By induction `cd_ℓ κ(Q) ≥ dim B - 1`. The local ring `B_Q` has dimension one
(Krull's principal ideal theorem); its henselization `H` is noetherian (Stacks 06LJ), flat over
`B_Q` with closed fibre `κ(Q)`, so of dimension one (EGA IV 6.1.1,
`IsLocalRing.ringKrullDim_eq_add_of_flat`). By X 2.3
(`etaleCohomologicalDimensionAt_residueField_eq`), `cd_ℓ κ(q) = cd_ℓ κ(Q) + 1` at a minimal prime
`q` of `H`. Finally `κ(q)` is algebraic over `Frac B` (Stacks 0A1W), so `cd_ℓ κ(q) ≤ cd_ℓ Frac B`.

The finite form of 2.3 applies because every `cd_ℓ κ(Q)` here is finite: `B/Q` is strictly
henselian, and Gabber's bound (Stacks, `isTorsionVanishingBound_spec_fractionRing`) applies. SGA's
hypothesis "`ℓ ≠ 2` or no residue field orderable" holds for strictly local rings (2.5).
-/

universe u

open AlgebraicGeometry AlgebraicGeometry.Scheme IsLocalRing

namespace SGA.SGA4.ExposeX

/-- A local ring of dimension one has a minimal prime other than its maximal ideal. -/
theorem exists_mem_minimalPrimes_ne_maximalIdeal (H : Type*) [CommRing H] [IsLocalRing H]
    (hH : ringKrullDim H = 1) : ∃ q ∈ minimalPrimes H, q ≠ maximalIdeal H := by
  by_contra! h
  have : Ring.KrullDimLE 0 H := Ring.krullDimLE_zero_iff_forall_minimalPrimes_isMaximal.2
    fun q hq ↦ (h q hq) ▸ maximalIdeal.isMaximal H
  have h0 := Ring.krullDimLE_iff.1 this
  rw [hH] at h0
  exact absurd h0 (by decide)

/-- If `a ≥ 0` and `a + 1 = d + 1` in `WithBot ℕ∞`, then `a = d`. -/
theorem withBot_eq_of_add_one_eq {a : WithBot ℕ∞} {d : ℕ} (h0 : 0 ≤ a)
    (h : a + 1 = ((d + 1 : ℕ) : WithBot ℕ∞)) : a = d := by
  have hle : a ≤ ((d + 1 : ℕ) : WithBot ℕ∞) := h ▸ le_add_of_nonneg_right zero_le_one
  induction a using WithBot.recBotCoe with
  | bot => exact absurd h0 (by simp)
  | coe a =>
    induction a using ENat.recTopCoe with
    | top =>
      have h' : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ (((d + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := hle
      exact absurd (WithBot.coe_le_coe.1 h') (by simp)
    | coe a =>
      have : a + 1 = d + 1 := by exact_mod_cast h
      exact_mod_cast (by omega : a = d)

/-- Gabber's bound: the fraction field of a strictly henselian noetherian local domain in which `ℓ`
is invertible has finite `cd_ℓ` (Stacks' `isTorsionVanishingBound_spec_fractionRing`). -/
theorem etaleCohomologicalDimensionAt_fractionRing_ne_top (D : Type u) [CommRing D] [IsDomain D]
    [IsNoetherianRing D] [StrictlyHenselianLocalRing D] {ℓ : ℕ} (hℓD : IsUnit (ℓ : D)) :
    etaleCohomologicalDimensionAt ℓ (Spec (.of (FractionRing D))) ≠ ⊤ := by
  have hℓ0 : ℓ ≠ 0 := by
    rintro rfl
    simp at hℓD
  set N := (maximalIdeal D).spanFinrank + 1
  have hdim : ringKrullDim D ≤ N :=
    (ringKrullDim_le_spanFinrank_maximalIdeal D).trans (by exact_mod_cast Nat.le_succ _)
  have hle : etaleCohomologicalDimensionAt ℓ (Spec (.of (FractionRing D))) ≤
      ((2 * N - 1 : ℕ) : ℕ∞) := by
    refine (etaleCohomologicalDimensionAt_le_iff _).2 fun m ↦ ?_
    have hm : IsUnit ((ℓ ^ m : ℕ) : D) := by
      rw [Nat.cast_pow]
      exact hℓD.pow m
    exact_mod_cast isTorsionVanishingBound_spec_fractionRing (pos_of_ne_zero (pow_ne_zero m hℓ0))
      (ZariskiRiemann.fractionFieldVanishingBound (ℓ ^ m)) D (by omega) hdim hm
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle

set_option linter.overlappingInstances false in
/-- **SGA 4 X 2.4–2.5 for a strictly local domain.** Let `B` be a strictly henselian noetherian
local domain of dimension `d`, and `ℓ` a prime invertible in `B`. Then `cd_ℓ Frac(B) ≥ d`. -/
theorem le_etaleCohomologicalDimensionAt_fractionRing_of_strictlyHenselian {ℓ : ℕ}
    (hℓ : ℓ.Prime) (d : ℕ) :
    ∀ (B : Type u) [CommRing B] [IsDomain B] [IsNoetherianRing B] [StrictlyHenselianLocalRing B],
      IsUnit (ℓ : B) → ringKrullDim B = d →
        (d : ℕ∞) ≤ etaleCohomologicalDimensionAt ℓ (Spec (.of (FractionRing B))) := by
  induction d with
  | zero => intro B _ _ _ _ _ _; simp
  | succ d ih =>
  intro B _ _ _ _ hℓB hdim
  -- a nonzero `x` in the maximal ideal
  have hBfield : ¬ IsField B := fun h ↦ by
    rw [ringKrullDim_eq_zero_of_isField h] at hdim
    exact absurd hdim (by norm_cast)
  obtain ⟨x, hx𝔪, hx0⟩ : ∃ x ∈ maximalIdeal B, x ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot ((isField_iff_maximalIdeal_eq).not.1 hBfield)
  -- `B ⧸ (x)` has dimension `d`; a minimal prime `Q` over `x` with `dim B ⧸ Q = d`
  have hxC := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hx0) hx𝔪
  rw [hdim] at hxC
  have hspan : Ideal.span {x} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact (mem_maximalIdeal x).1 hx𝔪
  have : Nontrivial (B ⧸ Ideal.span {x}) := Ideal.Quotient.nontrivial_iff.2 hspan
  have hdimC := withBot_eq_of_add_one_eq ringKrullDim_nonneg_of_nontrivial hxC
  have : IsLocalRing (B ⧸ Ideal.span {x}) := .of_surjective' _ Ideal.Quotient.mk_surjective
  obtain ⟨Q', hQ'min, hQ'dim⟩ :=
    SGA.SGA2.ExposeIII.exists_minimalPrime_ringKrullDim_eq (R := B ⧸ Ideal.span {x})
  have : Q'.IsPrime := hQ'min.1.1
  set Q := Q'.comap (Ideal.Quotient.mk (Ideal.span {x})) with hQdef
  have hQmin : Q ∈ (Ideal.span {x}).minimalPrimes := by
    rw [Ideal.minimalPrimes_eq_comap]
    exact ⟨Q', hQ'min, rfl⟩
  have : Q.IsPrime := Ideal.comap_isPrime _ Q'
  have hxQ : x ∈ Q := hQmin.1.2 (Ideal.subset_span rfl)
  let φ : B →+* (B ⧸ Ideal.span {x}) ⧸ Q' :=
    (Ideal.Quotient.mk Q').comp (Ideal.Quotient.mk _)
  have hφ : Function.Surjective φ := Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  have hker : RingHom.ker φ = Q := by
    ext b
    simp [φ, Q, Ideal.Quotient.eq_zero_iff_mem]
  let eQ : B ⧸ Q ≃+* (B ⧸ Ideal.span {x}) ⧸ Q' :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hφ)
  have hdimQ : ringKrullDim (B ⧸ Q) = d := by
    rw [ringKrullDim_eq_of_ringEquiv eQ, hQ'dim, hdimC]
  -- induction: `cd_ℓ κ(Q) ≥ d`, and it is finite
  have : StrictlyHenselianLocalRing (B ⧸ Q) :=
    StrictlyHenselianLocalRing.quotient (Ideal.IsPrime.ne_top ‹_›)
  have hℓD : IsUnit (ℓ : B ⧸ Q) := by simpa using hℓB.map (Ideal.Quotient.mk Q)
  have hIH := ih (B ⧸ Q) hℓD hdimQ
  have hfinQ := etaleCohomologicalDimensionAt_fractionRing_ne_top (B ⧸ Q) hℓD
  -- `B_Q` has dimension one
  let BQ := Localization.AtPrime Q
  have hQ0 : Q ≠ ⊥ := fun h ↦ hx0 (by rwa [h, Ideal.mem_bot] at hxQ)
  have hdimBQ : ringKrullDim BQ = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q BQ]
    have h1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {x}) Q hQmin
    have h2 : 1 ≤ Q.height := by
      exact Order.one_le_iff_ne_zero.2 fun h ↦ hQ0 (Ideal.height_eq_zero_iff_eq_bot.1 h)
    exact_mod_cast le_antisymm h1 h2
  -- its henselization `H`: noetherian, of dimension one, residue field `κ(Q)`
  let T := IsLocalRing.henselizationTower BQ (SeparableClosure (ResidueField BQ))
  let H := T.henselization
  have : IsNoetherianRing H := isNoetherianRing_of_isHenselization BQ H
  have hmaxH := IsLocalRing.IsHenselization.map_maximalIdeal (R := BQ) (L := ResidueField BQ)
    (Rh := H)
  have hdimH : ringKrullDim H = 1 := by
    rw [IsLocalRing.ringKrullDim_eq_add_of_flat (A := BQ) (F := ResidueField H)
      (residue_surjective) (by rw [ker_residue, hmaxH]), hdimBQ, ringKrullDim_eq_zero_of_field,
      add_zero]
  obtain ⟨q, hqmin, hq𝔪⟩ := exists_mem_minimalPrimes_ne_maximalIdeal H hdimH
  have : q.IsPrime := hqmin.1.1
  -- `cd_ℓ κ(q) = cd_ℓ κ(Q) + 1` (X 2.3)
  let eH : ResidueField BQ ≃+* ResidueField H :=
    RingEquiv.ofBijective _ (IsLocalRing.IsHenselization.residueField_map_bijective (R := BQ))
  let eK : (Q.ResidueField) ≃+* FractionRing (B ⧸ Q) :=
    (IsLocalization.algEquiv (nonZeroDivisors (B ⧸ Q)) Q.ResidueField
      (FractionRing (B ⧸ Q))).toRingEquiv
  have hcdH : etaleCohomologicalDimensionAt ℓ (Spec (.of (ResidueField H))) =
      etaleCohomologicalDimensionAt ℓ (Spec (.of (FractionRing (B ⧸ Q)))) :=
    (etaleCohomologicalDimensionAt_eq_of_iso
      (Scheme.Spec.mapIso (eH.symm.trans eK).toCommRingCatIso.op)).symm
  have hℓH : IsUnit (ℓ : H) := by
    simpa using (hℓB.map (algebraMap B BQ)).map (algebraMap BQ H)
  have h23 := etaleCohomologicalDimensionAt_residueField_eq H hℓ hℓH q hq𝔪 hdimH.le
    (by rw [hcdH]; exact hfinQ)
  -- `κ(q)` is algebraic over `Frac B`
  let : Algebra B H := ((algebraMap BQ H).comp (algebraMap B BQ)).toAlgebra
  have : IsScalarTower B BQ H := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsAlgebraic BQ H := ⟨IsLocalRing.isAlgebraic_of_isHenselization BQ H⟩
  have : Algebra.IsAlgebraic B BQ := IsLocalization.isAlgebraic BQ Q.primeCompl
  have : Algebra.IsAlgebraic B H := Algebra.IsAlgebraic.trans B BQ H
  have : Algebra.IsAlgebraic B (H ⧸ q) := ⟨fun y ↦ by
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact (Algebra.IsAlgebraic.isAlgebraic h).algHom (IsScalarTower.toAlgHom B H (H ⧸ q))⟩
  have hinj : Function.Injective (algebraMap B (H ⧸ q)) := by
    refine (injective_iff_map_eq_zero _).2 fun b hb ↦ by_contra fun hb0 ↦ ?_
    have hb0' : algebraMap B BQ b ≠ 0 :=
      (map_ne_zero_iff _ (IsLocalization.injective BQ Q.primeCompl_le_nonZeroDivisors)).2 hb0
    have hreg : IsSMulRegular H (algebraMap BQ H (algebraMap B BQ b)) :=
      IsSMulRegular.of_flat (IsSMulRegular.of_right_eq_zero_of_smul fun y hy ↦
        (mul_eq_zero.mp hy).resolve_left hb0')
    have hmem : algebraMap BQ H (algebraMap B BQ b) ∈ q := by
      rw [IsScalarTower.algebraMap_apply B H (H ⧸ q)] at hb
      exact Ideal.Quotient.eq_zero_iff_mem.1 hb
    refine Set.disjoint_left.1 (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hqmin) hmem
      (mem_nonZeroDivisors_iff_right.2 fun z hz ↦ hreg ?_)
    simpa [smul_eq_mul, mul_comm] using hz
  have h2 := etaleCohomologicalDimensionAt_residueField_bot_le_of_isAlgebraic (A := B)
    (S := H ⧸ q) hinj ℓ
  -- the residue fields as fraction fields
  let eq' : q.ResidueField ≃+* (⊥ : Ideal (H ⧸ q)).ResidueField :=
    (IsLocalization.algEquiv (nonZeroDivisors (H ⧸ q)) q.ResidueField
      (⊥ : Ideal (H ⧸ q)).ResidueField).toRingEquiv
  have h3 := etaleCohomologicalDimensionAt_eq_of_iso (ℓ := ℓ)
    (Scheme.Spec.mapIso eq'.toCommRingCatIso.op)
  let eB : (⊥ : Ideal B).ResidueField ≃+* FractionRing B :=
    (IsLocalization.algEquiv (nonZeroDivisors B) (⊥ : Ideal B).ResidueField
      (FractionRing B)).toRingEquiv
  have h4 := etaleCohomologicalDimensionAt_eq_of_iso (ℓ := ℓ)
    (Scheme.Spec.mapIso eB.toCommRingCatIso.op)
  calc (((d + 1 : ℕ)) : ℕ∞) = (d : ℕ∞) + 1 := by push_cast; rfl
    _ ≤ etaleCohomologicalDimensionAt ℓ (Spec (.of (FractionRing (B ⧸ Q)))) + 1 := by gcongr
    _ = etaleCohomologicalDimensionAt ℓ (Spec (.of (ResidueField H))) + 1 := by rw [hcdH]
    _ = etaleCohomologicalDimensionAt ℓ (Spec (.of q.ResidueField)) := h23.symm
    _ = etaleCohomologicalDimensionAt ℓ (Spec (.of (⊥ : Ideal (H ⧸ q)).ResidueField)) := h3.symm
    _ ≤ etaleCohomologicalDimensionAt ℓ (Spec (.of (⊥ : Ideal B).ResidueField)) := h2
    _ = etaleCohomologicalDimensionAt ℓ (Spec (.of (FractionRing B))) := h4.symm

/-- A noetherian local ring has finite dimension. -/
theorem exists_natCast_eq_ringKrullDim (R : Type*) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] : ∃ e : ℕ, ringKrullDim R = e := by
  have h0 : 0 ≤ ringKrullDim R := ringKrullDim_nonneg_of_nontrivial
  have hle := ringKrullDim_le_spanFinrank_maximalIdeal R
  generalize ringKrullDim R = a at h0 hle ⊢
  induction a using WithBot.recBotCoe with
  | bot => exact absurd h0 (by simp)
  | coe a =>
    induction a using ENat.recTopCoe with
    | top =>
      have h' : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤
          ((((maximalIdeal R).spanFinrank : ℕ) : ℕ∞) : WithBot ℕ∞) := hle
      exact absurd (WithBot.coe_le_coe.1 h') (by simp)
    | coe a => exact ⟨a, rfl⟩

/-- **SGA 4 X 2.5 for a strictly local ring, at each prime.** Let `A` be a strictly henselian
noetherian local ring, `ℓ` a prime invertible in `A`, and `P` a prime of `A`. Then
`cd_ℓ κ(P) ≥ dim A/P`. -/
theorem le_etaleCohomologicalDimensionAt_residueField_of_strictlyHenselian (A : Type u)
    [CommRing A] [IsNoetherianRing A] [StrictlyHenselianLocalRing A] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓA : IsUnit (ℓ : A)) (P : Ideal A) [P.IsPrime] :
    ringKrullDim (A ⧸ P) ≤
      (etaleCohomologicalDimensionAt ℓ (Spec (.of P.ResidueField)) : WithBot ℕ∞) := by
  have : StrictlyHenselianLocalRing (A ⧸ P) :=
    StrictlyHenselianLocalRing.quotient (Ideal.IsPrime.ne_top ‹_›)
  have hℓP : IsUnit (ℓ : A ⧸ P) := by simpa using hℓA.map (Ideal.Quotient.mk P)
  obtain ⟨e, he⟩ := exists_natCast_eq_ringKrullDim (A ⧸ P)
  have h := le_etaleCohomologicalDimensionAt_fractionRing_of_strictlyHenselian hℓ e (A ⧸ P) hℓP he
  let eP : P.ResidueField ≃+* FractionRing (A ⧸ P) :=
    (IsLocalization.algEquiv (nonZeroDivisors (A ⧸ P)) P.ResidueField
      (FractionRing (A ⧸ P))).toRingEquiv
  have h2 := etaleCohomologicalDimensionAt_eq_of_iso (ℓ := ℓ)
    (Scheme.Spec.mapIso eP.toCommRingCatIso.op)
  rw [he]
  exact_mod_cast h.trans h2.le

/-- **SGA 4 X 2.5 for a strictly local ring** (the inequality `≥` of X 3.1): `cd_ℓ R(A) ≥ dim A`.
`R(A)` is the product of the `κ(P)` over the minimal primes `P`; here some minimal prime has
`cd_ℓ κ(P) ≥ dim A`. -/
theorem exists_mem_minimalPrimes_le_etaleCohomologicalDimensionAt (A : Type u) [CommRing A]
    [IsNoetherianRing A] [StrictlyHenselianLocalRing A] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓA : IsUnit (ℓ : A)) :
    ∃ (P : Ideal A) (_ : P.IsPrime), P ∈ minimalPrimes A ∧ ringKrullDim A ≤
      (etaleCohomologicalDimensionAt ℓ (Spec (.of P.ResidueField)) : WithBot ℕ∞) := by
  obtain ⟨P, hP, hdim⟩ := SGA.SGA2.ExposeIII.exists_minimalPrime_ringKrullDim_eq (R := A)
  have : P.IsPrime := hP.1.1
  exact ⟨P, this, hP,
    hdim ▸ le_etaleCohomologicalDimensionAt_residueField_of_strictlyHenselian A hℓ hℓA P⟩

end SGA.SGA4.ExposeX
