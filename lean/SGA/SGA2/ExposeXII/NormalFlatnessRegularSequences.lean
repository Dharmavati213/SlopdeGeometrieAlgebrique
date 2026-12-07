/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXII.NormalFlatnessDepth
import Mathlib.RingTheory.ReesAlgebra
import Mathlib.RingTheory.Regular.Flat

/-!
# SGA 2, Exposé XII, 4.2: regular sequences along a normally flat ideal

Let `A` be a noetherian local ring and `J` a proper ideal along which `A` is normally flat. Let `f_1, …, f_m` be elements of `A` that
form a regular sequence on `A/J`.

* `isWeaklyRegular_pow_of_isNormallyFlat`: they form a regular sequence on every `Jⁿ`.
* `isWeaklyRegular_reesAlgebra`, `isWeaklyRegular_associatedGraded`: they form a regular sequence on `⨁ Jⁿ` and on `⨁ Jⁿ/Jⁿ⁺¹`.
* `isRegular_localization_reesAlgebra`, `isRegular_localization_associatedGraded` (4.2): they form a regular sequence in the local
  rings of `Spec(⨁ Jⁿ)` and `Spec(⨁ Jⁿ/Jⁿ⁺¹)` above the closed point.
-/

universe u v

open IsLocalRing RingTheory.Sequence

open scoped Pointwise

namespace SGA.SGA2.ExposeXII

section General

variable {A : Type u} [CommRing A]

/-- A sequence that is regular on `M'` and on `M''` is regular on `M`, if `0 → M' → M → M'' → 0` is exact. -/
theorem isWeaklyRegular_of_exact {M' M M'' : Type v} [AddCommGroup M'] [Module A M'] [AddCommGroup M] [Module A M]
    [AddCommGroup M''] [Module A M''] (f : M' →ₗ[A] M) (g : M →ₗ[A] M'') (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) {rs : List A} (h' : IsWeaklyRegular M' rs)
    (h'' : IsWeaklyRegular M'' rs) : IsWeaklyRegular M rs := by
  induction rs generalizing M' M M'' with
  | nil => exact IsWeaklyRegular.nil A M
  | cons r rs ih =>
    rw [isWeaklyRegular_cons_iff] at h' h'' ⊢
    have hker : LinearMap.range f = LinearMap.ker g := (LinearMap.exact_iff.mp hfg).symm
    refine ⟨isSMulRegular_of_range_eq_ker hf hker h'.1 h''.1, ?_⟩
    refine ih (QuotSMulTop.map r f) (QuotSMulTop.map r g) ?_ (QuotSMulTop.map_exact r hfg hg)
      (QuotSMulTop.map_surjective r hg) h'.2 h''.2
    have h0 : Function.Exact (0 : PUnit.{v + 1} →ₗ[A] M') f := by
      intro x
      constructor
      · intro hx
        exact ⟨0, (hf (hx.trans (map_zero f).symm)).symm⟩
      · rintro ⟨y, rfl⟩
        exact map_zero f
    have h1 := QuotSMulTop.map_first_exact_on_four_term_exact_of_isSMulRegular_last h0 hfg h''.1
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := (h1 x).1 hx
    have hy : y = 0 := by
      obtain ⟨y', rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [Subsingleton.elim y' 0]
      rfl
    rw [hy, map_zero]

/-- If `f m ∈ I M` implies `m ∈ I M` for all steps of a sequence, the sequence is regular. -/
theorem isWeaklyRegular_iff_mem {M : Type v} [AddCommGroup M] [Module A M] (rs : List A) :
    IsWeaklyRegular M rs ↔ ∀ (i : ℕ) (hi : i < rs.length) (m : M),
      rs[i] • m ∈ (Ideal.ofList (rs.take i) • ⊤ : Submodule A M) → m ∈ (Ideal.ofList (rs.take i) • ⊤ : Submodule A M) := by
  rw [isWeaklyRegular_iff]
  exact forall₂_congr fun i hi ↦ isSMulRegular_quotient_iff_mem_of_smul_mem _ _

/-- A linear map `φ : P → Q` sends `I P` to `I Q`. -/
theorem map_mem_ideal_smul_top {P Q : Type*} [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q] (φ : P →ₗ[A] Q)
    (I : Ideal A) {x : P} (hx : x ∈ (I • ⊤ : Submodule A P)) : φ x ∈ (I • ⊤ : Submodule A Q) := by
  have h1 := Submodule.mem_map_of_mem (f := φ) hx
  rw [Submodule.map_smul''] at h1
  exact Submodule.smul_mono le_rfl le_top h1

/-- Let `M` be a module with maps `π_n : M → M_n` and `ι_n : M_n → M` such that every `m` is a finite sum of elements `ι_n(π_n(m))`.
A sequence that is regular on all `M_n` is regular on `M`. -/
theorem isWeaklyRegular_of_sum {κ : Type*} {M : Type v} [AddCommGroup M] [Module A M] {N : κ → Type*}
    [∀ n, AddCommGroup (N n)] [∀ n, Module A (N n)] (π : ∀ n, M →ₗ[A] N n) (ι : ∀ n, N n →ₗ[A] M)
    (h : ∀ m, ∃ s : Finset κ, m = ∑ n ∈ s, ι n (π n m)) {rs : List A} (hrs : ∀ n, IsWeaklyRegular (N n) rs) :
    IsWeaklyRegular M rs := by
  rw [isWeaklyRegular_iff_mem]
  intro i hi m hm
  obtain ⟨s, hs⟩ := h m
  rw [hs]
  refine Submodule.sum_mem _ fun n _ ↦ map_mem_ideal_smul_top (ι n) _ ?_
  refine (isWeaklyRegular_iff_mem rs).1 (hrs n) i hi _ ?_
  rw [← map_smul]
  exact map_mem_ideal_smul_top (π n) _ hm

/-- Let `A` be local, `B` an `A`-algebra and `P` a prime of `B` above the maximal ideal. A sequence of elements of the maximal ideal
that is regular on `B` is regular on the local ring of `B` at `P`. -/
theorem isRegular_localization_of_isWeaklyRegular [IsLocalRing A] {B : Type v} [CommRing B] [Algebra A B] {rs : List A}
    (h : IsWeaklyRegular B rs) (P : Ideal B) [P.IsPrime] (hrs : ∀ r ∈ rs, r ∈ maximalIdeal A)
    (hP : P.comap (algebraMap A B) = maximalIdeal A) :
    RingTheory.Sequence.IsRegular (Localization.AtPrime P) ((rs.map (algebraMap A B)).map
      (algebraMap B (Localization.AtPrime P))) := by
  refine IsWeaklyRegular.isRegular_of_isLocalization_of_mem (Localization.AtPrime P) P
    ((isWeaklyRegular_map_algebraMap_iff B B rs).mpr h) fun r hr ↦ ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr
  have h1 := hrs a ha
  rw [← hP] at h1
  exact h1

end General

section Powers

variable (A : Type u) [CommRing A] (J : Ideal A)

/-- The module `Jⁿ/Jⁿ⁺ᵏ`. -/
abbrev powQuotient (n k : ℕ) : Type u := ↥(J ^ n) ⧸ (Submodule.comap (J ^ n).subtype (J ^ (n + k) : Submodule A A))

/-- The exact sequence `0 → Jⁿ⁺ᵏ/Jⁿ⁺ᵏ⁺¹ → Jⁿ/Jⁿ⁺ᵏ⁺¹ → Jⁿ/Jⁿ⁺ᵏ → 0`. -/
theorem exists_exact_powQuotient (n k : ℕ) :
    ∃ (f : grPiece A J (n + k) →ₗ[A] powQuotient A J n (k + 1)) (g : powQuotient A J n (k + 1) →ₗ[A] powQuotient A J n k),
      Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g := by
  let i : ↥(J ^ (n + k)) →ₗ[A] ↥(J ^ n) := Submodule.inclusion (Ideal.pow_le_pow_right (Nat.le_add_right n k))
  have hle : J • (⊤ : Submodule A ↥(J ^ (n + k))) ≤
      Submodule.comap i (Submodule.comap (J ^ n).subtype (J ^ (n + (k + 1)) : Submodule A A)) := fun m hm ↦
    (mk_grPiece_eq_zero_iff A J (n + k) m).mp ((Submodule.Quotient.mk_eq_zero _).mpr hm)
  have hle' : Submodule.comap (J ^ n).subtype (J ^ (n + (k + 1)) : Submodule A A) ≤
      Submodule.comap (J ^ n).subtype (J ^ (n + k) : Submodule A A) :=
    Submodule.comap_mono (Ideal.pow_le_pow_right (by omega))
  refine ⟨Submodule.mapQ _ _ i hle, Submodule.factor hle', ?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hz
    exact (mk_grPiece_eq_zero_iff A J (n + k) m).mpr hz
  · intro z
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    constructor
    · intro h
      have ha : (a : A) ∈ J ^ (n + k) := (Submodule.Quotient.mk_eq_zero
        (Submodule.comap (J ^ n).subtype (J ^ (n + k) : Submodule A A)) (x := a)).mp h
      exact ⟨Submodule.Quotient.mk ⟨a, ha⟩, rfl⟩
    · rintro ⟨w, hw⟩
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      rw [← hw]
      exact (Submodule.Quotient.mk_eq_zero _).mpr m.2
  · intro z
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact ⟨Submodule.Quotient.mk a, rfl⟩

/-- A sequence regular on `A/J` is regular on `Jⁿ/Jⁿ⁺ᵏ`, for `A` normally flat along `J`. -/
theorem isWeaklyRegular_powQuotient (hflat : IsNormallyFlat A J) (n k : ℕ) {rs : List A}
    (h : IsWeaklyRegular (A ⧸ J) rs) : IsWeaklyRegular (powQuotient A J n k) rs := by
  induction k with
  | zero =>
    rw [isWeaklyRegular_iff_mem]
    intro i hi m _
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    have h0 : (Submodule.Quotient.mk a : powQuotient A J n 0) = 0 := (Submodule.Quotient.mk_eq_zero _).2 a.2
    rw [h0]
    exact zero_mem _
  | succ k ih =>
    obtain ⟨f, g, hf, hfg, hg⟩ := exists_exact_powQuotient A J n k
    exact isWeaklyRegular_of_exact f g hf hfg hg (isWeaklyRegular_grPiece A J hflat (n + k) h) ih

variable [IsLocalRing A] [IsNoetherianRing A]

/-- **XII.4.2** for `Jⁿ`: let `A` be a noetherian local ring, normally flat along the proper ideal `J`. A sequence that is regular on
`A/J` is regular on `Jⁿ`. -/
theorem isWeaklyRegular_pow_of_isNormallyFlat (hJ : J ≠ ⊤) (hflat : IsNormallyFlat A J) (n : ℕ) {rs : List A}
    (h : IsWeaklyRegular (A ⧸ J) rs) : IsWeaklyRegular ↥(J ^ n) rs := by
  rw [isWeaklyRegular_iff_mem]
  intro i hi m hm
  let I : Ideal A := Ideal.ofList (rs.take i)
  let Q := ↥(J ^ n) ⧸ (I • ⊤ : Submodule A ↥(J ^ n))
  suffices hQ : (Submodule.Quotient.mk m : Q) = 0 from (Submodule.Quotient.mk_eq_zero _).1 hQ
  have hmem : (Submodule.Quotient.mk m : Q) ∈ (⨅ k : ℕ, J ^ k • (⊤ : Submodule A Q)) := by
    refine Submodule.mem_iInf _ |>.mpr fun k ↦ ?_
    let p : ↥(J ^ n) →ₗ[A] powQuotient A J n k := Submodule.mkQ _
    have h1 : p m ∈ (I • ⊤ : Submodule A (powQuotient A J n k)) := by
      refine (isWeaklyRegular_iff_mem rs).1 (isWeaklyRegular_powQuotient A J hflat n k h) i hi _ ?_
      rw [← map_smul]
      exact map_mem_ideal_smul_top p _ hm
    have h3 : (I • ⊤ : Submodule A (powQuotient A J n k)) = Submodule.map p (I • ⊤) := by
      rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
    rw [h3] at h1
    obtain ⟨m', hm', he⟩ := h1
    have h4 : ((m - m' : ↥(J ^ n)) : A) ∈ J ^ (n + k) := by
      have : p (m - m') = 0 := by rw [map_sub, he, sub_self]
      exact (Submodule.Quotient.mk_eq_zero
        (Submodule.comap (J ^ n).subtype (J ^ (n + k) : Submodule A A)) (x := m - m')).1 this
    have h5 : (m - m' : ↥(J ^ n)) ∈ (J ^ k • ⊤ : Submodule A ↥(J ^ n)) := by
      have h6 : Submodule.map (J ^ n).subtype (J ^ k • (⊤ : Submodule A ↥(J ^ n))) = J ^ (n + k) := by
        rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, add_comm n k, pow_add]
        rfl
      rw [← h6] at h4
      obtain ⟨x, hx, hxe⟩ := h4
      rwa [← Subtype.ext hxe]
    have h7 : (Submodule.Quotient.mk m : Q) = Submodule.mkQ (I • ⊤ : Submodule A ↥(J ^ n)) (m - m') := by
      rw [map_sub]
      have : Submodule.mkQ (I • ⊤ : Submodule A ↥(J ^ n)) m' = 0 := (Submodule.Quotient.mk_eq_zero _).2 hm'
      rw [this, sub_zero]
      rfl
    rw [h7]
    exact map_mem_ideal_smul_top (Submodule.mkQ (I • ⊤ : Submodule A ↥(J ^ n))) _ h5
  rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing J hJ] at hmem
  exact hmem

end Powers

section Rees

variable (A : Type u) [CommRing A] (J : Ideal A)

/-- The ring `⨁ Jⁿ/Jⁿ⁺¹`. -/
abbrev associatedGraded : Type u := reesAlgebra J ⧸ J.map (algebraMap A (reesAlgebra J))

/-- The component of degree `n` of an element of `⨁ Jⁿ`. -/
def reesComponent (n : ℕ) : reesAlgebra J →ₗ[A] ↥(J ^ n) where
  toFun p := ⟨(p : Polynomial A).coeff n, p.2 n⟩
  map_add' _ _ := Subtype.ext (Polynomial.coeff_add _ _ _)
  map_smul' _ _ := Subtype.ext (Polynomial.coeff_smul _ _ _)

/-- The elements of degree `n` of `⨁ Jⁿ`. -/
noncomputable def reesMonomial (n : ℕ) : ↥(J ^ n) →ₗ[A] reesAlgebra J where
  toFun x := ⟨Polynomial.monomial n (x : A), reesAlgebra.monomial_mem.2 x.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (Polynomial.smul_monomial _ _ _).symm

theorem exists_sum_reesMonomial (p : reesAlgebra J) :
    ∃ s : Finset ℕ, p = ∑ n ∈ s, reesMonomial A J n (reesComponent A J n p) := by
  refine ⟨(p : Polynomial A).support, Subtype.ext ?_⟩
  rw [AddSubmonoidClass.coe_finsetSum]
  exact Polynomial.as_sum_support (p : Polynomial A)

/-- The component of degree `n` of an element of `⨁ Jⁿ/Jⁿ⁺¹`. -/
noncomputable def gradedComponent (n : ℕ) : associatedGraded A J →ₗ[A] grPiece A J n :=
  (Submodule.liftQ ((J.map (algebraMap A (reesAlgebra J))).restrictScalars A)
    ((Submodule.mkQ (J • (⊤ : Submodule A ↥(J ^ n)))) ∘ₗ reesComponent A J n) (by
      intro p hp
      rw [← Ideal.smul_top_eq_map] at hp
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact map_mem_ideal_smul_top (reesComponent A J n) J hp)) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv A (J.map (algebraMap A (reesAlgebra J)))).symm.toLinearMap

/-- The elements of degree `n` of `⨁ Jⁿ/Jⁿ⁺¹`. -/
noncomputable def gradedMonomial (n : ℕ) : grPiece A J n →ₗ[A] associatedGraded A J :=
  Submodule.liftQ _ (((Ideal.Quotient.mkₐ A (J.map (algebraMap A (reesAlgebra J)))).toLinearMap) ∘ₗ reesMonomial A J n) (by
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply]
    refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
    have h := map_mem_ideal_smul_top (reesMonomial A J n) J hx
    rw [Ideal.smul_top_eq_map] at h
    exact h)

theorem exists_sum_gradedMonomial (p : associatedGraded A J) :
    ∃ s : Finset ℕ, p = ∑ n ∈ s, gradedMonomial A J n (gradedComponent A J n p) := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective p
  obtain ⟨s, hs⟩ := exists_sum_reesMonomial A J q
  refine ⟨s, ?_⟩
  refine (congrArg (Ideal.Quotient.mk _) hs).trans ?_
  rw [map_sum]
  rfl

variable [IsLocalRing A] [IsNoetherianRing A] (hJ : J ≠ ⊤) (hflat : IsNormallyFlat A J) {rs : List A}
  (h : IsWeaklyRegular (A ⧸ J) rs)

include hJ hflat h in
/-- **XII.4.2** for `⨁ Jⁿ`: let `A` be a noetherian local ring, normally flat along the proper ideal `J`. A sequence that is regular
on `A/J` is regular on `⨁ Jⁿ`. -/
theorem isWeaklyRegular_reesAlgebra : IsWeaklyRegular (reesAlgebra J) rs :=
  isWeaklyRegular_of_sum (reesComponent A J) (reesMonomial A J) (exists_sum_reesMonomial A J)
    fun n ↦ isWeaklyRegular_pow_of_isNormallyFlat A J hJ hflat n h

omit [IsLocalRing A] [IsNoetherianRing A] in
include hflat h in
/-- **XII.4.2** for `⨁ Jⁿ/Jⁿ⁺¹`: let `A` be normally flat along `J`. A sequence that is regular on `A/J` is regular on
`⨁ Jⁿ/Jⁿ⁺¹`. -/
theorem isWeaklyRegular_associatedGraded : IsWeaklyRegular (associatedGraded A J) rs :=
  isWeaklyRegular_of_sum (gradedComponent A J) (gradedMonomial A J) (exists_sum_gradedMonomial A J)
    fun n ↦ isWeaklyRegular_grPiece A J hflat n h

include hJ hflat h in
/-- **XII.4.2**, for `X' = Spec(⨁ Jⁿ)`: let `A` be a noetherian local ring, normally flat along the proper ideal `J`, and `f_i`
elements of the maximal ideal that form a regular sequence on `A/J`. Let `x'` be a point of `Spec(⨁ Jⁿ)` above the closed point. Then
the images of the `f_i` form a regular sequence in the local ring at `x'`.

SGA takes a locally noetherian `X` and a point `x`, and reduces to this case. -/
theorem isRegular_localization_reesAlgebra (hrs : ∀ r ∈ rs, r ∈ maximalIdeal A) (P : Ideal (reesAlgebra J)) [P.IsPrime]
    (hP : P.comap (algebraMap A (reesAlgebra J)) = maximalIdeal A) :
    RingTheory.Sequence.IsRegular (Localization.AtPrime P) ((rs.map (algebraMap A (reesAlgebra J))).map
      (algebraMap (reesAlgebra J) (Localization.AtPrime P))) :=
  isRegular_localization_of_isWeaklyRegular (isWeaklyRegular_reesAlgebra A J hJ hflat h) P hrs hP

-- The search for the ring structure of the localization of the quotient `associatedGraded A J` is long.
set_option synthInstance.maxHeartbeats 200000 in
omit [IsNoetherianRing A] in
include hflat h in
/-- **XII.4.2**, for `X₀' = Spec(⨁ Jⁿ/Jⁿ⁺¹)`: the same for the local rings of `Spec(⨁ Jⁿ/Jⁿ⁺¹)`. -/
theorem isRegular_localization_associatedGraded (hrs : ∀ r ∈ rs, r ∈ maximalIdeal A) (P : Ideal (associatedGraded A J))
    [P.IsPrime] (hP : P.comap (algebraMap A (associatedGraded A J)) = maximalIdeal A) :
    RingTheory.Sequence.IsRegular (Localization.AtPrime P) ((rs.map (algebraMap A (associatedGraded A J))).map
      (algebraMap (associatedGraded A J) (Localization.AtPrime P))) :=
  isRegular_localization_of_isWeaklyRegular (isWeaklyRegular_associatedGraded A J hflat h) P hrs hP

end Rees

end SGA.SGA2.ExposeXII
