/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
import SGA.Foundations.CommAlg.SeparatingFamilyFlat

/-!
# Torsion points are dense in group algebras

Let `M` be a finitely generated commutative group and `R` a commutative ring. The maps `R[M] → R[M / Mⁿ]`, for all `n > 0`, form a
separating family (`MonoidAlgebra.isSeparatingFamily_torsionMap`). In geometric terms: the kernels of the maps `x ↦ xⁿ` are schematically
dense in the diagonalizable group with character group `M` (SGA 3 IX 4.7).

The proof starts with `M = ℤ` over a field: a polynomial which is zero at all roots of unity is zero. Then `ℤ` over any ring, because a
family of flat algebras may be tested over the residue fields of `ℤ`. Then products and finite groups.

## References

* SGA 3, Exposé IX, 4.7.
-/

open TensorProduct RingHom
open RingHom.IsSeparatingFamily (baseChangeHom)

universe u v

namespace MonoidAlgebra

/-- The map `R[M] → R[M / Mⁿ]`. -/
noncomputable abbrev torsionMap (R : Type*) (M : Type*) [CommRing R] [CommGroup M] (n : ℕ) :
    MonoidAlgebra R M →ₐ[R] MonoidAlgebra R (M ⧸ (powMonoidHom n : M →* M).range) :=
  MonoidAlgebra.mapDomainAlgHom R R (QuotientGroup.mk' (powMonoidHom n : M →* M).range)

section Factor

variable {R M E : Type*} [CommRing R] [CommGroup M] [CommRing E]

lemma torsionMap_single (n : ℕ) (m : M) (r : R) :
    torsionMap R M n (single m r) = single (QuotientGroup.mk' (powMonoidHom n : M →* M).range m) r :=
  mapDomain_single

/-- A map from `R[M]` which sends the elements of `M` to `n`-th roots of unity factors through `R[M / Mⁿ]`. -/
lemma exists_torsionMap_factor (ψ : MonoidAlgebra R M →+* E) (n : ℕ) (h : ∀ m : M, ψ (single m 1) ^ n = 1) :
    ∃ ε : MonoidAlgebra R (M ⧸ (powMonoidHom n : M →* M).range) →+* E, ∀ x, ψ x = ε (torsionMap R M n x) := by
  let _ : Algebra R E := (ψ.comp (algebraMap R (MonoidAlgebra R M))).toAlgebra
  let χ : M →* E := (ψ : MonoidAlgebra R M →* E).comp (MonoidAlgebra.of R M)
  let χ' : M ⧸ (powMonoidHom n : M →* M).range →* E := QuotientGroup.lift _ χ (by
    rintro _ ⟨m, rfl⟩
    rw [MonoidHom.mem_ker, powMonoidHom_apply, map_pow]
    exact h m)
  refine ⟨(MonoidAlgebra.lift R E _ χ').toRingHom, fun x ↦ ?_⟩
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single m r =>
    rw [torsionMap_single]
    refine Eq.trans ?_ (MonoidAlgebra.lift_single χ' _ r).symm
    have h1 : single m r = algebraMap R (MonoidAlgebra R M) r * single m 1 := by
      rw [← Algebra.smul_def, smul_single, smul_eq_mul, mul_one]
    rw [h1, map_mul, Algebra.smul_def]
    rfl

end Factor

/-- For the group `M`, the torsion points are dense over every ring. -/
def TorsionSeparating (M : Type v) [CommGroup M] : Prop :=
  ∀ (R : Type u) [CommRing R], IsSeparatingFamily fun n : ℕ+ ↦ (torsionMap R M n).toRingHom

section BaseChange

variable {A : Type*} (A' : Type*) {M : Type*} [CommRing A] [CommRing A'] [Algebra A A'] [CommGroup M]

private lemma scalarTensorEquiv_baseChange (n : ℕ) (x : A' ⊗[A] MonoidAlgebra A M) :
    torsionMap A' M n (scalarTensorEquiv A A' x) = scalarTensorEquiv A A' (baseChangeHom A' (torsionMap A M n) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul a p =>
    rw [Algebra.TensorProduct.map_tmul, scalarTensorEquiv_tmul, scalarTensorEquiv_tmul, map_smul]
    congr 1
    induction p using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | single m r => simp

lemma tensor_torsionMap (h : IsSeparatingFamily fun n : ℕ+ ↦ (torsionMap A' M n).toRingHom) :
    IsSeparatingFamily fun n : ℕ+ ↦ (baseChangeHom A' (torsionMap A M n)).toRingHom :=
  h.of_injective (scalarTensorEquiv (M := M) A A').toRingEquiv.toRingHom (scalarTensorEquiv (M := M) A A').injective
    (fun n ↦ (scalarTensorEquiv (M := M ⧸ (powMonoidHom (n : ℕ) : M →* M).range) A A').toRingEquiv.toRingHom)
    fun n x ↦ scalarTensorEquiv_baseChange A' n x

lemma torsionMap_of_tensor (h : IsSeparatingFamily fun n : ℕ+ ↦ (baseChangeHom A' (torsionMap A M n)).toRingHom) :
    IsSeparatingFamily fun n : ℕ+ ↦ (torsionMap A' M n).toRingHom :=
  h.of_injective (scalarTensorEquiv (M := M) A A').symm.toRingEquiv.toRingHom (scalarTensorEquiv (M := M) A A').symm.injective
    (fun n ↦ (scalarTensorEquiv (M := M ⧸ (powMonoidHom (n : ℕ) : M →* M).range) A A').symm.toRingEquiv.toRingHom) fun n x ↦ by
      obtain ⟨y, rfl⟩ := (scalarTensorEquiv A A').surjective x
      change baseChangeHom A' (torsionMap A M n) ((scalarTensorEquiv A A').symm (scalarTensorEquiv A A' y)) =
        (scalarTensorEquiv A A').symm (torsionMap A' M n (scalarTensorEquiv A A' y))
      rw [scalarTensorEquiv_baseChange, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]

end BaseChange

section Integers

/-- A Laurent polynomial over a field which is zero at all roots of unity is zero. -/
private lemma eq_zero_of_rootsOfUnity {K L : Type*} [Field K] [Field L] [Algebra K L] [IsAlgClosed L]
    (u : MonoidAlgebra K (Multiplicative ℤ))
    (hu : ∀ (n : ℕ) (ζ : Lˣ), 0 < n → ζ ^ n = 1 → MonoidAlgebra.lift K L _ ((Units.coeHom L).comp (zpowersHom Lˣ ζ)) u = 0) : u = 0 := by
  classical
  let e := AddMonoidAlgebra.toMultiplicative K ℤ
  obtain ⟨N, p, hp⟩ := LaurentPolynomial.exists_T_pow (e.symm u)
  have hroot (n : ℕ) (hn : 0 < n) (ζ : Lˣ) (hζ : ζ ^ n = 1) : p.aeval (ζ : L) = 0 := by
    let ev : MonoidAlgebra K (Multiplicative ℤ) →ₐ[K] L := MonoidAlgebra.lift K L _ ((Units.coeHom L).comp (zpowersHom Lˣ ζ))
    have h1 : (ev.toRingHom.comp e.toRingHom).comp (Polynomial.toLaurent : Polynomial K →+* _) = (Polynomial.aeval (ζ : L)).toRingHom := by
      refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
      · change ev (e (Polynomial.toLaurent (Polynomial.C a))) = Polynomial.aeval (ζ : L) (Polynomial.C a)
        rw [Polynomial.toLaurent_C, Polynomial.aeval_C, ← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.toMultiplicative_single]
        refine (MonoidAlgebra.lift_single _ _ _).trans ?_
        rw [ofAdd_zero, map_one, Algebra.smul_def, mul_one]
      · change ev (e (Polynomial.toLaurent Polynomial.X)) = Polynomial.aeval (ζ : L) Polynomial.X
        rw [Polynomial.toLaurent_X, Polynomial.aeval_X, LaurentPolynomial.T, AddMonoidAlgebra.toMultiplicative_single]
        refine (MonoidAlgebra.lift_single _ _ _).trans ?_
        simp
    have h2 : p.aeval (ζ : L) = ev (e (Polynomial.toLaurent p)) := (RingHom.congr_fun h1 p).symm
    rw [h2, hp, map_mul, map_mul, RingEquiv.apply_symm_apply]
    have h3 : ev u = 0 := hu n ζ hn hζ
    rw [h3, zero_mul]
  have hp0 : p = 0 := by
    by_contra hp0
    obtain ⟨n, hn, hprime⟩ := Nat.exists_infinite_primes (p.natDegree + ringChar L + 2)
    have hnL : (n : L) ≠ 0 := by
      intro h0
      rcases (Nat.dvd_prime hprime).mp (ringChar.dvd h0) with h1 | h1
      · have := CharP.ringChar_ne_one (R := L)
        exact this h1
      · omega
    let P : Polynomial L := Polynomial.X ^ n - 1
    have hsep : P.Separable := Polynomial.X_pow_sub_one_separable_iff.mpr hnL
    have hdeg : P.natDegree = n := by
      have := Polynomial.natDegree_X_pow_sub_C (R := L) (n := n) (r := 1)
      rwa [Polynomial.C_1] at this
    have hcard : Fintype.card (P.rootSet L) = n := by
      rw [Polynomial.card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _), hdeg]
    have hsub : P.rootSet L ⊆ p.rootSet L := by
      intro z hz
      have hz1 : z ^ n = 1 := by
        have := (Polynomial.mem_rootSet.mp hz).2
        simpa [P, sub_eq_zero] using this
      have hz0 : z ≠ 0 := by
        rintro rfl
        rw [zero_pow hprime.ne_zero] at hz1
        exact zero_ne_one hz1
      refine Polynomial.mem_rootSet.mpr ⟨hp0, hroot n hprime.pos (Units.mk0 z hz0) (Units.ext ?_)⟩
      simpa using hz1
    have h1 : Fintype.card (P.rootSet L) ≤ Fintype.card (p.rootSet L) := Set.card_le_card hsub
    have h2 : Fintype.card (p.rootSet L) ≤ p.natDegree := by
      rw [Fintype.card_of_finset' (p.aroots L).toFinset fun z ↦ by rw [Polynomial.rootSet_def, Finset.mem_coe]]
      refine (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ?_)
      exact Polynomial.natDegree_map_le
    omega
  rw [hp0, map_zero] at hp
  have hT : e.symm u = 0 := by
    have h1 : (e.symm u * LaurentPolynomial.T N) * LaurentPolynomial.T (-N : ℤ) = 0 := by rw [← hp, zero_mul]
    rwa [mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, mul_one] at h1
  exact e.symm.injective (hT.trans (map_zero _).symm)

private lemma torsionSeparating_int_field (K : Type*) [Field K] :
    IsSeparatingFamily fun n : ℕ+ ↦ (torsionMap K (Multiplicative ℤ) n).toRingHom := by
  intro g t hgt
  refine ⟨1, eq_zero_of_rootsOfUnity (L := AlgebraicClosure K) _ fun n ζ hn hζ ↦ ?_⟩
  set ev := MonoidAlgebra.lift K (AlgebraicClosure K) _ ((Units.coeHom (AlgebraicClosure K)).comp (zpowersHom (AlgebraicClosure K)ˣ ζ))
  obtain ⟨ε, hε⟩ := exists_torsionMap_factor ev.toRingHom n fun m ↦ by
    have h1 : ev (single m 1) = ((zpowersHom (AlgebraicClosure K)ˣ ζ m : (AlgebraicClosure K)ˣ) : AlgebraicClosure K) :=
      (MonoidAlgebra.lift_single _ _ _).trans (one_smul _ _)
    change ev (single m 1) ^ n = 1
    rw [h1, ← Units.val_pow_eq_pow_val, ← map_pow]
    have h2 : zpowersHom (AlgebraicClosure K)ˣ ζ (m ^ n) = 1 := by
      rw [map_pow, zpowersHom_apply, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ, one_zpow]
    rw [h2, Units.val_one]
  obtain ⟨k, hk⟩ := hgt ⟨n, hn⟩
  have h3 : ev (g ^ k * t) = 0 := (hε _).trans (by
    have hk' : torsionMap K (Multiplicative ℤ) n (g ^ k * t) = 0 := hk
    rw [hk', map_zero])
  rw [map_mul, map_pow] at h3
  rw [pow_one, map_mul]
  rcases mul_eq_zero.mp h3 with h4 | h4
  · rw [IsReduced.eq_zero (ev g) ⟨k, h4⟩, zero_mul]
  · rw [h4, mul_zero]

theorem torsionSeparating_int : TorsionSeparating.{u} (Multiplicative ℤ) := by
  intro R _
  let A := ULift.{u} ℤ
  let _ : Algebra A R := ((Int.castRingHom R).comp (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).toRingHom).toAlgebra
  have hA : IsNoetherianRing A := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  have hB : IsNoetherianRing (MonoidAlgebra A (Multiplicative ℤ)) := Algebra.FiniteType.isNoetherianRing A _
  exact torsionMap_of_tensor R (IsSeparatingFamily.tensor_of_residueField (A := A)
    (fun p _ ↦ tensor_torsionMap p.ResidueField (torsionSeparating_int_field p.ResidueField)) R)

end Integers

section Products

variable {M N : Type v} [CommGroup M] [CommGroup N]

theorem TorsionSeparating.of_mulEquiv (h : TorsionSeparating.{u} M) (e : M ≃* N) : TorsionSeparating.{u} N := by
  intro R _
  let E : MonoidAlgebra R N ≃ₐ[R] MonoidAlgebra R M := MonoidAlgebra.domCongr R R e.symm
  have hfac (n : ℕ+) := exists_torsionMap_factor ((torsionMap R M n).toRingHom.comp E.toRingEquiv.toRingHom) n fun m ↦ by
    change torsionMap R M n (E (single m 1)) ^ (n : ℕ) = 1
    rw [MonoidAlgebra.domCongr_single, torsionMap_single, single_pow, one_pow, ← map_pow]
    have h1 : QuotientGroup.mk' (powMonoidHom (n : ℕ) : M →* M).range (e.symm m ^ (n : ℕ)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨_, rfl⟩
    rw [h1]
    rfl
  choose ε hε using hfac
  exact (h R).of_injective E.toRingEquiv.toRingHom E.injective ε hε

theorem torsionSeparating_of_finite [Finite M] : TorsionSeparating.{u} M := by
  intro R _ g t hgt
  have : Nonempty M := ⟨1⟩
  obtain ⟨k, hk⟩ := hgt ⟨Nat.card M, Nat.card_pos⟩
  obtain ⟨ε, hε⟩ := exists_torsionMap_factor (RingHom.id (MonoidAlgebra R M)) (Nat.card M) fun m ↦ by
    rw [RingHom.id_apply, single_pow, one_pow, pow_card_eq_one']
    rfl
  refine ⟨k, (hε (g ^ k * t)).trans ?_⟩
  have hk' : torsionMap R M (Nat.card M) (g ^ k * t) = 0 := hk
  rw [hk', map_zero]

/-- `R[N][M] ≅ R[M][N]`. -/
private noncomputable def swapEquiv (R M N : Type*) [CommRing R] [CommGroup M] [CommGroup N] :
    MonoidAlgebra (MonoidAlgebra R N) M ≃+* MonoidAlgebra (MonoidAlgebra R M) N :=
  (curryRingEquiv (R := R) (M := M) (N := N)).symm.trans
    ((MonoidAlgebra.domCongr R R (MulEquiv.prodComm : M × N ≃* N × M)).toRingEquiv.trans curryRingEquiv)

private lemma swapEquiv_single (R M N : Type*) [CommRing R] [CommGroup M] [CommGroup N] (m : M) (n : N) (r : R) :
    swapEquiv R M N (single m (single n r)) = single n (single m r) := by
  change curryRingEquiv (MonoidAlgebra.domCongr R R (MulEquiv.prodComm : M × N ≃* N × M)
    ((curryRingEquiv (R := R) (M := M) (N := N)).symm (single m (single n r)))) = _
  rw [curryRingEquiv_symm_single, MonoidAlgebra.domCongr_single]
  exact curryRingEquiv_single _ _ _

theorem TorsionSeparating.prod (hM : TorsionSeparating.{max u v} M) (hN : TorsionSeparating.{max u v} N) :
    TorsionSeparating.{max u v} (M × N) := by
  intro R _
  -- first divide `M`, then `N`
  have h1 := hM (MonoidAlgebra R N)
  have h2 (n : ℕ+) : IsSeparatingFamily fun m : ℕ+ ↦ ((torsionMap (MonoidAlgebra R (M ⧸ (powMonoidHom (n : ℕ) : M →* M).range)) N
      m).toRingHom.comp (swapEquiv R (M ⧸ (powMonoidHom (n : ℕ) : M →* M).range) N).toRingHom) :=
    (hN (MonoidAlgebra R (M ⧸ (powMonoidHom (n : ℕ) : M →* M).range))).of_injective _ (swapEquiv R _ N).injective
      (fun _ ↦ RingHom.id _) fun _ _ ↦ rfl
  have h3 := h1.comp h2
  have h4 := h3.of_injective (curryRingEquiv (R := R) (M := M) (N := N)).toRingHom curryRingEquiv.injective
    (fun _ ↦ RingHom.id _) (φ' := fun x ↦ ((torsionMap (MonoidAlgebra R (M ⧸ (powMonoidHom (x.1 : ℕ) : M →* M).range)) N
      x.2).toRingHom.comp (swapEquiv R (M ⧸ (powMonoidHom (x.1 : ℕ) : M →* M).range) N).toRingHom).comp
      ((torsionMap (MonoidAlgebra R N) M x.1).toRingHom.comp (curryRingEquiv (R := R) (M := M) (N := N)).toRingHom)) fun _ _ ↦ rfl
  refine h4.of_factor fun x ↦ ⟨x.1 * x.2, exists_torsionMap_factor _ _ fun m ↦ ?_⟩
  change (torsionMap (MonoidAlgebra R (M ⧸ (powMonoidHom (x.1 : ℕ) : M →* M).range)) N x.2 (swapEquiv R _ N (torsionMap
    (MonoidAlgebra R N) M x.1 (curryRingEquiv (single (m.1, m.2) 1))))) ^ (x.1 * x.2 : ℕ) = 1
  rw [curryRingEquiv_single, torsionMap_single, swapEquiv_single, torsionMap_single, single_pow, single_pow, one_pow]
  have e1 : QuotientGroup.mk' (powMonoidHom (x.1 : ℕ) : M →* M).range m.1 ^ (x.1 * x.2 : ℕ) = 1 := by
    rw [pow_mul, ← map_pow]
    have : QuotientGroup.mk' (powMonoidHom (x.1 : ℕ) : M →* M).range (m.1 ^ (x.1 : ℕ)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨_, rfl⟩
    rw [this, one_pow]
  have e2 : QuotientGroup.mk' (powMonoidHom (x.2 : ℕ) : N →* N).range m.2 ^ (x.1 * x.2 : ℕ) = 1 := by
    rw [mul_comm, pow_mul, ← map_pow]
    have : QuotientGroup.mk' (powMonoidHom (x.2 : ℕ) : N →* N).range (m.2 ^ (x.2 : ℕ)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨_, rfl⟩
    rw [this, one_pow]
  rw [e1, e2]
  rfl

end Products

private lemma torsionSeparating_pi (j : Type) [Fintype j] : TorsionSeparating.{u} (j → Multiplicative ℤ) := by
  refine Fintype.induction_empty_option (P := fun α _ ↦ TorsionSeparating.{u} (α → Multiplicative ℤ)) ?_ ?_ ?_ j
  · exact fun α β _ e h ↦ h.of_mulEquiv
      { toFun := fun f b ↦ f (e.symm b)
        invFun := fun f a ↦ f (e a)
        left_inv := fun f ↦ funext fun a ↦ congrArg f (e.symm_apply_apply a)
        right_inv := fun f ↦ funext fun b ↦ congrArg f (e.apply_symm_apply b)
        map_mul' := fun _ _ ↦ rfl }
  · exact torsionSeparating_of_finite
  · intro α _ h
    let E : Multiplicative ℤ × (α → Multiplicative ℤ) ≃* (Option α → Multiplicative ℤ) :=
      { toFun := fun x o ↦ o.elim x.1 x.2
        invFun := fun f ↦ (f none, fun a ↦ f (some a))
        left_inv := fun _ ↦ rfl
        right_inv := fun f ↦ funext fun o ↦ by cases o <;> rfl
        map_mul' := fun x y ↦ funext fun o ↦ by cases o <;> rfl }
    exact (TorsionSeparating.prod.{u, 0} torsionSeparating_int h).of_mulEquiv E

/-- Let `M` be a finitely generated commutative group. Over every ring `R`, the maps `R[M] → R[M / Mⁿ]`, `n > 0`, form a separating family
of ring homomorphisms. -/
theorem isSeparatingFamily_torsionMap (R : Type u) [CommRing R] (M : Type v) [CommGroup M] [Group.FG M] :
    IsSeparatingFamily fun n : ℕ+ ↦ (torsionMap R M n).toRingHom := by
  obtain ⟨ι, j, _, _, p, hp, e, ⟨E⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod M
  have hfin (i : ι) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  have h1 : TorsionSeparating.{u} ((i : ι) → Multiplicative (ZMod (p i ^ e i))) := torsionSeparating_of_finite
  have h2 := TorsionSeparating.prod.{u, 0} (torsionSeparating_pi j) h1
  let E' : MonoidAlgebra R M ≃ₐ[R] MonoidAlgebra R ((j → Multiplicative ℤ) × ((i : ι) → Multiplicative (ZMod (p i ^ e i)))) :=
    MonoidAlgebra.domCongr R R E
  have hfac (n : ℕ+) := exists_torsionMap_factor ((torsionMap R _ n).toRingHom.comp E'.toRingEquiv.toRingHom) n fun m ↦ by
    change torsionMap R _ n (E' (single m 1)) ^ (n : ℕ) = 1
    rw [MonoidAlgebra.domCongr_single, torsionMap_single, single_pow, one_pow, ← map_pow]
    have h1 : QuotientGroup.mk' (powMonoidHom (n : ℕ)).range (E m ^ (n : ℕ)) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨_, rfl⟩
    rw [h1]
    rfl
  choose ε hε using hfac
  exact (h2 R).of_injective E'.toRingEquiv.toRingHom E'.injective ε hε

end MonoidAlgebra
