/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Torsion
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas

/-!
# Properties of group algebras of commutative groups

Let `R` be a nonzero ring and `M` a commutative group.

* `MonoidAlgebra.moduleFinite_iff`: `R[M]` is a finite `R`-module iff `M` is finite.
* `MonoidAlgebra.isIntegral_iff`: `R[M]` is integral over `R` iff `M` is a torsion group.
* `AddMonoidHom.exists_lift_of_orders`: lifting homomorphisms from finitely generated groups.
* `MonoidAlgebra.formallySmooth_of_fg`: if `M` is finitely generated and the orders of its torsion
  elements are invertible in `R`, then `R[M]` is formally smooth over `R`.
* `MonoidAlgebra.orderOf_ne_zero_of_isReduced`: if `R` is a field and `R[M]` is reduced, the order
  of a torsion element of `M` is nonzero in `R`.

## References

* SGA 3, Exposé VIII, 2.1.
-/

namespace MonoidAlgebra

variable {R M : Type*} [CommRing R] [CommGroup M]

omit [CommGroup M] in
/-- The group algebra `R[M]` is a finite `R`-module iff `M` is finite. -/
theorem moduleFinite_iff [Nontrivial R] : Module.Finite R (MonoidAlgebra R M) ↔ Finite M := by
  have b : Module.Basis M R (MonoidAlgebra R M) := ⟨MonoidAlgebra.coeffLinearEquiv R⟩
  exact ⟨fun _ ↦ Module.Finite.finite_basis b, fun _ ↦ Module.Finite.of_basis b⟩

omit [CommGroup M] in
/-- The rank of the group algebra `R[M]` is the number of elements of `M`. -/
theorem finrank_eq [Nontrivial R] [Finite M] :
    Module.finrank R (MonoidAlgebra R M) = Nat.card M := by
  have b : Module.Basis M R (MonoidAlgebra R M) := ⟨MonoidAlgebra.coeffLinearEquiv R⟩
  exact Module.finrank_eq_nat_card_basis b

/-- The group algebra `R[M]` is integral over `R` iff `M` is a torsion group. -/
theorem isIntegral_iff [Nontrivial R] :
    Algebra.IsIntegral R (MonoidAlgebra R M) ↔ IsMulTorsion M := by
  constructor
  · intro h m
    obtain ⟨p, hp, hp0⟩ := h.isIntegral (of R M m)
    by_contra hm
    have hinj := injective_pow_iff_not_isOfFinOrder.mpr hm
    have hp1 : Polynomial.aeval (of R M m) p = 0 := hp0
    rw [Polynomial.aeval_eq_sum_range] at hp1
    have := congr(($hp1).coeff (m ^ p.natDegree))
    simp only [← map_pow] at this
    simp only [coeff_sum] at this
    rw [Finset.sum_apply'] at this
    have h1 (k : ℕ) : (p.coeff k • of R M (m ^ k)).coeff (m ^ p.natDegree) =
        if k = p.natDegree then p.coeff k else 0 := by
      classical
      rw [coeff_smul, Finsupp.smul_apply, of_apply, coeff_single, Finsupp.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
      simp only [hinj.eq_iff]
    simp only [h1, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_self, ite_true,
      hp.coeff_natDegree] at this
    exact one_ne_zero this
  · intro h
    refine ⟨fun x ↦ ?_⟩
    induction x using MonoidAlgebra.induction_on with
    | of m =>
      obtain ⟨n, hn, hm⟩ := isOfFinOrder_iff_pow_eq_one.mp (h m)
      refine IsIntegral.of_pow hn ?_
      rw [← map_pow, hm, map_one]
      exact isIntegral_one
    | add a b ha hb => exact ha.add hb
    | smul r a ha => exact ha.smul r

/-- If `M` has an element of prime order `p` and `p = 0` in `R`, then `R[M]` is not reduced. -/
theorem not_isReduced_of_orderOf [Nontrivial R] {p : ℕ} [Fact p.Prime] [CharP R p] {m : M}
    (hm : orderOf m = p) : ¬ IsReduced (MonoidAlgebra R M) := by
  intro h
  have := charP_of_injective_algebraMap (R := R) (A := MonoidAlgebra R M)
    (FaithfulSMul.algebraMap_injective R _) p
  have h0 : of R M m - 1 = 0 := by
    refine h.eq_zero _ ⟨p, ?_⟩
    rw [sub_pow_char, ← map_pow, ← hm, pow_orderOf_eq_one, map_one, one_pow, sub_self]
  have h1 : m = 1 := of_injective (R := R) ((sub_eq_zero.mp h0).trans (map_one _).symm)
  rw [h1, orderOf_one] at hm
  exact (Fact.out : p.Prime).one_lt.ne hm

/-- If `R` is a field and `R[M]` is reduced, the order of every element of finite order of `M` is
nonzero in `R`. -/
theorem orderOf_ne_zero_of_isReduced {k : Type*} [Field k] [IsReduced (MonoidAlgebra k M)] {m : M}
    (hm : IsOfFinOrder m) : (orderOf m : k) ≠ 0 := by
  intro h0
  obtain ⟨p, hp⟩ := CharP.exists k
  have hdvd : p ∣ orderOf m := (CharP.cast_eq_zero_iff k p _).mp h0
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hm.orderOf_pos.ne' (Nat.eq_zero_of_zero_dvd hdvd)
  have hpp : p.Prime := (CharP.char_is_prime_or_zero k p).resolve_right hp0
  have : Fact p.Prime := ⟨hpp⟩
  obtain ⟨d, hd⟩ := hdvd
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hm.orderOf_pos.ne' (by simpa using hd)
  refine not_isReduced_of_orderOf (R := k) (p := p) (m := m ^ d) ?_ ‹_›
  rw [orderOf_pow_of_dvd hd0 ⟨p, by rw [hd, mul_comm]⟩, hd, Nat.mul_div_cancel _ hd0.bot_lt]

end MonoidAlgebra

section Lift

open scoped DirectSum

variable {X B C : Type*} [AddCommGroup X] [AddCommGroup B] [AddCommGroup C]

/-- The case of a direct sum of cyclic groups in `AddMonoidHom.exists_lift_of_orders`. -/
lemma AddMonoidHom.exists_lift_directSum {κ ι : Type*} [DecidableEq ι] (q : ι → ℕ) (π : B →+ C)
    (hπ : Function.Surjective π)
    (h : ∀ i, ∀ c : C, q i • c = 0 → ∃ b : B, π b = c ∧ q i • b = 0)
    (f : (κ →₀ ℤ) × (⨁ i : ι, ZMod (q i)) →+ C) :
    ∃ g : (κ →₀ ℤ) × (⨁ i : ι, ZMod (q i)) →+ B, π.comp g = f := by
  choose b hb using fun i : κ ↦ hπ (f (Finsupp.single i 1, 0))
  have hex (i : ι) : ∃ b' : B, π b' = f (0, DirectSum.of (fun i ↦ ZMod (q i)) i 1) ∧
      q i • b' = 0 := by
    refine h i _ ?_
    rw [← map_nsmul, Prod.smul_mk, smul_zero, ← map_nsmul, nsmul_one, ZMod.natCast_self, map_zero]
    exact map_zero f
  choose b' hb' hb'0 using hex
  let g₁ : (κ →₀ ℤ) →+ B := Finsupp.liftAddHom fun i ↦ (zmultiplesHom B (b i))
  let g₂ : (⨁ i : ι, ZMod (q i)) →+ B :=
    DirectSum.toAddMonoid fun i ↦ ZMod.lift (q i) ⟨zmultiplesHom B (b' i), by
      simpa using hb'0 i⟩
  refine ⟨g₁.coprod g₂, ?_⟩
  have key₁ : (π.comp (g₁.coprod g₂)).comp (AddMonoidHom.inl _ _) =
      f.comp (AddMonoidHom.inl _ _) := by
    refine Finsupp.addHom_ext' fun i ↦ AddMonoidHom.ext_int ?_
    simp [g₁, hb]
  have key₂ : (π.comp (g₁.coprod g₂)).comp (AddMonoidHom.inr _ _) =
      f.comp (AddMonoidHom.inr _ _) := by
    refine DirectSum.addHom_ext' fun i ↦ ?_
    refine (AddMonoidHom.cancel_right (f := Int.castAddHom (ZMod (q i)))
      ZMod.intCast_surjective).mp (AddMonoidHom.ext_int ?_)
    have h1 : ZMod.lift (q i) ⟨zmultiplesHom B (b' i), by simpa using hb'0 i⟩ 1 = b' i := by
      rw [← Int.cast_one, ZMod.lift_coe]
      simp
    simp [g₂, h1, hb']
  rw [← AddMonoidHom.coprod_unique (π.comp (g₁.coprod g₂)), key₁, key₂, AddMonoidHom.coprod_unique]

/-- Let `π : B → C` be a surjective homomorphism such that, for every order `n` of an element of
finite order of `X`, every element of `C` killed by `n` is the image of an element of `B` killed by
`n`. If `X` is finitely generated, every homomorphism `X → C` factors through `π`. -/
theorem AddMonoidHom.exists_lift_of_orders [AddGroup.FG X] (π : B →+ C)
    (hπ : Function.Surjective π)
    (h : ∀ x : X, IsOfFinAddOrder x → ∀ c : C, addOrderOf x • c = 0 →
      ∃ b : B, π b = c ∧ addOrderOf x • b = 0)
    (f : X →+ C) : ∃ g : X →+ B, π.comp g = f := by
  classical
  obtain ⟨n, ι, _, p, hp, e, ⟨E⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod X
  obtain ⟨g', hg'⟩ := AddMonoidHom.exists_lift_directSum (κ := Fin n) (fun i ↦ p i ^ e i) π hπ
    (fun i c hc ↦ by
      let x : X := E.symm (0, DirectSum.of (fun i ↦ ZMod (p i ^ e i)) i 1)
      have hx : addOrderOf x = p i ^ e i := by
        have h1 : addOrderOf x = addOrderOf (1 : ZMod (p i ^ e i)) := by
          refine addOrderOf_injective (E.symm.toAddMonoidHom.comp ((AddMonoidHom.inr _ _).comp
            (DirectSum.of (fun i ↦ ZMod (p i ^ e i)) i))) ?_ 1
          exact E.symm.injective.comp
            ((Prod.mk_right_injective 0).comp (DirectSum.of_injective i))
        rw [h1, ZMod.addOrderOf_one]
      rw [← hx] at hc ⊢
      exact h x (addOrderOf_pos_iff.mp (by rw [hx]; exact pow_pos (hp i).pos _)) c hc)
    (f.comp E.symm.toAddMonoidHom)
  refine ⟨g'.comp E.toAddMonoidHom, AddMonoidHom.ext fun x ↦ ?_⟩
  have := DFunLike.congr_fun hg' (E x)
  simpa using this

end Lift

namespace MonoidAlgebra

variable {R M : Type*} [CommRing R] [CommGroup M]

/-- Units lift along a square zero ideal. -/
lemma exists_unit_lift {B : Type*} [CommRing B] {I : Ideal B} (hI : I ^ 2 = ⊥) (c : (B ⧸ I)ˣ) :
    ∃ b : Bˣ, Units.map (Ideal.Quotient.mk I : B →* B ⧸ I) b = c := by
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (c : B ⧸ I)
  have hu : IsUnit b := by
    refine (IsNilpotent.isUnit_quotient_mk_iff (I := I) ⟨2, hI⟩).mp ?_
    rw [hb]
    exact c.isUnit
  exact ⟨hu.unit, Units.ext hb⟩

/-- Roots of unity of order invertible in the ring lift along a square zero ideal. -/
lemma exists_unit_pow_eq_one {B : Type*} [CommRing B] {I : Ideal B} (hI : I ^ 2 = ⊥) {n : ℕ}
    (hn : IsUnit (n : B)) (c : (B ⧸ I)ˣ) (hc : c ^ n = 1) :
    ∃ b : Bˣ, Units.map (Ideal.Quotient.mk I : B →* B ⧸ I) b = c ∧ b ^ n = 1 := by
  obtain ⟨b, hb⟩ := exists_unit_lift hI c
  obtain ⟨t, ht⟩ := hn.exists_right_inv
  have hi : (b : B) ^ n - 1 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_one]
    have := congrArg Units.val hc
    rw [← hb] at this
    simpa using sub_eq_zero.mpr this
  have hsq {x y : B} (hx : x ∈ I) (hy : y ∈ I) : x * y = 0 := by
    have : x * y ∈ I ^ 2 := by rw [sq]; exact Ideal.mul_mem_mul hx hy
    rwa [hI, Ideal.mem_bot] at this
  have hpow {x : B} (hx : x ∈ I) (k : ℕ) : (1 - x) ^ k = 1 - k * x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih]
      have := hsq hx hx
      push_cast
      linear_combination (k : B) * this
  set i : B := (b : B) ^ n - 1 with hidef
  have hti : t * i ∈ I := I.mul_mem_left _ hi
  let v : Bˣ := ⟨1 - t * i, 1 + t * i, by linear_combination -hsq hti hti,
    by linear_combination -hsq hti hti⟩
  refine ⟨b * v, Units.ext ?_, Units.ext ?_⟩
  · have hv : Ideal.Quotient.mk I (v : B) = 1 := by
      change Ideal.Quotient.mk I (1 - t * i) = 1
      rw [map_sub, map_one, Ideal.Quotient.eq_zero_iff_mem.mpr hti, sub_zero]
    rw [← hb, map_mul]
    simp [hv]
  · rw [mul_pow, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      show (v : B) = 1 - t * i from rfl, hpow hti n, Units.val_one]
    have h2 := hsq hi hi
    linear_combination -h2 - i * (b : B) ^ n * ht + (1 + i) * hidef - hidef

/-- If `M` is a finitely generated commutative group and the orders of its elements of finite order
are invertible in `R`, then `R[M]` is formally smooth over `R`. -/
theorem formallySmooth_of_fg [Group.FG M] (h : ∀ m : M, IsOfFinOrder m → IsUnit (orderOf m : R)) :
    Algebra.FormallySmooth R (MonoidAlgebra R M) := by
  refine Algebra.FormallySmooth.of_comp_surjective fun B _ _ I hI f ↦ ?_
  let fu : M →* (B ⧸ I)ˣ := MonoidHom.toHomUnits ((f : MonoidAlgebra R M →* B ⧸ I).comp (of R M))
  let π : Bˣ →* (B ⧸ I)ˣ := Units.map (Ideal.Quotient.mk I : B →* B ⧸ I)
  obtain ⟨g, hg⟩ := AddMonoidHom.exists_lift_of_orders (X := Additive M)
    (MonoidHom.toAdditive π) (fun c ↦ (exists_unit_lift hI c).imp fun _ ↦ id)
    (fun x hx c hc ↦ by
      have hn : IsUnit ((orderOf x.toMul : ℕ) : B) := by
        have := (h x.toMul (isOfFinAddOrder_ofMul_iff.mp hx)).map (algebraMap R B)
        rwa [map_natCast] at this
      obtain ⟨b, hb, hb'⟩ := exists_unit_pow_eq_one hI hn c.toMul hc
      exact ⟨.ofMul b, hb, hb'⟩) (MonoidHom.toAdditive fu)
  let gu : M →* Bˣ := MonoidHom.toAdditive.symm g
  refine ⟨MonoidAlgebra.lift R B M ((Units.coeHom B).comp gu), ?_⟩
  refine MonoidAlgebra.algHom_ext (fun m ↦ ?_) (Subsingleton.elim _ _)
  have := congrArg Units.val (congrArg Additive.toMul (DFunLike.congr_fun hg (.ofMul m)))
  simpa [gu, fu, π] using this

end MonoidAlgebra
