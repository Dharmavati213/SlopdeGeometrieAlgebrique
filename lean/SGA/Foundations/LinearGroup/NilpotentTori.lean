/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.GroupTheory.Nilpotent
import SGA.Foundations.LinearGroup.TorusConjugacy

/-!
# A torus of a nilpotent linear group is central

Let `k` be an algebraically closed field, and `Γ` a nilpotent group of matrices. (`Γ` need not be closed or connected.)

* `Matrix.GeneralLinearGroup.exists_pow_commute`: let `Q` be a set of matrices of finite order (invertible in `k`), such that all conjugates
  `x ^ l q x ^ (-l)` commute with each other. Then a power of `x` commutes with the elements of `Q`.
* `commute_of_isNilpotent`: a torus of `Γ` is in the centre of `Γ`.

The idea: go up the upper central series. Let `x` be in the next step, and `x t x⁻¹ = w(t) t` for `t` in the torus. Conjugation by `x` permutes the
finitely many weights of the torus and its conjugates, so a power `x ^ M` commutes with the torus. The torus is divisible, so `w(t)` goes down the
upper central series step by step, and `w(t) = 1`.
-/

open Matrix
open scoped IsMulCommutative

variable {k : Type*} [Field k] {n : Type} [Fintype n] [DecidableEq n]

/-- An element of a finite-dimensional commutative algebra over an algebraically closed field is nilpotent if all maps of algebras to the field send it to
zero. -/
lemma isNilpotent_of_forall_algHom [IsAlgClosed k] {A : Type*} [CommRing A] [Algebra k A] [FiniteDimensional k A] {e : A}
    (h : ∀ f : A →ₐ[k] k, f e = 0) : IsNilpotent e := by
  refine nilpotent_iff_mem_prime.mpr fun J hJ ↦ ?_
  have hb : Function.Bijective (algebraMap k (A ⧸ J)) := IsAlgClosed.algebraMap_bijective_of_isIntegral
  let ε : k ≃ₐ[k] A ⧸ J := AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ J)) hb
  have h1 : ε.symm (Ideal.Quotient.mk J e) = 0 := h (ε.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k J))
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact ε.symm.injective (h1.trans (map_zero _).symm)

namespace Matrix.GeneralLinearGroup

/-- A unipotent matrix whose order is invertible in the field is the identity. -/
lemma eq_one_of_isNilpotent_sub_one {u : GL n k} (hu : IsNilpotent ((u : Matrix n n k) - 1)) {m : ℕ} (hm : (m : k) ≠ 0) (h : u ^ m = 1) : u = 1 := by
  let a : Matrix n n k := u
  have h1 : (∑ i ∈ Finset.range m, a ^ i) * (a - 1) = 0 := by
    rw [geom_sum_mul, ← Units.val_pow_eq_pow_val, h, Units.val_one, sub_self]
  have h2 : IsUnit (∑ i ∈ Finset.range m, a ^ i) := by
    have h3 : ∑ i ∈ Finset.range m, a ^ i = algebraMap k (Matrix n n k) m + (a - 1) * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range i, a ^ j := by
      rw [Finset.mul_sum]
      simp_rw [mul_geom_sum]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, map_natCast, nsmul_eq_mul, mul_one, add_sub_cancel]
    rw [h3]
    have hcomm : Commute (a - 1) (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range i, a ^ j) :=
      Commute.sum_right _ _ _ fun i _ ↦ Commute.sum_right _ _ _ fun j _ ↦ ((Commute.refl a).sub_left (Commute.one_left a)).pow_right j
    exact IsNilpotent.isUnit_add_left_of_commute (hcomm.isNilpotent_mul_right hu) ((isUnit_iff_ne_zero.mpr hm).map (algebraMap k (Matrix n n k)))
      (Algebra.commutes _ _).symm
  exact Units.ext (sub_eq_zero.mp ((h2.mul_right_eq_zero).mp h1))

/-- Let `Q` be a set of matrices of finite order (invertible in the field), such that all conjugates `x ^ l q x ^ (-l)` commute with each other. Then a
power of `x` commutes with the elements of `Q`. -/
theorem exists_pow_commute [IsAlgClosed k] (x : GL n k) (Q : Set (GL n k)) (hQ : ∀ q ∈ Q, ∃ m : ℕ, (m : k) ≠ 0 ∧ q ^ m = 1)
    (hc : ∀ l l' : ℕ, ∀ q ∈ Q, ∀ q' ∈ Q, Commute (x ^ l * q * (x ^ l)⁻¹) (x ^ l' * q' * (x ^ l')⁻¹)) :
    ∃ M : ℕ, 0 < M ∧ ∀ q ∈ Q, Commute (x ^ M) q := by
  let s : Set (Matrix n n k) := {a | ∃ (l : ℕ) (q : GL n k), q ∈ Q ∧ a = ((x ^ l * q * (x ^ l)⁻¹ : GL n k) : Matrix n n k)}
  have hs : ∀ a ∈ s, ∀ b ∈ s, a * b = b * a := by
    rintro _ ⟨l, q, hq, rfl⟩ _ ⟨l', q', hq', rfl⟩
    rw [← Units.val_mul, ← Units.val_mul, (hc l l' q hq q' hq').eq]
  let A := Algebra.adjoin k s
  have : IsMulCommutative A := Algebra.isMulCommutative_adjoin k hs
  -- conjugation by `x`
  let cx : Matrix n n k →ₐ[k] Matrix n n k :=
    { toFun := fun a ↦ (x : Matrix n n k) * a * ((x⁻¹ : GL n k) : Matrix n n k)
      map_one' := by rw [mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      map_mul' := fun a b ↦ by
        have h1 : ((x⁻¹ : GL n k) : Matrix n n k) * (x : Matrix n n k) = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        calc (x : Matrix n n k) * (a * b) * ((x⁻¹ : GL n k) : Matrix n n k)
            = (x : Matrix n n k) * a * 1 * b * ((x⁻¹ : GL n k) : Matrix n n k) := by rw [mul_one, ← mul_assoc (x : Matrix n n k) a b]
          _ = _ := by rw [← h1]; simp only [mul_assoc]
      map_zero' := by rw [mul_zero, zero_mul]
      map_add' := fun a b ↦ by rw [mul_add, add_mul]
      commutes' := fun c ↦ by
        rw [← Algebra.commutes, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] }
  have hcx (l : ℕ) (q : GL n k) : cx ((x ^ l * q * (x ^ l)⁻¹ : GL n k) : Matrix n n k) = ((x ^ (l + 1) * q * (x ^ (l + 1))⁻¹ : GL n k) : Matrix n n k) := by
    change (x : Matrix n n k) * _ * ((x⁻¹ : GL n k) : Matrix n n k) = _
    rw [← Units.val_mul, ← Units.val_mul]
    congr 1
    rw [pow_succ']
    group
  have hA : A ≤ A.comap cx := Algebra.adjoin_le (by
    rintro _ ⟨l, q, hq, rfl⟩
    change cx _ ∈ A
    rw [hcx]
    exact Algebra.subset_adjoin ⟨l + 1, q, hq, rfl⟩)
  let c : A →ₐ[k] A := (cx.comp A.val).codRestrict A fun a ↦ hA a.2
  -- two powers of the conjugation have the same effect on the maps to the field
  have hfin : Finite (A →ₐ[k] k) := inferInstance
  let F (l : ℕ) (f : A →ₐ[k] k) : A →ₐ[k] k := f.comp (c ^ l)
  obtain ⟨l, l', hne, hF⟩ := Finite.exists_ne_map_eq_of_infinite F
  wlog hlt : l < l' generalizing l l'
  · exact this l' l hne.symm hF.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  refine ⟨l' - l, Nat.sub_pos_of_lt hlt, fun q hq ↦ ?_⟩
  have hmem (j : ℕ) : ((x ^ j * q * (x ^ j)⁻¹ : GL n k) : Matrix n n k) ∈ A := Algebra.subset_adjoin ⟨j, q, hq, rfl⟩
  let a (j : ℕ) : A := ⟨_, hmem j⟩
  have ha (j : ℕ) : (c ^ j) (a 0) = a j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', AlgHom.mul_apply, ih]
      exact Subtype.ext (hcx j q)
  have hnil : IsNilpotent (a l' - a l) := isNilpotent_of_forall_algHom (k := k) fun f ↦ by
    have h1 : f ((c ^ l) (a 0)) = f ((c ^ l') (a 0)) := DFunLike.congr_fun (congrFun hF f) (a 0)
    rw [map_sub, ← ha l', ← ha l, h1, sub_self]
  let b (j : ℕ) : GL n k := x ^ j * q * (x ^ j)⁻¹
  have hnil' : IsNilpotent ((b l' : Matrix n n k) - (b l : Matrix n n k)) := by
    have h1 := hnil.map A.val
    rwa [map_sub] at h1
  have hbc : Commute (b l') (b l) := hc l' l q hq q hq
  obtain ⟨m, hm, hqm⟩ := hQ q hq
  have hbm (j : ℕ) : b j ^ m = 1 := by
    change (x ^ j * q * (x ^ j)⁻¹) ^ m = 1
    rw [conj_pow, hqm, mul_one, mul_inv_cancel]
  have h1 : b l' * (b l)⁻¹ = 1 := by
    refine eq_one_of_isNilpotent_sub_one ?_ hm ?_
    · have h2 : ((b l' * (b l)⁻¹ : GL n k) : Matrix n n k) - 1 = ((b l' : Matrix n n k) - (b l : Matrix n n k)) * (((b l)⁻¹ : GL n k) : Matrix n n k) := by
        rw [sub_mul, ← Units.val_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      have h3 : Commute ((b l' : Matrix n n k) - (b l : Matrix n n k)) (((b l)⁻¹ : GL n k) : Matrix n n k) := by
        refine Commute.sub_left ?_ ?_
        · exact (hbc.inv_right).units_val
        · exact ((Commute.refl (b l)).inv_right).units_val
      rw [h2]
      exact h3.isNilpotent_mul_right hnil'
    · rw [hbc.inv_right.mul_pow, inv_pow, hbm, hbm, inv_one, mul_one]
  rw [mul_inv_eq_one] at h1
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have h2 : l + d + 1 - l = d + 1 := by lia
  rw [h2]
  have h3 : x ^ l * (x ^ (d + 1) * q * (x ^ (d + 1))⁻¹) * (x ^ l)⁻¹ = x ^ l * q * (x ^ l)⁻¹ := by
    refine Eq.trans ?_ h1
    change _ = x ^ (l + d + 1) * q * (x ^ (l + d + 1))⁻¹
    rw [add_assoc, pow_add]
    group
  have h4 := mul_left_cancel (mul_right_cancel h3)
  rw [mul_inv_eq_iff_eq_mul] at h4
  exact h4

end Matrix.GeneralLinearGroup

/-- A torus of a nilpotent group of matrices over an algebraically closed field is in the centre of the group. -/
theorem commute_of_isNilpotent [IsAlgClosed k] {Γ : Type*} [Group Γ] [Group.IsNilpotent Γ] {ρ : Γ →* GL n k} (hρ : Function.Injective ρ) {r : ℕ}
    {τ : (Fin r → kˣ) →* Γ} (hτ : IsTorusHom (ρ.comp τ)) (x : Γ) (t : Fin r → kˣ) : Commute x (τ t) := by
  -- a prime number that is invertible in `k`
  obtain ⟨ℓ, hℓ, hk⟩ : ∃ ℓ : ℕ, ℓ.Prime ∧ (ℓ : k) ≠ 0 := by
    by_cases h2 : (2 : k) = 0
    · refine ⟨3, Nat.prime_three, fun h3 ↦ one_ne_zero (α := k) ?_⟩
      have h4 : ((3 : ℕ) : k) = 2 + 1 := by norm_num
      rwa [h4, h2, zero_add] at h3
    · exact ⟨2, Nat.prime_two, by exact_mod_cast h2⟩
  obtain ⟨j₀, hj₀⟩ := hτ.exists_commute_of_torsion hℓ hk
  let Z (i : ℕ) : Subgroup Γ := Subgroup.upperCentralSeries Γ i
  have hZ (i : ℕ) (y g : Γ) (hy : y ∈ Z (i + 1)) : y * g * y⁻¹ * g⁻¹ ∈ Z i := Subgroup.mem_upperCentralSeries_succ_iff.mp hy g
  have hZn (i : ℕ) (y g : Γ) (hy : y ∈ Z i) : g * y * g⁻¹ ∈ Z i := (inferInstance : (Z i).Normal).conj_mem y hy g
  have key (i : ℕ) : ∀ x ∈ Z i, ∀ t, Commute x (τ t) := by
    induction i with
    | zero =>
      intro x hx t
      rw [show x = 1 from hx]
      exact Commute.one_left _
    | succ i ih =>
      intro x hx
      -- `x t x⁻¹ = w(t) t`
      let w (t : Fin r → kˣ) : Γ := x * τ t * x⁻¹ * (τ t)⁻¹
      have hw (t : Fin r → kˣ) : w t ∈ Z i := hZ i x (τ t) hx
      have hwt (t : Fin r → kˣ) : x * τ t * x⁻¹ = w t * τ t := by simp [w]
      have hwmul (t t' : Fin r → kˣ) : w (t * t') = w t * w t' := by
        have h1 : x * τ (t * t') * x⁻¹ = x * τ t * x⁻¹ * (x * τ t' * x⁻¹) := by
          rw [map_mul]
          group
        have h2 : w (t * t') * τ (t * t') = w t * w t' * τ (t * t') := by
          rw [← hwt, h1, hwt, hwt, map_mul, mul_assoc, ← mul_assoc (τ t), ← (ih _ (hw t') t).eq]
          simp only [mul_assoc]
        exact mul_right_cancel h2
      have hwpow (t : Fin r → kˣ) (M : ℕ) : w (t ^ M) = w t ^ M := by
        have hone : w 1 = 1 := by simp [w]
        exact map_pow (MonoidHom.mk' w hwmul) t M
      -- the conjugates of the torus
      have hcent (t : Fin r → kˣ) (l : ℕ) (y : Γ) (hy : y ∈ Z i) : Commute (x ^ l * τ t * (x ^ l)⁻¹) y := by
        have h1 : Commute (τ t) ((x ^ l)⁻¹ * y * (x ^ l)⁻¹⁻¹) := (ih _ (hZn i y (x ^ l)⁻¹ hy) t).symm
        have h2 := h1.map (MulAut.conj (x ^ l))
        have h3 : MulAut.conj (x ^ l) ((x ^ l)⁻¹ * y * (x ^ l)⁻¹⁻¹) = y := by
          rw [MulAut.conj_apply]
          group
        rwa [h3, MulAut.conj_apply] at h2
      have hconj (t : Fin r → kˣ) (l : ℕ) : ∃ u ∈ Z i, x ^ l * τ t * (x ^ l)⁻¹ = u * τ t := by
        induction l with
        | zero => exact ⟨1, one_mem _, by simp⟩
        | succ l ihl =>
          obtain ⟨u, hu, hul⟩ := ihl
          refine ⟨x * u * x⁻¹ * w t, mul_mem (hZn i u x hu) (hw t), ?_⟩
          have h1 : x ^ (l + 1) * τ t * (x ^ (l + 1))⁻¹ = x * (x ^ l * τ t * (x ^ l)⁻¹) * x⁻¹ := by
            rw [pow_succ']
            group
          rw [h1, hul, mul_assoc _ (w t), ← hwt]
          group
      have hcomm (t t' : Fin r → kˣ) (l l' : ℕ) : Commute (x ^ l * τ t * (x ^ l)⁻¹) (x ^ l' * τ t' * (x ^ l')⁻¹) := by
        obtain ⟨u', hu', e'⟩ := hconj t' l'
        rw [e']
        refine (hcent t l u' hu').mul_right ?_
        obtain ⟨u, hu, e⟩ := hconj t l
        rw [e]
        refine Commute.mul_left (ih u hu t') ?_
        change τ t * τ t' = τ t' * τ t
        rw [← map_mul, ← map_mul, mul_comm]
      -- a power of `x` commutes with the torus
      obtain ⟨M, hM, hMQ⟩ := Matrix.GeneralLinearGroup.exists_pow_commute (ρ x) {q | ∃ (j : ℕ) (t : Fin r → kˣ), t ^ ℓ ^ j = 1 ∧ q = ρ (τ t)} (by
          rintro _ ⟨j, t, ht, rfl⟩
          refine ⟨ℓ ^ j, ?_, ?_⟩
          · rw [Nat.cast_pow]
            exact pow_ne_zero _ hk
          · rw [← map_pow, ← map_pow, ht, map_one, map_one]) (by
          rintro l l' _ ⟨j, t, ht, rfl⟩ _ ⟨j', t', ht', rfl⟩
          have h1 := (hcomm t t' l l').map ρ
          simpa only [map_mul, map_pow, map_inv] using h1)
      have hxM (t : Fin r → kˣ) : Commute (x ^ M) (τ t) := by
        have h1 := hj₀ j₀ le_rfl (ρ x ^ M) (fun t ht ↦ hMQ _ ⟨j₀, t, ht, rfl⟩) t
        refine hρ ?_
        rw [map_mul, map_mul, map_pow]
        exact h1.eq
      -- `w(t)` goes down the upper central series
      have hstep (j : ℕ) (hj : ∀ t, w t ∈ Z (j + 1)) : ∀ t, w t ∈ Z j := by
        have hl (t : Fin r → kˣ) (l : ℕ) : ∃ v ∈ Z j, x ^ l * τ t * (x ^ l)⁻¹ = v * w t ^ l * τ t := by
          induction l with
          | zero => exact ⟨1, one_mem _, by simp⟩
          | succ l ihl =>
            obtain ⟨v, hv, hvl⟩ := ihl
            -- `x w x⁻¹ = v' w`
            have hv' : x * w t ^ l * x⁻¹ * (w t ^ l)⁻¹ ∈ Z j := by
              have h1 := hZ j (w t ^ l) x (pow_mem (hj t) l)
              have h2 := inv_mem h1
              have h3 : (w t ^ l * x * (w t ^ l)⁻¹ * x⁻¹)⁻¹ = x * w t ^ l * x⁻¹ * (w t ^ l)⁻¹ := by group
              rwa [h3] at h2
            refine ⟨x * v * x⁻¹ * (x * w t ^ l * x⁻¹ * (w t ^ l)⁻¹), mul_mem (hZn j v x hv) hv', ?_⟩
            have h1 : x ^ (l + 1) * τ t * (x ^ (l + 1))⁻¹ = x * (x ^ l * τ t * (x ^ l)⁻¹) * x⁻¹ := by
              rw [pow_succ']
              group
            rw [h1, hvl, pow_succ, mul_assoc _ (w t ^ l * w t) (τ t), mul_assoc (w t ^ l) (w t) (τ t), ← hwt]
            group
        have hMt (t : Fin r → kˣ) : w t ^ M ∈ Z j := by
          obtain ⟨v, hv, hvM⟩ := hl t M
          have h1 : x ^ M * τ t * (x ^ M)⁻¹ = τ t := by
            rw [(hxM t).eq, mul_inv_cancel_right]
          rw [h1] at hvM
          have h2 : v * w t ^ M = 1 := mul_right_cancel (hvM.symm.trans (one_mul _).symm)
          rw [← inv_eq_of_mul_eq_one_right h2]
          exact inv_mem hv
        intro t
        -- the torus is divisible
        have hdiv : ∃ t' : Fin r → kˣ, t' ^ M = t := by
          have h1 (c : Fin r) : ∃ s : kˣ, s ^ M = t c := by
            obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (t c : k) hM
            have hz0 : z ≠ 0 := by
              rintro rfl
              rw [zero_pow hM.ne'] at hz
              exact (t c).ne_zero hz.symm
            exact ⟨Units.mk0 z hz0, Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, hz])⟩
          choose t' ht' using h1
          exact ⟨t', funext ht'⟩
        obtain ⟨t', rfl⟩ := hdiv
        rw [hwpow]
        exact hMt t'
      have hzero : ∀ t, w t ∈ Z 0 := by
        have h1 (j : ℕ) : (∀ t, w t ∈ Z j) → ∀ t, w t ∈ Z 0 := by
          induction j with
          | zero => exact id
          | succ j ihj => exact fun h ↦ ihj (hstep j h)
        exact h1 i hw
      intro t
      have h1 : w t = 1 := hzero t
      have h2 := hwt t
      rw [h1, one_mul, mul_inv_eq_iff_eq_mul] at h2
      exact h2
  obtain ⟨c, hc⟩ := Group.IsNilpotent.nilpotent (G := Γ)
  have hx : x ∈ Subgroup.upperCentralSeries Γ c := by
    rw [hc]
    trivial
  exact key c x hx t
