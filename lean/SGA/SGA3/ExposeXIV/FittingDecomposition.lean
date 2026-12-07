/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.RingTheory.OrzechProperty
import Mathlib.RingTheory.Polynomial.Basic

/-!
# SGA 3, Exposé XIV, 2.13: the nilpotent part of an endomorphism

Let `M` be a finite module over a ring `A`, and `u` an endomorphism of `M`.

* `nilspace u`: the elements killed by a power of `u`.
* `decomposition_tfae`: 2.13, (i) ⇔ (ii) ⇔ (iii). `M` is the sum of a part where `u` is nilpotent and a part where `u` is bijective, iff
  `Im u ^ n + Ker u ^ n = M` for some `n > 0`, iff the nilspace is a direct summand and `M = Nil(u) + u(M)`.
* `sup_eq_top_of_aeval_eq_zero`: 2.13, (iv) ⇒ (ii). If `u` is a root of `t ^ r Q(t)`, where `Q(0)` is invertible, the conditions hold.
* `hasDecomposition_of_charpoly`: in particular if the characteristic polynomial has this form.
-/

open Polynomial

namespace SGA.SGA3.ExposeXIV

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] (u : Module.End A M)

/-- XIV 2.13: the nilspace of `u`: the elements killed by a power of `u`. -/
def nilspace : Submodule A M where
  carrier := {x | ∃ n, (u ^ n) x = 0}
  add_mem' := by
    rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    rw [map_add, pow_add, Module.End.mul_apply, Module.End.mul_apply, hn, map_zero, add_zero, ← Module.End.mul_apply, ← pow_add, add_comm, pow_add,
      Module.End.mul_apply, hm, map_zero]
  zero_mem' := ⟨0, map_zero _⟩
  smul_mem' c x := by
    rintro ⟨n, hn⟩
    exact ⟨n, by rw [map_smul, hn, smul_zero]⟩

lemma mem_nilspace {x : M} : x ∈ nilspace u ↔ ∃ n, (u ^ n) x = 0 := Iff.rfl

lemma ker_pow_le_nilspace (n : ℕ) : LinearMap.ker (u ^ n) ≤ nilspace u := fun _ hx ↦ ⟨n, hx⟩

/-- A power of `u` kills a finitely generated submodule of the nilspace. -/
lemma exists_le_ker_pow {N : Submodule A M} (hN : N.FG) (h : N ≤ nilspace u) : ∃ n, N ≤ LinearMap.ker (u ^ n) := by
  classical
  obtain ⟨s, rfl⟩ := hN
  have h1 : ∀ x ∈ s, ∃ n, (u ^ n) x = 0 := fun x hx ↦ h (Submodule.subset_span hx)
  choose! f hf using h1
  refine ⟨s.sup f, Submodule.span_le.mpr fun x hx ↦ ?_⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := f) hx)
  change (u ^ s.sup f) x = 0
  rw [hk, add_comm, pow_add, Module.End.mul_apply, hf x hx, map_zero]

/-- XIV 2.13 (i): `M` is the direct sum of two stable submodules, such that `u` is nilpotent on the first and bijective on the second. -/
def HasDecomposition : Prop :=
  ∃ M' M'' : Submodule A M, IsCompl M' M'' ∧ M' ≤ M'.comap u ∧ M'' ≤ M''.comap u ∧ (∃ n, M' ≤ LinearMap.ker (u ^ n)) ∧
    Set.BijOn u M'' M''

/-- If `M = Nil(u) + u(M)`, then `M = Nil(u) + u ^ n (M)`. -/
lemma nilspace_sup_range_pow (h : nilspace u ⊔ LinearMap.range u = ⊤) (n : ℕ) : nilspace u ⊔ LinearMap.range (u ^ n) = ⊤ := by
  induction n with
  | zero => rw [pow_zero, Module.End.one_eq_id, LinearMap.range_id, sup_top_eq]
  | succ n ih =>
    refine top_unique fun x _ ↦ ?_
    obtain ⟨y, hy, z, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.mp (ih ▸ Submodule.mem_top : x ∈ nilspace u ⊔ LinearMap.range (u ^ n))
    obtain ⟨a, ⟨k, ha⟩, b, ⟨c, rfl⟩, rfl⟩ := Submodule.mem_sup.mp (h ▸ Submodule.mem_top : w ∈ nilspace u ⊔ LinearMap.range u)
    have e : y + (u ^ n) (a + u c) = (y + (u ^ n) a) + (u ^ (n + 1)) c := by
      rw [map_add, pow_succ, Module.End.mul_apply, add_assoc]
    rw [e]
    refine Submodule.add_mem_sup (add_mem hy ⟨k, ?_⟩) ⟨c, rfl⟩
    rw [← Module.End.mul_apply, ← pow_add, add_comm, pow_add, Module.End.mul_apply, ha, map_zero]

variable [Module.Finite A M]

/-- XIV 2.13, (i) ⇔ (ii) ⇔ (iii): let `u` be an endomorphism of a finite module `M` (SGA: `M` is projective; this is not used). The following conditions
are equivalent: (i) `M` is the direct sum of two stable submodules, such that `u` is nilpotent on the first and bijective on the second; (ii)
`Im u ^ n + Ker u ^ n = M` for some `n > 0`; (iii) the nilspace of `u` is a direct summand of `M`, and `M = Nil(u) + u(M)`. -/
theorem decomposition_tfae : List.TFAE [HasDecomposition u,
    ∃ n, 0 < n ∧ LinearMap.range (u ^ n) ⊔ LinearMap.ker (u ^ n) = ⊤,
    (∃ M'' : Submodule A M, IsCompl (nilspace u) M'') ∧ nilspace u ⊔ LinearMap.range u = ⊤] := by
  tfae_have 1 → 3 := by
    rintro ⟨M', M'', hc, -, -, ⟨n, hn⟩, hb⟩
    have hpow (k : ℕ) : ∀ x ∈ M'', (u ^ k) x = 0 → x = 0 := by
      induction k with
      | zero => exact fun x _ hx ↦ hx
      | succ k ih =>
        intro x hx h
        rw [pow_succ, Module.End.mul_apply] at h
        have h0 := ih (u x) (hb.mapsTo hx) h
        exact hb.injOn hx M''.zero_mem (by rw [h0, map_zero])
    have hnil : nilspace u = M' := by
      refine le_antisymm ?_ fun x hx ↦ ⟨n, hn hx⟩
      rintro x ⟨k, hk⟩
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (hc.sup_eq_top ▸ Submodule.mem_top : x ∈ M' ⊔ M'')
      have h1 : (u ^ (n + k)) z = 0 := by
        have h2 : (u ^ (n + k)) (y + z) = 0 := by rw [pow_add, Module.End.mul_apply, hk, map_zero]
        have h3 : (u ^ (n + k)) y = 0 := by
          rw [add_comm, pow_add, Module.End.mul_apply, show (u ^ n) y = 0 from hn hy, map_zero]
        rwa [map_add, h3, zero_add] at h2
      rw [hpow _ z hz h1, add_zero]
      exact hy
    refine ⟨⟨M'', hnil ▸ hc⟩, top_unique fun x _ ↦ ?_⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (hc.sup_eq_top ▸ Submodule.mem_top : x ∈ M' ⊔ M'')
    obtain ⟨w, -, rfl⟩ := hb.surjOn hz
    exact Submodule.add_mem_sup (hnil ▸ hy) ⟨w, rfl⟩
  tfae_have 3 → 2 := by
    rintro ⟨⟨M'', hc⟩, h⟩
    have hfg : (nilspace u).FG := by
      have hs : Function.Surjective (Submodule.projectionOnto (nilspace u) M'' hc) := LinearMap.range_eq_top.mp
        (Submodule.range_projectionOnto hc)
      have := Module.Finite.of_surjective _ hs
      exact Module.Finite.iff_fg.mp this
    obtain ⟨n, hn⟩ := exists_le_ker_pow u hfg le_rfl
    refine ⟨n + 1, n.succ_pos, top_unique ?_⟩
    rw [← nilspace_sup_range_pow u h (n + 1), sup_comm]
    refine sup_le_sup le_rfl (hn.trans fun x hx ↦ ?_)
    change (u ^ (n + 1)) x = 0
    rw [pow_succ', Module.End.mul_apply, show (u ^ n) x = 0 from hx, map_zero]
  tfae_have 2 → 1 := by
    rintro ⟨n, hn0, hn⟩
    have hfg : Module.Finite A (LinearMap.range (u ^ n)) := inferInstance
    have hstab : ∀ x ∈ LinearMap.range (u ^ n), u x ∈ LinearMap.range (u ^ n) := by
      rintro _ ⟨y, rfl⟩
      exact ⟨u y, by rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_succ, ← pow_succ']⟩
    let v : Module.End A (LinearMap.range (u ^ n)) := u.restrict hstab
    have hv (x : LinearMap.range (u ^ n)) : (v x).1 = u x.1 := rfl
    have hsurj : Function.Surjective v := by
      rintro ⟨_, ⟨y, rfl⟩⟩
      obtain ⟨_, ⟨z, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.mp (hn ▸ Submodule.mem_top : y ∈ LinearMap.range (u ^ n) ⊔ LinearMap.ker (u ^ n))
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0.ne'
      refine ⟨⟨(u ^ (m + 1)) ((u ^ m) z), ⟨_, rfl⟩⟩, Subtype.ext ?_⟩
      rw [hv]
      change u ((u ^ (m + 1)) ((u ^ m) z)) = (u ^ (m + 1)) ((u ^ (m + 1)) z + w)
      rw [map_add, show (u ^ (m + 1)) w = 0 from hw, add_zero, ← Module.End.mul_apply, ← Module.End.mul_apply, ← Module.End.mul_apply]
      congr 1
      rw [← pow_succ', ← pow_add, ← pow_add]
      congr 1
      omega
    have hinj : Function.Injective v := OrzechProperty.injective_of_surjective_endomorphism v hsurj
    have hpow (k : ℕ) (x : LinearMap.range (u ^ n)) : ((v ^ k) x).1 = (u ^ k) x.1 := by
      induction k generalizing x with
      | zero => rfl
      | succ k ih => rw [pow_succ, Module.End.mul_apply, ih, hv, pow_succ, Module.End.mul_apply]
    have hinjk (k : ℕ) : Function.Injective (v ^ k) := by
      rw [Module.End.coe_pow]
      exact hinj.iterate k
    refine ⟨LinearMap.ker (u ^ n), LinearMap.range (u ^ n), ⟨Submodule.disjoint_def.mpr fun x hx hx' ↦ ?_, codisjoint_iff.mpr (by rw [sup_comm, hn])⟩,
      fun x hx ↦ ?_, hstab, ⟨n, le_rfl⟩, fun x hx ↦ hstab x hx, fun x hx y hy hxy ↦ ?_, fun x hx ↦ ?_⟩
    · have h1 : (v ^ n) ⟨x, hx'⟩ = 0 := Subtype.ext ((hpow n ⟨x, hx'⟩).trans hx)
      exact congrArg Subtype.val (hinjk n (h1.trans (map_zero _).symm))
    · change (u ^ n) (u x) = 0
      rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply, show (u ^ n) x = 0 from hx, map_zero]
    · exact congrArg Subtype.val (@hinj ⟨x, hx⟩ ⟨y, hy⟩ (Subtype.ext hxy))
    · obtain ⟨y, hy⟩ := hsurj ⟨x, hx⟩
      exact ⟨y.1, y.2, congrArg Subtype.val hy⟩
  tfae_finish

omit [Module.Finite A M] in
/-- XIV 2.13, (iv) ⇒ (ii): let `Q` be a polynomial whose constant term is invertible. If `u` is a root of `t ^ r Q(t)`, then
`Im u ^ (r + 1) + Ker u ^ (r + 1) = M`. -/
theorem sup_eq_top_of_aeval_eq_zero {Q : A[X]} (hQ : IsUnit (Q.coeff 0)) (r : ℕ) (h : aeval u (X ^ r * Q) = 0) :
    LinearMap.range (u ^ (r + 1)) ⊔ LinearMap.ker (u ^ (r + 1)) = ⊤ := by
  have hco : IsCoprime (X ^ (r + 1)) Q := by
    refine IsCoprime.pow_left ?_
    obtain ⟨c, hc⟩ := hQ.exists_left_inv
    refine ⟨-(C c * Q.divX), C c, ?_⟩
    have e : Q = X * Q.divX + C (Q.coeff 0) := (X_mul_divX_add Q).symm
    have h1 : C c * C (Q.coeff 0) = 1 := by rw [← C_mul, hc, C_1]
    linear_combination (C c) * e + h1
  obtain ⟨a, b, hab⟩ := hco
  have hab' : aeval u a * u ^ (r + 1) + aeval u b * aeval u Q = 1 := by
    have := congrArg (aeval u) hab
    rwa [map_add, map_mul, map_mul, map_pow, aeval_X, map_one] at this
  refine top_unique fun x _ ↦ ?_
  have hx : x = (u ^ (r + 1)) (aeval u a x) + aeval u b (aeval u Q x) := by
    have h1 := LinearMap.congr_fun hab' x
    have hcomm : aeval u a * u ^ (r + 1) = u ^ (r + 1) * aeval u a := by
      have : aeval u (a * X ^ (r + 1)) = aeval u (X ^ (r + 1) * a) := by rw [mul_comm]
      rwa [map_mul, map_mul, map_pow, aeval_X] at this
    rw [hcomm] at h1
    exact h1.symm
  rw [hx]
  refine Submodule.add_mem_sup ⟨_, rfl⟩ ?_
  change (u ^ (r + 1)) (aeval u b (aeval u Q x)) = 0
  have h2 : aeval u (b * (X * (X ^ r * Q))) = 0 := by rw [map_mul, map_mul, h, mul_zero, mul_zero]
  have h3 : aeval u (X ^ (r + 1) * (b * Q)) = 0 := by
    rw [← h2]
    congr 1
    ring
  have h4 := LinearMap.congr_fun h3 x
  rw [map_mul, map_mul, map_pow, aeval_X] at h4
  exact h4

/-- XIV 2.13, (iv) ⇒ (i), if the module is free and the condition holds on all of `Spec A` (SGA: locally, for projective modules): if the characteristic
polynomial of `u` is `t ^ r Q(t)`, where `Q(0)` is invertible, then `M` is the direct sum of a part where `u` is nilpotent and a part where `u` is
bijective. -/
theorem hasDecomposition_of_charpoly [Module.Free A M] {Q : A[X]} (hQ : IsUnit (Q.coeff 0)) (r : ℕ) (h : u.charpoly = X ^ r * Q) :
    HasDecomposition u :=
  ((decomposition_tfae u).out 2 1 rfl rfl).mp ⟨r + 1, r.succ_pos, sup_eq_top_of_aeval_eq_zero u hQ r (by rw [← h, LinearMap.aeval_self_charpoly])⟩

end SGA.SGA3.ExposeXIV
