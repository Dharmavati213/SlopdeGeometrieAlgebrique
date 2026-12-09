/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.GroupTheory.PGroup
import Mathlib.RepresentationTheory.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Nat.Factors
import SGA.Foundations.CommAlg.FunctionsBialgebra
import SGA.Foundations.CommAlg.HopfUnipotent


/-!
# SGA 3, Exposé XVII, 4.4.1: finite constant groups that are unipotent

Let `k` be a field of characteristic `p > 0` and `Γ` a finite group. The constant group `Γ_k` is
unipotent if and only if every nonzero finite-dimensional representation of `Γ` over `k` has a
nonzero invariant vector (3.5; a representation of `Γ_k` is a representation of `Γ`).

* `forall_exists_fixed_iff_isPGroup`: **4.4.1**, in this form. This holds if and only if `Γ` is a
  `p`-group.
* `isPGroup_iff_forall_orderOf_ne`: SGA's form of the condition. `Γ` has no element of prime order
  `q ≠ p`; over an algebraically closed field, `μ_q ≅ ℤ/q` for `q ≠ p`, so `Γ_k` contains no `μ_q`.

A `p`-group fixes a nonzero vector of the `F_p`-span of an orbit, a finite set of `p`-power order
(`IsPGroup.exists_fixed_point_of_prime_dvd_card_of_fixed_point`). Conversely, an element `g` of
prime order `q ≠ p` gives the representation on the functions whose sums over the cosets `x⟨g⟩`
vanish (`cosetSumZero`), which has no nonzero invariant vector.

* `isCounipotent_functions_iff`: **4.4.1** for the algebra `k^Γ` of functions of `Γ_k`
  (`SGA.Foundations.functionsBialgebra`), with unipotence in the form of 3.5 (vi): every nonzero
  subspace `W` with `Δ(W) ⊆ W ⊗ k^Γ` contains `1`. Such a `W` is stable under right translations;
  for a `p`-group a fixed vector is a nonzero constant; for `g` of prime order `q ≠ p`, the
  functions with vanishing sums over the cosets `⟨g⟩x` give such a `W` without `1`.

Difference with SGA: any field of characteristic `p` is allowed.
-/

universe u

open TensorProduct SGA.Foundations HopfUnipotent

namespace SGA.SGA3.ExposeXVII

variable {p : ℕ} [hp : Fact p.Prime] {k : Type u} [Field k] [CharP k p] {Γ : Type u} [Group Γ]
  [Finite Γ]

/-- A finite `p`-group acting linearly on a nonzero vector space over a field of characteristic `p`
fixes a nonzero vector. -/
theorem exists_fixed_ne_zero_of_isPGroup (hΓ : IsPGroup p Γ) {V : Type u} [AddCommGroup V]
    [Module k V] [Nontrivial V] (ρ : Representation k Γ V) : ∃ v : V, v ≠ 0 ∧ ∀ g, ρ g v = v := by
  classical
  let : Module (ZMod p) V := Module.compHom V (ZMod.castHom (dvd_refl p) k)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let α : Submodule (ZMod p) V := Submodule.span (ZMod p) (Set.range fun g ↦ ρ g v₀)
  have hstab (g : Γ) {w : V} (hw : w ∈ α) : ρ g w ∈ α := by
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, rfl⟩ := hx
      rw [← Module.End.mul_apply, ← map_mul]
      exact Submodule.subset_span ⟨g * h, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx =>
      change ρ g ((ZMod.castHom (dvd_refl p) k c) • x) ∈ α
      rw [map_smul]
      exact α.smul_mem c hx
  have hv₀α : v₀ ∈ α := by
    have : ρ 1 v₀ ∈ α := Submodule.subset_span ⟨(1 : Γ), rfl⟩
    simpa using this
  have : Module.Finite (ZMod p) α :=
    Module.Finite.iff_fg.2 (Submodule.fg_span (Set.finite_range _))
  have : Finite α := Module.finite_of_finite (ZMod p)
  have : Nontrivial α := ⟨⟨⟨v₀, hv₀α⟩, 0, fun h ↦ hv₀ (congrArg Subtype.val h)⟩⟩
  have hcard : p ∣ Nat.card α := by
    have := Fintype.ofFinite α
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
    exact dvd_pow_self p (Module.finrank_pos (R := ZMod p) (M := α)).ne'
  let : MulAction Γ α :=
    { smul := fun g w ↦ ⟨ρ g w, hstab g w.2⟩
      one_smul := fun w ↦ Subtype.ext (by change ρ 1 w = w; rw [map_one]; rfl)
      mul_smul := fun g h w ↦ Subtype.ext (by change ρ (g * h) w = ρ g (ρ h w); rw [map_mul]; rfl) }
  have h0 : (0 : α) ∈ MulAction.fixedPoints Γ α := fun g ↦ Subtype.ext (map_zero (ρ g))
  obtain ⟨b, hb, hb0⟩ := hΓ.exists_fixed_point_of_prime_dvd_card_of_fixed_point α hcard h0
  refine ⟨b, fun h ↦ hb0 (Subtype.ext h.symm), fun g ↦ congrArg Subtype.val (hb g)⟩

variable (k) in
/-- The left regular representation of `Γ` on the functions `Γ → k`: `(h f)(x) = f(h⁻¹ x)`. -/
noncomputable def leftRegular : Representation k Γ (Γ → k) where
  toFun h :=
    { toFun := fun f x ↦ f (h⁻¹ * x)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by ext f x; simp
  map_mul' g h := by ext f x; simp [mul_assoc]

omit [Finite Γ] in
lemma sum_range_pow_succ {g : Γ} {n : ℕ} (hg : g ^ n = 1) (ψ : Γ → k) (x : Γ) :
    ∑ j ∈ Finset.range n, ψ (x * g ^ (j + 1)) = ∑ j ∈ Finset.range n, ψ (x * g ^ j) := by
  have h1 := Finset.sum_range_succ' (fun j ↦ ψ (x * g ^ j)) n
  have h2 := Finset.sum_range_succ (fun j ↦ ψ (x * g ^ j)) n
  rw [hg] at h2
  simp only [pow_zero] at h1
  exact add_right_cancel (h1.symm.trans h2)

variable (k) in
/-- The functions whose sums over the cosets `x ⟨g⟩` vanish (for `g ^ n = 1`). -/
def cosetSumZero (g : Γ) (n : ℕ) : Submodule k (Γ → k) where
  carrier := {f | ∀ x, ∑ j ∈ Finset.range n, f (x * g ^ j) = 0}
  add_mem' {f f'} hf hf' x := by simp [Finset.sum_add_distrib, hf x, hf' x]
  zero_mem' x := by simp
  smul_mem' c f hf x := by simp [← Finset.mul_sum, hf x]

omit [Finite Γ] in
lemma leftRegular_mem_cosetSumZero (g : Γ) (n : ℕ) (h : Γ) {f : Γ → k}
    (hf : f ∈ cosetSumZero k g n) : leftRegular k h f ∈ cosetSumZero k g n := fun x ↦ by
  simpa [leftRegular, mul_assoc] using hf (h⁻¹ * x)

/-- **XVII 4.4.1**, converse: if every nonzero finite-dimensional representation of `Γ` over `k`
has a nonzero invariant vector, `Γ` is a `p`-group. -/
theorem isPGroup_of_forall_exists_fixed
    (H : ∀ (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Nontrivial V]
      (ρ : Representation k Γ V), ∃ v : V, v ≠ 0 ∧ ∀ g, ρ g v = v) : IsPGroup p Γ := by
  classical
  have := Fintype.ofFinite Γ
  rw [IsPGroup.iff_card]
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun {q} hq hqd ↦ ?_⟩
  by_contra hqp
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' q hqd
  have hgq : g ^ q = 1 := hg ▸ pow_orderOf_eq_one g
  set W := cosetSumZero k g q
  let ρW : Representation k Γ W :=
    { toFun h := (leftRegular k h).restrict fun f hf ↦ leftRegular_mem_cosetSumZero g q h hf
      map_one' := by ext f x; simp [leftRegular]
      map_mul' a b := by ext f x; simp [leftRegular, mul_assoc] }
  -- a nonzero element of `W`
  have hg1 : g⁻¹ ≠ 1 := by
    rw [Ne, inv_eq_one]
    rintro rfl
    rw [orderOf_one] at hg
    exact hq.one_lt.ne' hg.symm
  let f₀ : Γ → k := Pi.single 1 1 - Pi.single g⁻¹ 1
  have hf₀ : f₀ ∈ W := fun x ↦ by
    have e (y : Γ) : (Pi.single g⁻¹ 1 : Γ → k) y = (Pi.single 1 1 : Γ → k) (y * g) := by
      by_cases hy : y = g⁻¹
      · simp [hy]
      · rw [Pi.single_eq_of_ne hy, Pi.single_eq_of_ne]
        intro h
        exact hy (eq_inv_of_mul_eq_one_left h)
    simp only [f₀, Pi.sub_apply, Finset.sum_sub_distrib, e, mul_assoc, ← pow_succ]
    rw [sum_range_pow_succ hgq (Pi.single 1 1) x, sub_self]
  have hW : Nontrivial W := ⟨⟨⟨f₀, hf₀⟩, 0, fun h ↦ by
    have := congrFun (congrArg Subtype.val h) 1
    simp [f₀, Pi.single_eq_of_ne hg1.symm] at this⟩⟩
  obtain ⟨⟨f, hfW⟩, hf0, hfix⟩ := H W ρW
  -- an invariant function is constant, and its coset sums are `q` times the constant
  have hconst (x : Γ) : f x = f 1 := by
    have := congrArg Subtype.val (hfix x⁻¹)
    have h' := congrFun this 1
    simpa [ρW, leftRegular] using h'
  have hsum := hfW 1
  simp only [one_mul, hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hq0 : (q : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k p]
    exact fun h ↦ hqp ((Nat.prime_dvd_prime_iff_eq hp.out hq).1 h).symm
  have hf1 : f 1 = 0 := (mul_eq_zero.1 hsum).resolve_left hq0
  exact hf0 (Subtype.ext (funext fun x ↦ by
    change f x = 0
    rw [hconst, hf1]))

/-- **XVII 4.4.1**, for representations: over a field of characteristic `p`, every nonzero
finite-dimensional representation of the finite group `Γ` has a nonzero invariant vector if and
only if `Γ` is a `p`-group. -/
theorem forall_exists_fixed_iff_isPGroup :
    (∀ (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Nontrivial V]
      (ρ : Representation k Γ V), ∃ v : V, v ≠ 0 ∧ ∀ g, ρ g v = v) ↔ IsPGroup p Γ :=
  ⟨isPGroup_of_forall_exists_fixed, fun h _ _ _ _ _ ρ ↦ exists_fixed_ne_zero_of_isPGroup h ρ⟩

omit [Finite Γ] in
/-- SGA's condition in 4.4.1: `Γ` has no element of prime order `q ≠ p` (over an algebraically
closed field, `μ_q ≅ ℤ/q` for `q ≠ p`, so this says that the constant group `Γ_k` contains no
`μ_q`). For a finite group this is being a `p`-group (Cauchy). -/
theorem isPGroup_iff_forall_orderOf_ne [Finite Γ] :
    IsPGroup p Γ ↔ ∀ q : ℕ, q.Prime → q ≠ p → ∀ g : Γ, orderOf g ≠ q := by
  refine ⟨fun h q hq hqp g hg ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨n, hn⟩ := (IsPGroup.iff_orderOf.1 h) g
    rw [hg] at hn
    exact hqp ((Nat.Prime.pow_eq_iff hq).1 hn.symm).1.symm
  · have := Fintype.ofFinite Γ
    rw [IsPGroup.iff_card]
    refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun {q} hq hqd ↦ ?_⟩
    by_contra hqp
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' q hqd
    exact h q hq hqp g hg

section Functions

variable [Fintype Γ] [DecidableEq Γ]

omit hp [CharP k p] [Finite Γ] in
/-- A subspace `W` with `Δ(W) ⊆ W ⊗ C` is stable under right translations. -/
lemma mem_of_functionsComul_mem {W : Submodule k (Γ → k)}
    (hW : ∀ w ∈ W, functionsComul k Γ w ∈ tensorSub W (Γ → k)) {f : Γ → k} (hf : f ∈ W)
    (y : Γ) : (fun x ↦ f (x * y)) ∈ W := by
  have h := rid_lTensor_mem (hW f hf) (LinearMap.proj y)
  rw [functionsComul_eq_sum] at h
  convert h using 1
  simp [map_sum, Pi.single_apply]

/-- **XVII 4.4.1** for the algebra of functions of the constant group `Γ_k`: it is counipotent
(`Γ_k` is unipotent, 3.5) if and only if `Γ` is a `p`-group. -/
theorem isCounipotent_functions_iff :
    @IsCounipotent k (Γ → k) _ _ (functionsBialgebra k Γ) ↔ IsPGroup p Γ := by
  constructor
  · intro hcu
    have hcu' : ∀ W : Submodule k (Γ → k), W ≠ ⊥ →
        (∀ w ∈ W, functionsComul k Γ w ∈ tensorSub W (Γ → k)) → (1 : Γ → k) ∈ W := hcu
    rw [IsPGroup.iff_card]
    refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun {q} hq hqd ↦ ?_⟩
    by_contra hqp
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' q hqd
    have hgq : g ^ q = 1 := hg ▸ pow_orderOf_eq_one g
    let W : Submodule k (Γ → k) :=
      { carrier := {f | ∀ x, ∑ j ∈ Finset.range q, f (g ^ j * x) = 0}
        add_mem' := fun {f f'} hf hf' x ↦ by simp [Finset.sum_add_distrib, hf x, hf' x]
        zero_mem' := fun x ↦ by simp
        smul_mem' := fun c f hf x ↦ by simp [← Finset.mul_sum, hf x] }
    have hstab : ∀ w ∈ W, functionsComul k Γ w ∈ tensorSub W (Γ → k) := fun w hw ↦ by
      rw [functionsComul_eq_sum]
      exact Submodule.sum_mem _ fun y _ ↦ tmul_mem_tensorSub
        (show (fun x ↦ w (x * y)) ∈ W from fun x ↦ by simpa [mul_assoc] using hw (x * y)) _
    have hrot (φ : ℕ → k) (h : φ q = φ 0) :
        ∑ j ∈ Finset.range q, φ (j + 1) = ∑ j ∈ Finset.range q, φ j := by
      have h1 := Finset.sum_range_succ' φ q
      have h2 := Finset.sum_range_succ φ q
      rw [h] at h2
      exact add_right_cancel (h1.symm.trans h2)
    have hg1 : g⁻¹ ≠ 1 := by
      rw [Ne, inv_eq_one]
      rintro rfl
      rw [orderOf_one] at hg
      exact hq.one_lt.ne' hg.symm
    let f₀ : Γ → k := Pi.single 1 1 - Pi.single g⁻¹ 1
    have hf₀ : f₀ ∈ W := fun x ↦ by
      have e (j : ℕ) : (Pi.single g⁻¹ 1 : Γ → k) (g ^ j * x) =
          (Pi.single 1 1 : Γ → k) (g ^ (j + 1) * x) := by
        have h : g ^ j * x = g⁻¹ ↔ g * (g ^ j * x) = 1 :=
          ⟨fun h ↦ by rw [h, mul_inv_cancel], fun h ↦ eq_inv_of_mul_eq_one_right h⟩
        simp only [Pi.single_apply, pow_succ', mul_assoc, h]
      simp only [f₀, Pi.sub_apply, Finset.sum_sub_distrib, e]
      rw [hrot (fun j ↦ (Pi.single 1 1 : Γ → k) (g ^ j * x)) (by simp [hgq]), sub_self]
    have hW0 : W ≠ ⊥ := fun h ↦ by
      have hf : f₀ ∈ (⊥ : Submodule k (Γ → k)) := h ▸ hf₀
      have := congrFun ((Submodule.mem_bot k).1 hf) 1
      simp [f₀, Pi.single_eq_of_ne hg1.symm] at this
    have h1 := hcu' W hW0 hstab 1
    simp only [Pi.one_apply, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h1
    rw [CharP.cast_eq_zero_iff k p] at h1
    exact hqp ((Nat.prime_dvd_prime_iff_eq hp.out hq).1 h1).symm
  · intro hΓ W hW hstab
    have hstab' : ∀ w ∈ W, functionsComul k Γ w ∈ tensorSub W (Γ → k) := hstab
    let ρ : Representation k Γ W :=
      { toFun := fun y ↦
          { toFun := fun f ↦ ⟨fun x ↦ f.1 (x * y), mem_of_functionsComul_mem hstab' f.2 y⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        map_one' := by ext f x; simp
        map_mul' := fun a b ↦ by ext f x; simp [mul_assoc] }
    have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hW
    obtain ⟨w, hw0, hwfix⟩ := exists_fixed_ne_zero_of_isPGroup hΓ ρ
    have hc (x : Γ) : w.1 x = w.1 1 := by
      have := congrArg (fun v : W ↦ v.1 1) (hwfix x)
      simpa [ρ] using this
    have hw1 : w.1 1 ≠ 0 := fun h ↦ hw0 (Subtype.ext (funext fun x ↦ by
      rw [hc x, h]
      rfl))
    have h1 : (1 : Γ → k) = (w.1 1)⁻¹ • w.1 := funext fun x ↦ by
      simp [hc x, inv_mul_cancel₀ hw1]
    rw [h1]
    exact W.smul_mem _ w.2

end Functions

end SGA.SGA3.ExposeXVII
