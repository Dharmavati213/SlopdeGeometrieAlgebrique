/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# SGA 3, Exposé VII_A, §§1–2 for affine schemes: deviations, the algebra `U(G)`, invariant differential operators

Let `u : A → B` be a homomorphism of commutative `R`-algebras, i.e. a morphism of affine schemes over `Spec R`.

* 1.1: `IsDeviation u n d`: the linear map `d : A → B` is a deviation of `u` of order `< n`. For `u = id` this is a differential operator.
* 1.3: `isDeviation_iff_vanish`: for an augmentation `ε : A → R`, a linear form is a deviation of order `< n` if and only if it vanishes on
  `I ^ n`, where `I` is the kernel of `ε`.
* 2.1: for the affine group `G = Spec A` of a bialgebra, `conv` is the product of linear forms, and `isDeviation_conv` says that `U(G)` is a
  filtered algebra.
* 2.4: `invariantEquiv`: the map `d ↦ (id ⊗ d) ∘ Δ` is a bijection of `U(G)` with the invariant differential operators, with inverse
  `D ↦ ε ∘ D`. It respects products (`toOperator_conv`), the units and the orders.

SGA counts orders `≤ n`; here `n + 1` stands for "order `≤ n`", and the only deviation of order `< 0` is zero.
-/

open TensorProduct

namespace SGA.SGA3.ExposeVIIA

variable {R A B : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

section Deviation

variable (u : A →ₐ[R] B)

/-- The map `x ↦ d(a x) - u(a) d(x)`. -/
def ad (d : A →ₗ[R] B) (a : A) : A →ₗ[R] B := d ∘ₗ LinearMap.mulLeft R a - u a • d

lemma ad_apply (d : A →ₗ[R] B) (a x : A) : ad u d a x = d (a * x) - u a * d x := rfl

/-- VII_A.1.1.1: the linear map `d : A → B` is a deviation of `u : A → B` of order `< n`. For `n = 0` this means `d = 0`; and `d` has order `< n + 1`
if all maps `x ↦ d(a x) - u(a) d(x)` have order `< n`. -/
def IsDeviation : ℕ → (A →ₗ[R] B) → Prop
  | 0, d => d = 0
  | n + 1, d => ∀ a, IsDeviation n (ad u d a)

variable {u}

lemma isDeviation_zero (n : ℕ) : IsDeviation u n (0 : A →ₗ[R] B) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    intro a
    have h : ad u (0 : A →ₗ[R] B) a = 0 := LinearMap.ext fun x ↦ by simp [ad_apply]
    rwa [h]

lemma IsDeviation.add {n : ℕ} {d e : A →ₗ[R] B} (hd : IsDeviation u n d) (he : IsDeviation u n e) : IsDeviation u n (d + e) := by
  induction n generalizing d e with
  | zero =>
    have hd' : d = 0 := hd
    have he' : e = 0 := he
    rw [hd', he', add_zero]
    rfl
  | succ n ih =>
    intro a
    have h : ad u (d + e) a = ad u d a + ad u e a := LinearMap.ext fun x ↦ by
      simp only [ad_apply, LinearMap.add_apply]
      ring
    rw [h]
    exact ih (hd a) (he a)

lemma IsDeviation.smul {n : ℕ} {d : A →ₗ[R] B} (hd : IsDeviation u n d) (b : B) : IsDeviation u n (b • d) := by
  induction n generalizing d with
  | zero =>
    have hd' : d = 0 := hd
    rw [hd', smul_zero]
    rfl
  | succ n ih =>
    intro a
    have h : ad u (b • d) a = b • ad u d a := LinearMap.ext fun x ↦ by
      simp only [ad_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    rw [h]
    exact ih (hd a)

lemma IsDeviation.succ {n : ℕ} {d : A →ₗ[R] B} (hd : IsDeviation u n d) : IsDeviation u (n + 1) d := by
  induction n generalizing d with
  | zero =>
    have hd' : d = 0 := hd
    rw [hd']
    exact isDeviation_zero 1
  | succ n ih => exact fun a ↦ ih (hd a)

lemma IsDeviation.mono {m n : ℕ} (h : m ≤ n) {d : A →ₗ[R] B} (hd : IsDeviation u m d) : IsDeviation u n d := by
  induction h with
  | refl => exact hd
  | step _ ih => exact ih.succ

lemma IsDeviation.sum {ι : Type*} {n : ℕ} (s : Finset ι) {d : ι → A →ₗ[R] B} (hd : ∀ i ∈ s, IsDeviation u n (d i)) :
    IsDeviation u n (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isDeviation_zero n
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hd i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hd j (Finset.mem_insert_of_mem hj))

/-- The map `x ↦ d(a x)` has at most the order of `d`. -/
lemma IsDeviation.comp_mulLeft {n : ℕ} {d : A →ₗ[R] B} (hd : IsDeviation u n d) (a : A) :
    IsDeviation u n (d ∘ₗ LinearMap.mulLeft R a) := by
  have h : d ∘ₗ LinearMap.mulLeft R a = ad u d a + u a • d := (sub_add_cancel _ _).symm
  rw [h]
  refine IsDeviation.add ?_ (hd.smul _)
  cases n with
  | zero =>
    have hd' : d = 0 := hd
    rw [hd']
    have h : ad u (0 : A →ₗ[R] B) a = 0 := LinearMap.ext fun x ↦ by simp [ad_apply]
    exact h
  | succ n => exact (hd a).succ

/-- VII_A.1.2: the composite of a deviation of `u : A → B` with a homomorphism `v : B → C` is a deviation of `v u`, of at most the same order. -/
lemma IsDeviation.comp_left {C : Type*} [CommRing C] [Algebra R C] (v : B →ₐ[R] C) {n : ℕ} {d : A →ₗ[R] B} (hd : IsDeviation u n d) :
    IsDeviation (v.comp u) n (v.toLinearMap ∘ₗ d) := by
  induction n generalizing d with
  | zero =>
    have hd' : d = 0 := hd
    rw [hd', LinearMap.comp_zero]
    rfl
  | succ n ih =>
    intro a
    have h : ad (v.comp u) (v.toLinearMap ∘ₗ d) a = v.toLinearMap ∘ₗ ad u d a := LinearMap.ext fun x ↦ by
      change v (d (a * x)) - v (u a) * v (d x) = v (d (a * x) - u a * d x)
      rw [map_sub v, map_mul v]
    rw [h]
    exact ih (hd a)

end Deviation

section Augmentation

variable (ε : A →ₐ[R] R)

/-- VII_A.1.3 for the unit section: a linear form is a deviation of `ε` of order `< n` if and only if it vanishes on `I ^ n`, where `I` is the kernel
of `ε`. -/
theorem isDeviation_iff_vanish (n : ℕ) (d : A →ₗ[R] R) : IsDeviation ε n d ↔ ∀ x ∈ RingHom.ker ε ^ n, d x = 0 := by
  induction n generalizing d with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    exact ⟨fun h x _ ↦ congr($(show d = 0 from h) x), fun h ↦ LinearMap.ext fun x ↦ h x Submodule.mem_top⟩
  | succ n ih =>
    have key (a x : A) : ad ε d a x = d ((a - algebraMap R A (ε a)) * x) := by
      rw [ad_apply, sub_mul, map_sub, ← Algebra.smul_def, map_smul, smul_eq_mul]
    have hmem (a : A) : a - algebraMap R A (ε a) ∈ RingHom.ker ε := by
      rw [RingHom.mem_ker, map_sub, AlgHom.commutes, sub_eq_zero]
      rfl
    constructor
    · intro h x hx
      rw [pow_succ'] at hx
      induction hx using Submodule.mul_induction_on' with
      | mem_mul_mem a ha y hy =>
        have e := (ih (ad ε d a)).mp (h a) y hy
        have ha' : ε a = 0 := ha
        rwa [key, ha', map_zero, sub_zero] at e
      | add x _ y _ hx hy => rw [map_add, hx, hy, add_zero]
    · intro h a
      rw [ih]
      intro x hx
      rw [key]
      exact h _ (by rw [pow_succ']; exact Ideal.mul_mem_mul (hmem a) hx)

end Augmentation

section Group

variable {H : Type*} [CommRing H] [Bialgebra R H]

/-- The counit, as a homomorphism of algebras: the unit section of the affine group (or monoid) `G = Spec H`. -/
abbrev eps (R H : Type*) [CommRing R] [CommRing H] [Bialgebra R H] : H →ₐ[R] R := Bialgebra.counitAlgHom R H

/-- VII_A.2.1: the product of two linear forms, `d e = (d ⊗ e) ∘ Δ`. -/
noncomputable def conv (d e : H →ₗ[R] R) : H →ₗ[R] R :=
  LinearMap.mul' R R ∘ₗ TensorProduct.map d e ∘ₗ Coalgebra.comul

lemma conv_eq_sum (d e : H →ₗ[R] R) (a : H) {κ : Type*} (𝓡 : Coalgebra.Repr R a κ) : conv d e a = ∑ i ∈ 𝓡.index, d (𝓡.left i) * e (𝓡.right i) := by
  rw [conv, LinearMap.comp_apply, LinearMap.comp_apply, ← 𝓡.eq, map_sum, map_sum]
  rfl

/-- The formula for the commutator of a product: `[d e, a] = ∑ [d, a₁] e(a₂ ·) + d [e, a]`. -/
lemma ad_conv (d e : H →ₗ[R] R) (a : H) {κ : Type*} (𝓡 : Coalgebra.Repr R a κ) : ad (eps R H) (conv d e) a =
    (∑ i ∈ 𝓡.index, conv (ad (eps R H) d (𝓡.left i)) (e ∘ₗ LinearMap.mulLeft R (𝓡.right i))) + conv d (ad (eps R H) e a) := by
  refine LinearMap.ext fun x ↦ ?_
  let 𝓢 := Coalgebra.Repr.arbitrary R x
  have hax : conv d e (a * x) = ∑ i ∈ 𝓡.index, ∑ j ∈ 𝓢.index, d (𝓡.left i * 𝓢.left j) * e (𝓡.right i * 𝓢.right j) := by
    rw [conv, LinearMap.comp_apply, LinearMap.comp_apply, Bialgebra.comul_mul, ← 𝓡.eq, ← 𝓢.eq, Finset.sum_mul_sum]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, map_sum]
    rfl
  -- `∑ ε(a₁) e(a₂ y) = e(a y)`
  have hcounit (y : H) : ∑ i ∈ 𝓡.index, Coalgebra.counit (R := R) (𝓡.left i) * e (𝓡.right i * y) = e (a * y) := by
    have h := Coalgebra.sum_counit_smul 𝓡
    calc ∑ i ∈ 𝓡.index, Coalgebra.counit (R := R) (𝓡.left i) * e (𝓡.right i * y)
        = e ((∑ i ∈ 𝓡.index, Coalgebra.counit (R := R) (𝓡.left i) • 𝓡.right i) * y) := by
          rw [Finset.sum_mul, map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_mul_assoc, map_smul, smul_eq_mul]
      _ = e (a * y) := by rw [h]
  rw [ad_apply, hax, LinearMap.add_apply, LinearMap.sum_apply, conv_eq_sum d e x 𝓢, conv_eq_sum d _ x 𝓢]
  simp only [conv_eq_sum _ _ x 𝓢, ad_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
  have e₁ : ∑ j ∈ 𝓢.index, d (𝓢.left j) * (e (a * 𝓢.right j) - eps R H a * e (𝓢.right j)) =
      (∑ i ∈ 𝓡.index, ∑ j ∈ 𝓢.index, eps R H (𝓡.left i) * d (𝓢.left j) * e (𝓡.right i * 𝓢.right j)) -
        eps R H a * ∑ j ∈ 𝓢.index, d (𝓢.left j) * e (𝓢.right j) := by
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hcounit (𝓢.right j), mul_sub, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by
        change _ = Coalgebra.counit (R := R) (𝓡.left i) * _ * _
        ring
    · ring
  rw [e₁, ← add_sub_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

lemma conv_zero_left (e : H →ₗ[R] R) : conv 0 e = 0 := by rw [conv, TensorProduct.map_zero_left, LinearMap.zero_comp, LinearMap.comp_zero]

lemma conv_zero_right (d : H →ₗ[R] R) : conv d 0 = 0 := by rw [conv, TensorProduct.map_zero_right, LinearMap.zero_comp, LinearMap.comp_zero]

/-- VII_A.2.1: the product of deviations of the origin of orders `< m` and `< n` has order `< k`, if `m + n ≤ k + 1`. In SGA: orders `≤ m` and `≤ n`
give order `≤ m + n`. -/
theorem isDeviation_conv {k m n : ℕ} (hk : m + n ≤ k + 1) {d e : H →ₗ[R] R} (hd : IsDeviation (eps R H) m d)
    (he : IsDeviation (eps R H) n e) : IsDeviation (eps R H) k (conv d e) := by
  induction k generalizing m n d e with
  | zero =>
    cases m with
    | zero =>
      have hd' : d = 0 := hd
      rw [hd', conv_zero_left]
      rfl
    | succ m =>
      obtain rfl : n = 0 := by omega
      have he' : e = 0 := he
      rw [he', conv_zero_right]
      rfl
  | succ k ih =>
    cases m with
    | zero =>
      have hd' : d = 0 := hd
      rw [hd', conv_zero_left]
      exact isDeviation_zero _
    | succ m =>
      cases n with
      | zero =>
        have he' : e = 0 := he
        rw [he', conv_zero_right]
        exact isDeviation_zero _
      | succ n =>
        intro a
        rw [ad_conv d e a (Coalgebra.Repr.arbitrary R a)]
        refine IsDeviation.add (IsDeviation.sum _ fun i _ ↦ ?_) ?_
        · exact ih (m := m) (n := n + 1) (by omega) (hd _) (he.comp_mulLeft _)
        · exact ih (m := m + 1) (n := n) (by omega) hd (he a)

/-- VII_A.2.1: the algebra `U(G)`, as a submodule of the linear forms: the deviations of the origin. -/
def distributions (R H : Type*) [CommRing R] [CommRing H] [Bialgebra R H] : Submodule R (H →ₗ[R] R) where
  carrier := {d | ∃ n, IsDeviation (eps R H) n d}
  zero_mem' := ⟨0, rfl⟩
  add_mem' := by
    rintro d e ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨max m n, (hm.mono (le_max_left m n)).add (hn.mono (le_max_right m n))⟩
  smul_mem' := by
    rintro r d ⟨n, hn⟩
    exact ⟨n, hn.smul r⟩

/-- VII_A.2.1: `U(G)` is closed under products. -/
theorem conv_mem_distributions {d e : H →ₗ[R] R} (hd : d ∈ distributions R H) (he : e ∈ distributions R H) :
    conv d e ∈ distributions R H := by
  obtain ⟨m, hm⟩ := hd
  obtain ⟨n, hn⟩ := he
  exact ⟨m + n, isDeviation_conv (by omega) hm hn⟩

/-- VII_A.2.1: the unit of `U(G)`, the counit, has order `< 1`. -/
theorem counit_mem_distributions : (Coalgebra.counit : H →ₗ[R] R) ∈ distributions R H :=
  ⟨1, fun a ↦ LinearMap.ext fun x ↦ by
    change Coalgebra.counit (R := R) (a * x) - Coalgebra.counit (R := R) a * Coalgebra.counit (R := R) x = 0
    rw [Bialgebra.counit_mul, sub_self]⟩

/-- VII_A.2.4: the operator `(id ⊗ d) ∘ Δ` defined by a linear form. -/
noncomputable def toOperator (d : H →ₗ[R] R) : H →ₗ[R] H :=
  (TensorProduct.rid R H).toLinearMap ∘ₗ d.lTensor H ∘ₗ Coalgebra.comul

lemma toOperator_eq_sum (d : H →ₗ[R] R) (a : H) {κ : Type*} (𝓡 : Coalgebra.Repr R a κ) :
    toOperator d a = ∑ i ∈ 𝓡.index, d (𝓡.right i) • 𝓡.left i := by
  rw [toOperator, LinearMap.comp_apply, LinearMap.comp_apply, ← 𝓡.eq, map_sum, map_sum]
  rfl

/-- The unit of `U(G)` gives the identity. -/
lemma toOperator_counit : toOperator (Coalgebra.counit : H →ₗ[R] R) = LinearMap.id := by
  refine LinearMap.ext fun a ↦ ?_
  rw [toOperator, LinearMap.comp_apply, LinearMap.comp_apply]
  rw [Coalgebra.lTensor_counit_comul]
  exact (TensorProduct.rid_tmul a (1 : R)).trans (one_smul R a)

/-- `ε ∘ ((id ⊗ d) ∘ Δ) = d`. -/
lemma counit_toOperator (d : H →ₗ[R] R) : Coalgebra.counit ∘ₗ toOperator d = d := by
  refine LinearMap.ext fun a ↦ ?_
  let 𝓡 := Coalgebra.Repr.arbitrary R a
  rw [LinearMap.comp_apply, toOperator_eq_sum d a 𝓡, map_sum]
  conv_rhs => rw [← Coalgebra.sum_counit_smul 𝓡, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

/-- A linear operator `D` on `H` is invariant if `Δ ∘ D = (id ⊗ D) ∘ Δ`, i.e. if it commutes with the left translations. -/
def IsInvariant (D : H →ₗ[R] H) : Prop := Coalgebra.comul ∘ₗ D = D.lTensor H ∘ₗ Coalgebra.comul

/-- VII_A.2.4: the operator `(id ⊗ d) ∘ Δ` is invariant. -/
lemma isInvariant_toOperator (d : H →ₗ[R] R) : IsInvariant (toOperator d) := by
  refine LinearMap.ext fun a ↦ ?_
  have h := Coalgebra.coassoc_apply (R := R) a
  -- apply `id ⊗ id ⊗ d` to the coassociativity
  let Φ : H ⊗[R] (H ⊗[R] H) →ₗ[R] H ⊗[R] H := ((TensorProduct.rid R H).toLinearMap ∘ₗ d.lTensor H).lTensor H
  have e₁ (t : H ⊗[R] H) : Φ ((TensorProduct.assoc R H H H) ((Coalgebra.comul (R := R)).rTensor H t)) =
      Coalgebra.comul (R := R) ((TensorProduct.rid R H) (d.lTensor H t)) := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul]
      generalize Coalgebra.comul (R := R) x = z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z z' hz hz' => rw [TensorProduct.add_tmul, map_add, map_add, hz, hz', smul_add]
      | tmul z z' =>
        change z ⊗ₜ[R] (d y • z') = d y • z ⊗ₜ[R] z'
        rw [TensorProduct.tmul_smul]
  have e₂ (t : H ⊗[R] H) : Φ ((Coalgebra.comul (R := R)).lTensor H t) = (toOperator d).lTensor H t := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => rfl
  change Coalgebra.comul (R := R) ((TensorProduct.rid R H) (d.lTensor H (Coalgebra.comul (R := R) a))) =
    (toOperator d).lTensor H (Coalgebra.comul (R := R) a)
  rw [← e₁, h, e₂]

/-- VII_A.2.4: an invariant operator `D` is `(id ⊗ ε D) ∘ Δ`. -/
lemma toOperator_counit_comp {D : H →ₗ[R] H} (hD : IsInvariant D) : toOperator (Coalgebra.counit ∘ₗ D) = D := by
  refine LinearMap.ext fun a ↦ ?_
  have h := congr((Coalgebra.counit (R := R) (A := H)).lTensor H ($hD a))
  rw [LinearMap.comp_apply, Coalgebra.lTensor_counit_comul, LinearMap.comp_apply, ← LinearMap.lTensor_comp_apply] at h
  rw [toOperator, LinearMap.comp_apply, LinearMap.comp_apply, ← h]
  exact (TensorProduct.rid_tmul (D a) (1 : R)).trans (one_smul R _)

/-- VII_A.2.4: the operators multiply as the linear forms, `T_{d e} = T_d T_e`. -/
theorem toOperator_conv (d e : H →ₗ[R] R) : toOperator (conv d e) = toOperator d ∘ₗ toOperator e := by
  have hinv : IsInvariant (toOperator d ∘ₗ toOperator e) := by
    have hd : Coalgebra.comul ∘ₗ toOperator d = (toOperator d).lTensor H ∘ₗ Coalgebra.comul := isInvariant_toOperator d
    have he : Coalgebra.comul ∘ₗ toOperator e = (toOperator e).lTensor H ∘ₗ Coalgebra.comul := isInvariant_toOperator e
    change Coalgebra.comul ∘ₗ toOperator d ∘ₗ toOperator e = _
    rw [← LinearMap.comp_assoc, hd, LinearMap.comp_assoc, he, ← LinearMap.comp_assoc, LinearMap.lTensor_comp]
  rw [← toOperator_counit_comp hinv]
  congr 1
  rw [← LinearMap.comp_assoc, counit_toOperator]
  refine LinearMap.ext fun a ↦ ?_
  let 𝓡 := Coalgebra.Repr.arbitrary R a
  rw [conv_eq_sum d e a 𝓡, LinearMap.comp_apply, toOperator_eq_sum e a 𝓡, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

/-- The commutator of an invariant operator with a function: `[T_d, a] = ∑ a₁ T_{[d, a₂]}`. -/
lemma ad_toOperator (d : H →ₗ[R] R) (a : H) {κ : Type*} (𝓡 : Coalgebra.Repr R a κ) :
    ad (AlgHom.id R H) (toOperator d) a = ∑ i ∈ 𝓡.index, 𝓡.left i • toOperator (ad (eps R H) d (𝓡.right i)) := by
  refine LinearMap.ext fun x ↦ ?_
  let 𝓢 := Coalgebra.Repr.arbitrary R x
  have hax : toOperator d (a * x) = ∑ i ∈ 𝓡.index, ∑ j ∈ 𝓢.index, d (𝓡.right i * 𝓢.right j) • (𝓡.left i * 𝓢.left j) := by
    rw [toOperator, LinearMap.comp_apply, LinearMap.comp_apply, Bialgebra.comul_mul, ← 𝓡.eq, ← 𝓢.eq, Finset.sum_mul_sum]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, map_sum]
    rfl
  have hcounit : ∑ i ∈ 𝓡.index, Coalgebra.counit (R := R) (𝓡.right i) • 𝓡.left i = a := by
    have h := congrArg (TensorProduct.rid R H) (Coalgebra.lTensor_counit_comul (R := R) a)
    rw [← 𝓡.eq, map_sum, map_sum] at h
    refine Eq.trans ?_ (h.trans ((TensorProduct.rid_tmul a (1 : R)).trans (one_smul R a)))
    rfl
  rw [ad_apply, hax, LinearMap.sum_apply, AlgHom.id_apply]
  simp only [LinearMap.smul_apply, smul_eq_mul, toOperator_eq_sum _ x 𝓢, ad_apply]
  have e₁ : a * ∑ j ∈ 𝓢.index, d (𝓢.right j) • 𝓢.left j =
      ∑ i ∈ 𝓡.index, 𝓡.left i * ∑ j ∈ 𝓢.index, (eps R H (𝓡.right i) * d (𝓢.right j)) • 𝓢.left j := by
    conv_lhs => rw [← hcounit, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_mul_assoc, ← mul_smul_comm, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]; rfl
  rw [e₁, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [sub_smul, mul_sub, mul_smul_comm, mul_smul_comm]

/-- VII_A.2.4: the operator defined by a deviation of the origin of order `< n` is a differential operator of order `< n`. -/
theorem isDeviation_toOperator {n : ℕ} {d : H →ₗ[R] R} (hd : IsDeviation (eps R H) n d) :
    IsDeviation (AlgHom.id R H) n (toOperator d) := by
  induction n generalizing d with
  | zero =>
    have hd' : d = 0 := hd
    rw [hd', toOperator, LinearMap.lTensor_zero, LinearMap.zero_comp, LinearMap.comp_zero]
    rfl
  | succ n ih =>
    intro a
    rw [ad_toOperator d a (Coalgebra.Repr.arbitrary R a)]
    exact IsDeviation.sum _ fun i _ ↦ (ih (hd _)).smul _

/-- VII_A.2.4: if `D` is a differential operator of order `< n`, then `ε ∘ D` is a deviation of the origin of order `< n`. -/
theorem isDeviation_counit_comp {n : ℕ} {D : H →ₗ[R] H} (hD : IsDeviation (AlgHom.id R H) n D) :
    IsDeviation (eps R H) n (Coalgebra.counit ∘ₗ D) := hD.comp_left (eps R H)

/-- VII_A.2.4 (ii) for affine groups: the map `d ↦ (id ⊗ d) ∘ Δ` is a bijection of the deviations of the origin of order `< n` with the differential
operators of order `< n` which commute with the left translations. By `toOperator_conv` it respects products. (Assertion (i) is the same for the
other side, where the order of products is reversed.) -/
noncomputable def invariantEquiv (n : ℕ) : {d : H →ₗ[R] R // IsDeviation (eps R H) n d} ≃
    {D : H →ₗ[R] H // IsInvariant D ∧ IsDeviation (AlgHom.id R H) n D} where
  toFun d := ⟨toOperator d.1, isInvariant_toOperator d.1, isDeviation_toOperator d.2⟩
  invFun D := ⟨Coalgebra.counit ∘ₗ D.1, isDeviation_counit_comp D.2.2⟩
  left_inv d := Subtype.ext (counit_toOperator d.1)
  right_inv D := Subtype.ext (toOperator_counit_comp D.2.1)

/-- VII_A.2.1: the product of `U(G)` is associative, and the counit is its unit (from the composition of operators). -/
theorem conv_assoc (d e f : H →ₗ[R] R) : conv (conv d e) f = conv d (conv e f) := by
  rw [← counit_toOperator (conv (conv d e) f), ← counit_toOperator (conv d (conv e f)), toOperator_conv, toOperator_conv, toOperator_conv,
    toOperator_conv, LinearMap.comp_assoc]

theorem counit_conv (d : H →ₗ[R] R) : conv Coalgebra.counit d = d := by
  rw [← counit_toOperator (conv Coalgebra.counit d), toOperator_conv, toOperator_counit, LinearMap.id_comp, counit_toOperator]

theorem conv_counit (d : H →ₗ[R] R) : conv d Coalgebra.counit = d := by
  rw [← counit_toOperator (conv d Coalgebra.counit), toOperator_conv, toOperator_counit, LinearMap.comp_id, counit_toOperator]

end Group

end SGA.SGA3.ExposeVIIA
