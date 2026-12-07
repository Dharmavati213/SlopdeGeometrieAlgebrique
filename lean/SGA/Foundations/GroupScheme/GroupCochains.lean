/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.ULift
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Module.ULift
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Abel

/-!
# Inhomogeneous cochains of a group

Let a group `Γ` act on an abelian group `A` by group automorphisms. The differential of the
standard (Hochschild) complex is
`(d f)(g₀, …, gₙ) = g₀ • f(g₁, …, gₙ) + ∑ⱼ (-1)ʲ⁺¹ f(…, gⱼ gⱼ₊₁, …)`,
where the last term of the sum is `± f(g₀, …, gₙ₋₁)`.

* `GroupCochain.d`, `GroupCochain.d_d`: the differential, and `d ∘ d = 0`.
* `GroupCochain.sum_contractNth_cons`: the identity behind the homotopy of SGA 3 I 5.2.2.

Mathlib has this complex for representations over a commutative ring in the universe of the group
(`groupCohomology.inhomogeneousCochains`). Here nothing is assumed about universes, because the
complex is used for group functors.
-/

universe u v

namespace GroupCochain

variable {Γ : Type u} [Monoid Γ]

lemma contractNth_zero_cons {n : ℕ} (x : Γ) (g : Fin (n + 1) → Γ) :
    Fin.contractNth 0 (· * ·) (Fin.cons x g : Fin (n + 2) → Γ) =
      Fin.cons (x * g 0) (Fin.tail g) := by
  funext k
  refine Fin.cases ?_ (fun i ↦ ?_) k
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simp)]
    rfl
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp)]
    rfl

lemma contractNth_succ_cons {n : ℕ} (x : Γ) (g : Fin (n + 1) → Γ) (j : Fin (n + 1)) :
    Fin.contractNth j.succ (· * ·) (Fin.cons x g : Fin (n + 2) → Γ) =
      Fin.cons x (Fin.contractNth j (· * ·) g) := by
  funext k
  refine Fin.cases ?_ (fun i ↦ ?_) k
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp)]
    rfl
  · rw [Fin.cons_succ]
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · rw [Fin.contractNth_apply_of_lt _ _ _ _ h,
        Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using h)]
      rfl
    · rw [Fin.contractNth_apply_of_eq _ _ _ _ h,
        Fin.contractNth_apply_of_eq _ _ _ _ (by simpa using h)]
      rfl
    · rw [Fin.contractNth_apply_of_gt _ _ _ _ h,
        Fin.contractNth_apply_of_gt _ _ _ _ (by simpa using h)]
      rfl

/-- A homomorphism commutes with the contractions. -/
lemma map_contractNth {Γ' : Type v} [Monoid Γ'] (φ : Γ →* Γ') {n : ℕ} (j : Fin (n + 1))
    (g : Fin (n + 1) → Γ) :
    (fun i ↦ φ (Fin.contractNth j (· * ·) g i)) = Fin.contractNth j (· * ·) fun i ↦ φ (g i) := by
  funext k
  rcases lt_trichotomy (k : ℕ) j with h | h | h
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ h, Fin.contractNth_apply_of_lt _ _ _ _ h]
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ h, Fin.contractNth_apply_of_eq _ _ _ _ h, map_mul]
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ h, Fin.contractNth_apply_of_gt _ _ _ _ h]

variable {A : Type v} [AddCommGroup A]

/-- The part of the differential which does not involve the action. -/
def contractSum {n : ℕ} (f : (Fin n → Γ) → A) (g : Fin (n + 1) → Γ) : A :=
  ∑ j : Fin (n + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) • f (Fin.contractNth j (· * ·) g)

/-- The identity behind the homotopy of SGA 3 I 5.2.2. -/
lemma sum_contractNth_cons {n : ℕ} (f : (Fin (n + 1) → Γ) → A) (g : Fin (n + 1) → Γ) (x : Γ) :
    f (Fin.cons (x * g 0) (Fin.tail g)) +
      contractSum (fun h : Fin n → Γ ↦ f (Fin.cons x h)) g +
        contractSum f (Fin.cons x g : Fin (n + 2) → Γ) = 0 := by
  have h : contractSum f (Fin.cons x g : Fin (n + 2) → Γ) =
      -f (Fin.cons (x * g 0) (Fin.tail g)) -
        contractSum (fun h : Fin n → Γ ↦ f (Fin.cons x h)) g := by
    simp only [contractSum]
    rw [Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · rw [contractNth_zero_cons]
      simp
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [contractNth_succ_cons, Fin.val_succ, pow_succ _ ((j : ℕ) + 1)]
      simp
  rw [h]
  abel

variable [DistribMulAction Γ A]

/-- The differential of inhomogeneous cochains. -/
def d (n : ℕ) : ((Fin n → Γ) → A) →+ ((Fin (n + 1) → Γ) → A) where
  toFun f g := g 0 • f (Fin.tail g) + contractSum f g
  map_zero' := by
    funext g
    simp [contractSum]
  map_add' f f' := by
    funext g
    simp only [contractSum, Pi.add_apply, smul_add, Finset.sum_add_distrib]
    abel

lemma d_apply {n : ℕ} (f : (Fin n → Γ) → A) (g : Fin (n + 1) → Γ) :
    d n f g = g 0 • f (Fin.tail g) + contractSum f g := rfl

lemma d_zero_apply (f : (Fin 0 → Γ) → A) (g : Fin 1 → Γ) :
    d 0 f g = g 0 • f default - f default := by
  have h : ∀ t : Fin 0 → Γ, t = default := fun t ↦ Subsingleton.elim _ _
  rw [d_apply, contractSum, Fin.sum_univ_succ, h (Fin.tail g), h (Fin.contractNth _ _ _)]
  simp [sub_eq_add_neg]

end GroupCochain

/-- The coinduced module of an abelian group `A`: all maps `Γ → A`, where `g` acts by
`(g • φ)(h) = φ (h * g)`. -/
def CoinducedMaps (Γ : Type u) (A : Type v) : Type max u v := Γ → A

namespace CoinducedMaps

variable {Γ : Type u} [Monoid Γ] {A : Type v} [AddCommGroup A]

instance : AddCommGroup (CoinducedMaps Γ A) := inferInstanceAs (AddCommGroup (Γ → A))

instance : DistribMulAction Γ (CoinducedMaps Γ A) where
  smul g φ := fun h ↦ φ (h * g)
  one_smul φ := funext fun h ↦ congrArg φ (mul_one h)
  mul_smul g g' φ := funext fun h ↦ congrArg φ (mul_assoc h g g').symm
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

lemma smul_apply (g h : Γ) (φ : CoinducedMaps Γ A) : (g • φ) h = φ (h * g) := rfl

omit [Monoid Γ] in
lemma add_apply (φ ψ : CoinducedMaps Γ A) (h : Γ) : (φ + ψ) h = φ h + ψ h := rfl

/-- Evaluation at an element of the group. -/
def eval (h : Γ) : CoinducedMaps Γ A →+ A := Pi.evalAddMonoidHom (fun _ : Γ ↦ A) h

omit [Monoid Γ] in
lemma eval_apply (h : Γ) (φ : CoinducedMaps Γ A) : eval h φ = φ h := rfl

end CoinducedMaps

namespace GroupCochain

variable {Γ : Type u} [Monoid Γ] {A : Type v} [AddCommGroup A]

lemma map_contractSum {B : Type*} [AddCommGroup B] (φ : A →+ B) {n : ℕ} (f : (Fin n → Γ) → A)
    (g : Fin (n + 1) → Γ) : φ (contractSum f g) = contractSum (fun h ↦ φ (f h)) g := by
  simp only [contractSum, map_sum, map_zsmul]

/-- The contracting homotopy of the complex of cochains with values in a coinduced module. -/
def homotopy {n : ℕ} (f : (Fin (n + 1) → Γ) → CoinducedMaps Γ A) :
    (Fin n → Γ) → CoinducedMaps Γ A :=
  fun g x ↦ f (Fin.cons x g) 1

lemma d_homotopy {n : ℕ} (f : (Fin (n + 1) → Γ) → CoinducedMaps Γ A) :
    d n (homotopy f) + homotopy (d (n + 1) f) = f := by
  funext g
  refine funext fun x ↦ ?_
  have h₁ : (d n (homotopy f) g) x =
      f (Fin.cons (x * g 0) (Fin.tail g)) 1 +
        contractSum (fun h : Fin n → Γ ↦ f (Fin.cons x h) 1) g :=
    congrArg (f (Fin.cons (x * g 0) (Fin.tail g)) 1 + ·)
      (map_contractSum (CoinducedMaps.eval x) (homotopy f) g)
  have h₂ : (homotopy (d (n + 1) f) g) x =
      f g x + contractSum (fun h ↦ f h 1) (Fin.cons x g : Fin (n + 2) → Γ) := by
    refine (congrArg₂ (· + ·) ?_
      (map_contractSum (CoinducedMaps.eval (1 : Γ)) f (Fin.cons x g : Fin (n + 2) → Γ)))
    rw [CoinducedMaps.smul_apply, one_mul]
    rfl
  have h₃ := sum_contractNth_cons (fun h ↦ f h 1) g x
  change (d n (homotopy f) g) x + (homotopy (d (n + 1) f) g) x = f g x
  rw [h₁, h₂]
  rw [add_assoc] at h₃
  rw [add_left_comm, add_assoc, h₃, add_zero]

/-- `d` is compatible with the equivariant additive maps. -/
lemma d_map {B : Type*} [AddCommGroup B] [DistribMulAction Γ A] [DistribMulAction Γ B]
    (φ : A →+ B) (hφ : ∀ (g : Γ) (a : A), φ (g • a) = g • φ a) {n : ℕ} (f : (Fin n → Γ) → A)
    (g : Fin (n + 1) → Γ) : d n (fun h ↦ φ (f h)) g = φ (d n f g) := by
  rw [d_apply, d_apply, map_add, hφ, map_contractSum]

variable [DistribMulAction Γ A]

/-- The map from a module to the coinduced module: `a ↦ (g ↦ g • a)`. -/
def toCoinduced : A →+ CoinducedMaps Γ A where
  toFun a := fun g ↦ g • a
  map_zero' := funext fun g ↦ smul_zero g
  map_add' a b := funext fun g ↦ smul_add g a b

lemma toCoinduced_smul (g : Γ) (a : A) :
    toCoinduced (g • a) = g • toCoinduced (Γ := Γ) a :=
  funext fun h ↦ (mul_smul h g a).symm

private theorem d_d_aux : ∀ (n : ℕ) {A : Type max u v} [AddCommGroup A] [DistribMulAction Γ A]
    (f : (Fin n → Γ) → A), d (n + 1) (d n f) = 0
  | 0, A, _, _, f => by
    have hc : ∀ t : Fin 0 → Γ, t = default := fun t ↦ Subsingleton.elim _ _
    funext g
    rw [d_apply, d_zero_apply, contractSum, Fin.sum_univ_two, d_zero_apply, d_zero_apply,
      Fin.contractNth_apply_of_eq _ _ _ _ rfl, Fin.contractNth_apply_of_lt _ _ _ _ (by simp)]
    simp [Fin.tail, smul_sub, mul_smul]
  | n + 1, A, _, _, f => by
    -- reduce to a coinduced module, and use the homotopy there
    let F : (Fin (n + 1) → Γ) → CoinducedMaps Γ A := fun h ↦ toCoinduced (f h)
    have hF : homotopy (d (n + 2) (d (n + 1) F)) = 0 := by
      have h₁ := d_homotopy (d (n + 1) F)
      have h₂ := congrArg (d (n + 1)) (d_homotopy F)
      rw [map_add, d_d_aux n (homotopy F), zero_add] at h₂
      rw [h₂] at h₁
      exact add_eq_left.mp h₁
    funext g
    have hd : ∀ g, d (n + 1) F g = toCoinduced (d (n + 1) f g) := d_map _ toCoinduced_smul f
    have hd' : d (n + 2) (d (n + 1) F) g = toCoinduced (d (n + 2) (d (n + 1) f) g) := by
      rw [funext hd]
      exact d_map _ toCoinduced_smul _ g
    have h : d (n + 2) (d (n + 1) F) (Fin.cons (g 0) (Fin.tail g)) 1 = (0 : A) :=
      congrFun (congrFun hF (Fin.tail g)) (g 0)
    rw [Fin.cons_self_tail, hd'] at h
    exact (one_smul Γ _).symm.trans h

/-- `d ∘ d = 0`. -/
theorem d_d (n : ℕ) (f : (Fin n → Γ) → A) : d (n + 1) (d n f) = 0 := by
  let F : (Fin n → Γ) → ULift.{u} A := fun h ↦ AddEquiv.ulift.symm (f h)
  have hs (g : Γ) (a : A) :
      (AddEquiv.ulift.{v, u} (α := A)).symm.toAddMonoidHom (g • a) =
        g • (AddEquiv.ulift.{v, u} (α := A)).symm.toAddMonoidHom a := rfl
  have h₁ : d n F = fun g ↦ (AddEquiv.ulift.{v, u} (α := A)).symm.toAddMonoidHom (d n f g) :=
    funext (d_map _ hs f)
  have h₂ : d (n + 1) (d n F) =
      fun g ↦ (AddEquiv.ulift.{v, u} (α := A)).symm.toAddMonoidHom (d (n + 1) (d n f) g) := by
    rw [h₁]
    exact funext (d_map _ hs (d n f))
  funext g
  have h := congrFun (d_d_aux n F) g
  rw [h₂] at h
  exact (AddEquiv.ulift.{v, u} (α := A)).symm.injective h

/-- `d` is compatible with restriction along a homomorphism `φ : Γ → Γ'`: if the cochains `f` and
`f'` correspond to each other under `φ` and an equivariant map `ψ : A → B`, so do `d f` and
`d f'`. -/
lemma map_d_apply {Γ' : Type*} [Monoid Γ'] {B : Type*} [AddCommGroup B] [DistribMulAction Γ' B]
    (φ : Γ →* Γ') (ψ : A →+ B) (hψ : ∀ (g : Γ) (a : A), ψ (g • a) = φ g • ψ a) {n : ℕ}
    {f : (Fin n → Γ) → A} {f' : (Fin n → Γ') → B} (hf : ∀ g, ψ (f g) = f' fun i ↦ φ (g i))
    (g : Fin (n + 1) → Γ) : ψ (d n f g) = d n f' fun i ↦ φ (g i) := by
  rw [d_apply, d_apply, map_add, hψ, hf, map_contractSum]
  congr 1
  simp only [contractSum, hf, map_contractNth]

end GroupCochain
