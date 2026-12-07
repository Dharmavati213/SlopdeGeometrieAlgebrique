/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.ProperSpace
import SGA.Foundations.CommAlg.RootsOfUnityStrictlyHenselian

/-!
# The limit of the roots of unity is the product of the `ℤ_ℓ(1)`

Let `R` be a ring. `PrimeToResidueTateModule R` is the limit of the groups `μ_n(R)`, over the `n` invertible in `R`.

* `RootsOfUnityTateModule R ℓ`: the limit `ℤ_ℓ(1)` of the groups `μ_{ℓ^k}(R)`.
* `PrimeToResidueTateModule.splitting`: the canonical isomorphism from `lim μ_n(R)` to the product of the `ℤ_ℓ(1)`, over the
  primes `ℓ` invertible in `R`.
* `RootsOfUnityTateModule.nonempty_padicInt_equiv`: for `R` strictly henselian and `ℓ` invertible in `R`, `ℤ_ℓ(1)` is
  isomorphic to `ℤ_ℓ`.
* `PrimeToResidueTateModule.nonempty_padicInt_equiv`: for `R` strictly henselian, `lim μ_n(R)` is isomorphic to the product of
  the `ℤ_ℓ`.
-/

open IsLocalRing

section Arithmetic

/-- Let `x ^ n = 1`. If `x` to the power `n / q ^ v_q(n)` is `1` for every prime `q ∣ n`, then `x = 1`. -/
lemma eq_one_of_forall_pow_ordCompl {G : Type*} [Group G] {x : G} {n : ℕ} (hn : n ≠ 0) (hx : x ^ n = 1)
    (h : ∀ q : ℕ, q.Prime → q ∣ n → x ^ (n / q ^ n.factorization q) = 1) : x = 1 := by
  rw [← orderOf_eq_one_iff, Nat.eq_one_iff_not_exists_prime_dvd]
  intro q hq hqx
  have h₁ : q ∣ n := hqx.trans (orderOf_dvd_of_pow_eq_one hx)
  exact Nat.not_dvd_ordCompl hq hn (hqx.trans (orderOf_dvd_of_pow_eq_one (h q hq h₁)))

/-- Two elements of a commutative group with `x ^ n = y ^ n = 1` are equal if their powers `n / q ^ v_q(n)` are. -/
lemma eq_of_forall_pow_ordCompl {G : Type*} [CommGroup G] {x y : G} {n : ℕ} (hn : n ≠ 0) (hx : x ^ n = 1) (hy : y ^ n = 1)
    (h : ∀ q : ℕ, q.Prime → q ∣ n → x ^ (n / q ^ n.factorization q) = y ^ (n / q ^ n.factorization q)) : x = y := by
  rw [← div_eq_one]
  refine eq_one_of_forall_pow_ordCompl hn (by rw [div_pow, hx, hy, div_one]) fun q hq hqn ↦ ?_
  rw [div_pow, h q hq hqn, div_self']

lemma div_mul_ordCompl {n m q : ℕ} (hm : m ≠ 0) (hq : q.Prime) (h : n ∣ m) :
    m / n * (n / q ^ n.factorization q) = q ^ (m.factorization q - n.factorization q) * (m / q ^ m.factorization q) := by
  have hn : n ≠ 0 := fun hn ↦ hm (Nat.eq_zero_of_zero_dvd (hn ▸ h))
  have hle : n.factorization q ≤ m.factorization q := (Nat.factorization_le_iff_dvd hn hm).2 h q
  refine Nat.eq_of_mul_eq_mul_right (pow_pos hq.pos (n.factorization q)) ?_
  rw [mul_assoc, Nat.div_mul_cancel (Nat.ordProj_dvd n q), Nat.div_mul_cancel h, mul_right_comm, ← pow_add,
    Nat.sub_add_cancel hle, Nat.mul_div_cancel' (Nat.ordProj_dvd m q)]

/-- An inverse of `n / q ^ v_q(n)` modulo `q ^ v_q(n)`. -/
lemma exists_ordCompl_mul_modEq {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime) (hqn : q ∣ n) :
    ∃ c, n / q ^ n.factorization q * c ≡ 1 [MOD q ^ n.factorization q] := by
  have hv : 1 < q ^ n.factorization q := Nat.one_lt_pow (hq.factorization_pos_of_dvd hn hqn).ne' hq.one_lt
  obtain ⟨c, hc⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    (Nat.Coprime.pow_right (n.factorization q) (Nat.coprime_ordCompl hq hn).symm) hv
  exact ⟨c, by rw [Nat.ModEq, hc.2, Nat.mod_eq_of_lt hv]⟩

end Arithmetic

/-- The limit `ℤ_ℓ(1)` of the groups `μ_{ℓ^k}(R)`, for the maps `ζ ↦ ζ ^ ℓ`. -/
def RootsOfUnityTateModule (R : Type*) [CommRing R] (ℓ : ℕ) : Subgroup ((k : ℕ) → rootsOfUnity (ℓ ^ k) R) where
  carrier := {z | ∀ k, (z (k + 1) : Rˣ) ^ ℓ = (z k : Rˣ)}
  one_mem' k := by simp
  mul_mem' {z w} hz hw k := by simp only [Pi.mul_apply, Subgroup.coe_mul, mul_pow, hz k, hw k]
  inv_mem' {z} hz k := by simp only [Pi.inv_apply, InvMemClass.coe_inv, inv_pow, hz k]

namespace RootsOfUnityTateModule

variable {R : Type*} [CommRing R] {ℓ : ℕ}

lemma ext' {z w : RootsOfUnityTateModule R ℓ} (h : ∀ k, (z.1 k : Rˣ) = w.1 k) : z = w :=
  Subtype.ext (funext fun k ↦ Subtype.ext (h k))

/-- The topology of a limit of discrete groups. -/
instance instTopologicalSpaceRootsOfUnityTateModule : TopologicalSpace (RootsOfUnityTateModule R ℓ) :=
  .induced (fun z k ↦ z.1 k) (Pi.topologicalSpace (t₂ := fun _ ↦ ⊥))

lemma continuous_iff {Z : Type*} [TopologicalSpace Z] {g : Z → RootsOfUnityTateModule R ℓ} :
    Continuous g ↔ ∀ k, IsLocallyConstant fun z ↦ (g z).1 k := by
  let _ (k : ℕ) : TopologicalSpace (rootsOfUnity (ℓ ^ k) R) := ⊥
  have (k : ℕ) : DiscreteTopology (rootsOfUnity (ℓ ^ k) R) := ⟨rfl⟩
  rw [continuous_induced_rng, continuous_pi_iff]
  exact forall_congr' fun k ↦ (IsLocallyConstant.iff_continuous _).symm

lemma isLocallyConstant_apply (k : ℕ) : IsLocallyConstant fun z : RootsOfUnityTateModule R ℓ ↦ z.1 k :=
  continuous_iff.1 continuous_id k

instance instT2SpaceRootsOfUnityTateModule : T2Space (RootsOfUnityTateModule R ℓ) := by
  let _ (k : ℕ) : TopologicalSpace (rootsOfUnity (ℓ ^ k) R) := ⊥
  have (k : ℕ) : DiscreteTopology (rootsOfUnity (ℓ ^ k) R) := ⟨rfl⟩
  exact (Topology.IsEmbedding.mk ⟨rfl⟩ fun _ _ h ↦ Subtype.ext h).t2Space

lemma pow_pow_eq (z : RootsOfUnityTateModule R ℓ) (k j : ℕ) : (z.1 (k + j) : Rˣ) ^ ℓ ^ j = z.1 k := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', pow_mul, ← Nat.add_assoc, z.2 (k + j), ih]

lemma pow_eq_one (z : RootsOfUnityTateModule R ℓ) (k : ℕ) : (z.1 k : Rˣ) ^ ℓ ^ k = 1 :=
  (mem_rootsOfUnity _ _).1 (z.1 k).2

end RootsOfUnityTateModule

namespace PrimeToResidueTateModule

variable {R : Type*} [CommRing R]

/-- The coordinates of an element of `lim μ_n(R)` at the powers of `ℓ`. -/
def toTateModule (ℓ : ℕ) (hℓ : IsUnit (ℓ : R)) : PrimeToResidueTateModule R →* RootsOfUnityTateModule R ℓ where
  toFun z := ⟨fun k ↦ z.1 ⟨ℓ ^ k, by rw [Nat.cast_pow]; exact hℓ.pow k⟩, fun k ↦ by
    by_cases h₀ : ℓ = 0
    · subst h₀
      have : Subsingleton R := by
        rw [Nat.cast_zero, isUnit_zero_iff] at hℓ
        exact subsingleton_of_zero_eq_one hℓ
      exact Subsingleton.elim _ _
    have h := z.2 ⟨ℓ ^ k, by rw [Nat.cast_pow]; exact hℓ.pow k⟩ ⟨ℓ ^ (k + 1), by rw [Nat.cast_pow]; exact hℓ.pow _⟩
      (pow_dvd_pow ℓ k.le_succ)
    have h₁ : ℓ ^ (k + 1) / ℓ ^ k = ℓ := by
      rw [pow_succ, Nat.mul_div_cancel_left _ (pow_pos (Nat.pos_of_ne_zero h₀) k)]
    exact (congrArg (fun i ↦ (z.1 ⟨ℓ ^ (k + 1), by rw [Nat.cast_pow]; exact hℓ.pow _⟩ : Rˣ) ^ i) h₁.symm).trans h⟩
  map_one' := rfl
  map_mul' _ _ := rfl

variable (R) in
/-- The primes invertible in `R`. -/
abbrev InvertiblePrime : Type := {ℓ : ℕ // ℓ.Prime ∧ IsUnit (ℓ : R)}

/-- The map from `lim μ_n(R)` to the product of the `ℤ_ℓ(1)`. -/
def toProd : PrimeToResidueTateModule R →* ((ℓ : InvertiblePrime R) → RootsOfUnityTateModule R ℓ.1) :=
  MonoidHom.pi fun ℓ ↦ toTateModule ℓ.1 ℓ.2.2

lemma toProd_apply (z : PrimeToResidueTateModule R) (ℓ : InvertiblePrime R) (k : ℕ) :
    (toProd z ℓ).1 k = z.1 ⟨ℓ.1 ^ k, by rw [Nat.cast_pow]; exact ℓ.2.2.pow k⟩ := rfl

lemma ne_zero_of_isUnit [Nontrivial R] {n : ℕ} (hn : IsUnit (n : R)) : n ≠ 0 := by
  rintro rfl
  rw [Nat.cast_zero, isUnit_zero_iff] at hn
  exact zero_ne_one hn

lemma isUnit_of_dvd {n q : ℕ} (hn : IsUnit (n : R)) (h : q ∣ n) : IsUnit (q : R) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast h) hn

lemma pow_eq_one (z : PrimeToResidueTateModule R) (n : {n : ℕ // IsUnit (n : R)}) : (z.1 n : Rˣ) ^ n.1 = 1 :=
  (mem_rootsOfUnity _ _).1 (z.1 n).2

/-- The power `n / q ^ v_q(n)` of the coordinate at `n` is the coordinate at `q ^ v_q(n)`. -/
lemma pow_ordCompl [Nontrivial R] (z : PrimeToResidueTateModule R) (n : {n : ℕ // IsUnit (n : R)}) {q : ℕ} (hq : q.Prime)
    (hqn : q ∣ n.1) : (z.1 n : Rˣ) ^ (n.1 / q ^ n.1.factorization q) =
      ((toProd z ⟨q, hq, isUnit_of_dvd n.2 hqn⟩).1 (n.1.factorization q) : Rˣ) :=
  z.2 ⟨q ^ n.1.factorization q, isUnit_of_dvd n.2 (Nat.ordProj_dvd n.1 q)⟩ n (Nat.ordProj_dvd n.1 q)

lemma toProd_injective [Nontrivial R] : Function.Injective (toProd (R := R)) := by
  intro z w h
  refine ext' fun n ↦ Subtype.ext ?_
  refine eq_of_forall_pow_ordCompl (ne_zero_of_isUnit n.2) (pow_eq_one z n) (pow_eq_one w n) fun q hq hqn ↦ ?_
  rw [pow_ordCompl z n hq hqn, pow_ordCompl w n hq hqn, h]

section Inverse

variable (y : (ℓ : InvertiblePrime R) → RootsOfUnityTateModule R ℓ.1)

open Classical in
/-- The coordinates of an element of the product of the `ℤ_ℓ(1)`. -/
noncomputable def coord (q k : ℕ) : Rˣ := if h : q.Prime ∧ IsUnit (q : R) then ((y ⟨q, h⟩).1 k : Rˣ) else 1

lemma coord_eq (ℓ : InvertiblePrime R) (k : ℕ) : coord y ℓ.1 k = ((y ℓ).1 k : Rˣ) := dite_eq_left ℓ.2

lemma coord_pow (q k : ℕ) : coord y q k ^ q ^ k = 1 := by
  unfold coord
  split_ifs with h
  · exact RootsOfUnityTateModule.pow_eq_one (y ⟨q, h⟩) k
  · exact one_pow _

open Classical in
/-- An inverse of `n / q ^ v_q(n)` modulo `q ^ v_q(n)`. -/
noncomputable def ordComplInv (n q : ℕ) : ℕ :=
  if h : n ≠ 0 ∧ q.Prime ∧ q ∣ n then (exists_ordCompl_mul_modEq h.1 h.2.1 h.2.2).choose else 0

lemma ordComplInv_spec {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime) (hqn : q ∣ n) :
    n / q ^ n.factorization q * ordComplInv n q ≡ 1 [MOD q ^ n.factorization q] := by
  unfold ordComplInv
  rw [dite_eq_left ⟨hn, hq, hqn⟩]
  exact (exists_ordCompl_mul_modEq hn hq hqn).choose_spec

/-- The element of `μ_n(R)` with the given components. -/
noncomputable def assemble (n : ℕ) : Rˣ :=
  ∏ q ∈ n.primeFactors, coord y q (n.factorization q) ^ ordComplInv n q

lemma assemble_pow (n : ℕ) : assemble y n ^ n = 1 := by
  rw [assemble, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun q _ ↦ ?_
  rw [← pow_mul, mul_comm, pow_mul]
  have h : coord y q (n.factorization q) ^ n = 1 := by
    obtain ⟨c, hc⟩ := Nat.ordProj_dvd n q
    have h₁ : coord y q (n.factorization q) ^ (q ^ n.factorization q * c) = 1 := by rw [pow_mul, coord_pow, one_pow]
    exact (congrArg (coord y q (n.factorization q) ^ ·) hc).trans h₁
  rw [h, one_pow]

lemma assemble_pow_ordCompl {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime) (hqn : q ∣ n) :
    assemble y n ^ (n / q ^ n.factorization q) = coord y q (n.factorization q) := by
  rw [assemble, ← Finset.prod_pow, Finset.prod_eq_single_of_mem q (Nat.mem_primeFactors.2 ⟨hq, hqn, hn⟩)]
  · rw [← pow_mul, mul_comm]
    have h := pow_eq_pow_of_modEq (ordComplInv_spec hn hq hqn) (coord_pow y q (n.factorization q))
    rw [pow_one] at h
    exact h
  · intro r hr hrq
    have hr' := Nat.prime_of_mem_primeFactors hr
    have hdvd : r ^ n.factorization r ∣ n / q ^ n.factorization q := by
      refine Nat.Coprime.dvd_of_dvd_mul_left (k := r ^ n.factorization r) (m := q ^ n.factorization q) ?_ ?_
      · exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hr' hq).2 hrq)
      · rw [Nat.mul_div_cancel' (Nat.ordProj_dvd n q)]
        exact Nat.ordProj_dvd n r
    obtain ⟨c, hc⟩ := hdvd
    rw [hc, ← pow_mul, mul_left_comm, pow_mul, coord_pow, one_pow]

lemma assemble_pow_div {n m : ℕ} (hm : m ≠ 0) (hmu : IsUnit (m : R)) (h : n ∣ m) :
    assemble y m ^ (m / n) = assemble y n := by
  have hn : n ≠ 0 := fun hn ↦ hm (Nat.eq_zero_of_zero_dvd (hn ▸ h))
  refine eq_of_forall_pow_ordCompl hn ?_ (assemble_pow y n) fun q hq hqn ↦ ?_
  · rw [← pow_mul, Nat.div_mul_cancel h, assemble_pow]
  · have hqm := hqn.trans h
    let ℓ : InvertiblePrime R := ⟨q, hq, isUnit_of_dvd hmu hqm⟩
    have hle : n.factorization q ≤ m.factorization q := (Nat.factorization_le_iff_dvd hn hm).2 h q
    rw [← pow_mul, div_mul_ordCompl hm hq h, mul_comm, pow_mul, assemble_pow_ordCompl y hm hq hqm,
      assemble_pow_ordCompl y hn hq hqn]
    have e₁ := coord_eq y ℓ (m.factorization q)
    have e₂ := coord_eq y ℓ (n.factorization q)
    change coord y q (m.factorization q) = _ at e₁
    change coord y q (n.factorization q) = _ at e₂
    rw [e₁, e₂]
    have h₃ := RootsOfUnityTateModule.pow_pow_eq (y ℓ) (n.factorization q) (m.factorization q - n.factorization q)
    rw [Nat.add_sub_cancel' hle] at h₃
    exact h₃

end Inverse

lemma toProd_surjective [Nontrivial R] : Function.Surjective (toProd (R := R)) := by
  intro y
  refine ⟨⟨fun n ↦ ⟨assemble y n.1, (mem_rootsOfUnity _ _).2 (assemble_pow y n.1)⟩, fun n m h ↦
    assemble_pow_div y (ne_zero_of_isUnit m.2) m.2 h⟩, funext fun ℓ ↦ RootsOfUnityTateModule.ext' fun k ↦ ?_⟩
  change assemble y (ℓ.1 ^ k) = _
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h₁ : assemble y (ℓ.1 ^ 0) = 1 := (pow_one _).symm.trans (assemble_pow y (ℓ.1 ^ 0))
    have h₂ : ((y ℓ).1 0 : Rˣ) = 1 := (pow_one _).symm.trans (RootsOfUnityTateModule.pow_eq_one (y ℓ) 0)
    rw [h₁, h₂]
  · have hne : ℓ.1 ^ k ≠ 0 := pow_ne_zero k ℓ.2.1.ne_zero
    have h := assemble_pow_ordCompl y hne ℓ.2.1 (dvd_pow_self ℓ.1 hk.ne')
    rw [ℓ.2.1.factorization_pow, Finsupp.single_eq_same, Nat.div_self (pow_pos ℓ.2.1.pos k), pow_one] at h
    rw [h]
    exact coord_eq y ℓ k

lemma continuous_toProd : Continuous (toProd (R := R)) := by
  refine continuous_pi fun ℓ ↦ RootsOfUnityTateModule.continuous_iff.2 fun k ↦ ?_
  exact continuous_iff.1 continuous_id _

/-- The canonical isomorphism from `lim μ_n(R)` to the product of the groups `ℤ_ℓ(1)`, over the primes `ℓ` invertible in
`R`. -/
noncomputable def splitting [Nontrivial R] :
    PrimeToResidueTateModule R ≃ₜ* ((ℓ : InvertiblePrime R) → RootsOfUnityTateModule R ℓ.1) :=
  let e : PrimeToResidueTateModule R ≃* ((ℓ : InvertiblePrime R) → RootsOfUnityTateModule R ℓ.1) :=
    MulEquiv.ofBijective toProd ⟨toProd_injective, toProd_surjective⟩
  { e with
    continuous_toFun := continuous_toProd
    continuous_invFun := by
      refine continuous_iff.2 fun n ↦ ?_
      -- the coordinate at `n` is a product of finitely many coordinates
      have h (y : (ℓ : InvertiblePrime R) → RootsOfUnityTateModule R ℓ.1) : ((e.symm y).1 n : Rˣ) = assemble y n.1 := by
        refine eq_of_forall_pow_ordCompl (ne_zero_of_isUnit n.2) (pow_eq_one _ n) (assemble_pow y n.1) fun q hq hqn ↦ ?_
        rw [pow_ordCompl _ n hq hqn, assemble_pow_ordCompl y (ne_zero_of_isUnit n.2) hq hqn]
        have h₁ : toProd (e.symm y) = y := e.apply_symm_apply y
        rw [h₁]
        exact (coord_eq y ⟨q, hq, isUnit_of_dvd n.2 hqn⟩ _).symm
      have h₁ : IsLocallyConstant fun y : (ℓ : InvertiblePrime R) → RootsOfUnityTateModule R ℓ.1 ↦ assemble y n.1 := by
        let _ : TopologicalSpace Rˣ := ⊥
        have : DiscreteTopology Rˣ := ⟨rfl⟩
        rw [IsLocallyConstant.iff_continuous]
        refine continuous_finsetProd _ fun q _ ↦ Continuous.pow ?_ _
        by_cases hq : q.Prime ∧ IsUnit (q : R)
        · have h₂ : (fun y : (ℓ : InvertiblePrime R) → RootsOfUnityTateModule R ℓ.1 ↦ coord y q (n.1.factorization q)) =
              fun y ↦ ((y ⟨q, hq⟩).1 (n.1.factorization q) : Rˣ) := funext fun y ↦ coord_eq y ⟨q, hq⟩ _
          rw [h₂, ← IsLocallyConstant.iff_continuous]
          exact ((RootsOfUnityTateModule.isLocallyConstant_apply (n.1.factorization q)).comp_continuous
            (continuous_apply (⟨q, hq⟩ : InvertiblePrime R))).comp Subtype.val
        · have h₂ : (fun y : (ℓ : InvertiblePrime R) → RootsOfUnityTateModule R ℓ.1 ↦ coord y q (n.1.factorization q)) =
              fun _ ↦ 1 := funext fun y ↦ dite_eq_right hq
          rw [h₂]
          exact continuous_const
      refine IsLocallyConstant.desc _ Subtype.val ?_ Subtype.val_injective
      have h₃ : (Subtype.val ∘ fun y ↦ (e.symm y).1 n) = fun y ↦ assemble y n.1 := funext h
      exact h₃.symm ▸ h₁ }

end PrimeToResidueTateModule

namespace RootsOfUnityTateModule

variable {R : Type*} [CommRing R] [IsStrictlyHenselian R] {ℓ : ℕ}

/-- A strictly henselian ring in which `n` is invertible contains a primitive `n`-th root of unity. -/
lemma exists_isPrimitiveRoot {n : ℕ} (hn : IsUnit (n : R)) : ∃ ζ : Rˣ, IsPrimitiveRoot ζ n := by
  have hn0 := IsStrictlyHenselian.natCast_ne_zero hn
  have : NeZero n := ⟨hn0⟩
  have : NeZero (n : ResidueField R) := ⟨by
    have := hn.map (residue R)
    rw [map_natCast] at this
    exact this.ne_zero⟩
  obtain ⟨η, hη⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (ResidueField R) n
  have hb := IsStrictlyHenselian.bijective_restrictRootsOfUnity hn (residue R)
  obtain ⟨ζ, hζ⟩ := hb.2 (rootsOfUnity.mkOfPowEq η hη.pow_eq_one)
  refine ⟨ζ, ?_⟩
  have h₁ : (ζ : Rˣ) ^ n = 1 := (mem_rootsOfUnity _ _).1 ζ.2
  have h₂ : residue R ((ζ : Rˣ) : R) = η := by
    have := congrArg (fun x : rootsOfUnity n (ResidueField R) ↦ ((x : (ResidueField R)ˣ) : ResidueField R)) hζ
    simpa using this
  refine IsPrimitiveRoot.mk_of_lt _ (Nat.pos_of_ne_zero hn0) h₁ fun l hl hln hζl ↦ ?_
  refine hη.pow_ne_one_of_pos_of_lt hl.ne' hln ?_
  rw [← h₂, ← map_pow, ← Units.val_pow_eq_pow_val, hζl, Units.val_one, map_one]

/-- A primitive `ℓ ^ k`-th root of unity is the `ℓ`-th power of a primitive `ℓ ^ (k + 1)`-th root of unity. -/
lemma exists_isPrimitiveRoot_pow_eq (hp : ℓ.Prime) (hℓ : IsUnit (ℓ : R)) {k : ℕ} {ζ : Rˣ} (hζ : IsPrimitiveRoot ζ (ℓ ^ k)) :
    ∃ η : Rˣ, IsPrimitiveRoot η (ℓ ^ (k + 1)) ∧ η ^ ℓ = ζ := by
  obtain ⟨η, hη⟩ := exists_isPrimitiveRoot (R := R) (n := ℓ ^ (k + 1)) (by rw [Nat.cast_pow]; exact hℓ.pow _)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h₁ : ζ = 1 := by
      have := hζ.pow_eq_one
      rwa [pow_zero, pow_one] at this
    have h₂ := hη.pow_eq_one
    rw [zero_add, pow_one] at h₂
    exact ⟨η, hη, by rw [h₂, h₁]⟩
  · have h₁ : IsPrimitiveRoot (η ^ ℓ) (ℓ ^ k) := hη.pow (pow_pos hp.pos _) (pow_succ ℓ k ▸ mul_comm _ _)
    have : NeZero (ℓ ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    -- the units of `R` of order dividing `ℓ ^ k` are the powers of a primitive root
    have hR : Nat.card (rootsOfUnity (ℓ ^ k) R) ≤ ℓ ^ k := by
      have hn : IsUnit ((ℓ ^ k : ℕ) : R) := by rw [Nat.cast_pow]; exact hℓ.pow _
      rw [Nat.card_congr (Equiv.ofBijective _ (IsStrictlyHenselian.bijective_restrictRootsOfUnity hn (residue R)))]
      exact card_rootsOfUnity (ResidueField R) (ℓ ^ k)
    have hfin : Finite (rootsOfUnity (ℓ ^ k) R) := by
      have hn : IsUnit ((ℓ ^ k : ℕ) : R) := by rw [Nat.cast_pow]; exact hℓ.pow _
      exact Finite.of_injective _ (IsStrictlyHenselian.bijective_restrictRootsOfUnity hn (residue R)).1
    obtain ⟨i, hi⟩ : ∃ i : Fin (ℓ ^ k), (η ^ ℓ) ^ (i : ℕ) = ζ := by
      let θ (i : Fin (ℓ ^ k)) : rootsOfUnity (ℓ ^ k) R := ⟨(η ^ ℓ) ^ (i : ℕ), (mem_rootsOfUnity _ _).2 (by
        rw [← pow_mul, mul_comm, pow_mul, h₁.pow_eq_one, one_pow])⟩
      have hθ : Function.Injective θ := fun i j hij ↦ Fin.ext (h₁.pow_inj i.2 j.2 (congrArg Subtype.val hij))
      have hθb : Function.Bijective θ := hθ.bijective_of_nat_card_le (by rw [Nat.card_fin]; exact hR)
      obtain ⟨i, hi⟩ := hθb.2 ⟨ζ, (mem_rootsOfUnity _ _).2 hζ.pow_eq_one⟩
      exact ⟨i, congrArg Subtype.val hi⟩
    have hcop : (i : ℕ).Coprime ℓ := by
      rw [← hi, h₁.pow_iff_coprime (pow_pos hp.pos k)] at hζ
      exact Nat.Coprime.coprime_dvd_right (dvd_pow_self ℓ hk.ne') hζ
    refine ⟨η ^ (i : ℕ), (hη.pow_iff_coprime (pow_pos hp.pos _) _).2 (Nat.Coprime.pow_right _ hcop), ?_⟩
    rw [← pow_mul, mul_comm, pow_mul, hi]

variable (R ℓ) in
/-- There is a compatible system of primitive roots of unity. -/
lemma exists_primitive (hp : ℓ.Prime) (hℓ : IsUnit (ℓ : R)) :
    ∃ ζ : RootsOfUnityTateModule R ℓ, ∀ k, IsPrimitiveRoot (ζ.1 k : Rˣ) (ℓ ^ k) := by
  choose η hη hηp using fun (k : ℕ) (ζ : {ζ : Rˣ // IsPrimitiveRoot ζ (ℓ ^ k)}) ↦
    exists_isPrimitiveRoot_pow_eq hp hℓ ζ.2
  let ζ (k : ℕ) : {ζ : Rˣ // IsPrimitiveRoot ζ (ℓ ^ k)} := Nat.rec ⟨1, by rw [pow_zero]; exact IsPrimitiveRoot.one⟩
    (fun k z ↦ ⟨η k z, hη k z⟩) k
  exact ⟨⟨fun k ↦ ⟨(ζ k).1, (mem_rootsOfUnity _ _).2 (ζ k).2.pow_eq_one⟩, fun k ↦ hηp k (ζ k)⟩, fun k ↦ (ζ k).2⟩

section Padic

variable [Fact ℓ.Prime]

/-- The reduction of `ℓ`-adic integers modulo `ℓ ^ k` is locally constant. -/
lemma isLocallyConstant_toZModPow (k : ℕ) : IsLocallyConstant (PadicInt.toZModPow (p := ℓ) k) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨Metric.closedBall x ((ℓ : ℝ) ^ (-(k : ℤ))), IsUltrametricDist.isOpen_closedBall x ?_, ?_, fun y hy ↦ ?_⟩
  · exact (zpow_pos (Nat.cast_pos.2 (Fact.out : ℓ.Prime).pos) _).ne'
  · exact Metric.mem_closedBall_self (zpow_pos (Nat.cast_pos.2 (Fact.out : ℓ.Prime).pos) _).le
  · rw [Metric.mem_closedBall, dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
      RingHom.mem_ker, map_sub, sub_eq_zero] at hy
    exact hy

/-- The map `ℤ_ℓ → ℤ_ℓ(1)` defined by a compatible system of roots of unity. -/
noncomputable def ofPadicInt (ζ : RootsOfUnityTateModule R ℓ) : Multiplicative ℤ_[ℓ] →* RootsOfUnityTateModule R ℓ where
  toFun a := ⟨fun k ↦ ζ.1 k ^ (PadicInt.toZModPow k a.toAdd).val, fun k ↦ by
    have : NeZero (ℓ ^ k) := ⟨pow_ne_zero k (Fact.out : ℓ.Prime).ne_zero⟩
    have : NeZero (ℓ ^ (k + 1)) := ⟨pow_ne_zero (k + 1) (Fact.out : ℓ.Prime).ne_zero⟩
    rw [Subgroup.coe_pow, Subgroup.coe_pow, ← pow_mul, mul_comm, pow_mul, ζ.2 k]
    refine pow_eq_pow_of_modEq ?_ (pow_eq_one ζ k)
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, ← PadicInt.cast_toZModPow k (k + 1) k.le_succ a.toAdd,
      ZMod.cast_eq_val]⟩
  map_one' := ext' fun k ↦ by
    change (ζ.1 k : Rˣ) ^ (PadicInt.toZModPow k (0 : ℤ_[ℓ])).val = 1
    rw [map_zero, ZMod.val_zero, pow_zero]
  map_mul' a b := ext' fun k ↦ by
    have : NeZero (ℓ ^ k) := ⟨pow_ne_zero k (Fact.out : ℓ.Prime).ne_zero⟩
    change (ζ.1 k : Rˣ) ^ (PadicInt.toZModPow k (a.toAdd + b.toAdd)).val =
      (ζ.1 k : Rˣ) ^ (PadicInt.toZModPow k a.toAdd).val * (ζ.1 k : Rˣ) ^ (PadicInt.toZModPow k b.toAdd).val
    rw [← pow_add]
    refine pow_eq_pow_of_modEq ?_ (pow_eq_one ζ k)
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      map_add]

omit [IsStrictlyHenselian R] in
lemma ofPadicInt_apply (ζ : RootsOfUnityTateModule R ℓ) (a : Multiplicative ℤ_[ℓ]) (k : ℕ) :
    ((ofPadicInt ζ a).1 k : Rˣ) = (ζ.1 k : Rˣ) ^ (PadicInt.toZModPow k a.toAdd).val := rfl

omit [IsStrictlyHenselian R] in
lemma continuous_ofPadicInt (ζ : RootsOfUnityTateModule R ℓ) : Continuous (ofPadicInt ζ) :=
  continuous_iff.2 fun k ↦ ((isLocallyConstant_toZModPow k).comp_continuous continuous_toAdd).comp
    fun c : ZMod (ℓ ^ k) ↦ ζ.1 k ^ c.val

lemma bijective_ofPadicInt {ζ : RootsOfUnityTateModule R ℓ} (hζ : ∀ k, IsPrimitiveRoot (ζ.1 k : Rˣ) (ℓ ^ k))
    (hℓ : IsUnit (ℓ : R)) : Function.Bijective (ofPadicInt ζ) := by
  have hne (k : ℕ) : NeZero (ℓ ^ k) := ⟨pow_ne_zero k (Fact.out : ℓ.Prime).ne_zero⟩
  have hinj {a b : Multiplicative ℤ_[ℓ]} {k : ℕ} (h : ((ofPadicInt ζ a).1 k : Rˣ) = (ofPadicInt ζ b).1 k) :
      PadicInt.toZModPow k a.toAdd = PadicInt.toZModPow k b.toAdd :=
    ZMod.val_injective _ ((hζ k).pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h)
  refine ⟨fun a b h ↦ ?_, fun z ↦ ?_⟩
  · refine Multiplicative.toAdd.injective (PadicInt.ext_of_toZModPow.1 fun k ↦ hinj ?_)
    rw [h]
  · -- the sets of `a` with the right component at `k`
    let C (k : ℕ) : Set (Multiplicative ℤ_[ℓ]) := {a | ((ofPadicInt ζ a).1 k : Rˣ) = z.1 k}
    have hcl (k : ℕ) : IsClosed (C k) := by
      have h₁ := (continuous_iff.1 (continuous_ofPadicInt ζ) k).comp Subtype.val
      exact h₁.isClosed_fiber (z.1 k : Rˣ)
    have hsub (k : ℕ) : C (k + 1) ⊆ C k := fun a (ha : _ = _) ↦ by
      change _ = _
      rw [← (ofPadicInt ζ a).2 k, ha, z.2 k]
    have hne' (k : ℕ) : (C k).Nonempty := by
      have hn : IsUnit ((ℓ ^ k : ℕ) : R) := by rw [Nat.cast_pow]; exact hℓ.pow _
      have hb := IsStrictlyHenselian.bijective_restrictRootsOfUnity hn (residue R)
      have hR : Nat.card (rootsOfUnity (ℓ ^ k) R) ≤ ℓ ^ k := by
        rw [Nat.card_congr (Equiv.ofBijective _ hb)]
        exact card_rootsOfUnity (ResidueField R) (ℓ ^ k)
      have hfin : Finite (rootsOfUnity (ℓ ^ k) R) := Finite.of_injective _ hb.1
      let θ (c : ZMod (ℓ ^ k)) : rootsOfUnity (ℓ ^ k) R := ζ.1 k ^ c.val
      have hθ : Function.Injective θ := fun c d hcd ↦ ZMod.val_injective _ ((hζ k).pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
        (by
          have h := congrArg (Subtype.val : rootsOfUnity (ℓ ^ k) R → Rˣ) hcd
          rwa [Subgroup.coe_pow, Subgroup.coe_pow] at h))
      have hθb : Function.Bijective θ := hθ.bijective_of_nat_card_le (by rw [Nat.card_zmod]; exact hR)
      obtain ⟨c, hc⟩ := hθb.2 (z.1 k)
      obtain ⟨a, ha⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow (p := ℓ) k) c
      refine ⟨Multiplicative.ofAdd a, ?_⟩
      change ((ζ.1 k ^ (PadicInt.toZModPow k a).val : rootsOfUnity (ℓ ^ k) R) : Rˣ) = z.1 k
      rw [ha, ← hc]
    have hcomp : IsCompact (C 0) := by
      have : CompactSpace (Multiplicative ℤ_[ℓ]) := inferInstanceAs (CompactSpace ℤ_[ℓ])
      exact (hcl 0).isCompact
    obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C hsub hne' hcomp hcl
    exact ⟨a, ext' fun k ↦ Set.mem_iInter.1 ha k⟩

variable (R ℓ) in
/-- Over a strictly henselian ring in which the prime `ℓ` is invertible, `ℤ_ℓ(1)` is isomorphic to `ℤ_ℓ`. -/
theorem nonempty_padicInt_equiv (hℓ : IsUnit (ℓ : R)) :
    Nonempty (RootsOfUnityTateModule R ℓ ≃ₜ* Multiplicative ℤ_[ℓ]) := by
  obtain ⟨ζ, hζ⟩ := exists_primitive R ℓ Fact.out hℓ
  let e : Multiplicative ℤ_[ℓ] ≃* RootsOfUnityTateModule R ℓ := MulEquiv.ofBijective _ (bijective_ofPadicInt hζ hℓ)
  have he : Continuous e := continuous_ofPadicInt ζ
  have : CompactSpace (Multiplicative ℤ_[ℓ]) := inferInstanceAs (CompactSpace ℤ_[ℓ])
  let E : Multiplicative ℤ_[ℓ] ≃ₜ* RootsOfUnityTateModule R ℓ :=
    { e with
      continuous_toFun := he
      continuous_invFun := (Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) he).continuous_symm }
  exact ⟨E.symm⟩

end Padic

end RootsOfUnityTateModule

namespace PrimeToResidueTateModule

variable (R : Type*) [CommRing R] [IsStrictlyHenselian R]

instance instFactPrimeInvertiblePrime (ℓ : InvertiblePrime R) : Fact ℓ.1.Prime := ⟨ℓ.2.1⟩

/-- Over a strictly henselian ring, `lim μ_n(R)` is isomorphic, not canonically, to the product of the `ℤ_ℓ` over the primes `ℓ`
invertible in `R`. -/
theorem nonempty_padicInt_equiv :
    Nonempty (PrimeToResidueTateModule R ≃ₜ* ((ℓ : InvertiblePrime R) → Multiplicative ℤ_[ℓ.1])) := by
  have e (ℓ : InvertiblePrime R) := (RootsOfUnityTateModule.nonempty_padicInt_equiv R ℓ.1 ℓ.2.2).some
  refine ⟨splitting.trans ?_⟩
  exact
    { MulEquiv.piCongrRight fun ℓ ↦ (e ℓ).toMulEquiv with
      continuous_toFun := continuous_pi fun ℓ ↦ (e ℓ).continuous_toFun.comp (continuous_apply ℓ)
      continuous_invFun := continuous_pi fun ℓ ↦ (e ℓ).continuous_invFun.comp (continuous_apply ℓ) }

variable {R} in
/-- A prime is invertible in a local ring if and only if it is not the residue characteristic. -/
lemma isUnit_natCast_iff_ne_ringChar {ℓ : ℕ} (hℓ : ℓ.Prime) : IsUnit (ℓ : R) ↔ ℓ ≠ ringChar (ResidueField R) := by
  rw [← isUnit_map_iff (residue R), map_natCast, isUnit_iff_ne_zero, ne_eq, ringChar.spec, not_iff_not]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ dvd_rfl⟩
  rcases (Nat.dvd_prime hℓ).1 h with h₁ | h₁
  · exact (CharP.char_ne_one (ResidueField R) _ h₁).elim
  · exact h₁.symm

end PrimeToResidueTateModule
