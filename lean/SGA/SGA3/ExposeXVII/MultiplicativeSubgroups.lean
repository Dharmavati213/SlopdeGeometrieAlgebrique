/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIX.KernelFactorization
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.PGroup


/-!
# SGA 3, Exposé XVII, 3.10 i) ⇔ i bis): groups without subgroups of multiplicative type

* `forall_hom_eq_one_iff`: for a separated group `G` over a locally noetherian base (SGA: an
  algebraic group over an algebraically closed field), every homomorphism from a group of
  multiplicative type and of finite type to `G` is trivial iff `G` has no nontrivial subgroup of
  multiplicative type and of finite type. The image of a group of multiplicative type is of
  multiplicative type (IX 6.8, `exists_factorization`), and a homomorphism with trivial kernel is a
  monomorphism (`mono_of_monoOver`).

* `forall_pow_prime_eq_one_iff`: ii) ⇔ ii bis) for the group of points `G(k)`: no element of prime
  order `q ≠ p` iff every finite subgroup is a `p`-group (Cauchy).

Not done: i) ⇔ ii) (it needs 3.11 b), `Hom(μ_p, G) ≅ {X ∈ Lie G | X^(p) = X}`).
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open SGA.SGA3.ExposeIX

namespace SGA.SGA3.ExposeXVII

variable {S : Scheme.{u}} [IsLocallyNoetherian S] {G : Grp (Over S)}

/-- A homomorphism with trivial kernel is a monomorphism. -/
lemma mono_of_monoOver {C : Grp (Over S)} {w : C ⟶ G} (hw : MonoOver w (𝟙_ (Over S))) :
    Mono w.hom.hom := by
  refine ⟨fun {T} x y hxy ↦ ?_⟩
  have h : (x * y⁻¹) ≫ w.hom.hom = 1 := by
    rw [MonObj.mul_comp, GrpObj.inv_comp, hxy, mul_inv_cancel]
  have := hw (toUnit T) _ h
  exact mul_inv_eq_one.mp this

/-- **XVII 3.10**, i) ⇔ i bis), over any locally noetherian base: for a separated group `G`, every
homomorphism from a group of multiplicative type and of finite type to `G` is trivial iff `G` has no
nontrivial subgroup of multiplicative type and of finite type (a subgroup: a homomorphism which is a
monomorphism). The image of a group of multiplicative type is of multiplicative type (IX 6.8,
`exists_factorization`). -/
theorem forall_hom_eq_one_iff [IsSeparated G.X.hom] :
    (∀ (M : Grp (Over S)) [LocallyOfFiniteType M.X.hom], IsMultiplicativeType M →
        ∀ u : M ⟶ G, u.hom.hom = 1) ↔
      ∀ (M : Grp (Over S)) [LocallyOfFiniteType M.X.hom], IsMultiplicativeType M →
        ∀ i : M ⟶ G, Mono i.hom.hom → ∀ ⦃T : Over S⦄ (x : T ⟶ M.X), x = 1 := by
  constructor
  · intro h M _ hM i hi T x
    have h1 : x ≫ i.hom.hom = (1 : T ⟶ M.X) ≫ i.hom.hom := by
      rw [h M hM i, MonObj.comp_one, MonObj.comp_one]
    exact (cancel_mono _).1 h1
  · intro h M _ hM u
    obtain ⟨K, C, i, q, w, hqw, -, -, -, -, hC, hCft, -, -, -, hw⟩ := exists_factorization hM u
    have hwm := mono_of_monoOver hw
    have hq : q.hom.hom = 1 := h C hC w hwm q.hom.hom
    rw [← hqw]
    change q.hom.hom ≫ w.hom.hom = 1
    rw [hq, MonObj.one_comp]

/-- **XVII 3.10**, ii) ⇔ ii bis), for the group of points: for a prime `p`, a group has no element
of prime order `q ≠ p` iff all its finite subgroups are `p`-groups (Cauchy). -/
theorem forall_pow_prime_eq_one_iff {Γ : Type*} [Group Γ] (p : ℕ) [hp : Fact p.Prime] :
    (∀ q : ℕ, q.Prime → q ≠ p → ∀ x : Γ, x ^ q = 1 → x = 1) ↔
      ∀ H : Subgroup Γ, Finite H → IsPGroup p H := by
  constructor
  · intro h H _
    have hpos : Nat.card H ≠ 0 := Nat.card_pos.ne'
    refine IsPGroup.of_card (Nat.eq_prime_pow_of_unique_prime_dvd hpos fun {d} hd hdvd ↦ ?_)
    by_contra hdp
    have : Fact d.Prime := ⟨hd⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' d hdvd
    have h1 : ((g : Γ)) ^ d = 1 := by
      rw [← Subgroup.coe_pow, ← hg, pow_orderOf_eq_one, Subgroup.coe_one]
    have h2 : g = 1 := Subtype.ext (h d hd hdp _ h1)
    rw [h2, orderOf_one] at hg
    exact hd.one_lt.ne' hg.symm
  · intro h q hq hqp x hx
    have hfin : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.mpr ⟨q, hq.pos, hx⟩
    have : Finite (Subgroup.zpowers x) := hfin.finite_zpowers
    obtain ⟨k, hk⟩ := h _ this ⟨x, Subgroup.mem_zpowers x⟩
    have hk' : x ^ p ^ k = 1 := by
      have := congrArg Subtype.val hk
      simpa using this
    have h1 : orderOf x ∣ q := orderOf_dvd_of_pow_eq_one hx
    have h2 : orderOf x ∣ p ^ k := orderOf_dvd_of_pow_eq_one hk'
    have hcop : Nat.Coprime q (p ^ k) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes hq hp.out).mpr hqp)
    have : orderOf x = 1 := Nat.eq_one_of_dvd_coprimes hcop h1 h2
    exact orderOf_eq_one_iff.mp this

end SGA.SGA3.ExposeXVII
