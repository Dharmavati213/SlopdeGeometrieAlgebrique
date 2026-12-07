/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Ideal.Cotangent
import SGA.Foundations.CommAlg.HopfDualPoints
import SGA.Foundations.GroupScheme.InvariantDerivation
import SGA.SGA3.ExposeVIIA.Antipode

/-!
# SGA 3, Exposé VII_A, 5.5.3 and the lemma of 7.2: the group `G_p(L)`

Let `R` be a ring of characteristic `p`, and `L` a Lie `p`-algebra over `R`, free of finite rank as a module. Then `U = U_p(L)` is a cocommutative Hopf
algebra, free of finite rank. Its dual `A = HopfDual R U` is a commutative Hopf algebra. The group scheme `G_p(L)` is `Spec A`.

* `lieEquiv`: 5.5.3 (i). `L` is the module of derivations of `A` at the unit, i.e. the Lie algebra of `G_p(L)`.
* `pow_eq`: the lemma of 7.2. `f ^ p = f(1) ^ p` for all `f ∈ A`. So the `p`-th powers of the elements of the augmentation ideal are zero: `G_p(L)`
  is of height `≤ 1`.
* `mem_augmentation_sq_iff`, `cotangentEquiv`: 5.5.3 (ii). If `I` is the augmentation ideal, `I / I²` is the dual of `L`.

SGA has locally free Lie algebras over any base.
-/

open TensorProduct LieAlgebra LieAlgebra.PBW Coalgebra

namespace SGA.SGA3.ExposeVIIA

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local instance] hopfAlgebra

variable {R : Type*} [CommRing R] {p : ℕ} [CharP R p] [Fact p.Prime] {L : Type*} [LieRing L] [LieAlgebra R L] (P : PStructure R p L)

/-- A ring of characteristic `p` is not the zero ring. -/
lemma nontrivial_of_charP (R : Type*) [CommRing R] (p : ℕ) [CharP R p] [hp : Fact p.Prime] : Nontrivial R :=
  CharP.nontrivial_of_char_ne_one (v := p) hp.out.ne_one

section Finite

variable [Module.Free R L] [Module.Finite R L]

variable (R L p) in
include p in
/-- A basis of `L`, indexed by an ordered set. -/
lemma exists_basis_fin : ∃ n : ℕ, Nonempty (Module.Basis (Fin n) R L) := by
  have := nontrivial_of_charP R p
  exact ⟨_, ⟨Module.finBasis R L⟩⟩

instance finite_restricted {I : Type*} [DecidableEq I] [Finite I] : Finite (PStructure.Restricted p I) := by
  have := Fintype.ofFinite I
  refine Finite.of_injective (β := I → Fin p) (fun m i ↦ ⟨m.1.count i, m.2 i⟩) fun m m' h ↦ Subtype.ext (Multiset.ext.mpr fun i ↦ ?_)
  exact congrArg Fin.val (congrFun h i)

instance : Module.Finite R P.RestrictedEnvelopingAlgebra := by
  obtain ⟨n, ⟨b⟩⟩ := exists_basis_fin R p L
  exact Module.Finite.of_basis (P.restrictedBasis b)

instance : Module.Free R P.RestrictedEnvelopingAlgebra := by
  obtain ⟨n, ⟨b⟩⟩ := exists_basis_fin R p L
  exact Module.Free.of_basis (P.restrictedBasis b)

end Finite

/-- VII_A 5.4: the restricted enveloping algebra is cocommutative. -/
instance isCocomm_restricted : IsCocomm R P.RestrictedEnvelopingAlgebra where
  comm_comp_comul := LinearMap.ext fun u ↦ comm_comul P u

/-- The algebra of functions of the group `G_p(L)`: the dual of `U_p(L)`. -/
abbrev Functions : Type _ := HopfDual R P.RestrictedEnvelopingAlgebra

lemma comul_j' (x : L) : Coalgebra.comul (R := R) (P.j x) = P.j x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] P.j x := comul_j P x

lemma counit_j' (x : L) : Coalgebra.counit (R := R) (P.j x) = 0 := counit_j P x

/-- The representation of the comultiplication of an element of `L`. -/
noncomputable def jRepr (x : L) : Coalgebra.Repr R (P.j x) Bool where
  index := Finset.univ
  left i := if i then P.j x else 1
  right i := if i then 1 else P.j x
  eq := by
    rw [comul_j', Fintype.sum_bool]
    simp

lemma mul_apply_one (f g : Functions P) : (f * g) 1 = f 1 * g 1 := by
  rw [HopfDual.mul_apply_repr f g HopfDual.oneRepr]
  exact Finset.sum_singleton _ _

lemma pow_apply_one (f : Functions P) (n : ℕ) : (f ^ n) 1 = f 1 ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, HopfDual.one_apply, Bialgebra.counit_one]
  | succ n ih => rw [pow_succ, pow_succ, mul_apply_one, ih]

/-- The values of a product of functions at an element of `L`. -/
lemma mul_apply_j (f g : Functions P) (x : L) : (f * g) (P.j x) = f (P.j x) * g 1 + f 1 * g (P.j x) := by
  rw [HopfDual.mul_apply_repr f g (jRepr P x)]
  change ∑ i : Bool, _ = _
  rw [Fintype.sum_bool]
  simp [jRepr]

/-- The representation of the comultiplication of `u x`, with `x` in `L`. -/
lemma mul_apply_mul_j (f g : Functions P) (u : P.RestrictedEnvelopingAlgebra) {ι : Type*} (r : Coalgebra.Repr R u ι) (x : L) :
    (f * g) (u * P.j x) = ∑ i ∈ r.index, (f (r.left i * P.j x) * g (r.right i) + f (r.left i) * g (r.right i * P.j x)) := by
  rw [HopfDual.mul_apply_repr f g (HopfDual.mulRepr r (jRepr P x))]
  change ∑ q ∈ r.index ×ˢ Finset.univ, _ = _
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool]
  simp [jRepr, HopfDual.mulRepr]

/-- The right translation of functions: `(u f)(v) = f(v u)`. -/
noncomputable def translate (u : P.RestrictedEnvelopingAlgebra) : Functions P →ₗ[R] Functions P where
  toFun f := HopfDual.toDual.symm ((HopfDual.toDual f).comp (LinearMap.mulRight R u))
  map_add' _ _ := HopfDual.ext fun _ ↦ rfl
  map_smul' _ _ := HopfDual.ext fun _ ↦ rfl

@[simp] lemma translate_apply (u v : P.RestrictedEnvelopingAlgebra) (f : Functions P) : (translate P u f) v = f (v * u) := rfl

/-- Elements of `L` act on functions by derivations. -/
noncomputable def translateDerivation (x : L) : Derivation R (Functions P) (Functions P) :=
  Derivation.mk' (translate P (P.j x)) fun f g ↦ HopfDual.ext fun u ↦ by
    let r := Coalgebra.Repr.arbitrary R u
    rw [translate_apply, mul_apply_mul_j P f g u r, smul_eq_mul, smul_eq_mul, HopfDual.add_apply, HopfDual.mul_apply_repr _ _ r,
      mul_comm g, HopfDual.mul_apply_repr _ _ r, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [translate_apply, translate_apply, add_comm]

lemma translateDerivation_apply (x : L) (f : Functions P) (u : P.RestrictedEnvelopingAlgebra) :
    (translateDerivation P x f) u = f (u * P.j x) := rfl

/-- The lemma of VII_A 7.2: the `p`-th power of a function `f` on `G_p(L)` is the constant `f(1) ^ p`. So `G_p(L)` is killed by the Frobenius
morphism. -/
theorem pow_eq (f : Functions P) : f ^ p = algebraMap R (Functions P) (f 1 ^ p) := by
  refine HopfDual.ext fun u ↦ ?_
  rw [HopfDual.algebraMap_apply]
  let W : Submodule R P.RestrictedEnvelopingAlgebra :=
    LinearMap.eqLocus (HopfDual.toDual (f ^ p)) (f 1 ^ p • (Coalgebra.counit (R := R) : P.RestrictedEnvelopingAlgebra →ₗ[R] R))
  refine mem_of_right P (W := W) ?_ (fun x v _ ↦ ?_) u
  · change (f ^ p) 1 = f 1 ^ p * Coalgebra.counit (R := R) (1 : P.RestrictedEnvelopingAlgebra)
    rw [Bialgebra.counit_one, mul_one, pow_apply_one]
  · change (f ^ p) (v * P.j x) = f 1 ^ p * Coalgebra.counit (R := R) (v * P.j x)
    rw [Bialgebra.counit_mul, counit_j', mul_zero, mul_zero, ← translateDerivation_apply, Derivation.leibniz_pow]
    have h0 : (p : Functions P) = 0 := by
      rw [← map_natCast (algebraMap R (Functions P)), CharP.cast_eq_zero, map_zero]
    rw [← Nat.cast_smul_eq_nsmul (Functions P), h0, zero_smul]
    rfl

section Lie

variable [Module.Free R L] [Module.Finite R L]

/-- Elements of `U ⊗ U` are determined by the values of pairs of functions. -/
lemma ext_tensor {z w : P.RestrictedEnvelopingAlgebra ⊗[R] P.RestrictedEnvelopingAlgebra}
    (h : ∀ f g : Functions P, LinearMap.mul' R R (TensorProduct.map (HopfDual.toDual f) (HopfDual.toDual g) z) =
      LinearMap.mul' R R (TensorProduct.map (HopfDual.toDual f) (HopfDual.toDual g) w)) : z = w := by
  let e := LinearEquiv.ofBijective _ (HopfDual.bijective_evalMap (R := R) (A := P.RestrictedEnvelopingAlgebra))
  refine (TensorProduct.congr e e).injective (HopfDual.ext₂ fun f g ↦ ?_)
  exact (HopfDual.eval₂_map_evalMap f g z).trans ((h f g).trans (HopfDual.eval₂_map_evalMap f g w).symm)

/-- The derivation at the unit of the algebra of functions defined by an element of `L`. -/
noncomputable def lieMap : L →ₗ[R] pointDerivations R (Functions P) R where
  toFun x := ⟨HopfDual.evalAt (P.j x), fun f g ↦ by
    change (f * g) (P.j x) = f 1 * g (P.j x) + g 1 * f (P.j x)
    rw [mul_apply_j, add_comm, mul_comm (g 1)]⟩
  map_add' x y := Subtype.ext (LinearMap.ext fun f ↦ by
    change f (P.j (x + y)) = f (P.j x) + f (P.j y)
    rw [map_add, HopfDual.map_add])
  map_smul' c x := Subtype.ext (LinearMap.ext fun f ↦ by
    change f (P.j (c • x)) = c * f (P.j x)
    rw [map_smul, HopfDual.map_smul])

lemma lieMap_apply (x : L) (f : Functions P) : (lieMap P x).1 f = f (P.j x) := rfl

lemma bijective_lieMap : Function.Bijective (lieMap P) := by
  obtain ⟨n, ⟨b⟩⟩ := exists_basis_fin R p L
  constructor
  · intro x y h
    refine P.j_injective b ((HopfDual.bijective_evalMap (R := R)).1 (HopfDual.ext fun f ↦ ?_))
    exact congrArg (fun D : pointDerivations R (Functions P) R ↦ D.1 f) h
  · rintro ⟨D, hD⟩
    obtain ⟨u, hu⟩ := (HopfDual.bijective_evalMap (R := R) (A := P.RestrictedEnvelopingAlgebra)).2 (HopfDual.toDual.symm D)
    have hu' (f : Functions P) : f u = D f := congrArg (fun F : HopfDual R (Functions P) ↦ F f) hu
    have hprim : comul P u = u ⊗ₜ[R] 1 + 1 ⊗ₜ[R] u := ext_tensor P fun f g ↦ by
      have h1 : (f * g) u = f 1 * g u + g 1 * f u := by
        rw [hu', hu', hu']
        exact hD f g
      refine (HopfDual.mul_apply f g u).symm.trans (h1.trans ?_)
      rw [map_add, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.mul'_apply]
      ring
    obtain ⟨x, hx⟩ := (isPrimitive_iff P b u).mp hprim
    exact ⟨x, Subtype.ext (LinearMap.ext fun f ↦ by rw [lieMap_apply, hx, hu'])⟩

/-- VII_A 5.5.3 (i): `L` is the module of the derivations at the unit of the functions on `G_p(L)`, i.e. the Lie algebra of `G_p(L)`. (The
derivation of `x` sends `f` to `f(x)`. For the bracket and the symbolic power, see `lieMap_lie` and `lieMap_pow`. SGA: `L` is locally free, over any
base.) -/
noncomputable def lieEquiv : L ≃ₗ[R] pointDerivations R (Functions P) R := LinearEquiv.ofBijective (lieMap P) (bijective_lieMap P)

/-- The convolution product of linear forms on functions is the product of `U_p(L)`. -/
lemma evalMap_mul (u v : P.RestrictedEnvelopingAlgebra) : HopfDual.evalMap (R := R) (u * v) = HopfDual.evalMap u * HopfDual.evalMap v :=
  map_mul (HopfDual.evalEquiv (R := R) (A := P.RestrictedEnvelopingAlgebra)) u v

/-- VII_A 5.5.3 (i): the derivation of `[x, y]` is the commutator of the derivations, for the convolution product. -/
theorem lieMap_lie (x y : L) : HopfDual.toDual.symm (lieMap P ⁅x, y⁆).1 = HopfDual.toDual.symm (lieMap P x).1 * HopfDual.toDual.symm (lieMap P y).1 -
    HopfDual.toDual.symm (lieMap P y).1 * HopfDual.toDual.symm (lieMap P x).1 := by
  change HopfDual.evalMap (R := R) (P.j ⁅x, y⁆) = HopfDual.evalMap (R := R) (P.j x) * HopfDual.evalMap (R := R) (P.j y) -
    HopfDual.evalMap (R := R) (P.j y) * HopfDual.evalMap (R := R) (P.j x)
  rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, map_sub, evalMap_mul, evalMap_mul]

/-- VII_A 5.5.3 (i): the derivation of `x^(p)` is the `p`-th power of the derivation of `x`, for the convolution product. -/
theorem lieMap_pow (x : L) : HopfDual.toDual.symm (lieMap P (P.pow x)).1 = HopfDual.toDual.symm (lieMap P x).1 ^ p := by
  change HopfDual.evalMap (R := R) (P.j (P.pow x)) = HopfDual.evalMap (R := R) (P.j x) ^ p
  rw [P.j_pow]
  exact map_pow (HopfDual.evalEquiv (R := R) (A := P.RestrictedEnvelopingAlgebra)) (P.j x) p

end Lie

section Cotangent

/-- The augmentation ideal of the algebra of functions: the functions with `f(1) = 0`. -/
def augmentation : Ideal (Functions P) where
  carrier := {f | f 1 = 0}
  add_mem' {f g} hf hg := by
    change (f + g) 1 = 0
    rw [HopfDual.add_apply, show f 1 = 0 from hf, show g 1 = 0 from hg, add_zero]
  zero_mem' := rfl
  smul_mem' f g hg := by
    change (f * g) 1 = 0
    rw [mul_apply_one, show g 1 = 0 from hg, mul_zero]

lemma mem_augmentation {f : Functions P} : f ∈ augmentation P ↔ f 1 = 0 := Iff.rfl

/-- VII_A 7.2, lemma: the `p`-th power of an element of the augmentation ideal is zero. -/
lemma pow_eq_zero_of_mem {f : Functions P} (hf : f ∈ augmentation P) : f ^ p = 0 := by
  rw [pow_eq, show f 1 = 0 from hf, zero_pow (Fact.out : p.Prime).ne_zero, map_zero]

variable {I : Type*} [LinearOrder I] (b : Module.Basis I R L)

/-- The dual basis of the basis of `U_p(L)`. -/
noncomputable def dualFun (m : PStructure.Restricted p I) : Functions P := HopfDual.toDual.symm ((P.restrictedBasis b).coord m)

lemma dualFun_apply (m : PStructure.Restricted p I) (u : P.RestrictedEnvelopingAlgebra) : (dualFun P b m) u = (P.restrictedBasis b).repr u m := rfl

lemma mul_dualFun_apply (m n : PStructure.Restricted p I) (u : P.RestrictedEnvelopingAlgebra) :
    (dualFun P b m * dualFun P b n) u = ((P.restrictedBasis b).tensorProduct (P.restrictedBasis b)).repr (comul P u) (m, n) := by
  rw [HopfDual.mul_apply]
  change LinearMap.mul' R R (TensorProduct.map ((P.restrictedBasis b).coord m) ((P.restrictedBasis b).coord n) (comul P u)) = _
  generalize comul P u = z
  induction z with
  | zero => simp
  | add z w hz hw => rw [map_add, map_add, hz, hw, map_add, Finsupp.add_apply]
  | tmul x y => rw [TensorProduct.map_tmul, LinearMap.mul'_apply, Module.Basis.tensorProduct_repr_tmul_apply]; simp [mul_comm]

lemma one_eq_basis (h : ∀ k, (0 : Multiset I).count k < p) : (1 : P.RestrictedEnvelopingAlgebra) = P.restrictedBasis b ⟨0, h⟩ := by
  rw [P.restrictedBasis_apply, Multiset.sort_zero, mon_nil, map_one]

lemma zero_count (k : I) : (0 : Multiset I).count k < p := by
  rw [Multiset.count_zero]
  exact (Fact.out : p.Prime).pos

lemma singleton_count (i k : I) : ({i} : Multiset I).count k < p :=
  lt_of_le_of_lt (by rw [Multiset.count_singleton]; split_ifs <;> simp) (Fact.out : p.Prime).one_lt

lemma j_eq_basis (i : I) : P.j (b i) = P.restrictedBasis b ⟨{i}, singleton_count i⟩ := by
  rw [P.restrictedBasis_apply, mk_mon, Multiset.sort_singleton, monp, List.map_singleton, List.prod_singleton]

/-- The dual basis function of a monomial which is not `1` is in the augmentation ideal. -/
lemma dualFun_mem {m : PStructure.Restricted p I} (hm : m.1 ≠ 0) : dualFun P b m ∈ augmentation P := by
  rw [mem_augmentation, dualFun_apply, one_eq_basis P b zero_count, Module.Basis.repr_self, Finsupp.single_eq_of_ne]
  exact fun h ↦ hm (congrArg Subtype.val h)

/-- The product formula `φ_i φ_{m - i} = m_i φ_m` for the dual basis. -/
lemma dualFun_mul (m : PStructure.Restricted p I) (i : I) (hi : i ∈ m.1) (h₂ : ∀ k, (m.1.erase i).count k < p) :
    dualFun P b ⟨{i}, singleton_count i⟩ * dualFun P b ⟨m.1.erase i, h₂⟩ = (m.1.count i : R) • dualFun P b m := by
  refine HopfDual.toDual.injective ((P.restrictedBasis b).ext fun n ↦ ?_)
  refine (mul_dualFun_apply P b _ _ _).trans ((coeff_comul P b m n i hi (singleton_count i) h₂).trans ?_)
  change _ = (m.1.count i : R) * (P.restrictedBasis b).repr (P.restrictedBasis b n) m
  rw [Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs <;> simp

/-- The dual basis functions of monomials of degree at least two are in the square of the augmentation ideal. -/
lemma dualFun_mem_sq {m : PStructure.Restricted p I} (hm : 2 ≤ m.1.card) : dualFun P b m ∈ augmentation P ^ 2 := by
  obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero (s := m.1) (fun h ↦ by rw [h, Multiset.card_zero] at hm; omega)
  have h₂ : ∀ k, (m.1.erase i).count k < p := fun k ↦ lt_of_le_of_lt (Multiset.count_le_of_le k (Multiset.erase_le i m.1)) (m.2 k)
  have hne : m.1.erase i ≠ 0 := fun h ↦ by
    have := Multiset.card_erase_of_mem hi
    rw [h, Multiset.card_zero, Nat.pred_eq_sub_one] at this
    omega
  have hunit : IsUnit (m.1.count i : R) :=
    IsUnit.of_mul_eq_one_right _ (charInv_mul (p := p) R (Multiset.count_pos.mpr hi) (m.2 i))
  have key := dualFun_mul P b m i hi h₂
  have hmem : (m.1.count i : R) • dualFun P b m ∈ augmentation P ^ 2 := by
    rw [← key, pow_two]
    exact Ideal.mul_mem_mul (dualFun_mem P b (Multiset.singleton_ne_zero i)) (dualFun_mem P b hne)
  have h3 : dualFun P b m = (hunit.unit⁻¹ : Rˣ).1 • ((m.1.count i : R) • dualFun P b m) := by
    rw [smul_smul, IsUnit.val_inv_mul, one_smul]
  rw [h3, ← algebraMap_smul (Functions P)]
  exact Ideal.mul_mem_left _ _ hmem

lemma eq_sum_dualFun [Fintype (PStructure.Restricted p I)] (f : Functions P) : f = ∑ m, f (P.restrictedBasis b m) • dualFun P b m := by
  refine HopfDual.toDual.injective ((P.restrictedBasis b).ext fun n ↦ ?_)
  rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single n]
  · change _ = f (P.restrictedBasis b n) * (P.restrictedBasis b).repr (P.restrictedBasis b n) n
    rw [Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
  · intro m _ hmn
    change f (P.restrictedBasis b m) * (P.restrictedBasis b).repr (P.restrictedBasis b n) m = 0
    rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne hmn, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ n) h

variable [Module.Free R L] [Module.Finite R L]

/-- VII_A 5.5.3 (ii): a function on `G_p(L)` is in the square of the augmentation ideal iff it is zero at `1` and on `L`. -/
theorem mem_augmentation_sq_iff (f : Functions P) : f ∈ augmentation P ^ 2 ↔ f 1 = 0 ∧ ∀ x, f (P.j x) = 0 := by
  constructor
  · intro hf
    refine ⟨Ideal.pow_le_self two_ne_zero hf, fun x ↦ ?_⟩
    rw [pow_two] at hf
    refine Submodule.mul_induction_on hf (fun g hg h hh ↦ ?_) fun g h hg hh ↦ ?_
    · rw [mul_apply_j, show g 1 = 0 from hg, show h 1 = 0 from hh, mul_zero, zero_mul, add_zero]
    · rw [HopfDual.add_apply, hg, hh, add_zero]
  · rintro ⟨h1, h2⟩
    obtain ⟨n, ⟨b⟩⟩ := exists_basis_fin R p L
    have := Fintype.ofFinite (PStructure.Restricted p (Fin n))
    rw [eq_sum_dualFun P b f]
    refine Ideal.sum_mem _ fun m _ ↦ ?_
    rcases Nat.lt_or_ge m.1.card 2 with hm | hm
    · have h0 : f (P.restrictedBasis b m) = 0 := by
        obtain ⟨m, hm'⟩ := m
        rcases Nat.lt_or_ge m.card 1 with h | h
        · obtain rfl : m = 0 := Multiset.card_eq_zero.mp (Nat.lt_one_iff.mp h)
          rw [← one_eq_basis P b hm', h1]
        · obtain ⟨i, rfl⟩ := Multiset.card_eq_one.mp (le_antisymm (Nat.lt_succ_iff.mp hm) h)
          rw [← j_eq_basis P b i, h2]
      rw [h0, zero_smul]
      exact zero_mem _
    · rw [← algebraMap_smul (Functions P)]
      exact Ideal.mul_mem_left _ _ (dualFun_mem_sq P b hm)

/-- The restriction of functions in the augmentation ideal to `L`. -/
noncomputable def restrictLie : augmentation P →ₗ[R] Module.Dual R L where
  toFun f := (HopfDual.toDual f.1).comp (P.j : L →ₗ[R] P.RestrictedEnvelopingAlgebra)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Module.Free R L] [Module.Finite R L] in
lemma restrictLie_apply (f : augmentation P) (x : L) : restrictLie P f x = f.1 (P.j x) := rfl

lemma surjective_restrictLie : Function.Surjective (restrictLie P) := fun ψ ↦ by
  obtain ⟨n, ⟨b⟩⟩ := exists_basis_fin R p L
  let g : Functions P := ∑ i, ψ (b i) • dualFun P b ⟨{i}, singleton_count i⟩
  have hg (u : P.RestrictedEnvelopingAlgebra) : g u = ∑ i, ψ (b i) * (dualFun P b ⟨{i}, singleton_count i⟩) u := by
    change HopfDual.evalAt u g = _
    rw [map_sum]
    rfl
  have hmem : g ∈ augmentation P := Ideal.sum_mem _ fun i _ ↦ by
    rw [← algebraMap_smul (Functions P)]
    exact Ideal.mul_mem_left _ _ (dualFun_mem P b (Multiset.singleton_ne_zero i))
  refine ⟨⟨g, hmem⟩, b.ext fun k ↦ ?_⟩
  rw [restrictLie_apply, hg, Finset.sum_eq_single k]
  · rw [dualFun_apply, j_eq_basis, Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
  · intro i _ hik
    rw [dualFun_apply, j_eq_basis, Module.Basis.repr_self, Finsupp.single_eq_of_ne, mul_zero]
    exact fun h ↦ hik (Multiset.singleton_inj.mp (congrArg Subtype.val h))
  · exact fun h ↦ absurd (Finset.mem_univ k) h

/-- VII_A 5.5.3 (ii): the map from `I / I²` to the dual of `L`, where `I` is the augmentation ideal. -/
noncomputable def cotangentMap : (augmentation P).Cotangent →ₗ[R] Module.Dual R L :=
  Ideal.Cotangent.lift (restrictLie P) fun f g ↦ LinearMap.ext fun x ↦
    ((mem_augmentation_sq_iff P _).mp (by
      rw [pow_two]
      exact Ideal.mul_mem_mul f.2 g.2)).2 x

/-- VII_A 5.5.3 (ii): the module `ω = I / I²` of `G_p(L)`, where `I` is the augmentation ideal, is the dual of `L`. (SGA: `L` is locally free, over
any base.) -/
noncomputable def cotangentEquiv : (augmentation P).Cotangent ≃ₗ[R] Module.Dual R L :=
  LinearEquiv.ofBijective (cotangentMap P) ⟨(injective_iff_map_eq_zero _).mpr fun c hc ↦ by
    obtain ⟨f, rfl⟩ := (augmentation P).toCotangent_surjective c
    rw [Ideal.toCotangent_eq_zero, mem_augmentation_sq_iff]
    exact ⟨f.2, fun x ↦ congrArg (fun ψ : Module.Dual R L ↦ ψ x) hc⟩,
    (Ideal.Cotangent.lift_surjective_iff _ _).mpr (surjective_restrictLie P)⟩

lemma cotangentEquiv_apply (f : augmentation P) (x : L) : cotangentEquiv P ((augmentation P).toCotangent f) x = f.1 (P.j x) := rfl

end Cotangent

end SGA.SGA3.ExposeVIIA
