/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Multiset.Sort
import Mathlib.RingTheory.Ideal.Quotient.Operations
import SGA.Foundations.LieAlgebra.PoincareBirkhoffWitt
import SGA.Foundations.LieAlgebra.Restricted

/-!
# Restricted enveloping algebras

Let `R` be a commutative ring of characteristic `p`, and `L` a Lie `p`-algebra over `R`, with the symbolic `p`-th power `P`. The elements
`β(x) = x^p - x^(p)` of the enveloping algebra `U(L)` are central, and `β` is additive. The restricted enveloping algebra `U_p(L)` is the quotient of
`U(L)` by the ideal which they generate.

* `LieAlgebra.PStructure.beta`, `beta_commute`, `beta_add`, `beta_smul` (VII_A 5.3.1).
* `RestrictedEnvelopingAlgebra`, `j`, `lift`, `hom_ext`: the universal property (VII_A 5.3).
* `restrictedBasis`: if `L` has a basis, the products of basis elements in increasing order, with exponents `< p`, are a basis of `U_p(L)` (VII_A 5.3.3).
  So `j` is injective (`j_injective`).
* `ofBasis`, `eq_of_basis`: the symbolic `p`-th powers on a Lie algebra with a basis `(xᵢ)` correspond to the families `(yᵢ)` with `ad yᵢ = (ad xᵢ)^p`
  (VII_A 5.3.2).

## References

* SGA 3, Exposé VII_A, 5.3.
-/

namespace LieAlgebra

open UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section Triangular

variable {K R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- A family which differs from a basis by terms of smaller degree is linearly independent. -/
lemma linearIndependent_of_unitriangular (e : Module.Basis K R V) (d : K → ℕ) (T : K → V)
    (h : ∀ k, T k - e k ∈ Submodule.span R (e '' {j | d j < d k})) : LinearIndependent R T := by
  rw [linearIndependent_iff]
  intro l hl
  by_contra hne
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image l.support d (Finsupp.support_nonempty_iff.mpr hne)
  refine Finsupp.mem_support_iff.mp hk₀ ?_
  have hcoord : e.repr (Finsupp.linearCombination R T l) k₀ = l k₀ := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem k₀ hk₀]
    · have e₁ : e.repr (T k₀ - e k₀) k₀ = 0 := by
        by_contra hc
        exact lt_irrefl (d k₀) ((Module.Basis.mem_span_image e).mp (h k₀) (Finsupp.mem_support_iff.mpr hc))
      rw [map_sub, Finsupp.sub_apply, Module.Basis.repr_self, Finsupp.single_eq_same, sub_eq_zero] at e₁
      rw [map_smul, Finsupp.smul_apply, e₁, smul_eq_mul, mul_one]
    · intro k hk hkk
      have e₁ : e.repr (T k - e k) k₀ = 0 := by
        by_contra hc
        exact absurd ((Module.Basis.mem_span_image e).mp (h k) (Finsupp.mem_support_iff.mpr hc)) (not_lt.mpr (hmax k hk))
      rw [map_sub, Finsupp.sub_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hkk), sub_zero] at e₁
      rw [map_smul, Finsupp.smul_apply, e₁, smul_zero]
  rw [← hcoord, hl, map_zero, Finsupp.zero_apply]

/-- A family which differs from a basis by terms of smaller degree generates the module. -/
lemma span_eq_top_of_unitriangular (e : Module.Basis K R V) (d : K → ℕ) (T : K → V)
    (h : ∀ k, T k - e k ∈ Submodule.span R (e '' {j | d j < d k})) : Submodule.span R (Set.range T) = ⊤ := by
  rw [← top_le_iff, ← e.span_eq, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  induction hn : d k using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    have hle : Submodule.span R (e '' {j | d j < d k}) ≤ Submodule.span R (Set.range T) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      exact ih (d j) (hn ▸ hj) j rfl
    have := sub_mem (Submodule.subset_span ⟨k, rfl⟩ : T k ∈ Submodule.span R (Set.range T)) (hle (h k))
    rwa [sub_sub_cancel] at this

end Triangular

namespace PStructure

variable {R : Type*} [CommRing R] {p : ℕ} [CharP R p] [Fact p.Prime] {L : Type*} [LieRing L] [LieAlgebra R L]

section Beta

omit [CharP R p] [Fact p.Prime] in
/-- A subalgebra of the enveloping algebra which contains `L` is everything. -/
lemma mem_of_forall_ι_mem (W : Subalgebra R (UniversalEnvelopingAlgebra R L)) (hW : ∀ y : L, ι R y ∈ W) (x : UniversalEnvelopingAlgebra R L) : x ∈ W := by
  let f : L →ₗ⁅R⁆ W :=
    { toFun := fun y ↦ ⟨ι R y, hW y⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (ι R : L →ₗ⁅R⁆ UniversalEnvelopingAlgebra R L) x y)
      map_smul' := fun c x ↦ Subtype.ext ((ι R : L →ₗ⁅R⁆ UniversalEnvelopingAlgebra R L).map_smul c x)
      map_lie' := fun {x y} ↦ Subtype.ext ((ι R : L →ₗ⁅R⁆ UniversalEnvelopingAlgebra R L).map_lie x y) }
  have hcomp : W.val.comp (UniversalEnvelopingAlgebra.lift R f) = AlgHom.id R _ := by
    refine UniversalEnvelopingAlgebra.hom_ext _ (LieHom.ext fun y ↦ ?_)
    change ((UniversalEnvelopingAlgebra.lift R f (ι R y) : W) : UniversalEnvelopingAlgebra R L) = ι R y
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  have := DFunLike.congr_fun hcomp x
  rw [AlgHom.id_apply] at this
  rw [← this]
  exact (UniversalEnvelopingAlgebra.lift R f x).2

/-- An element which commutes with `L` is central. -/
lemma commute_of_forall_ι {z : UniversalEnvelopingAlgebra R L} (h : ∀ y : L, Commute z (ι R y)) (x : UniversalEnvelopingAlgebra R L) : Commute z x := by
  have := mem_of_forall_ι_mem (Subalgebra.centralizer R {z}) (fun y ↦ by
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ rfl
    exact h y) x
  rw [Subalgebra.mem_centralizer_iff] at this
  exact this z rfl

lemma ι_ad_pow (x y : L) (n : ℕ) : ι R (((ad R L x) ^ n) y) = ((ad R (UniversalEnvelopingAlgebra R L) (ι R x)) ^ n) (ι R y) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih => rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply, ad_apply, ad_apply, LieHom.map_lie]

variable (P : PStructure R p L)

/-- VII_A 5.3.1: the element `β(x) = x^p - x^(p)` of the enveloping algebra. -/
noncomputable def beta (x : L) : UniversalEnvelopingAlgebra R L := ι R x ^ p - ι R (P.pow x)

/-- VII_A 5.3.1: `β(x)` is in the centre. -/
theorem beta_commute (x : L) (u : UniversalEnvelopingAlgebra R L) : Commute (P.beta x) u := by
  refine commute_of_forall_ι (fun y ↦ ?_) u
  have h₁ : ⁅ι R x ^ p, ι R y⁆ = ι R ⁅P.pow x, y⁆ := by
    rw [← ad_apply R, ad_pow_char, ← ι_ad_pow, ← P.ad_pow, ad_apply]
  have h₂ : ⁅P.beta x, ι R y⁆ = 0 := by
    rw [beta, sub_lie, h₁, LieHom.map_lie, sub_self]
  rw [LieRing.of_associative_ring_bracket, sub_eq_zero] at h₂
  exact h₂

omit [Fact p.Prime] in
/-- VII_A 5.3.1: `β(c x) = c^p β(x)`. -/
theorem beta_smul (c : R) (x : L) : P.beta (c • x) = c ^ p • P.beta x := by
  have e (z : L) : ι R (c • z) = c • ι R z := (ι R : L →ₗ⁅R⁆ UniversalEnvelopingAlgebra R L).map_smul c z
  have e' (z : L) : ι R (c ^ p • z) = c ^ p • ι R z := (ι R : L →ₗ⁅R⁆ UniversalEnvelopingAlgebra R L).map_smul _ z
  rw [beta, P.pow_smul, e, e', smul_pow, beta, smul_sub]

/-- VII_A 5.3.1: `β(x + y) = β(x) + β(y)`. -/
theorem beta_add (x y : L) : P.beta (x + y) = P.beta x + P.beta y := by
  have e (z z' : L) : ι R (z + z') = ι R z + ι R z' := map_add (ι R : L →ₗ⁅R⁆ UniversalEnvelopingAlgebra R L) z z'
  have e' (z z' : L) : ι R (z - z') = ι R z - ι R z' := map_sub (ι R : L →ₗ⁅R⁆ UniversalEnvelopingAlgebra R L) z z'
  rw [beta, P.pow_add, e', e, e, add_pow_char R, map_jacobsonSum, beta, beta]
  abel

lemma beta_zero : P.beta 0 = 0 := by
  have := P.beta_smul 0 0
  rwa [zero_smul, zero_pow (Fact.out : p.Prime).ne_zero, zero_smul] at this

lemma beta_sum {κ : Type*} (s : Finset κ) (f : κ → L) : P.beta (∑ k ∈ s, f k) = ∑ k ∈ s, P.beta (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, beta_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, beta_add, ih]

end Beta

section Quotient

variable (P : PStructure R p L)

/-- VII_A 5.3: the ideal generated by the elements `β(x)`. -/
noncomputable def ideal : Ideal (UniversalEnvelopingAlgebra R L) := Ideal.span (Set.range P.beta)

/-- VII_A 5.3.1: the left ideal generated by the elements `β(x)` is two-sided. -/
instance : P.ideal.IsTwoSided where
  mul_mem_of_left := by
    intro a c ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨x, rfl⟩ := ha
      rw [(P.beta_commute x c).eq]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨x, rfl⟩)
    | zero => rw [zero_mul]; exact zero_mem _
    | add a a' _ _ ha ha' => rw [add_mul]; exact add_mem ha ha'
    | smul u a _ ha => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ ha

/-- VII_A 5.3: the restricted enveloping algebra `U_p(L)`. -/
abbrev RestrictedEnvelopingAlgebra : Type _ := UniversalEnvelopingAlgebra R L ⧸ P.ideal

/-- VII_A 5.3: the canonical map `j : L → U_p(L)`. -/
noncomputable def j : L →ₗ⁅R⁆ P.RestrictedEnvelopingAlgebra :=
  ((Ideal.Quotient.mkₐ R P.ideal : UniversalEnvelopingAlgebra R L →ₐ[R] P.RestrictedEnvelopingAlgebra) :
    UniversalEnvelopingAlgebra R L →ₗ⁅R⁆ P.RestrictedEnvelopingAlgebra).comp (ι R)

lemma j_apply (x : L) : P.j x = Ideal.Quotient.mk P.ideal (ι R x) := rfl

/-- VII_A 5.3: the canonical map is a homomorphism of Lie `p`-algebras: `j(x^(p)) = j(x)^p`. -/
theorem j_pow (x : L) : P.j (P.pow x) = P.j x ^ p := by
  rw [j_apply, j_apply, ← map_pow, eq_comm, Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨x, rfl⟩

variable {A : Type*} [Ring A] [Algebra R A]

/-- VII_A 5.3, the universal property: a homomorphism `φ` from a Lie `p`-algebra to an associative algebra extends to the restricted enveloping algebra. -/
noncomputable def lift (φ : L →ₗ⁅R⁆ A) (hφ : ∀ x, φ (P.pow x) = φ x ^ p) : P.RestrictedEnvelopingAlgebra →ₐ[R] A :=
  Ideal.Quotient.liftₐ P.ideal (UniversalEnvelopingAlgebra.lift R φ) fun a ha ↦ by
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨x, rfl⟩ := ha
      rw [beta, map_sub, map_pow, UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply, hφ, sub_self]
    | zero => rw [map_zero]
    | add a a' _ _ ha ha' => rw [map_add, ha, ha', add_zero]
    | smul u a _ ha => rw [smul_eq_mul, map_mul, ha, mul_zero]

lemma lift_j (φ : L →ₗ⁅R⁆ A) (hφ : ∀ x, φ (P.pow x) = φ x ^ p) (x : L) : P.lift φ hφ (P.j x) = φ x :=
  UniversalEnvelopingAlgebra.lift_ι_apply R φ x

/-- VII_A 5.3, the universal property, uniqueness: two homomorphisms which agree on `L` are equal. -/
theorem hom_ext {f g : P.RestrictedEnvelopingAlgebra →ₐ[R] A} (h : ∀ x, f (P.j x) = g (P.j x)) : f = g := by
  have e : f.comp (Ideal.Quotient.mkₐ R P.ideal) = g.comp (Ideal.Quotient.mkₐ R P.ideal) :=
    UniversalEnvelopingAlgebra.hom_ext _ (LieHom.ext h)
  refine AlgHom.ext fun x ↦ ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact DFunLike.congr_fun e y

end Quotient

section Basis

open PBW

variable {I : Type*} [LinearOrder I] (b : Module.Basis I R L) (P : PStructure R p L)

omit [CharP R p] [Fact p.Prime] in
lemma degreeLT_eq_span (n : ℕ) : degreeLT b n = Submodule.span R {x | ∃ w : List I, w.Pairwise (· ≤ ·) ∧ w.length < n ∧ x = mon b w} := by
  refine le_antisymm ?_ (Submodule.span_mono fun _ ⟨w, _, hw, e⟩ ↦ ⟨w, hw, e⟩)
  rw [degreeLT, Submodule.span_le]
  rintro _ ⟨w, hw, rfl⟩
  refine Submodule.span_mono ?_ (mon_mem_span_sorted b w)
  rintro _ ⟨w', hw', hl, rfl⟩
  exact ⟨w', hw', lt_of_le_of_lt hl hw, rfl⟩

/-- Sorted words are the same as multisets. -/
noncomputable def sortedEquiv (I : Type*) [LinearOrder I] : {w : List I // w.Pairwise (· ≤ ·)} ≃ Multiset I where
  toFun w := (w.1 : Multiset I)
  invFun s := ⟨s.sort, Multiset.pairwise_sort s _⟩
  left_inv w := Subtype.ext (by
    have h : (Multiset.sort (w.1 : Multiset I)).Perm w.1 := Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)
    change Multiset.sort (w.1 : Multiset I) = w.1
    exact h.eq_of_pairwise (fun _ _ _ _ h h' ↦ le_antisymm h h') (Multiset.pairwise_sort _ _) w.2)
  right_inv s := Multiset.sort_eq s _

/-- The basis of Poincaré–Birkhoff–Witt, indexed by multisets. -/
noncomputable def monBasis : Module.Basis (Multiset I) R (UniversalEnvelopingAlgebra R L) := (PBW.basis b).reindex (sortedEquiv I)

omit [CharP R p] [Fact p.Prime] in
lemma monBasis_apply (s : Multiset I) : monBasis b s = mon b s.sort := by
  rw [monBasis, Module.Basis.reindex_apply, PBW.basis_apply]
  rfl

omit [CharP R p] [Fact p.Prime] in
lemma degreeLT_le (n : ℕ) : degreeLT b n ≤ Submodule.span R (monBasis b '' {s | s.card < n}) := by
  rw [degreeLT_eq_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨w, hw, hl, rfl⟩
  refine ⟨(w : Multiset I), hl, ?_⟩
  rw [monBasis, Module.Basis.reindex_apply, PBW.basis_apply]
  have : (sortedEquiv I).symm (w : Multiset I) = ⟨w, hw⟩ := (sortedEquiv I).symm_apply_apply ⟨w, hw⟩
  rw [this]

/-- The multisets in which every element occurs fewer than `p` times. -/
abbrev Restricted (p : ℕ) (I : Type*) [DecidableEq I] : Type _ := {s : Multiset I // ∀ i, s.count i < p}

omit [Fact p.Prime] in
/-- Division with remainder for multisets: `s = m + p l`, where every element occurs fewer than `p` times in `m`. -/
lemma bijective_divMod (hp : 0 < p) : Function.Bijective fun ml : Restricted p I × Multiset I ↦ ml.1.1 + p • ml.2 := by
  constructor
  · rintro ⟨⟨m, hm⟩, l⟩ ⟨⟨m', hm'⟩, l'⟩ h
    have hc (i : I) : m.count i + p * l.count i = m'.count i + p * l'.count i := by
      have := congrArg (Multiset.count i) h
      simpa [Multiset.count_add, Multiset.count_nsmul] using this
    have h₁ (i : I) : m.count i = m'.count i := by
      have := congrArg (· % p) (hc i)
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hm i), Nat.mod_eq_of_lt (hm' i)] using this
    have h₂ (i : I) : l.count i = l'.count i := by
      have := hc i
      rw [h₁, Nat.add_left_cancel_iff] at this
      exact Nat.eq_of_mul_eq_mul_left hp this
    exact Prod.ext (Subtype.ext (Multiset.ext.mpr h₁)) (Multiset.ext.mpr h₂)
  · intro s
    let m : I →₀ ℕ := (Multiset.toFinsupp s).mapRange (· % p) (Nat.zero_mod p)
    let l : I →₀ ℕ := (Multiset.toFinsupp s).mapRange (· / p) (Nat.zero_div p)
    have hm (i : I) : (Finsupp.toMultiset m).count i = s.count i % p := by
      rw [Finsupp.count_toMultiset, Finsupp.mapRange_apply, Multiset.toFinsupp_apply]
    have hl (i : I) : (Finsupp.toMultiset l).count i = s.count i / p := by
      rw [Finsupp.count_toMultiset, Finsupp.mapRange_apply, Multiset.toFinsupp_apply]
    refine ⟨⟨⟨Finsupp.toMultiset m, fun i ↦ by rw [hm]; exact Nat.mod_lt _ hp⟩, Finsupp.toMultiset l⟩, Multiset.ext.mpr fun i ↦ ?_⟩
    change Multiset.count i (Finsupp.toMultiset m + p • Finsupp.toMultiset l) = _
    rw [Multiset.count_add, Multiset.count_nsmul, hm, hl, Nat.mod_add_div]

/-- The product of the elements `β(b i)`, for the letters of a word. -/
noncomputable def betaProd (l : List I) : UniversalEnvelopingAlgebra R L := (l.map fun i ↦ P.beta (b i)).prod

/-- The word in which every letter is repeated `p` times. -/
def repeatLetters (p : ℕ) (l : List I) : List I := l.flatMap fun i ↦ List.replicate p i

omit [LinearOrder I] [Fact p.Prime] in
lemma length_repeatLetters (l : List I) : (repeatLetters p l).length = p * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [repeatLetters, List.flatMap_cons, List.length_append, List.length_replicate, List.length_cons, mul_add, mul_one, add_comm]
    exact congrArg (· + p) ih

omit [LinearOrder I] [Fact p.Prime] in
lemma coe_repeatLetters (l : List I) : (repeatLetters p l : Multiset I) = p • (l : Multiset I) := by
  induction l with
  | nil => rw [Multiset.coe_nil, smul_zero]; rfl
  | cons a l ih =>
    rw [repeatLetters, List.flatMap_cons, ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, smul_add, ← ih]
    congr 1
    rw [Multiset.nsmul_singleton]
    rfl

omit [LinearOrder I] in
lemma mon_replicate (i : I) (n : ℕ) : mon b (List.replicate n i) = ι R (b i) ^ n := by
  rw [mon, List.map_replicate, List.prod_replicate]

omit [LinearOrder I] in
lemma beta_sub_mem (i : I) : P.beta (b i) - mon b (List.replicate p i) ∈ degreeLT b p := by
  rw [mon_replicate, beta, sub_sub_cancel_left]
  exact neg_mem (degreeLT_mono b (Fact.out : p.Prime).two_le (ι_mem b _))

omit [LinearOrder I] in
lemma betaProd_mem (l : List I) : P.betaProd b l - mon b (repeatLetters p l) ∈ degreeLT b (p * l.length) := by
  induction l with
  | nil =>
    change (1 : UniversalEnvelopingAlgebra R L) - 1 ∈ _
    rw [sub_self]
    exact zero_mem _
  | cons a l ih =>
    have hB : P.betaProd b l ∈ degreeLT b (p * l.length + 1) := by
      have h₁ := degreeLT_mono b (Nat.le_succ (p * l.length)) ih
      have h₂ : mon b (repeatLetters p l) ∈ degreeLT b (p * l.length + 1) := mon_mem b (by rw [length_repeatLetters]; exact Nat.lt_succ_self _)
      have := add_mem h₁ h₂
      rwa [sub_add_cancel] at this
    have e : P.betaProd b (a :: l) - mon b (repeatLetters p (a :: l)) =
        (P.beta (b a) - mon b (List.replicate p a)) * P.betaProd b l + mon b (List.replicate p a) * (P.betaProd b l - mon b (repeatLetters p l)) := by
      rw [show P.betaProd b (a :: l) = P.beta (b a) * P.betaProd b l by rw [betaProd, List.map_cons, List.prod_cons, betaProd],
        show repeatLetters p (a :: l) = List.replicate p a ++ repeatLetters p l from List.flatMap_cons, mon_append]
      rw [sub_mul, mul_sub]
      abel
    rw [e, List.length_cons, mul_add, mul_one]
    refine add_mem ?_ ?_
    · have := mul_mem' b (P.beta_sub_mem b a) hB
      rwa [add_comm] at this
    · have := mul_mem b (mon_mem b (w := List.replicate p a) (n := p + 1) (by rw [List.length_replicate]; exact Nat.lt_succ_self p)) ih
      rwa [add_comm] at this

/-- The element `T_{m, l} = x^m β^l`. -/
noncomputable def triangular (ml : Restricted p I × Multiset I) : UniversalEnvelopingAlgebra R L := mon b ml.1.1.sort * P.betaProd b ml.2.sort

lemma triangular_sub_mem (ml : Restricted p I × Multiset I) :
    P.triangular b ml - mon b (ml.1.1 + p • ml.2).sort ∈ degreeLT b (ml.1.1 + p • ml.2).card := by
  have hcard : (ml.1.1 + p • ml.2).card = ml.1.1.card + p * ml.2.card := by rw [Multiset.card_add, Multiset.card_nsmul]
  have h₁ : P.triangular b ml - mon b (ml.1.1.sort ++ repeatLetters p ml.2.sort) ∈ degreeLT b (ml.1.1 + p • ml.2).card := by
    rw [triangular, mon_append, ← mul_sub, hcard]
    have h := P.betaProd_mem b ml.2.sort
    rw [Multiset.length_sort] at h
    exact mul_mem b (mon_mem b (by rw [Multiset.length_sort]; exact Nat.lt_succ_self _)) h
  have hperm : (ml.1.1.sort ++ repeatLetters p ml.2.sort).Perm (ml.1.1 + p • ml.2).sort := by
    rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, Multiset.sort_eq, coe_repeatLetters, Multiset.sort_eq, Multiset.sort_eq]
  have h₂ := mon_sub_mon_mem b hperm
  have hlen : (ml.1.1.sort ++ repeatLetters p ml.2.sort).length = (ml.1.1 + p • ml.2).card := by
    rw [List.length_append, length_repeatLetters, Multiset.length_sort, Multiset.length_sort, hcard]
  rw [hlen] at h₂
  have := add_mem h₁ h₂
  rwa [sub_add_sub_cancel] at this

/-- The elements `T_{m, l}` are a basis of the enveloping algebra. -/
noncomputable def triangularBasis : Module.Basis (Restricted p I × Multiset I) R (UniversalEnvelopingAlgebra R L) :=
  let E : Restricted p I × Multiset I ≃ Multiset I := Equiv.ofBijective _ (bijective_divMod (I := I) (Fact.out : p.Prime).pos)
  have h (ml : Restricted p I × Multiset I) : P.triangular b ml - (monBasis b).reindex E.symm ml ∈
      Submodule.span R ((monBasis b).reindex E.symm '' {ml' | (E ml').card < (E ml).card}) := by
    have e : (monBasis b).reindex E.symm ml = mon b (ml.1.1 + p • ml.2).sort := by
      rw [Module.Basis.reindex_apply, Equiv.symm_symm, monBasis_apply]
      rfl
    rw [e]
    refine Submodule.span_mono ?_ (degreeLT_le b _ (P.triangular_sub_mem b ml))
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨E.symm s, ?_, by rw [Module.Basis.reindex_apply, Equiv.symm_symm, Equiv.apply_symm_apply]⟩
    change (E (E.symm s)).card < _
    rw [Equiv.apply_symm_apply]
    exact hs
  Module.Basis.mk (linearIndependent_of_unitriangular _ (fun ml ↦ (E ml).card) _ h)
    (span_eq_top_of_unitriangular _ (fun ml ↦ (E ml).card) _ h).ge

lemma triangularBasis_apply (ml : Restricted p I × Multiset I) : P.triangularBasis b ml = P.triangular b ml := by
  rw [triangularBasis, Module.Basis.mk_apply]

lemma triangular_mul_beta (ml : Restricted p I × Multiset I) (i : I) : P.triangular b ml * P.beta (b i) = P.triangular b (ml.1, i ::ₘ ml.2) := by
  rw [triangular, triangular, mul_assoc]
  congr 1
  have h₁ : P.betaProd b (ml.2.sort ++ [i]) = P.betaProd b ml.2.sort * P.beta (b i) := by
    rw [betaProd, List.map_append, List.prod_append, betaProd, List.map_singleton, List.prod_singleton]
  rw [← h₁, betaProd, betaProd]
  refine List.Perm.prod_eq' (List.Perm.map _ ?_) ?_
  · rw [← Multiset.coe_eq_coe, Multiset.sort_eq, ← Multiset.coe_add, Multiset.sort_eq, Multiset.coe_singleton, add_comm, Multiset.singleton_add]
  · rw [List.pairwise_map]
    exact List.Pairwise.imp (fun _ ↦ P.beta_commute _ _) (List.pairwise_of_forall (R := fun _ _ ↦ True) fun _ _ ↦ trivial)

/-- VII_A 5.3.3: the elements `T_{m, l}` with `l ≠ 0` generate the ideal of the elements `β(x)`. -/
lemma ideal_eq_span : P.ideal.restrictScalars R = Submodule.span R (P.triangular b '' {ml | ml.2 ≠ 0}) := by
  refine le_antisymm (fun a ha ↦ ?_) ?_
  · -- multiples of `β(b i)`
    have hmul (u : UniversalEnvelopingAlgebra R L) (i : I) : u * P.beta (b i) ∈ Submodule.span R (P.triangular b '' {ml | ml.2 ≠ 0}) := by
      have hu : u ∈ Submodule.span R (Set.range (P.triangular b)) := by
        have := (P.triangularBasis b).mem_span u
        rwa [show (P.triangularBasis b : _ → _) = P.triangular b from funext (P.triangularBasis_apply b)] at this
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨ml, rfl⟩ := hu
        rw [triangular_mul_beta]
        exact Submodule.subset_span ⟨_, Multiset.cons_ne_zero, rfl⟩
      | zero => rw [zero_mul]; exact zero_mem _
      | add u u' _ _ hu hu' => rw [add_mul]; exact add_mem hu hu'
      | smul c u _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hu
    have hmul' (u : UniversalEnvelopingAlgebra R L) (x : L) : u * P.beta x ∈ Submodule.span R (P.triangular b '' {ml | ml.2 ≠ 0}) := by
      rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum, beta_sum, Finset.mul_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [beta_smul, mul_smul_comm]
      exact Submodule.smul_mem _ _ (hmul u i)
    have ha' : a ∈ Ideal.span (Set.range P.beta) := ha
    clear ha
    have key : ∀ u : UniversalEnvelopingAlgebra R L, u * a ∈ Submodule.span R (P.triangular b '' {ml | ml.2 ≠ 0}) := by
      induction ha' using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨x, rfl⟩ := ha
        exact fun u ↦ hmul' u x
      | zero => exact fun u ↦ by rw [mul_zero]; exact zero_mem _
      | add a a' _ _ ih ih' => exact fun u ↦ by rw [mul_add]; exact add_mem (ih u) (ih' u)
      | smul v a _ ih => exact fun u ↦ by rw [smul_eq_mul, ← mul_assoc]; exact ih _
    have := key 1
    rwa [one_mul] at this
  · rw [Submodule.span_le]
    rintro _ ⟨ml, hml, rfl⟩
    change P.triangular b ml ∈ P.ideal
    obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero hml
    obtain ⟨l, hl⟩ := Multiset.exists_cons_of_mem hi
    have e : P.triangular b ml = P.triangular b (ml.1, l) * P.beta (b i) := by rw [triangular_mul_beta, ← hl]
    rw [e]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩)

omit [Fact p.Prime] in
lemma triangular_zero (m : Restricted p I) : P.triangular b (m, 0) = mon b m.1.sort := by
  rw [triangular, Multiset.sort_zero]
  exact mul_one _

/-- VII_A 5.3.3: the products of basis elements in increasing order, with exponents `< p`, are a basis of the restricted enveloping algebra. -/
noncomputable def restrictedBasis : Module.Basis (Restricted p I) R P.RestrictedEnvelopingAlgebra :=
  Module.Basis.mk (v := fun m ↦ Ideal.Quotient.mkₐ R P.ideal (mon b m.1.sort)) (by
    rw [linearIndependent_iff]
    intro l hl
    let f : Restricted p I → Restricted p I × Multiset I := fun m ↦ (m, 0)
    have hf : Function.Injective f := fun m m' h ↦ congrArg Prod.fst h
    have hx : Finsupp.linearCombination R (P.triangularBasis b) (l.mapDomain f) ∈ Submodule.span R (P.triangularBasis b '' {ml | ml.2 ≠ 0}) := by
      have e : (P.triangularBasis b : _ → _) = P.triangular b := funext (P.triangularBasis_apply b)
      rw [e, ← ideal_eq_span, Submodule.restrictScalars_mem, Finsupp.linearCombination_mapDomain, ← Ideal.Quotient.eq_zero_iff_mem]
      rw [Finsupp.linearCombination_apply] at hl ⊢
      refine Eq.trans ?_ hl
      change Ideal.Quotient.mkₐ R P.ideal _ = _
      rw [Finsupp.sum, map_sum, Finsupp.sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_smul, Function.comp_apply, triangular_zero]
    have hsupp := (Module.Basis.mem_span_image _).mp hx
    rw [Module.Basis.repr_linearCombination] at hsupp
    ext m
    by_contra hne
    have : f m ∈ (l.mapDomain f).support := Finsupp.mem_support_iff.mpr (by rwa [Finsupp.mapDomain_apply hf])
    exact hsupp this rfl) (by
    rintro x -
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mkₐ R P.ideal u ∈ _
    have hu : u ∈ Submodule.span R (Set.range (P.triangular b)) := by
      have := (P.triangularBasis b).mem_span u
      rwa [show (P.triangularBasis b : _ → _) = P.triangular b from funext (P.triangularBasis_apply b)] at this
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨⟨m, l⟩, rfl⟩ := hu
      by_cases hl : l = 0
      · subst hl
        rw [triangular_zero]
        exact Submodule.subset_span ⟨m, rfl⟩
      · have h0 : P.triangular b (m, l) ∈ P.ideal.restrictScalars R := by
          rw [ideal_eq_span b P]
          exact Submodule.subset_span ⟨_, hl, rfl⟩
        have : Ideal.Quotient.mkₐ R P.ideal (P.triangular b (m, l)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h0
        rw [this]
        exact zero_mem _
    | zero => rw [map_zero]; exact zero_mem _
    | add u u' _ _ hu hu' => rw [map_add]; exact add_mem hu hu'
    | smul c u _ hu => rw [map_smul]; exact Submodule.smul_mem _ _ hu)

lemma restrictedBasis_apply (m : Restricted p I) : P.restrictedBasis b m = Ideal.Quotient.mk P.ideal (mon b m.1.sort) := by
  rw [restrictedBasis, Module.Basis.mk_apply]
  rfl

include b in
/-- VII_A 5.3.3: the canonical map `j : L → U_p(L)` is injective, if `L` has a basis. -/
theorem j_injective : Function.Injective P.j := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  let f : I → Restricted p I := fun i ↦ ⟨{i}, fun k ↦ lt_of_le_of_lt (by rw [Multiset.count_singleton]; split_ifs <;> simp) hp⟩
  have hf : Function.Injective f := fun i k h ↦ Multiset.singleton_inj.mp (congrArg Subtype.val h)
  have h := (P.restrictedBasis b).linearIndependent.comp f hf
  have e : (P.restrictedBasis b : _ → _) ∘ f = fun i ↦ P.j (b i) := funext fun i ↦ by
    rw [Function.comp_apply, restrictedBasis_apply]
    change Ideal.Quotient.mk P.ideal (mon b (Multiset.sort {i})) = _
    rw [Multiset.sort_singleton, mon_cons, mon_nil, mul_one]
    rfl
  rw [e] at h
  refine (injective_iff_map_eq_zero P.j).mpr fun y hy ↦ ?_
  have hsum : Finsupp.linearCombination R (fun i ↦ P.j (b i)) (b.repr y) = P.j y := by
    conv_rhs => rw [← b.linearCombination_repr y]
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum]
    exact ((map_sum P.j _ _).trans (Finset.sum_congr rfl fun i _ ↦ P.j.map_smul _ _)).symm
  have := (linearIndependent_iff.mp h) (b.repr y) (hsum.trans hy)
  exact (LinearEquiv.map_eq_zero_iff b.repr).mp this

end Basis

section OfBasis

variable {I : Type*} (b : Module.Basis I R L)

/-- VII_A 5.3.2, uniqueness: two symbolic `p`-th powers which agree on a basis are equal. -/
theorem eq_of_basis {P P' : PStructure R p L} (h : ∀ i, P.pow (b i) = P'.pow (b i)) (x : L) : P.pow x = P'.pow x := by
  have hP0 (P : PStructure R p L) : P.pow 0 = 0 := by
    have := P.pow_smul 0 0
    rwa [zero_smul, zero_pow (Fact.out : p.Prime).ne_zero, zero_smul] at this
  have hx : x ∈ Submodule.span R (Set.range b) := b.mem_span x
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact h i
  | zero => rw [hP0, hP0]
  | add x y _ _ hx hy => rw [P.pow_add, P'.pow_add, hx, hy]
  | smul c x _ hx => rw [P.pow_smul, P'.pow_smul, hx]

variable (y : I → L) (hy : ∀ i, ad R L (y i) = (ad R L (b i)) ^ p)

/-- The map `γ` of VII_A 5.3.2, as an additive map on `L`: `γ(∑ cᵢ xᵢ) = ∑ cᵢ^p (xᵢ^p - yᵢ)`. -/
noncomputable def gamma (x : L) : UniversalEnvelopingAlgebra R L := (b.repr x).sum fun i c ↦ c ^ p • (ι R (b i) ^ p - ι R (y i))

lemma gamma_add (x x' : L) : gamma (p := p) b y (x + x') = gamma (p := p) b y x + gamma (p := p) b y x' := by
  rw [gamma, map_add]
  refine Finsupp.sum_add_index' (fun i ↦ ?_) fun i c c' ↦ ?_
  · rw [zero_pow (Fact.out : p.Prime).ne_zero, zero_smul]
  · rw [_root_.add_pow_char, add_smul]

omit [CharP R p] in
lemma gamma_smul (c : R) (x : L) : gamma (p := p) b y (c • x) = c ^ p • gamma (p := p) b y x := by
  rw [gamma, map_smul, Finsupp.sum_smul_index, gamma, Finsupp.sum, Finsupp.sum, Finset.smul_sum]
  · exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, mul_smul]
  · intro i
    rw [zero_pow (Fact.out : p.Prime).ne_zero, zero_smul]

omit [CharP R p] in
lemma gamma_basis (i : I) : gamma (p := p) b y (b i) = ι R (b i) ^ p - ι R (y i) := by
  rw [gamma, Module.Basis.repr_self, Finsupp.sum_single_index, one_pow, one_smul]
  rw [zero_pow (Fact.out : p.Prime).ne_zero, zero_smul]

include hy in
lemma gamma_commute (x : L) (u : UniversalEnvelopingAlgebra R L) : Commute (gamma (p := p) b y x) u := by
  refine commute_of_forall_ι (fun z ↦ ?_) u
  rw [gamma, Finsupp.sum]
  refine Commute.sum_left _ _ _ fun i _ ↦ Commute.smul_left ?_ _
  have h₁ : ⁅ι R (b i) ^ p, ι R z⁆ = ι R ⁅y i, z⁆ := by
    rw [← ad_apply R, ad_pow_char, ← ι_ad_pow, ← hy, ad_apply]
  have h₂ : ⁅ι R (b i) ^ p - ι R (y i), ι R z⁆ = 0 := by
    rw [sub_lie, h₁, LieHom.map_lie, sub_self]
  rw [LieRing.of_associative_ring_bracket, sub_eq_zero] at h₂
  exact h₂

/-- The element `x^p - γ(x)` is in `L`. -/
lemma exists_ι_eq (x : L) : ∃ z : L, ι R z = ι R x ^ p - gamma (p := p) b y x := by
  have hx : x ∈ Submodule.span R (Set.range b) := b.mem_span x
  have e (z z' : L) : ι R (z + z') = ι R z + ι R z' := map_add (ι R : L →ₗ⁅R⁆ UniversalEnvelopingAlgebra R L) z z'
  have e' (z z' : L) : ι R (z - z') = ι R z - ι R z' := map_sub (ι R : L →ₗ⁅R⁆ UniversalEnvelopingAlgebra R L) z z'
  have e'' (c : R) (z : L) : ι R (c • z) = c • ι R z := (ι R : L →ₗ⁅R⁆ UniversalEnvelopingAlgebra R L).map_smul c z
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨y i, by rw [gamma_basis, sub_sub_cancel]⟩
  | zero =>
    refine ⟨0, ?_⟩
    have h0 := gamma_smul (p := p) b y 0 0
    rw [zero_smul, zero_pow (Fact.out : p.Prime).ne_zero, zero_smul] at h0
    have hι : ι R (0 : L) = 0 := map_zero (ι R : L →ₗ⁅R⁆ UniversalEnvelopingAlgebra R L)
    rw [h0, hι, zero_pow (Fact.out : p.Prime).ne_zero, sub_zero]
  | add x x' _ _ hx hx' =>
    obtain ⟨z, hz⟩ := hx
    obtain ⟨z', hz'⟩ := hx'
    refine ⟨z + z' - jacobsonSum R p x x', ?_⟩
    rw [e', e, hz, hz', map_jacobsonSum, e, add_pow_char R, gamma_add]
    abel
  | smul c x _ hx =>
    obtain ⟨z, hz⟩ := hx
    exact ⟨c ^ p • z, by rw [e'', hz, e'', smul_pow, gamma_smul, smul_sub]⟩

include hy in
/-- VII_A 5.3.2, existence: let `L` be a Lie algebra with a basis `(xᵢ)`, and `(yᵢ)` a family of elements with `ad yᵢ = (ad xᵢ)^p`. There is a symbolic `p`-th
power on `L` with `xᵢ^(p) = yᵢ`. It is unique by `eq_of_basis`. -/
theorem exists_ofBasis : ∃ P : PStructure R p L, ∀ i, P.pow (b i) = y i := by
  classical
  -- the index set can be ordered
  let : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  have hinj := PBW.ι_injective b
  choose q hq using exists_ι_eq (p := p) b y
  have e (z z' : L) : ι R (z + z') = ι R z + ι R z' := map_add (ι R : L →ₗ⁅R⁆ UniversalEnvelopingAlgebra R L) z z'
  have e' (z z' : L) : ι R (z - z') = ι R z - ι R z' := map_sub (ι R : L →ₗ⁅R⁆ UniversalEnvelopingAlgebra R L) z z'
  have e'' (c : R) (z : L) : ι R (c • z) = c • ι R z := (ι R : L →ₗ⁅R⁆ UniversalEnvelopingAlgebra R L).map_smul c z
  refine ⟨{ pow := q, pow_smul := fun c x ↦ hinj ?_, ad_pow := fun x ↦ LinearMap.ext fun z ↦ hinj ?_, pow_add := fun x x' ↦ hinj ?_ }, fun i ↦ hinj ?_⟩
  · rw [hq, e'', smul_pow, gamma_smul, e'', hq, smul_sub]
  · have h₁ : ⁅gamma (p := p) b y x, ι R z⁆ = 0 := by
      rw [LieRing.of_associative_ring_bracket, sub_eq_zero]
      exact gamma_commute b y hy x _
    rw [ad_apply, LieHom.map_lie, hq, sub_lie, h₁, sub_zero, ι_ad_pow, ← ad_pow_char, ad_apply]
  · rw [hq, e, add_pow_char R, gamma_add, e', e, hq, hq, map_jacobsonSum]
    abel
  · rw [hq, gamma_basis, sub_sub_cancel]

end OfBasis

end PStructure

end LieAlgebra
