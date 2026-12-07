/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Coalgebra.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Compatible homomorphisms to the group algebras `(R / I ^ n)[M]`

Let `R` be a noetherian ring, complete for the topology of an ideal `I`, let `C` be a bialgebra over `R` and `M` a group. A compatible
family of homomorphisms `C → (R / I ^ n)[M]` which respect the comultiplications comes from a homomorphism `C → R[M]`.

* `finite_support_of_decomposable`: a diagonal matrix whose entries are finite sums `∑ i, b i m * c i m'` has finitely many nonzero
  entries (SGA 3 IX 7.2).
* `exists_algHom_of_compatible`: the theorem on group algebras (SGA 3 IX 7.1).
-/

open Submodule

variable {R : Type*} [CommRing R]

/-- Let `R` be noetherian and let `a : M → R` be a function such that the diagonal matrix with entries `a m` is a finite sum of products
`b i m * c i m'`. Then `a` is zero outside a finite set. -/
theorem finite_support_of_decomposable [IsNoetherianRing R] {M : Type*} [DecidableEq M] {ι : Type*} (s : Finset ι) (a : M → R)
    (b c : ι → M → R) (h : ∀ m m', (if m = m' then a m else 0) = ∑ i ∈ s, b i m * c i m') : (Function.support a).Finite := by
  let N : Submodule R (M → R) := span R (b '' s)
  have hN : N.FG := fg_span (s.finite_toSet.image b)
  have : IsNoetherian R N := isNoetherian_of_fg_of_noetherian N hN
  let g : M → (M → R) := fun m' ↦ fun m ↦ if m = m' then a m else 0
  have hg (m' : M) : g m' ∈ N := by
    have : g m' = ∑ i ∈ s, c i m' • b i := by
      ext m
      simp only [g, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [h m m']
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [this]
    exact sum_mem fun i hi ↦ N.smul_mem _ (subset_span ⟨i, hi, rfl⟩)
  have hfg : (span R (Set.range g)).FG := by
    have hle : span R (Set.range g) ≤ N := span_le.mpr (by rintro _ ⟨m, rfl⟩; exact hg m)
    have h1 := (isNoetherian_submodule.mp this) _ hle
    exact h1
  obtain ⟨t, ht, hts⟩ := (fg_span_iff_fg_span_finset_subset _).mp hfg
  classical
  by_cases hne : Nonempty M
  swap
  · have := not_nonempty_iff.mp hne
    exact Set.toFinite _
  choose! f hf using fun x (hx : x ∈ t) ↦ ht hx
  refine (t.image f).finite_toSet.subset fun m hm ↦ ?_
  by_contra hmt
  refine hm ?_
  have h1 : g m ∈ span R (t : Set (M → R)) := hts ▸ subset_span ⟨m, rfl⟩
  have h2 : ∀ x ∈ span R (t : Set (M → R)), x m = 0 := fun x hx ↦ by
    induction hx using span_induction with
    | mem x hx =>
      rw [← hf x hx]
      have : m ≠ f x := fun he ↦ hmt (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, hx, he.symm⟩))
      simp only [g, ite_eq_right this]
    | zero => rfl
    | add x y _ _ hx hy => rw [Pi.add_apply, hx, hy, add_zero]
    | smul r x _ hx => rw [Pi.smul_apply, hx, smul_zero]
  simpa [g] using h2 _ h1

namespace MonoidAlgebra

variable {M : Type*} [CommGroup M] (I : Ideal R)

/-- Elements of `R[M]` which are equal modulo all powers of `I` are equal, if `R` is separated. -/
lemma ext_of_mapRingHom [IsHausdorff I R] {f g : MonoidAlgebra R M}
    (h : ∀ n, mapRingHom M (Ideal.Quotient.mk (I ^ n)) f = mapRingHom M (Ideal.Quotient.mk (I ^ n)) g) : f = g := by
  ext m
  rw [← sub_eq_zero]
  refine IsHausdorff.haus (I := I) inferInstance _ fun n ↦ ?_
  have h1 := congr(($(h n)).coeff m)
  rw [coeff_mapRingHom, coeff_mapRingHom, Ideal.Quotient.eq] at h1
  rw [SModEq.zero]
  simpa using h1

end MonoidAlgebra

/-- In a complete ring, a compatible sequence of elements of the rings `R / I ^ n` comes from an element of `R`. -/
lemma exists_of_compatible (I : Ideal R) [IsPrecomplete I R] (a : ∀ n, R ⧸ I ^ n)
    (ha : ∀ n, Ideal.Quotient.factor (Ideal.pow_le_pow_right n.le_succ) (a (n + 1)) = a n) :
    ∃ x : R, ∀ n, Ideal.Quotient.mk (I ^ n) x = a n := by
  choose r hr using fun n ↦ Ideal.Quotient.mk_surjective (a n)
  have hstep (n : ℕ) : r (n + 1) - r n ∈ I ^ n := by
    rw [← Ideal.Quotient.eq, hr, ← ha n, ← hr (n + 1), Ideal.Quotient.factor_mk]
  have hle {m n : ℕ} (hmn : m ≤ n) : r m ≡ r n [SMOD (I ^ m • ⊤ : Submodule R R)] := by
    rw [SModEq.sub_mem]
    have : r n - r m ∈ I ^ m := by
      induction n, hmn using Nat.le_induction with
      | base => simp
      | succ n hmn ih =>
        have := (I ^ m).add_mem (Ideal.pow_le_pow_right hmn (hstep n)) ih
        rwa [sub_add_sub_cancel] at this
    simpa using (I ^ m).neg_mem this
  obtain ⟨x, hx⟩ := IsPrecomplete.prec (I := I) inferInstance hle
  refine ⟨x, fun n ↦ ?_⟩
  have := hx n
  rw [SModEq.sub_mem] at this
  rw [← hr n, eq_comm, Ideal.Quotient.eq]
  simpa using this

/-- Elements of a separated ring which are equal modulo all powers of `I` are equal. -/
lemma eq_of_forall_mk_eq (I : Ideal R) [IsHausdorff I R] {x y : R}
    (h : ∀ n, Ideal.Quotient.mk (I ^ n) x = Ideal.Quotient.mk (I ^ n) y) : x = y := by
  rw [← sub_eq_zero]
  refine IsHausdorff.haus (I := I) inferInstance _ fun n ↦ ?_
  have h1 := h n
  rw [Ideal.Quotient.eq] at h1
  rw [SModEq.zero]
  simpa using h1

/-- Let `R` be noetherian and complete for the topology of `I`. A compatible family of homomorphisms `C → (R / I ^ n)[M]` which respect the
comultiplications comes from a homomorphism `C → R[M]` (SGA 3 IX 7.1 for group algebras). The second hypothesis says that the coefficient of
`(m, m')` in the image of `Δ(c)` is the coefficient of `m` in the image of `c` if `m = m'`, and zero otherwise. -/
theorem exists_algHom_of_compatible (I : Ideal R) [IsNoetherianRing R] [IsAdicComplete I R] {M : Type*} [CommGroup M] [DecidableEq M]
    {C : Type*} [CommRing C] [Algebra R C] [Coalgebra R C] (φ : ∀ n, C →ₐ[R] MonoidAlgebra (R ⧸ I ^ n) M)
    (hcomp : ∀ n c m, Ideal.Quotient.factor (Ideal.pow_le_pow_right n.le_succ) ((φ (n + 1) c).coeff m) = (φ n c).coeff m)
    (hcomul : ∀ n c (r : Coalgebra.Repr R c (C × C)) (m m' : M), (if m = m' then (φ n c).coeff m else 0) =
      ∑ i ∈ r.index, (φ n (r.left i)).coeff m * (φ n (r.right i)).coeff m') :
    ∃ Φ : C →ₐ[R] MonoidAlgebra R M, ∀ n c, MonoidAlgebra.mapRingHom M (Ideal.Quotient.mk (I ^ n)) (Φ c) = φ n c := by
  choose a ha using fun (c : C) (m : M) ↦ exists_of_compatible I (fun n ↦ (φ n c).coeff m) (fun n ↦ hcomp n c m)
  have hfin (c : C) : (Function.support (a c)).Finite := by
    let r := Coalgebra.Repr.arbitrary R c
    refine finite_support_of_decomposable r.index (a c) (fun i ↦ a (r.left i)) (fun i ↦ a (r.right i)) fun m m' ↦ ?_
    refine eq_of_forall_mk_eq I fun n ↦ ?_
    rw [map_sum]
    simp only [map_mul, ha]
    rw [← hcomul n c r m m']
    split_ifs
    · exact ha c m n
    · exact map_zero _
  let Φ (c : C) : MonoidAlgebra R M := .ofCoeff (Finsupp.ofSupportFinite (a c) (hfin c))
  have hΦ (n : ℕ) (c : C) : MonoidAlgebra.mapRingHom M (Ideal.Quotient.mk (I ^ n)) (Φ c) = φ n c := by
    ext m
    rw [MonoidAlgebra.coeff_mapRingHom]
    exact ha c m n
  refine ⟨{ toFun := Φ, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_, commutes' := ?_ }, hΦ⟩
  · exact MonoidAlgebra.ext_of_mapRingHom I fun n ↦ by rw [hΦ, map_one, map_one]
  · exact fun x y ↦ MonoidAlgebra.ext_of_mapRingHom I fun n ↦ by rw [hΦ, map_mul, map_mul, hΦ, hΦ]
  · exact MonoidAlgebra.ext_of_mapRingHom I fun n ↦ by rw [hΦ, map_zero, map_zero]
  · exact fun x y ↦ MonoidAlgebra.ext_of_mapRingHom I fun n ↦ by rw [hΦ, map_add, map_add, hΦ, hΦ]
  · refine fun x ↦ MonoidAlgebra.ext_of_mapRingHom I fun n ↦ ?_
    rw [hΦ, AlgHom.commutes]
    ext m
    simp
