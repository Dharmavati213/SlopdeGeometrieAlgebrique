/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXVII.AdditiveSubgroupExtensions
import Mathlib.FieldTheory.Perfect


/-!
# SGA 3, Exposé XVII, 1.6 for the subgroups of `𝔾_a`: the splitting over a perfect field

Let `k` be a perfect field of characteristic `p`, and `f` a monic polynomial defining a closed
subgroup `H` of `𝔾_a`, so `f = g(T^(p^n))` (`AdditiveSubgroupExtensions`).

* `exists_eq_pow_of_perfect`: `f = h^(p^n)`, `h` with the `p^n`-th roots of the coefficients of `g`.
* `frobPowHom_bijective`: `k[Y]/(g) → k[T]/(h)`, `Y ↦ T^(p^n)`, is bijective: `T` is a polynomial
  in `T^(p^n)` modulo `h`, because `h` has a nonzero linear term (`root_mem_adjoin_pow`).
* `exists_split_of_perfect`: **1.6**. `V(h) = H_red` is an étale subgroup of `H`, and
  `H = α_{p^n} × V(h)` on points: every point of `H` is uniquely `a + b`, `a ∈ α_{p^n}`, `b ∈ V(h)`.

SGA's 1.6 is about any extension of an étale group by a radicial group over a perfect field; here
the subgroups of `𝔾_a`.
-/

open Polynomial

universe u

namespace SGA.SGA3.ExposeXVII

variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p] [PerfectRing k p]

/-- **XVII 1.6**, the polynomial: over a perfect field, `f = g(T^(p^n)) = g̃^(p^n)`, where `g̃`
has the `p^n`-th roots of the coefficients of `g`; `g̃` is monic, additive, with derivative a
nonzero constant. -/
theorem exists_eq_pow_of_perfect {f : k[X]} (hf : IsSubgroupPoly f) (hm : f.Monic) :
    ∃ (n : ℕ) (g h : k[X]), f = expand k (p ^ n) g ∧ f = h ^ p ^ n ∧ h.Monic ∧ h.coeff 1 ≠ 0 ∧
      (∀ m, h.coeff m ≠ 0 → ∃ e, m = p ^ e) ∧ derivative h = C (h.coeff 1) ∧
      g = h.map (iterateFrobenius k p n) := by
  obtain ⟨n, g, rfl, hgm, hg1, hgc, hgd⟩ := exists_eq_expand (p := p) hf hm
  let σ : k ≃+* k := iterateFrobeniusEquiv k p n
  let h := g.map σ.symm.toRingHom
  have hcoeff (m : ℕ) : h.coeff m = σ.symm (g.coeff m) := coeff_map _ _
  have hgh : g = h.map (iterateFrobenius k p n) := by
    ext m
    rw [coeff_map, hcoeff]
    exact (σ.apply_symm_apply _).symm
  have hne (m : ℕ) : h.coeff m ≠ 0 ↔ g.coeff m ≠ 0 := by
    rw [hcoeff, ne_eq, ne_eq, map_eq_zero_iff _ σ.symm.injective]
  refine ⟨n, g, h, rfl, ?_, ?_, (hne 1).2 hg1, fun m hm' ↦ hgc m ((hne m).1 hm'), ?_, hgh⟩
  · rw [← map_iterateFrobenius_expand, map_expand, ← hgh]
  · have hdeg : h.natDegree = g.natDegree :=
      natDegree_map_eq_of_injective (f := σ.symm.toRingHom) σ.symm.injective g
    rw [Monic, leadingCoeff, hdeg, hcoeff, ← leadingCoeff, hgm.leadingCoeff, map_one]
  · ext m
    rw [coeff_derivative, coeff_C]
    split_ifs with hm0
    · subst hm0
      simp
    · by_cases hc : h.coeff (m + 1) = 0
      · rw [hc, zero_mul]
      obtain ⟨e, he⟩ := hgc (m + 1) ((hne _).1 hc)
      have he0 : e ≠ 0 := by
        rintro rfl
        rw [pow_zero, Nat.add_eq_right] at he
        exact hm0 he
      rw [← Nat.cast_add_one, he, Nat.cast_pow, CharP.cast_eq_zero, zero_pow he0, mul_zero]

omit [PerfectRing k p] [CharP k p] in
/-- A polynomial with nonzero coefficients only at `1` and at multiples of `p` is
`c T + h'(T^p)`. -/
lemma eq_linear_add_expand {h : k[X]} (hc : ∀ m, h.coeff m ≠ 0 → ∃ e, m = p ^ e) :
    h = C (h.coeff 1) * X + expand k p (contract p (h - C (h.coeff 1) * X)) := by
  have hp0 : 0 < p := hp.out.pos
  ext m
  rw [coeff_add, coeff_C_mul_X, coeff_expand hp0, coeff_contract hp0.ne']
  by_cases hm : m = 1
  · subst hm
    have : ¬ p ∣ 1 := hp.out.not_dvd_one
    simp [this]
  · simp only [hm, ↓reduceIte, zero_add]
    split_ifs with hd
    · rw [Nat.div_mul_cancel hd, coeff_sub, coeff_C_mul_X]
      simp only [hm, ↓reduceIte, sub_zero]
    · by_contra hne
      obtain ⟨e, rfl⟩ := hc m hne
      rcases e with _ | e
      · exact hm (pow_zero p)
      · exact hd (dvd_pow_self p (Nat.succ_ne_zero e))

omit [PerfectRing k p] in
/-- In an algebra `A` of characteristic `p`, if `w ∈ k[z]` then `w^(p^j) ∈ k[z^(p^j)]`. -/
lemma pow_mem_adjoin {A : Type u} [CommRing A] [Algebra k A] [CharP A p] {z w : A}
    (hw : w ∈ Algebra.adjoin k {z}) (j : ℕ) : w ^ p ^ j ∈ Algebra.adjoin k {z ^ p ^ j} := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hw ⊢
  obtain ⟨P, rfl⟩ := hw
  refine ⟨P.map (iterateFrobenius k p j), ?_⟩
  change aeval (z ^ p ^ j) (P.map (iterateFrobenius k p j)) = (aeval z P) ^ p ^ j
  rw [aeval_def, eval₂_map, aeval_def,
    ← iterateFrobenius_def (R := A) p j (eval₂ (algebraMap k A) z P), hom_eval₂,
    iterateFrobenius_def (R := A) p j z]
  congr 1
  ext c
  change algebraMap k A (c ^ p ^ j) = (algebraMap k A c) ^ p ^ j
  rw [map_pow]

omit [PerfectRing k p] in
lemma degree_ne_zero_of_coeff_one {h : k[X]} (h1 : h.coeff 1 ≠ 0) : h.degree ≠ 0 := by
  intro hd
  rw [eq_C_of_degree_eq_zero hd, coeff_C] at h1
  exact h1 rfl

omit [PerfectRing k p] in
/-- If `h = c T + h'(T^p)` with `c ≠ 0`, the root of `h` is a polynomial in its `p^n`-th power. -/
lemma root_mem_adjoin_pow {h : k[X]} (h1 : h.coeff 1 ≠ 0)
    (hc : ∀ m, h.coeff m ≠ 0 → ∃ e, m = p ^ e) (n : ℕ) :
    AdjoinRoot.root h ∈ Algebra.adjoin k {AdjoinRoot.root h ^ p ^ n} := by
  have := AdjoinRoot.nontrivial h (degree_ne_zero_of_coeff_one h1)
  have : CharP (AdjoinRoot h) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  set r := AdjoinRoot.root h
  have h0 : r ∈ Algebra.adjoin k {r ^ p} := by
    have e := congrArg (aeval r) (eq_linear_add_expand (p := p) hc)
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_add, map_mul, aeval_C, aeval_X,
      expand_aeval] at e
    set h' := contract p (h - C (h.coeff 1) * X)
    have key : algebraMap k _ (h.coeff 1) * r = -aeval (r ^ p) h' := by linear_combination -e
    have hr : r = (h.coeff 1)⁻¹ • (-aeval (r ^ p) h') := by
      rw [← key, Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ h1, map_one, one_mul]
    have hmem : (h.coeff 1)⁻¹ • (-aeval (r ^ p) h') ∈ Algebra.adjoin k {r ^ p} :=
      Subalgebra.smul_mem _ (neg_mem (aeval_mem_adjoin_singleton k _)) _
    rwa [← hr] at hmem
  induction n with
  | zero =>
    rw [pow_zero, pow_one]
    exact Algebra.self_mem_adjoin_singleton k r
  | succ j ih =>
    have hstep : r ^ p ^ j ∈ Algebra.adjoin k {r ^ p ^ (j + 1)} := by
      have := pow_mem_adjoin (p := p) h0 j
      rwa [← pow_mul, ← pow_succ'] at this
    exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hstep) ih

section Iso

variable {n : ℕ} {g h : k[X]}

omit [PerfectRing k p] in
/-- `k[Y]/(g) → k[T]/(h)`, `Y ↦ T^(p^n)`, well defined since `g(T^(p^n)) = h^(p^n)`. -/
noncomputable def frobPowHom (hgh : expand k (p ^ n) g = h ^ p ^ n) :
    AdjoinRoot g →ₐ[k] AdjoinRoot h :=
  AdjoinRoot.liftAlgHom g (Algebra.ofId _ _) (AdjoinRoot.root h ^ p ^ n) (by
    change aeval _ g = 0
    rw [← expand_aeval, hgh, map_pow, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self,
      zero_pow (pow_ne_zero _ hp.out.ne_zero)])

omit [PerfectRing k p] [CharP k p] in
lemma frobPowHom_root (hgh : expand k (p ^ n) g = h ^ p ^ n) :
    frobPowHom hgh (AdjoinRoot.root g) = AdjoinRoot.root h ^ p ^ n :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

omit [PerfectRing k p] in
lemma frobPowHom_bijective (hgh : expand k (p ^ n) g = h ^ p ^ n) (hg0 : g ≠ 0) (hh0 : h ≠ 0)
    (hdeg : g.natDegree = h.natDegree) (h1 : h.coeff 1 ≠ 0)
    (hc : ∀ m, h.coeff m ≠ 0 → ∃ e, m = p ^ e) : Function.Bijective (frobPowHom hgh) := by
  have hsurj : Function.Surjective (frobPowHom hgh) := by
    have hr : AdjoinRoot.root h ∈ (frobPowHom hgh).range := by
      refine Algebra.adjoin_le ?_ (root_mem_adjoin_pow h1 hc n)
      rw [Set.singleton_subset_iff]
      exact ⟨AdjoinRoot.root g, frobPowHom_root hgh⟩
    have htop : (frobPowHom hgh).range = ⊤ := by
      rw [eq_top_iff, ← AdjoinRoot.adjoinRoot_eq_top, Algebra.adjoin_le_iff,
        Set.singleton_subset_iff]
      exact hr
    exact (AlgHom.range_eq_top _).mp htop
  let pg := AdjoinRoot.powerBasis hg0
  let ph := AdjoinRoot.powerBasis hh0
  have := pg.finite
  have := ph.finite
  have hfin : Module.finrank k (AdjoinRoot g) = Module.finrank k (AdjoinRoot h) := by
    rw [pg.finrank, ph.finrank, AdjoinRoot.powerBasis_dim, AdjoinRoot.powerBasis_dim, hdeg]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
    (f := (frobPowHom hgh).toLinearMap)).2 hsurj, hsurj⟩

end Iso

omit [PerfectRing k p] in
lemma frobPow_add (n : ℕ) (C : Type u) [CommRing C] [Algebra k C] (x y : C) :
    (x + y) ^ p ^ n = x ^ p ^ n + y ^ p ^ n := by
  have hpow : IsAdditivePoly (X ^ p ^ n : k[X]) := isAdditivePoly_of_coeff (p := p) fun m hm ↦ by
    rw [coeff_X_pow] at hm
    split_ifs at hm with h
    · exact ⟨n, h⟩
    · exact absurd rfl hm
  simpa using hpow C x y

/-- **XVII 1.6** for the subgroups of `𝔾_a`, over a perfect field `k` of characteristic `p`: let
`f` define a closed subgroup `H` of `𝔾_a`. Then `f = h^(p^n)` with `h` separable and additive, so
`V(h) = H_red` is an étale closed subgroup of `H`, and `H = α_{p^n} × V(h)`: every point `x` of `H`
is `a + b` for a unique `b ∈ V(h)`, with `a = x - b ∈ α_{p^n}`. (SGA states 1.6 for any extension of
an étale group by a radicial one.) -/
theorem exists_split_of_perfect {f : k[X]} (hf : IsSubgroupPoly f) (hm : f.Monic) :
    ∃ (n : ℕ) (h : k[X]), f = h ^ p ^ n ∧ h.Separable ∧ IsAdditivePoly h ∧
      Algebra.Etale k (AdjoinRoot h) ∧
      ∀ (C : Type u) [CommRing C] [Algebra k C] (x : C), aeval x f = 0 →
        ∃! b : C, aeval b h = 0 ∧ (x - b) ^ p ^ n = 0 := by
  obtain ⟨n, g, h, hfg, hfh, hhm, hh1, hhc, hhd, hgh⟩ := exists_eq_pow_of_perfect (p := p) hf hm
  have hadd : IsAdditivePoly h := isAdditivePoly_of_coeff (p := p) hhc
  have hsep : h.Separable := by
    rw [separable_def, hhd]
    exact ⟨0, C (h.coeff 1)⁻¹, by rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hh1, C_1]⟩
  have het : Algebra.Etale k (AdjoinRoot h) := SGA.SGA1.ExposeXI.etale_adjoinRoot hhm
    (p₁ := C (h.coeff 1)⁻¹) (p₂ := 0) (by
      rw [hhd, mul_zero, add_zero, ← C_mul, mul_inv_cancel₀ hh1, C_1])
  have hdeg : g.natDegree = h.natDegree := by
    rw [hgh]
    exact natDegree_map_eq_of_injective (iterateFrobenius k p n).injective h
  have hh0 : h ≠ 0 := hhm.ne_zero
  have hg0 : g ≠ 0 := by
    rw [hgh]
    exact (Polynomial.map_ne_zero_iff (iterateFrobenius k p n).injective).2 hh0
  have hexp : expand k (p ^ n) g = h ^ p ^ n := hfg.symm.trans hfh
  let e := AlgEquiv.ofBijective (frobPowHom hexp)
    (frobPowHom_bijective hexp hg0 hh0 hdeg hh1 hhc)
  have he (z : AdjoinRoot g) : e z = frobPowHom hexp z := rfl
  refine ⟨n, h, hfh, hsep, hadd, het, fun C _ _ x hx ↦ ?_⟩
  -- the point of `V(g)` given by `x^(p^n)`
  have hy : aeval (x ^ p ^ n) g = 0 := by rw [← expand_aeval, ← hfg, hx]
  let φ : AdjoinRoot g →ₐ[k] C :=
    AdjoinRoot.liftAlgHom g (Algebra.ofId _ _) (x ^ p ^ n) (by change aeval _ g = 0; exact hy)
  let b := φ (e.symm (AdjoinRoot.root h))
  have hb : aeval b h = 0 := by
    change aeval (φ (e.symm (AdjoinRoot.root h))) h = 0
    rw [aeval_algHom_apply, aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero,
      map_zero]
  have hbq : b ^ p ^ n = x ^ p ^ n := by
    change (φ (e.symm (AdjoinRoot.root h))) ^ p ^ n = _
    rw [← map_pow, ← map_pow, ← frobPowHom_root hexp, ← he, AlgEquiv.symm_apply_apply]
    exact AdjoinRoot.liftAlgHom_root _ _ _ _
  have hsub (u v : C) : (u - v) ^ p ^ n = u ^ p ^ n - v ^ p ^ n := by
    have := frobPow_add (k := k) (p := p) n C (u - v) v
    rw [sub_add_cancel] at this
    rw [this, add_sub_cancel_right]
  refine ⟨b, ⟨hb, by rw [hsub, hbq, sub_self]⟩, fun b' ⟨hb', hb'q⟩ ↦ ?_⟩
  -- uniqueness: `d = b' - b` is in `V(h)` and `d^(p^n) = 0`
  set d := b' - b
  have hd : aeval d h = 0 := by
    have := hadd C d b
    rwa [sub_add_cancel, hb', hb, add_zero, eq_comm] at this
  have hdq : d ^ p ^ n = 0 := by
    rw [hsub] at hb'q ⊢
    rw [hbq]
    linear_combination -hb'q
  let ψ (z : C) (hz : aeval z h = 0) : AdjoinRoot h →ₐ[k] C :=
    AdjoinRoot.liftAlgHom h (Algebra.ofId _ _) z (by change aeval _ h = 0; exact hz)
  have hcomp : (ψ d hd).comp e.toAlgHom = (ψ 0 (hadd.aeval_zero C)).comp e.toAlgHom := by
    refine AdjoinRoot.algHom_ext ?_
    change ψ d hd (e (AdjoinRoot.root g)) = ψ 0 (hadd.aeval_zero C) (e (AdjoinRoot.root g))
    rw [he, frobPowHom_root, map_pow, map_pow, AdjoinRoot.liftAlgHom_root,
      AdjoinRoot.liftAlgHom_root, hdq, zero_pow (pow_ne_zero _ hp.out.ne_zero)]
  have hψ : ψ d hd = ψ 0 (hadd.aeval_zero C) := by
    refine AlgHom.ext fun z ↦ ?_
    obtain ⟨w, rfl⟩ := e.surjective z
    exact congr($hcomp w)
  have hd0 : d = 0 := by
    have := congr($hψ (AdjoinRoot.root h))
    rwa [AdjoinRoot.liftAlgHom_root, AdjoinRoot.liftAlgHom_root] at this
  exact (sub_eq_zero.mp hd0)

end SGA.SGA3.ExposeXVII
