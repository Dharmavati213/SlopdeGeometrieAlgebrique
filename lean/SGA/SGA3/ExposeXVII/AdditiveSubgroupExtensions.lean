/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXVII.SubgroupsOfAdditiveGroup
import Mathlib.Algebra.Polynomial.Expand
import SGA.SGA1.ExposeXI.Kummer
import Mathlib.RingTheory.AdjoinRoot


/-!
# SGA 3, Exposé XVII, 1.5 (iii): subgroups of `𝔾_a` are extensions of étale groups by `α_{p^n}`

Over a field `k` of characteristic `p`, let the monic polynomial `f` define a closed subgroup `H`
of `𝔾_a` (`SubgroupsOfAdditiveGroup`: `f` is additive, with only the powers `T^(p^i)`).

* `exists_eq_expand`: `f = g(T^(p^n))` with `g` monic, additive, and `g'` a nonzero constant.
* `exists_extension_etale`: **1.5 (iii)**. `k[T]/(g)` is étale (`V(g)` is a twisted constant
  group, by SGA 1 XI's `etale_adjoinRoot`), and on points, `x ↦ x^(p^n)` is a homomorphism
  `H → V(g)` with kernel `α_{p^n}`.

* `exists_extension_free`: `k[T]/(f)` is free of rank `p^n` over `k[T]/(g)`, so `H → V(g)` is
  faithfully flat (`k[T]/(g(T^q)) ≅ (k[Y]/(g))[X]/(X^q - Y)`, `expandEquiv`).

* `exists_extension_card`: over an algebraically closed field, `V(g)` has `p^r` points, an additive
  group: a twisted `(ℤ/p)^r`.

1.6 (the extension splits over a perfect field) is in `AdditiveSubgroupSplitting`.
-/

open Polynomial

universe u

namespace SGA.SGA3.ExposeXVII

variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]

omit [CharP k p] in
/-- A polynomial whose nonzero coefficients sit at powers of `p` (in characteristic `p`) is
additive. -/
lemma isAdditivePoly_of_coeff [CharP k p] {g : k[X]}
    (h : ∀ m, g.coeff m ≠ 0 → ∃ e, m = p ^ e) : IsAdditivePoly g := by
  refine isAdditivePoly_of_choose ?_ fun m i hi him ↦ ?_
  · by_contra h0
    obtain ⟨e, he⟩ := h 0 h0
    exact (pow_pos hp.out.pos e).ne' he.symm
  · by_cases hc : g.coeff m = 0
    · rw [hc, mul_zero]
    obtain ⟨e, rfl⟩ := h m hc
    rw [(CharP.cast_eq_zero_iff k p _).mpr (hp.out.dvd_choose_pow hi.ne' him.ne), zero_mul]

/-- **XVII 1.5 (iii)**, the polynomial: in characteristic `p`, a monic polynomial `f` which defines
a closed subgroup of `𝔾_a` is `g(T^(p^n))`, where `g` is monic and additive, and the derivative of
`g` is a nonzero constant (`g` is separable). -/
theorem exists_eq_expand {f : k[X]} (hf : IsSubgroupPoly f) (hm : f.Monic) :
    ∃ (n : ℕ) (g : k[X]), f = expand k (p ^ n) g ∧ g.Monic ∧ g.coeff 1 ≠ 0 ∧
      (∀ m, g.coeff m ≠ 0 → ∃ e, m = p ^ e) ∧ derivative g = C (g.coeff 1) := by
  have hpow {m : ℕ} (hc : f.coeff m ≠ 0) : ∃ e, m = p ^ e :=
    exists_pow_of_coeff_ne_zero (p := p) hf hm hc
  have hex : ∃ e, f.coeff (p ^ e) ≠ 0 := by
    obtain ⟨e, he⟩ := hpow (m := f.natDegree) (by rw [hm.coeff_natDegree]; exact one_ne_zero)
    exact ⟨e, he ▸ by rw [hm.coeff_natDegree]; exact one_ne_zero⟩
  classical
  let n := Nat.find hex
  have hn : f.coeff (p ^ n) ≠ 0 := Nat.find_spec hex
  have hmin (e : ℕ) (he : f.coeff (p ^ e) ≠ 0) : n ≤ e := Nat.find_min' hex he
  have hq : 0 < p ^ n := pow_pos hp.out.pos n
  let g := contract (p ^ n) f
  have hfg : f = expand k (p ^ n) g := by
    ext m
    rw [coeff_expand hq, coeff_contract hq.ne']
    split_ifs with hd
    · rw [Nat.div_mul_cancel hd]
    · by_contra hc
      obtain ⟨e, rfl⟩ := hpow hc
      exact hd (pow_dvd_pow p (hmin e hc))
  have hg (m : ℕ) (hc : g.coeff m ≠ 0) : ∃ e, m = p ^ e := by
    rw [coeff_contract hq.ne'] at hc
    obtain ⟨e, he⟩ := hpow hc
    have hne : n ≤ e := hmin e (he ▸ hc)
    refine ⟨e - n, ?_⟩
    have h1 : p ^ e = p ^ (e - n) * p ^ n := by rw [← pow_add, Nat.sub_add_cancel hne]
    rw [h1] at he
    exact Nat.eq_of_mul_eq_mul_right hq he
  refine ⟨n, g, hfg, (monic_expand_iff hq).mp (hfg ▸ hm), ?_, hg, ?_⟩
  · rw [coeff_contract hq.ne', one_mul]
    exact hn
  · ext m
    rw [coeff_derivative, coeff_C]
    split_ifs with hm0
    · subst hm0
      simp
    · by_cases hc : g.coeff (m + 1) = 0
      · rw [hc, zero_mul]
      obtain ⟨e, he⟩ := hg (m + 1) hc
      have he0 : e ≠ 0 := by
        rintro rfl
        rw [pow_zero, Nat.add_eq_right] at he
        exact hm0 he
      rw [← Nat.cast_add_one, he, Nat.cast_pow, CharP.cast_eq_zero, zero_pow he0, mul_zero]

/-- **XVII 1.5 (iii)**, in characteristic `p`: let the monic polynomial `f` define a closed subgroup
`H` of `𝔾_a`. Then `f = g(T^(p^n))`, where `V(g)` is étale (a twisted constant group, `g`
additive), and on points `x ↦ x^(p^n)` is a homomorphism `H → V(g)` whose kernel is `α_{p^n}`:
an extension of an étale group by `α_{p^n}` (SGA: the twisted constant group is `(ℤ/p)^r`). Not
proved here: that `H → V(g)` is faithfully flat (`k[T]/(f)` is free over `k[T]/(g)`), and that the
extension splits when `k` is perfect. -/
theorem exists_extension_etale {f : k[X]} (hf : IsSubgroupPoly f) (hm : f.Monic) :
    ∃ (n : ℕ) (g : k[X]), f = expand k (p ^ n) g ∧ g.Monic ∧ IsAdditivePoly g ∧
      Algebra.Etale k (AdjoinRoot g) ∧
      (∀ (C : Type u) [CommRing C] [Algebra k C] (x y : C),
        (x + y) ^ p ^ n = x ^ p ^ n + y ^ p ^ n) ∧
      (∀ (C : Type u) [CommRing C] [Algebra k C] (x : C), aeval x f = 0 → aeval (x ^ p ^ n) g = 0) ∧
      (∀ (C : Type u) [CommRing C] [Algebra k C] (x : C), x ^ p ^ n = 0 → aeval x f = 0) := by
  obtain ⟨n, g, rfl, hgm, hg1, hgc, hgd⟩ := exists_eq_expand (p := p) hf hm
  have hadd : IsAdditivePoly g := isAdditivePoly_of_coeff (p := p) hgc
  have hpow : IsAdditivePoly (X ^ p ^ n : k[X]) := isAdditivePoly_of_coeff (p := p) fun m hm ↦ by
    rw [coeff_X_pow] at hm
    split_ifs at hm with h
    · exact ⟨n, h⟩
    · exact absurd rfl hm
  have het : Algebra.Etale k (AdjoinRoot g) := SGA.SGA1.ExposeXI.etale_adjoinRoot hgm
    (p₁ := C (g.coeff 1)⁻¹) (p₂ := 0) (by
      rw [hgd, mul_zero, add_zero, ← C_mul, mul_inv_cancel₀ hg1, C_1])
  refine ⟨n, g, rfl, hgm, hadd, het, fun C _ _ x y ↦ ?_,
    fun C _ _ x hx ↦ ?_, fun C _ _ x hx ↦ ?_⟩
  · simpa using hpow C x y
  · rwa [expand_aeval] at hx
  · rw [expand_aeval, hx]
    exact hadd.aeval_zero C

section Flat

variable (g : k[X]) (q : ℕ)

/-- `k[T]/(g(T^q))` as an algebra over `k[Y]/(g)`, through `Y ↦ T^q`. -/
@[instance_reducible]
noncomputable def expandAlgebra : Algebra (AdjoinRoot g) (AdjoinRoot (expand k q g)) :=
  (AdjoinRoot.lift (algebraMap k _) (AdjoinRoot.root (expand k q g) ^ q) (by
    rw [← aeval_def, ← expand_aeval, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])).toAlgebra

attribute [local instance] expandAlgebra

lemma algebraMap_root : algebraMap (AdjoinRoot g) (AdjoinRoot (expand k q g)) (AdjoinRoot.root g) =
    AdjoinRoot.root (expand k q g) ^ q :=
  AdjoinRoot.lift_root _

instance : IsScalarTower k (AdjoinRoot g) (AdjoinRoot (expand k q g)) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ (AdjoinRoot.lift_of _).symm

/-- The polynomial `X^q - Y` over `k[Y]/(g)`. -/
noncomputable abbrev relPoly : (AdjoinRoot g)[X] := X ^ q - C (AdjoinRoot.root g)

/-- `k[Y]/(g)[X]/(X^q - Y) → k[T]/(g(T^q))`, `X ↦ T`. -/
noncomputable def toExpand : AdjoinRoot (relPoly g q) →ₐ[AdjoinRoot g] AdjoinRoot (expand k q g) :=
  AdjoinRoot.liftAlgHom (relPoly g q) (Algebra.ofId _ _) (AdjoinRoot.root _) (by
    change aeval _ (relPoly g q) = 0
    rw [map_sub, map_pow, aeval_X, aeval_C, algebraMap_root, sub_self])

lemma root_pow_rel : AdjoinRoot.root (relPoly g q) ^ q =
    algebraMap (AdjoinRoot g) (AdjoinRoot (relPoly g q)) (AdjoinRoot.root g) := by
  have h := AdjoinRoot.eval₂_root (relPoly g q)
  rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h
  exact h

/-- `k[T]/(g(T^q)) → k[Y]/(g)[X]/(X^q - Y)`, `T ↦ X`. -/
noncomputable def ofExpand : AdjoinRoot (expand k q g) →ₐ[k] AdjoinRoot (relPoly g q) :=
  AdjoinRoot.liftAlgHom (expand k q g) (Algebra.ofId _ _) (AdjoinRoot.root _) (by
    change aeval _ (expand k q g) = 0
    rw [expand_aeval, root_pow_rel, aeval_algebraMap_apply, AdjoinRoot.aeval_eq,
      AdjoinRoot.mk_self, map_zero])

lemma ofExpand_algebraMap (a : AdjoinRoot g) :
    ofExpand g q (algebraMap (AdjoinRoot g) _ a) = algebraMap (AdjoinRoot g) _ a := by
  have h : (ofExpand g q).comp (IsScalarTower.toAlgHom k (AdjoinRoot g) _) =
      IsScalarTower.toAlgHom k (AdjoinRoot g) (AdjoinRoot (relPoly g q)) := by
    refine AdjoinRoot.algHom_ext ?_
    change ofExpand g q (algebraMap (AdjoinRoot g) _ (AdjoinRoot.root g)) =
      algebraMap (AdjoinRoot g) _ (AdjoinRoot.root g)
    rw [algebraMap_root, map_pow, ofExpand, AdjoinRoot.liftAlgHom_root, root_pow_rel]
  exact congr($h a)

/-- `k[T]/(g(T^q)) ≅ k[Y]/(g)[X]/(X^q - Y)` over `k[Y]/(g)`. -/
noncomputable def expandEquiv :
    AdjoinRoot (relPoly g q) ≃ₐ[AdjoinRoot g] AdjoinRoot (expand k q g) :=
  AlgEquiv.ofAlgHom (toExpand g q)
    { ofExpand g q with commutes' := ofExpand_algebraMap g q }
    (AlgHom.restrictScalars_injective k (AdjoinRoot.algHom_ext (by
      change toExpand g q (ofExpand g q (AdjoinRoot.root _)) = AdjoinRoot.root _
      rw [ofExpand, AdjoinRoot.liftAlgHom_root, toExpand, AdjoinRoot.liftAlgHom_root])))
    (AdjoinRoot.algHom_ext (by
      change ofExpand g q (toExpand g q (AdjoinRoot.root _)) = AdjoinRoot.root _
      rw [toExpand, AdjoinRoot.liftAlgHom_root, ofExpand, AdjoinRoot.liftAlgHom_root]))

/-- `k[T]/(g(T^q))` is free of rank `q` over `k[Y]/(g)`, through `Y ↦ T^q`: the homomorphism
`V(g(T^q)) → V(g)`, `x ↦ x^q`, is finite and locally free. -/
theorem nonempty_basis_expand (hq : 0 < q) (hg : g.degree ≠ 0) :
    Nonempty (Module.Basis (Fin q) (AdjoinRoot g) (AdjoinRoot (expand k q g))) := by
  have := AdjoinRoot.nontrivial g hg
  have hm : (relPoly g q).Monic := monic_X_pow_sub_C _ hq.ne'
  let pb := AdjoinRoot.powerBasis' hm
  have hdim : pb.dim = q := by
    rw [AdjoinRoot.powerBasis'_dim, natDegree_X_pow_sub_C]
  exact ⟨(pb.basis.reindex (finCongr hdim)).map (expandEquiv g q).toLinearEquiv⟩

variable {g q}

/-- **XVII 1.5 (iii)**, flatness: with `f = g(T^(p^n))` as in `exists_extension_etale`, `k[T]/(f)`
is free of rank `p^n` over `k[T]/(g)`, through `T ↦ T^(p^n)`. So `H → V(g)` is finite and locally
free, hence faithfully flat, and `H` is an extension of the étale group `V(g)` by its kernel
`α_{p^n}`. -/
theorem exists_extension_free {f : k[X]} (hf : IsSubgroupPoly f) (hm : f.Monic) :
    ∃ (n : ℕ) (g : k[X]), f = expand k (p ^ n) g ∧ Algebra.Etale k (AdjoinRoot g) ∧
      Nonempty (Module.Basis (Fin (p ^ n)) (AdjoinRoot g) (AdjoinRoot (expand k (p ^ n) g))) := by
  obtain ⟨n, g, rfl, hgm, hg1, hgc, hgd⟩ := exists_eq_expand (p := p) hf hm
  have het : Algebra.Etale k (AdjoinRoot g) := SGA.SGA1.ExposeXI.etale_adjoinRoot hgm
    (p₁ := C (g.coeff 1)⁻¹) (p₂ := 0) (by
      rw [hgd, mul_zero, add_zero, ← C_mul, mul_inv_cancel₀ hg1, C_1])
  have hdeg : g.degree ≠ 0 := by
    intro h
    rw [eq_C_of_degree_eq_zero h, coeff_C] at hg1
    exact hg1 rfl
  exact ⟨n, g, rfl, het, nonempty_basis_expand g (p ^ n) (pow_pos hp.out.pos n) hdeg⟩

end Flat

/-- **XVII 1.5 (iii)**, the étale quotient is a twisted `(ℤ/p)^r`: with `f = g(T^(p^n))` as in
`exists_extension_etale`, over an algebraically closed field `K` the points of `V(g)` are an
additive subgroup of `K` with `p^r` elements (so an elementary abelian `p`-group, `(ℤ/p)^r`). -/
theorem exists_extension_card {f : k[X]} (hf : IsSubgroupPoly f) (hm : f.Monic) :
    ∃ (n : ℕ) (g : k[X]), f = expand k (p ^ n) g ∧
      ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K], (∃ r,
        Fintype.card (g.rootSet K) = p ^ r) ∧
        ∀ x ∈ g.rootSet K, ∀ y ∈ g.rootSet K, x + y ∈ g.rootSet K := by
  obtain ⟨n, g, rfl, hgm, hg1, hgc, hgd⟩ := exists_eq_expand (p := p) hf hm
  have hadd : IsAdditivePoly g := isAdditivePoly_of_coeff (p := p) hgc
  have hsep : g.Separable := by
    rw [separable_def, hgd]
    exact ⟨0, C (g.coeff 1)⁻¹, by rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hg1, C_1]⟩
  refine ⟨n, g, rfl, fun K _ _ _ ↦ ⟨?_, fun x hx y hy ↦ ?_⟩⟩
  · obtain ⟨r, hr⟩ := hgc g.natDegree (by rw [hgm.coeff_natDegree]; exact one_ne_zero)
    refine ⟨r, ?_⟩
    rw [card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _), hr]
  · rw [mem_rootSet] at hx hy ⊢
    exact ⟨hx.1, by rw [hadd K x y, hx.2, hy.2, add_zero]⟩

end SGA.SGA3.ExposeXVII
