/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Lie.Engel
import Mathlib.Algebra.Lie.Weights.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import SGA.SGA3.ExposeXIII.NilSubalgebras

/-!
# SGA 3, Exposé XIII, 4.4–4.6: Cartan subalgebras over an infinite field

Let `L` be a Lie algebra of finite dimension over an infinite field `K`.

* 4.5: let a nilpotent Lie algebra act on a space `V` of finite dimension. If no element acts by an
  injective map, some nonzero vector is killed by the whole algebra (`exists_ne_zero_lie_eq_zero`).
* 4.4: the conditions (i) to (iii) on a Lie subalgebra. SGA's Cartan subalgebras are those with (i)
  (`IsCartan`). mathlib's Cartan subalgebras are those with (iii).
* 4.6: a regular element is in exactly one Cartan subalgebra. An element `a` of a Cartan subalgebra `D` is
  regular iff `ad(a)` is injective on `L / D`.

SGA reduces 4.5 to an algebraically closed field. Here there is a direct proof: take an element whose
nilspace on `V` is as small as possible.
-/

open Polynomial Module

namespace SGA.SGA3.ExposeXIII

section Linear

variable {K : Type*} [Field K] [Infinite K] {W Q : Type*} [AddCommGroup W] [Module K W] [Module.Finite K W]
  [AddCommGroup Q] [Module K Q] [Module.Finite K Q]

/-- If `a + b` is not nilpotent and `a'` is injective, there is a `t` such that `a + t b` is not nilpotent and
`a' + t b'` is injective. -/
lemma exists_not_isNilpotent_injective (a b : End K W) (a' b' : End K Q) (h : ¬ IsNilpotent (a + b))
    (h' : Function.Injective a') :
    ∃ t : K, ¬ IsNilpotent (a + t • b) ∧ Function.Injective (a' + t • b') := by
  classical
  let β := finBasis K W
  let β' := finBasis K Q
  let A := LinearMap.toMatrix β β a
  let B := LinearMap.toMatrix β β b
  let A' := LinearMap.toMatrix β' β' a'
  let B' := LinearMap.toMatrix β' β' b'
  let χ : K[X][X] := (A.map C + (X : K[X]) • B.map C).charpoly
  let q : K[X] := (A'.map C + (X : K[X]) • B'.map C).det
  have hmap {n : ℕ} (P P' : Matrix (Fin n) (Fin n) K) (t : K) :
      (P.map C + (X : K[X]) • P'.map C).map (evalRingHom t) = P + t • P' := by
    ext i j
    simpa using mul_comm _ _
  have hχ (t : K) : χ.map (evalRingHom t) = (a + t • b).charpoly := by
    rw [← Matrix.charpoly_map, hmap, ← LinearMap.charpoly_toMatrix (a + t • b) β, map_add, map_smul]
  have hq (t : K) : q.eval t = LinearMap.det (a' + t • b') := by
    rw [← coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply, hmap,
      ← LinearMap.det_toMatrix β' (a' + t • b'), map_add, map_smul]
  have hnil (c : End K W) : IsNilpotent c ↔ ∀ i < finrank K W, c.charpoly.coeff i = 0 := by
    rw [LinearMap.isNilpotent_iff_charpoly]
    constructor
    · intro hc i hi
      rw [hc, coeff_X_pow, if_neg hi.ne]
    · intro hc
      have hd : c.charpoly.natDegree = finrank K W := c.charpoly_natDegree
      ext i
      rw [coeff_X_pow]
      rcases lt_trichotomy i (finrank K W) with hi | hi | hi
      · rw [hc i hi, if_neg hi.ne]
      · rw [hi, if_pos rfl, ← hd]
        exact c.charpoly_monic
      · rw [if_neg hi.ne', coeff_eq_zero_of_natDegree_lt (hd ▸ hi)]
  obtain ⟨i, hi, hne⟩ : ∃ i, i < finrank K W ∧ (a + b).charpoly.coeff i ≠ 0 := by
    rw [hnil] at h
    push Not at h
    exact h
  have hp : χ.coeff i ≠ 0 := by
    intro h0
    refine hne ?_
    have h1 := hχ 1
    rw [one_smul] at h1
    rw [← h1, coeff_map, h0, map_zero]
  have hq0 : q ≠ 0 := by
    intro h0
    have h1 := hq 0
    rw [h0, eval_zero, zero_smul, add_zero] at h1
    have hu : IsUnit a' := (Module.End.isUnit_iff a').mpr
      ⟨h', LinearMap.injective_iff_surjective.mp h'⟩
    exact ((LinearMap.isUnit_iff_isUnit_det a').mp hu).ne_zero h1.symm
  obtain ⟨t, ht⟩ : ∃ t : K, (χ.coeff i * q).eval t ≠ 0 := by
    by_contra hall
    push Not at hall
    exact mul_ne_zero hp hq0 (Polynomial.funext fun t ↦ by rw [hall t, eval_zero])
  rw [eval_mul] at ht
  refine ⟨t, fun hc ↦ left_ne_zero_of_mul ht ?_, ?_⟩
  · have h1 := (hnil _).mp hc i hi
    rw [← hχ, coeff_map] at h1
    exact h1
  · have h1 : LinearMap.det (a' + t • b') ≠ 0 := by
      rw [← hq]
      exact right_ne_zero_of_mul ht
    have hu : IsUnit (a' + t • b') := (LinearMap.isUnit_iff_isUnit_det _).mpr (Ne.isUnit h1)
    exact ((Module.End.isUnit_iff _).mp hu).injective

end Linear

section Engel

variable {K : Type*} [Field K] [Infinite K] {D V : Type*} [LieRing D] [LieAlgebra K D]
  [AddCommGroup V] [Module K V] [LieRingModule D V] [LieModule K D V] [Module.Finite K V]

/-- XIII.4.5: let `D` be a nilpotent Lie algebra over an infinite field, which acts on a space `V` of finite
dimension. If no element of `D` acts by an injective map, there is a nonzero vector that is killed by `D`. -/
theorem exists_ne_zero_lie_eq_zero [LieRing.IsNilpotent D]
    (h : ∀ x : D, ¬ Function.Injective (LieModule.toEnd K D V x)) :
    ∃ v : V, v ≠ 0 ∧ ∀ x : D, ⁅x, v⁆ = 0 := by
  -- an element `x` with the smallest nilspace `W`
  obtain ⟨x, hx⟩ : ∃ x : D, ∀ y : D, finrank K (LieModule.genWeightSpaceOf V (0 : K) x) ≤
      finrank K (LieModule.genWeightSpaceOf V (0 : K) y) := by
    obtain ⟨n, ⟨x, rfl⟩, hn⟩ := WellFounded.has_min (wellFounded_lt (α := ℕ))
      (Set.range fun x : D ↦ finrank K (LieModule.genWeightSpaceOf V (0 : K) x)) ⟨_, 0, rfl⟩
    exact ⟨x, fun y ↦ not_lt.mp (hn _ ⟨y, rfl⟩)⟩
  let W : LieSubmodule K D V := LieModule.genWeightSpaceOf V (0 : K) x
  have hmem (y : D) (v : V) : v ∈ LieModule.genWeightSpaceOf V (0 : K) y ↔
      ∃ n : ℕ, ((LieModule.toEnd K D V y) ^ n) v = 0 := by
    rw [LieModule.mem_genWeightSpaceOf, zero_smul, sub_zero]
  have hQpow (y : D) (n : ℕ) (v : V) : ((LieModule.toEnd K D (V ⧸ W) y) ^ n)
      (LieSubmodule.Quotient.mk v) = LieSubmodule.Quotient.mk (((LieModule.toEnd K D V y) ^ n) v) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
      rfl
  have hWpow (y : D) (n : ℕ) (w : W) : (((LieModule.toEnd K D W y) ^ n) w : V) =
      ((LieModule.toEnd K D V y) ^ n) w := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
      rfl
  have hQ : Function.Injective (LieModule.toEnd K D (V ⧸ W) x) := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨v, rfl⟩ := LieSubmodule.Quotient.surjective_mk' W q
    have h1 : ⁅x, v⁆ ∈ W := (LieSubmodule.Quotient.mk_eq_zero (N := W)).mp hq
    obtain ⟨n, hn⟩ := (hmem x _).mp h1
    refine (LieSubmodule.Quotient.mk_eq_zero (N := W)).mpr ((hmem x v).mpr ⟨n + 1, ?_⟩)
    rw [pow_succ, Module.End.mul_apply]
    exact hn
  -- all elements are nilpotent on `W`
  have hWn : ∀ y : D, IsNilpotent (LieModule.toEnd K D W y) := by
    intro y
    by_contra hy
    obtain ⟨t, ht, ht'⟩ := exists_not_isNilpotent_injective (LieModule.toEnd K D W x)
      (LieModule.toEnd K D W (y - x)) (LieModule.toEnd K D (V ⧸ W) x)
      (LieModule.toEnd K D (V ⧸ W) (y - x)) (by rwa [← map_add, add_sub_cancel]) hQ
    let z : D := x + t • (y - x)
    have hz : ¬ IsNilpotent (LieModule.toEnd K D W z) := by
      rw [map_add, map_smul]
      exact ht
    have hz' : Function.Injective (LieModule.toEnd K D (V ⧸ W) z) := by
      rw [map_add, map_smul]
      exact ht'
    have hle : LieModule.genWeightSpaceOf V (0 : K) z ≤ W := by
      intro v hv
      obtain ⟨n, hn⟩ := (hmem z v).mp hv
      have h1 : ((LieModule.toEnd K D (V ⧸ W) z) ^ n) (LieSubmodule.Quotient.mk v) = 0 := by
        rw [hQpow, hn]
        rfl
      have h2 : Function.Injective ((LieModule.toEnd K D (V ⧸ W) z) ^ n) := by
        rw [Module.End.coe_pow]
        exact hz'.iterate n
      exact (LieSubmodule.Quotient.mk_eq_zero (N := W)).mp (h2 (h1.trans (map_zero _).symm))
    have hne : (LieModule.genWeightSpaceOf V (0 : K) z : Submodule K V) ≠ W := by
      intro heq
      refine hz ?_
      rw [LinearMap.isNilpotent_iff_charpoly, LinearMap.charpoly_eq_X_pow_iff]
      intro w
      have hw : (w : V) ∈ LieModule.genWeightSpaceOf V (0 : K) z := by
        change (w : V) ∈ (LieModule.genWeightSpaceOf V (0 : K) z : Submodule K V)
        rw [heq]
        exact w.2
      obtain ⟨n, hn⟩ := (hmem z w).mp hw
      exact ⟨n, Subtype.ext ((hWpow z n w).trans hn)⟩
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
      (show (LieModule.genWeightSpaceOf V (0 : K) z : Submodule K V) ≤ W from hle) hne)
    exact absurd (hx z) (not_le.mpr hlt)
  -- `W` is not zero, because `x` is not injective
  have hW : Nontrivial W := by
    by_contra hW
    rw [not_nontrivial_iff_subsingleton] at hW
    refine h x ?_
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv' : v ∈ W := (hmem x v).mpr ⟨1, by rw [pow_one]; exact hv⟩
    exact congrArg Subtype.val (Subsingleton.elim (⟨v, hv'⟩ : W) 0)
  have hN : LieModule.IsNilpotent D W := (LieModule.isNilpotent_iff_forall' (R := K)).mpr hWn
  have := LieModule.nontrivial_max_triv_of_isNilpotent K D W
  obtain ⟨w, hw⟩ := exists_ne (0 : LieModule.maxTrivSubmodule K D W)
  refine ⟨(w.1 : V), fun h0 ↦ hw (Subtype.ext (Subtype.ext h0)), fun y ↦ ?_⟩
  exact congrArg Subtype.val (w.2 y)

end Engel

section Cartan

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- The map `ad(a)` is injective on `L / D`, for an element `a` of `D`. -/
def AdInjective (D : LieSubalgebra K L) (a : L) : Prop := ∀ x : L, ⁅a, x⁆ ∈ D → x ∈ D

/-- XIII.4.4, (ii) ⇒ (ii bis): `ad(a)` is injective on `L / Nil(a, L)`. -/
theorem adInjective_nil (a : L) : AdInjective (nil K a) a := by
  intro x hx
  rw [mem_nil_iff] at hx ⊢
  obtain ⟨n, hn⟩ := hx
  exact ⟨n + 1, by rw [pow_succ, Module.End.mul_apply]; exact hn⟩

/-- XIII.4.4, (ii bis) ⇒ (ii): if `D` is nilpotent, `a` is in `D`, and `ad(a)` is injective on `L / D`, then
`D = Nil(a, L)`. -/
theorem eq_nil_of_adInjective {D : LieSubalgebra K L} [LieRing.IsNilpotent D] {a : L} (ha : a ∈ D)
    (h : AdInjective D a) : D = nil K a := by
  refine le_antisymm (le_nil_of_isNilpotent ha) fun x hx ↦ ?_
  obtain ⟨n, hn⟩ := (mem_nil_iff K a x).mp hx
  clear hx
  induction n generalizing x with
  | zero => exact (show x = 0 from hn) ▸ D.zero_mem
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply] at hn
    exact h x (ih _ hn)

/-- XIII.4.4, (ii) ⇔ (ii bis). -/
theorem exists_eq_nil_iff (D : LieSubalgebra K L) [LieRing.IsNilpotent D] :
    (∃ a : L, D = nil K a) ↔ ∃ a ∈ D, AdInjective D a := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, (mem_nil_iff K a a).mpr ⟨1, by simp⟩, adInjective_nil a⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨a, eq_nil_of_adInjective ha h⟩

/-- XIII.4.4, (ii bis) ⇔ (iii), over an infinite field: let `D` be a nilpotent subalgebra of a Lie algebra of
finite dimension. Then `D` is its own normalizer iff `ad(a)` is injective on `L / D` for some `a` in `D`. -/
theorem normalizer_eq_iff [Infinite K] [Module.Finite K L] (D : LieSubalgebra K L)
    [LieRing.IsNilpotent D] : D.normalizer = D ↔ ∃ a ∈ D, AdInjective D a := by
  constructor
  · intro hD
    by_contra hall
    push Not at hall
    obtain ⟨v, hv, hv'⟩ := exists_ne_zero_lie_eq_zero (K := K) (D := D) (V := L ⧸ D.toLieSubmodule)
      fun a hinj ↦ hall a.1 a.2 fun x hx ↦ by
        have h1 : LieModule.toEnd K D (L ⧸ D.toLieSubmodule) a (LieSubmodule.Quotient.mk x) = 0 :=
          (LieSubmodule.Quotient.mk_eq_zero (N := D.toLieSubmodule)).mpr hx
        have h2 : (LieSubmodule.Quotient.mk x : L ⧸ D.toLieSubmodule) = 0 :=
          hinj (h1.trans (map_zero _).symm)
        exact (LieSubmodule.Quotient.mk_eq_zero (N := D.toLieSubmodule)).mp h2
    obtain ⟨x, rfl⟩ := LieSubmodule.Quotient.surjective_mk' D.toLieSubmodule v
    refine hv ((LieSubmodule.Quotient.mk_eq_zero (N := D.toLieSubmodule)).mpr ?_)
    change x ∈ D
    rw [← hD, LieSubalgebra.mem_normalizer_iff']
    intro y hy
    exact (LieSubmodule.Quotient.mk_eq_zero (N := D.toLieSubmodule)).mp (hv' ⟨y, hy⟩)
  · rintro ⟨a, ha, h⟩
    rw [eq_nil_of_adInjective ha h]
    exact normalizer_nil K a

/-- XIII.4.5, the definition after 4.5, over an infinite field: a Cartan subalgebra of `L` is the nilspace of
a regular element (this is (i bis) of 4.4). -/
def IsCartan (D : LieSubalgebra K L) [Module.Finite K L] : Prop :=
  ∃ a : L, LieAlgebra.IsRegular K a ∧ D = nil K a

variable [Infinite K] [Module.Finite K L]

omit [LieAlgebra K L] [Module.Finite K L] in
private lemma finrank_le_card [LieAlgebra K L] : (finrank K L : Cardinal) ≤ Cardinal.mk K :=
  (Cardinal.natCast_lt_aleph0).le.trans (Cardinal.aleph0_le_mk K)

/-- XIII.4.4, (i bis) ⇒ (ii): a Cartan subalgebra is nilpotent. -/
theorem IsCartan.isNilpotent {D : LieSubalgebra K L} (h : IsCartan D) : LieRing.IsNilpotent D := by
  obtain ⟨a, ha, rfl⟩ := h
  exact isNilpotent_nil finrank_le_card ha

/-- XIII.4.4, (i) ⇔ (i bis): `D` is a Cartan subalgebra iff it is a maximal nilpotent subalgebra and contains
a regular element. -/
theorem isCartan_iff (D : LieSubalgebra K L) : IsCartan D ↔
    Maximal (fun E : LieSubalgebra K L ↦ LieRing.IsNilpotent E) D ∧
      ∃ a ∈ D, LieAlgebra.IsRegular K a := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    have haD : a ∈ nil K a := (mem_nil_iff K a a).mpr ⟨1, by simp⟩
    refine ⟨⟨isNilpotent_nil finrank_le_card ha, fun E hE hle ↦ ?_⟩, a, haD, ha⟩
    have : LieRing.IsNilpotent E := hE
    exact le_nil_of_isNilpotent (hle haD)
  · rintro ⟨⟨hD, hmax⟩, a, ha, hreg⟩
    have : LieRing.IsNilpotent D := hD
    refine ⟨a, hreg, le_antisymm (le_nil_of_isNilpotent ha) ?_⟩
    exact hmax (isNilpotent_nil finrank_le_card hreg) (le_nil_of_isNilpotent ha)

/-- XIII.4.4, (i bis) ⇒ (iii): SGA's Cartan subalgebras are Cartan subalgebras in mathlib's sense (nilpotent
and equal to their own normalizers). -/
theorem IsCartan.isCartanSubalgebra {D : LieSubalgebra K L} (h : IsCartan D) : D.IsCartanSubalgebra := by
  obtain ⟨a, ha, rfl⟩ := h
  exact isCartanSubalgebra_nil finrank_le_card ha

/-- XIII.4.6 a): a regular element is contained in one and only one Cartan subalgebra. -/
theorem existsUnique_isCartan {a : L} (ha : LieAlgebra.IsRegular K a) :
    ∃! D : LieSubalgebra K L, IsCartan D ∧ a ∈ D := by
  refine ⟨nil K a, ⟨⟨a, ha, rfl⟩, (mem_nil_iff K a a).mpr ⟨1, by simp⟩⟩, ?_⟩
  rintro D ⟨hD, haD⟩
  have := hD.isNilpotent
  exact le_antisymm (le_nil_of_isNilpotent haD)
    (((isCartan_iff D).mp hD).1.2 (isNilpotent_nil finrank_le_card ha) (le_nil_of_isNilpotent haD))

/-- XIII.4.6 b): let `a` be an element of a Cartan subalgebra `D`. Then `a` is regular iff `ad(a)` is injective
on `L / D`. -/
theorem IsCartan.isRegular_iff {D : LieSubalgebra K L} (h : IsCartan D) {a : L} (ha : a ∈ D) :
    LieAlgebra.IsRegular K a ↔ AdInjective D a := by
  have := h.isNilpotent
  constructor
  · intro hreg
    have h1 : D = nil K a := (existsUnique_isCartan hreg).unique ⟨h, ha⟩
      ⟨⟨a, hreg, rfl⟩, (mem_nil_iff K a a).mpr ⟨1, by simp⟩⟩
    rw [h1]
    exact adInjective_nil a
  · intro hinj
    obtain ⟨b, hb, hDb⟩ := h
    rw [isRegular_iff_finrank_nil] at hb ⊢
    rw [← eq_nil_of_adInjective ha hinj, hDb]
    exact hb

end Cartan

end SGA.SGA3.ExposeXIII
