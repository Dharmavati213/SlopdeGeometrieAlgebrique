/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# SGA 3, Exposé III, 3.1 (i): a counterexample for flat schemes

Lemma III.3.1 (i) says that every map `X → M` factors in a unique way through `Y`. Here `X` is a flat scheme over `S` with a group law over the closed
subscheme of an ideal `𝔞`, and `Y` is the functor `C ↦ X(C / 𝔞 C)` on flat algebras. Uniqueness is false in general (`not_unique_factorization`).

The base is the ring of dual numbers `R = k[ε]` over a field of characteristic 2, with `𝔞 = (ε)`. The scheme is `X = α₂ = Spec R[x] / (x ^ 2)`.
Then `M(C) = C / ε C`, and `Y(C)` is the set of the `c` in `C / ε C` with `c ^ 2 = 0`. Let `c'` be an element of `C` over `c`. Then `c' ^ 2 = ε d`, and
the class of `d` in `C / ε C` depends only on `c`. The map `c ↦ d` from `Y` to `M` is zero on the image of `X`, and it is not zero for `C = R[x] / (x ^ 2 - ε)`.

For smooth affine `X` the lemma is true: `SGA.SGA3.ExposeIII.factors`. Nothing else in III §3 uses uniqueness for flat `X`, see `GroupLawLifting`.
-/

universe u

open DualNumber

namespace SGA.SGA3.ExposeIII.FlatCounterexample

variable (k : Type u) [Field k]

/-- The base ring `k[ε]`. -/
abbrev Base : Type u := DualNumber k

/-- The element `ε` of an algebra over `k[ε]`. -/
def epsilon (C : Type u) [CommRing C] [Algebra (Base k) C] : C := algebraMap (Base k) C ε

/-- The ideal `ε C`. -/
def epsIdeal (C : Type u) [CommRing C] [Algebra (Base k) C] : Ideal C := Ideal.span {epsilon k C}

/-- The points of `Y` in `C`: the elements of `C / ε C` with square zero. -/
def Y (C : Type u) [CommRing C] [Algebra (Base k) C] : Type u := {c : C ⧸ epsIdeal k C // c ^ 2 = 0}

variable {k} {C : Type u} [CommRing C] [Algebra (Base k) C]

/-- The image in `Y(C)` of a point of `α₂` in `C`, i.e. of an element with square zero. -/
def ofPoint (x : C) (hx : x ^ 2 = 0) : Y k C := ⟨Ideal.Quotient.mk _ x, by rw [← map_pow, hx, map_zero]⟩

variable (k) in
lemma epsilon_mul_self : epsilon k C * epsilon k C = 0 := by
  rw [epsilon, ← map_mul, DualNumber.eps_mul_eps, map_zero]

/-- If `C` is flat over `k[ε]` and `ε x = 0`, then `x` is in `ε C`. -/
lemma mem_epsIdeal [Module.Flat (Base k) C] {x : C} (h : epsilon k C * x = 0) : x ∈ epsIdeal k C := by
  have h' : ∑ i : Fin 1, (fun _ ↦ (ε : Base k)) i • (fun _ ↦ x) i = 0 := by
    rw [Fin.sum_univ_one, Algebra.smul_def]
    exact h
  obtain ⟨n, a, y, hy, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero h'
  have hx : x = ∑ j, a 0 j • y j := hy 0
  rw [hx]
  refine Ideal.sum_mem _ fun j _ ↦ ?_
  have haj : (ε : Base k) * a 0 j = 0 := by
    have := ha j
    rwa [Fin.sum_univ_one] at this
  -- an element of `k[ε]` killed by `ε` is a multiple of `ε`
  have hfst : (a 0 j).fst = 0 := by
    have := congrArg TrivSqZeroExt.snd haj
    simpa using this
  have e : a 0 j = ε * TrivSqZeroExt.inl (a 0 j).snd := by
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp [hfst]
  rw [Algebra.smul_def, e, map_mul, mul_assoc]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

/-- Two elements of `C` with `ε d = ε d'` have the same class in `C / ε C`. -/
lemma mk_eq_of_epsilon_mul_eq [Module.Flat (Base k) C] {d d' : C} (h : epsilon k C * d = epsilon k C * d') :
    Ideal.Quotient.mk (epsIdeal k C) d = Ideal.Quotient.mk (epsIdeal k C) d' := by
  rw [Ideal.Quotient.eq]
  exact mem_epsIdeal (by rw [mul_sub, h, sub_self])

lemma exists_square (c : Y k C) : ∃ c' d : C, Ideal.Quotient.mk (epsIdeal k C) c' = c.1 ∧ c' ^ 2 = epsilon k C * d := by
  obtain ⟨c', hc'⟩ := Ideal.Quotient.mk_surjective c.1
  have h : c' ^ 2 ∈ epsIdeal k C := by rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow, hc', c.2]
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp h
  exact ⟨c', d, hc', by rw [← hd, mul_comm]⟩

/-- The map `Y → M`: the class of `d`, where `c' ^ 2 = ε d` for an element `c'` over `c`. -/
noncomputable def square (c : Y k C) : C ⧸ epsIdeal k C := Ideal.Quotient.mk _ (exists_square c).choose_spec.choose

/-- The square of an element depends only on its class modulo `ε`, in characteristic 2. -/
lemma sq_eq_of_mk_eq [CharP k 2] {x y : C} (h : Ideal.Quotient.mk (epsIdeal k C) x = Ideal.Quotient.mk (epsIdeal k C) y) : x ^ 2 = y ^ 2 := by
  rw [Ideal.Quotient.eq] at h
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp h
  have hx : x = y + e * epsilon k C := by rw [he, add_sub_cancel]
  have h2 : (2 : C) = 0 := by
    have h₁ : (2 : k) = 0 := CharP.cast_eq_zero k 2
    have h₂ : (algebraMap (Base k) C) (TrivSqZeroExt.inl (2 : k)) = 2 := by
      rw [show (TrivSqZeroExt.inl (2 : k) : Base k) = 2 from rfl, map_ofNat]
    rw [← h₂, h₁, TrivSqZeroExt.inl_zero, map_zero]
  rw [hx, add_sq, h2, zero_mul, zero_mul, add_zero, mul_pow, pow_two (epsilon k C), epsilon_mul_self, mul_zero, add_zero]

/-- The value of the map `Y → M`, computed with any choices. -/
lemma square_eq [CharP k 2] [Module.Flat (Base k) C] (c : Y k C) {c' d : C} (h : Ideal.Quotient.mk (epsIdeal k C) c' = c.1) (h' : c' ^ 2 = epsilon k C * d) :
    square c = Ideal.Quotient.mk _ d := by
  obtain ⟨h₁, h₂⟩ := (exists_square c).choose_spec.choose_spec
  exact mk_eq_of_epsilon_mul_eq (by rw [← h₂, ← h']; exact sq_eq_of_mk_eq (h₁.trans h.symm))

variable (k) in
/-- III.3.1 (i): uniqueness of the factorization is false for flat schemes. Let `k` be a field of characteristic 2 and `X = α₂` over `k[ε]`. There is a map
`h : Y → M`, natural in flat algebras, which is zero on the image of `X` but is not zero. So the zero map `X → M` factors through `Y` in two ways. -/
theorem not_unique_factorization [CharP k 2] :
    ∃ h : ∀ (C : Type u) [CommRing C] [Algebra (Base k) C], Y k C → C ⧸ epsIdeal k C,
      (∀ (C D : Type u) [CommRing C] [CommRing D] [Algebra (Base k) C] [Algebra (Base k) D] [Module.Flat (Base k) C] [Module.Flat (Base k) D]
        (f : C →ₐ[Base k] D) (φ : C ⧸ epsIdeal k C →+* D ⧸ epsIdeal k D), (∀ x, φ (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (f x)) →
          ∀ (c : Y k C) (c₁ : Y k D), c₁.1 = φ c.1 → h D c₁ = φ (h C c)) ∧
      (∀ (C : Type u) [CommRing C] [Algebra (Base k) C] [Module.Flat (Base k) C] (x : C) (hx : x ^ 2 = 0), h C (ofPoint x hx) = 0) ∧
      ∃ (C : Type u) (_ : CommRing C) (_ : Algebra (Base k) C) (_ : Module.Flat (Base k) C) (c : Y k C), h C c ≠ 0 := by
  refine ⟨fun C _ _ c ↦ square c, ?_, ?_, ?_⟩
  · intro C D _ _ _ _ _ _ f φ hφ c c₁ hc
    obtain ⟨c', d, h₁, h₂⟩ := exists_square c
    change square c₁ = φ (square c)
    rw [square_eq c h₁ h₂, hφ]
    refine square_eq c₁ (c' := f c') ?_ ?_
    · rw [hc, ← h₁, hφ]
    · rw [← map_pow, h₂, map_mul, epsilon, AlgHom.commutes, epsilon]
  · intro C _ _ _ x hx
    change square (ofPoint x hx) = 0
    rw [square_eq (ofPoint x hx) (c' := x) (d := 0) rfl (by rw [hx, mul_zero]), map_zero]
  · -- the algebra `R[x] / (x ^ 2 - ε)`
    let f : Polynomial (Base k) := Polynomial.X ^ 2 - Polynomial.C ε
    have hf : f.Monic := Polynomial.monic_X_pow_sub_C _ two_ne_zero
    have hfree : Module.Free (Base k) (AdjoinRoot f) := hf.free_adjoinRoot
    have hroot : (AdjoinRoot.root f) ^ 2 = epsilon k (AdjoinRoot f) * 1 := by
      have h := AdjoinRoot.eval₂_root f
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_eq_zero] at h
      rw [h, mul_one]
      rfl
    let c : Y k (AdjoinRoot f) := ⟨Ideal.Quotient.mk _ (AdjoinRoot.root f), by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, hroot, mul_one]
      exact Ideal.subset_span rfl⟩
    refine ⟨AdjoinRoot f, inferInstance, inferInstance, inferInstance, c, ?_⟩
    change square c ≠ 0
    rw [square_eq c rfl hroot, map_one]
    -- the ideal is nilpotent, so it does not contain `1`
    intro h1
    have hmem : (1 : AdjoinRoot f) ∈ epsIdeal k (AdjoinRoot f) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_one]
      exact h1
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp hmem
    have h0 : (1 : AdjoinRoot f) = 0 := by
      calc (1 : AdjoinRoot f) = (e * epsilon k (AdjoinRoot f)) * (e * epsilon k (AdjoinRoot f)) := by rw [he, one_mul]
        _ = (e * e) * (epsilon k (AdjoinRoot f) * epsilon k (AdjoinRoot f)) := by ring
        _ = 0 := by rw [epsilon_mul_self, mul_zero]
    have : Nontrivial (AdjoinRoot f) := (AdjoinRoot.nontrivial_iff_of_monic hf).mpr (by
      rw [Polynomial.degree_X_pow_sub_C two_pos]
      norm_num)
    exact one_ne_zero h0

end SGA.SGA3.ExposeIII.FlatCounterexample
