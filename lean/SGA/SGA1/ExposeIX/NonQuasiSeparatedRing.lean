/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Infinitely many lines through a point

Let `K` be an extension of a field `k`. The ring `Fan k K` consists of the families `(f_a)` of
polynomials over `K`, one for each `a ∈ K`, that have the same constant term in `k` and that are,
with finitely many exceptions, equal to this constant. Its spectrum is a union of lines, one for
each `a ∈ K`, that meet in one point. The open sets `D(x_a)`, where `x_a` is the coordinate on the
line with index `a`, are pairwise disjoint. Their union is not quasi-compact. This ring is used for
the counterexample to IX.6.1.
-/

universe u

open Polynomial

namespace SGA.SGA1.ExposeIX

variable (k K : Type u) [Field k] [Field K] [Algebra k K]

/-- The families of polynomials over `K`, indexed by `K`, that have the same constant term in `k`
and are equal to it with finitely many exceptions. -/
def fan : Subalgebra k (K → K[X]) where
  carrier := {f | ∃ c : k, (∀ a, (f a).coeff 0 = algebraMap k K c) ∧
    {a | f a ≠ C (algebraMap k K c)}.Finite}
  mul_mem' := by
    rintro f g ⟨c, hc, hc'⟩ ⟨d, hd, hd'⟩
    refine ⟨c * d, fun a ↦ by simp [hc a, hd a], (hc'.union hd').subset fun a ha ↦ ?_⟩
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact ha (by simp [h.1, h.2])
  add_mem' := by
    rintro f g ⟨c, hc, hc'⟩ ⟨d, hd, hd'⟩
    refine ⟨c + d, fun a ↦ by simp [hc a, hd a], (hc'.union hd').subset fun a ha ↦ ?_⟩
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact ha (by simp [h.1, h.2])
  algebraMap_mem' c := ⟨c, fun a ↦ by simp [Polynomial.algebraMap_apply], by
    simp [Polynomial.algebraMap_apply]⟩

/-- The ring of functions on the fan. -/
abbrev Fan : Type u := fan k K

namespace Fan

variable {K}

/-- The function `l x` on the line with index `a`, zero on the other lines. -/
noncomputable def y (a l : K) : Fan k K := by
  classical
  exact ⟨Pi.single a (C l * X), 0, fun b ↦ by
    by_cases h : b = a
    · subst h; simp
    · simp [h], (Set.finite_singleton a).subset fun b hb ↦ by
      by_contra h
      exact hb (by simp [show b ≠ a from h])⟩

lemma y_apply_self (a l : K) : (y k a l).1 a = C l * X := by
  classical
  exact Pi.single_eq_same (M := fun _ : K ↦ K[X]) a (C l * X)

lemma y_apply_of_ne (a l : K) {b : K} (h : b ≠ a) : (y k a l).1 b = 0 := by
  classical
  exact Pi.single_eq_of_ne (M := fun _ : K ↦ K[X]) h (C l * X)

/-- The coordinate on the line with index `a`. -/
noncomputable abbrev x (a : K) : Fan k K := y k a 1

variable {k} in
lemma ext_apply {f g : Fan k K} (h : ∀ a, f.1 a = g.1 a) : f = g :=
  Subtype.ext (funext h)

lemma x_mul_x {a b : K} (h : a ≠ b) : x k a * x k b = 0 := by
  refine ext_apply fun c ↦ ?_
  change (x k a).1 c * (x k b).1 c = 0
  by_cases hc : c = a
  · subst hc
    rw [y_apply_of_ne k b 1 h, mul_zero]
  · rw [y_apply_of_ne k a 1 hc, zero_mul]

lemma y_mul_y (a l m : K) : y k a l * y k a m = y k a (l * m) * x k a := by
  refine ext_apply fun c ↦ ?_
  change (y k a l).1 c * (y k a m).1 c = (y k a (l * m)).1 c * (x k a).1 c
  by_cases hc : c = a
  · subst hc
    simp only [y_apply_self, map_mul, map_one]
    ring
  · simp only [y_apply_of_ne k a _ hc, mul_zero]

lemma y_add (a l m : K) : y k a (l + m) = y k a l + y k a m := by
  refine ext_apply fun c ↦ ?_
  change (y k a (l + m)).1 c = (y k a l).1 c + (y k a m).1 c
  by_cases hc : c = a
  · subst hc
    simp only [y_apply_self, map_add]
    ring
  · simp only [y_apply_of_ne k a _ hc, add_zero]

lemma y_algebraMap (a : K) (c : k) :
    y k a (algebraMap k K c) = algebraMap k (Fan k K) c * x k a := by
  refine ext_apply fun b ↦ ?_
  change (y k a (algebraMap k K c)).1 b = (algebraMap k (K → K[X]) c) b * (x k a).1 b
  by_cases hb : b = a
  · subst hb
    simp [y_apply_self, Polynomial.algebraMap_apply]
  · simp [y_apply_of_ne k a _ hb]

variable (K) in
/-- The value at the common point of the lines. -/
noncomputable def vertex : Fan k K →ₐ[k] k :=
  ((Algebra.botEquivOfInjective (algebraMap k K).injective : (⊥ : Subalgebra k K) ≃ₐ[k] k) :
    (⊥ : Subalgebra k K) →ₐ[k] k).comp
    (AlgHom.codRestrict (((aeval (0 : K)).restrictScalars k).comp
      ((Pi.evalAlgHom k (fun _ : K ↦ K[X]) 0).comp (fan k K).val)) ⊥ fun f ↦ by
        obtain ⟨c, hc, -⟩ := f.2
        refine Algebra.mem_bot.mpr ⟨c, ?_⟩
        rw [← hc 0, coeff_zero_eq_aeval_zero]
        rfl)

/-- The value at the point `1` of the line with index `a`. -/
noncomputable def point (a : K) : Fan k K →ₐ[k] K :=
  ((aeval (1 : K)).restrictScalars k).comp
    ((Pi.evalAlgHom k (fun _ : K ↦ K[X]) a).comp (fan k K).val)

lemma point_y (a l : K) : point k a (y k a l) = l := by
  change aeval (1 : K) ((y k a l).1 a) = l
  rw [y_apply_self]
  simp

variable (K) in
/-- The only idempotents are `0` and `1`. -/
lemma eq_zero_or_one_of_isIdempotentElem (e : Fan k K) (he : IsIdempotentElem e) :
    e = 0 ∨ e = 1 := by
  have h₁ (a : K) : e.1 a = 0 ∨ e.1 a = 1 :=
    IsIdempotentElem.iff_eq_zero_or_one.mp (congrFun (congrArg Subtype.val he) a)
  obtain ⟨c, hc, -⟩ := e.2
  by_cases h0 : algebraMap k K c = 0
  · left
    refine ext_apply fun a ↦ (h₁ a).resolve_right fun h ↦ ?_
    have := hc a
    rw [h, h0] at this
    simp at this
  · right
    refine ext_apply fun a ↦ (h₁ a).resolve_left fun h ↦ h0 ?_
    have := hc a
    rw [h] at this
    simpa using this.symm

/-- The ring of functions on the line with index `a`, outside the common point. -/
abbrev Line (a : K) : Type u := Localization.Away (x k a)

lemma isUnit_algebraMap_x (a : K) : IsUnit (algebraMap (Fan k K) (Line k a) (x k a)) :=
  IsLocalization.Away.algebraMap_isUnit _

/-- The constants `K` in the ring of functions on the line with index `a`, outside the common
point. -/
noncomputable def const (a : K) : K →+* Line k a where
  toFun l := IsLocalization.Away.invSelf (x k a) * algebraMap _ _ (y k a l)
  map_one' := (mul_comm _ _).trans (IsLocalization.Away.mul_invSelf (x k a))
  map_zero' := by
    have : y k a (0 : K) = 0 := by
      refine ext_apply fun c ↦ ?_
      by_cases hc : c = a
      · subst hc
        rw [y_apply_self, map_zero, zero_mul]
        rfl
      · rw [y_apply_of_ne k a _ hc]
        rfl
    rw [this, map_zero, mul_zero]
  map_add' l m := by rw [y_add, map_add, mul_add]
  map_mul' l m := by
    have h := congrArg (algebraMap (Fan k K) (Line k a)) (y_mul_y k a l m)
    rw [map_mul, map_mul] at h
    have h₁ := IsLocalization.Away.mul_invSelf (S := Line k a) (x k a)
    set i := IsLocalization.Away.invSelf (S := Line k a) (x k a)
    linear_combination (-i ^ 2) * h - i * algebraMap (Fan k K) (Line k a) (y k a (l * m)) * h₁

lemma const_comp_algebraMap (a : K) :
    (const k a).comp (algebraMap k K) =
      (algebraMap (Fan k K) (Line k a)).comp (algebraMap k (Fan k K)) := by
  ext c
  have h₁ := IsLocalization.Away.mul_invSelf (S := Line k a) (x k a)
  change IsLocalization.Away.invSelf (S := Line k a) (x k a) * algebraMap (Fan k K) (Line k a) (y k a (algebraMap k K c)) = _
  rw [y_algebraMap, map_mul, RingHom.comp_apply]
  linear_combination (algebraMap (Fan k K) (Line k a) (algebraMap k (Fan k K) c)) * h₁

lemma isUnit_point_x (a : K) : IsUnit ((point k a : Fan k K →+* K) (x k a)) := by
  have : point k a (x k a) = 1 := point_y k a 1
  change IsUnit (point k a (x k a))
  rw [this]
  exact isUnit_one

/-- The value at the point `1` of the line with index `a`. -/
noncomputable def linePoint (a : K) : Line k a →+* K :=
  IsLocalization.Away.lift (S := Line k a) (x k a) (isUnit_point_x k a)

lemma linePoint_comp_algebraMap (a : K) :
    (linePoint k a).comp (algebraMap (Fan k K) (Line k a)) = point k a :=
  IsLocalization.Away.lift_comp (S := Line k a) (x k a) (isUnit_point_x k a)

lemma linePoint_comp_const (a : K) : (linePoint k a).comp (const k a) = RingHom.id K := by
  ext l
  have h (f : Fan k K) : linePoint k a (algebraMap _ _ f) = point k a f :=
    RingHom.congr_fun (linePoint_comp_algebraMap k a) f
  have h₁ := congrArg (linePoint k a) (IsLocalization.Away.mul_invSelf (S := Line k a) (x k a))
  rw [map_mul, h, map_one] at h₁
  have h₂ : point k a (x k a) = 1 := point_y k a 1
  rw [h₂, one_mul] at h₁
  change linePoint k a (IsLocalization.Away.invSelf (x k a) * algebraMap _ _ (y k a l)) = l
  rw [map_mul, h₁, one_mul, h, point_y]

end Fan

end SGA.SGA1.ExposeIX
