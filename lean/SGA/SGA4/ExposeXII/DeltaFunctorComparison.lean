/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Abelian.Exact
import StacksCore.CategoryTheory.Abelian.DeltaFunctor.Basic

/-!
# SGA 4 XII 6.2, and the algebra behind 6.6 (iii)

Let `φ : T → T'` be a map of cohomological functors from an abelian category to abelian groups. We
suppose that `T^i` is effaceable for `i > 0`: each object `F` has a monomorphism `F → G` such that
`T^i(F) → T^i(G)` is zero. The number `N` below is `n + 1` in SGA's notation.

* `isComparisonUpTo_tfae`: 6.2, the three conditions on `φ` are the same.
* `exists_app_eq_iff`: 6.2, the last assertion: `ξ` in `T'^N(F)` is in the image of `T^N(F)` if and
  only if `ξ` dies in `T'^N(G)`, for some monomorphism `F → G`.
* `surjective_app_iff`: 6.2, the same for all `ξ` at once.
* `exists_app_eq_of_mono`: if the image of `ξ` in `T'^N(G)` comes from `T^N(G)`, for some
  monomorphism `F → G`, then `ξ` comes from `T^N(F)`. This is 6.6 (iii) without the étale sheaves,
  and 6.3 (ii) for objects in place of complexes.

SGA allows any abelian category in place of abelian groups.
-/

universe w v u

open CategoryTheory Limits

namespace SGA.SGA4.ExposeXII

variable {C : Type u} [Category.{v} C] [Abelian C] {T T' : DeltaFunctor C AddCommGrpCat.{w}}

/-- `T(F)` is effaceable: it dies under some monomorphism `F → G`. -/
def IsEffaceableAt (T : C ⥤ AddCommGrpCat.{w}) (F : C) : Prop :=
  ∃ (G : C) (u : F ⟶ G), Mono u ∧ ∀ x : T.obj F, T.map u x = 0

/-- An element `x` of `T(F)` is effaceable: it dies under some monomorphism `F → G`. -/
def IsEffaceable (T : C ⥤ AddCommGrpCat.{w}) {F : C} (x : T.obj F) : Prop :=
  ∃ (G : C) (u : F ⟶ G), Mono u ∧ T.map u x = 0

/-- The short exact sequence `0 → F → G → G/F → 0` of a monomorphism. -/
noncomputable abbrev monoSequence {F G : C} (u : F ⟶ G) : ShortComplex C :=
  ShortComplex.mk u (cokernel.π u) (cokernel.condition u)

theorem shortExact_monoSequence {F G : C} (u : F ⟶ G) [Mono u] : (monoSequence u).ShortExact where
  exact := ShortComplex.exact_cokernel u

/-- If `x` in `T^{i+1}(F)` dies in `T^{i+1}(G)`, it is a boundary. -/
theorem exists_delta_eq (T : DeltaFunctor C AddCommGrpCat.{w}) {S : ShortComplex C}
    (hS : S.ShortExact) (i : ℕ) (x : (T.functor (i + 1)).obj S.X₁)
    (hx : (T.functor (i + 1)).map S.f x = 0) :
    ∃ y : (T.functor i).obj S.X₃, T.δ hS i y = x :=
  ((ShortComplex.ab_exact_iff _).1 (T.exact_δ₂ hS i)) x hx

/-- If the boundary of `y` in `T^i(G/F)` is zero, then `y` comes from `T^i(G)`. -/
theorem exists_map_eq (T : DeltaFunctor C AddCommGrpCat.{w}) {S : ShortComplex C}
    (hS : S.ShortExact) (i : ℕ) (y : (T.functor i).obj S.X₃) (hy : T.δ hS i y = 0) :
    ∃ z : (T.functor i).obj S.X₂, (T.functor i).map S.g z = y :=
  ((ShortComplex.ab_exact_iff _).1 (T.exact_δ₁ hS i)) y hy

variable (φ : T ⟶ T')

theorem app_delta {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ) (y : (T.functor i).obj S.X₃) :
    (φ.app (i + 1)).app S.X₁ (T.δ hS i y) = T'.δ hS i ((φ.app i).app S.X₃ y) :=
  (ConcreteCategory.congr_hom (φ.comm hS i) y).symm

theorem app_map {F G : C} (u : F ⟶ G) (i : ℕ) (x : (T.functor i).obj F) :
    (φ.app i).app G ((T.functor i).map u x) = (T'.functor i).map u ((φ.app i).app F x) :=
  ConcreteCategory.congr_hom ((φ.app i).naturality u) x

/-- If `φ^i` is surjective and `ξ` in `T'^{i+1}(F)` is effaceable, then `ξ` comes from
`T^{i+1}(F)`. -/
theorem exists_app_eq_of_isEffaceable (i : ℕ)
    (hi : ∀ F, Function.Surjective ((φ.app i).app F)) {F : C} (ξ : (T'.functor (i + 1)).obj F)
    (hξ : IsEffaceable (T'.functor (i + 1)) ξ) : ∃ x, (φ.app (i + 1)).app F x = ξ := by
  obtain ⟨G, u, hu, h⟩ := hξ
  obtain ⟨y', rfl⟩ := exists_delta_eq T' (shortExact_monoSequence u) i ξ h
  obtain ⟨y, rfl⟩ := hi _ y'
  exact ⟨T.δ (shortExact_monoSequence u) i y, app_delta φ _ i y⟩

/-- If `φ^i` is bijective and `T^{i+1}` is effaceable, then `φ^{i+1}` is injective. -/
theorem injective_app_succ (i : ℕ) (hi : ∀ F, Function.Bijective ((φ.app i).app F))
    (hT : ∀ F, IsEffaceableAt (T.functor (i + 1)) F) (F : C) :
    Function.Injective ((φ.app (i + 1)).app F) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨G, u, hu, h⟩ := hT F
  let hS := shortExact_monoSequence u
  obtain ⟨y, rfl⟩ := exists_delta_eq T hS i x (h x)
  obtain ⟨z', hz'⟩ := exists_map_eq T' hS i ((φ.app i).app _ y) (by rw [← app_delta, hx])
  obtain ⟨z, rfl⟩ := (hi _).2 z'
  have hy : (T.functor i).map (monoSequence u).g z = y := (hi _).1 (by rw [app_map, hz'])
  rw [← hy]
  exact ConcreteCategory.congr_hom (T.map_g_δ hS i) z

/-- The algebra of XII.6.6 (iii), and XII.6.3 (ii) for objects: let `u : F → G` be a monomorphism.
Suppose that for the object `G/F` the map `φ^i` is surjective and `φ^{i+1}` is injective. If the
image of `ξ` in `T'^{i+1}(G)` comes from `T^{i+1}(G)`, then `ξ` comes from `T^{i+1}(F)`. (In 6.6
(iii) one has `T^i(F) = H^i(X, F)` and `T'^i(F) = H^i(Y, h^* F)`, and the hypothesis is 6.5 (iii) a)
for the torsion sheaf `G/F`.) -/
theorem exists_app_eq_of_mono (i : ℕ) {F G : C} (u : F ⟶ G) [Mono u]
    (hi : Function.Surjective ((φ.app i).app (cokernel u)))
    (hi' : Function.Injective ((φ.app (i + 1)).app (cokernel u)))
    (ξ : (T'.functor (i + 1)).obj F) (η : (T.functor (i + 1)).obj G)
    (h : (φ.app (i + 1)).app G η = (T'.functor (i + 1)).map u ξ) :
    ∃ x, (φ.app (i + 1)).app F x = ξ := by
  let S := monoSequence u
  have hS : S.ShortExact := shortExact_monoSequence u
  -- `η` dies in `T^{i+1}(G/F)`, so it comes from `T^{i+1}(F)`
  have hη : (T.functor (i + 1)).map S.g η = 0 := by
    refine hi' ?_
    rw [app_map, h, map_zero]
    exact ConcreteCategory.congr_hom (T'.map_f_comp_map_g (S := S) (i + 1)) ξ
  obtain ⟨x, hx⟩ : ∃ x : (T.functor (i + 1)).obj F, (T.functor (i + 1)).map u x = η :=
    ((ShortComplex.ab_exact_iff _).1 (T.exact_map hS (i + 1))) η hη
  -- the difference of `ξ` and the image of `x` is a boundary
  have hd : (T'.functor (i + 1)).map S.f (ξ - (φ.app (i + 1)).app F x) = 0 := by
    rw [map_sub, ← app_map, sub_eq_zero, ← h]
    exact congrArg _ hx.symm
  obtain ⟨y', hy'⟩ := exists_delta_eq T' hS i _ hd
  obtain ⟨y, hy⟩ : ∃ y, (φ.app i).app S.X₃ y = y' := hi y'
  subst hy
  refine ⟨x + T.δ hS i y, ?_⟩
  have hb : (φ.app (i + 1)).app F (T.δ hS i y) = ξ - (φ.app (i + 1)).app F x :=
    (app_delta φ hS i y).trans hy'
  rw [map_add, hb]
  abel

/-- Condition a) of XII.6.2, with `N = n + 1`: `φ^i` is bijective for `i < N` and injective for
`i = N`. -/
def IsComparisonUpTo (N : ℕ) : Prop :=
  (∀ i < N, ∀ F, Function.Bijective ((φ.app i).app F)) ∧ ∀ F, Function.Injective ((φ.app N).app F)

variable (hT : ∀ i, 0 < i → ∀ F, IsEffaceableAt (T.functor i) F)

include hT

/-- XII.6.2: the conditions a), b) and c) are the same. Here `N = n + 1`, and `N ≥ 1` as in c). -/
theorem isComparisonUpTo_tfae (N : ℕ) (hN : 0 < N) : List.TFAE [
    IsComparisonUpTo φ N,
    (∀ F, Function.Injective ((φ.app 0).app F)) ∧
      ∀ i < N, ∀ F, Function.Surjective ((φ.app i).app F),
    (∀ F, Function.Bijective ((φ.app 0).app F)) ∧
      ∀ i, 0 < i → i < N → ∀ F, IsEffaceableAt (T'.functor i) F] := by
  tfae_have 1 → 3 := fun h ↦ ⟨h.1 0 hN, fun i hi hiN F ↦ by
    obtain ⟨G, u, hu, h'⟩ := hT i hi F
    refine ⟨G, u, hu, fun ξ ↦ ?_⟩
    obtain ⟨x, rfl⟩ := (h.1 i hiN F).2 ξ
    rw [← app_map, h', map_zero]⟩
  tfae_have 3 → 2 := fun h ↦ by
    refine ⟨fun F ↦ (h.1 F).1, fun i ↦ ?_⟩
    induction i with
    | zero => exact fun _ F ↦ (h.1 F).2
    | succ i ih =>
      intro hi F ξ
      obtain ⟨G, u, hu, h'⟩ := h.2 (i + 1) i.succ_pos hi F
      exact exists_app_eq_of_isEffaceable φ i (ih (by omega)) ξ ⟨G, u, hu, h' ξ⟩
  tfae_have 2 → 1 := fun h ↦ by
    have hinj : ∀ i ≤ N, ∀ F, Function.Injective ((φ.app i).app F) := by
      intro i
      induction i with
      | zero => exact fun _ ↦ h.1
      | succ i ih =>
        exact fun hi ↦ injective_app_succ φ i
          (fun F ↦ ⟨ih (by omega) F, h.2 i (by omega) F⟩) (hT (i + 1) i.succ_pos)
    exact ⟨fun i hi F ↦ ⟨hinj i hi.le F, h.2 i hi F⟩, hinj N le_rfl⟩
  tfae_finish

/-- XII.6.2, last assertion, with `N = n + 1`: an element of `T'^N(F)` comes from `T^N(F)` if and
only if it is effaceable. -/
theorem exists_app_eq_iff (N : ℕ) (hN : 0 < N) (h : IsComparisonUpTo φ N) {F : C}
    (ξ : (T'.functor N).obj F) :
    (∃ x, (φ.app N).app F x = ξ) ↔ IsEffaceable (T'.functor N) ξ := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hN
  refine ⟨?_, exists_app_eq_of_isEffaceable φ i (fun F ↦ (h.1 i (by omega) F).2) ξ⟩
  rintro ⟨x, rfl⟩
  obtain ⟨G, u, hu, h'⟩ := hT (i + 1) i.succ_pos F
  exact ⟨G, u, hu, by rw [← app_map, h', map_zero]⟩

/-- XII.6.2, with `N = n + 1`: the map `T^N(F) → T'^N(F)` is surjective if and only if `T'^N(F)` is
effaceable. -/
theorem surjective_app_iff (N : ℕ) (hN : 0 < N) (h : IsComparisonUpTo φ N) (F : C) :
    Function.Surjective ((φ.app N).app F) ↔ IsEffaceableAt (T'.functor N) F := by
  constructor
  · intro hs
    obtain ⟨G, u, hu, h'⟩ := hT N hN F
    refine ⟨G, u, hu, fun ξ ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hs ξ
    rw [← app_map, h', map_zero]
  · rintro ⟨G, u, hu, h'⟩ ξ
    exact (exists_app_eq_iff φ hT N hN h ξ).2 ⟨G, u, hu, h' ξ⟩

end SGA.SGA4.ExposeXII
