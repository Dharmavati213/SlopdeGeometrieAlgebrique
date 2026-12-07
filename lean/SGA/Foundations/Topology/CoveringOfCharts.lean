/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Topology.Covering.Basic

/-!
# Covering spaces glued from charts

Let `Fib x` be a set for every point `x` of a space `S`. Suppose that over each member `D i` of an open cover there
are bijections `τ i x : A i ≃ Fib x`, and that for `a ∈ A i` and `b ∈ A j` the set of `x` with `τ i x a = τ j x b` is
open. Then the disjoint union of the sets `Fib x` has a topology for which it is a covering space of `S`
(`ChartedFibres.isCoveringMap_proj`), and `x ↦ (x, τ i x a)` is an open map from `D i`
(`ChartedFibres.isOpen_sheet`).
-/

open Topology

universe u v w

/-- Sets `Fib x` with charts over an open cover, compatible in the sense that the set of points where two chart
values agree is open. -/
structure ChartedFibres {S : Type u} [TopologicalSpace S] (Fib : S → Type v) where
  /-- The index set of the charts. -/
  ι : Type w
  /-- The open cover. -/
  D : ι → Set S
  isOpen_D : ∀ i, IsOpen (D i)
  exists_mem : ∀ x, ∃ i, x ∈ D i
  /-- The fibre of a chart. -/
  A : ι → Type v
  /-- The charts. -/
  τ : ∀ (i : ι) (x : S), x ∈ D i → (A i ≃ Fib x)
  isOpen_agree : ∀ (i j : ι) (a : A i) (b : A j),
    IsOpen {x : S | ∃ (hi : x ∈ D i) (hj : x ∈ D j), τ i x hi a = τ j x hj b}

namespace ChartedFibres

variable {S : Type u} [TopologicalSpace S] {Fib : S → Type v} (C : ChartedFibres.{u, v, w} Fib)

/-- The total space. -/
@[nolint unusedArguments]
def Total (_ : ChartedFibres.{u, v, w} Fib) : Type max u v := Σ x : S, Fib x

/-- The projection. -/
def proj (e : C.Total) : S := e.1

/-- The points of a sheet. -/
def pt (i : C.ι) (a : C.A i) (x : S) (hx : x ∈ C.D i) : C.Total := ⟨x, C.τ i x hx a⟩

instance : TopologicalSpace C.Total where
  IsOpen U := ∀ (i : C.ι) (a : C.A i), IsOpen {x : S | ∃ hx : x ∈ C.D i, C.pt i a x hx ∈ U}
  isOpen_univ i a := by
    convert C.isOpen_D i using 1
    ext x
    simp
  isOpen_inter U V hU hV i a := by
    convert (hU i a).inter (hV i a) using 1
    ext x
    constructor
    · rintro ⟨hx, h1, h2⟩
      exact ⟨⟨hx, h1⟩, ⟨hx, h2⟩⟩
    · rintro ⟨⟨hx, h1⟩, ⟨_, h2⟩⟩
      exact ⟨hx, h1, h2⟩
  isOpen_sUnion s hs i a := by
    have : {x : S | ∃ hx : x ∈ C.D i, C.pt i a x hx ∈ ⋃₀ s} =
        ⋃ U ∈ s, {x : S | ∃ hx : x ∈ C.D i, C.pt i a x hx ∈ U} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_sUnion, Set.mem_iUnion]
      constructor
      · rintro ⟨hx, U, hU, h⟩
        exact ⟨U, hU, hx, h⟩
      · rintro ⟨U, hU, hx, h⟩
        exact ⟨hx, U, hU, h⟩
    rw [this]
    exact isOpen_biUnion fun U hU => hs U hU i a

theorem isOpen_iff (U : Set C.Total) :
    IsOpen U ↔ ∀ (i : C.ι) (a : C.A i), IsOpen {x : S | ∃ hx : x ∈ C.D i, C.pt i a x hx ∈ U} :=
  Iff.rfl

theorem continuous_proj : Continuous C.proj := by
  refine continuous_def.2 fun V hV i a => ?_
  convert hV.inter (C.isOpen_D i) using 1
  ext x
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨h, hx⟩
  · rintro ⟨h, hx⟩
    exact ⟨hx, h⟩

/-- The part of a sheet over an open set is open. -/
theorem isOpen_sheet (i : C.ι) (a : C.A i) (V : Set S) (hV : IsOpen V) :
    IsOpen {e : C.Total | ∃ (x : S) (hx : x ∈ C.D i), x ∈ V ∧ e = C.pt i a x hx} := by
  intro j b
  convert (C.isOpen_agree j i b a).inter hV using 1
  ext x
  constructor
  · rintro ⟨hj, y, hy, hyV, h⟩
    obtain rfl : x = y := congrArg Sigma.fst h
    refine ⟨⟨hj, hy, ?_⟩, hyV⟩
    exact eq_of_heq (Sigma.mk.inj_iff.1 h).2
  · rintro ⟨⟨hj, hi, h⟩, hxV⟩
    exact ⟨hj, x, hi, hxV, Sigma.ext rfl (heq_of_eq h)⟩

theorem exists_pt (i : C.ι) (e : C.Total) (he : C.proj e ∈ C.D i) :
    ∃ a : C.A i, e = C.pt i a (C.proj e) he := by
  obtain ⟨x, z⟩ := e
  obtain ⟨a, ha⟩ := (C.τ i x he).surjective z
  exact ⟨a, Sigma.ext rfl (heq_of_eq ha.symm)⟩

theorem pt_injective (i : C.ι) (x : S) (hx : x ∈ C.D i) {a b : C.A i}
    (h : C.pt i a x hx = C.pt i b x hx) : a = b :=
  (C.τ i x hx).injective (eq_of_heq (Sigma.mk.inj_iff.1 h).2)

/-- The total space is a covering space. -/
theorem isCoveringMap_proj : IsCoveringMap C.proj := by
  intro x
  obtain ⟨i, hi⟩ := C.exists_mem x
  let _ : TopologicalSpace (C.A i) := ⊥
  have : DiscreteTopology (C.A i) := ⟨rfl⟩
  choose a ha using fun e : C.proj ⁻¹' C.D i => C.exists_pt i e.1 e.2
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := C.A i)
    ⟨inferInstance, C.D i, hi, C.isOpen_D i, (C.isOpen_D i).preimage C.continuous_proj,
      { toFun := fun e => (⟨C.proj e.1, e.2⟩, a e)
        invFun := fun z => ⟨C.pt i z.2 z.1.1 z.1.2, z.1.2⟩
        left_inv := fun e => Subtype.ext (ha e).symm
        right_inv := fun z => by
          refine Prod.ext rfl ?_
          have h := ha ⟨C.pt i z.2 z.1.1 z.1.2, z.1.2⟩
          exact (C.pt_injective i _ _ h).symm
        continuous_toFun := ?_
        continuous_invFun := ?_ }, fun _ => rfl⟩
  · refine ((C.continuous_proj.comp continuous_subtype_val).subtype_mk _).prodMk ?_
    refine continuous_discrete_rng.2 fun b => ?_
    have h := (C.isOpen_sheet i b Set.univ isOpen_univ).preimage
      (continuous_subtype_val (p := fun e => e ∈ C.proj ⁻¹' C.D i))
    convert h using 1
    ext e
    constructor
    · rintro rfl
      exact ⟨C.proj e.1, e.2, trivial, ha e⟩
    · rintro ⟨y, hy, -, h⟩
      have hy' : y = C.proj e.1 := by
        have h1 : C.proj e.1 = y := congrArg C.proj h
        exact h1.symm
      subst hy'
      exact C.pt_injective i _ _ ((ha e).symm.trans h)
  · refine Continuous.subtype_mk ?_ _
    refine continuous_prod_of_discrete_right.2 fun b => ?_
    refine continuous_def.2 fun U hU => ?_
    refine (isOpen_induced_iff.2 ⟨_, hU i b, ?_⟩)
    ext z
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨z.2, h⟩⟩

theorem fibre_finite [∀ i, Finite (C.A i)] (x : S) : (C.proj ⁻¹' {x}).Finite := by
  obtain ⟨i, hi⟩ := C.exists_mem x
  refine (Set.finite_range fun a : C.A i => C.pt i a x hi).subset ?_
  rintro e rfl
  obtain ⟨a, ha⟩ := C.exists_pt i e hi
  exact ⟨a, ha.symm⟩

end ChartedFibres
