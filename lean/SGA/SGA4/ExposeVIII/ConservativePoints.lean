/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.Topology.JacobsonSpace

/-!
# SGA 4, Exposé VIII, 3.13: stalks at a very dense set of points

Let `E` be a set of points of a scheme `X`. Suppose that for every étale `X`-scheme `W`, the only open subset of `W` that contains all the points
over `E` is `W`. Then the stalks at geometric points over `E` form a conservative family (`isConservative_of_veryDense`).

This applies to the closed points of a Jacobson scheme, for example of a scheme of finite type over a field (`isConservative_closedPoints`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA4.ExposeVIII

variable {X : Scheme.{u}}

/-- VIII.3.13: the condition on a set `E` of points. For every étale `X`-scheme `W`, an open subset of `W` that contains all points over `E` is `W`. -/
def IsEtaleVeryDense (E : Set X) : Prop :=
  ∀ (W : X.Etale) (U : W.left.Opens), (∀ w : W.left, W.hom w ∈ E → w ∈ U) → U = ⊤

/-- VIII.3.13: if `E` is very dense in the sense above, the stalks at geometric points over the points of `E` form a conservative family. -/
theorem isConservative_of_veryDense {E : Set X} (hE : IsEtaleVeryDense E) {ι : Type*} {Ω : ι → Type u} [∀ i, Field (Ω i)] [∀ i, IsSepClosed (Ω i)]
    (s : ∀ i, Spec (.of (Ω i)) ⟶ X) (hs : E ⊆ ⋃ i, Set.range (s i)) :
    (ObjectProperty.ofObj (fun i => Scheme.pointSmallEtale (s i))).IsConservativeFamilyOfPoints :=
  .mk' (fun W R hR => by
    obtain ⟨α, T, f, rfl⟩ := R.exists_eq_ofArrows
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    -- The union of the images is open.
    have hf : ∀ a, Etale (f a).left := fun a => by
      have h₁ : Etale (T a).hom := (T a).prop
      have h₂ : Etale W.hom := W.prop
      have h₃ : Etale ((f a).left ≫ W.hom) := by
        rw [MorphismProperty.Over.w (f a)]
        exact h₁
      exact Etale.of_comp _ W.hom
    have ho : ∀ a, IsOpen (Set.range (f a).left) := fun a => by
      have := hf a
      exact (Scheme.Hom.isOpenMap (f a).left).isOpen_range
    let U : W.left.Opens := ⨆ a, ⟨Set.range (f a).left, ho a⟩
    have hU : U = ⊤ := by
      refine hE W U fun w hw => ?_
      obtain ⟨i, t, ht⟩ := Set.mem_iUnion.1 (hs hw)
      obtain rfl : t = default := Subsingleton.elim _ _
      obtain ⟨x', hx'⟩ := Scheme.pointSmallEtaleFiberObjToPreimage_surjective (s i) ht W ⟨w, rfl⟩
      obtain ⟨V, g, ⟨Z, p, _, ⟨a⟩, rfl⟩, y, hy⟩ := hR ⟨_, ⟨i⟩⟩ x'
      refine TopologicalSpace.Opens.mem_iSup.2 ⟨a, ?_⟩
      refine ⟨(Scheme.pointSmallEtaleFiberObjToPreimage (s i) (s₀ := s i default) rfl (y ≫ (Scheme.Etale.forget X).map p)).1, ?_⟩
      rw [Subtype.ext_iff, ← hy] at hx'
      exact hx'
    ext w
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    have hw : w ∈ U := by rw [hU]; trivial
    obtain ⟨a, v, hv⟩ := TopologicalSpace.Opens.mem_iSup.1 hw
    exact ⟨a, v, hv⟩)

/-- VIII.3.13 a): on a Jacobson scheme, for example a scheme that is locally of finite type over a field, the closed points satisfy the condition. -/
theorem isEtaleVeryDense_closedPoints [JacobsonSpace X] : IsEtaleVeryDense (closedPoints X) := by
  intro W U hU
  let h : W.left ⟶ X := W.hom
  have hW : Etale h := W.prop
  have hft : LocallyOfFiniteType h := inferInstance
  have hJ : JacobsonSpace W.left := LocallyOfFiniteType.jacobsonSpace h
  by_contra hne
  -- The complement is closed and has a closed point.
  let Z : Set W.left := (U : Set W.left)ᶜ
  have hZ : IsClosed Z := U.isOpen.isClosed_compl
  have hZe : (Z ∩ closedPoints W.left).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h1 : Z = ∅ := by
      rw [← closure_inter_closedPoints hZ, h, closure_empty]
    refine hne (TopologicalSpace.Opens.ext ?_)
    rw [← compl_compl (U : Set W.left)]
    change Zᶜ = _
    rw [h1, Set.compl_empty]
    rfl
  obtain ⟨w, hwZ, hw⟩ := hZe
  exact hwZ (hU w (h.closePoints_subset_preimage_closedPoints hw))

/-- VIII.3.13 a): on a Jacobson scheme the stalks at geometric points over the closed points form a conservative family. -/
theorem isConservative_closedPoints [JacobsonSpace X] {ι : Type*} {Ω : ι → Type u} [∀ i, Field (Ω i)] [∀ i, IsSepClosed (Ω i)]
    (s : ∀ i, Spec (.of (Ω i)) ⟶ X) (hs : closedPoints X ⊆ ⋃ i, Set.range (s i)) :
    (ObjectProperty.ofObj (fun i => Scheme.pointSmallEtale (s i))).IsConservativeFamilyOfPoints :=
  isConservative_of_veryDense isEtaleVeryDense_closedPoints s hs

end SGA.SGA4.ExposeVIII
