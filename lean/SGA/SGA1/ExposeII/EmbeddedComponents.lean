/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import SGA.SGA1.ExposeII.Depth

/-!
# SGA 1, Exposé II, remark after (3.2): embedded components

After formula (3.2), SGA says: if `f : X ⟶ Y` is smooth at `x` and `y = f(x)`, then `𝒪_x` has no embedded
components if and only if `𝒪_y` has none (`noEmbeddedComponents_iff_of_mem_smoothLocus`).

A point `x'` with `x' ⤳ x` gives a prime ideal of `𝒪_x`, with local ring `𝒪_{x'}`. This prime ideal is
associated if and only if `depth 𝒪_{x'} = 0`, and minimal if and only if `dim 𝒪_{x'} = 0`. So "`𝒪_x` has no
embedded components" is written here as: `depth 𝒪_{x'} = 0` implies `dim 𝒪_{x'} = 0`, for every `x' ⤳ x`
(`HasNoEmbeddedComponentsAt`).
-/

universe u

open AlgebraicGeometry CategoryTheory IsLocalRing

namespace SGA.SGA1.ExposeII

/-- The local ring of `X` at `x` has no embedded components: every associated prime ideal is minimal. The
prime ideals are the points `x' ⤳ x`; an associated one has depth `0`, a minimal one has dimension `0`. -/
def HasNoEmbeddedComponentsAt (X : Scheme.{u}) (x : X) : Prop :=
  ∀ x' : X, x' ⤳ x →
    (maximalIdeal (X.presheaf.stalk x')).depth (X.presheaf.stalk x') = 0 →
      ringKrullDim (X.presheaf.stalk x') = 0

variable {X Y : Scheme.{u}}

/-- The points of the fibre over `y` lie over `y`. -/
lemma apply_fiberι (f : X ⟶ Y) (y : Y) (z : f.fiber y) : f (f.fiberι y z) = y := by
  have h : f.fiberι y z ∈ f ⁻¹' {y} := by
    rw [← f.range_fiberι y]
    exact Set.mem_range_self z
  exact h

/-- The local ring of a fibre at a point, for two names of the same point. -/
lemma ringKrullDim_stalk_fiber_congr (f : X ⟶ Y) (y : Y) (z : f.fiber y) (x : X)
    (h : f.fiberι y z = x) :
    ringKrullDim ((f.fiber (f x)).presheaf.stalk (f.asFiber x)) =
      ringKrullDim ((f.fiber y).presheaf.stalk z) := by
  have hy : f x = y := h ▸ apply_fiberι f y z
  subst hy
  obtain rfl : f.asFiber x = z :=
    (f.fiberι (f x)).isEmbedding.injective ((f.fiberι_asFiber x).trans h.symm)
  rfl

/-- The generic point of an irreducible component has a local ring of dimension `0`. -/
lemma exists_specializes_ringKrullDim_eq_zero (F : Scheme.{u}) (z₀ : F) :
    ∃ z : F, z ⤳ z₀ ∧ ringKrullDim (F.presheaf.stalk z) = 0 := by
  have hirr : IsIrreducible (irreducibleComponent z₀) := isIrreducible_irreducibleComponent
  have hgen := hirr.isGenericPoint_genericPoint isClosed_irreducibleComponent
  refine ⟨hirr.genericPoint, hgen.specializes mem_irreducibleComponent, ?_⟩
  rw [ringKrullDim_stalk_eq_coheight]
  have hmax : IsMax hirr.genericPoint := by
    intro w hw
    have hw' : w ⤳ hirr.genericPoint := hw
    have hsub : irreducibleComponent z₀ ⊆ closure {w} := by
      rw [← hgen.def]
      exact closure_minimal (Set.singleton_subset_iff.2 hw'.mem_closure) isClosed_closure
    have hmaxc := (irreducibleComponent_mem_irreducibleComponents z₀).2
      isIrreducible_singleton.closure hsub
    have hwmem : w ∈ irreducibleComponent z₀ := hmaxc (subset_closure rfl)
    exact hgen.specializes hwmem
  rw [Order.coheight_eq_zero.2 hmax]
  rfl

/-- A point of dimension `0` in the fibre of a smooth morphism, above a generization of `f(x)`. -/
lemma exists_specializes_of_mem_smoothLocus (f : X ⟶ Y) [LocallyOfFinitePresentation f] {x : X}
    (hx : x ∈ f.smoothLocus) {y' : Y} (hy' : y' ⤳ f x) :
    ∃ x' : X, x' ⤳ x ∧ f x' = y' ∧
      ringKrullDim ((f.fiber (f x')).presheaf.stalk (f.asFiber x')) = 0 := by
  have hsm : Smooth (f.smoothLocus.ι ≫ f) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact Scheme.Opens.ι_preimage_self _
  have hgen := Flat.generalizingMap (f.smoothLocus.ι ≫ f)
  obtain ⟨u, hu, huy⟩ := hgen (a := (⟨x, hx⟩ : f.smoothLocus)) (b := y') hy'
  have hux : f.smoothLocus.ι u ⤳ x := hu.map f.smoothLocus.ι.continuous
  have hfu : f (f.smoothLocus.ι u) = y' := huy
  obtain ⟨z, hz, hz0⟩ := exists_specializes_ringKrullDim_eq_zero (f.fiber y')
    ((f.fiberHomeo y').symm ⟨f.smoothLocus.ι u, hfu⟩)
  have hz' : f.fiberι y' z ⤳ f.smoothLocus.ι u := by
    have := hz.map (f.fiberι y').continuous
    rwa [f.fiberι_fiberHomeo_symm y'] at this
  refine ⟨f.fiberι y' z, hz'.trans hux,
    apply_fiberι f y' z, ?_⟩
  rw [ringKrullDim_stalk_fiber_congr f y' z _ rfl, hz0]

/-- II, remark after (3.2): if `f` is smooth at `x` and `Y` is locally noetherian, then `𝒪_x` has no embedded
components if and only if `𝒪_{f(x)}` has none. -/
theorem noEmbeddedComponents_iff_of_mem_smoothLocus (f : X ⟶ Y) [LocallyOfFinitePresentation f]
    [IsLocallyNoetherian Y] {x : X} (hx : x ∈ f.smoothLocus) :
    HasNoEmbeddedComponentsAt X x ↔ HasNoEmbeddedComponentsAt Y (f x) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hnn (A : Type u) [CommRing A] [Nontrivial A] : (0 : WithBot ℕ∞) ≤ ringKrullDim A :=
    ringKrullDim_nonneg_of_nontrivial
  constructor
  · intro h y' hy' hd
    obtain ⟨x', hx', rfl, hfib⟩ := exists_specializes_of_mem_smoothLocus f hx hy'
    have hx'm : x' ∈ f.smoothLocus := hx'.mem_open f.smoothLocus.2 hx
    have h1 := depth_stalk_eq_add_ringKrullDim_of_mem_smoothLocus f hx'm
    have h2 := ringKrullDim_stalk_eq_add_of_flat_at f x' (flat_stalkMap_of_mem_smoothLocus f hx'm)
    rw [hfib, add_zero, hd] at h1
    rw [hfib, add_zero] at h2
    rw [← h2]
    exact h x' hx' (by exact_mod_cast h1)
  · intro h x' hx' hd
    have hx'm : x' ∈ f.smoothLocus := hx'.mem_open f.smoothLocus.2 hx
    have h1 := depth_stalk_eq_add_ringKrullDim_of_mem_smoothLocus f hx'm
    have h2 := ringKrullDim_stalk_eq_add_of_flat_at f x' (flat_stalkMap_of_mem_smoothLocus f hx'm)
    rw [hd] at h1
    obtain ⟨n, hn⟩ := WithBot.ne_bot_iff_exists.1 (ne_bot_of_le_ne_bot WithBot.zero_ne_bot
      (hnn ((f.fiber (f x')).presheaf.stalk (f.asFiber x'))))
    rw [← hn, ← WithBot.coe_add, WithBot.coe_inj, eq_comm, add_eq_zero] at h1
    rw [h2, ← hn, h1.2, h (f x') (hx'.map f.continuous) h1.1, WithBot.coe_zero, add_zero]

end SGA.SGA1.ExposeII
