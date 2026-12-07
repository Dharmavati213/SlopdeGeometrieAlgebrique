/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.NormalizationFinite
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

/-!
# The dimension of the closure of a point

For a scheme `X` locally of finite type over a field `k` and a point `x` of `X`:

* `AlgebraicGeometry.toENat_residueFieldTrdeg_le_topologicalKrullDim_closure`:
  `trdeg_k κ(x) ≤ dim {x}‾`;
* `AlgebraicGeometry.topologicalKrullDim_le_ringKrullDim_stalk_add_topologicalKrullDim_closure`:
  if `X` is integral, `dim X ≤ dim 𝒪_{X,x} + dim {x}‾` (EGA IV 5.2.1; the two sides are in fact
  equal, a scheme of finite type over a field being catenary and equidimensional when integral).

The first is the dimension formula `dim_z Z = dim 𝒪_{Z,z} + trdeg_k κ(z)` (EGA IV 5.2.1) applied to
the closed subscheme `Z = {x}‾` at its point `x`.

## References

* [EGA IV₂, §5.2]
* [Stacks Project, Tag 02JX](https://stacks.math.columbia.edu/tag/02JX)
-/

universe u

open CategoryTheory TopologicalSpace Topology

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-- For a point `x` of a scheme locally of finite type over a field `k`, the transcendence degree
of `κ(x)` over `k` is at most the dimension of the closure of `x`. -/
theorem toENat_residueFieldTrdeg_le_topologicalKrullDim_closure {R : CommRingCat.{u}}
    (hR : IsField R) (f : X ⟶ Spec R) [LocallyOfFiniteType f] (x : X) :
    ((f.residueFieldTrdeg x).toENat : WithBot ℕ∞) ≤
      topologicalKrullDim (closure ({x} : Set X)) := by
  -- the reduced closed subscheme `Z` with underlying space the closure of `x`
  let I : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩
  have hrange : Set.range I.subschemeι = closure ({x} : Set X) := by
    rw [I.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  obtain ⟨η, hη⟩ : x ∈ Set.range I.subschemeι := hrange ▸ subset_closure rfl
  -- the dimension formula on `Z` at the point above `x`
  have h1 := localTopologicalKrullDim_eq_ringKrullDim_stalk_add_residueFieldTrdeg hR
    (I.subschemeι ≫ f) η
  have h2 : (I.subschemeι ≫ f).residueFieldTrdeg η = f.residueFieldTrdeg x := by
    rw [Scheme.Hom.residueFieldTrdeg_comp, hη,
      Scheme.Hom.residueFieldTrdeg_eq_zero_of_surjective I.subschemeι η
        (Scheme.Hom.residueFieldMap_surjective I.subschemeι η), add_zero]
  rw [h2] at h1
  -- `Z` is homeomorphic to the closure of `x`
  have hdim : topologicalKrullDim I.subscheme ≤ topologicalKrullDim (closure ({x} : Set X)) :=
    (I.subschemeι.isEmbedding.codRestrict (closure ({x} : Set X))
      fun z ↦ hrange ▸ Set.mem_range_self z).isInducing.topologicalKrullDim_le
  calc ((f.residueFieldTrdeg x).toENat : WithBot ℕ∞)
      ≤ ringKrullDim (I.subscheme.presheaf.stalk η) + (f.residueFieldTrdeg x).toENat :=
        le_add_of_nonneg_left ringKrullDim_nonneg_of_nontrivial
    _ = localTopologicalKrullDim I.subscheme η := h1.symm
    _ ≤ topologicalKrullDim I.subscheme := localTopologicalKrullDim_le_topologicalKrullDim η
    _ ≤ _ := hdim

/-- For a point `x` of an integral scheme `X` locally of finite type over a field,
`dim X ≤ dim 𝒪_{X,x} + dim {x}‾`. -/
theorem topologicalKrullDim_le_ringKrullDim_stalk_add_topologicalKrullDim_closure [IsIntegral X]
    {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : X) :
    topologicalKrullDim X ≤
      ringKrullDim (X.presheaf.stalk x) + topologicalKrullDim (closure ({x} : Set X)) := by
  have hk : IsField (CommRingCat.of k) := Field.toIsField k
  rw [topologicalKrullDim_eq_iSup_localTopologicalKrullDim]
  refine iSup_le fun y ↦ ?_
  rw [localTopologicalKrullDim_eq_of_isIntegral f y x,
    localTopologicalKrullDim_eq_ringKrullDim_stalk_add_residueFieldTrdeg hk f x]
  exact add_le_add_right (toENat_residueFieldTrdeg_le_topologicalKrullDim_closure hk f x) _

end AlgebraicGeometry
