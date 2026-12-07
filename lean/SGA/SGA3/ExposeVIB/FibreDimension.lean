/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIB.IdentityComponentFlat
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.Constructible
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.LowerSemicontinuity
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.Openness

/-!
# SGA 3, Exposé VI_B, 4.1 and 4.3: the dimension of the fibres

Let `G` be a group scheme over `S`.

* `isOpen_setOf_dimension_le`: 4.1 (i), if `G` is locally of finite type, `s ↦ dim G_s` is upper
  semicontinuous.
* `isClopen_setOf_dimension_le`: 4.3, if `G` is flat and locally of finite presentation, then the points `s`
  with `dim G_s ≤ n` form an open and closed subset, for every `n`. So `s ↦ dim G_s` is locally constant.

SGA's 4.1 is about schemes with a section whose fibres have their full dimension at the section.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.GroupScheme MonoidalCategory
open CartesianMonoidalCategory MonObj Topology

namespace SGA.SGA3.ExposeVIB

variable {S : Scheme.{u}} (G : Over S) [GrpObj G]

/-- The dimension of a fibre is its dimension at any of its points, for instance at the unit. -/
lemma dimensionAt_eq [LocallyOfFiniteType G.hom] (x : G.left) :
    topologicalKrullDimAt (G.hom.fiber (G.hom x)) (G.hom.asFiber x) =
      topologicalKrullDim (fibre G (G.hom x)).left := by
  have hG : LocallyOfFiniteType (fibreGrp G (G.hom x)).X.hom := locallyOfFiniteType_fibre G (G.hom x)
  exact ExposeVIA.topologicalKrullDimAt_eq (fibreGrp G (G.hom x)) (G.hom.asFiber x)

/-- VI_B 4.1 (i), for group schemes: if `G` is locally of finite type over `S`, the function `s ↦ dim G_s` is
upper semicontinuous. -/
theorem isOpen_setOf_dimension_le [LocallyOfFiniteType G.hom] (n : ℕ) :
    IsOpen {s : S | topologicalKrullDim (fibre G s).left ≤ n} := by
  have h : {s : S | topologicalKrullDim (fibre G s).left ≤ n} =
      (η[G] : 𝟙_ (Over S) ⟶ G).left ⁻¹'
        {x : G.left | topologicalKrullDimAt (G.hom.fiber (G.hom x)) (G.hom.asFiber x) ≤ n} := by
    ext s
    change _ ↔ topologicalKrullDimAt _ (G.hom.asFiber _) ≤ _
    rw [dimensionAt_eq, hom_one']
    rfl
  rw [h]
  exact (isOpen_setOf_fiberDimensionAt_le G.hom n).preimage
    (η[G] : 𝟙_ (Over S) ⟶ G).left.continuous

/-- An open subset of `G` which contains the unit section has fibres of the same dimension as `G`. -/
lemma fiberDimension_comp_ι [LocallyOfFiniteType G.hom] (W : G.left.Opens)
    (hW : ∀ s : S, (η[G] : 𝟙_ (Over S) ⟶ G).left s ∈ W) (s : S) :
    (W.ι ≫ G.hom).fiberDimension s = G.hom.fiberDimension s := by
  change topologicalKrullDim ((W.ι ≫ G.hom).fiber s) = topologicalKrullDim (fibre G s).left
  let φ : (W.ι ≫ G.hom).fiber s ⟶ (fibre G s).left :=
    (pullbackRightPullbackFstIso G.hom (S.fromSpecResidueField s) W.ι).inv ≫ pullback.snd _ _
  have hφo : IsOpenImmersion φ := inferInstance
  refine le_antisymm φ.isOpenEmbedding.isInducing.topologicalKrullDim_le ?_
  -- a point of the fibre
  have hs : (W.ι ≫ G.hom) ⟨_, hW s⟩ = s := hom_one' (G := G) s
  obtain ⟨z, -⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback
    (f := W.ι ≫ G.hom) (g := S.fromSpecResidueField s) ⟨_, hW s⟩
    (⊥ : PrimeSpectrum (S.residueField s)) (hs.trans (S.fromSpecResidueField_apply _ _).symm)
  have hG : LocallyOfFiniteType (fibreGrp G s).X.hom := locallyOfFiniteType_fibre G s
  have h1 := ExposeVIA.topologicalKrullDimAt_eq (fibreGrp G s) (φ z)
  have h2 := (topologicalKrullDimAt_isLeast (fibreGrp G s).X.left (φ z)).2
    ⟨Set.range φ, ⟨z, rfl⟩, φ.isOpenEmbedding.isOpen_range, rfl⟩
  have h3 : topologicalKrullDim (Set.range φ) = topologicalKrullDim ((W.ι ≫ G.hom).fiber s) :=
    (IsHomeomorph.topologicalKrullDim_eq _
      (φ.isOpenEmbedding.isEmbedding.toHomeomorph).isHomeomorph).symm
  rw [h1] at h2
  exact h2.trans h3.le

/-- If `G` is flat and locally of finite presentation over `S`, the function `s ↦ dim G_s` is lower
semicontinuous. -/
theorem isOpen_setOf_lt_dimension [Flat G.hom] [LocallyOfFinitePresentation G.hom] (n : ℕ) :
    IsOpen {s : S | (n : WithBot ℕ∞) < topologicalKrullDim (fibre G s).left} := by
  rw [isOpen_iff_forall_mem_open]
  intro s₀ hs₀
  obtain ⟨T, W, hTa, hsT, hWa, -, hWT, hT⟩ := exists_chart G ⊤ s₀ trivial
  have : IsAffine T.toScheme := hTa
  let GT := (Over.pullback T.ι).obj G
  have hl : LocallyOfFinitePresentation GT.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd G.hom T.ι))
  have hf : Flat GT.hom := inferInstanceAs (Flat (pullback.snd G.hom T.ι))
  obtain ⟨h1, h2⟩ := chart_baseChange hWa hWT hT
  let W' : GT.left.Opens := pullback.fst G.hom T.ι ⁻¹ᵁ W
  have : IsAffine W'.toScheme := h1
  have hfp : FinitePresentation (W'.ι ≫ GT.hom) := ⟨inferInstance, inferInstance, inferInstance⟩
  have h3 := (lowerSemicontinuous_iff_isOpen_preimage.mp
    (lowerSemicontinuous_fiberDimension (W'.ι ≫ GT.hom) hfp)) (n : WithBot ℕ∞)
  have h4 : (W'.ι ≫ GT.hom).fiberDimension ⁻¹' Set.Ioi (n : WithBot ℕ∞) =
      T.ι ⁻¹' {s : S | (n : WithBot ℕ∞) < topologicalKrullDim (fibre G s).left} := by
    ext t
    have h5 : (W'.ι ≫ GT.hom).fiberDimension t = G.hom.fiberDimension (T.ι t) := by
      rw [fiberDimension_comp_ι GT W' h2 t]
      exact congrFun (Scheme.Hom.fiberDimension_pullback_snd G.hom T.ι) t
    change (n : WithBot ℕ∞) < _ ↔ _
    rw [h5]
    rfl
  rw [h4] at h3
  refine ⟨T.ι '' (T.ι ⁻¹' {s : S | (n : WithBot ℕ∞) < topologicalKrullDim (fibre G s).left}),
    Set.image_preimage_subset _ _, T.ι.isOpenEmbedding.isOpenMap _ h3, ⟨⟨s₀, hsT⟩, hs₀, rfl⟩⟩

/-- VI_B 4.3: if `G` is flat and locally of finite presentation over `S`, the function `s ↦ dim G_s` is locally
constant: the points with `dim G_s ≤ n` form an open and closed subset. -/
theorem isClopen_setOf_dimension_le [Flat G.hom] [LocallyOfFinitePresentation G.hom] (n : ℕ) :
    IsClopen {s : S | topologicalKrullDim (fibre G s).left ≤ n} := by
  refine ⟨?_, isOpen_setOf_dimension_le G n⟩
  rw [← isOpen_compl_iff]
  have h : {s : S | topologicalKrullDim (fibre G s).left ≤ n}ᶜ =
      {s : S | (n : WithBot ℕ∞) < topologicalKrullDim (fibre G s).left} := by
    ext s
    exact not_le (a := topologicalKrullDim (fibre G s).left) (b := (n : WithBot ℕ∞))
  rw [h]
  exact isOpen_setOf_lt_dimension G n

end SGA.SGA3.ExposeVIB
