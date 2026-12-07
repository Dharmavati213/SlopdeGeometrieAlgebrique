/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIB.IdentityComponentOpen
import SGA.SGA3.ExposeVIB.OpenMorphisms

/-!
# SGA 3, Exposé VI_B, 3.10 (ii) and 3.11: smoothness and flatness on the fibres

* `smooth_iff_flat_and_fibres`: 3.10, (i) ⇔ (ii), if the fibres of `G` are locally of finite type. (SGA
  needs no such assumption, because of 1.3.1.1, which is not done here.)
* `image_neutralLocus_of_flat`, `flat_iff_image_neutralLocus`: 3.11.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.GroupScheme MonoidalCategory
open CartesianMonoidalCategory MonObj Topology

namespace SGA.SGA3.ExposeVIB

variable {S : Scheme.{u}}

/-- The unit point of the fibre. -/
lemma fibreFst_identityPoint (G : Over S) [GrpObj G] (s : S) :
    fibreFst G s (identityPoint (S.residueField s) (fibreGrp G s)) =
      (η[G] : 𝟙_ (Over S) ⟶ G).left s := by
  change pullback.fst G.hom (S.fromSpecResidueField s)
    ((η[fibre G s] : 𝟙_ _ ⟶ fibre G s).left (⊥ : PrimeSpectrum (S.residueField s))) = _
  rw [← Scheme.Hom.comp_apply, one_left_comp_fst, Scheme.Hom.comp_apply]
  congr 1
  exact S.fromSpecResidueField_apply _ _

/-- VI_B 3.10, (i) ⇔ (ii): suppose that the fibres of `G` are locally of finite type. Then `G` is smooth
over `S` at the points of the unit section iff it is flat and locally of finite presentation at these
points and its fibres are smooth. -/
theorem smooth_iff_flat_and_fibres (G : Over S) [GrpObj G]
    (hG : ∀ s, LocallyOfFiniteType (fibre G s).hom) :
    (∀ s, HoldsAt @Smooth G.hom ((η[G] : 𝟙_ (Over S) ⟶ G).left s)) ↔
      (∀ s, HoldsAt flatLfp G.hom ((η[G] : 𝟙_ (Over S) ⟶ G).left s)) ∧
        ∀ s, Smooth (fibre G s).hom := by
  refine ⟨fun h ↦ ⟨fun s ↦ (h s).mono_property HoldsAt.smooth_le, fun s ↦ ?_⟩, fun ⟨h1, h2⟩ s ↦ ?_⟩
  · have := hG s
    refine smooth_structure_of_holdsAt (fibre G s)
      (x := identityPoint (S.residueField s) (fibreGrp G s)) ?_
    refine HoldsAt.of_isPullback (IsPullback.of_hasPullback G.hom (S.fromSpecResidueField s)) ?_
    have h1 := h s
    rw [← fibreFst_identityPoint] at h1
    exact h1
  · obtain ⟨X, hsX, hX⟩ := h1 s
    have := hX.1
    have := hX.2
    have := h2 s
    -- the fibre of `X` at `s`
    have h3 : Smooth (pullback.snd (X.ι ≫ G.hom) (S.fromSpecResidueField s)) := by
      rw [← pullbackRightPullbackFstIso_inv_snd_snd]
      have h4 : Smooth (pullback.snd G.hom (S.fromSpecResidueField s)) := h2 s
      infer_instance
    obtain ⟨y, hy, -⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback
      (f := X.ι ≫ G.hom) (g := S.fromSpecResidueField s) ⟨_, hsX⟩
      (⊥ : PrimeSpectrum (S.residueField s))
      ((hom_one' (G := G) s).trans (S.fromSpecResidueField_apply _ _).symm)
    have h5 := (holdsAt_smooth_iff_of_flat
      (IsPullback.of_hasPullback (X.ι ≫ G.hom) (S.fromSpecResidueField s)) y
      (Flat.stalkMap _ _)).mp (HoldsAt.of_prop h3 y)
    rw [hy] at h5
    exact (HoldsAt.comp_ι_iff X ⟨_, hsX⟩).mp h5

variable {G H : Over S} [GrpObj G] [GrpObj H] (u : G ⟶ H) [IsMonHom u]

/-- The image of `neutralLocus G`, in terms of the fibres. -/
lemma image_neutralLocus_iff : u.left '' neutralLocus G = neutralLocus H ↔
    ∀ s, (fibreMap u s).left '' connectedComponent (identityPoint (S.residueField s) (fibreGrp G s)) =
      connectedComponent (identityPoint (S.residueField s) (fibreGrp H s)) := by
  constructor
  · intro h s
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      rw [← fibreFst_mem_neutralLocus_iff] at hy ⊢
      rw [← Scheme.Hom.comp_apply, ← (isPullback_fibreMap u s).w, Scheme.Hom.comp_apply]
      exact map_mem_neutralLocus G u hy
    · intro z hz
      rw [← fibreFst_mem_neutralLocus_iff, ← h] at hz
      obtain ⟨x, hx, hxz⟩ := hz
      obtain ⟨y, hy, hyz⟩ := AlgebraicGeometry.Scheme.exists_preimage_of_isPullback
        (isPullback_fibreMap u s) x z hxz
      refine ⟨y, ?_, hyz⟩
      rw [← fibreFst_mem_neutralLocus_iff, hy]
      exact hx
  · intro h
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact map_mem_neutralLocus G u hx
    · intro z hz
      obtain ⟨z', hz'⟩ := exists_fibreFst_eq H z
      rw [← hz', fibreFst_mem_neutralLocus_iff, ← h] at hz
      obtain ⟨y, hy, hyz⟩ := hz
      refine ⟨fibreFst G _ y, (fibreFst_mem_neutralLocus_iff G _ y).mpr hy, ?_⟩
      rw [← Scheme.Hom.comp_apply, (isPullback_fibreMap u _).w, Scheme.Hom.comp_apply, hyz, hz']

/-- VI_B 3.11, first half: let `G` and `H` be locally of finite presentation over `S`. If `u` is flat,
then it sends `neutralLocus G` onto `neutralLocus H`. -/
theorem image_neutralLocus_of_flat [LocallyOfFinitePresentation G.hom]
    [LocallyOfFinitePresentation H.hom] [Flat u.left] :
    u.left '' neutralLocus G = neutralLocus H := by
  rw [image_neutralLocus_iff]
  intro s
  have hG : LocallyOfFiniteType (fibreGrp G s).X.hom := locallyOfFiniteType_fibre G s
  have hH : LocallyOfFiniteType (fibreGrp H s).X.hom := locallyOfFiniteType_fibre H s
  have hu : LocallyOfFinitePresentation u.left := locallyOfFinitePresentation_left u
  have h1 : Flat (fibreMap u s).left :=
    MorphismProperty.of_isPullback (P := @Flat) (isPullback_fibreMap u s) ‹_›
  have h2 : LocallyOfFinitePresentation (fibreMap u s).left :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) (isPullback_fibreMap u s) ‹_›
  have h3 : UniversallyOpen (fibreMap u s).left := inferInstance
  exact ((universallyOpen_tfae (G := fibreGrp G s) (H := fibreGrp H s) (fibreMap u s)).out 1 5).mp h3

/-- VI_B 3.11: let `G` and `H` be locally of finite presentation over `S`. Suppose that `G` is flat over
`S`, and that the fibres of `H` are reduced. Then `u` is flat iff it sends `neutralLocus G` onto
`neutralLocus H`. -/
theorem flat_iff_image_neutralLocus [LocallyOfFinitePresentation G.hom]
    [LocallyOfFinitePresentation H.hom] [Flat G.hom] (hH : ∀ s, IsReduced (fibre H s).left) :
    Flat u.left ↔ u.left '' neutralLocus G = neutralLocus H := by
  refine ⟨fun _ ↦ image_neutralLocus_of_flat u, fun h ↦ ?_⟩
  rw [image_neutralLocus_iff] at h
  refine Flat.of_stalkMap _ fun x ↦ ?_
  rw [flat_stalkMap_iff]
  let s := G.hom x
  have hGl : LocallyOfFiniteType (fibreGrp G s).X.hom := locallyOfFiniteType_fibre G s
  have hHl : LocallyOfFiniteType (fibreGrp H s).X.hom := locallyOfFiniteType_fibre H s
  have := hH s
  obtain ⟨y, hy⟩ := ((universallyOpen_tfae (G := fibreGrp G s) (H := fibreGrp H s)
    (fibreMap u s)).out 5 6).mp (h s)
  exact flat_of_genericPoint_mem_range (fibreMap u s) hy

end SGA.SGA3.ExposeVIB
