/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIA.ArtinianGroups
import SGA.SGA3.ExposeVIB.MorphismsOverField
import SGA.SGA3.ExposeVIB.OpenMorphisms
import SGA.Foundations.GroupScheme.Basic
import SGA.Foundations.GroupScheme.KernelOverField
import SGA.SGA3.ExposeVIA.Homomorphisms
import StacksFrontier.AlgebraicGeometry.Morphisms.Open.Generizing
import StacksFrontier.AlgebraicGeometry.Morphisms.Open.OverField
import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.BaseChange
import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.FiberCriterion
import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.Fibers
import StacksFrontier.AlgebraicGeometry.ResidueFieldClosedImmersion
import StacksFrontier.AlgebraicGeometry.Flatness.ThickeningBaseChange
import StacksFrontier.AlgebraicGeometry.Morphisms.FlatMorphisms.PointwiseBaseChange
import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber

/-!
# SGA 3, Exposé VI_B, §1 over an artinian local ring: 1.2–1.4.2, in part

SGA states §1 over an artinian local ring `A`; `MorphismsOverField` has the case of a field.

* `universallyOpen_of_isArtinianRing`: every `A`-scheme is universally open over `A`.
* `isDominant_pullback_map_of_isArtinianRing`: **1.2.1**, a product of two quasi-compact dominant
  morphisms is quasi-compact and dominant.
* `isClosed_range_of_isArtinianRing`: **1.2**, first assertion: the image of a quasi-compact
  homomorphism of group schemes locally of finite type over `A` is closed. As for VI_A
  (`ArtinianGroups`), `H ⊗_A k ⟶ H` is a homeomorphism.
* `universallyOpen_tfae_of_isArtinianRing`: **1.3.2**: a homomorphism is universally open iff open
  iff open at one point iff `u(G⁰)` is dense in `H⁰` iff `u(G⁰) = H⁰` iff its image contains a
  generic point.
  `G ⊗_A k ⟶ G` is a universally open surjection (a surjective closed immersion), and a
  homeomorphism preserves generic points (`homeomorph_mem_genericPoints_iff`).
* `isProper_iff_fiber_of_isArtinianRing`: **1.4**, (i) ⇔ (ii): proper iff one nonempty fibre is
  proper (a fibre of `u ⊗_A k` is a base change of one of `u`, by mathlib's
  `isPullback_fiberToSpecResidueField_of_isPullback`).
* `isProper_iff_kernel_of_isArtinianRing`: **1.4**, (i) ⇔ (iii): a quasi-compact homomorphism is
  proper iff its kernel is (`isPullback_kernel_pullback`: kernels commute with base change; `G`
  is separated over `A`, VI_A 0.3).
* `locallyQuasiFinite_iff_exists_holdsAt_of_isArtinianRing`: **1.4.1**, (i) ⇔ (ii): locally
  quasi-finite iff quasi-finite at one point (for maps locally of finite type this is a property of
  the fibres as spaces, `locallyQuasiFinite_iff_of_homeomorph`). (i) ⇔ (iii) holds over any base,
  `GroupScheme.locallyQuasiFinite_iff_kernel`.
* `locallyQuasiFinite_hom_iff_exists_holdsAt_of_isArtinianRing`: **1.3.1**, "locally quasi-finite":
  a group locally of finite type over `A`, quasi-finite at one point, is locally quasi-finite.
* `isFinite_connectedComponent_comp_of_isArtinianRing`: **1.4.1**, (i) ⇒ (iv): the restriction
  of a locally quasi-finite homomorphism to a connected component is finite.
* `formallyUnramified_of_holdsAt_of_isArtinianRing`: **1.3**, "unramified": unramified at one
  point implies unramified (Stacks' fibrewise criterion; `G` need not be flat).
* `flat_of_flat_stalkMap_of_isArtinianRing`, `smooth_of_holdsAt_of_isArtinianRing`,
  `etale_of_holdsAt_of_isArtinianRing`: **1.3**, "flat", "smooth", "étale", for `G` flat and
  `H` locally of finite type (Stacks 0CF3, the critère de platitude par fibres for the thickening
  `⊗_A k`, and mathlib's fibrewise criterion for smoothness).
* `formallyUnramified_structure_of_holdsAt_of_isArtinianRing`,
  `smooth_structure_of_holdsAt_of_isArtinianRing`, `etale_structure_of_holdsAt_of_isArtinianRing`:
  **1.3.1**, "unramified", "smooth" and "étale" (`G` locally of finite type, and flat for the
  last two).
* `locallyQuasiFinite_iff_isFinite_of_isArtinianRing`: **1.4.1**, (i) ⇔ (v): a quasi-compact
  homomorphism is locally quasi-finite iff finite (`isProper_of_isProper_baseChange_residue`).
* `tfae_isClosedImmersion_of_isArtinianRing`: **1.4.2**: a quasi-compact homomorphism is a closed
  immersion iff it is a monomorphism iff its kernel is trivial (then the kernel is proper, so `u`
  is proper by 1.4, and a proper monomorphism is a closed immersion).
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.GroupScheme IsLocalRing
open MonoidalCategory CartesianMonoidalCategory MonObj Topology

namespace SGA.SGA3.ExposeVIB

variable {A : Type u} [CommRing A] [IsArtinianRing A] [IsLocalRing A]
  {G H : Over (Spec (.of A))} [GrpObj G] [GrpObj H]

/-- Over an artinian local ring, every morphism to `Spec A` is universally open (its base change
to the residue field is, and `X ⊗_A k ⟶ X` is surjective). -/
lemma universallyOpen_of_isArtinianRing {X : Scheme.{u}} (p : X ⟶ Spec (.of A)) :
    UniversallyOpen p := by
  let q := Spec.map (CommRingCat.ofHom (residue A))
  have : IsClosedImmersion q :=
    IsClosedImmersion.spec_of_surjective _ IsLocalRing.residue_surjective
  have : Surjective q := by
    have := ExposeVIA.subsingleton_spec_of_isArtinianRing_of_isLocalRing (A := A)
    refine ⟨fun _ ↦ ?_⟩
    obtain ⟨y⟩ : Nonempty (Spec (.of (ResidueField A))) := inferInstance
    exact ⟨y, Subsingleton.elim _ _⟩
  have : UniversallyOpen q := universallyOpen_of_isClosedImmersion q
  have : Surjective (pullback.fst p q) :=
    ⟨(ExposeVIA.isHomeomorph_pullback_fst_residue p).surjective⟩
  have : UniversallyOpen (pullback.snd p q) := universallyOpen_of_field _ _
  have : UniversallyOpen (pullback.fst p q ≫ p) := by
    rw [pullback.condition]
    exact MorphismProperty.comp_mem @UniversallyOpen _ _ ‹_› ‹_›
  exact universallyOpen_of_comp_surjective (pullback.fst p q) p

/-- **VI_B 1.2.1** over an artinian local ring: the product of two quasi-compact dominant morphisms
is quasi-compact and dominant. As in SGA, `f ×_A g = (X × g) ∘ (f × Y')`; each factor is a base
change of `f` or `g` along an open morphism (every `A`-scheme is universally open over `A`), and
quasi-compact dominant morphisms stay so after base change along a generalizing map. -/
theorem isDominant_pullback_map_of_isArtinianRing {X X' Y Y' : Scheme.{u}}
    (f : X' ⟶ X) (g : Y' ⟶ Y) (pX : X ⟶ Spec (.of A)) (pY : Y ⟶ Spec (.of A))
    [QuasiCompact f] [IsDominant f] [QuasiCompact g] [IsDominant g] :
    (@QuasiCompact ⊓ @IsDominant : MorphismProperty Scheme.{u})
      (pullback.map (f ≫ pX) (g ≫ pY) pX pY f g (𝟙 _) (by simp) (by simp)) := by
  have hstep : ∀ {A' A B' B : Scheme.{u}} {p : B' ⟶ A'} {a' : B' ⟶ B} {a : A' ⟶ A} {q : B ⟶ A},
      IsPullback p a' a q → IsOpenMap q → QuasiCompact a → IsDominant a →
      QuasiCompact a' ∧ IsDominant a' := by
    intro A' A B' B p a' a q h hq h1 h2
    refine ⟨MorphismProperty.of_isPullback (P := @QuasiCompact) h h1, ?_⟩
    rw [← MorphismProperty.cancel_left_of_respectsIso (P := @IsDominant) h.isoPullback.inv,
      h.isoPullback_inv_snd]
    exact isDominant_pullback_snd_of_liftsGeneralizations a q
      (liftsGeneralizations_of_isOpenMap q hq)
  let m₁ : pullback (f ≫ pX) (g ≫ pY) ⟶ pullback pX (g ≫ pY) :=
    pullback.map _ _ _ _ f (𝟙 _) (𝟙 _) (by simp) (by simp)
  let m₂ : pullback pX (g ≫ pY) ⟶ pullback pX pY :=
    pullback.map _ _ _ _ (𝟙 _) g (𝟙 _) (by simp) (by simp)
  have hm : pullback.map (f ≫ pX) (g ≫ pY) pX pY f g (𝟙 _) (by simp) (by simp) = m₁ ≫ m₂ := by
    apply pullback.hom_ext <;> simp [m₁, m₂]
  have h1 : IsPullback (pullback.fst (f ≫ pX) (g ≫ pY)) m₁ f (pullback.fst pX (g ≫ pY)) := by
    refine IsPullback.of_bot (h₃₁ := g ≫ pY) (v₂₁ := pullback.snd pX (g ≫ pY)) (v₂₂ := pX) ?_
      (by simp [m₁]) (IsPullback.of_hasPullback pX (g ≫ pY))
    have : m₁ ≫ pullback.snd pX (g ≫ pY) = pullback.snd (f ≫ pX) (g ≫ pY) := by simp [m₁]
    rw [this]
    exact IsPullback.of_hasPullback _ _
  have h2 : IsPullback (pullback.snd pX (g ≫ pY)) m₂ g (pullback.snd pX pY) := by
    refine IsPullback.of_bot (h₃₁ := pX) (v₂₁ := pullback.fst pX pY) (v₂₂ := pY) ?_
      (by simp [m₂]) (IsPullback.of_hasPullback pX pY).flip
    have : m₂ ≫ pullback.fst pX pY = pullback.fst pX (g ≫ pY) := by simp [m₂]
    rw [this]
    exact (IsPullback.of_hasPullback _ _).flip
  have o1 : UniversallyOpen (pullback.fst pX (g ≫ pY)) :=
    MorphismProperty.pullback_fst (P := @UniversallyOpen) _ _
      (universallyOpen_of_isArtinianRing (g ≫ pY))
  have o2 : UniversallyOpen (pullback.snd pX pY) :=
    MorphismProperty.pullback_snd (P := @UniversallyOpen) _ _ (universallyOpen_of_isArtinianRing pX)
  obtain ⟨h3, h4⟩ := hstep h1 (pullback.fst pX (g ≫ pY)).isOpenMap ‹_› ‹_›
  obtain ⟨h5, h6⟩ := hstep h2 (pullback.snd pX pY).isOpenMap ‹_› ‹_›
  rw [hm]
  exact ⟨inferInstance, inferInstance⟩

/-- **VI_B 1.2**, first assertion, over an artinian local ring: the image of a quasi-compact
homomorphism `u` of group schemes locally of finite type is closed. Its base change to the residue
field has closed image (the case of a field), and `H ⊗_A k ⟶ H` is a homeomorphism. -/
theorem isClosed_range_of_isArtinianRing [LocallyOfFiniteType G.hom] [LocallyOfFiniteType H.hom]
    (u : G ⟶ H) [IsMonHom u] [QuasiCompact u.left] : IsClosed (Set.range u.left) := by
  let q := Spec.map (CommRingCat.ofHom (residue A))
  let uk := (Over.pullback q).map u
  have hsq := isPullback_pullback_map_left q u
  have : QuasiCompact uk.left :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) hsq inferInstance
  have : LocallyOfFiniteType ((Over.pullback q).obj G).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.hom q))
  have : LocallyOfFiniteType ((Over.pullback q).obj H).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd H.hom q))
  have hk : IsClosed (Set.range uk.left) := isClosed_range uk
  have hG := ExposeVIA.isHomeomorph_pullback_fst_residue G.hom
  have hH := ExposeVIA.isHomeomorph_pullback_fst_residue H.hom
  have hrange : Set.range u.left = pullback.fst H.hom q '' Set.range uk.left := by
    rw [← Set.range_comp, ← hG.surjective.range_comp]
    change Set.range ⇑(pullback.fst G.hom q ≫ u.left) =
      Set.range ⇑(uk.left ≫ pullback.fst H.hom q)
    rw [hsq.w]
  rw [hrange]
  exact hH.isClosedMap _ hk

/-- A homeomorphism preserves generic points (one direction). -/
lemma homeomorph_symm_mem_genericPoints {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {y : Y} (hy : y ∈ genericPoints Y) : e.symm y ∈ genericPoints X := by
  have h := preimage_mem_irreducibleComponents hy e.isOpenEmbedding
    ⟨y, subset_closure rfl, ⟨e.symm y, e.apply_symm_apply y⟩⟩
  have hs : (e : X → Y) ⁻¹' {y} = {e.symm y} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by rw [← h, e.symm_apply_apply], fun h ↦ by rw [h, e.apply_symm_apply]⟩
  change closure {e.symm y} ∈ irreducibleComponents X
  rwa [e.preimage_closure, hs] at h

/-- A homeomorphism preserves generic points. -/
lemma homeomorph_mem_genericPoints_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) : e x ∈ genericPoints Y ↔ x ∈ genericPoints X := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa using homeomorph_symm_mem_genericPoints e h
  · simpa using homeomorph_symm_mem_genericPoints e.symm h


/-- **VI_B 1.3.2**, over an artinian local ring: for a homomorphism `u` of group schemes locally of
finite type, (i) `u` is universally open iff (ii) it is open iff (iii) it is open at one point iff
(iv) `u(G⁰)` is dense in `H⁰` iff (iv') `u(G⁰) = H⁰` iff (v) its image contains a generic point of
`H`. (`G⁰` is the connected component of the unit point.) -/
theorem universallyOpen_tfae_of_isArtinianRing (G H : Grp (Over (Spec (.of A))))
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] (u : G.X ⟶ H.X) [IsMonHom u] :
    [UniversallyOpen u.left, IsOpenMap u.left,
      ∃ x : G.X.left, 𝓝 (u.left x) ≤ Filter.map u.left (𝓝 x),
      connectedComponent ((η[H.X] : 𝟙_ (Over (Spec (.of A))) ⟶ H.X).left (closedPoint A)) ⊆
        closure (u.left '' connectedComponent
          ((η[G.X] : 𝟙_ (Over (Spec (.of A))) ⟶ G.X).left (closedPoint A))),
      u.left '' connectedComponent
          ((η[G.X] : 𝟙_ (Over (Spec (.of A))) ⟶ G.X).left (closedPoint A)) =
        connectedComponent ((η[H.X] : 𝟙_ (Over (Spec (.of A))) ⟶ H.X).left (closedPoint A)),
      ∃ x : G.X.left, u.left x ∈ genericPoints H.X.left].TFAE := by
  let q := Spec.map (CommRingCat.ofHom (residue A))
  let Gk := (GroupScheme.baseChange q).obj G
  let Hk := (GroupScheme.baseChange q).obj H
  let uk : Gk.X ⟶ Hk.X := (Over.pullback q).map u
  have hsq := isPullback_pullback_map_left q u
  have : LocallyOfFiniteType Gk.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom q))
  have : LocallyOfFiniteType Hk.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd H.X.hom q))
  have : IsMonHom uk := GroupScheme.isMonHom_pullback_map q u
  let eG : Gk.X.left ≃ₜ G.X.left :=
    (ExposeVIA.isHomeomorph_pullback_fst_residue G.X.hom).homeomorph
  let eH : Hk.X.left ≃ₜ H.X.left :=
    (ExposeVIA.isHomeomorph_pullback_fst_residue H.X.hom).homeomorph
  have hw (y : Gk.X.left) : u.left (eG y) = eH (uk.left y) :=
    congrArg (fun f : Gk.X.left ⟶ H.X.left ↦ f y) hsq.w
  have : IsClosedImmersion q :=
    IsClosedImmersion.spec_of_surjective _ IsLocalRing.residue_surjective
  have : Surjective q := by
    have := ExposeVIA.subsingleton_spec_of_isArtinianRing_of_isLocalRing (A := A)
    refine ⟨fun _ ↦ ?_⟩
    obtain ⟨y⟩ : Nonempty (Spec (.of (ResidueField A))) := inferInstance
    exact ⟨y, Subsingleton.elim _ _⟩
  have hπH : UniversallyOpen (pullback.fst H.X.hom q) :=
    universallyOpen_of_isClosedImmersion _
  -- `u` is universally open iff `uk` is
  have huk : UniversallyOpen uk.left → UniversallyOpen u.left := fun hk ↦ by
    have : UniversallyOpen (pullback.fst G.X.hom q ≫ u.left) := by
      rw [hsq.w]
      exact MorphismProperty.comp_mem @UniversallyOpen _ _ hk hπH
    exact universallyOpen_of_comp_surjective (pullback.fst G.X.hom q) u.left
  have hukOpen : UniversallyOpen u.left → UniversallyOpen uk.left := fun h ↦
    MorphismProperty.of_isPullback (P := @UniversallyOpen) hsq h
  -- the components of the unit
  have hCG := ExposeVIA.image_connectedComponent_identityPoint G (closedPoint A)
  have hCH := ExposeVIA.image_connectedComponent_identityPoint H (closedPoint A)
  change eG '' _ = _ at hCG
  change eH '' _ = _ at hCH
  have himg (X : Set Gk.X.left) : u.left '' (eG '' X) = eH '' (uk.left '' X) := by
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun y _ ↦ hw y
  have h4 : connectedComponent ((η[H.X] : 𝟙_ _ ⟶ H.X).left (closedPoint A)) ⊆
        closure (u.left '' connectedComponent ((η[G.X] : 𝟙_ _ ⟶ G.X).left (closedPoint A))) ↔
      connectedComponent (identityPoint (ResidueField A) Hk) ⊆
        closure (uk.left '' connectedComponent (identityPoint (ResidueField A) Gk)) := by
    rw [← hCG, ← hCH, himg, ← eH.image_closure, Set.image_subset_image_iff eH.injective]
    exact Iff.rfl
  have h5 : u.left '' connectedComponent ((η[G.X] : 𝟙_ _ ⟶ G.X).left (closedPoint A)) =
        connectedComponent ((η[H.X] : 𝟙_ _ ⟶ H.X).left (closedPoint A)) ↔
      uk.left '' connectedComponent (identityPoint (ResidueField A) Gk) =
        connectedComponent (identityPoint (ResidueField A) Hk) := by
    rw [← hCG, ← hCH, himg, Set.image_eq_image eH.injective]
    exact Iff.rfl
  tfae_have 1 → 2 := fun _ ↦ u.left.isOpenMap
  tfae_have 2 → 3 := fun h ↦
    ⟨(η[G.X] : 𝟙_ (Over (Spec (.of A))) ⟶ G.X).left (closedPoint A), h.nhds_le _⟩
  tfae_have 1 → 4 := fun h ↦ h4.mpr (((universallyOpen_tfae uk).out 1 4).mp (hukOpen h))
  tfae_have 4 → 1 := fun h ↦ huk (((universallyOpen_tfae uk).out 4 1).mp (h4.mp h))
  tfae_have 1 → 5 := fun h ↦ h5.mpr (((universallyOpen_tfae uk).out 1 5).mp (hukOpen h))
  tfae_have 5 → 1 := fun h ↦ huk (((universallyOpen_tfae uk).out 5 1).mp (h5.mp h))
  tfae_have 3 → 1 := by
    rintro ⟨x, hx⟩
    have huk' : (⇑uk.left : Gk.X.left → Hk.X.left) = eH.symm ∘ u.left ∘ eG := by
      funext y
      simp [hw]
    let xk := eG.symm x
    have hxk : 𝓝 (uk.left xk) ≤ Filter.map uk.left (𝓝 xk) := by
      rw [huk', ← Filter.map_map, ← Filter.map_map, eG.map_nhds_eq]
      simp only [Function.comp_apply, xk, Homeomorph.apply_symm_apply]
      rw [← eH.symm.map_nhds_eq]
      exact Filter.map_mono hx
    exact huk (((universallyOpen_tfae uk).out 3 1).mp (by exact ⟨xk, hxk⟩))
  tfae_have 1 → 6 := fun h ↦ by
    have : UniversallyOpen uk.left := hukOpen h
    obtain ⟨xk, hxk⟩ := ((universallyOpen_tfae uk).out 1 6).mp this
    refine ⟨eG xk, ?_⟩
    rw [hw, homeomorph_mem_genericPoints_iff]
    exact hxk
  tfae_have 6 → 1 := by
    rintro ⟨x, hx⟩
    have hxk : uk.left (eG.symm x) ∈ genericPoints Hk.X.left := by
      rw [← homeomorph_mem_genericPoints_iff eH, ← hw, Homeomorph.apply_symm_apply]
      exact hx
    exact huk (((universallyOpen_tfae uk).out 6 1).mp (by exact ⟨eG.symm x, hxk⟩))
  tfae_finish

/-- The formation of the kernel commutes with base change. -/
lemma isPullback_kernel_pullback {S S' : Scheme.{u}} (f : S' ⟶ S) {N G H : Over S} [GrpObj G]
    [GrpObj H] {u : G ⟶ H} [IsMonHom u] {i : N ⟶ G} (hN : IsPullback i (toUnit N) u η[H]) :
    IsPullback ((Over.pullback f).map i) (toUnit _) ((Over.pullback f).map u)
      η[(Over.pullback f).obj H] := by
  have h := hN.map (Over.pullback f)
  refine IsPullback.of_iso h (Iso.refl _) (Iso.refl _)
    (Functor.Monoidal.εIso (Over.pullback f)).symm (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · exact toUnit_unique _ _
  · simp
  · change _ ≫ 𝟙 _ = (Functor.Monoidal.εIso (Over.pullback f)).inv ≫
      (Functor.LaxMonoidal.ε (Over.pullback f) ≫ (Over.pullback f).map η[H])
    rw [Category.comp_id, ← Category.assoc]
    change _ = ((Functor.Monoidal.εIso (Over.pullback f)).inv ≫
      (Functor.Monoidal.εIso (Over.pullback f)).hom) ≫ _
    rw [Iso.inv_hom_id, Category.id_comp]


omit [GrpObj H] in
/-- Over an artinian local ring, a homomorphism of group schemes locally of finite type is proper
if its base change to the residue field is. -/
lemma isProper_of_isProper_baseChange_residue [LocallyOfFiniteType G.hom]
    [LocallyOfFiniteType H.hom] (u : G ⟶ H)
    (hk : IsProper ((Over.pullback (Spec.map (CommRingCat.ofHom (residue A)))).map u).left) :
    IsProper u.left := by
  let q := Spec.map (CommRingCat.ofHom (residue A))
  have hsq := isPullback_pullback_map_left q u
  have : IsClosedImmersion q :=
    IsClosedImmersion.spec_of_surjective _ IsLocalRing.residue_surjective
  have : Surjective q := by
    have := ExposeVIA.subsingleton_spec_of_isArtinianRing_of_isLocalRing (A := A)
    refine ⟨fun _ ↦ ?_⟩
    obtain ⟨y⟩ : Nonempty (Spec (.of (ResidueField A))) := inferInstance
    exact ⟨y, Subsingleton.elim _ _⟩
  have hc : IsProper (pullback.fst G.hom q ≫ u.left) := by
    rw [hsq.w]
    exact MorphismProperty.comp_mem @IsProper _ _ hk inferInstance
  have h1 : UniversallyClosed u.left :=
    UniversallyClosed.of_comp_surjective (pullback.fst G.hom q) _
  have h2 : LocallyOfFiniteType u.left := by
    have : LocallyOfFiniteType (u.left ≫ H.hom) := by
      rw [Over.w]
      infer_instance
    exact locallyOfFiniteType_of_comp u.left H.hom
  have h3 : IsSeparated u.left := by
    have : IsSeparated G.hom := ExposeVIA.isSeparated_of_isArtinianRing (Grp.mk G)
    have : IsSeparated (u.left ≫ H.hom) := by
      rw [Over.w]
      infer_instance
    exact IsSeparated.of_comp u.left H.hom
  exact { }

/-- **VI_B 1.4**, (i) ⇔ (iii), over an artinian local ring: a quasi-compact homomorphism `u` of
group schemes locally of finite type is proper iff its kernel is proper. -/
theorem isProper_iff_kernel_of_isArtinianRing [LocallyOfFiniteType G.hom]
    [LocallyOfFiniteType H.hom] (u : G ⟶ H) [IsMonHom u] [QuasiCompact u.left]
    {N : Over (Spec (.of A))} {i : N ⟶ G} (hN : IsPullback i (toUnit N) u η[H]) :
    IsProper u.left ↔ IsProper N.hom := by
  refine ⟨fun h ↦ kernel_of_prop @IsProper hN h, fun h ↦ ?_⟩
  let q := Spec.map (CommRingCat.ofHom (residue A))
  let uk := (Over.pullback q).map u
  have hsq := isPullback_pullback_map_left q u
  have : QuasiCompact uk.left :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) hsq inferInstance
  have : LocallyOfFiniteType ((Over.pullback q).obj G).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.hom q))
  have : LocallyOfFiniteType ((Over.pullback q).obj H).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd H.hom q))
  have : IsProper ((Over.pullback q).obj N).hom :=
    inferInstanceAs (IsProper (pullback.snd N.hom q))
  exact isProper_of_isProper_baseChange_residue u
    ((isProper_iff_kernel uk (isPullback_kernel_pullback q hN)).mpr inferInstance)

/-- For morphisms locally of finite type, being locally quasi-finite is a topological property:
it is invariant under homeomorphisms of the source and target compatible with the maps. -/
lemma locallyQuasiFinite_iff_of_homeomorph {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) (f' : X' ⟶ Y')
    [LocallyOfFiniteType f] [LocallyOfFiniteType f'] (eX : X' ≃ₜ X) (eY : Y' ≃ₜ Y)
    (h : ∀ x', f (eX x') = eY (f' x')) : LocallyQuasiFinite f ↔ LocallyQuasiFinite f' := by
  rw [locallyQuasiFinite_iff_isDiscrete_preimage_singleton,
    locallyQuasiFinite_iff_isDiscrete_preimage_singleton]
  have hpre (y' : Y') : (f : X → Y) ⁻¹' {eY y'} = eX '' ((f' : X' → Y') ⁻¹' {y'}) := by
    ext x
    obtain ⟨x', rfl⟩ := eX.surjective x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, h, eY.injective.eq_iff,
      eX.injective.mem_set_image]
  constructor
  · intro H y'
    have := H (eY y')
    rw [hpre] at this
    have h2 := this.image eX.symm.isEmbedding.isInducing
    rwa [Set.image_image, show (fun x ↦ eX.symm (eX x)) = id from funext eX.symm_apply_apply,
      Set.image_id] at h2
  · intro H y
    obtain ⟨y', rfl⟩ := eY.surjective y
    rw [hpre]
    exact (H y').image eX.isEmbedding.isInducing


/-- **VI_B 1.4**, (i) ⇔ (ii), over an artinian local ring: a quasi-compact homomorphism of group
schemes locally of finite type is proper iff one of its nonempty fibres is proper. -/
theorem isProper_iff_fiber_of_isArtinianRing [LocallyOfFiniteType G.hom]
    [LocallyOfFiniteType H.hom] (u : G ⟶ H) [IsMonHom u] [QuasiCompact u.left]
    {N : Over (Spec (.of A))} {i : N ⟶ G} (hN : IsPullback i (toUnit N) u η[H]) :
    IsProper u.left ↔ ∃ x : G.left, IsProper (u.left.fiberToSpecResidueField (u.left x)) := by
  refine ⟨fun h ↦ ⟨(η[G] : 𝟙_ (Over (Spec (.of A))) ⟶ G).left (closedPoint A),
    MorphismProperty.pullback_snd (P := @IsProper) _ _ h⟩, fun ⟨x₀, hx⟩ ↦ ?_⟩
  let q := Spec.map (CommRingCat.ofHom (residue A))
  let uk := (Over.pullback q).map u
  have hsq := isPullback_pullback_map_left q u
  have : QuasiCompact uk.left :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) hsq inferInstance
  have : LocallyOfFiniteType ((Over.pullback q).obj G).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.hom q))
  have : LocallyOfFiniteType ((Over.pullback q).obj H).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd H.hom q))
  have : IsMonHom uk := GroupScheme.isMonHom_pullback_map q u
  let eG : ((Over.pullback q).obj G).left ≃ₜ G.left :=
    (ExposeVIA.isHomeomorph_pullback_fst_residue G.hom).homeomorph
  let xk := eG.symm x₀
  have e : u.left x₀ = pullback.fst H.hom q (uk.left xk) := by
    have h1 := congrArg (fun f : ((Over.pullback q).obj G).left ⟶ H.left ↦ f xk) hsq.w
    simp only [Scheme.Hom.comp_apply] at h1
    rw [← h1]
    exact congrArg u.left (eG.apply_symm_apply x₀).symm
  have ha := isPullback_fiberToSpecResidueField_of_isPullback hsq (uk.left xk)
  have hx' :
      IsProper (u.left.fiberToSpecResidueField (pullback.fst H.hom q (uk.left xk))) := by
    rw [← e]
    exact hx
  have hfk : IsProper (uk.left.fiberToSpecResidueField (uk.left xk)) :=
    MorphismProperty.of_isPullback (P := @IsProper) ha hx'
  exact isProper_of_isProper_baseChange_residue u
    ((isProper_iff_fiber uk (isPullback_kernel_pullback q hN)).mpr ⟨xk, hfk⟩)

/-- **VI_B 1.4.1**, (i) ⇔ (ii), over an artinian local ring: a homomorphism of group schemes locally
of finite type is locally quasi-finite iff it is quasi-finite at one point. -/
theorem locallyQuasiFinite_iff_exists_holdsAt_of_isArtinianRing [LocallyOfFiniteType G.hom]
    (u : G ⟶ H) [IsMonHom u] :
    LocallyQuasiFinite u.left ↔ ∃ x : G.left, HoldsAt @LocallyQuasiFinite u.left x := by
  refine ⟨fun h ↦ ⟨(η[G] : 𝟙_ (Over (Spec (.of A))) ⟶ G).left (closedPoint A),
    HoldsAt.of_prop h _⟩, fun ⟨x, U, hxU, hU⟩ ↦ ?_⟩
  let q := Spec.map (CommRingCat.ofHom (residue A))
  let uk := (Over.pullback q).map u
  have hsq := isPullback_pullback_map_left q u
  have : LocallyOfFiniteType ((Over.pullback q).obj G).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.hom q))
  have : IsMonHom uk := GroupScheme.isMonHom_pullback_map q u
  have hlft : LocallyOfFiniteType u.left := by
    have : LocallyOfFiniteType (u.left ≫ H.hom) := by
      rw [Over.w]
      infer_instance
    exact locallyOfFiniteType_of_comp u.left H.hom
  have hlftk : LocallyOfFiniteType uk.left := by
    have : LocallyOfFiniteType (uk.left ≫ ((Over.pullback q).obj H).hom) := by
      rw [Over.w]
      infer_instance
    exact locallyOfFiniteType_of_comp uk.left ((Over.pullback q).obj H).hom
  let eG : ((Over.pullback q).obj G).left ≃ₜ G.left :=
    (ExposeVIA.isHomeomorph_pullback_fst_residue G.hom).homeomorph
  let eH : ((Over.pullback q).obj H).left ≃ₜ H.left :=
    (ExposeVIA.isHomeomorph_pullback_fst_residue H.hom).homeomorph
  have hw (y : ((Over.pullback q).obj G).left) : u.left (eG y) = eH (uk.left y) :=
    congrArg (fun f : ((Over.pullback q).obj G).left ⟶ H.left ↦ f y) hsq.w
  let U' : ((Over.pullback q).obj G).left.Opens := pullback.fst G.hom q ⁻¹ᵁ U
  let eU : U' ≃ₜ U := eG.subtype fun _ ↦ Iff.rfl
  have hU' : LocallyQuasiFinite (U'.ι ≫ uk.left) :=
    (locallyQuasiFinite_iff_of_homeomorph (U.ι ≫ u.left) (U'.ι ≫ uk.left) eU eH
      fun y ↦ hw y.1).mp hU
  have hk : LocallyQuasiFinite uk.left :=
    (locallyQuasiFinite_iff_exists_holdsAt uk).mpr
      ⟨eG.symm x, U', show eG (eG.symm x) ∈ U by rwa [eG.apply_symm_apply], hU'⟩
  exact (locallyQuasiFinite_iff_of_homeomorph u.left uk.left eG eH hw).mpr hk

omit [GrpObj G] [GrpObj H] in
/-- A property of morphisms stable under base change holds at a point `x` of `G` for `u` only if
it holds at the corresponding point of `G ⊗_A k` for `u ⊗_A k`. -/
lemma holdsAt_pullback_map_residue (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] (u : G ⟶ H) {x : G.left} (hx : HoldsAt P u.left x) :
    HoldsAt P ((Over.pullback (Spec.map (CommRingCat.ofHom (residue A)))).map u).left
      ((ExposeVIA.isHomeomorph_pullback_fst_residue G.hom).homeomorph.symm x) := by
  obtain ⟨U, hxU, hU⟩ := hx
  let q := Spec.map (CommRingCat.ofHom (residue A))
  have hsq := isPullback_pullback_map_left q u
  let πG : ((Over.pullback q).obj G).left ⟶ G.left := pullback.fst G.hom q
  let eG : ((Over.pullback q).obj G).left ≃ₜ G.left :=
    (ExposeVIA.isHomeomorph_pullback_fst_residue G.hom).homeomorph
  refine ⟨πG ⁻¹ᵁ U, show eG (eG.symm x) ∈ U by rwa [eG.apply_symm_apply], ?_⟩
  exact MorphismProperty.of_isPullback ((isPullback_morphismRestrict πG U).paste_vert hsq) hU

omit [GrpObj G] [GrpObj H] in
/-- Over an artinian local ring, if `u ⊗_A k` has a property `P` stable under base change and
under isomorphisms, so does every fibre of `u`: it is isomorphic to a fibre of `u ⊗_A k`, since
`H ⊗_A k ⟶ H` is a closed immersion, which does not change residue fields. -/
lemma fiber_of_pullback_map_residue (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] [P.RespectsIso] (u : G ⟶ H)
    (hk : P ((Over.pullback (Spec.map (CommRingCat.ofHom (residue A)))).map u).left) (s : H.left) :
    P (u.left.fiberToSpecResidueField s) := by
  let q := Spec.map (CommRingCat.ofHom (residue A))
  have hsq := isPullback_pullback_map_left q u
  have : IsClosedImmersion q :=
    IsClosedImmersion.spec_of_surjective _ IsLocalRing.residue_surjective
  let πH : ((Over.pullback q).obj H).left ⟶ H.left := pullback.fst H.hom q
  let eH : ((Over.pullback q).obj H).left ≃ₜ H.left :=
    (ExposeVIA.isHomeomorph_pullback_fst_residue H.hom).homeomorph
  obtain ⟨s', rfl⟩ := eH.surjective s
  have ha := isPullback_fiberToSpecResidueField_of_isPullback hsq s'
  have hiso : IsIso (Spec.map (πH.residueFieldMap s')) := by
    have := residueFieldMap_isIso_of_isClosedImmersion πH s'
    infer_instance
  have hfk : P (((Over.pullback q).map u).left.fiberToSpecResidueField s') :=
    MorphismProperty.pullback_snd (P := P) _ _ hk
  have key : ∀ {W X Y Z : Scheme.{u}} {fst : W ⟶ X} {snd : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z},
      IsPullback fst snd f g → IsIso g → P snd → P f := by
    intro W X Y Z fst snd f g h _ hs
    have := h.isIso_fst_of_isIso
    rw [← MorphismProperty.cancel_left_of_respectsIso (P := P) fst, h.w,
      MorphismProperty.cancel_right_of_respectsIso (P := P)]
    exact hs
  exact key ha hiso hfk

/-- **VI_B 1.3**, "unramified", over an artinian local ring: a homomorphism of group schemes, with
`G` locally of finite type, unramified at one point is unramified (`u` is locally of finite type, so
unramified is formally unramified). The base change of `u` to the residue field is unramified at a
point, hence unramified (the case of a field); the fibres of `u` are those of `u ⊗_A k` (the residue
fields of the closed immersion `H ⊗_A k ⟶ H` are those of `H`), so Stacks' fibrewise criterion
applies. SGA also assumes `G` flat; this is not needed here. -/
theorem formallyUnramified_of_holdsAt_of_isArtinianRing [LocallyOfFiniteType G.hom]
    (u : G ⟶ H) [IsMonHom u] {x : G.left} (hx : HoldsAt @FormallyUnramified u.left x) :
    FormallyUnramified u.left := by
  let q := Spec.map (CommRingCat.ofHom (residue A))
  let uk := (Over.pullback q).map u
  have hsq := isPullback_pullback_map_left q u
  have : IsClosedImmersion q :=
    IsClosedImmersion.spec_of_surjective _ IsLocalRing.residue_surjective
  have : LocallyOfFiniteType ((Over.pullback q).obj G).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.hom q))
  have : IsMonHom uk := GroupScheme.isMonHom_pullback_map q u
  have hlft : LocallyOfFiniteType u.left := by
    have : LocallyOfFiniteType (u.left ≫ H.hom) := by
      rw [Over.w]
      infer_instance
    exact locallyOfFiniteType_of_comp u.left H.hom
  have hlftk : LocallyOfFiniteType uk.left := by
    have : LocallyOfFiniteType (uk.left ≫ ((Over.pullback q).obj H).hom) := by
      rw [Over.w]
      infer_instance
    exact locallyOfFiniteType_of_comp uk.left ((Over.pullback q).obj H).hom
  have hk : FormallyUnramified uk.left :=
    formallyUnramified_of_holdsAt uk (holdsAt_pullback_map_residue @FormallyUnramified u hx)
  have : Unramified uk.left :=
    (unramified_iff_locallyOfFiniteType_and_formallyUnramified _).mpr ⟨hlftk, hk⟩
  exact formallyUnramified_of_fibres u.left fun s ↦
    (unramified_iff_iso_coproduct_spectra_finite_separable _ _).mp
      (fiber_of_pullback_map_residue @Unramified u ‹_› s)

omit [GrpObj G] [GrpObj H] in
/-- Over an artinian local ring, with `G` flat and locally of finite type and `H` locally of finite
type, a homomorphism `u` is flat if `u ⊗_A k` is (Stacks 0CF3, the critère de platitude par fibres
for the thickenings `G ⊗_A k ⟶ G` and `H ⊗_A k ⟶ H`). -/
lemma flat_of_flat_pullback_map_residue [LocallyOfFiniteType G.hom] [Flat G.hom]
    [LocallyOfFiniteType H.hom] (u : G ⟶ H)
    (hk : Flat ((Over.pullback (Spec.map (CommRingCat.ofHom (residue A)))).map u).left) :
    Flat u.left := by
  let q := Spec.map (CommRingCat.ofHom (residue A))
  have hsq := isPullback_pullback_map_left q u
  have : IsClosedImmersion q :=
    IsClosedImmersion.spec_of_surjective _ IsLocalRing.residue_surjective
  have : LocallyOfFinitePresentation G.hom :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have hth (X : Scheme.{u}) (p : X ⟶ Spec (.of A)) :
      Stacks.Thickenings.IsThickening (pullback.fst p q) :=
    ⟨inferInstance, (ExposeVIA.isHomeomorph_pullback_fst_residue p).surjective⟩
  have hq : Stacks.Thickenings.IsThickening q := by
    refine ⟨inferInstance, fun _ ↦ ?_⟩
    have := ExposeVIA.subsingleton_spec_of_isArtinianRing_of_isLocalRing (A := A)
    obtain ⟨y⟩ : Nonempty (Spec (.of (ResidueField A))) := inferInstance
    exact ⟨y, Subsingleton.elim _ _⟩
  exact Stacks.Flatness.flat_of_flat_baseChange_thickening (pullback.fst G.hom q)
    (pullback.fst H.hom q) q ((Over.pullback q).map u).left u.left (pullback.snd G.hom q) G.hom
    (pullback.snd H.hom q) H.hom (hth _ _) (hth _ _) hq hsq.w.symm
    (Over.w ((Over.pullback q).map u)) (Over.w u) (IsPullback.of_hasPullback _ _)
    (IsPullback.of_hasPullback _ _) hk

/-- **VI_B 1.3**, "flat", over an artinian local ring: let `G` be flat and locally of finite type
and `H` locally of finite type. A homomorphism `u : G ⟶ H` flat at one point (the map of local
rings is flat) is flat. Flatness at the point passes to `u ⊗_A k`, which is then flat (the case of
a field), and comes back by the critère de platitude par fibres. (SGA does not assume `H` locally
of finite type.) -/
theorem flat_of_flat_stalkMap_of_isArtinianRing [LocallyOfFiniteType G.hom] [Flat G.hom]
    [LocallyOfFiniteType H.hom] (u : G ⟶ H) [IsMonHom u] {x : G.left}
    (hx : (u.left.stalkMap x).hom.Flat) : Flat u.left := by
  let q := Spec.map (CommRingCat.ofHom (residue A))
  have hsq := isPullback_pullback_map_left q u
  have : IsMonHom ((Over.pullback q).map u) := GroupScheme.isMonHom_pullback_map q u
  let eG : ((Over.pullback q).obj G).left ≃ₜ G.left :=
    (ExposeVIA.isHomeomorph_pullback_fst_residue G.hom).homeomorph
  obtain ⟨xk, rfl⟩ := eG.surjective x
  exact flat_of_flat_pullback_map_residue u
    (flat_of_flat_stalkMap _ (isFlatAt_of_isPullback hsq.flip xk hx))

/-- **VI_B 1.3**, "smooth", over an artinian local ring: let `G` be flat and locally of finite type
and `H` locally of finite type. A homomorphism `u : G ⟶ H` smooth at one point is smooth: it is
flat by the flat case, of finite presentation, and its fibres are those of `u ⊗_A k`, which is
smooth (the case of a field). -/
theorem smooth_of_holdsAt_of_isArtinianRing [LocallyOfFiniteType G.hom] [Flat G.hom]
    [LocallyOfFiniteType H.hom] (u : G ⟶ H) [IsMonHom u] {x : G.left}
    (hx : HoldsAt @Smooth u.left x) : Smooth u.left := by
  let q := Spec.map (CommRingCat.ofHom (residue A))
  have : IsMonHom ((Over.pullback q).map u) := GroupScheme.isMonHom_pullback_map q u
  have : LocallyOfFiniteType ((Over.pullback q).obj G).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.hom q))
  obtain ⟨U, hxU, hU⟩ := id hx
  have : Flat u.left :=
    flat_of_flat_stalkMap_of_isArtinianRing u (isFlatAt_of_flat_comp_ι u.left inferInstance hxU)
  have : LocallyOfFiniteType u.left := by
    have : LocallyOfFiniteType (u.left ≫ H.hom) := by
      rw [Over.w]
      infer_instance
    exact locallyOfFiniteType_of_comp u.left H.hom
  have : IsLocallyNoetherian H.left := LocallyOfFiniteType.isLocallyNoetherian H.hom
  have : LocallyOfFinitePresentation u.left :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  exact Smooth.of_smooth_fiberToSpecResidueField u.left fun s ↦
    fiber_of_pullback_map_residue @Smooth u
    (smooth_of_holdsAt _ (holdsAt_pullback_map_residue @Smooth u hx)) s

/-- **VI_B 1.3**, "étale", over an artinian local ring: let `G` be flat and locally of finite type
and `H` locally of finite type. A homomorphism `u : G ⟶ H` étale at one point is étale (it is
flat, unramified and of finite presentation). -/
theorem etale_of_holdsAt_of_isArtinianRing [LocallyOfFiniteType G.hom] [Flat G.hom]
    [LocallyOfFiniteType H.hom] (u : G ⟶ H) [IsMonHom u] {x : G.left}
    (hx : HoldsAt @Etale u.left x) : Etale u.left := by
  obtain ⟨U, hxU, hU⟩ := id hx
  have : Flat u.left :=
    flat_of_flat_stalkMap_of_isArtinianRing u (isFlatAt_of_flat_comp_ι u.left inferInstance hxU)
  have : FormallyUnramified u.left :=
    formallyUnramified_of_holdsAt_of_isArtinianRing u ⟨U, hxU, inferInstance⟩
  have : LocallyOfFiniteType u.left := by
    have : LocallyOfFiniteType (u.left ≫ H.hom) := by
      rw [Over.w]
      infer_instance
    exact locallyOfFiniteType_of_comp u.left H.hom
  have : IsLocallyNoetherian H.left := LocallyOfFiniteType.isLocallyNoetherian H.hom
  have : LocallyOfFinitePresentation u.left :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  exact Etale.iff_flat_and_formallyUnramified.mpr ⟨inferInstance, inferInstance, inferInstance⟩

omit [GrpObj H] in
/-- **VI_B 1.3.1**, "unramified", over an artinian local ring: a group scheme locally of finite type
unramified over `A` at one point is unramified (1.3 for `G ⟶ Spec A`; `G` need not be flat). -/
theorem formallyUnramified_structure_of_holdsAt_of_isArtinianRing [LocallyOfFiniteType G.hom]
    {x : G.left} (hx : HoldsAt @FormallyUnramified G.hom x) : FormallyUnramified G.hom := by
  have h : (toUnit G).left = G.hom := (Category.comp_id _).symm.trans (Over.w (toUnit G))
  rw [← h] at hx ⊢
  exact formallyUnramified_of_holdsAt_of_isArtinianRing (H := 𝟙_ (Over (Spec (.of A)))) _ hx

omit [GrpObj H] in
/-- **VI_B 1.3.1**, "smooth", over an artinian local ring: a flat group scheme locally of finite
type smooth over `A` at one point is smooth. -/
theorem smooth_structure_of_holdsAt_of_isArtinianRing [LocallyOfFiniteType G.hom] [Flat G.hom]
    {x : G.left} (hx : HoldsAt @Smooth G.hom x) : Smooth G.hom := by
  have h : (toUnit G).left = G.hom := (Category.comp_id _).symm.trans (Over.w (toUnit G))
  have : LocallyOfFiniteType (𝟙_ (Over (Spec (.of A)))).hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 _))
  rw [← h] at hx ⊢
  exact smooth_of_holdsAt_of_isArtinianRing (H := 𝟙_ (Over (Spec (.of A)))) _ hx

omit [GrpObj H] in
/-- **VI_B 1.3.1**, "étale", over an artinian local ring: a flat group scheme locally of finite
type étale over `A` at one point is étale. -/
theorem etale_structure_of_holdsAt_of_isArtinianRing [LocallyOfFiniteType G.hom] [Flat G.hom]
    {x : G.left} (hx : HoldsAt @Etale G.hom x) : Etale G.hom := by
  have h : (toUnit G).left = G.hom := (Category.comp_id _).symm.trans (Over.w (toUnit G))
  have : LocallyOfFiniteType (𝟙_ (Over (Spec (.of A)))).hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 _))
  rw [← h] at hx ⊢
  exact etale_of_holdsAt_of_isArtinianRing (H := 𝟙_ (Over (Spec (.of A)))) _ hx

/-- **VI_B 1.4.1**, (i) ⇔ (v), over an artinian local ring: a quasi-compact homomorphism of group
schemes locally of finite type is locally quasi-finite iff it is finite. -/
theorem locallyQuasiFinite_iff_isFinite_of_isArtinianRing [LocallyOfFiniteType G.hom]
    [LocallyOfFiniteType H.hom] (u : G ⟶ H) [IsMonHom u] [QuasiCompact u.left] :
    LocallyQuasiFinite u.left ↔ IsFinite u.left := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  let q := Spec.map (CommRingCat.ofHom (residue A))
  let uk := (Over.pullback q).map u
  have hsq := isPullback_pullback_map_left q u
  have : QuasiCompact uk.left :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) hsq inferInstance
  have : LocallyQuasiFinite uk.left :=
    MorphismProperty.of_isPullback (P := @LocallyQuasiFinite) hsq h
  have : LocallyOfFiniteType ((Over.pullback q).obj G).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.hom q))
  have : LocallyOfFiniteType ((Over.pullback q).obj H).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd H.hom q))
  have : IsMonHom uk := GroupScheme.isMonHom_pullback_map q u
  have hk : IsFinite uk.left := ExposeVIA.isFinite_of_locallyQuasiFinite uk
  have : IsProper u.left := isProper_of_isProper_baseChange_residue u inferInstance
  exact IsFinite.of_isProper_of_locallyQuasiFinite u.left

section ConnectedComponents

variable {H' : Over (Spec (.of A))} [GrpObj H']

/-- **VI_B 1.3.1**, "locally quasi-finite", over an artinian local ring: a group scheme locally of
finite type over `A` which is quasi-finite over `A` at one point is locally quasi-finite over `A`.
This is 1.4.1 (ii) for the homomorphism to the unit group. -/
theorem locallyQuasiFinite_hom_iff_exists_holdsAt_of_isArtinianRing
    [LocallyOfFiniteType G.hom] :
    LocallyQuasiFinite G.hom ↔ ∃ x : G.left, HoldsAt @LocallyQuasiFinite G.hom x := by
  have h : (toUnit G).left = G.hom := (Category.comp_id _).symm.trans (Over.w (toUnit G))
  have := locallyQuasiFinite_iff_exists_holdsAt_of_isArtinianRing (G := G)
    (H := 𝟙_ (Over (Spec (.of A)))) (toUnit G)
  rwa [h] at this

/-- **VI_B 1.4.1**, (i) ⇒ (iv), over an artinian local ring: the restriction of a locally
quasi-finite homomorphism between group schemes locally of finite type to a connected component
is finite. -/
theorem isFinite_connectedComponent_comp_of_isArtinianRing (G : Grp (Over (Spec (.of A))))
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H'.hom] (u : G.X ⟶ H') [IsMonHom u]
    [LocallyQuasiFinite u.left] (x : G.X.left)
    (hx : IsOpen (connectedComponent x) := by
      have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
      exact Stacks.Chow.isOpen_connectedComponent_of_isLocallyNoetherian x) :
    IsFinite (Scheme.Opens.ι (X := G.X.left) ⟨connectedComponent x, hx⟩ ≫ u.left) := by
  let C : G.X.left.Opens := ⟨connectedComponent x, hx⟩
  let q := Spec.map (CommRingCat.ofHom (residue A))
  let Gk := (GroupScheme.baseChange q).obj G
  let _ : GrpObj ((Over.pullback q).obj H') := GroupScheme.grpObjPullbackObj q H'
  let uk : Gk.X ⟶ (Over.pullback q).obj H' := (Over.pullback q).map u
  have : IsMonHom uk := GroupScheme.isMonHom_pullback_map q u
  have hsq := isPullback_pullback_map_left q u
  have : LocallyOfFiniteType Gk.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom q))
  have : LocallyOfFiniteType ((Over.pullback q).obj H').hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd H'.hom q))
  have : LocallyQuasiFinite uk.left :=
    MorphismProperty.of_isPullback (P := @LocallyQuasiFinite) hsq inferInstance
  let πG : Gk.X.left ⟶ G.X.left := pullback.fst G.X.hom q
  let eG : Gk.X.left ≃ₜ G.X.left :=
    (ExposeVIA.isHomeomorph_pullback_fst_residue G.X.hom).homeomorph
  let xk := eG.symm x
  have hCk : πG ⁻¹ᵁ C =
      ⟨connectedComponent xk, ExposeVIA.isOpen_connectedComponent Gk.X xk⟩ := by
    ext1
    change eG ⁻¹' connectedComponent x = connectedComponent xk
    rw [← eG.apply_symm_apply x, ← ExposeVIA.homeomorph_image_connectedComponent eG,
      Set.preimage_image_eq _ eG.injective]
  have hk := isFinite_connectedComponent_comp Gk uk xk
  rw [← hCk] at hk
  have : IsClosedImmersion q :=
    IsClosedImmersion.spec_of_surjective _ IsLocalRing.residue_surjective
  have : Surjective q := by
    have := ExposeVIA.subsingleton_spec_of_isArtinianRing_of_isLocalRing (A := A)
    refine ⟨fun _ ↦ ?_⟩
    obtain ⟨y⟩ : Nonempty (Spec (.of (ResidueField A))) := inferInstance
    exact ⟨y, Subsingleton.elim _ _⟩
  have hcomp : (πG ∣_ C) ≫ (C.ι ≫ u.left) =
      ((πG ⁻¹ᵁ C).ι ≫ uk.left) ≫ pullback.fst H'.hom q := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, Category.assoc]
    exact congrArg ((πG ⁻¹ᵁ C).ι ≫ ·) hsq.w
  have hP : IsProper ((πG ∣_ C) ≫ (C.ι ≫ u.left)) := by
    rw [hcomp]
    exact MorphismProperty.comp_mem @IsProper _ _ inferInstance inferInstance
  have hsurj : Surjective (πG ∣_ C) := by
    refine ⟨fun c ↦ ⟨⟨eG.symm c.1, by
      change eG (eG.symm c.1) ∈ C
      rw [eG.apply_symm_apply]
      exact c.2⟩, Subtype.ext ?_⟩⟩
    rw [← Scheme.Opens.ι_apply, ← Scheme.Hom.comp_apply, morphismRestrict_ι,
      Scheme.Hom.comp_apply]
    exact eG.apply_symm_apply c.1
  have h1 : UniversallyClosed (C.ι ≫ u.left) :=
    UniversallyClosed.of_comp_surjective (πG ∣_ C) _
  have hlft : LocallyOfFiniteType u.left := by
    have : LocallyOfFiniteType (u.left ≫ H'.hom) := by
      rw [Over.w]
      infer_instance
    exact locallyOfFiniteType_of_comp u.left H'.hom
  have hsep : IsSeparated u.left := by
    have : IsSeparated G.X.hom := ExposeVIA.isSeparated_of_isArtinianRing G
    have : IsSeparated (u.left ≫ H'.hom) := by
      rw [Over.w]
      infer_instance
    exact IsSeparated.of_comp u.left H'.hom
  have : IsProper (C.ι ≫ u.left) := { }
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

end ConnectedComponents

/-- **VI_B 1.4.2**, over an artinian local ring: for a quasi-compact homomorphism `u` of group
schemes locally of finite type, with kernel `N`, the following are equivalent: (i) `u` is a closed
immersion; (ii) `u` is a monomorphism; (iii) the kernel is trivial. -/
theorem tfae_isClosedImmersion_of_isArtinianRing [LocallyOfFiniteType G.hom]
    [LocallyOfFiniteType H.hom] (u : G ⟶ H) [IsMonHom u] [QuasiCompact u.left]
    {N : Over (Spec (.of A))} {i : N ⟶ G} (hN : IsPullback i (toUnit N) u η[H]) :
    [IsClosedImmersion u.left, Mono u, IsIso (toUnit N)].TFAE := by
  -- the unit section lies in the kernel
  let s : 𝟙_ (Over (Spec (.of A))) ⟶ N :=
    hN.lift η[G] (𝟙 _) (by rw [IsMonHom.one_hom, Category.id_comp])
  have hs₁ : s ≫ i = η[G] := hN.lift_fst _ _ _
  have hs₂ : s ≫ toUnit N = 𝟙 _ := hN.lift_snd _ _ _
  -- a trivial kernel makes `u` a monomorphism
  have hmono : IsIso (toUnit N) → Mono u := fun _ ↦ by
    have hs : s = inv (toUnit N) := by
      rw [← Category.comp_id s, ← IsIso.hom_inv_id (toUnit N), ← Category.assoc, hs₂,
        Category.id_comp]
    refine ⟨fun {T} a b hab ↦ ?_⟩
    have hc : (a * b⁻¹) ≫ u = 1 := by
      rw [MonObj.mul_comp, GrpObj.inv_comp, hab, _root_.mul_inv_cancel]
    let l : T ⟶ N := hN.lift (a * b⁻¹) (toUnit T) (by rw [hc, Hom.one_def])
    have hl : l = toUnit T ≫ s := by
      rw [hs, IsIso.eq_comp_inv]
      exact toUnit_unique _ _
    have h1 : a * b⁻¹ = 1 := by
      rw [← hN.lift_fst (a * b⁻¹) (toUnit T) (by rw [hc, Hom.one_def])]
      change l ≫ i = 1
      rw [hl, Category.assoc, hs₁, Hom.one_def]
    exact mul_inv_eq_one.mp h1
  tfae_have 1 → 2 := fun _ ↦ Over.mono_of_mono_left u
  tfae_have 2 → 3 := fun _ ↦ by
    have : Mono (toUnit N) := hN.mono_snd_of_mono
    have : IsSplitEpi (toUnit N) := ⟨⟨s, hs₂⟩⟩
    exact isIso_of_mono_of_isSplitEpi _
  tfae_have 3 → 1 := fun h ↦ by
    have := hmono h
    have : IsIso (toUnit N).left := (Over.forget _).map_isIso (toUnit N)
    have : IsIso (𝟙_ (Over (Spec (.of A)))).hom := inferInstanceAs (IsIso (𝟙 (Spec (.of A))))
    have hNp : IsProper N.hom := by
      rw [← Over.w (toUnit N)]
      infer_instance
    have : IsProper u.left := (isProper_iff_kernel_of_isArtinianRing u hN).mpr hNp
    exact (IsClosedImmersion.iff_isProper_and_mono _).mpr ⟨inferInstance, inferInstance⟩
  tfae_finish

end SGA.SGA3.ExposeVIB
