/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIA.ArtinianGroups
import SGA.SGA3.ExposeVIB.IdentityComponent


/-!
# SGA 3, Exposé VI_A, 2.3.1 over an artinian local ring: `G⁰` is an open subgroup

Let `A` be an artinian local ring and `G` a group scheme over `A`.

* `isHomeomorph_fiberι_of_isArtinianRing`: the inclusion of the closed fibre is a homeomorphism.
* `neutralLocus_eq_connectedComponent`: so the neutral locus of VI_B 3.1 (the union of the
  components of the unit in the fibres) is the connected component of the unit point.
* `exists_opens_neutralSubgroup_of_isArtinianRing`: **2.3.1**, for `G` locally of finite type
  this component is open, so it represents the subgroup functor `G⁰` (VI_B 3.4): `G⁰` is an open
  subgroup scheme.

That `G⁰` is invariant holds over any base: `ExposeVIB.mul_mul_inv_mem_neutralSubgroup`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.GroupScheme IsLocalRing
open MonoidalCategory CartesianMonoidalCategory MonObj Opposite

namespace SGA.SGA3.ExposeVIA

variable {A : Type u} [CommRing A] [IsArtinianRing A] [IsLocalRing A]

/-- Over an artinian local ring, the inclusion of the (only) fibre is a homeomorphism. -/
lemma isHomeomorph_fiberι_of_isArtinianRing {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
    (s : Spec (.of A)) : IsHomeomorph (f.fiberι s) := by
  have hsub := subsingleton_spec_of_isArtinianRing_of_isLocalRing (A := A)
  have : IsClosedImmersion ((Spec (.of A)).fromSpecResidueField s) :=
    isClosed_singleton_iff_isClosedImmersion.mp (by
      rw [Set.subsingleton_univ.eq_singleton_of_mem (Set.mem_univ s)|>.symm]
      exact isClosed_univ)
  have : IsClosedImmersion (f.fiberι s) :=
    inferInstanceAs (IsClosedImmersion (pullback.fst f _))
  rw [isHomeomorph_iff_isEmbedding_surjective]
  refine ⟨(f.fiberι s).isClosedEmbedding.isEmbedding, fun x ↦ ?_⟩
  have hx : x ∈ Set.range (f.fiberι s) := by
    rw [Scheme.Hom.range_fiberι]
    exact Subsingleton.elim _ _
  exact hx

variable (G : Grp (Over (Spec (.of A))))

/-- Over an artinian local ring, the neutral locus `G⁰` of VI_B 3.1 is the connected component of
the unit point. -/
theorem neutralLocus_eq_connectedComponent (s : Spec (.of A)) :
    neutralLocus G.X = connectedComponent ((η[G.X] : 𝟙_ (Over (Spec (.of A))) ⟶ G.X).left s) := by
  have hh := isHomeomorph_fiberι_of_isArtinianRing G.X.hom s
  let e := hh.homeomorph
  obtain ⟨z, hz⟩ := hh.surjective ((η[G.X] : 𝟙_ (Over (Spec (.of A))) ⟶ G.X).left s)
  have h := GroupScheme.fiberι_preimage_neutralLocus G.X s z hz
  have hcc : e '' connectedComponent z = connectedComponent (e z) := by
    rw [← connectedComponentIn_univ, ← connectedComponentIn_univ,
      e.image_connectedComponentIn (Set.mem_univ z), Set.image_univ_of_surjective e.surjective]
  rw [← hz, ← Set.image_preimage_eq (neutralLocus G.X) hh.surjective, h]
  exact hcc


/-- **VI_A 2.3.1**, over an artinian local ring: for `G` locally of finite type, the neutral
component `G⁰` (the subgroup functor of VI_B 3.1) is represented by an open subscheme of `G`,
whose underlying set is the connected component of the unit point. -/
theorem exists_opens_neutralSubgroup_of_isArtinianRing [LocallyOfFiniteType G.X.hom]
    (s : Spec (.of A)) :
    ∃ V : G.X.left.Opens,
      (V : Set G.X.left) = connectedComponent ((η[G.X] : 𝟙_ (Over (Spec (.of A))) ⟶ G.X).left s) ∧
      ∀ {T : Over (Spec (.of A))} (a : T ⟶ G.X), a ∈ (ExposeVIB.neutralSubgroup G.X).obj (op T) ↔
        ∃ l : T ⟶ Over.mk (V.ι ≫ G.X.hom),
          l ≫ (Over.homMk V.ι : Over.mk (V.ι ≫ G.X.hom) ⟶ G.X) = a := by
  have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  let x := (η[G.X] : 𝟙_ (Over (Spec (.of A))) ⟶ G.X).left s
  let V : G.X.left.Opens :=
    ⟨connectedComponent x, Stacks.Chow.isOpen_connectedComponent_of_isLocallyNoetherian x⟩
  refine ⟨V, rfl, fun a ↦ ?_⟩
  exact ExposeVIB.mem_neutralSubgroup_iff_exists_fac (G := G.X) V
    (neutralLocus_eq_connectedComponent G s).symm a

end SGA.SGA3.ExposeVIA
