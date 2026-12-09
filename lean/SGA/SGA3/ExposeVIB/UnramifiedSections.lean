/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIB.Fibres
import StacksFrontier.AlgebraicGeometry.Etale.Morphisms.UnramifiedCharacterizations
import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.Sections
import StacksFrontier.AlgebraicGeometry.Descent.LocalOnSourceTopologies.Unramified
import StacksFrontier.AlgebraicGeometry.Descent.LocalOnSource.LargestOpen
import StacksFrontier.AlgebraicGeometry.Groupoids.More.PointwiseMaximalLocus

/-!
# SGA 3, Exposé VI_B, 2.7.1: sections that are open immersions

* 2.7.1: a section `ε` of `g : G ⟶ S` is an open immersion iff `g` is unramified at the points of
  `ε(S)` (`isOpenImmersion_iff_forall_unramifiedAt`), with no finiteness condition on `g`.
  If `g` is unramified along `ε(S)`, then `ε(S)` lies in the largest open on which `g` is
  unramified (Stacks 0CEY), and a section of an unramified morphism is an open immersion
  (Stacks 024T). Conversely `g` restricted to `ε(S)` is an isomorphism.
* 2.7, (i) ⇔ (ii) for every `S`-group, without "locally of finite type"
  (`isOpenImmersion_unit_iff_forall_unramifiedAt`; the other conditions are in `Fibres`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

namespace SGA.SGA3.ExposeVIB

/-- **VI_B 2.7.1**: let `ε` be a section of `g : G ⟶ S`. Then `ε` is an open immersion iff `g` is
unramified at the points of `ε(S)`. No finiteness on `g` is needed. -/
theorem isOpenImmersion_iff_forall_unramifiedAt {G S : Scheme.{u}} (g : G ⟶ S) (ε : S ⟶ G)
    (hε : ε ≫ g = 𝟙 S) : IsOpenImmersion ε ↔ ∀ t, UnramifiedAt g (ε t) := by
  constructor
  · intro _ t
    let V := ε.opensRange
    have hV : Unramified (V.ι ≫ g) := by
      have e : V.ι ≫ g = ε.isoOpensRange.inv := by
        rw [← cancel_epi ε.isoOpensRange.hom, ← Category.assoc, Scheme.Hom.isoOpensRange_hom_ι,
          hε, Iso.hom_inv_id]
      rw [e]
      exact (unramified_iff_locallyOfFiniteType_and_formallyUnramified _).mpr
        ⟨inferInstance, inferInstance⟩
    have : IsZariskiLocalAtSource (@Unramified.{u}) := HasRingHomProperty.instIsZariskiLocalAtSource
    obtain ⟨U, hxU, W, e, hQ⟩ := exists_appLE_of_comp_ι (@Unramified) g hV (x := ε t) ⟨t, rfl⟩
    let : Algebra Γ(S, W.1) Γ(G, U.1) := (g.appLE W.1 U.1 e).hom.toAlgebra
    exact ⟨U.1, U.2, hxU, W.1, W.2, e, ⟨RingHom.formallyUnramified_algebraMap.mp hQ.1,
      RingHom.finiteType_algebraMap.mp hQ.2⟩⟩
  · intro h
    let L := largestOpen (@Unramified.{u}) g
    have hL := largestOpen_isGreatest_etale (@Unramified.{u}) g
    have hmem (t : S) : ε t ∈ L := by
      obtain ⟨U, hU, hxU, W, hW, e, hun⟩ := h t
      have hUn : Unramified (U.ι ≫ g) := by
        rw [← Scheme.Hom.resLE_comp_ι g e]
        exact MorphismProperty.comp_mem @Unramified _ _
          (unramified_resLE_of_algebraUnramified g hU hW e hun) (unramified_opens_ι W)
      exact hL.2 hUn hxU
    have hr : Set.range ε ⊆ Set.range L.ι := by
      rw [L.range_ι]; rintro _ ⟨t, rfl⟩; exact hmem t
    let ε' := IsOpenImmersion.lift L.ι ε hr
    have hε' : ε' ≫ L.ι = ε := IsOpenImmersion.lift_fac _ _ _
    have : Unramified (L.ι ≫ g) := hL.1
    have := isOpenImmersion_of_isSection (L.ι ≫ g) ε' (by rw [← Category.assoc, hε', hε])
    rw [← hε']
    infer_instance

/-- **VI_B 2.7**, (i) ⇔ (ii), for every group `G` over `S`: the unit section is an open immersion
iff `G` is unramified over `S` at the points of the unit section. -/
theorem isOpenImmersion_unit_iff_forall_unramifiedAt {S : Scheme.{u}} (G : Over S) [MonObj G] :
    IsOpenImmersion (η[G] : 𝟙_ (Over S) ⟶ G).left ↔
      ∀ s, UnramifiedAt G.hom ((η[G] : 𝟙_ (Over S) ⟶ G).left s) :=
  isOpenImmersion_iff_forall_unramifiedAt G.hom _ (by simp)

end SGA.SGA3.ExposeVIB
