/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXII.CentralTori
import SGA.SGA3.ExposeXII.NilpotentGroups

/-!
# SGA 3, Exposé XII, 3.5: groups with nilpotent fibres are Cartan subgroups of themselves

Let `G` be a smooth affine group over `S`.

* `isCartanSubgroup_id_of_isNilpotent` (3.5): if the geometric fibres of `G` are nilpotent, then `G` is a Cartan subgroup of itself. (SGA asks also that the fibres
  are connected.)
* `isNilpotent_of_isCartanSubgroup_id`: the converse, if the geometric fibres are connected.
* `eq_of_maximal_of_isNilpotent`: over a field, a nilpotent group has only one maximal torus.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj IsLocalRing SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX SGA.SGA3.ExposeXI GroupScheme

namespace SGA.SGA3.ExposeXII

variable {S : Scheme.{u}} {G : Grp (Over S)} [IsAffineHom G.X.hom] [Smooth G.X.hom]

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] in
/-- The centralizer of a subgroup is the whole group iff the subgroup is central. -/
lemma centralizerSections_eq_range_id_iff {T : Over S} {K : SubgroupSections G T} :
    rangeSections (𝟙 G) T = centralizerSections K ↔ IsCentralSubgroup K := by
  constructor
  · intro h Z f x y hy
    have h1 : x ∈ (centralizerSections K).carrier f := by
      rw [← h]
      exact ⟨x, Category.comp_id x⟩
    have h2 : Centralizes K f x := h1
    have h3 := h2 (𝟙 Z) y (by rwa [Category.id_comp])
    rwa [Category.id_comp] at h3
  · intro h
    refine SubgroupSections.ext_mem fun Z f x ↦ ⟨fun _ ↦ ?_, fun _ ↦ ⟨x, Category.comp_id x⟩⟩
    have : Centralizes K f x := fun Z' k y hy ↦ h (k ≫ f) (k ≫ x) y hy
    exact this

/-- XII 3.5: let `G` be a smooth affine group whose groups of points over algebraically closed fields are nilpotent. Then `G` is a Cartan subgroup of itself. (SGA asks
also that the fibres are connected. The reductive rank need not be locally constant.) -/
theorem isCartanSubgroup_id_of_isNilpotent
    (hn : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (q : Spec (.of Ω) ⟶ S), Group.IsNilpotent (Over.mk q ⟶ G.X)) : IsCartanSubgroup (𝟙 G) := by
  refine ⟨inferInstanceAs (IsClosedImmersion (𝟙 G.X.left)), inferInstance, fun Ω _ _ q ↦ ?_⟩
  obtain ⟨L, hL, -⟩ := exists_subtorus_of_isAlgClosed (G := G) _ q rfl
  obtain ⟨L', -, hL'⟩ := exists_maximal_subtorus_ge hL
  exact ⟨L', hL', centralizerSections_eq_range_id_iff.mpr (isCentralSubgroup_of_isNilpotent hn hL'.1)⟩

/-- The converse of XII 3.5: if `G` is a Cartan subgroup of itself, its connected geometric fibres are nilpotent. -/
theorem isNilpotent_of_isCartanSubgroup_id (h : IsCartanSubgroup (𝟙 G)) {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (q : Spec (.of Ω) ⟶ S)
    (hconn : ConnectedSpace ↥(pullback G.X.hom q)) : Group.IsNilpotent (Over.mk q ⟶ G.X) := by
  obtain ⟨L, hL, hL'⟩ := h.2.2 Ω q
  exact isNilpotent_of_isCentralSubgroup hconn hL (centralizerSections_eq_range_id_iff.mp hL')

/-- XII 6.7, for affine groups: over an algebraically closed field, a smooth affine group with nilpotent group of points has only one maximal torus. -/
theorem eq_of_maximal_of_isNilpotent {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {G : Grp (Over (Spec (.of Ω)))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
    [Group.IsNilpotent (Over.mk (𝟙 (Spec (.of Ω))) ⟶ G.X)] {L L' : SubgroupSections G (Over.mk (𝟙 (Spec (.of Ω))))}
    (hL : Maximal IsTorusSubgroup L) (hL' : Maximal IsTorusSubgroup L') : L = L' := by
  have hc : IsCentralSubgroup L := isCentralSubgroup_of_isNilpotent_field hL.1
  have h1 : L' ≤ L := le_of_commute (isMaximalTorus_of_maximal hL) hL'.1 fun Z f x y _ hy ↦ hc f x y hy
  exact le_antisymm (hL'.2 hL.1 h1) h1

end SGA.SGA3.ExposeXII
