/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeIV.PointsSubtopoi
import SGA.Foundations.Topos.LeftExactLocalization

/-!
# SGA 4, Exposé IV, 9.1.2 c): subtopoi and finer topologies

The subtopoi of the topos of sheaves on a small site `(C, J)` are exactly the categories of sheaves
for the topologies on `C` that are finer than `J`: `subtoposTopologyStatement`.
-/

universe w

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeIV

/-- IV.9.1.2 c), "⇒", for any embedding into the topos of sheaves on `(C, J)`: there is a topology
finer than `J` whose sheaves are the essential image. -/
theorem exists_topology_of_isEmbedding {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    {D : Type w} [SmallCategory D] {K : GrothendieckTopology D}
    (f : MorphismOfTopoi (Sheaf K (Type w)) (Sheaf J (Type w))) (hf : f.IsEmbedding) :
    ∃ J' : GrothendieckTopology C, J ≤ J' ∧ ∀ F : Sheaf J (Type w),
      f.pushforward.essImage F ↔ Presheaf.IsSheaf J' F.obj := by
  have := hf.full
  have := hf.faithful
  have := f.preservesFiniteLimits
  let adj := (sheafificationAdjunction J (Type w)).comp f.adj
  have : PreservesFiniteLimits (presheafToSheaf J (Type w) ⋙ f.inverseImage) :=
    comp_preservesFiniteLimits _ _
  have hess (F : Sheaf J (Type w)) : (f.pushforward ⋙ sheafToPresheaf J (Type w)).essImage F.obj ↔
      f.pushforward.essImage F :=
    ⟨fun ⟨G, ⟨e⟩⟩ => ⟨G, ⟨(fullyFaithfulSheafToPresheaf J (Type w)).preimageIso e⟩⟩,
      fun ⟨G, ⟨e⟩⟩ => ⟨G, ⟨(sheafToPresheaf J (Type w)).mapIso e⟩⟩⟩
  refine ⟨LeftExactLocalization.topology adj, ?_, fun F => ?_⟩
  · refine Sheaf.le_finestTopology _ J ?_
    rintro P ⟨G, ⟨e⟩⟩
    exact Presieve.isSheaf_iso J e
      ((isSheaf_iff_isSheaf_of_type _ _).1 (f.pushforward.obj G).property)
  · rw [LeftExactLocalization.isSheaf_iff_essImage adj, hess]

/-- IV.9.1.2 c): the subtopoi of `Sh(C, J)` are exactly the full subcategories `Sh(C, J')` for the
topologies `J'` finer than `J`. -/
theorem subtoposTopologyStatement : SubtoposTopologyStatement.{w} := by
  intro C _ J P
  constructor
  · rintro ⟨D, _, K, f, hf, rfl⟩
    exact exists_topology_of_isEmbedding f hf
  · rintro ⟨J', hJ', h⟩
    have : P = fun F : Sheaf J (Type w) => Presheaf.IsSheaf J' F.obj :=
      funext fun F => propext (h F)
    rw [this]
    exact isSubtopos_of_le hJ'

end SGA.SGA4.ExposeIV
