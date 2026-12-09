/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Limits.PropertiesLimit
import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.Flat

/-!
# Flat morphisms over a limit descend to a finite level

* `AlgebraicGeometry.Scheme.limitDescends_flat`: EGA IV 11.2.6 (Stacks 04AI) in the form
  `Scheme.LimitDescendsStatement @Flat`. A morphism of finite presentation over a stage which
  becomes flat over the limit is flat over a later stage.

The file imports only the Stacks module that proves 04AI, so that long proofs which use it do not
slow down on instance search.
-/

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

/-- EGA IV 11.2.6 (Stacks 04AI), in the form of `Scheme.LimitDescendsStatement`: over the limit
of a cofiltered diagram of quasi-compact and quasi-separated schemes with affine transition maps,
flatness of a morphism of finite presentation comes from a finite stage. -/
theorem Scheme.limitDescends_flat : Scheme.LimitDescendsStatement.{u} @Flat := by
  intro I _ _ E _ _ _ c hc j X Xj qj _ _ _ e q hpb _
  have : CompactSpace (Over.mk qj).left := QuasiCompact.compactSpace_of_compactSpace qj
  have : QuasiSeparatedSpace (Over.mk qj).left := quasiSeparatedSpace_of_quasiSeparated qj
  have : CompactSpace (Over.mk (𝟙 (E.obj j))).left := inferInstanceAs (CompactSpace (E.obj j))
  have : QuasiSeparatedSpace (Over.mk (𝟙 (E.obj j))).left :=
    inferInstanceAs (QuasiSeparatedSpace (E.obj j))
  let φ : Over.mk qj ⟶ Over.mk (𝟙 (E.obj j)) := Over.homMk qj (Category.comp_id qj)
  have : LocallyOfFinitePresentation φ.left :=
    inferInstanceAs (LocallyOfFinitePresentation qj)
  have h₀ : Flat ((Over.pullback (c.π.app j)).obj (Over.mk qj)).hom := by
    change Flat (pullback.snd qj (c.π.app j))
    rw [← hpb.isoPullback_inv_snd]
    infer_instance
  have : Flat ((Over.pullback (c.π.app j)).map φ).left :=
    (flat_overPullback_terminal_iff _ (Over.mk qj)).2 h₀
  obtain ⟨k, g, hk⟩ := exists_flat_baseChange_of_limitBaseChange E c j (Over.mk qj) (Over.mk (𝟙 _))
    φ hc
  exact ⟨k, g, (flat_overPullback_terminal_iff _ (Over.mk qj)).1 hk⟩

end AlgebraicGeometry
