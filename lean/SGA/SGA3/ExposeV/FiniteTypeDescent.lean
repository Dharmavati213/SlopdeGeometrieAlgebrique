/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.Descent.MorphismProperty.LocalFiniteness

/-!
# SGA 3, Exposé V, 9.1: finite type and finite presentation of a quotient

Stacks 02KL has the local part. The rest is about quasi-compact and quasi-separated morphisms.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA3.ExposeV

variable {X Y S : Scheme.{u}} (p : X ⟶ Y) (q : Y ⟶ S)

/-- If `X ⟶ Y` is surjective and `X ⟶ S` is quasi-compact, then `Y ⟶ S` is quasi-compact. -/
lemma quasiCompact_of_surjective_comp [Surjective p] [QuasiCompact (p ≫ q)] : QuasiCompact q := by
  refine ⟨fun U hU hc ↦ ?_⟩
  have h := ((QuasiCompact.isCompact_preimage (f := p ≫ q) U hU hc).image p.continuous)
  have e : p '' ((p ≫ q) ⁻¹' U) = q ⁻¹' U := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.preimage_comp]
    exact Set.image_preimage_eq _ p.surjective
  rwa [e] at h

/-- V 9.1, finite type: let `p : X ⟶ Y` be faithfully flat and locally of finite presentation. If `X ⟶ S` is of finite
type, then so is `Y ⟶ S`. (SGA asks that `p` is of finite presentation.) -/
theorem locallyOfFiniteType_and_quasiCompact_of_comp [Surjective p] [Flat p] [LocallyOfFinitePresentation p]
    [LocallyOfFiniteType (p ≫ q)] [QuasiCompact (p ≫ q)] : LocallyOfFiniteType q ∧ QuasiCompact q :=
  ⟨locallyOfFiniteType_of_comp_of_fppf p q, quasiCompact_of_surjective_comp p q⟩

/-- V 9.1, finite presentation: let `p : X ⟶ Y` be faithfully flat and of finite presentation. If `X ⟶ S` is of finite
presentation, then so is `Y ⟶ S`. -/
theorem finitePresentation_of_comp [Surjective p] [Flat p] [LocallyOfFinitePresentation p] [QuasiCompact p]
    [LocallyOfFinitePresentation (p ≫ q)] [QuasiCompact (p ≫ q)] [QuasiSeparated (p ≫ q)] :
    LocallyOfFinitePresentation q ∧ QuasiCompact q ∧ QuasiSeparated q := by
  refine ⟨locallyOfFinitePresentation_of_comp_of_fppf p q, quasiCompact_of_surjective_comp p q, ⟨?_⟩⟩
  -- the diagonal of `Y` is quasi-compact, because `X ⟶ X ×_S X ⟶ Y ×_S Y` is quasi-compact
  let m : pullback (p ≫ q) (p ≫ q) ⟶ pullback q q := pullback.map _ _ _ _ p p (𝟙 S) (by simp) (by simp)
  have hm : QuasiCompact m :=
    MorphismProperty.pullbackMap (P := @QuasiCompact) (i₁ := p) (i₂ := p) ‹_› ‹_› rfl rfl
  have hw : p ≫ pullback.diagonal q = pullback.diagonal (p ≫ q) ≫ m := by
    have e₁ : m ≫ pullback.fst q q = pullback.fst (p ≫ q) (p ≫ q) ≫ p := pullback.lift_fst _ _ _
    have e₂ : m ≫ pullback.snd q q = pullback.snd (p ≫ q) (p ≫ q) ≫ p := pullback.lift_snd _ _ _
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, e₁, pullback.diagonal_fst, pullback.diagonal_fst_assoc, Category.comp_id]
    · rw [Category.assoc, Category.assoc, e₂, pullback.diagonal_snd, pullback.diagonal_snd_assoc, Category.comp_id]
  have : QuasiCompact (p ≫ pullback.diagonal q) := by
    rw [hw]
    infer_instance
  exact quasiCompact_of_surjective_comp p _

end SGA.SGA3.ExposeV
