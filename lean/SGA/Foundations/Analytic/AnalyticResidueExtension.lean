/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.FiniteMapHomExists
import SGA.Foundations.Analytic.LocalHomeomorphSpace
import SGA.Foundations.Analytic.CoherentCohomology

/-!
# The residue fields of a `𝕜`-analytic space are `𝕜`

For a `𝕜`-analytic space `(Y, s)`, every germ at `y ∈ Y` is, up to a non-unit, a constant of `𝕜`
(`IsAnalyticSpaceOver.hasTrivialResidueExtensions`). Hence every morphism `p : Y → X` over `𝕜`
from an analytic space has trivial residue field extensions
(`IsAnalyticSpaceOver.hasTrivialResidueExtensions_of_comp`). This is the hypothesis on residue
fields in `LocallyRingedSpace.exists_hom_of_pushforward`.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

namespace AlgebraicGeometry.LocallyRingedSpace

/-- If `p ≫ t` has trivial residue field extensions, then so does `p`. -/
theorem HasTrivialResidueExtensions.of_comp {X Y Z : LocallyRingedSpace.{0}} {p : Y ⟶ X}
    {t : X ⟶ Z} (h : HasTrivialResidueExtensions (p ≫ t)) : HasTrivialResidueExtensions p := by
  intro y g
  obtain ⟨a, ha⟩ := h y g
  refine ⟨(t.stalkMap (p.base y)).hom a, ?_⟩
  rw [LocallyRingedSpace.stalkMap_comp] at ha
  exact ha

end AlgebraicGeometry.LocallyRingedSpace

namespace AnalyticGeometry

open LocallyRingedSpace

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

namespace LocalModelData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (D : LocalModelData 𝕜 E)

/-- The `𝕜`-structure of a local model is given by the constant sections. -/
lemma structureRingHom_toSpecField_apply (c : 𝕜) :
    structureRingHom D.toSpecField c = D.constSection ⊤ c := by
  have h₂ : toSpecΓ (CommRingCat.of 𝕜) ≫
      LocallyRingedSpace.Γ.map (Spec.locallyRingedSpaceMap D.constHom).op =
        D.constHom ≫ toSpecΓ _ :=
    (Spec_Γ_naturality D.constHom).symm
  have h₃ : toSpecΓ _ ≫ LocallyRingedSpace.Γ.map D.toLocallyRingedSpace.toΓSpec.op = 𝟙 _ :=
    D.toLocallyRingedSpace.Γ_Spec_left_triangle
  have h : toSpecΓ (CommRingCat.of 𝕜) ≫ LocallyRingedSpace.Γ.map D.toSpecField.op =
      D.constHom :=
    calc _ = (toSpecΓ (CommRingCat.of 𝕜) ≫
          LocallyRingedSpace.Γ.map (Spec.locallyRingedSpaceMap D.constHom).op) ≫
            LocallyRingedSpace.Γ.map D.toLocallyRingedSpace.toΓSpec.op := rfl
      _ = D.constHom := by
        rw [h₂]
        erw [Category.assoc, h₃]
        exact Category.comp_id _
  exact congr($h c)

/-- The residue fields of a local model are `𝕜`. -/
theorem hasTrivialResidueExtensions_toSpecField : HasTrivialResidueExtensions D.toSpecField := by
  intro y g
  let ev : D.toLocallyRingedSpace.presheaf.stalk y →+* D.Fiber y := (D.stalkToFiber y).hom
  let t : D.Fiber y := ev g
  let c := D.evalFiber y t
  let a : (specField 𝕜).presheaf.obj (op ⊤) := toSpecΓ (CommRingCat.of 𝕜) c
  refine ⟨(specField 𝕜).presheaf.germ ⊤ (D.toSpecField.base y) trivial a, fun hu ↦ ?_⟩
  have e := LocallyRingedSpace.stalkMap_germ_apply D.toSpecField ⊤ y trivial a
  have e' : D.toSpecField.c.app (op ⊤) a = D.constSection ⊤ c :=
    D.structureRingHom_toSpecField_apply c
  have hu' := hu.map ev
  rw [map_sub] at hu'
  have e'' : ev ((D.toSpecField.stalkMap y).hom
      ((specField 𝕜).presheaf.germ ⊤ (D.toSpecField.base y) trivial a)) = D.constFiber y c := by
    refine (congrArg ev e).trans ?_
    refine (D.stalkToFiber_germ _ _ _ _).trans ?_
    exact congrArg (fun s : D.presheaf.obj (op ⊤) ↦ s.1 ⟨y, trivial⟩) e'
  rw [e''] at hu'
  exact (IsLocalRing.mem_maximalIdeal _).mp (D.sub_constFiber_mem_maximalIdeal y t) hu'

end LocalModelData

/-- **The residue fields of a `𝕜`-analytic space are `𝕜`.** -/
theorem IsAnalyticSpaceOver.hasTrivialResidueExtensions {Y : LocallyRingedSpace.{0}}
    {s : Y ⟶ specField 𝕜} (hY : IsAnalyticSpaceOver 𝕜 Y s) : HasTrivialResidueExtensions s := by
  intro y g
  obtain ⟨n, D, ι, -, ⟨z, rfl⟩, hs⟩ := hY.exists_isOpenImmersion y
  obtain ⟨a, ha⟩ : ∃ a, ¬ IsUnit ((ι.stalkMap z).hom g - ((ι ≫ s).stalkMap z).hom a) := by
    rw [hs]
    exact D.hasTrivialResidueExtensions_toSpecField z _
  refine ⟨a, fun hu ↦ ha ?_⟩
  have := hu.map (ι.stalkMap z).hom
  rw [map_sub] at this
  rw [LocallyRingedSpace.stalkMap_comp]
  exact this

/-- A morphism over `𝕜` from a `𝕜`-analytic space has trivial residue field extensions. -/
theorem IsAnalyticSpaceOver.hasTrivialResidueExtensions_of_comp {X Y : LocallyRingedSpace.{0}}
    {p : Y ⟶ X} {t : X ⟶ specField 𝕜} (hY : IsAnalyticSpaceOver 𝕜 Y (p ≫ t)) :
    HasTrivialResidueExtensions p :=
  hY.hasTrivialResidueExtensions.of_comp

end AnalyticGeometry
