/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.Morphisms
import SGA.Foundations.Analytic.OpenSubspace

/-!
# Values of sections of local models

For a local model `Z ⊆ U ⊆ E` (`AnalyticGeometry.LocalModelData`), a section `s` of `𝒪_Z` over `W`
is a family of classes `s(y) ∈ 𝒪_{E,y}/(f)`, `y ∈ W`.

* `LocalModelData.sectionFiber W y`: `s ↦ s(y)` as a ring homomorphism;
* `LocalModelData.isUnit_of_evalFiber_ne_zero`: a section with non-zero values is a unit;
* `LocalModelData.exists_forall_sectionFiber_eq_zero`,
  `LocalModelData.exists_forall_evalFiber_ne_zero`: a section with `s(y) = 0` vanishes near `y`,
  one with `s(y)` invertible is invertible near `y`;
* `LocalModelData.inclusionMap_c_app_apply`: on the open subspace `Z ∩ U'`
  (`LocalModelData.restrictU`) sections restrict without changing their classes;
* `LocalModelData.isKLinear_comp`: `𝕜`-linear morphisms of local models compose (morphisms
  induced by analytic maps are `𝕜`-linear: `LocalModelData.AnalyticMap.isKLinear_toHom`,
  `LocalHomeomorphSpace.lean`).

Reference: [Grauert–Remmert, *Coherent analytic sheaves*, §1.1].
-/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Topology

namespace AnalyticGeometry

namespace LocalModelData

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (D : LocalModelData 𝕜 E)

/-- The class `s(y) ∈ 𝒪_{E,y}/(f)` of a section `s` of a local model at a point `y`, as a ring
homomorphism. -/
def sectionFiber (W : Opens (TopCat.of D.zeroSet)) (y : D.zeroSet) (hy : y ∈ W) :
    D.presheaf.obj (op W) →+* D.Fiber y :=
  (Pi.evalRingHom _ (⟨y, hy⟩ : W)).comp (D.sectionsSubring W).subtype

@[simp] lemma sectionFiber_apply (W : Opens (TopCat.of D.zeroSet)) (y : D.zeroSet) (hy : y ∈ W)
    (s : D.presheaf.obj (op W)) : D.sectionFiber W y hy s = s.1 ⟨y, hy⟩ := rfl

variable {D}

/-- Sections with the same classes at every point are equal. -/
lemma ext_sectionFiber {W : Opens (TopCat.of D.zeroSet)} {s t : D.presheaf.obj (op W)}
    (h : ∀ y hy, D.sectionFiber W y hy s = D.sectionFiber W y hy t) : s = t :=
  Subtype.ext (funext fun y ↦ h y.1 y.2)

/-- The germ of a section `s` at `y` corresponds to the class `s(y)`. -/
lemma stalkIso_germ (W : Opens (TopCat.of D.zeroSet)) (y : D.zeroSet) (hy : y ∈ W)
    (s : D.presheaf.obj (op W)) : D.stalkIso y (D.presheaf.germ W y hy s) = s.1 ⟨y, hy⟩ :=
  D.stalkToFiber_germ W y hy s

/-- A section of a local model all of whose values are non-zero is a unit. -/
lemma isUnit_of_evalFiber_ne_zero {W : Opens (TopCat.of D.zeroSet)} (s : D.presheaf.obj (op W))
    (h : ∀ y hy, D.evalFiber y (s.1 ⟨y, hy⟩) ≠ 0) : IsUnit s := by
  refine RingedSpace.isUnit_of_isUnit_germ D.toLocallyRingedSpace.toRingedSpace W s
    fun y hy ↦ ?_
  refine (MulEquiv.isUnit_map (D.stalkIso y).toMulEquiv).mp ?_
  change IsUnit (D.stalkIso y (D.presheaf.germ W y hy s))
  rw [stalkIso_germ, isUnit_fiber_iff]
  exact h y hy

/-- The germ at `y` of a global section `s` is a unit iff the value `s(y)` is non-zero. -/
lemma isUnit_Γgerm_iff (s : D.presheaf.obj (op ⊤)) (y : D.zeroSet) :
    IsUnit (D.toLocallyRingedSpace.presheaf.Γgerm y s) ↔ D.evalFiber y (s.1 ⟨y, trivial⟩) ≠ 0 := by
  refine (MulEquiv.isUnit_map (D.stalkIso y).toMulEquiv).symm.trans ?_
  change IsUnit (D.stalkIso y (D.presheaf.germ ⊤ y (Set.mem_univ _) s)) ↔ _
  rw [stalkIso_germ, isUnit_fiber_iff]

/-- A global section whose class at `y` vanishes vanishes on a neighbourhood of `y`. -/
lemma exists_forall_sectionFiber_eq_zero (s : D.presheaf.obj (op ⊤)) (y : D.zeroSet)
    (hs : s.1 ⟨y, trivial⟩ = 0) :
    ∃ V : Opens (TopCat.of D.zeroSet), y ∈ V ∧ ∀ z ∈ V, s.1 ⟨z, trivial⟩ = 0 := by
  have hy : y ∈ (⊤ : Opens (TopCat.of D.zeroSet)) := Set.mem_univ _
  have h : D.presheaf.germ ⊤ y hy s = D.presheaf.germ ⊤ y hy 0 := by
    apply (D.stalkIso y).injective
    rw [stalkIso_germ, stalkIso_germ, hs]
    rfl
  obtain ⟨V, hyV, i₁, i₂, hV⟩ := D.presheaf.germ_eq y hy hy s 0 h
  refine ⟨V, hyV, fun z hz ↦ ?_⟩
  have := congrArg (fun t : D.presheaf.obj (op V) ↦ t.1 ⟨z, hz⟩) hV
  exact this.trans (by rw [map_zero]; rfl)

/-- A global section whose value at `y` is non-zero has non-zero values near `y`. -/
lemma exists_forall_evalFiber_ne_zero (s : D.presheaf.obj (op ⊤)) (y : D.zeroSet)
    (hs : D.evalFiber y (s.1 ⟨y, trivial⟩) ≠ 0) :
    ∃ V : Opens (TopCat.of D.zeroSet), y ∈ V ∧ ∀ z ∈ V, D.evalFiber z (s.1 ⟨z, trivial⟩) ≠ 0 := by
  have hc : Continuous fun z : D.zeroSet ↦ D.evalFiber z (s.1 ⟨z, trivial⟩) :=
    (D.continuous_evalFiber_section s).comp
      (f := fun z : D.zeroSet ↦ (⟨z, trivial⟩ : (⊤ : Opens (TopCat.of D.zeroSet))))
      (continuous_id.subtype_mk _)
  exact ⟨⟨_, isOpen_compl_singleton.preimage hc⟩, hs, fun z hz ↦ hz⟩

omit [CompleteSpace 𝕜] in
/-- An open subset of the zero set of a local model is cut out by an open subset of the ambient
space. -/
lemma exists_isOpen_preimage_eq (V : Opens (TopCat.of D.zeroSet)) :
    ∃ U' : Set E, IsOpen U' ∧ ∀ z : D.zeroSet, z ∈ V ↔ (z : E) ∈ U' := by
  obtain ⟨U', hU', h⟩ := isOpen_induced_iff.mp V.isOpen
  refine ⟨U', hU', fun z ↦ ?_⟩
  change z ∈ (V : Set D.zeroSet) ↔ _
  rw [← h]
  rfl

variable (D) {U' : Set E} (hU' : IsOpen U')

/-- On the open subspace `Z ∩ U'`, sections restrict without changing their classes. -/
lemma inclusionMap_c_app_apply (W : Opens (TopCat.of D.zeroSet)) (s : D.presheaf.obj (op W))
    (z : (D.restrictU U' hU').zeroSet) (hz : (inclusionMap D U' hU').toHom.base z ∈ W) :
    ((inclusionMap D U' hU').toHom.c.app (op W) s).1 ⟨z, hz⟩ =
      s.1 ⟨(inclusionMap D U' hU').pointMap z, hz⟩ :=
  inclusionMap_fiberMap_apply D U' hU' z _

variable {D}

/-- `𝕜`-linear morphisms of local models compose. -/
lemma isKLinear_comp {E' E'' : Type} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] {D' : LocalModelData 𝕜 E'}
    {D'' : LocalModelData 𝕜 E''} {f : D''.toLocallyRingedSpace ⟶ D'.toLocallyRingedSpace}
    {g : D'.toLocallyRingedSpace ⟶ D.toLocallyRingedSpace} (hf : IsKLinear f)
    (hg : IsKLinear g) : IsKLinear (f ≫ g) := by
  rw [isKLinear_iff_comp_toSpecField] at hf hg ⊢
  rw [Category.assoc, hg, hf]

end LocalModelData

end AnalyticGeometry
