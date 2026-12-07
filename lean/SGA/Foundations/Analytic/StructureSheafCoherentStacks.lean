/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.AnalyticSpace
import SGA.Foundations.Analytic.StructureSheafCoherent
import SGA.Foundations.Analytic.StructureSheafCoherentStacksBridge

/-!
# Oka's coherence theorem for analytic spaces, in the sense of the Stacks library

The structure sheaf of a `𝕜`-analytic space `X` is coherent as a module over itself in the sense
of the Stacks library (`Stacks.SheafOfModules.IsCoherent`, Tag 01BV):
`AnalyticGeometry.isCoherent_unit_of_isAnalyticSpace`. Consequently (Stacks Tag 01BZ) the
coherent `𝒪_X`-modules are the modules of finite presentation, which are closed under kernels,
cokernels and extensions (`SGA.Foundations.Analytic.StructureSheafCoherentStacksClosure`).

The proof: the relations of the structure sheaf of a local model `Z(D) ⊆ 𝕜^σ` are locally of
finite type (`LocalModelData.hasLocallyFiniteRelations`, from the germ form of Oka's theorem
`LocalModelData.exists_relations_fiber`, since every section of `𝒪_D` is locally the class of an
analytic function); this property is invariant under isomorphisms and local
(`SGA.Foundations.Analytic.StructureSheafCoherentStacksLocal`), so it holds on analytic spaces
(`IsAnalyticSpace.hasLocallyFiniteRelations`), and it gives coherence in the sense of the Stacks
library (`LocallyRingedSpace.isCoherent_unit_of_hasLocallyFiniteRelations`).

References: K. Oka (1950); Grauert–Remmert, *Coherent analytic sheaves*, 2.5;
J.-P. Serre, *Géométrie algébrique et géométrie analytique*, §2; SGA 1, XII.1;
Stacks Project, Tags 01BV, 01BZ.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry

namespace AnalyticGeometry

namespace LocalModelData

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {σ : Type u} [Fintype σ]
  (D : LocalModelData 𝕜 (σ → 𝕜))

/-- A section of the structure sheaf of a local model is, near every point, the class of a single
analytic function. -/
lemma exists_classOf_eq_of_section {W : Opens (TopCat.of D.zeroSet)} (s : D.presheaf.obj (op W))
    (z : D.zeroSet) (hz : z ∈ W) :
    ∃ (V : Opens (TopCat.of D.zeroSet)) (hVW : V ≤ W) (_ : z ∈ V) (g : (σ → 𝕜) → 𝕜)
      (hg : ∀ y : D.zeroSet, y ∈ V → AnalyticAt 𝕜 g y),
      ∀ (y : D.zeroSet) (hy : y ∈ V), s.1 ⟨y, hVW hy⟩ = D.classOf y g (hg y hy) := by
  obtain ⟨V, hzV, i, g, hg, hs⟩ := s.2 ⟨z, hz⟩
  exact ⟨V, i.le, hzV, g, fun y hy ↦ hg ⟨y, hy⟩, fun y hy ↦ hs ⟨y, hy⟩⟩

/-- **The structure sheaf of a local model has locally finite relations**: the germ form of Oka's
coherence theorem for `𝒪_D = (𝒪_U/(f))|_Z` (`exists_relations_fiber`), read on sections. -/
theorem hasLocallyFiniteRelations : D.toLocallyRingedSpace.HasLocallyFiniteRelations := by
  intro W p s z hz
  choose V hVW hzV g hg hs using fun i ↦ D.exists_classOf_eq_of_section (s i) z hz
  obtain ⟨V', hV', hzV', hgV', m, r, hr, hrel⟩ :=
    D.exists_relations_fiber z (g := g) fun i ↦ hg i z (hzV i)
  let O : Opens (TopCat.of D.zeroSet) :=
    (W ⊓ ⨅ i, V i) ⊓ ⟨Subtype.val ⁻¹' V', hV'.preimage continuous_subtype_val⟩
  have hOW : O ≤ W := inf_le_left.trans inf_le_left
  have hOV : ∀ i, O ≤ V i := fun i ↦ inf_le_left.trans (inf_le_right.trans (iInf_le _ i))
  have hzO : z ∈ O := by
    refine ⟨⟨hz, ?_⟩, hzV'⟩
    rw [Opens.coe_iInf, Set.mem_iInter]
    exact hzV
  refine ⟨O, hOW, hzO, m, fun k i ↦ D.classSectionOn (r k i) O fun y hy ↦ hr k i y.1 hy.2,
    fun y hy ↦ ?_⟩
  let φ := (D.stalkIso y).symm
  have h1 : (fun i ↦ D.presheaf.germ W y (hOW hy) (s i)) =
      fun i ↦ φ (D.classOf y (g i) (hgV' i y.1 hy.2)) := funext fun i ↦ by
    rw [RingEquiv.eq_symm_apply]
    change D.stalkToFiber y (D.presheaf.germ W y (hOW hy) (s i)) = _
    rw [stalkToFiber_germ]
    exact hs i y (hOV i hy)
  have h2 : (fun k i ↦ D.presheaf.germ O y hy
      (D.classSectionOn (r k i) O fun y hy ↦ hr k i y.1 hy.2)) =
      fun k i ↦ φ (D.classOf y (r k i) (hr k i y.1 hy.2)) := funext fun k ↦ funext fun i ↦ by
    rw [RingEquiv.eq_symm_apply]
    change D.stalkToFiber y _ = _
    rw [stalkToFiber_germ]
    rfl
  change relationModule (fun i ↦ D.presheaf.germ W y (hOW hy) (s i)) =
    Submodule.span (D.presheaf.stalk y) (Set.range fun k i ↦ D.presheaf.germ O y hy
      (D.classSectionOn (r k i) O fun y hy ↦ hr k i y.1 hy.2))
  rw [h1, h2]
  exact relationModule_map_eq_span φ _ _ (hrel y hy.2)

end LocalModelData

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

/-- The structure sheaf of an analytic space has locally finite relations: it is locally
isomorphic to the structure sheaf of a local model. -/
theorem IsAnalyticSpace.hasLocallyFiniteRelations {X : LocallyRingedSpace.{0}}
    (hX : IsAnalyticSpace 𝕜 X) : X.HasLocallyFiniteRelations :=
  LocallyRingedSpace.hasLocallyFiniteRelations_of_restrict fun x ↦ by
    obtain ⟨U, hxU, n, D, ⟨e⟩⟩ := hX x
    exact ⟨U, hxU, LocallyRingedSpace.HasLocallyFiniteRelations.of_iso e
      D.hasLocallyFiniteRelations⟩

/-- **Oka's coherence theorem for analytic spaces** ([Grauert–Remmert, *Coherent analytic
sheaves*, 2.5]): the structure sheaf of a `𝕜`-analytic space `X` is a coherent `𝒪_X`-module in
the sense of the Stacks library (Stacks Tag 01BV). By Stacks Tag 01BZ
(`Stacks.SheafOfModules.isCoherent_iff_isFinitePresentation`) the coherent `𝒪_X`-modules are then
exactly the `𝒪_X`-modules of finite presentation. -/
theorem isCoherent_unit_of_isAnalyticSpace {X : LocallyRingedSpace.{0}}
    (hX : IsAnalyticSpace 𝕜 X) :
    Stacks.SheafOfModules.IsCoherent (SheafOfModules.unit X.ringCatSheaf) :=
  LocallyRingedSpace.isCoherent_unit_of_hasLocallyFiniteRelations hX.hasLocallyFiniteRelations

end AnalyticGeometry
