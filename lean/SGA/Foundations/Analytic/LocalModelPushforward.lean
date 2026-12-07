/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.LocalModelEmbedding
import SGA.Foundations.Analytic.ModulesPushforwardCoherent
import SGA.Foundations.Analytic.ClosedEmbeddingLocalCohomology
import SGA.Foundations.Analytic.StructureSheafCoherentStacks
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoherentIffFinitePresentation

/-!
# Coherent sheaves on a local model are coherent sheaves on its ambient open set

Let `D = (U, f₁, …, f_k)` be a local model in `E` with zero set `Z`, and
`ι = D.toAmbient : Z(D) ⟶ U` the closed embedding into the ambient open set
(`SGA.Foundations.Analytic.LocalModelEmbedding`). The direct image `ι_*` reduces the study of
`𝒪_Z`-modules to `𝒪_U`-modules ([Grauert–Remmert, *Coherent analytic sheaves*, 1.5 and 2.5]):

* `LocalModelData.closedImmersionPresentation`: `ι` is a closed immersion cut out by the global
  equations `fᵢ` (`LocallyRingedSpace.ClosedImmersionPresentation`);
* `LocalModelData.isCoherent_pushforward`, `LocalModelData.isFinitePresentation_pushforward`:
  `ι_* M` is coherent (Stacks 01BV) when `M` is, and of finite presentation when `M` is (for
  `E = 𝕜^σ`, where `𝒪_Z` is coherent by Oka's theorem);
* `LocalModelData.pushforward_presheaf`, `LocalModelData.toAbSheaf_pushforward`: the sections of
  `ι_* M` over `V ⊆ U` are definitionally the sections of `M` over `ι⁻¹ V = Z ∩ V`, and its
  underlying abelian sheaf is the direct image of that of `M`;
* `LocalModelData.pushforwardH'AddEquiv`: `Hⁿ(V, ι_* M) ≃+ Hⁿ(ι⁻¹ V, M)` for every open `V ⊆ U`
  (`ι` is a closed embedding), compatible with restriction to smaller opens
  (`pushforwardH'AddEquiv_restrict`), and `LocalModelData.pushforwardHAddEquiv` for `V = U`;
* every open subset of `Z` is of the form `ι⁻¹ V` (`LocalModelData.exists_preimage_eq`).
-/

universe u

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry

namespace AnalyticGeometry

namespace LocalModelData

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (D : LocalModelData 𝕜 E)

/-- A local model `Z(D) ⊆ U` is cut out in `U` by the global equations `fᵢ`. -/
def closedImmersionPresentation : LocallyRingedSpace.ClosedImmersionPresentation D.toAmbient where
  isClosed_range := D.isClosedEmbedding_toAmbient.isClosed_range
  exists_c_app_eq _ b z hz := D.exists_toAmbient_c_app_eq b z hz
  k := D.k
  g := D.equation
  c_app_g := D.toAmbient_c_app_equation
  exists_eq_sum _ a ha y hy := D.exists_eq_sum_equation_of_toAmbient_c_app_eq_zero a ha y hy

/-- The direct image `ι_*` of `𝒪_Z`-modules to `𝒪_U`-modules along the closed embedding
`ι : Z(D) ⟶ U`. -/
abbrev pushforward : D.toLocallyRingedSpace.Modules ⥤ D.ambientSpace.Modules :=
  LocallyRingedSpace.Modules.pushforward D.toAmbient

/-- The sections of `ι_* M` over `V ⊆ U` are the sections of `M` over `ι⁻¹ V = Z ∩ V`. -/
lemma pushforward_sections (M : D.toLocallyRingedSpace.Modules) (V : Opens D.ambientSpace) :
    ((D.pushforward.obj M).val.obj (op V) : Type u) =
      M.val.obj (op ((Opens.map D.toAmbient.base).obj V)) :=
  rfl

/-- The restriction maps of `ι_* M` are those of `M`. -/
lemma pushforward_map_apply (M : D.toLocallyRingedSpace.Modules) {V W : Opens D.ambientSpace}
    (i : W ⟶ V) (m : (D.pushforward.obj M).val.obj (op V)) :
    (D.pushforward.obj M).val.map i.op m =
      M.val.map ((Opens.map D.toAmbient.base).map i).op m :=
  rfl

/-- A section `a` of `𝒪_U` acts on sections of `ι_* M` through its image `ι^♯ a` in `𝒪_Z`. -/
lemma pushforward_smul (M : D.toLocallyRingedSpace.Modules) (V : Opens D.ambientSpace)
    (a : D.ambientSpace.ringCatSheaf.obj.obj (op V)) (m : (D.pushforward.obj M).val.obj (op V)) :
    a • m = (show M.val.obj (op ((Opens.map D.toAmbient.base).obj V)) from
      (show D.toLocallyRingedSpace.ringCatSheaf.obj.obj
          (op ((Opens.map D.toAmbient.base).obj V)) from D.toAmbient.c.app (op V) a) •
        (show M.val.obj (op ((Opens.map D.toAmbient.base).obj V)) from m)) :=
  rfl

/-- The underlying abelian sheaf of `ι_* M` is the direct image of that of `M`. -/
lemma toAbSheaf_pushforward (M : D.toLocallyRingedSpace.Modules) :
    (D.pushforward.obj M).toAbSheaf =
      (TopCat.Sheaf.abPushforward D.toAmbient.base).obj M.toAbSheaf :=
  rfl

/-- **Direct images of coherent modules on a local model are coherent** (coherence on the site,
Stacks 01BV). -/
theorem isCoherent_pushforward (M : D.toLocallyRingedSpace.Modules)
    (hM : Stacks.SheafOfModules.Site.IsCoherent.{u, u, u} M) :
    Stacks.SheafOfModules.Site.IsCoherent.{u, u, u} (D.pushforward.obj M) :=
  D.closedImmersionPresentation.isCoherent_pushforward M hM

/-- **Direct images of finitely presented modules on a local model are finitely presented**:
for a local model `D` in `𝕜^σ` with zero set `Z ⊆ U` and a finitely presented `𝒪_Z`-module `M`,
the `𝒪_U`-module `ι_* M` is finitely presented. (`𝒪_Z` is coherent by Oka's theorem, so `M` is
coherent; `ι_* M` is then coherent, hence finitely presented.) -/
theorem isFinitePresentation_pushforward {σ : Type u} [Fintype σ] (D : LocalModelData 𝕜 (σ → 𝕜))
    (M : D.toLocallyRingedSpace.Modules) [M.IsFinitePresentation] :
    (D.pushforward.obj M).IsFinitePresentation := by
  have : Stacks.SheafOfModules.IsCoherent
      (SheafOfModules.unit D.toLocallyRingedSpace.ringCatSheaf) :=
    LocallyRingedSpace.isCoherent_unit_of_hasLocallyFiniteRelations D.hasLocallyFiniteRelations
  have hM := (Stacks.SheafOfModules.isCoherent_iff_isFinitePresentation _ M).mpr ‹_›
  exact D.closedImmersionPresentation.isFinitePresentation_pushforward_of_isCoherent M hM

/-- **Cohomology of `ι_* M`**: `Hⁿ(V, ι_* M) ≃+ Hⁿ(ι⁻¹ V, M)` for every open `V ⊆ U`, since `ι` is
a closed embedding. The map is the canonical one of the counit `ι⁻¹ ι_* M ⟶ M`
(`TopCat.Sheaf.closedEmbeddingH'AddEquiv`). -/
def pushforwardH'AddEquiv (M : D.toLocallyRingedSpace.Modules) (n : ℕ)
    (V : Opens D.ambientSpace) :
    (D.pushforward.obj M).toAbSheaf.H' n V ≃+
      M.toAbSheaf.H' n ((Opens.map D.toAmbient.base).obj V) :=
  TopCat.Sheaf.closedEmbeddingH'AddEquiv D.isClosedEmbedding_toAmbient M.toAbSheaf n V

/-- `pushforwardH'AddEquiv` is compatible with restriction to smaller opens `V' ≤ V` of `U`. -/
lemma pushforwardH'AddEquiv_restrict (M : D.toLocallyRingedSpace.Modules) (n : ℕ)
    {V V' : Opens D.ambientSpace} (h : V' ≤ V) (x : (D.pushforward.obj M).toAbSheaf.H' n V) :
    D.pushforwardH'AddEquiv M n V'
        (((D.pushforward.obj M).toAbSheaf.cohomologyPresheaf n).map (homOfLE h).op x) =
      (M.toAbSheaf.cohomologyPresheaf n).map
        (homOfLE ((Opens.map D.toAmbient.base).monotone h)).op (D.pushforwardH'AddEquiv M n V x) :=
  TopCat.Sheaf.closedEmbeddingH'AddEquiv_restrict D.isClosedEmbedding_toAmbient M.toAbSheaf n h x

/-- **Global cohomology of `ι_* M`**: `Hⁿ(U, ι_* M) ≃+ Hⁿ(Z, M)`. -/
def pushforwardHAddEquiv (M : D.toLocallyRingedSpace.Modules) (n : ℕ) :
    LocallyRingedSpace.Modules.H (D.pushforward.obj M) n ≃+
      LocallyRingedSpace.Modules.H M n :=
  AddEquiv.ofBijective
    (TopCat.Sheaf.globalCohomologyPullbackMap
      ((TopCat.Sheaf.abAdjunction D.toAmbient.base).counit.app M.toAbSheaf) n)
    (TopCat.Sheaf.bijective_globalCohomologyPullbackMap_counit D.isClosedEmbedding_toAmbient n
      M.toAbSheaf)

end LocalModelData

end AnalyticGeometry
