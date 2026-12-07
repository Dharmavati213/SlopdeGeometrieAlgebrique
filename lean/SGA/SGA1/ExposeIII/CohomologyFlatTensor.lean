/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.FlatModuleCohomologyBaseChange.Cohomology

/-!
# Cohomology of `𝒢₀ ⊗ gr` (III.6.9)

SGA 1 III.6.9: let `S₀` be affine with ring `A₀`, `X₀` an `S₀`-scheme, and suppose the
`gr^{n+1}_𝓘(𝒪_S)` are locally free. Then, for `𝒢 = 𝒢₀ ⊗_{𝒪_{S₀}} gr^{n+1}_𝓘(𝒪_S)`,
`Hⁱ(X₀, 𝒢) = Hⁱ(X₀, 𝒢₀) ⊗_A gr^{n+1}_I(A)`.

This is the special case `g = 𝟙` of the Stacks Project, Tag 0GN5 (flat base change of cohomology
with coefficients in a flat module), proved in the Stacks Project in Lean over affine bases
(`Stacks.AlgebraicGeometry.ModuleBaseChange.nonempty_cohomologyBaseChangeIso`).
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory
open Stacks.AlgebraicGeometry.SectionsBaseChange Stacks.AlgebraicGeometry.ModuleBaseChange
open scoped TensorProduct

attribute [local instance] ModuleCat.hasLimitsOfSize
attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso Stacks.SheafInternalHom.isLocalization_sheafify
  Stacks.SheafInternalHom.monoidalCategory Stacks.SheafInternalHom.sheafifyMonoidal
  Stacks.SheafInternalHom.braidedCategory Stacks.SheafInternalHom.schemeMonoidalCategory

namespace SGA.SGA1.ExposeIII

variable {S X : Scheme.{u}}

/-- The functor `M ↦ Γ(S, G) ⊗_{Γ(S, 𝒪_S)} M` on `Γ(S, 𝒪_S)`-modules, for an `𝒪_S`-module `G`: the
functor `Stacks.TensorBimodule.functor` of the Stacks Project in Lean for the identity of `S`. The
tensor product is taken for the action of `Γ(S, 𝒪_S)` on `Γ(S, G)` through `(𝟙 S).appLE ⊤ ⊤`, which
is the usual action (`appLE_id_smul`). -/
noncomputable abbrev tensorSections (G : S.Modules) :
    ModuleCat.{u} Γ(S, ⊤) ⥤ ModuleCat.{u} Γ(S, ⊤) :=
  @Stacks.TensorBimodule.functor Γ(S, ⊤) Γ(S, ⊤) _ _ (baseAlgebra (𝟙 S)) Γ(G, ⊤) _
    (baseModule (𝟙 S) G ⊤) _ (coeffTower (𝟙 S) G)

/-- The action of `Γ(S, 𝒪_S)` on `Γ(S, G)` used in `tensorSections` is the usual one. -/
lemma appLE_id_smul (G : S.Modules) (a : Γ(S, ⊤)) (n : Γ(G, ⊤)) :
    ((𝟙 S : S ⟶ S).appLE ⊤ ⊤ (le_preimage_top (𝟙 S) ⊤)).hom a • n = a • n := by
  congr 1
  simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
  exact congrArg (fun φ : Γ(S, ⊤) ⟶ Γ(S, ⊤) ↦ φ.hom a) (S.presheaf.map_id (op ⊤))

/-- III.6.9, first assertion: let `f : X ⟶ S` be quasi-compact and quasi-separated with `S`
affine, `F` a quasi-coherent `𝒪_X`-module and `G` a quasi-coherent `𝒪_S`-module which is flat.
Then, in every degree `i`,
`Γ(S, G) ⊗_{Γ(S, 𝒪_S)} Hⁱ(X, F) ≅ Hⁱ(X, f^* G ⊗ F)` as `Γ(S, 𝒪_S)`-modules (Stacks Project,
Tag 0GN5, for the identity of `S`).

In SGA, `X = X₀`, `S = S₀ = Spec (A ⧸ I)`, `F = 𝒢₀ = 𝔤_{X₀/S₀}` and `G` is the sheaf of the
`A ⧸ I`-module `gr^{n+1}_I(A)`, assumed locally free. Differences: `G` is any flat quasi-coherent
module (that a locally free module is flat is not proved here); `f` is assumed quasi-compact and
quasi-separated, which SGA does not ask; `Hⁱ` is the `i`-th right derived functor of global
sections of `𝒪_X`-modules, a `Γ(X, 𝒪_X)`-module regarded as a `Γ(S, 𝒪_S)`-module along `f`
(`baseRestrictScalars f`); the tensor product is `tensorSections`. The consequences for the
obstruction classes (III.6.3) are not formalized. -/
theorem nonempty_tensorSections_cohomology_iso [IsAffine S] (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] (F : X.Modules) [F.IsQuasicoherent] (G : S.Modules)
    [G.IsQuasicoherent] (hG : IsFlatOver (𝟙 S : S ⟶ S).toLRSHom.toShHom G) (i : ℕ) :
    Nonempty
      ((baseRestrictScalars f ⋙ tensorSections G).obj
          (((SheafOfModules.evaluation.{u} X.ringCatSheaf (op (⊤ : X.Opens))).rightDerived i).obj
            F) ≅
        (baseRestrictScalars f).obj
          (((SheafOfModules.evaluation.{u} X.ringCatSheaf (op (⊤ : X.Opens))).rightDerived i).obj
            ((Scheme.Modules.pullback f).obj G ⊗ F : X.Modules))) := by
  obtain ⟨e⟩ := nonempty_cohomologyBaseChangeIso (IsPullback.id_horiz f) F G hG i
  exact ⟨e ≪≫ (baseRestrictScalars f).mapIso
    (((SheafOfModules.evaluation.{u} X.ringCatSheaf (op (⊤ : X.Opens))).rightDerived i).mapIso
      (whiskerLeftIso ((Scheme.Modules.pullback f).obj G) ((Scheme.Modules.pullbackId X).app F)))⟩

/-- III.6.9, the consequence SGA draws: under the hypotheses of
`nonempty_tensorSections_cohomology_iso`, if `Hⁱ(X, F) = 0` then `Hⁱ(X, f^* G ⊗ F) = 0` (in SGA:
`Hⁱ(X₀, 𝒢₀) = 0` implies `Hⁱ(X₀, 𝒢₀ ⊗ gr^{n+1}) = 0`). -/
theorem isZero_cohomology_pullback_tensor [IsAffine S] (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] (F : X.Modules) [F.IsQuasicoherent] (G : S.Modules)
    [G.IsQuasicoherent] (hG : IsFlatOver (𝟙 S : S ⟶ S).toLRSHom.toShHom G) (i : ℕ)
    (h : IsZero (((SheafOfModules.evaluation.{u} X.ringCatSheaf
      (op (⊤ : X.Opens))).rightDerived i).obj F)) :
    IsZero (((SheafOfModules.evaluation.{u} X.ringCatSheaf (op (⊤ : X.Opens))).rightDerived i).obj
      ((Scheme.Modules.pullback f).obj G ⊗ F : X.Modules)) := by
  obtain ⟨e⟩ := nonempty_tensorSections_cohomology_iso f F G hG i
  have h1 := (e.isZero_iff).mp ((baseRestrictScalars f ⋙ tensorSections G).map_isZero h)
  have h2 : Subsingleton ((baseRestrictScalars f).obj
      (((SheafOfModules.evaluation.{u} X.ringCatSheaf (op (⊤ : X.Opens))).rightDerived i).obj
        ((Scheme.Modules.pullback f).obj G ⊗ F : X.Modules))) :=
    ModuleCat.subsingleton_of_isZero h1
  exact @ModuleCat.isZero_of_subsingleton _ _ _ h2

end SGA.SGA1.ExposeIII
