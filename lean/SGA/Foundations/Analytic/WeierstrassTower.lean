/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.WeierstrassSubspace
import SGA.Foundations.Analytic.ModulesPushforwardFinite

/-!
# Towers of Weierstrass maps

A *Weierstrass tower* over a local model `D` is a composite
`Z_m → Z_{m-1} → ⋯ → Z_0 = Z(D)` of projections of Weierstrass models
(`LocalModelData.weierstrassProjection`): `Z_{i+1} = Z(ω_{i+1}) ⊆ Z_i × 𝕜` is cut out by a monic
polynomial `ω_{i+1}` in one more variable whose coefficients are analytic functions on the ambient
open set of `Z_i`. This file shows, for `𝕜` algebraically closed and locally compact (e.g. `ℂ`):

* `LocallyRingedSpace.HasFreeDirectImage.comp`: if `f_* 𝒪` and `g_* 𝒪` are free with bases indexed
  by finite sets `I` and `J`, then `(f ≫ g)_* 𝒪` is free with basis indexed by `I × J`
  (`f_*` is additive and `(f ≫ g)_* = g_* ∘ f_*`); with
  `LocalModelData.hasFreeDirectImage_weierstrassProjection`, the direct image of the structure
  sheaf along a Weierstrass tower is free of rank `∏ deg ω_i`;
* `AnalyticGeometry.IsFiniteMap.comp`: finite maps (proper with finite fibres) compose; so a
  Weierstrass tower is a finite map;
* `LocalModelData.isFinitePresentation_pushforward_weierstrassSubspace`: for a closed subspace
  `Y = Z(ω, e₁, …, e_r)` of the top of a Weierstrass tower `p : Z(ω) → Z_{m-1} → Z(D)`, the
  direct image of `𝒪_Y` along `Y → Z(D)` is of finite presentation. It is `p_*` of the cokernel
  presentation of `π_* 𝒪_Y` on `Z_{m-1}` (`LocalModelData.exact_weierstrassRelation`), and `p_*`
  is exact because `p` is closed with finite fibres
  (`LocallyRingedSpace.Modules.preservesHomology_pushforward`).

This is Grauert's finite mapping theorem (Grauert–Remmert, *Coherent analytic sheaves*, 2.3–2.4)
for the structure sheaves of closed subspaces of Weierstrass towers: the local form of the
analytification of a finite morphism `Spec B → Spec A` (`B = A[t₁, …, t_m]/I` with `I` containing
monic polynomials `ω_i(t_i)`), as needed for SGA 1 XII.4.6.
-/

noncomputable section

-- as in `SGA.Foundations.Analytic.ModulesStalk`
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
open LocallyRingedSpace Modules

namespace AlgebraicGeometry.LocallyRingedSpace

variable {X Y Z : LocallyRingedSpace.{0}}

/-- The direct image `f_* 𝒪_X` of the structure sheaf is a free `𝒪_Y`-module with basis indexed
by `I`. -/
def HasFreeDirectImage (f : X ⟶ Y) (I : Type) : Prop :=
  Nonempty ((pushforward f).obj (SheafOfModules.unit X.ringCatSheaf) ≅ freeModule Y I)

/-- If `f_* 𝒪_X` is free with basis indexed by a finite set `I`, then so is the direct image of a
free module: `f_*(𝒪_Xᴶ) ≅ 𝒪_Y^{J × I}`. -/
noncomputable def HasFreeDirectImage.pushforwardFreeIso {f : X ⟶ Y} {I : Type}
    (e : (pushforward f).obj (SheafOfModules.unit X.ringCatSheaf) ≅ freeModule Y I)
    (J : Type) [Finite J] :
    (pushforward f).obj (freeModule X J) ≅ freeModule Y (J × I) :=
  Modules.pushforwardFreeIso f J ≪≫ Sigma.mapIso (fun _ ↦ e) ≪≫
    sigmaSigmaIso (C := Y.Modules) (fun _ : J ↦ I) (fun _ _ ↦ SheafOfModules.unit Y.ringCatSheaf) ≪≫
    (Sigma.reindex (C := Y.Modules) (Equiv.sigmaEquivProd J I).symm
      (fun _ ↦ SheafOfModules.unit Y.ringCatSheaf)).symm

lemma HasFreeDirectImage.nonempty_pushforward_freeModule_iso {f : X ⟶ Y} {I : Type}
    (h : HasFreeDirectImage f I) (J : Type) [Finite J] :
    Nonempty ((pushforward f).obj (freeModule X J) ≅ freeModule Y (J × I)) :=
  h.map fun e ↦ pushforwardFreeIso e J

/-- Free direct images compose: if `f_* 𝒪_X ≅ 𝒪_Yᴵ` and `g_* 𝒪_Y ≅ 𝒪_Zᴶ` with `I` finite, then
`(f ≫ g)_* 𝒪_X ≅ 𝒪_Z^{I × J}`. -/
theorem HasFreeDirectImage.comp {f : X ⟶ Y} {g : Y ⟶ Z} {I J : Type} [Finite I]
    (hf : HasFreeDirectImage f I) (hg : HasFreeDirectImage g J) :
    HasFreeDirectImage (f ≫ g) (I × J) := by
  obtain ⟨e⟩ := hf
  obtain ⟨e'⟩ := hg
  exact ⟨(pushforward g).mapIso e ≪≫ pushforwardFreeIso e' I⟩

/-- A free direct image with a finite basis is of finite presentation. -/
theorem HasFreeDirectImage.isFinitePresentation {f : X ⟶ Y} {I : Type} [Finite I]
    (hf : HasFreeDirectImage f I) :
    SheafOfModules.IsFinitePresentation.{0}
      ((pushforward f).obj (SheafOfModules.unit X.ringCatSheaf)) := by
  obtain ⟨e⟩ := hf
  exact Stacks.SheafOfModules.Intrinsic.isFinitePresentation_of_iso.{0, 0, 0} e.symm inferInstance

end AlgebraicGeometry.LocallyRingedSpace

namespace AnalyticGeometry

/-- Finite maps (proper with finite fibres) compose. -/
theorem IsFiniteMap.comp {X Y Z : LocallyRingedSpace.{0}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsFiniteMap f) (hg : IsFiniteMap g) : IsFiniteMap (f ≫ g) := by
  refine ⟨hg.1.comp hf.1, fun z ↦ ?_⟩
  have : (f ≫ g).base ⁻¹' {z} = f.base ⁻¹' (g.base ⁻¹' {z}) := rfl
  rw [this]
  exact (hg.2 z).preimage' fun y _ ↦ hf.2 y

namespace LocalModelData

open LocallyRingedSpace

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {σ : Type} [Fintype σ]
  (D : LocalModelData 𝕜 (σ → 𝕜)) {b : ℕ} (c : Fin b → (σ → 𝕜) → 𝕜)
  (hc : ∀ k, ∀ z ∈ D.U, AnalyticAt 𝕜 (c k) z)

/-- The direct image of the structure sheaf along the projection of a Weierstrass model is free
of rank `b`, with basis `1, t, …, t^{b-1}` (`isIso_weierstrassBasisHom`). -/
theorem hasFreeDirectImage_weierstrassProjection [IsAlgClosed 𝕜] [ProperSpace 𝕜] :
    HasFreeDirectImage (D.weierstrassProjection c hc).toHom (Fin b) :=
  have := isIso_weierstrassBasisHom (D := D) (c := c) (hc := hc)
  ⟨(asIso (D.weierstrassBasisHom c hc)).symm⟩

variable {D c hc} {r : ℕ} {e : Fin r → (Option σ → 𝕜) → 𝕜}
  {he : ∀ j, ∀ x ∈ (D.weierstrassModel c hc).U, AnalyticAt 𝕜 (e j) x}

/-- The projection `Z(ω, e) → Z(D)` of a closed subspace of a Weierstrass model has finite
fibres. -/
theorem finite_weierstrassSubspaceProjection_fiber (a : D.zeroSet) :
    ((weierstrassSubspaceProjection D c hc e he).pointMap ⁻¹' {a}).Finite := by
  have h : (weierstrassSubspaceProjection D c hc e he).pointMap ⁻¹' {a} =
      addEquationsPoint (D := D.weierstrassModel c hc) (e := e) (he := he) ⁻¹'
        ((D.weierstrassProjection c hc).pointMap ⁻¹' {a}) := rfl
  rw [h]
  refine (finite_weierstrassProjection_fiber (c := c) (hc := hc) a).preimage ?_
  intro y _ y' _ h
  exact Subtype.ext (congrArg Subtype.val h :)

/-- The projection `Z(ω, e) → Z(D)` of a closed subspace of a Weierstrass model is proper. -/
theorem isProperMap_weierstrassSubspaceProjection [ProperSpace 𝕜] :
    IsProperMap (weierstrassSubspaceProjection D c hc e he).pointMap := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨(weierstrassSubspaceProjection D c hc e he).continuous_pointMap,
      isClosedMap_weierstrassSubspaceProjection, fun a ↦ ?_⟩
  exact (finite_weierstrassSubspaceProjection_fiber a).isCompact

/-- The projection `Z(ω, e) → Z(D)` is a finite map. -/
theorem isFiniteMap_weierstrassSubspaceProjection [ProperSpace 𝕜] :
    IsFiniteMap (weierstrassSubspaceProjection D c hc e he).toHom :=
  ⟨isProperMap_weierstrassSubspaceProjection, finite_weierstrassSubspaceProjection_fiber⟩

/-- **Grauert's finite mapping theorem for closed subspaces of Weierstrass towers** (structure
sheaf). Let `p : Z(D) → X` be a morphism of locally ringed spaces whose underlying map is closed
with finite fibres and with `p_* 𝒪_{Z(D)}` free of finite rank (e.g. a Weierstrass tower,
`hasFreeDirectImage_weierstrassProjection`, `HasFreeDirectImage.comp`), and
`Y = Z(ω, e₁, …, e_r) ⊆ Z(D) × 𝕜` a closed subspace of a Weierstrass model over `Z(D)`. Then the
direct image of `𝒪_Y` along `Y → Z(D) → X` is of finite presentation. -/
theorem isFinitePresentation_pushforward_weierstrassSubspace [IsAlgClosed 𝕜] [ProperSpace 𝕜]
    {X : LocallyRingedSpace.{0}} (p : D.toLocallyRingedSpace ⟶ X) (hp : IsClosedMap p.base)
    (hpfin : ∀ x, (p.base ⁻¹' {x}).Finite) {I : Type} [Finite I] (hfree : HasFreeDirectImage p I) :
    SheafOfModules.IsFinitePresentation.{0}
      ((pushforward ((weierstrassSubspaceProjection D c hc e he).toHom ≫ p)).obj
        (SheafOfModules.unit _)) := by
  obtain ⟨eI⟩ := hfree
  let S := ShortComplex.mk _ _ (weierstrassRelationHom_comp_basisHom (D := D) (c := c)
    (hc := hc) (e := e) (he := he))
  have hS : S.Exact := exact_weierstrassRelation
  have : Epi S.g := epi_weierstrassSubspaceBasisHom
  have hS' : (S.map (pushforward p)).Exact := exact_map_pushforward p hp hpfin hS
  have := preservesEpimorphisms_pushforward p hp hpfin
  have : Epi (S.map (pushforward p)).g := (pushforward p).map_epi S.g
  have h₁ : SheafOfModules.IsFinitePresentation.{0} (S.map (pushforward p)).X₁ :=
    Stacks.SheafOfModules.Intrinsic.isFinitePresentation_of_iso.{0, 0, 0}
      (HasFreeDirectImage.pushforwardFreeIso eI _).symm inferInstance
  have h₂ : SheafOfModules.IsFinitePresentation.{0} (S.map (pushforward p)).X₂ :=
    Stacks.SheafOfModules.Intrinsic.isFinitePresentation_of_iso.{0, 0, 0}
      (HasFreeDirectImage.pushforwardFreeIso eI _).symm inferInstance
  have hfp := isFinitePresentation_cokernel (S.map (pushforward p)).f
  exact Stacks.SheafOfModules.Intrinsic.isFinitePresentation_of_iso.{0, 0, 0}
    ((Limits.cokernelIsCokernel _).coconePointUniqueUpToIso hS'.gIsCokernel) hfp

end LocalModelData

end AnalyticGeometry
