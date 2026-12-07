/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeII.Depth
import SGA.SGA2.ExposeVI.LocalCohomologyQuasicoherent
import SGA.SGA2.ExposeVII.CoherenceAvoidingDimension
import SGA.SGA2.ExposeVII.DepthCriteria

/-!
# SGA 2, Exposé XII, 5.11 3°: a sufficient condition for universal finiteness

Let `f : X → S` be flat, `U ⊆ X` open, `g : U → X` the inclusion, and suppose that the fibres of `f`
have depth `≥ n + 2` at their points outside `U`. Then `𝒪_X = g_* 𝒪_U` and `Rⁱg_* 𝒪_U = 0` for
`0 < i ≤ n`, and the same is true after every change of base
(`isIso_toPushforwardRestrict_unit_of_fibre_depth`,
`isZero_rightDerived_pushforward_unit_of_fibre_depth`, `le_depth_fiber_baseChange`).
-/

universe u

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry IsLocalRing

namespace SGA.SGA2.ExposeXII

/-- `f : X → S` has depth `≥ n` on its fibres along `Z`: for every `s ∈ S` and every point `z` of
the fibre `X_s` that lies in `Z`, `depth 𝒪_{X_s, z} ≥ n`. -/
def HasFibreDepth {X S : Scheme.{u}} (f : X ⟶ S) (Z : Set X) (n : ℕ) : Prop :=
  ∀ (s : S) (z : f.fiber s), f.fiberι s z ∈ Z →
    (n : ℕ∞) ≤ (maximalIdeal ((f.fiber s).presheaf.stalk z)).depth ((f.fiber s).presheaf.stalk z)

section BaseChange

variable {X S X' S' : Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S} {f' : X' ⟶ S'} {g' : X' ⟶ X}

/-- The map `X'_{s'} → X_s` of fibres in a cartesian square, `s = g(s')`. -/
noncomputable def fiberBaseChange (w : g' ≫ f = f' ≫ g) (s' : S') :
    f'.fiber s' ⟶ f.fiber (g s') :=
  pullback.lift (f'.fiberι s' ≫ g')
    (f'.fiberToSpecResidueField s' ≫ Spec.map (g.residueFieldMap s')) (by
      have h : f'.fiberι s' ≫ f' = f'.fiberToSpecResidueField s' ≫ S'.fromSpecResidueField s' :=
        pullback.condition
      rw [Category.assoc, w, Category.assoc,
        Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, reassoc_of% h])

theorem fiberBaseChange_fiberι (w : g' ≫ f = f' ≫ g) (s' : S') :
    fiberBaseChange w s' ≫ f.fiberι (g s') = f'.fiberι s' ≫ g' :=
  pullback.lift_fst _ _ _

/-- In a cartesian square the maps of fibres are flat. -/
theorem flat_fiberBaseChange (sq : IsPullback g' f' f g) (s' : S') :
    Flat (fiberBaseChange sq.w s') := by
  have h1 : IsPullback (f.fiberι (g s')) (f.fiberToSpecResidueField (g s')) f
      (S.fromSpecResidueField (g s')) := IsPullback.of_hasPullback _ _
  have h2 : IsPullback (f'.fiberι s' ≫ g') (f'.fiberToSpecResidueField s') f
      (S'.fromSpecResidueField s' ≫ g) :=
    (IsPullback.of_hasPullback f' (S'.fromSpecResidueField s')).paste_horiz sq
  have h3 : IsPullback (fiberBaseChange sq.w s') (f'.fiberToSpecResidueField s')
      (f.fiberToSpecResidueField (g s')) (Spec.map (g.residueFieldMap s')) := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) h1
    rw [fiberBaseChange_fiberι, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
    exact h2
  have : Flat (Spec.map (g.residueFieldMap s')) := by
    rw [Flat.SpecMap_iff]
    let : Field (S.residueField (g s')) := inferInstance
    algebraize [(g.residueFieldMap s').hom]
    exact (inferInstance : Module.Flat (S.residueField (g s')) (S'.residueField s'))
  exact MorphismProperty.of_isPullback h3.flip this

/-- **XII.5.11 3°, change of base**: the condition on the depth of the fibres is stable under every
change of base `S' → S`. -/
theorem HasFibreDepth.baseChange [LocallyOfFiniteType f] (sq : IsPullback g' f' f g) {Z : Set X}
    {n : ℕ} (h : HasFibreDepth f Z n) : HasFibreDepth f' (g' ⁻¹' Z) n := by
  intro s' z' hz'
  have : LocallyOfFiniteType f' := MorphismProperty.of_isPullback sq inferInstance
  have : Flat (fiberBaseChange sq.w s') := flat_fiberBaseChange sq s'
  have hmem : f.fiberι (g s') (fiberBaseChange sq.w s' z') ∈ Z := by
    rw [← Scheme.Hom.comp_apply, fiberBaseChange_fiberι, Scheme.Hom.comp_apply]
    exact hz'
  have hl : IsLocallyNoetherian (f.fiber (g s')) :=
    LocallyOfFiniteType.isLocallyNoetherian (f.fiberToSpecResidueField (g s'))
  have hl' : IsLocallyNoetherian (f'.fiber s') :=
    LocallyOfFiniteType.isLocallyNoetherian (f'.fiberToSpecResidueField s')
  refine (h (g s') _ hmem).trans ?_
  rw [SGA.SGA1.ExposeII.depth_stalk_eq_add_of_flat (fiberBaseChange sq.w s') z'
    (Flat.stalkMap _ z')]
  exact le_self_add

end BaseChange

section Vanishing

variable {X S : Scheme.{u}} (f : X ⟶ S) [Flat f] [LocallyOfFiniteType f] [IsLocallyNoetherian S]

/-- XII (16): for `f` flat, the depth of `X` is at least the depth of the fibre. -/
theorem HasFibreDepth.le_depth {Z : Set X} {n : ℕ} (h : HasFibreDepth f Z n) (x : X) (hx : x ∈ Z) :
    (n : ℕ∞) ≤ (maximalIdeal (X.presheaf.stalk x)).depth (X.presheaf.stalk x) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  rw [SGA.SGA1.ExposeII.depth_stalk_eq_add_of_flat f x (Flat.stalkMap f x)]
  refine (h (f x) (f.asFiber x) ?_).trans le_add_self
  rw [Scheme.Hom.fiberι_asFiber]
  exact hx

/-- The local cohomology of `𝒪_X` along `Z` vanishes in degrees `< n` if the fibres have depth `≥ n`
along `Z`. -/
theorem isZero_localCohomology_unit_of_fibre_depth (Z : Closeds X) {n : ℕ}
    (h : HasFibreDepth f Z n) (i : ℕ) (hi : i < n) :
    IsZero ((Scheme.Modules.localCohomology (Z : Set X) i).obj
      (SheafOfModules.unit X.ringCatSheaf : X.Modules)) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : (SheafOfModules.unit X.ringCatSheaf : X.Modules).IsFinitePresentation :=
    (ExposeVII.isCoherent_iff_isFinitePresentation _).mp
      (Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent X)
  have key := (ExposeVII.isZero_schemeLocalCohomology_iff_depth
    (SheafOfModules.unit X.ringCatSheaf : X.Modules) Z n).mpr fun x hx ↦ by
      refine ExposeVII.le_depth_of_iso _ (ExposeVII.unitStalkIso X x) n ?_
      rw [← Ideal.depth_eq_sga2Depth]
      exact h.le_depth f x hx
  exact (key i hi).of_iso ((ExposeVI.schemeLocalCohomologyIsoLocalCohomology Z i).symm.app _)

/-- **XII.5.11 3°, degree `0`**: let `f : X → S` be flat and locally of finite type, `S` locally
noetherian, `Z ⊆ X` closed with complement `g : U → X`, and suppose that the fibres of `f` have
depth `≥ 2` at their points in `Z`. Then `𝒪_X → g_* 𝒪_U` is an isomorphism.

`HasFibreDepth.baseChange` says that this remains true after every change of base. -/
theorem isIso_toPushforwardRestrict_unit_of_fibre_depth (Z : Closeds X)
    (h : HasFibreDepth f Z 2) :
    IsIso (Scheme.Modules.toPushforwardRestrict (Z : Set X) Z.isClosed
      (SheafOfModules.unit X.ringCatSheaf : X.Modules)) := by
  have h0 := (isZero_localCohomology_unit_of_fibre_depth f Z h 0 (by norm_num)).of_iso
    (Scheme.Modules.localCohomologyZeroIso (Z : Set X) Z.isClosed _).symm
  have h1 := (isZero_localCohomology_unit_of_fibre_depth f Z h 1 (by norm_num)).of_iso
    (Scheme.Modules.localCohomologyOneIso (Z : Set X) Z.isClosed _).symm
  have : Mono (Scheme.Modules.toPushforwardRestrict (Z : Set X) Z.isClosed
      (SheafOfModules.unit X.ringCatSheaf : X.Modules)) := Preadditive.mono_of_isZero_kernel _ h0
  have : Epi (Scheme.Modules.toPushforwardRestrict (Z : Set X) Z.isClosed
      (SheafOfModules.unit X.ringCatSheaf : X.Modules)) := Preadditive.epi_of_isZero_cokernel _ h1
  exact isIso_of_mono_of_epi _

/-- **XII.5.11 3°, higher degrees**: let `f : X → S` be flat and locally of finite type, `S` locally
noetherian, `Z ⊆ X` closed with complement `g : U → X`, and suppose that the fibres of `f` have
depth `≥ n + 2` at their points in `Z`. Then `Rⁱg_* 𝒪_U = 0` for `0 < i ≤ n`.

`HasFibreDepth.baseChange` says that this remains true after every change of base. -/
theorem isZero_rightDerived_pushforward_unit_of_fibre_depth (Z : Closeds X) {n : ℕ}
    (h : HasFibreDepth f Z (n + 2)) (i : ℕ) (h0 : 0 < i) (hi : i ≤ n) :
    IsZero (((Scheme.Modules.pushforward
        (Scheme.Modules.openComplementOf (Z : Set X) Z.isClosed).ι).rightDerived i).obj
      ((Scheme.Modules.restrictFunctor
        (Scheme.Modules.openComplementOf (Z : Set X) Z.isClosed).ι).obj
          (SheafOfModules.unit X.ringCatSheaf : X.Modules))) :=
  (isZero_localCohomology_unit_of_fibre_depth f Z h (i + 1) (by omega)).of_iso
    (Scheme.Modules.rightDerivedPushforwardRestrictIsoLocalCohomology (Z : Set X) Z.isClosed _ i h0)

end Vanishing

end SGA.SGA2.ExposeXII
