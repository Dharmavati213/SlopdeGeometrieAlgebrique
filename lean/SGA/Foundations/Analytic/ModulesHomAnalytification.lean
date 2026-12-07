/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.Modules
import SGA.Foundations.Analytic.ModulesHom
import SGA.Foundations.Cohomology.SheafHomCoherent
import Mathlib.RingTheory.RingHom.Flat
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FinitePresentationPullback

/-!
# Inverse images of finitely presented modules; the comparison map in degree `0`

For a morphism of locally ringed spaces `f : X ⟶ Y`:

* `LocallyRingedSpace.Modules.isFinitePresentation_pullback`: the inverse image `f^* M` of an
  `𝒪_Y`-module of finite presentation is of finite presentation (Stacks Project, Tag 01BQ;
  EGA 0_I 5.2.4). This is Axiom Math's `Stacks.SheafOfModules.modulePullback_isFinitePresentation`
  for ringed spaces: `LocallyRingedSpace.Modules.pullback f` is definitionally its
  `RingedSpaceModuleAdjunction.modulePullback`.
* `LocallyRingedSpace.Modules.bijective_pullbackCohomologyMap_zero_iff`: in degree `0`, the
  canonical map `H⁰(Y, M) → H⁰(X, f^* M)` (`pullbackCohomologyMap f M 0`) is bijective iff the map
  on global sections `Γ(Y, M) → Γ(X, f^* M)` induced by the unit `M → f_* f^* M` is
  (`pullbackGlobalSectionsMap`).

These are the first clause of SGA 1 XII.4.4 (`F^an` is coherent, in the sense of finite
presentation) and the form of XII.4.3 in degree `0` used for full faithfulness
(Serre, GAGA, no. 12, théorème 2).
-/

universe u

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

variable {X Y : LocallyRingedSpace.{u}} (f : X ⟶ Y)

/-- The inverse image of an `𝒪_Y`-module of finite presentation along a morphism of locally ringed
spaces is of finite presentation (Stacks Project, Tag 01BQ; EGA 0_I 5.2.4). -/
theorem isFinitePresentation_pullback (M : Y.Modules) [M.IsFinitePresentation] :
    ((pullback f).obj M).IsFinitePresentation := by
  have : SheafOfModules.IsFinitePresentation.{u}
      (R := _root_.structureSheafRing Y.toRingedSpace) M := ‹_›
  exact Stacks.SheafOfModules.modulePullback_isFinitePresentation (X := X.toRingedSpace)
    (Y := Y.toRingedSpace) f.toShHom M

/-- The map `Γ(Y, M) → Γ(X, f^* M)` on global sections induced by the unit `M → f_* f^* M` of the
adjunction `f^* ⊣ f_*` (sections of `f_* f^* M` over `⊤` are those of `f^* M` over `f⁻¹(⊤) = ⊤`). -/
def pullbackGlobalSectionsMap (M : Y.Modules) :
    M.presheaf.obj (op ⊤) →+ ((pullback f).obj M).presheaf.obj (op ⊤) where
  toFun s := ((pullback f).obj M).presheaf.map (homOfLE (TopCat.Sheaf.top_le_map_top f.base)).op
    (((pullbackPushforwardAdjunction f).unit.app M).val.app (op ⊤) s)
  map_zero' := by erw [map_zero, map_zero]
  map_add' _ _ := by erw [map_add, map_add]

lemma pullbackGlobalSectionsMap_apply (M : Y.Modules) (s : M.presheaf.obj (op ⊤)) :
    pullbackGlobalSectionsMap f M s =
      ((pullback f).obj M).presheaf.map (homOfLE (TopCat.Sheaf.top_le_map_top f.base)).op
        (((pullbackPushforwardAdjunction f).unit.app M).val.app (op ⊤) s) :=
  rfl

/-- In degree `0`, the canonical map `H⁰(Y, M) → H⁰(X, f^* M)` is, through
`H⁰(-) ≃ Γ(⊤, -)`, the map on global sections induced by the unit `M → f_* f^* M`
(`pullbackGlobalSectionsMap`); in particular one is bijective iff the other is. -/
theorem bijective_pullbackCohomologyMap_zero_iff (M : Y.Modules) :
    Function.Bijective (pullbackCohomologyMap f M 0) ↔
      Function.Bijective (pullbackGlobalSectionsMap f M) := by
  let eY := (CategoryTheory.Sheaf.H'.addEquivH (isTerminalTop (α := Opens Y.carrier))
    M.toAbSheaf 0).symm.trans (CategoryTheory.Sheaf.H'.equiv₀ M.toAbSheaf ⊤)
  let eX := (CategoryTheory.Sheaf.H'.addEquivH (isTerminalTop (α := Opens X.carrier))
    ((pullback f).obj M).toAbSheaf 0).symm.trans
      (CategoryTheory.Sheaf.H'.equiv₀ ((pullback f).obj M).toAbSheaf ⊤)
  have key : ∀ y, eX (pullbackCohomologyMap f M 0 y) = pullbackGlobalSectionsMap f M (eY y) := by
    intro y
    obtain ⟨x, rfl⟩ := (CategoryTheory.Sheaf.H'.addEquivH (isTerminalTop (α := Opens Y.carrier))
      M.toAbSheaf 0).surjective y
    simp only [eX, eY, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
    rw [pullbackCohomologyMap, ← TopCat.Sheaf.addEquivH_cohomologyPullbackMap,
      AddEquiv.symm_apply_apply, TopCat.Sheaf.H'_equiv₀_cohomologyPullbackMap]
    rw [abPullbackToPullback]
    erw [Equiv.apply_symm_apply]
    rfl
  have hcomp : ⇑(pullbackCohomologyMap f M 0) = eX.symm ∘ pullbackGlobalSectionsMap f M ∘ eY := by
    funext y
    exact (eX.symm_apply_apply _).symm.trans (congrArg eX.symm (key y))
  rw [hcomp, EquivLike.comp_bijective]
  exact EquivLike.bijective_comp eY _

/-! ### Inverse images of `ℋom` -/

/-- Inverse images commute with `ℋom` out of a module of finite presentation along a flat morphism
(Stacks Project, Tag 0C6I; EGA 0_I 6.7.6; proved in
`SGA.Foundations.Analytic.ModulesHomPullbackComparison` as `sheafHomPullbackStatement`): for a
morphism of locally ringed spaces `f : X ⟶ Y` whose maps on stalks are flat and `𝒪_Y`-modules
`M`, `N` with `M` of finite presentation, there is an isomorphism
`f^* ℋom(M, N) ≅ ℋom(f^* M, f^* N)` which on global sections sends (the image under
`Γ(Y, -) → Γ(X, f^* -)` of) the section of `ℋom(M, N)` attached to `α : M ⟶ N` to the section
attached to `f^* α`. Axiom Math's Stacks library proves the isomorphism part
(`Stacks.SheafHomPullback.pullbackSheafHomComparison_isIso`) for any comparison morphism
satisfying the section formula `f^*φ(f^*t) = f^*(φ(t))` (`PullbackSheafHomComparison`); such a
morphism for `LocallyRingedSpace.Modules.sheafHom` is `sheafHomPullbackComparison`. -/
def SheafHomPullbackStatement : Prop :=
  ∀ ⦃X Y : LocallyRingedSpace.{u}⦄ (f : X ⟶ Y), (∀ x : X, (f.stalkMap x).hom.Flat) →
    ∀ (M N : Y.Modules) [M.IsFinitePresentation],
      ∃ c : (pullback f).obj (sheafHom M N) ≅ sheafHom ((pullback f).obj M) ((pullback f).obj N),
        ∀ α : M ⟶ N, c.hom.val.app (op ⊤)
          (pullbackGlobalSectionsMap f (sheafHom M N) (homOnTopEquiv.symm α)) =
            homOnTopEquiv.symm ((pullback f).map α)

/-- If `f^* ℋom(M, N) ≅ ℋom(f^* M, f^* N)` compatibly with global sections
(`SheafHomPullbackStatement`), then `f^*` is bijective on morphisms `M ⟶ N` as soon as
`Γ(Y, ℋom(M, N)) → Γ(X, f^* ℋom(M, N))` is (Serre, GAGA, no. 12, proof of théorème 2). -/
theorem bijective_pullback_map_of_sheafHomPullback (hS : SheafHomPullbackStatement.{u})
    (hf : ∀ x : X, (f.stalkMap x).hom.Flat) (M N : Y.Modules) [M.IsFinitePresentation]
    (h : Function.Bijective (pullbackGlobalSectionsMap f (sheafHom M N))) :
    Function.Bijective ((pullback f).map : (M ⟶ N) → _) := by
  obtain ⟨c, hc⟩ := hS f hf M N
  have hc' : Function.Bijective (c.hom.val.app (op ⊤)) :=
    ((SheafOfModules.forget _ ⋙ PresheafOfModules.evaluation _ (op ⊤)).mapIso
      c).toLinearEquiv.bijective
  have e : ((pullback f).map : (M ⟶ N) → _) = homOnTopEquiv ∘ (c.hom.val.app (op ⊤)) ∘
      (pullbackGlobalSectionsMap f (sheafHom M N)) ∘ homOnTopEquiv.symm := by
    funext α
    exact ((congrArg homOnTopEquiv (hc α)).trans (Equiv.apply_symm_apply _ _)).symm
  rw [e]
  exact homOnTopEquiv.bijective.comp (hc'.comp (h.comp homOnTopEquiv.symm.bijective))

/-! ### `ℋom` on a scheme -/

section Scheme

variable {Z : Scheme.{u}} (M N : Z.Modules)

/-- On a scheme, the sheaf `ℋom(M, N)` of the locally ringed space
(`LocallyRingedSpace.Modules.sheafHom`) is the one of the scheme (`Scheme.Modules.sheafHom`):
both have the compatible families of linear maps on sections as sections. -/
def sheafHomSchemeIso :
    sheafHom (X := Z.toLocallyRingedSpace) M N ≅ Scheme.Modules.sheafHom M N :=
  (SheafOfModules.fullyFaithfulForget Z.ringCatSheaf).preimageIso
    (PresheafOfModules.isoMk (fun V ↦
      { hom := ModuleCat.ofHom (X := (sheafHom (X := Z.toLocallyRingedSpace) M N).val.obj V)
          (Y := (Scheme.Modules.sheafHom M N).val.obj V)
          { toFun := fun (φ : HomOn (X := Z.toLocallyRingedSpace) M N V.unop) ↦
              (⟨φ.app, φ.naturality⟩ : Scheme.Modules.HomOn M N V.unop)
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        inv := ModuleCat.ofHom (X := (Scheme.Modules.sheafHom M N).val.obj V)
          (Y := (sheafHom (X := Z.toLocallyRingedSpace) M N).val.obj V)
          { toFun := fun (φ : Scheme.Modules.HomOn M N V.unop) ↦
              (⟨φ.app, φ.naturality⟩ : HomOn (X := Z.toLocallyRingedSpace) M N V.unop)
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        hom_inv_id := rfl
        inv_hom_id := rfl })
      (fun {_ _} _ ↦ rfl))

/-- On a locally noetherian scheme, `ℋom(M, N)` is coherent for coherent `M` and `N`
(`CohomologyAux.isCoherent_sheafHom`, through `sheafHomSchemeIso`). -/
theorem isCoherent_sheafHom [IsLocallyNoetherian Z] [M.IsCoherent] [N.IsCoherent] :
    Scheme.Modules.IsCoherent (X := Z) (sheafHom (X := Z.toLocallyRingedSpace) M N) :=
  have h := CohomologyAux.isCoherent_sheafHom M N
  have := h.isQuasicoherent
  have := h.isFiniteType
  { isQuasicoherent := Scheme.Modules.isQuasicoherent_of_iso (sheafHomSchemeIso M N).symm
    isFiniteType := Scheme.Modules.isFiniteType_of_iso (sheafHomSchemeIso M N).symm }

end Scheme

end AlgebraicGeometry.LocallyRingedSpace.Modules
