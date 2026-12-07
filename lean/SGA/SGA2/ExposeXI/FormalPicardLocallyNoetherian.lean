/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXI.RestrictionPicard
import SGA.SGA2.ExposeX.LefLocallyNoetherian

/-!
# SGA 2, Exposé XI, 2.1 (the part with `Lef`) on a locally noetherian scheme

`bijective_completion_map_of_lef` and `nonempty_iso_of_completion_iso_of_lef` prove the first assertions of XI.2.1 for a
noetherian `X`. SGA asks only that `X` be locally noetherian. They follow from X.2.3 (i) for `L_U`, which holds in this generality
(`SGA.SGA2.ExposeX.Lef.fullyFaithful_completion_of_isLocallyNoetherian`).

The first part of XI.2.2 (injectivity of `Pic(U) → Pic(Y_n)`) follows in the same way
(`injective_schemePullbackClass_thickeningToOpen_of_isLocallyNoetherian`). The parts with `Leff` (XI.2.1, XI.2.2), and XI.3.12,
3.18, still assume `X` noetherian, because `Leff` is used through [Stacks, Tag 0EK1].
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace SGA.SGA2.ExposeXI

open Stacks.FundamentalGroup (Neighborhood)

/-- A functor that is bijective on maps `L ⟶ M` and `M ⟶ L` and injective on endomorphisms of `L` and `M` reflects isomorphisms
between `L` and `M`. -/
theorem nonempty_iso_of_bijective_map_of_injective {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {L M : C}
    (hLM : Function.Bijective (fun f : L ⟶ M ↦ F.map f)) (hML : Function.Bijective (fun f : M ⟶ L ↦ F.map f))
    (hLL : Function.Injective (fun f : L ⟶ L ↦ F.map f)) (hMM : Function.Injective (fun f : M ⟶ M ↦ F.map f))
    (e : F.obj L ≅ F.obj M) : Nonempty (L ≅ M) := by
  obtain ⟨f, hf⟩ := hLM.2 e.hom
  obtain ⟨g, hg⟩ := hML.2 e.inv
  simp only at hf hg
  refine ⟨⟨f, g, hLL ?_, hMM ?_⟩⟩
  · simp only [F.map_comp, F.map_id, hf, hg, e.hom_inv_id]
  · simp only [F.map_comp, F.map_id, hf, hg, e.inv_hom_id]

variable {X : Scheme.{u}} [IsLocallyNoetherian X] {Y : X.IdealSheafData}

/-- **XI.2.1, first assertion**, for `X` locally noetherian: if `Lef(X, Y)`, then for every open `U ⊇ Y` the completion functor
`𝐏(U) → 𝐏(X̂)` is fully faithful. The invertible modules are taken among the coherent ones (on a locally noetherian scheme all
are).

Compared with SGA: none (`bijective_completion_map_of_lef` is the case of a noetherian `X`). -/
theorem bijective_completion_map_of_lef_of_isLocallyNoetherian (h : SGA.SGA2.ExposeX.Lef X Y) (U : Neighborhood X Y)
    (L M : AlgebraicGeometry.SheafOfModules.CoherentModules (Neighborhood.open X Y U).toScheme.ringCatSheaf)
    [Stacks.Ample.IsInvertibleModule _ L.obj] [Stacks.Ample.IsInvertibleModule _ M.obj] :
    Function.Bijective (fun f : L ⟶ M ↦ (Stacks.Algebraization.completionFunctor
      (Neighborhood.open X Y U).toScheme (Neighborhood.toSchemeHom X Y U).ker).map f) :=
  h.fullyFaithful_completion_of_isLocallyNoetherian U L M (isFiniteLocallyFree_of_isInvertibleModule L.obj)
    (isFiniteLocallyFree_of_isInvertibleModule M.obj)

/-- **XI.2.1, second assertion**, for `X` locally noetherian: if `Lef(X, Y)`, then `Pic(U) → Pic(X̂)` is injective for every open
`U ⊇ Y`: two invertible modules on `U` with isomorphic completions are isomorphic.

Compared with SGA: none (`nonempty_iso_of_completion_iso_of_lef` is the case of a noetherian `X`). -/
theorem nonempty_iso_of_completion_iso_of_lef_of_isLocallyNoetherian (h : SGA.SGA2.ExposeX.Lef X Y)
    (U : Neighborhood X Y)
    (L M : AlgebraicGeometry.SheafOfModules.CoherentModules (Neighborhood.open X Y U).toScheme.ringCatSheaf)
    [Stacks.Ample.IsInvertibleModule _ L.obj] [Stacks.Ample.IsInvertibleModule _ M.obj]
    (e : (Stacks.Algebraization.completionFunctor (Neighborhood.open X Y U).toScheme
      (Neighborhood.toSchemeHom X Y U).ker).obj L ≅ (Stacks.Algebraization.completionFunctor
        (Neighborhood.open X Y U).toScheme (Neighborhood.toSchemeHom X Y U).ker).obj M) :
    Nonempty (L ≅ M) :=
  nonempty_iso_of_bijective_map_of_injective _ (bijective_completion_map_of_lef_of_isLocallyNoetherian h U L M)
    (bijective_completion_map_of_lef_of_isLocallyNoetherian h U M L)
    (bijective_completion_map_of_lef_of_isLocallyNoetherian h U L L).1
    (bijective_completion_map_of_lef_of_isLocallyNoetherian h U M M).1 e

/-! ### XI.2.2, first part -/

open Stacks.Coherent (idealPowerStageSucc)
open Stacks.Picard (schemePullbackClass)
open Stacks.PuncturedSpectrumPicard (classModule)
open Stacks.Algebraization (completionFunctor)

/-- XI.2.2, first part, on modules, for `X` locally noetherian: suppose `Lef(X, Y)` and that isomorphisms of invertible modules
lift from `Y_m` to `Y_{m+1}` for `m ≥ n`. Two invertible modules on an open `U ⊇ Y` with isomorphic restrictions to `Y_n` are
isomorphic. (`nonempty_iso_of_lef` is the case of a noetherian `X`.) -/
theorem nonempty_iso_of_lef_of_isLocallyNoetherian (hL : SGA.SGA2.ExposeX.Lef X Y) (n : ℕ)
    (hn : ∀ m ≥ n, LiftsIso (idealPowerStageSucc Y m)) (U : X.Opens) (hU : (Y.support : Set X) ⊆ U)
    (L M : AlgebraicGeometry.SheafOfModules.CoherentModules U.toScheme.ringCatSheaf)
    [hLi : Stacks.Ample.IsInvertibleModule U L.obj] [hMi : Stacks.Ample.IsInvertibleModule U M.obj]
    (e : (Scheme.Modules.pullback (thickeningToOpen Y n U hU)).obj L.obj ≅
      (Scheme.Modules.pullback (thickeningToOpen Y n U hU)).obj M.obj) :
    Nonempty (L ≅ M) := by
  obtain ⟨E⟩ := nonempty_iso_of_iso (Y := Y.comap U.ι) n (fun m hm ↦ (hn m hm).comap m U hU)
    (isInvertibleAdic_completion (Y.comap U.ι) L) (isInvertibleAdic_completion (Y.comap U.ι) M)
    (completionObjIso (Y.comap U.ι) L n _ (ker_thickeningToOpen Y n U hU) ≪≫
      (Scheme.Modules.pushforward _).mapIso e ≪≫
      (completionObjIso (Y.comap U.ι) M n _ (ker_thickeningToOpen Y n U hU)).symm)
  have key : ∀ J : U.toScheme.IdealSheafData, J = Y.comap U.ι →
      Nonempty ((completionFunctor U.toScheme J).obj L ≅ (completionFunctor U.toScheme J).obj M) := by
    rintro J rfl
    exact ⟨E⟩
  obtain ⟨E'⟩ := key _ (ker_toSchemeHom U hU)
  exact @nonempty_iso_of_completion_iso_of_lef_of_isLocallyNoetherian X ‹_› Y hL (toNeighborhood Y U hU) L M hLi hMi E'

/-- **XI.2.2, first part**, for `X` locally noetherian: if `Lef(X, Y)` and `H¹(Y, P_m) = 0` for `m ≥ n`, then `Pic(U) → Pic(Y_n)`
is injective for every open `U ⊇ Y`.

Compared with SGA: SGA also says that `Pic(X) → Pic(U)` is injective. That follows from the case `U = X`, because the pullbacks
compose; it is not written here. `injective_schemePullbackClass_thickeningToOpen` is the case of a noetherian `X`. -/
theorem injective_schemePullbackClass_thickeningToOpen_of_isLocallyNoetherian (hL : SGA.SGA2.ExposeX.Lef X Y)
    (n : ℕ) (hn : ∀ m ≥ n, LayerCohomologyVanishes Y m 1) (U : X.Opens) (hU : (Y.support : Set X) ⊆ U) :
    Function.Injective (schemePullbackClass (thickeningToOpen Y n U hU)) := by
  intro c d hcd
  let L : AlgebraicGeometry.SheafOfModules.CoherentModules U.toScheme.ringCatSheaf :=
    ⟨classModule c, Stacks.PuncturedSpectrumPicard.isCoherent_classModule c⟩
  let M : AlgebraicGeometry.SheafOfModules.CoherentModules U.toScheme.ringCatSheaf :=
    ⟨classModule d, Stacks.PuncturedSpectrumPicard.isCoherent_classModule d⟩
  have : Stacks.Ample.IsInvertibleModule U L.obj := isInvertibleModule_classModule c
  have : Stacks.Ample.IsInvertibleModule U M.obj := isInvertibleModule_classModule d
  obtain ⟨ec⟩ := Stacks.PuncturedSpectrumPicard.nonempty_iso_classModule_of_schemePullbackClass_eq
    (thickeningToOpen Y n U hU) (c := c) rfl
  obtain ⟨ed⟩ := Stacks.PuncturedSpectrumPicard.nonempty_iso_classModule_of_schemePullbackClass_eq
    (thickeningToOpen Y n U hU) (c := d) hcd.symm
  obtain ⟨e⟩ := nonempty_iso_of_lef_of_isLocallyNoetherian hL n
    (fun m hm ↦ liftsIso_of_layerCohomologyVanishes m (hn m hm)) U hU L M (ec ≪≫ ed.symm)
  have e' : classModule c ≅ classModule d :=
    { hom := e.hom.hom
      inv := e.inv.hom
      hom_inv_id := congrArg (fun f : L ⟶ L ↦ f.hom) e.hom_inv_id
      inv_hom_id := congrArg (fun f : M ⟶ M ↦ f.hom) e.inv_hom_id }
  rw [← Stacks.Picard.classOf_picardRepresentative _ c, ← Stacks.Picard.classOf_picardRepresentative _ d]
  exact (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).mpr ⟨e'⟩

end SGA.SGA2.ExposeXI
