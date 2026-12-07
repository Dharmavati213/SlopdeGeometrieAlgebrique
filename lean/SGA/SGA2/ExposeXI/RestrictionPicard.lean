/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXI.FormalPicardComparison
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionFunctor.RestrictOpen

/-!
# SGA 2, Exposé XI, 2.1 and 2.2: `Pic(U)`, `Pic(X̂)` and `Pic(Y_n)`

Notation as in `SGA.SGA2.ExposeXI.FormalPicard`; `X` is noetherian.

* `completionPicardStatement`: XI.2.1 under `Leff(X, Y)`: every invertible module on `X̂` is the
  completion of an invertible module on an open `U ⊇ Y`. `Leff` gives a locally free module `G` on
  some open `V ⊇ Y` with completion the given one; its restriction to `Y` is invertible
  (`nonempty_pullback_iso_of_completion_iso`), so `G` is invertible on a smaller open.
* `injective_schemePullbackClass_thickeningToOpen`: XI.2.2, first part: if `Lef(X, Y)` and
  `H¹(Y, P_n) = 0` for `n ≥ p`, `Pic(U) → Pic(Y_n)` is injective for `n ≥ p`, by XI.1.1 on `U` and
  the injectivity of `Pic(U) → Pic(X̂)`.
* `restrictionPicardStatement`: XI.2.2.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace SGA.SGA2.ExposeXI

open Stacks.Coherent (CoherentAdicSystems idealPowerStageSucc idealPowerStageSucc_subschemeι)
open Stacks.FundamentalGroup (Neighborhood)
open Stacks.Picard (schemePullbackClass ofScheme)
open Stacks.PuncturedSpectrumPicard (classModule)
open Stacks.Algebraization (completionFunctor restrictCoherentModules completionRestrictOpenIso)

variable {X : Scheme.{u}} (Y : X.IdealSheafData)

/-! ### `Y_n` in an open neighbourhood of `Y` -/

@[reassoc (attr := simp)]
lemma thickeningToOpen_ι (n : ℕ) (U : X.Opens) (hU : (Y.support : Set X) ⊆ U) :
    thickeningToOpen Y n U hU ≫ U.ι = (Y ^ (n + 1)).subschemeι :=
  IsOpenImmersion.lift_fac _ _ _

instance isClosedImmersion_thickeningToOpen (n : ℕ) (U : X.Opens)
    (hU : (Y.support : Set X) ⊆ U) : IsClosedImmersion (thickeningToOpen Y n U hU) := by
  have : IsClosedImmersion (thickeningToOpen Y n U hU ≫ U.ι) := by
    rw [thickeningToOpen_ι]
    infer_instance
  exact IsClosedImmersion.of_comp _ U.ι

/-- The ideal of `Y_n` in an open `U ⊇ Y` is the `(n+1)`-st power of the ideal of `Y` in `U`. -/
theorem ker_thickeningToOpen (n : ℕ) (U : X.Opens) (hU : (Y.support : Set X) ⊆ U) :
    (thickeningToOpen Y n U hU).ker = Y.comap U.ι ^ (n + 1) := by
  have hsq : IsPullback (thickeningToOpen Y n U hU) (𝟙 _) U.ι (Y ^ (n + 1)).subschemeι :=
    IsPullback.of_vert_isIso_mono ⟨by simp⟩
  rw [Stacks.GenericFlatness.ker_eq_comap_of_isPullback_of_isOpenImmersion _ _ _ _ hsq,
    Scheme.IdealSheafData.ker_subschemeι, Stacks.IdealSheaf.comap_pow]

/-- `Y_n ⟶ U` as a composite of the inclusions into a smaller open. -/
lemma thickeningToOpen_homOfLE (n : ℕ) {U V : X.Opens} (hUV : U ≤ V)
    (hU : (Y.support : Set X) ⊆ U) :
    thickeningToOpen Y n U hU ≫ X.homOfLE hUV = thickeningToOpen Y n V (hU.trans hUV) := by
  rw [← cancel_mono V.ι, Category.assoc, Scheme.homOfLE_ι, thickeningToOpen_ι, thickeningToOpen_ι]

variable {Y}

/-- Let `G` be a coherent module on an open `V ⊇ Y` whose completion is the restriction of the adic
system `F`. Then the restriction of `G` to `Y_n` is the inverse image on `Y_n` of the `n`-th term of
`F`. -/
theorem nonempty_pullback_iso_of_completion_iso [IsLocallyNoetherian X] (V : X.Opens)
    (hV : (Y.support : Set X) ⊆ V) (F : CoherentAdicSystems Y)
    (G : AlgebraicGeometry.SheafOfModules.CoherentModules V.toScheme.ringCatSheaf)
    (e : ((completionFunctor V.toScheme (Y.comap V.ι)).obj G).obj ≅
      (F.obj ⋙ Scheme.Modules.restrictFunctor V.ι)) (n : ℕ) :
    Nonempty ((Scheme.Modules.pullback (thickeningToOpen Y n V hV)).obj G.obj ≅
      (Scheme.Modules.pullback (Y ^ (n + 1)).subschemeι).obj (F.obj.obj (op n))) := by
  have hπ := Stacks.Algebraization.isIso_pullback_map_cokernel_π_of_ker (Y.comap V.ι) (n + 1)
    G.obj (thickeningToOpen Y n V hV) (ker_thickeningToOpen Y n V hV)
  exact ⟨asIso ((Scheme.Modules.pullback (thickeningToOpen Y n V hV)).map
      (cokernel.π (C := V.toScheme.Modules)
        (Stacks.Algebraization.idealPowerMultiple (Y.comap V.ι) (n + 1) G.obj).ι)) ≪≫
    (Scheme.Modules.pullback (thickeningToOpen Y n V hV)).mapIso
      (eqToIso (Stacks.Algebraization.completionFunctor_obj V.toScheme (Y.comap V.ι) G n).symm ≪≫
        e.app (op n) ≪≫ (Scheme.Modules.restrictFunctorIsoPullback V.ι).app (F.obj.obj (op n))) ≪≫
    (Scheme.Modules.pullbackComp (thickeningToOpen Y n V hV) V.ι).app (F.obj.obj (op n)) ≪≫
    (Scheme.Modules.pullbackCongr (thickeningToOpen_ι Y n V hV)).app (F.obj.obj (op n))⟩

/-! ### XI.2.1 -/

/-- An invertible module on `X̂` is locally free. -/
theorem IsInvertibleAdic.isFiniteLocallyFreeAdic [IsLocallyNoetherian X]
    {F : CoherentAdicSystems Y} (hF : IsInvertibleAdic Y F) :
    Stacks.Algebraization.IsFiniteLocallyFreeAdic Y F := by
  intro n
  obtain ⟨M, hM, e⟩ := hF n
  exact ⟨M, (Scheme.Modules.isFiniteLocallyFree_iff _).mpr
    (isFiniteLocallyFree_of_isInvertibleModule M), e⟩

/-- A module representing an invertible module is isomorphic to it. -/
theorem nonempty_iso_classModule {Z : Scheme.{u}} (M : Z.Modules)
    [hM : Stacks.Ample.IsInvertibleModule Z M] :
    ∃ c : ofScheme Z, Nonempty (M ≅ classModule c) := by
  have hM' : Stacks.SheafOfModules.IsInvertible Z.presheaf Z.ringCatIsSheaf M :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ M).2 hM
  exact ⟨Z.picardClass M hM', (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).mp
    (Stacks.Picard.classOf_picardRepresentative _ _).symm⟩

/-- **SGA 2 XI.2.1, `Leff` part**: if `Leff(X, Y)`, every invertible module on `X̂` is the
completion of an invertible module on some open `U ⊇ Y` (`X` noetherian; SGA: locally noetherian).
With
`nonempty_iso_of_completion_iso_of_lef`, `lim_U Pic(U) → Pic(X̂)` is bijective. -/
theorem completionPicardStatement : CompletionPicardStatement.{u} := by
  intro X _ Y hL F hF
  obtain ⟨V, hV, G, hG, ⟨e⟩⟩ := hL.2 F hF.isFiniteLocallyFreeAdic
  -- `G` is invertible on an open `W` of `V` containing `Y`
  have := hF.isInvertibleModule_pullback 0
  obtain ⟨c, ⟨ec⟩⟩ := nonempty_iso_classModule
    ((Scheme.Modules.pullback (Y ^ (0 + 1)).subschemeι).obj (F.obj.obj (op 0)))
  obtain ⟨e₀⟩ := nonempty_pullback_iso_of_completion_iso V hV F G e 0
  obtain ⟨W, hW, hinv⟩ := Stacks.PuncturedSpectrumPicard.exists_opens_isInvertible_of_pullback_iso
    G.obj hG (thickeningToOpen Y 0 V hV) c (e₀ ≪≫ ec)
  -- the open `V'` of `X` and the restriction of `G`
  let V' : X.Opens := V.ι ''ᵁ W
  have hV'V : V' ≤ V := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  let r : V'.toScheme ⟶ V.toScheme := X.homOfLE hV'V
  have hrι : r ≫ V.ι = V'.ι := X.homOfLE_ι hV'V
  have hV' : (Y.support : Set X) ⊆ V' := by
    intro x hx
    obtain ⟨z, hz⟩ : x ∈ Set.range (Y ^ (0 + 1)).subschemeι := by
      rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_pow_succ]
      exact hx
    refine ⟨thickeningToOpen Y 0 V hV z, hW ⟨z, rfl⟩, ?_⟩
    change (thickeningToOpen Y 0 V hV ≫ V.ι) z = x
    rw [thickeningToOpen_ι, hz]
  let G' := restrictCoherentModules r G
  refine ⟨V', hV', G', ?_, ?_⟩
  · -- `G'` is the inverse image of `G|_W`
    let w : V'.toScheme ⟶ W.toScheme := (V.ι.isoImage W).inv
    have hw : w ≫ W.ι = r := Scheme.Opens.isoImage_ι_inv_ι _ _
    have hGW : Stacks.Ample.IsInvertibleModule W ((Scheme.Modules.pullback W.ι).obj G.obj) :=
      (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1 hinv
    have hGw : Stacks.Ample.IsInvertibleModule V' ((Scheme.Modules.pullback w).obj
      ((Scheme.Modules.pullback W.ι).obj G.obj)) := isInvertibleModule_pullback w _
    exact @isInvertibleModule_of_iso _ _ _ ((Scheme.Modules.pullbackComp w W.ι).app G.obj ≪≫
      (Scheme.Modules.pullbackCongr hw).app G.obj ≪≫
      ((Scheme.Modules.restrictFunctorIsoPullback r).app G.obj).symm) hGw
  · have hI : (Y.comap V.ι).comap r = Y.comap V'.ι := by
      rw [← hrι, Scheme.IdealSheafData.comap_comp]
    rw [← hI]
    exact ⟨(completionRestrictOpenIso r (Y.comap V.ι) G).symm ≪≫
      Functor.isoWhiskerRight e (Scheme.Modules.restrictFunctor r) ≪≫
      Functor.isoWhiskerLeft F.obj ((Scheme.Modules.restrictFunctorComp r V.ι).symm ≪≫
        Scheme.Modules.restrictFunctorCongr hrι)⟩

/-! ### XI.2.2 -/

section Injective

/-- The open `U ⊇ Y`, as a neighbourhood of `Y`. -/
noncomputable abbrev toNeighborhood (Y : X.IdealSheafData) (U : X.Opens)
    (hU : (Y.support : Set X) ⊆ U) : Neighborhood X Y :=
  OrderDual.toDual ⟨U, ⟨Stacks.Algebraization.liftToOpen _ U (by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact hU), Stacks.Algebraization.liftToOpen_ι _ _ _⟩⟩

/-- The ideal of `Y` in an open `U ⊇ Y` is the restriction of its ideal in `X`. -/
theorem ker_toSchemeHom (U : X.Opens) (hU : (Y.support : Set X) ⊆ U) :
    (Neighborhood.toSchemeHom X Y (toNeighborhood Y U hU)).ker = Y.comap U.ι := by
  let t : Y.subscheme ⟶ U.toScheme := Neighborhood.toSchemeHom X Y (toNeighborhood Y U hU)
  have hfac : t ≫ U.ι = Y.subschemeι := Neighborhood.toSchemeHom_fac X Y (toNeighborhood Y U hU)
  have hsq : IsPullback t (𝟙 _) U.ι Y.subschemeι :=
    IsPullback.of_vert_isIso_mono ⟨by rw [hfac, Category.id_comp]⟩
  change t.ker = _
  rw [Stacks.GenericFlatness.ker_eq_comap_of_isPullback_of_isOpenImmersion _ _ _ _ hsq,
    Scheme.IdealSheafData.ker_subschemeι]

/-- The identification of `Y_n` with the `n`-th infinitesimal neighbourhood of `Y` in an open
`U ⊇ Y`. -/
noncomputable def thickeningToThickening (n : ℕ) (U : X.Opens) (hU : (Y.support : Set X) ⊆ U) :
    (Y ^ (n + 1)).subscheme ⟶ (Y.comap U.ι ^ (n + 1)).subscheme :=
  IsClosedImmersion.lift (Y.comap U.ι ^ (n + 1)).subschemeι (thickeningToOpen Y n U hU)
    (by rw [Scheme.IdealSheafData.ker_subschemeι, ker_thickeningToOpen])

@[reassoc (attr := simp)]
lemma thickeningToThickening_subschemeι (n : ℕ) (U : X.Opens) (hU : (Y.support : Set X) ⊆ U) :
    thickeningToThickening n U hU ≫ (Y.comap U.ι ^ (n + 1)).subschemeι =
      thickeningToOpen Y n U hU :=
  IsClosedImmersion.lift_fac _ _ _

instance isIso_thickeningToThickening (n : ℕ) (U : X.Opens) (hU : (Y.support : Set X) ⊆ U) :
    IsIso (thickeningToThickening n U hU) :=
  IsClosedImmersion.isIso_of_ker_eq (thickeningToOpen Y n U hU)
    (Y.comap U.ι ^ (n + 1)).subschemeι (thickeningToThickening n U hU)
    (thickeningToThickening_subschemeι n U hU)
    (by rw [Scheme.IdealSheafData.ker_subschemeι, ker_thickeningToOpen])

lemma idealPowerStageSucc_comp_thickeningToThickening (n : ℕ) (U : X.Opens)
    (hU : (Y.support : Set X) ⊆ U) :
    idealPowerStageSucc Y n ≫ thickeningToThickening (n + 1) U hU =
      thickeningToThickening n U hU ≫ idealPowerStageSucc (Y.comap U.ι) n := by
  rw [← cancel_mono (Y.comap U.ι ^ (n + 1 + 1)).subschemeι, Category.assoc, Category.assoc,
    thickeningToThickening_subschemeι, idealPowerStageSucc_subschemeι,
    thickeningToThickening_subschemeι, ← cancel_mono U.ι, Category.assoc, thickeningToOpen_ι,
    thickeningToOpen_ι, idealPowerStageSucc_subschemeι]

/-- If isomorphisms of invertible modules lift from `Y_m` to `Y_{m+1}`, they also do for the
infinitesimal neighbourhoods of `Y` in an open `U ⊇ Y`, which are the same schemes. -/
theorem LiftsIso.comap (m : ℕ) (U : X.Opens) (hU : (Y.support : Set X) ⊆ U)
    (h : LiftsIso (idealPowerStageSucc Y m)) : LiftsIso (idealPowerStageSucc (Y.comap U.ι) m) :=
  h.of_iso (thickeningToThickening m U hU) (thickeningToThickening (m + 1) U hU)
    (idealPowerStageSucc_comp_thickeningToThickening m U hU)

/-- The `n`-th term of the completion of a coherent module `L` along a closed subscheme `J` of `W`
is the direct image of the inverse image of `L` on the `n`-th infinitesimal neighbourhood. -/
noncomputable def completionObjIso {W : Scheme.{u}} [IsLocallyNoetherian W] (J : W.IdealSheafData)
    (L : AlgebraicGeometry.SheafOfModules.CoherentModules W.ringCatSheaf) (n : ℕ) {Z : Scheme.{u}}
    (v : Z ⟶ W) [IsClosedImmersion v] (hv : v.ker = J ^ (n + 1)) :
    ((completionFunctor W J).obj L).obj.obj (op n) ≅
      (Scheme.Modules.pushforward v).obj ((Scheme.Modules.pullback v).obj L.obj) :=
  have : L.obj.IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent L.obj).1
  eqToIso (Stacks.Algebraization.completionFunctor_obj W J L n) ≪≫
    Stacks.Algebraization.idealQuotientPushforwardIso J (n + 1) L.obj v hv

/-- The completion of an invertible module is invertible. -/
theorem isInvertibleAdic_completion {W : Scheme.{u}} [IsLocallyNoetherian W]
    (J : W.IdealSheafData)
    (L : AlgebraicGeometry.SheafOfModules.CoherentModules W.ringCatSheaf)
    [Stacks.Ample.IsInvertibleModule W L.obj] :
    IsInvertibleAdic J ((completionFunctor W J).obj L) := fun n ↦
  ⟨(Scheme.Modules.pullback (J ^ (n + 1)).subschemeι).obj L.obj, isInvertibleModule_pullback _ _,
    ⟨(completionObjIso J L n (J ^ (n + 1)).subschemeι
      (Scheme.IdealSheafData.ker_subschemeι _)).symm⟩⟩

variable [IsNoetherian X]

/-- XI.2.2, first part, on modules: suppose `Lef(X, Y)` and that isomorphisms of invertible modules
lift from `Y_m` to `Y_{m+1}` for `m ≥ n`. Two invertible modules on an open `U ⊇ Y` with isomorphic
restrictions to `Y_n` are isomorphic. -/
theorem nonempty_iso_of_lef (hL : SGA.SGA2.ExposeX.Lef X Y) (n : ℕ)
    (hn : ∀ m ≥ n, LiftsIso (idealPowerStageSucc Y m)) (U : X.Opens)
    (hU : (Y.support : Set X) ⊆ U)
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
      Nonempty ((completionFunctor U.toScheme J).obj L ≅
        (completionFunctor U.toScheme J).obj M) := by
    rintro J rfl
    exact ⟨E⟩
  obtain ⟨E'⟩ := key _ (ker_toSchemeHom U hU)
  exact @nonempty_iso_of_completion_iso_of_lef X Y ‹_› hL (toNeighborhood Y U hU) L M hLi hMi E'

/-- **SGA 2 XI.2.2, first part**: if `Lef(X, Y)` and `H¹(Y, P_m) = 0` for `m ≥ n`, then
`Pic(U) → Pic(Y_n)` is injective for every open `U ⊇ Y`. -/
theorem injective_schemePullbackClass_thickeningToOpen (hL : SGA.SGA2.ExposeX.Lef X Y) (n : ℕ)
    (hn : ∀ m ≥ n, LayerCohomologyVanishes Y m 1) (U : X.Opens) (hU : (Y.support : Set X) ⊆ U) :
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
  obtain ⟨e⟩ := nonempty_iso_of_lef hL n
    (fun m hm ↦ liftsIso_of_layerCohomologyVanishes m (hn m hm)) U hU L M (ec ≪≫ ed.symm)
  have e' : classModule c ≅ classModule d :=
    { hom := e.hom.hom
      inv := e.inv.hom
      hom_inv_id := congrArg (fun f : L ⟶ L ↦ f.hom) e.hom_inv_id
      inv_hom_id := congrArg (fun f : M ⟶ M ↦ f.hom) e.inv_hom_id }
  rw [← Stacks.Picard.classOf_picardRepresentative _ c,
    ← Stacks.Picard.classOf_picardRepresentative _ d]
  exact (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).mpr ⟨e'⟩

end Injective

/-- **SGA 2 XI.2.2**: let `X` be noetherian and `p ∈ ℕ`. If `Lef(X, Y)` and `H¹(Y, P_n) = 0` for
`n ≥ p`, then `Pic(U) → Pic(Y_n)` is injective for every open `U ⊇ Y` and `n ≥ p`. If `Leff(X, Y)`
and `H¹(Y, P_n) = H²(Y, P_n) = 0` for `n ≥ p`, every class of `Pic(Y_n)`, `n ≥ p`, comes from
`Pic(U)` for some open `U ⊇ Y`; so `lim_U Pic(U) → Pic(Y_n)` is bijective. As stated in SGA, except
that `X` is noetherian (SGA: locally noetherian). -/
theorem restrictionPicardStatement : RestrictionPicardStatement.{u} := by
  intro X _ Y p
  refine ⟨fun hL h n hn U hU ↦ injective_schemePullbackClass_thickeningToOpen hL n
    (fun m hm ↦ h m (hn.trans hm)) U hU, fun hL h n hn c ↦ ?_⟩
  have := isInvertibleModule_classModule c
  obtain ⟨F, hF, ⟨eF⟩⟩ := exists_isInvertibleAdic n (fun m hm ↦ (h m (hn.trans hm)).2)
    (classModule c)
  obtain ⟨V, hV, G, hG, ⟨e⟩⟩ := completionPicardStatement X Y hL F hF
  obtain ⟨eG⟩ := nonempty_pullback_iso_of_completion_iso V hV F G e n
  have hG' : Stacks.SheafOfModules.IsInvertible V.toScheme.presheaf V.toScheme.ringCatIsSheaf
      G.obj := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ G.obj).2 hG
  refine ⟨V, hV, V.toScheme.picardClass G.obj hG', ?_⟩
  refine (Stacks.Picard.pullbackClass_classOf
    (thickeningToOpen Y n V hV).toLRSHom.toShHom G.obj hG').trans ?_
  rw [← Stacks.Picard.classOf_picardRepresentative _ c]
  exact (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).mpr ⟨eG ≪≫
    (Scheme.Modules.pullback (Y ^ (n + 1)).subschemeι).mapIso eF.symm ≪≫
    closedImmersionCounitIso (Y ^ (n + 1)).subschemeι (classModule c)⟩

end SGA.SGA2.ExposeXI
