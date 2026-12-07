/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeVbis.UniversalDescent
import SGA.Foundations.Cohomology.CechAcyclic

/-!
# SGA 4 Vbis 3.3.3: hypercoverings for the topology of descent are of descent

Let `C` be a small category with fibre products, with a system of coefficients in bounded below
complexes. A hypercovering of `S` for the topology of cohomological `1`-descent, by objects of `C`, is
of universal cohomological `1`-descent.

SGA climbs the coskeleta. Here the proof uses sheaves on `C/S`: a coefficient `K` satisfies descent for
the Čech nerves of the coverings, so it computes the derived sections of its associated sheaf
(`exists_quasiIso_injective`), and these satisfy descent for each hypercovering (Stacks 01GE).
-/

universe u

open CategoryTheory Limits Opposite CategoryTheory.CohomologicalDescent

namespace SGA.SGA4.ExposeVbis

/-- A presheaf of complexes, as a complex of presheaves. -/
def complexOfPresheaf {D : Type u} [Category.{u} D]
    (K : Dᵒᵖ ⥤ CochainComplex AddCommGrpCat.{u} ℤ) : CochainComplex (AbPresheaf D) ℤ where
  X n := K ⋙ HomologicalComplex.eval _ _ n
  d i j := { app := fun X => (K.obj X).d i j
             naturality := fun _ _ f => ((K.map f).comm i j) }
  shape i j h := by
    ext X : 2
    exact (K.obj X).shape i j h
  d_comp_d' i j k _ _ := by
    ext X : 2
    exact (K.obj X).d_comp_d i j k

/-- `complexOfPresheaf K`, read as a presheaf of complexes, is `K`. -/
def complexOfPresheafIso {D : Type u} [Category.{u} D]
    (K : Dᵒᵖ ⥤ CochainComplex AddCommGrpCat.{u} ℤ) : (complexOfPresheaf K).asFunctor ≅ K :=
  Iso.refl _

variable {C : Type u} [Category.{u} C]

/-- The coefficients are bounded below. -/
def Coefficients.IsBoundedBelow (G : Coefficients.{u} C) : Prop :=
  ∀ ⦃S : C⦄ (K : (Over S)ᵒᵖ ⥤ CochainComplex AddCommGrpCat.{u} ℤ), G.prop S K →
    ∃ N : ℤ, ∀ X, (K.obj X).IsStrictlyGE N

variable [HasPullbacks C] {G : Coefficients.{u} C}

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The base change formula for `C/X → C/S` and `T → S`. -/
noncomputable def mapPullbackIso {S T : C} (X : Over S) (t : T ⟶ S) :
    Over.pullback (pullback.fst X.hom t) ⋙ Over.map (pullback.snd X.hom t) ≅
      Over.map X.hom ⋙ Over.pullback t :=
  NatIso.ofComponents (fun g => Over.isoMk (pullbackRightPullbackFstIso X.hom t g.hom)
    (pullbackRightPullbackFstIso_hom_snd X.hom t g.hom)) (fun {g g'} φ => by
      ext
      apply pullback.hom_ext <;> simp)

instance preservesWidePullbacks_map {S T : C} (f : T ⟶ S) (n : ℕ) :
    PreservesLimitsOfShape (WidePullbackShape (Fin n)) (Over.map f) := by
  have : PreservesLimitsOfShape (WidePullbackShape (Fin n)) (Over.map f ⋙ Over.forget S) :=
    inferInstanceAs (PreservesLimitsOfShape (WidePullbackShape (Fin n)) (Over.forget T))
  have : ReflectsLimitsOfShape (WidePullbackShape (Fin n)) (Over.forget S) := inferInstance
  exact preservesLimitsOfShape_of_reflects_of_preserves (Over.map f) (Over.forget S)

/-- The Čech nerve of a morphism `f : Y → X` that covers for `J`, as an augmented simplicial object of
`C/S`, is acyclic for `J`. -/
theorem isAcyclicAug_mapAug_cech (J : GrothendieckTopology C) {S : C} (X : Over S) {Y : C}
    {f : Y ⟶ X.left} (hf : Sieve.generate (Presieve.singleton f) ∈ J X.left) :
    IsAcyclicAug (J.over S)
      (mapAug (terminalAug Over.mkIdTerminal (cech f)) (Over.map X.hom)) := by
  let g : Arrow (Over X.left) := Arrow.mk (terminal.from (Over.mk f))
  have hg : ∀ n : ℕ, HasWidePullback (Arrow.mk ((Over.map X.hom).map g.hom)).right
      (fun _ : Fin (n + 1) => (Arrow.mk ((Over.map X.hom).map g.hom)).left)
      fun _ => (Arrow.mk ((Over.map X.hom).map g.hom)).hom := fun n => inferInstance
  have e₁ : terminalAug Over.mkIdTerminal (cech f) ≅ g.augmentedCechNerve :=
    isoOfTerminal Over.mkIdTerminal terminalIsTerminal (CechNerveTerminalFrom.iso _).symm
  have e₂ : mapAug g.augmentedCechNerve (Over.map X.hom) ≅
      (Arrow.mk ((Over.map X.hom).map g.hom)).augmentedCechNerve :=
    Comma.isoMk (cechNerveCompIso (Over.map X.hom) g) (Iso.refl _) (by
      refine NatTrans.ext (funext fun n => ?_)
      refine (widePullbackComparison_base (Over.map X.hom) g n.unop.len).trans ?_
      exact ((Category.comp_id _).trans (Category.comp_id _)).symm)
  have h := isAcyclicAug_augmentedCechNerve (J := J.over S)
    (Arrow.mk ((Over.map X.hom).map g.hom)) ?_
  · intro F hF i
    exact (h F hF i).of_iso (augIso _ (((SimplicialObject.Augmented.whiskering _ _).obj
      (Over.map X.hom)).mapIso e₁ ≪≫ e₂)).symm
  · rw [GrothendieckTopology.mem_over_iff]
    have hw : (terminal.from (Over.mk f)).left ≫ (⊤_ Over X.left).hom = f :=
      Over.w (terminal.from (Over.mk f))
    refine J.superset_covering ?_ (J.pullback_stable (⊤_ Over X.left).hom hf)
    rintro Z k ⟨W, l, _, ⟨⟩, hl⟩
    refine (Sieve.overEquiv_iff _ _).2 ?_
    have hm : Mono (⊤_ Over X.left).hom := by
      let e := (Over.mkIdTerminal (X := X.left)).uniqueUpToIso terminalIsTerminal
      have he : e.inv.left = (⊤_ Over X.left).hom :=
        (Category.comp_id _).symm.trans (Over.w e.inv)
      have : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget _).map e.inv))
      rw [← he]
      infer_instance
    have hk : l ≫ (terminal.from (Over.mk f)).left = k := by
      rw [← cancel_mono (⊤_ Over X.left).hom, Category.assoc, hw, hl]
    refine ⟨_, Over.homMk (V := (Over.map X.hom).obj (Over.mk f)) l ?_, _,
      Presieve.singleton_self _, ?_⟩
    · refine (Category.assoc _ _ _).symm.trans ?_
      refine Eq.trans ?_ (Category.assoc _ _ _)
      exact congrArg (fun t => t ≫ X.hom) hl
    · ext
      exact hk

/-- **Vbis.3.3.3.** Let `C` be a small category with fibre products, with bounded below coefficients
`G`. A hypercovering `Z` of `S` by objects of `C`, for the topology of cohomological `1`-descent, is of
universal cohomological `1`-descent. The differences from SGA: presheaves of complexes of abelian
groups as coefficients (see `Coefficients`), `C` small, and the coskeleta are formed in presheaves on
`C/S`, as in V.7.3.1. No flatness is needed. -/
theorem isUniversalDescent_of_hypercover (hG : G.IsBoundedBelow) {S : C}
    {Z : SimplicialObject (Over S)} (hZ : IsHypercover ((descentTopology G).over S)
      (terminalAug Over.mkIdTerminal Z)) : IsUniversalDescent G Z := by
  intro T t K hK
  rw [← hasDescent_pullback_iff]
  let L := (Over.pullback t).op ⋙ K
  obtain ⟨N, hN⟩ := hG K hK
  have : (complexOfPresheaf L).IsStrictlyGE N := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    rw [Functor.isZero_iff]
    exact fun X => by
      have := hN (op ((Over.pullback t).obj X.unop))
      exact (K.obj (op ((Over.pullback t).obj X.unop))).isZero_of_isStrictlyGE N i hi
  refine hasDescent_of_isAcyclicAug (J := (descentTopology G).over S) (complexOfPresheaf L) N ?_
    hZ.isAcyclicAug
  intro X R hR
  rw [GrothendieckTopology.mem_over_iff] at hR
  obtain ⟨Y, f, hf, hfR⟩ := hR
  rw [Sieve.overEquiv_iff] at hfR
  refine ⟨mapAug (terminalAug Over.mkIdTerminal (cech f)) (Over.map X.hom),
    Over.isoMk (Iso.refl _) ?_, ?_, isAcyclicAug_mapAug_cech _ X
      (generate_singleton_mem_descentTopology_iff.2 hf), ?_⟩
  · exact (Category.id_comp _).trans (Category.id_comp _).symm
  · let p : (cech f).obj (op (SimplexCategory.mk 0)) ⟶ Over.mk f :=
      Pi.π (fun _ : Fin 1 => Over.mk f) 0
    have hp : p.left ≫ f = ((cech f).obj (op (SimplexCategory.mk 0))).hom := Over.w p
    have h := R.downward_closed hfR (Over.homMk (U := (Over.map X.hom).obj
      ((cech f).obj (op (SimplexCategory.mk 0)))) p.left
        ((Category.assoc _ _ _).symm.trans (congrArg (fun t => t ≫ X.hom) hp)))
    refine Eq.mpr (congrArg (@Sieve.arrows _ _ _ R _) ?_) h
    ext
    refine Eq.trans ?_ hp.symm
    refine (Category.comp_id _).trans ((Category.comp_id _).trans ?_)
    exact (Category.comp_id _).symm.trans
      (Over.w (Over.mkIdTerminal.from ((cech f).obj (op (SimplexCategory.mk 0)))))
  · refine (hasDescent_comp_iff (L := L) (Over.map X.hom) _).1 ?_
    refine (hasDescent_iff_of_presheafIso
      (Functor.isoWhiskerRight (NatIso.op (mapPullbackIso X t)) K)).2 ?_
    exact (hasDescent_pullback_iff (pullback.fst X.hom t)
      ((Over.map (pullback.snd X.hom t)).op ⋙ K) (cech f)).2
        (hf (pullback.fst X.hom t) _ (G.restrict (pullback.snd X.hom t) hK))

/-! ### Sheaf cohomology -/

/-- The coefficients given by a topology `J`: the bounded below presheaves of complexes on `C/S` that
satisfy descent for the Čech nerve of each `J`-covering `f : Y → X` of an object `X` of `C/S`. By
`exists_quasiIso_injective` these are the presheaves of complexes that compute derived sections of a
bounded below complex of sheaves for `J`. -/
def siteCoefficients (J : GrothendieckTopology C) : Coefficients.{u} C where
  prop S K := (∃ N : ℤ, ∀ X, (K.obj X).IsStrictlyGE N) ∧
    ∀ (X : Over S) ⦃Y : C⦄ (f : Y ⟶ X.left),
      Sieve.generate (Presieve.singleton f) ∈ J X.left →
        HasDescent K (mapAug (terminalAug Over.mkIdTerminal (cech f)) (Over.map X.hom))
  restrict {T S} t K hK := by
    obtain ⟨⟨N, hN⟩, h⟩ := hK
    refine ⟨⟨N, fun X => hN _⟩, fun X Y f hf => ?_⟩
    refine (hasDescent_comp_iff (Over.map t) _).2 ?_
    have hd := h ((Over.map t).obj X) f hf
    refine (hasDescent_iff_of_iso ?_).2 hd
    exact Comma.isoMk (Functor.isoWhiskerLeft (cech f) (Over.mapComp X.hom t).symm)
      ((Over.mapComp X.hom t).symm.app _) (by
        refine NatTrans.ext (funext fun n => ?_)
        let a := (terminalAug Over.mkIdTerminal (cech f)).hom.app n
        have e := (Over.mapComp X.hom t).inv.naturality a
        refine Eq.trans (congrArg (fun k => (Over.mapComp X.hom t).inv.app _ ≫ k)
          (Category.comp_id ((Over.map (X.hom ≫ t)).map a))) (e.symm.trans ?_)
        refine congrArg (fun k => k ≫ (Over.mapComp X.hom t).inv.app _) ?_
        exact ((Category.comp_id _).trans (congrArg (Over.map t).map (Category.comp_id _))).symm)

theorem isBoundedBelow_siteCoefficients (J : GrothendieckTopology C) :
    (siteCoefficients J).IsBoundedBelow := fun _ _ hK => hK.1

/-- The sections of a bounded below complex of injective sheaves on `C/S` are coefficients for `J`. -/
theorem siteCoefficients_prop_of_injective (J : GrothendieckTopology C) {S : C}
    (I : CochainComplex (Sheaf (J.over S) AddCommGrpCat.{u}) ℤ) (hI : ∀ n, Injective (I.X n)) (N : ℤ)
    (hN : ∀ n < N, IsZero (I.X n)) :
    (siteCoefficients J).prop S (((sheafToPresheaf (J.over S) AddCommGrpCat.{u}).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj I).asFunctor := by
  refine ⟨⟨N, fun X => ?_⟩, fun X Y f hf =>
    (isAcyclicAug_mapAug_cech J X hf).hasDescent I hI N hN⟩
  rw [CochainComplex.isStrictlyGE_iff]
  exact fun i hi => ((evaluation _ AddCommGrpCat.{u}).obj X).map_isZero
    ((sheafToPresheaf (J.over S) AddCommGrpCat.{u}).map_isZero (hN i hi))

/-- Vbis.4.1.8, 4.1.9, 4.3.5, for any site: a morphism that covers for the topology `J` is of universal
cohomological `1`-descent for the cohomology of sheaves for `J`. For spaces with the topology given by
open coverings, the surjective local homeomorphisms are covering; for schemes with the étale topology,
the surjective étale maps are. -/
theorem universalDescent_siteCoefficients (J : GrothendieckTopology C) {X S : C} (f : X ⟶ S)
    (hf : Sieve.generate (Presieve.singleton f) ∈ J S) :
    universalDescent (siteCoefficients J) f := by
  rw [universalDescent_iff]
  intro T t K hK
  have hc : Sieve.generate (Presieve.singleton (pullback.snd f t)) ∈ J T := by
    refine J.superset_covering ?_ (J.pullback_stable t hf)
    rintro Z k ⟨W, l, _, ⟨⟩, hl⟩
    exact ⟨_, pullback.lift l k hl, _, Presieve.singleton_self _, pullback.lift_snd _ _ _⟩
  have h := hK.2 (Over.mk (𝟙 T)) (pullback.snd f t) hc
  refine (hasDescent_iff_of_terminal ?_ Over.mkIdTerminal ?_).1 h
  · exact Over.mkIdTerminal.ofIso ((Over.mapId T).symm.app _)
  · exact Functor.isoWhiskerLeft (cech (pullback.snd f t)) (Over.mapId T) ≪≫ Functor.rightUnitor _

/-- Vbis.3.3.2: the topology of descent for the cohomology of sheaves for `J` is finer than `J`. -/
theorem le_descentTopology_of_singleton (J : GrothendieckTopology C) {S : C} (R : Sieve S)
    {X : C} (f : X ⟶ S) (hf : Sieve.generate (Presieve.singleton f) ∈ J S) (hR : R f) :
    R ∈ descentTopology (siteCoefficients J) S :=
  ⟨X, f, universalDescent_siteCoefficients J f hf, hR⟩

end SGA.SGA4.ExposeVbis
