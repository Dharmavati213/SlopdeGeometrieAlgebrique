/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXVII.TraceUniqueness
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.Weighting.BaseChange

/-!
# SGA 4, Exposé XVII, 6.2.5: the trace of a weighted morphism is unique

There is exactly one way to choose a trace `f_! f^* F → F`, for all quasi-finite `f` with weights and
all `F`, such that the conditions of 6.2.5 hold (`nonempty_unique_weightedTraceFamily`). The proof is
the one of `TraceUniqueness`. The open immersions in it get the weights `1`.

Differences with SGA: those of `TraceQuasiFinite`. All schemes lie in one big étale site `B`.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale Opposite
open AlgebraicGeometry.SmallEtale.OpenCoverShriek (openScheme openSchemeι)

namespace SGA.SGA4.ExposeXVII

section Family

/-- The morphisms of XVII.6.2.5: separated, of finite type and quasi-finite. -/
class IsWeightedTraceMorphism {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop where
  isSeparated : IsSeparated f
  locallyOfFiniteType : LocallyOfFiniteType f
  quasiCompact : QuasiCompact f
  locallyQuasiFinite : LocallyQuasiFinite f

attribute [instance 50] IsWeightedTraceMorphism.isSeparated
  IsWeightedTraceMorphism.locallyOfFiniteType IsWeightedTraceMorphism.quasiCompact
  IsWeightedTraceMorphism.locallyQuasiFinite

/-- A composite of such morphisms is one. -/
theorem isWeightedTraceMorphism_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsWeightedTraceMorphism f] [IsWeightedTraceMorphism g] : IsWeightedTraceMorphism (f ≫ g) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- A base change of such a morphism is one. -/
theorem isWeightedTraceMorphism_of_isPullback {X Y X' Y' : Scheme.{u}} {p : X' ⟶ X} {f' : X' ⟶ Y'}
    {f : X ⟶ Y} {g : Y' ⟶ Y} (sq : IsPullback p f' f g) [IsWeightedTraceMorphism f] :
    IsWeightedTraceMorphism f' :=
  ⟨MorphismProperty.of_isPullback sq inferInstance, MorphismProperty.of_isPullback sq inferInstance,
    MorphismProperty.of_isPullback sq inferInstance, MorphismProperty.of_isPullback sq inferInstance⟩

/-- A quasi-compact open immersion is one. -/
instance isWeightedTraceMorphism_of_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] [QuasiCompact f] : IsWeightedTraceMorphism f :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- A choice of a trace for each weighted morphism and each sheaf, with the conditions of XVII.6.2.5:
functorial in the sheaf, compatible with base change and composition, and (Var 4'). -/
structure WeightedTraceFamily (B : BigEtaleSite.{u}) where
  /-- The trace of `f`, with weights `w`, on `F`. -/
  tr : ∀ {X Y : B.Scheme} (f : X ⟶ Y) [IsWeightedTraceMorphism (B.inclusion.map f)]
    (w : X.obj → ℤ) (_ : IsWeighting (B.inclusion.map f) w)
    (F : Sheaf (SmallEtale.topology B Y.obj Y.property) AddCommGrpCat.{u + 1}),
    (fShriekFunctor.{u, u + 1} B f).obj ((abPullback.{u, u + 1} B f).obj F) ⟶ F
  /-- The trace is functorial in `F`. -/
  naturality : ∀ {X Y : B.Scheme} (f : X ⟶ Y) [IsWeightedTraceMorphism (B.inclusion.map f)]
    (w : X.obj → ℤ) (hw : IsWeighting (B.inclusion.map f) w)
    {F G : Sheaf (SmallEtale.topology B Y.obj Y.property) AddCommGrpCat.{u + 1}} (φ : F ⟶ G),
    (fShriekFunctor.{u, u + 1} B f).map ((abPullback.{u, u + 1} B f).map φ) ≫ tr f w hw G =
      tr f w hw F ≫ φ
  /-- The trace is compatible with base change. -/
  baseChange : ∀ {X Y X' Y' : B.Scheme} (p : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (sq : IsPullback p f' f g) [IsWeightedTraceMorphism (B.inclusion.map f)]
    [IsWeightedTraceMorphism (B.inclusion.map f')] (w : X.obj → ℤ)
    (hw : IsWeighting (B.inclusion.map f) w)
    (hw' : IsWeighting (B.inclusion.map f') (w ∘ B.inclusion.map p))
    (F : Sheaf (SmallEtale.topology B Y.obj Y.property) AddCommGrpCat.{u + 1}),
    IsBaseChangeOf p f' f g sq F (tr f' _ hw' ((abPullback.{u, u + 1} B g).obj F)) (tr f w hw F)
  /-- The trace is compatible with composition. -/
  comp : ∀ {X Y Z : B.Scheme} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsWeightedTraceMorphism (B.inclusion.map f)] [IsWeightedTraceMorphism (B.inclusion.map g)]
    [IsWeightedTraceMorphism (B.inclusion.map (f ≫ g))] (wf : X.obj → ℤ) (wg : Y.obj → ℤ)
    (hf : IsWeighting (B.inclusion.map f) wf) (hg : IsWeighting (B.inclusion.map g) wg)
    (F : Sheaf (SmallEtale.topology B Z.obj Z.property) AddCommGrpCat.{u + 1}),
    tr (f ≫ g) _ (isWeighting_comp B f g hf hg) F =
      (fShriekFunctor.{u, u + 1} B (f ≫ g)).map ((compPullbackIso.{u, u + 1} B f g).inv.app F) ≫
        (fShriekCompIso.{u, u + 1} B f g).hom.app
          ((abPullback.{u, u + 1} B f).obj ((abPullback.{u, u + 1} B g).obj F)) ≫
        (fShriekFunctor.{u, u + 1} B g).map (tr f wf hf ((abPullback.{u, u + 1} B g).obj F)) ≫
          tr g wg hg F
  /-- (Var 4'): for finite `f` whose weights in each geometric fibre add up to `n`, the map
  `F → f_* f^* F = f_! f^* F → F` is multiplication by `n`. -/
  normalization : ∀ {X Y : B.Scheme} (f : X ⟶ Y) [IsWeightedTraceMorphism (B.inclusion.map f)]
    [IsFinite (B.inclusion.map f)] (w : X.obj → ℤ) (hw : IsWeighting (B.inclusion.map f) w) (n : ℤ)
    (_ : ∀ s : GeometricPoint Y.obj, ∑ᶠ x : GeometricFiberPoint B f s, w (x.1 default) = n)
    (F : Sheaf (SmallEtale.topology B Y.obj Y.property) AddCommGrpCat.{u + 1}),
    toLowerShriek.{u, u + 1} B f F ≫ tr f w hw F = n • 𝟙 F

/-- The base change of the trace of Stacks. -/
theorem weightedTrace_isBaseChangeOf {B : BigEtaleSite.{u}} {X Y X' Y' : B.Scheme} (p : X' ⟶ X)
    (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y) (sq : IsPullback p f' f g)
    [LocallyOfFiniteType (B.inclusion.map f)] [LocallyQuasiFinite (B.inclusion.map f)]
    [LocallyOfFiniteType (B.inclusion.map f')] [LocallyQuasiFinite (B.inclusion.map f')]
    {w : X.obj → ℤ} (hw : IsWeighting (B.inclusion.map f) w)
    (hw' : IsWeighting (B.inclusion.map f') (w ∘ B.inclusion.map p))
    (F : Sheaf (SmallEtale.topology B Y.obj Y.property) AddCommGrpCat.{u + 1}) :
    IsBaseChangeOf p f' f g sq F (weightedTrace.{u, u + 1} B f' hw' ((abPullback.{u, u + 1} B g).obj F))
      (weightedTrace.{u, u + 1} B f hw F) :=
  (hasWeightedTraceStalks_baseChange B p f' f g sq w F
    (weightedTrace_hasWeightedTraceStalks B f hw F)).2 _
    (weightedTrace_hasWeightedTraceStalks B f' hw' _)

/-- XVII.6.2.5, existence. -/
noncomputable def weightedTraceFamily (B : BigEtaleSite.{u}) : WeightedTraceFamily B where
  tr f _ _ hw F := weightedTrace.{u, u + 1} B f hw F
  naturality f _ _ hw _ _ φ := weightedTrace_naturality B f hw φ
  baseChange p f' f g sq _ _ _ hw hw' F := weightedTrace_isBaseChangeOf p f' f g sq hw hw' F
  comp f g _ _ _ _ _ hf hg F := weightedTrace_comp_eq B f g hf hg F
  normalization f _ _ _ hw n hn F := toLowerShriek_comp_weightedTrace B f hw n hn F

end Family

/-- The sum of the weights over a fibre of a finite map is locally constant. -/
theorem isLocallyConstant_fiberSum {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] {w : X → ℤ}
    (hw : IsWeighting f w) : IsLocallyConstant (separableDegreeWeightedFiberSum f w) := by
  have hcomm : 𝟙 X ≫ f = f ≫ 𝟙 Y := by simp
  have hiso : IsIso (pullback.lift (𝟙 X) f hcomm) := by
    refine ⟨pullback.fst f (𝟙 Y), pullback.lift_fst _ _ _, pullback.hom_ext ?_ ?_⟩
    · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, pullback.condition, Category.comp_id, Category.id_comp]
  exact hw.isLocallyConstant (𝟙 X) f (𝟙 Y) hcomm inferInstance inferInstance inferInstance

section Uniqueness

variable {B : BigEtaleSite.{u}} (T : WeightedTraceFamily B)

/-- The traces agree for an identity map with weights `1`. -/
theorem WeightedTraceFamily.tr_id (X : B.Scheme)
    [IsWeightedTraceMorphism (B.inclusion.map (𝟙 X))] (w : X.obj → ℤ)
    (hw : IsWeighting (B.inclusion.map (𝟙 X)) w) (h1 : ∀ x, w x = 1)
    (F : Sheaf (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{u + 1}) :
    T.tr (𝟙 X) w hw F = weightedTrace.{u, u + 1} B (𝟙 X) hw F := by
  have hiso : IsIso (B.inclusion.map (𝟙 X)) := inferInstance
  have hfin : IsFinite (B.inclusion.map (𝟙 X)) := inferInstance
  have hsub : ∀ s : GeometricPoint X.obj, Subsingleton (GeometricFiberPoint B (𝟙 X) s) := fun s =>
    ⟨fun a b => Subtype.ext ((cancel_mono (B.inclusion.map (𝟙 X))).1 (a.2.trans b.2.symm))⟩
  have hn : ∀ s : GeometricPoint X.obj,
      ∑ᶠ x : GeometricFiberPoint B (𝟙 X) s, w (x.1 default) = 1 := fun s => by
    have := hsub s
    let x₀ : GeometricFiberPoint B (𝟙 X) s := ⟨s.hom, by
      rw [CategoryTheory.Functor.map_id]
      exact Category.comp_id _⟩
    have : Unique (GeometricFiberPoint B (𝟙 X) s) := ⟨⟨x₀⟩, fun y => Subsingleton.elim _ _⟩
    rw [finsum_unique]
    exact h1 _
  refine eq_of_agreeAt fun s x => ?_
  have := hsub s
  exact agreeAt_of_toLowerShriek_comp ((T.normalization (𝟙 X) w hw 1 hn F).trans
    (toLowerShriek_comp_weightedTrace B (𝟙 X) hw 1 hn F).symm) s x

/-- The traces agree for an open immersion with weights `1`. -/
theorem WeightedTraceFamily.tr_openImmersion {W X : B.Scheme} (j : W ⟶ X)
    [IsOpenImmersion (B.inclusion.map j)] [QuasiCompact (B.inclusion.map j)] (w : W.obj → ℤ)
    (hw : IsWeighting (B.inclusion.map j) w) (h1 : ∀ x, w x = 1)
    (F : Sheaf (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{u + 1}) :
    T.tr j w hw F = weightedTrace.{u, u + 1} B j hw F := by
  have : Mono j := B.inclusion.mono_of_mono_map inferInstance
  have sq : IsPullback (𝟙 W) (𝟙 W) j j := IsKernelPair.id_of_mono j
  have hid : B.inclusion.map (𝟙 W) = 𝟙 W.obj := B.inclusion.map_id W
  have hiso : IsIso (B.inclusion.map (𝟙 W)) := inferInstance
  have hw' : IsWeighting (B.inclusion.map (𝟙 W)) (w ∘ B.inclusion.map (𝟙 W)) :=
    hw.comp_of_isPullback (sq.map B.inclusion)
  refine eq_of_agreeAt (forall_geometricFiberPoint fun q => ?_)
  let t : GeometricPoint W.obj := q
  let x : GeometricFiberPoint B (𝟙 W) t := ⟨q.hom, by rw [hid]; exact Category.comp_id _⟩
  have h2 : AgreeAt B (𝟙 W) (T.tr (𝟙 W) _ hw' ((abPullback.{u, u + 1} B j).obj F))
      (weightedTrace.{u, u + 1} B (𝟙 W) hw' ((abPullback.{u, u + 1} B j).obj F)) t x := by
    rw [T.tr_id W _ hw' fun x => h1 _]
    exact fun z => rfl
  have h3 := AgreeAt.of_baseChange (T.baseChange (𝟙 W) (𝟙 W) j j sq w hw hw' F)
    (weightedTrace_isBaseChangeOf (𝟙 W) (𝟙 W) j j sq hw hw' F) h2
  refine geometricFiberPoint_congr (P := fun s x => AgreeAt B j (T.tr j w hw F)
    (weightedTrace.{u, u + 1} B j hw F) s x) ?_ _ _ h3
  change q.hom ≫ B.inclusion.map (𝟙 W) = q.hom
  rw [hid, Category.comp_id]

/-- The traces agree for a finite map, over a geometric point whose fibre has at most one point. -/
theorem WeightedTraceFamily.agreeAt_of_isFinite {W V : B.Scheme} (g : W ⟶ V)
    [IsFinite (B.inclusion.map g)] [IsWeightedTraceMorphism (B.inclusion.map g)] (w : W.obj → ℤ)
    (hw : IsWeighting (B.inclusion.map g) w)
    (F : Sheaf (SmallEtale.topology B V.obj V.property) AddCommGrpCat.{u + 1})
    (t : GeometricPoint V.obj) [Subsingleton (GeometricFiberPoint B g t)]
    (x : GeometricFiberPoint B g t) :
    AgreeAt B g (T.tr g w hw F) (weightedTrace.{u, u + 1} B g hw F) t x := by
  let S : V.obj → ℤ := separableDegreeWeightedFiberSum (B.inclusion.map g) w
  have hS : IsLocallyConstant S := isLocallyConstant_fiberSum (B.inclusion.map g) hw
  obtain ⟨n, hn⟩ : ∃ n, S (t.hom (IsLocalRing.closedPoint t.residueField)) = n := ⟨_, rfl⟩
  let V₀ : (B.inclusion.obj V).Opens := ⟨{y | S y = n}, hS.isOpen_fiber n⟩
  let ι : openScheme B V₀ ⟶ V := openSchemeι B V₀
  have hιrange : Set.range (B.inclusion.map ι).base = (V₀ : Set (B.inclusion.obj V)) :=
    Scheme.Opens.range_ι V₀
  obtain ⟨t', rfl⟩ : ∃ t' : GeometricPoint (openScheme B V₀).obj,
      t'.map (B.inclusion.map ι) = t := by
    have hr : Set.range t.hom.base ⊆ Set.range (B.inclusion.map ι).base := by
      rintro _ ⟨z, rfl⟩
      have hz : z = IsLocalRing.closedPoint t.residueField :=
        Subsingleton.elim (α := PrimeSpectrum t.residueField) _ _
      rw [hz, hιrange]
      exact hn
    refine ⟨⟨t.residueField, IsOpenImmersion.lift (B.inclusion.map ι) t.hom hr⟩, ?_⟩
    exact congrArg (fun m => ({ residueField := t.residueField, hom := m } : GeometricPoint V.obj))
      (IsOpenImmersion.lift_fac (B.inclusion.map ι) t.hom hr)
  have sq : IsPullback (pullback.fst g ι) (pullback.snd g ι) g ι := IsPullback.of_hasPullback g ι
  have hsq := sq.map B.inclusion
  have h1 : IsFinite (B.inclusion.map (pullback.snd g ι)) :=
    MorphismProperty.of_isPullback hsq inferInstance
  have h2 : IsWeightedTraceMorphism (B.inclusion.map (pullback.snd g ι)) :=
    isWeightedTraceMorphism_of_isPullback hsq
  have hw' : IsWeighting (B.inclusion.map (pullback.snd g ι))
      (w ∘ B.inclusion.map (pullback.fst g ι)) := hw.comp_of_isPullback hsq
  have hbij := fiberPointBaseChange_bijective B (pullback.fst g ι) (pullback.snd g ι) g ι sq t'
  obtain ⟨x', rfl⟩ := hbij.2 x
  have h3 : Subsingleton (GeometricFiberPoint B (pullback.snd g ι) t') := hbij.1.subsingleton
  refine AgreeAt.of_baseChange (T.baseChange _ _ g ι sq w hw hw' F)
    (weightedTrace_isBaseChangeOf _ _ g ι sq hw hw' F) (agreeAt_of_toLowerShriek_comp ?_ t' x')
  have hrank : ∀ s : GeometricPoint (openScheme B V₀).obj,
      ∑ᶠ y : GeometricFiberPoint B (pullback.snd g ι) s,
        (w ∘ B.inclusion.map (pullback.fst g ι)) (y.1 default) = n := fun s => by
    have hb := fiberPointBaseChange_bijective B (pullback.fst g ι) (pullback.snd g ι) g ι sq s
    refine (finsum_eq_of_bijective _ hb (g := fun y : GeometricFiberPoint B g
      (s.map (B.inclusion.map ι)) => w (y.1 default)) fun y => ?_).trans ?_
    · exact fiberPointBaseChange_weight B _ _ g ι sq w s y
    · rw [finsum_geometricFiberPoint]
      exact (show (B.inclusion.map ι).base (s.hom (IsLocalRing.closedPoint s.residueField)) ∈
        (V₀ : Set (B.inclusion.obj V)) from hιrange ▸ Set.mem_range_self _)
  exact (T.normalization _ _ hw' n hrank _).trans
    (toLowerShriek_comp_weightedTrace B _ hw' n hrank _).symm

/-- Let `j : W → X` be a quasi-compact open immersion such that the composite of `j` and `f : X → Y`
is finite with at most one point over `t`. Then the traces of `f` agree at the points of `W` over `t`.
-/
theorem WeightedTraceFamily.agreeAt_of_openImmersion {W X Y : B.Scheme} (j : W ⟶ X) (f : X ⟶ Y)
    [IsOpenImmersion (B.inclusion.map j)] [QuasiCompact (B.inclusion.map j)]
    [IsWeightedTraceMorphism (B.inclusion.map f)]
    [IsWeightedTraceMorphism (B.inclusion.map (j ≫ f))] [IsFinite (B.inclusion.map (j ≫ f))]
    (w : X.obj → ℤ) (hw : IsWeighting (B.inclusion.map f) w)
    (F : Sheaf (SmallEtale.topology B Y.obj Y.property) AddCommGrpCat.{u + 1})
    (t : GeometricPoint Y.obj) [Subsingleton (GeometricFiberPoint B (j ≫ f) t)]
    (x : GeometricFiberPoint B f t) (r : GeometricFiberPoint B j (x.toGeometricPoint B f t)) :
    AgreeAt B f (T.tr f w hw F) (weightedTrace.{u, u + 1} B f hw F) t x := by
  intro ζ
  obtain ⟨y, hy⟩ := exists_stalk_map_flatTrace_eq j f ((abPullback.{u, u + 1} B f).obj F) t x r ζ
  rw [← hy]
  have hwj : IsWeighting (B.inclusion.map j) (flatQuasiFiniteWeight (B.inclusion.map j)) :=
    flatQuasiFiniteWeight_isWeighting (B.inclusion.map j)
  have e₁ := T.comp j f _ w hwj hw F
  rw [T.tr_openImmersion j _ hwj fun x => flatQuasiFiniteWeight_eq_one_of_etale _ x] at e₁
  exact stalk_eq_of_comp t _ _ _ _ _ _ _ e₁ (weightedTrace_comp_eq B j f hwj hw F)
    (stalk_eq_of_agreeAt fun x => T.agreeAt_of_isFinite (j ≫ f) _ _ F t x) y

/-- XVII.6.2.5, uniqueness: a choice of traces with the conditions of 6.2.5 is the one of Stacks. -/
theorem WeightedTraceFamily.tr_eq_weightedTrace {X Y : B.Scheme} (f : X ⟶ Y)
    [IsWeightedTraceMorphism (B.inclusion.map f)] (w : X.obj → ℤ)
    (hw : IsWeighting (B.inclusion.map f) w)
    (F : Sheaf (SmallEtale.topology B Y.obj Y.property) AddCommGrpCat.{u + 1}) :
    T.tr f w hw F = weightedTrace.{u, u + 1} B f hw F := by
  refine eq_of_agreeAt (forall_geometricFiberPoint fun q => ?_)
  let s : GeometricPoint Y.obj := q.map (B.inclusion.map f)
  let x : GeometricFiberPoint B f s := ⟨q.hom, rfl⟩
  -- an étale neighbourhood `V` of `s` and an open `O ⊆ X_V`, finite over `V`, through `x`
  let N : (geometricPointFiber B X.obj X.property (x.toGeometricPoint B f s)).Elements :=
    ⟨⟨Over.mk (𝟙 X), (inferInstance : Etale (B.inclusion.map (𝟙 X)))⟩,
      ⟨q.hom, by
        change q.hom ≫ B.inclusion.map (𝟙 X) = q.hom
        rw [CategoryTheory.Functor.map_id]
        exact Category.comp_id _⟩⟩
  obtain ⟨U, O, r, t, hfin, hr, hrt, huniq⟩ := exists_finite_open_neighborhood B f s x N
  let g := U.1.obj.hom
  let f' := pullback.fst g f
  let p := pullback.snd g f
  have sq : IsPullback p f' f g := (IsPullback.of_hasPullback g f).flip
  let W : B.Scheme := openScheme B (X := pullback g f) O
  let j : W ⟶ pullback g f := openSchemeι B (X := pullback g f) O
  have hj : IsOpenImmersion (B.inclusion.map j) :=
    isOpenImmersion_openSchemeι (pullback g f) O
  have hf' : IsWeightedTraceMorphism (B.inclusion.map f') :=
    isWeightedTraceMorphism_of_isPullback (sq.map B.inclusion)
  have hcomp : B.inclusion.map (j ≫ f') = B.inclusion.map j ≫ B.inclusion.map f' :=
    B.inclusion.map_comp j f'
  have hfin' : IsFinite (B.inclusion.map j ≫ B.inclusion.map f') := hfin
  have hqc : QuasiCompact (B.inclusion.map j) :=
    QuasiCompact.of_comp (B.inclusion.map j) (B.inclusion.map f')
  have hfin'' : IsFinite (B.inclusion.map (j ≫ f')) := by rw [hcomp]; exact hfin'
  have htr : IsWeightedTraceMorphism (B.inclusion.map (j ≫ f')) := by
    rw [hcomp]
    exact isWeightedTraceMorphism_comp _ _
  have hw' : IsWeighting (B.inclusion.map f') (w ∘ B.inclusion.map p) :=
    hw.comp_of_isPullback (sq.map B.inclusion)
  let tg : GeometricPoint U.1.obj.left.obj := ⟨s.residueField, U.2.1⟩
  let x' : GeometricFiberPoint B f' tg :=
    ⟨r ≫ B.inclusion.map j, (Category.assoc _ _ _).trans hr⟩
  let r' : GeometricFiberPoint B j (x'.toGeometricPoint B f' tg) := ⟨r, rfl⟩
  have hsub : Subsingleton (GeometricFiberPoint B (j ≫ f') tg) := by
    have key : ∀ a : GeometricFiberPoint B (j ≫ f') tg, a.1 = r := fun a =>
      huniq a.1 ((congrArg (a.1 ≫ ·) hcomp.symm).trans a.2)
    exact ⟨fun a b => Subtype.ext ((key a).trans (key b).symm)⟩
  have h1 := T.agreeAt_of_openImmersion j f' _ hw' ((abPullback.{u, u + 1} B g).obj F) tg x' r'
  have h2 := AgreeAt.of_baseChange (T.baseChange p f' f g sq w hw hw' F)
    (weightedTrace_isBaseChangeOf p f' f g sq hw hw' F) h1
  refine geometricFiberPoint_congr (P := fun s x => AgreeAt B f (T.tr f w hw F)
    (weightedTrace.{u, u + 1} B f hw F) s x) ?_ _ _ h2
  -- the point `r` of `O` lies over the point `q` of `X`
  have hwt := congrArg B.inclusion.map (Over.w t.hom)
  have hwt' := congrArg B.inclusion.map
    (Over.w (openObjectι B X.obj X.property (SmallEtale.baseChange B f U.1) O).hom)
  have hι := openObjectι_map B X.obj X.property (SmallEtale.baseChange B f U.1) O
  have hstep : B.inclusion.map j ≫ B.inclusion.map p =
      (SmallEtale.toScheme B X.obj X.property).map t := by
    refine Eq.trans ?_ (hwt.symm.trans (congrArg B.inclusion.map (Category.comp_id t.hom.left)))
    refine Eq.trans ?_ hwt'
    refine Eq.trans ?_ (B.inclusion.map_comp _ _).symm
    exact congrArg (· ≫ B.inclusion.map p) hι.symm
  exact (Category.assoc _ _ _).trans ((congrArg (r ≫ ·) hstep).trans hrt)

/-- XVII.6.2.5: there is one and only one choice of traces with the conditions of 6.2.5. -/
theorem nonempty_unique_weightedTraceFamily (B : BigEtaleSite.{u}) :
    Nonempty (Unique (WeightedTraceFamily B)) := by
  refine ⟨⟨⟨weightedTraceFamily B⟩, fun T => ?_⟩⟩
  have h : ∀ {X Y : B.Scheme} (f : X ⟶ Y) [IsWeightedTraceMorphism (B.inclusion.map f)] (w)
      (hw : IsWeighting (B.inclusion.map f) w) (F),
      T.tr f w hw F = (weightedTraceFamily B).tr f w hw F :=
    fun f _ w hw F => T.tr_eq_weightedTrace f w hw F
  obtain ⟨tr, _, _, _, _⟩ := T
  have h' : @tr = @(weightedTraceFamily B).tr := by
    funext X Y f _ w hw F
    exact h f w hw F
  subst h'
  rfl

end Uniqueness

end SGA.SGA4.ExposeXVII
