/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXVII.TraceQuasiFinite
import StacksFrontier.AlgebraicGeometry.Etale.FiniteSupportPushforward
import StacksFrontier.AlgebraicGeometry.Etale.FShriekProper
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.WeightedTrace.IntegralTraceStalk

/-!
# SGA 4, Exposé XVII, 6.2: the normalization of the trace

Condition (Var 4) of XVII.6.2.3, and (Var 4') of 6.2.5. Let `f : X → Y` be finite. Then `f_! = f_*`,
so there is an arrow `F → f_* f^* F = f_! f^* F` (`toLowerShriek`). Followed by the trace it is
multiplication by `n`, if the weights in each geometric fibre add up to `n`. For a flat morphism `f`
the number `n` is the rank.

Differences with SGA: those of `TraceQuasiFinite` (the small étale site of a big étale site `B`).
-/

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale Opposite

namespace SGA.SGA4.ExposeXVII

variable (B : BigEtaleSite.{u}) {X Y : B.Scheme} (f : X ⟶ Y)

section General

/-- The stalk of `f^* F` above a geometric point: the germ of a pulled back section is the germ of
the section. -/
theorem fiberPointPullbackStalkIso_hom_etaleGerm (s : GeometricPoint Y.obj)
    (F : Sheaf (SmallEtale.topology B Y.obj Y.property) AddCommGrpCat.{max (u + 1) v})
    (V : SmallEtale B Y.obj Y.property) (u₀ : (geometricPointFiber B Y.obj Y.property s).obj V)
    (a : F.obj.obj (op V)) (x : GeometricFiberPoint B f s) :
    (fiberPointPullbackStalkIso.{u, v} B f s F x).hom
      (etaleGerm B X.obj X.property (x.toGeometricPoint B f s)
        ((abPullback.{u, v} B f).obj F).obj (baseChange B f V) (fiberPointElement B f s V u₀ x)
        (pullbackSectionAlongHom B f AddCommGrpCat.{max (u + 1) v} F V (baseChange B f V) (𝟙 _) a)) =
      etaleGerm B Y.obj Y.property s F.obj V u₀ a := by
  let w : (geometricPointFiber B Y.obj Y.property
      ((x.toGeometricPoint B f s).map (B.inclusion.map f))).obj V :=
    ⟨u₀.1, u₀.2.trans x.2.symm⟩
  have h1 := etaleGerm_pullbackSectionAlongHom.{u, v} B f (x.toGeometricPoint B f s) F
    (baseChange B f V) (fiberPointElement B f s V u₀ x) V w (𝟙 _) (by
      rw [CategoryTheory.Functor.map_id, Category.id_comp]
      exact fiberPointLift_comp_fst B f s V u₀ x) a
  refine Eq.trans (congrArg (eqToHom (congrArg (fun r => etaleStalk B Y.obj Y.property r F.obj)
    (toGeometricPoint_map B f s x))) h1) ?_
  exact etaleGerm_eqToHom.{u, v} B Y.obj Y.property s.residueField x.2 F.obj V w u₀ rfl a

/-- A finite sum of multiples of one element. -/
theorem finsum_zsmul_const {ι M : Type*} [AddCommGroup M] [Finite ι] (w : ι → ℤ) (g : M) :
    ∑ᶠ x, w x • g = (∑ᶠ x, w x) • g := by
  have := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_smul]

end General

section Arrow

variable [LocallyQuasiFinite (B.inclusion.map f)]

/-- The canonical arrow `f_! F → f_* F` of a separated quasi-finite morphism. -/
noncomputable def lowerShriekToDirectImage [LocallyOfFiniteType (B.inclusion.map f)]
    [IsSeparated (B.inclusion.map f)]
    (F : Sheaf (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{max (u + 1) v}) :
    (fShriekFunctor.{u, v} B f).obj F ⟶ directImageSheaf B f F :=
  ⟨sheafifyLift _ ((finiteSupportPushforwardIso.{u, max (u + 1) v} B f).1.hom.app F ≫
    (fShriekSubsheaf B f F).val.arrow.hom) (directImageSheaf B f F).property⟩

/-- `lowerShriekToDirectImage` on sections with finite support. -/
theorem toSheafify_lowerShriekToDirectImage [LocallyOfFiniteType (B.inclusion.map f)]
    [IsSeparated (B.inclusion.map f)]
    (F : Sheaf (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{max (u + 1) v}) :
    toSheafify (SmallEtale.topology B Y.obj Y.property) _ ≫
      (lowerShriekToDirectImage.{u, v} B f F).hom =
    (finiteSupportPushforwardIso.{u, max (u + 1) v} B f).1.hom.app F ≫
      (fShriekSubsheaf B f F).val.arrow.hom :=
  toSheafify_sheafifyLift _ _ _

/-- `f_! F = f_* F` for proper (hence finite) `f`. -/
instance isIso_lowerShriekToDirectImage [IsProper (B.inclusion.map f)]
    (F : Sheaf (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{max (u + 1) v}) :
    IsIso (lowerShriekToDirectImage.{u, v} B f F) := by
  have h1 : IsIso ((fShriekSubsheaf B f F).val.arrow) := fShriekSubsheaf_arrow_isIso B f F
  have h2 : IsIso (fShriekSubsheaf B f F).val.arrow.hom :=
    inferInstanceAs (IsIso ((sheafToPresheaf _ _).map (fShriekSubsheaf B f F).val.arrow))
  have h3 := toSheafify_lowerShriekToDirectImage.{u, v} B f F
  have h4 : IsIso (toSheafify (SmallEtale.topology B Y.obj Y.property)
      ((finiteSupportPushforward.{u, max (u + 1) v} B f (fun _ => inferInstance)).1.obj F)) :=
    isIso_toSheafify _ ((Presheaf.isSheaf_of_iso_iff
      ((finiteSupportPushforwardIso.{u, max (u + 1) v} B f).1.app F)).2
        ((properSupportFunctor B f).obj F).property)
  have h5 : IsIso (toSheafify (SmallEtale.topology B Y.obj Y.property)
      ((finiteSupportPushforward.{u, max (u + 1) v} B f (fun _ => inferInstance)).1.obj F) ≫
      (lowerShriekToDirectImage.{u, v} B f F).hom) := by
    rw [h3]
    have h8 : IsIso ((finiteSupportPushforwardIso.{u, max (u + 1) v} B f).1.hom.app F) :=
      inferInstance
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h8 h2
  have h6 : IsIso (lowerShriekToDirectImage.{u, v} B f F).hom :=
    IsIso.of_isIso_comp_left (toSheafify (SmallEtale.topology B Y.obj Y.property)
      ((finiteSupportPushforward.{u, max (u + 1) v} B f (fun _ => inferInstance)).1.obj F)) _
  have h7 : IsIso ((sheafToPresheaf _ _).map (lowerShriekToDirectImage.{u, v} B f F)) := h6
  exact isIso_of_reflects_iso _ (sheafToPresheaf _ _)

end Arrow

section Total

variable [IsFinite (B.inclusion.map f)] (V : SmallEtale B Y.obj Y.property)

/-- For a finite morphism the whole of `X_V` is finite over `V`. -/
theorem isFiniteSupport_univ : IsFiniteSupport B f V Set.univ := by
  have := preservesPullbacks_bigEtaleSiteInclusion B
  refine ⟨_, 𝟙 _, inferInstance, ?_, Set.range_id⟩
  rw [Category.id_comp]
  exact MorphismProperty.of_isPullback (P := @IsFinite)
    ((IsPullback.of_hasPullback V.obj.hom f).map B.inclusion).flip inferInstance

/-- The largest support. -/
def univSupport : FiniteSupport B f V := ⟨Set.univ, isFiniteSupport_univ B f V⟩

/-- The open set attached to the largest support is everything. -/
theorem finiteSupportOpen_univSupport : finiteSupportOpen B f V (univSupport B f V) = ⊤ :=
  finiteSupportOpen_eq_top B f V _

/-- A section of `F` over `X_V`, as a section with finite support. -/
noncomputable def univSection
    (F : Sheaf (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{v})
    (t : F.obj.obj (op (baseChange B f V))) :
    supportedSections B X.obj X.property F (baseChange B f V) (univSupport B f V).1
      (finiteSupport_isLocallyClosed B f V (univSupport B f V)) :=
  ⟨(F.obj.map (openObjectι B X.obj X.property (baseChange B f V)
    (finiteSupportOpen B f V (univSupport B f V))).op).hom t, fun _ _ => Set.mem_univ _⟩


variable [LocallyOfFiniteType (B.inclusion.map f)] [LocallyQuasiFinite (B.inclusion.map f)]

/-- The section of `f_{p!} F` over `V` given by a section of `F` over `X_V`. -/
noncomputable def univElement
    (F : Sheaf (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{max (u + 1) v})
    (t : F.obj.obj (op (baseChange B f V))) :
    ((finiteSupportPushforward.{u, max (u + 1) v} B f
      (fun _ => inferInstance)).1.obj F).obj (op V) :=
  (colimit.ι (finiteSupportDiagram B f F V) (univSupport B f V) ≫
    eqToHom ((finiteSupportPushforward.{u, max (u + 1) v} B f
      (fun _ => inferInstance)).2.obj_eq F V).symm).hom (univSection B f V F t)

/-- The section of `f_! F` over `V` given by a section of `F` over `X_V`. -/
noncomputable def univShriekSection
    (F : Sheaf (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{max (u + 1) v})
    (t : F.obj.obj (op (baseChange B f V))) :
    ((fShriekFunctor.{u, v} B f).obj F).obj.obj (op V) :=
  (toSheafify (SmallEtale.topology B Y.obj Y.property)
    ((finiteSupportPushforward.{u, max (u + 1) v} B f (fun _ => inferInstance)).1.obj F)).app (op V)
      (univElement.{u, v} B f V F t)

/-- `f_! F → f_* F` sends `univShriekSection t` to `t`. -/
theorem lowerShriekToDirectImage_univShriekSection
    (F : Sheaf (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{max (u + 1) v})
    (t : F.obj.obj (op (baseChange B f V))) :
    (lowerShriekToDirectImage.{u, v} B f F).hom.app (op V)
      (univShriekSection.{u, v} B f V F t) = t := by
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
    (toSheafify_lowerShriekToDirectImage.{u, v} B f F) (op V)) (univElement.{u, v} B f V F t)
  refine Eq.trans h1 ?_
  refine finiteSupportOpen_restrict_injective B f F V (univSupport B f V) ?_
  exact (finiteSupportPushforwardIso.{u, max (u + 1) v} B f).2 F V (univSupport B f V)
    (univSection B f V F t)

/-- The stalk of `univShriekSection t`: at each point `x` of the geometric fibre, the germ of `t`. -/
theorem fShriekStalkIso_univShriekSection (s : GeometricPoint Y.obj)
    (u₀ : (geometricPointFiber B Y.obj Y.property s).obj V)
    (F : Sheaf (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{max (u + 1) v})
    (t : F.obj.obj (op (baseChange B f V))) (x : GeometricFiberPoint B f s) :
    ((fShriekStalkIso.{u, v} B f s F).hom
      (etaleGerm B Y.obj Y.property s ((fShriekFunctor.{u, v} B f).obj F).obj V u₀
        (univShriekSection.{u, v} B f V F t)) : fiberStalks.{u, max (u + 1) v} B f s F) x =
      etaleGerm B X.obj X.property (x.toGeometricPoint B f s) F.obj (baseChange B f V)
        (fiberPointElement B f s V u₀ x) t := by
  have h0 := ConcreteCategory.congr_hom (fShriekStalkIso_comp_sheafification.{u, v} B f s F)
    (etaleGerm B Y.obj Y.property s ((finiteSupportPushforward.{u, max (u + 1) v} B f
      (fun _ => inferInstance)).1.obj F) V u₀ (univElement.{u, v} B f V F t))
  have h0' := etaleStalkPresheafFunctor_map_etaleGerm.{u, v} B Y.obj Y.property s
    (toSheafify (SmallEtale.topology B Y.obj Y.property)
      ((finiteSupportPushforward.{u, max (u + 1) v} B f (fun _ => inferInstance)).1.obj F))
    V u₀ (univElement.{u, v} B f V F t)
  have h1 : (fShriekStalkIso.{u, v} B f s F).hom
      (etaleGerm B Y.obj Y.property s ((fShriekFunctor.{u, v} B f).obj F).obj V u₀
        (univShriekSection.{u, v} B f V F t)) =
      fiberStalkSum.{u, max (u + 1) v} B f s F V u₀ (univSupport B f V) (univSection B f V F t) := by
    refine Eq.trans (congrArg (fShriekStalkIso.{u, v} B f s F).hom h0'.symm) ?_
    refine Eq.trans h0 ?_
    exact ConcreteCategory.congr_hom
      (finiteSupportStalkToFiberStalks_generator.{u, max (u + 1) v} B f s F
        (fun _ => inferInstance) ⟨V, u₀⟩ (univSupport B f V)) (univSection B f V F t)
  rw [h1]
  have hlift : HasFiberLift B f s V u₀ (univSupport B f V) x := by
    have h2 : finiteSupportOpen B f V (univSupport B f V) = ⊤ := finiteSupportOpen_univSupport B f V
    unfold HasFiberLift
    rw [h2]
    trivial
  refine (fiberStalkComponent_of_hasFiberLift.{u, max (u + 1) v} B f s F V u₀ (univSupport B f V)
    (univSection B f V F t) x hlift).trans ?_
  exact etaleGerm_openObjectLift B X.obj X.property (x.toGeometricPoint B f s) F.obj
    (baseChange B f V) (fiberPointElement B f s V u₀ x) _ hlift t

omit [LocallyQuasiFinite (B.inclusion.map f)] in
/-- For a finite morphism the geometric fibres are finite. -/
theorem finite_geometricFiberPoint (s : GeometricPoint Y.obj)
    (u₀ : (geometricPointFiber B Y.obj Y.property s).obj V) :
    Finite (GeometricFiberPoint B f s) := by
  have h := finite_mem_of_isFiniteSupport B f s V u₀ (univSupport B f V)
  have h2 : {x : GeometricFiberPoint B f s |
      (fiberPointLift B f s V u₀ x).base default ∈ (univSupport B f V).1} = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_univ _
  rw [h2] at h
  exact Set.finite_univ_iff.mp h

end Total

section Normalization

variable [IsFinite (B.inclusion.map f)] [LocallyOfFiniteType (B.inclusion.map f)]
  [LocallyQuasiFinite (B.inclusion.map f)]

/-- The arrow `F → f_* f^* F = f_! f^* F` for finite `f`. -/
noncomputable def toLowerShriek
    (F : Sheaf (SmallEtale.topology B Y.obj Y.property) AddCommGrpCat.{max (u + 1) v}) :
    F ⟶ (fShriekFunctor.{u, v} B f).obj ((abPullback.{u, v} B f).obj F) :=
  ((smallEtaleBaseChange B f).sheafAdjunctionContinuous AddCommGrpCat.{max (u + 1) v}
      (SmallEtale.topology B Y.obj Y.property)
      (SmallEtale.topology B X.obj X.property)).unit.app F ≫
    inv (lowerShriekToDirectImage.{u, v} B f ((abPullback.{u, v} B f).obj F))

/-- `toLowerShriek` on sections: pull the section back to `X_V`. -/
theorem toLowerShriek_app
    (F : Sheaf (SmallEtale.topology B Y.obj Y.property) AddCommGrpCat.{max (u + 1) v})
    (V : SmallEtale B Y.obj Y.property) (a : F.obj.obj (op V)) :
    (toLowerShriek.{u, v} B f F).hom.app (op V) a =
      univShriekSection.{u, v} B f V ((abPullback.{u, v} B f).obj F)
        (pullbackSectionAlongHom B f AddCommGrpCat.{max (u + 1) v} F V
          (baseChange B f V) (𝟙 _) a) := by
  have h1 : (lowerShriekToDirectImage.{u, v} B f ((abPullback.{u, v} B f).obj F)).hom.app (op V)
      ((toLowerShriek.{u, v} B f F).hom.app (op V) a) =
      pullbackSectionAlongHom B f AddCommGrpCat.{max (u + 1) v} F V (baseChange B f V) (𝟙 _) a := by
    have h2 : toLowerShriek.{u, v} B f F ≫
        lowerShriekToDirectImage.{u, v} B f ((abPullback.{u, v} B f).obj F) =
        ((smallEtaleBaseChange B f).sheafAdjunctionContinuous AddCommGrpCat.{max (u + 1) v}
          (SmallEtale.topology B Y.obj Y.property)
          (SmallEtale.topology B X.obj X.property)).unit.app F := by
      rw [toLowerShriek, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    have h3 := ConcreteCategory.congr_hom (congrArg (fun k => k.hom.app (op V)) h2) a
    refine Eq.trans h3 ?_
    have h4 : ((abPullback.{u, v} B f).obj F).obj.map (𝟙 (baseChange B f V)).op = 𝟙 _ :=
      ((abPullback.{u, v} B f).obj F).obj.map_id _
    exact (congrArg (fun k => k ((((smallEtaleBaseChange B f).sheafAdjunctionContinuous
      AddCommGrpCat.{max (u + 1) v} (SmallEtale.topology B Y.obj Y.property)
      (SmallEtale.topology B X.obj X.property)).unit.app F).hom.app (op V) a)) h4).symm
  refine (ConcreteCategory.bijective_of_isIso
    ((lowerShriekToDirectImage.{u, v} B f ((abPullback.{u, v} B f).obj F)).hom.app (op V))).1 ?_
  exact h1.trans (lowerShriekToDirectImage_univShriekSection.{u, v} B f V _ _).symm

/-- `F → f_! f^* F`, followed by a map whose stalks are sums weighted by `w`, is multiplication by
`n`, if the sum of `w` over each geometric fibre is `n`. -/
theorem toLowerShriek_comp {w : X.obj → ℤ} (n : ℤ)
    (hn : ∀ s : GeometricPoint Y.obj, ∑ᶠ x : GeometricFiberPoint B f s, w (x.1 default) = n)
    (F : Sheaf (SmallEtale.topology B Y.obj Y.property) AddCommGrpCat.{max (u + 1) v})
    (τ : (fShriekFunctor.{u, v} B f).obj ((abPullback.{u, v} B f).obj F) ⟶ F)
    (hτ : HasWeightedTraceStalks.{u, v} B f w F τ) :
    toLowerShriek.{u, v} B f F ≫ τ = n • 𝟙 F := by
  classical
  refine (jointlyFaithful_etaleStalkSheafFiber.{u, v} B Y.obj Y.property).map_injective
    fun s => ?_
  refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z => ?_)
  obtain ⟨V, u₀, a, rfl⟩ := exists_etaleGerm_eq.{u, max (u + 1) v} B Y.obj Y.property s F.obj z
  have hfin := finite_geometricFiberPoint B f V s u₀
  have hL : (etaleStalkPresheafFunctor B Y.obj Y.property s AddCommGrpCat.{max (u + 1) v}).map
        (toLowerShriek.{u, v} B f F ≫ τ).hom (etaleGerm B Y.obj Y.property s F.obj V u₀ a) =
      n • etaleGerm B Y.obj Y.property s F.obj V u₀ a := by
    refine (etaleStalkPresheafFunctor_map_etaleGerm.{u, v} B Y.obj Y.property s
      (toLowerShriek.{u, v} B f F ≫ τ).hom V u₀ a).trans ?_
    refine Eq.trans (congrArg (fun k => etaleGerm B Y.obj Y.property s F.obj V u₀
      (τ.hom.app (op V) k)) (toLowerShriek_app B f F V a)) ?_
    refine Eq.trans (etaleStalkPresheafFunctor_map_etaleGerm.{u, v} B Y.obj Y.property s
      τ.hom V u₀ _).symm ?_
    set T := pullbackSectionAlongHom B f AddCommGrpCat.{max (u + 1) v} F V
      (baseChange B f V) (𝟙 _) a
    have h1 := (Iso.inv_comp_eq _).1 (hτ s)
    refine Eq.trans (ConcreteCategory.congr_hom h1 _) ?_
    refine Eq.trans (@directSum_toAddMonoid_eq_finsum _ (Classical.decEq _) _ _ _ _ _ _) ?_
    have h2 : ∀ x : GeometricFiberPoint B f s,
        weightedTraceStalkSummand.{u, v} B f w F s x
          (((fShriekStalkIso.{u, v} B f s ((abPullback.{u, v} B f).obj F)).hom
            (etaleGerm B Y.obj Y.property s _ V u₀ (univShriekSection.{u, v} B f V
              ((abPullback.{u, v} B f).obj F) T)) : fiberStalks.{u, max (u + 1) v} B f s _) x) =
          w (x.1 default) • etaleGerm B Y.obj Y.property s F.obj V u₀ a := by
      intro x
      rw [fShriekStalkIso_univShriekSection, weightedTraceStalkSummand_apply,
        fiberPointPullbackStalkIso_hom_etaleGerm]
    refine Eq.trans (finsum_congr h2) ?_
    rw [← hn s]
    exact finsum_zsmul_const _ _
  have hR : (etaleStalkPresheafFunctor B Y.obj Y.property s AddCommGrpCat.{max (u + 1) v}).map
        (n • 𝟙 F : F ⟶ F).hom (etaleGerm B Y.obj Y.property s F.obj V u₀ a) =
      n • etaleGerm B Y.obj Y.property s F.obj V u₀ a := by
    have h1 := ((geometricPointSitePoint B Y.obj Y.property s).sheafFiber
      (A := AddCommGrpCat.{max (u + 1) v})).map_zsmul (r := n) (f := 𝟙 F)
    rw [CategoryTheory.Functor.map_id] at h1
    exact ConcreteCategory.congr_hom h1 (etaleGerm B Y.obj Y.property s F.obj V u₀ a)
  exact hL.trans hR.symm

end Normalization

section Degree

/-- The sum of a weight over a geometric fibre of a finite morphism is the weighted sum over the
fibre, with separable degrees. -/
theorem finsum_geometricFiberPoint [IsFinite (B.inclusion.map f)] (w : X.obj → ℤ)
    (s : GeometricPoint Y.obj) :
    ∑ᶠ x : GeometricFiberPoint B f s, w (x.1 default) =
      separableDegreeWeightedFiberSum (B.inclusion.map f) w
        (s.hom (IsLocalRing.closedPoint s.residueField)) := by
  refine Eq.trans ?_ (separableDegreeWeightedFiberSum_eq_finsum_specPoints_of_hom
    (B.inclusion.map f) w s.hom ((Scheme.Hom.finite_preimage_singleton _ _).subset
      fun x hx => hx.1)).symm
  refine finsum_congr fun x => ?_
  have h : (default : ↥s.source) = IsLocalRing.closedPoint s.residueField :=
    Subsingleton.elim (α := PrimeSpectrum s.residueField) _ _
  exact congrArg (fun z => w (x.1 z)) h

/-- XVII.6.2.5, (Var 4'): let `f` be finite, with a weighting `w` whose sum over each geometric
fibre is `n`. Then `F → f_* f^* F = f_! f^* F`, followed by the trace, is multiplication by `n`. -/
theorem toLowerShriek_comp_weightedTrace [IsFinite (B.inclusion.map f)]
    [LocallyOfFiniteType (B.inclusion.map f)] [LocallyQuasiFinite (B.inclusion.map f)]
    {w : X.obj → ℤ} (hw : IsWeighting (B.inclusion.map f) w) (n : ℤ)
    (hn : ∀ s : GeometricPoint Y.obj, ∑ᶠ x : GeometricFiberPoint B f s, w (x.1 default) = n)
    (F : Sheaf (SmallEtale.topology B Y.obj Y.property) AddCommGrpCat.{max (u + 1) v}) :
    toLowerShriek.{u, v} B f F ≫ weightedTrace.{u, v} B f hw F = n • 𝟙 F :=
  toLowerShriek_comp.{u, v} B f n hn F _ (weightedTrace_hasWeightedTraceStalks B f hw F)

/-- XVII.6.2.3, (Var 4): let `f` be finite and flat, of finite presentation and of constant rank `n`.
Then `F → f_* f^* F = f_! f^* F`, followed by the trace, is multiplication by `n`. -/
theorem toLowerShriek_comp_flatTrace [IsFinite (B.inclusion.map f)]
    [Flat (B.inclusion.map f)] [LocallyOfFinitePresentation (B.inclusion.map f)]
    [LocallyQuasiFinite (B.inclusion.map f)] (n : ℕ)
    (hn : ∀ y : Y.obj, (B.inclusion.map f).finrank y = n)
    (F : Sheaf (SmallEtale.topology B Y.obj Y.property) AddCommGrpCat.{max (u + 1) v}) :
    toLowerShriek.{u, v} B f F ≫ flatTrace.{u, v} B f F = n • 𝟙 F := by
  refine (toLowerShriek_comp.{u, v} B f (w := flatQuasiFiniteWeight (B.inclusion.map f)) (n : ℤ)
    (fun s => ?_) F _ (flatTrace_hasWeightedTraceStalks B f F)).trans (natCast_zsmul _ n)
  rw [finsum_geometricFiberPoint, separableDegreeWeightedFiberSum_flatQuasiFiniteWeight]
  exact congrArg Nat.cast (hn _)

end Degree

end SGA.SGA4.ExposeXVII
