/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.RelativeComparisonBasic

/-!
# SGA 1, XII.4.1: the maps `θ_p` are natural and commute with the connecting maps

* `relativeComparison_naturality`: the maps `θ_p : (Rᵖ f_* F)^an ⟶ Rᵖ f^an_* (F^an)` are natural in `F`.
* `relativeComparison_delta`: they commute with the connecting maps of a short exact sequence of modules.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry AnalyticGeometry

namespace CategoryTheory

open Category Stacks.Cohomology.RightDerivedDelta

variable {A B A' B' : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B] [Category* A'] [Abelian A']
  [Category* B'] [Abelian B'] (D : B ⥤ B') [D.Additive] [PreservesFiniteLimits D] [PreservesFiniteColimits D]

/-- For a map `x` with `x g = 0`, the class of `x` in the homology of `S`, and the functor `D`. -/
lemma map_liftCycles_homologyπ_shortComplex (S : ShortComplex B) {T : B} (x : T ⟶ S.X₂) (hx : x ≫ S.g = 0)
    (hDx : D.map x ≫ (S.map D).g = 0) :
    (S.map D).liftCycles (D.map x) hDx ≫ (S.map D).homologyπ ≫ (S.mapHomologyIso D).hom =
      D.map (S.liftCycles x hx ≫ S.homologyπ) := by
  let hl := S.leftHomologyData
  have e₁ : S.liftCycles x hx ≫ S.homologyπ = hl.liftK x hx ≫ hl.π ≫ hl.homologyIso.inv := by
    rw [← cancel_mono hl.homologyIso.hom, assoc, assoc, assoc, Iso.inv_hom_id, comp_id,
      hl.homologyπ_comp_homologyIso_hom, ← assoc, hl.liftCycles_comp_cyclesIso_hom]
  have e₂ : (hl.map D).liftK (D.map x) hDx = D.map (hl.liftK x hx) := by
    refine (cancel_mono (hl.map D).i).mp (((hl.map D).liftK_i _ _).trans ?_)
    have h : D.map (hl.liftK x hx) ≫ D.map hl.i = D.map x := by rw [← D.map_comp, hl.liftK_i]
    exact h.symm
  have e₄ : (S.map D).homologyπ ≫ (hl.map D).homologyIso.hom = (hl.map D).cyclesIso.hom ≫ (hl.map D).π :=
    (hl.map D).homologyπ_comp_homologyIso_hom
  have e₅ : (S.map D).liftCycles (D.map x) hDx ≫ (hl.map D).cyclesIso.hom = (hl.map D).liftK (D.map x) hDx :=
    (hl.map D).liftCycles_comp_cyclesIso_hom _ _
  have e₆ : (S.mapHomologyIso D).hom = (hl.map D).homologyIso.hom ≫ D.map hl.homologyIso.inv :=
    congrArg Iso.hom (hl.mapHomologyIso_eq D)
  have e₇ : (S.map D).liftCycles (D.map x) hDx ≫ (S.map D).homologyπ ≫ (hl.map D).homologyIso.hom =
      D.map (hl.liftK x hx) ≫ D.map hl.π := by
    rw [e₄, ← assoc, e₅]
    exact congrArg (· ≫ D.map hl.π) e₂
  have e₈ : D.map (S.liftCycles x hx ≫ S.homologyπ) =
      (D.map (hl.liftK x hx) ≫ D.map hl.π) ≫ D.map hl.homologyIso.inv := by
    rw [e₁, D.map_comp, D.map_comp, assoc]
  rw [e₆, e₈, ← e₇]
  exact (congrArg (_ ≫ ·) (assoc _ _ _).symm).trans (assoc _ _ _).symm

/-- For a map `x` with `x d = 0`, the class of `x` in the cohomology of `K`, and the functor `D`. -/
lemma map_liftCycles_homologyπ (K : CochainComplex B ℕ) {n : ℕ} {T : B} (x : T ⟶ K.X n) (hx : x ≫ K.d n (n + 1) = 0) :
    D.map (K.liftCycles x (n + 1) (by simp) hx ≫ K.homologyπ n) ≫ (mapHomologyIsoOfExact D K n).hom =
      ((D.mapHomologicalComplex (.up ℕ)).obj K).liftCycles (D.map x) (n + 1) (by simp)
        (show D.map x ≫ D.map (K.d n (n + 1)) = 0 by rw [← D.map_comp, hx, D.map_zero]) ≫
        ((D.mapHomologicalComplex (.up ℕ)).obj K).homologyπ n := by
  have hx' : x ≫ (K.sc n).g = 0 := by
    change x ≫ K.dFrom n = 0
    rw [K.dFrom_eq (show (ComplexShape.up ℕ).Rel n (n + 1) from rfl), reassoc_of% hx, zero_comp]
  have hDx : D.map x ≫ ((K.sc n).map D).g = 0 := by
    have h : D.map (x ≫ (K.sc n).g) = 0 := by rw [hx', D.map_zero]
    exact (D.map_comp _ _).symm.trans h
  have e := map_liftCycles_homologyπ_shortComplex D (K.sc n) x hx' hDx
  exact (Iso.comp_inv_eq ((K.sc n).mapHomologyIso D)).mpr (e.symm.trans (assoc _ _ _).symm)

/-- An exact functor `D` commutes with the connecting maps of short exact sequences of complexes. -/
theorem map_delta {S : ShortComplex (CochainComplex B ℕ)} (hS : S.ShortExact)
    (hD : (ShortComplex.mk ((D.mapHomologicalComplex (.up ℕ)).map S.f) ((D.mapHomologicalComplex (.up ℕ)).map S.g)
      (by rw [← Functor.map_comp, S.zero, Functor.map_zero])).ShortExact) (n : ℕ) :
    D.map (hS.δ n (n + 1) (ComplexShape.up_rel_succ n)) ≫ (mapHomologyIsoOfExact D S.X₁ (n + 1)).hom =
      (mapHomologyIsoOfExact D S.X₃ n).hom ≫ hD.δ n (n + 1) (ComplexShape.up_rel_succ n) := by
  have hdeg := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS
  have hepi : Epi (S.g.f n) := (hdeg n).epi_g
  have hmono : Mono (S.f.f (n + 1)) := (hdeg (n + 1)).mono_f
  let x₂ := pullback.fst (S.g.f n) (S.X₃.iCycles n)
  let π := pullback.snd (S.g.f n) (S.X₃.iCycles n)
  have hπ : Epi π := inferInstance
  let x₃ := π ≫ S.X₃.iCycles n
  have hx₂ : x₂ ≫ S.g.f n = x₃ := pullback.condition
  have hx₃ : x₃ ≫ S.X₃.d n (n + 1) = 0 := by
    rw [assoc, HomologicalComplex.iCycles_d, comp_zero]
  have hz : (x₂ ≫ S.X₂.d n (n + 1)) ≫ S.g.f (n + 1) = 0 := by
    rw [assoc, ← S.g.comm, reassoc_of% hx₂, hx₃]
  have hmono' : Mono (S.map (HomologicalComplex.eval B (.up ℕ) (n + 1))).f := hmono
  let x₁ := (hdeg (n + 1)).exact.lift (x₂ ≫ S.X₂.d n (n + 1)) hz
  have hx₁ : x₁ ≫ S.f.f (n + 1) = x₂ ≫ S.X₂.d n (n + 1) := (hdeg (n + 1)).exact.lift_f _ hz
  have hx₁d : x₁ ≫ S.X₁.d (n + 1) (n + 1 + 1) = 0 := by
    have : Mono (S.f.f (n + 1 + 1)) := (hdeg (n + 1 + 1)).mono_f
    rw [← cancel_mono (S.f.f (n + 1 + 1)), assoc, ← S.f.comm, reassoc_of% hx₁, HomologicalComplex.d_comp_d, comp_zero,
      zero_comp]
  have hlift : S.X₃.liftCycles x₃ (n + 1) (by simp) hx₃ = π := by
    rw [← cancel_mono (S.X₃.iCycles n), HomologicalComplex.liftCycles_i]
  have hB := hS.δ_eq n (n + 1) (ComplexShape.up_rel_succ n) x₃ hx₃ x₂ hx₂ x₁ hx₁ (n + 1 + 1) (by simp)
  have hB' := hD.δ_eq n (n + 1) (ComplexShape.up_rel_succ n) (D.map x₃)
    (show D.map x₃ ≫ D.map (S.X₃.d n (n + 1)) = 0 by rw [← D.map_comp, hx₃, D.map_zero]) (D.map x₂)
    (show D.map x₂ ≫ D.map (S.g.f n) = D.map x₃ by rw [← D.map_comp, hx₂]) (D.map x₁)
    (show D.map x₁ ≫ D.map (S.f.f (n + 1)) = D.map x₂ ≫ D.map (S.X₂.d n (n + 1)) by
      rw [← D.map_comp, ← D.map_comp, hx₁]) (n + 1 + 1) (by simp)
  have e₁ := map_liftCycles_homologyπ D S.X₃ x₃ hx₃
  have e₂ := map_liftCycles_homologyπ D S.X₁ x₁ hx₁d
  have hep : Epi (D.map (S.X₃.liftCycles x₃ (n + 1) (by simp) hx₃ ≫ S.X₃.homologyπ n)) := by
    rw [hlift]
    infer_instance
  refine hep.left_cancellation _ _ ?_
  rw [reassoc_of% e₁, ← assoc, ← D.map_comp, assoc, hB, e₂]
  exact hB'.symm

/-- `K (Rᵖ F (X)) ≅ Rᵖ (F ⋙ K) (X)` is natural in `X`. -/
lemma rightDerivedPostIso_naturality {A : Type*} [Category* A] [Abelian A] [HasInjectiveResolutions A] (F : A ⥤ B)
    [F.Additive] {X X' : A} (I : InjectiveResolution X) (I' : InjectiveResolution X') (u : X ⟶ X') (p : ℕ) :
    D.map ((F.rightDerived p).map u) ≫ (rightDerivedPostIso (F := F) D I' p).hom =
      (rightDerivedPostIso (F := F) D I p).hom ≫ ((F ⋙ D).rightDerived p).map u := by
  obtain ⟨α, hα⟩ := exists_injectiveResolution_lift (I := I) I' u
  have h₁ : (F.rightDerived p).map u ≫ (I'.isoRightDerivedObj' F p).hom = (I.isoRightDerivedObj' F p).hom ≫
      HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map α) p :=
    InjectiveResolution.isoRightDerivedObj_hom_naturality u I I' α hα F p
  have h₂ : (I.isoRightDerivedObj' (F ⋙ D) p).inv ≫ ((F ⋙ D).rightDerived p).map u =
      HomologicalComplex.homologyMap (((F ⋙ D).mapHomologicalComplex _).map α) p ≫
        (I'.isoRightDerivedObj' (F ⋙ D) p).inv :=
    InjectiveResolution.isoRightDerivedObj_inv_naturality u I I' α hα (F ⋙ D) p
  have h₃ := mapHomologyIsoOfExact_homologyMap D ((F.mapHomologicalComplex (.up ℕ)).map α) p
  simp only [rightDerivedPostIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, assoc]
  rw [h₂, ← assoc, ← D.map_comp, h₁, D.map_comp, assoc]
  refine congrArg (D.map (I.isoRightDerivedObj' F p).hom ≫ ·) ?_
  refine (assoc _ _ _).symm.trans ((congrArg (· ≫ (I'.isoRightDerivedObj' (F ⋙ D) p).inv) h₃).trans (assoc _ _ _))

/-- `K (Rᵖ F (X)) ≅ Rᵖ (F ⋙ K) (X)` commutes with the connecting maps. -/
lemma rightDerivedPostIso_delta {A : Type*} [Category* A] [Abelian A] [HasInjectiveResolutions A] (F : A ⥤ B)
    [F.Additive] {S : ShortComplex A} (H : Horseshoe S) (n : ℕ) :
    D.map (H.delta F n) ≫ (rightDerivedPostIso (F := F) D H.J₁ (n + 1)).hom =
      (rightDerivedPostIso (F := F) D H.J₃ n).hom ≫ H.delta (F ⋙ D) n := by
  have hm := map_delta D (H.shortExact_mapSequence F) (H.shortExact_mapSequence (F ⋙ D)) n
  simp only [rightDerivedPostIso, Horseshoe.delta, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, assoc,
    Iso.inv_hom_id_assoc, Functor.map_comp]
  refine congrArg (D.map (H.J₃.isoRightDerivedObj' F n).hom ≫ ·) ?_
  have hi : D.map (H.J₁.isoRightDerivedObj' F (n + 1)).inv ≫ D.map (H.J₁.isoRightDerivedObj' F (n + 1)).hom = 𝟙 _ := by
    rw [← D.map_comp, Iso.inv_hom_id, D.map_id]
  rw [reassoc_of% hi]
  exact (assoc _ _ _).symm.trans ((congrArg (· ≫ (H.J₁.isoRightDerivedObj' (F ⋙ D) (n + 1)).inv) hm).trans
    (assoc _ _ _))

end CategoryTheory

namespace SGA.SGA1.ExposeXII.AnalyticGluing

open LocallyRingedSpace.Modules Stacks.Cohomology.RightDerivedDelta

variable {X Y : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))] [Y.Over (Spec (.of ℂ))]
  [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))] [IsSeparated (Y ↘ Spec (.of ℂ))]
  (f : X ⟶ Y) [f.IsOver (Spec (.of ℂ))]

local notation "pf" => LocallyRingedSpace.Modules.pushforward

/-- The map `θ_p`, in terms of the derived functors of `F ↦ (f_* F)^an`. -/
lemma relativeComparison_eq (F : X.toLocallyRingedSpace.Modules) (I : InjectiveResolution F) (p : ℕ) :
    relativeComparison f F p = (rightDerivedPostIso (F := pf f.toLRSHom) (modulesAn Y) I p).hom ≫
      derivedComparison (relativeNatTrans f) I (I.isExactUnder (modulesAn X)) (𝟙 _) p := by
  have h₀ : relativeComparison f F p = (rightDerivedPostIso (F := pf f.toLRSHom) (modulesAn Y)
      (injectiveResolution F) p).hom ≫ relativeMap f F p := by
    simp only [rightDerivedPostIso, derivedComparison, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
      Category.assoc, Iso.inv_hom_id_assoc, relativeComparison, derivedBaseChange, derivedBaseChangeOf,
      mapRightDerivedIso, baseChangeComplexMap, HomologicalComplex.homologyMap_comp]
    symm
    refine (Category.assoc _ _ _).symm.trans ?_
    exact congrArg (_ ≫ ·) (Category.assoc _ _ _).symm
  have hn := rightDerivedPostIso_naturality (modulesAn Y) (pf f.toLRSHom) (injectiveResolution F) I (𝟙 F) p
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.comp_id] at hn
  rw [h₀, relativeMap_eq f I, hn]

/-- XII.4.1: the maps `θ_p` are natural. -/
theorem relativeComparison_naturality {F G : X.toLocallyRingedSpace.Modules} (u : F ⟶ G) (p : ℕ) :
    (modulesAn Y).map (((pf f.toLRSHom).rightDerived p).map u) ≫ relativeComparison f G p =
      relativeComparison f F p ≫ ((pf (analyticMap f)).rightDerived p).map ((modulesAn X).map u) := by
  let I := injectiveResolution F
  let I' := injectiveResolution G
  have h₁ := rightDerivedPostIso_naturality (modulesAn Y) (pf f.toLRSHom) I I' u p
  have h₂ := derivedComparison_square (relativeNatTrans f) I (I.isExactUnder (modulesAn X)) I'
    (I'.isExactUnder (modulesAn X)) u p
  rw [relativeComparison_eq f G I', relativeComparison_eq f F I, Category.assoc, ← h₂, ← Category.assoc, h₁,
    Category.assoc]

/-- XII.4.1: the maps `θ_p` commute with the connecting maps of a short exact sequence of modules. The connecting maps are
computed with injective resolutions `H` and `H'` of the sequence and of its analytification. -/
theorem relativeComparison_delta {S : ShortComplex X.toLocallyRingedSpace.Modules} (hS : S.ShortExact)
    (H : Horseshoe S) (H' : Horseshoe (S.map (modulesAn X))) (n : ℕ) :
    (modulesAn Y).map (H.delta (pf f.toLRSHom) n) ≫ relativeComparison f S.X₁ (n + 1) =
      relativeComparison f S.X₃ n ≫ H'.delta (pf (analyticMap f)) n := by
  have hep : Epi S.g := hS.epi_g
  have hep' : Epi ((modulesAn X).map S.g) := inferInstance
  have h₁ := rightDerivedPostIso_delta (modulesAn Y) (pf f.toLRSHom) H n
  have h₂ := derivedComparison_delta (relativeNatTrans f) H (H.J₁.isExactUnder (modulesAn X))
    (H.J₂.isExactUnder (modulesAn X)) (H.J₃.isExactUnder (modulesAn X)) H' n
  rw [relativeComparison_eq f S.X₁ H.J₁, relativeComparison_eq f S.X₃ H.J₃]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ((Category.assoc _ _ _).trans ?_))
  exact (congrArg (_ ≫ ·) h₂.symm).trans (Category.assoc _ _ _).symm

end SGA.SGA1.ExposeXII.AnalyticGluing
