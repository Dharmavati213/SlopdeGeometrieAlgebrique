/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import SGA.Foundations.Etale.BoundedSite
import SGA.Foundations.Etale.EtaleModules
import StacksFrontier.AlgebraicGeometry.Etale.FShriekCompSeparated
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BoundedSiteBaseChangeRestriction
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModules
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.FiniteLocallyConstantLimitCategory
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ModuleTensor.ProjectionFormulaBaseChange

/-!
# Inverse images on mathlib's small étale site and on the bounded small étale site

Stacks proves that restriction of sheaves from mathlib's small étale site to the bounded small
étale site of a big étale site commutes with inverse images, naturally in the sheaf
(`SmallEtale.restrictionPullbackBaseChangeIso`). This file shows that these isomorphisms are
compatible with the composition isomorphisms `(f ≫ g)^* ≅ g^* ⋙ f^*` of inverse images on the two
sites (`Scheme.boundedSiteInverseImageIso_comp`). It is proved for the right adjoints, where every
map is the restriction along a canonical isomorphism of fibre products, and carried to the left
adjoints by a general lemma on mates (`CategoryTheory.Adjunction.map_comp_leftAdjointCompIso`).
-/

universe u

open CategoryTheory Limits Opposite Functor

namespace CategoryTheory.Adjunction

variable {S T U S' T' U' : Type*} [Category* S] [Category* T] [Category* U] [Category* S']
  [Category* T'] [Category* U'] {f : T ⥤ S} {g : U ⥤ T} {h : U ⥤ S} {f' : T' ⥤ S'} {g' : U' ⥤ T'}
  {h' : U' ⥤ S'} {Lf : S ⥤ T} {Lg : T ⥤ U} {Lh : S ⥤ U} {Lf' : S' ⥤ T'} {Lg' : T' ⥤ U'}
  {Lh' : S' ⥤ U'} (af : Lf ⊣ f) (ag : Lg ⊣ g) (ah : Lh ⊣ h) (af' : Lf' ⊣ f') (ag' : Lg' ⊣ g')
  (ah' : Lh' ⊣ h') {RS : S ⥤ S'} {RT : T ⥤ T'} {RU : U ⥤ U'} (e : g ⋙ f ≅ h) (e' : g' ⋙ f' ≅ h')
  (Φf : TwoSquare RS Lf Lf' RT) (Φg : TwoSquare RT Lg Lg' RU) (Φh : TwoSquare RS Lh Lh' RU)

/-- The isomorphism `Lf ⋙ Lg ≅ Lh` of left adjoints deduced from `g ⋙ f ≅ h` is compatible with the
units. -/
theorem unit_leftAdjointCompIso (K : S) :
    af.unit.app K ≫ f.map (ag.unit.app (Lf.obj K)) ≫
        f.map (g.map ((leftAdjointCompIso af ag ah e).hom.app K)) =
      ah.unit.app K ≫ e.inv.app (Lh.obj K) := by
  have h := unit_conjugateEquiv ah (af.comp ag) (leftAdjointCompIso af ag ah e).hom K
  have h' : conjugateEquiv ah (af.comp ag) (leftAdjointCompIso af ag ah e).hom = e.inv := by
    rw [leftAdjointCompIso_hom]
    simp [leftAdjointCompNatTrans]
  rw [h'] at h
  simpa using h.symm

/-- Let `RS`, `RT`, `RU` be functors between two triples of categories, `f, g, h` and `f', g', h'`
right adjoints on the two sides, with `g ⋙ f ≅ h` and `g' ⋙ f' ≅ h'`. If the mates of `Φf`, `Φg`,
`Φh` are compatible with these isomorphisms, then `Φf`, `Φg`, `Φh` are compatible with the
isomorphisms `Lf ⋙ Lg ≅ Lh` and `Lf' ⋙ Lg' ≅ Lh'` of left adjoints. -/
theorem map_comp_leftAdjointCompIso
    (H : ∀ N : U, RS.map (e.hom.app N) ≫ (mateEquiv ah ah' Φh).natTrans.app N =
      (mateEquiv af af' Φf).natTrans.app (g.obj N) ≫
        f'.map ((mateEquiv ag ag' Φg).natTrans.app N) ≫ e'.hom.app (RU.obj N)) (K : S) :
    Lg'.map (Φf.natTrans.app K) ≫ Φg.natTrans.app (Lf.obj K) ≫
        RU.map ((leftAdjointCompIso af ag ah e).hom.app K) =
      (leftAdjointCompIso af' ag' ah' e').hom.app (RS.obj K) ≫ Φh.natTrans.app K := by
  have hf (K : S) : af'.unit.app (RS.obj K) ≫ f'.map (Φf.natTrans.app K) =
      RS.map (af.unit.app K) ≫ (mateEquiv af af' Φf).natTrans.app (Lf.obj K) :=
    (unit_mateEquiv af af' Φf K).symm
  have hg (M : T) : ag'.unit.app (RT.obj M) ≫ g'.map (Φg.natTrans.app M) =
      RT.map (ag.unit.app M) ≫ (mateEquiv ag ag' Φg).natTrans.app (Lg.obj M) :=
    (unit_mateEquiv ag ag' Φg M).symm
  have hh : ah'.unit.app (RS.obj K) ≫ h'.map (Φh.natTrans.app K) =
      RS.map (ah.unit.app K) ≫ (mateEquiv ah ah' Φh).natTrans.app (Lh.obj K) :=
    (unit_mateEquiv ah ah' Φh K).symm
  have hu := unit_leftAdjointCompIso af ag ah e K
  have hu' := unit_leftAdjointCompIso af' ag' ah' e' (RS.obj K)
  let σf := (mateEquiv af af' Φf).natTrans
  let σg := (mateEquiv ag ag' Φg).natTrans
  let γ := (leftAdjointCompIso af ag ah e).hom.app K
  -- the transpose of the left-hand side
  have hL : af'.unit.app (RS.obj K) ≫ f'.map (ag'.unit.app (Lf'.obj (RS.obj K))) ≫
      f'.map (g'.map (Lg'.map (Φf.natTrans.app K) ≫ Φg.natTrans.app (Lf.obj K) ≫ RU.map γ)) =
      RS.map (ah.unit.app K) ≫ RS.map (e.inv.app (Lh.obj K)) ≫ σf.app (g.obj (Lh.obj K)) ≫
        f'.map (σg.app (Lh.obj K)) := by
    have h₁ : ag'.unit.app (Lf'.obj (RS.obj K)) ≫ g'.map (Lg'.map (Φf.natTrans.app K)) =
        Φf.natTrans.app K ≫ ag'.unit.app (RT.obj (Lf.obj K)) :=
      (ag'.unit.naturality (Φf.natTrans.app K)).symm
    have h₂ : σg.app (Lg.obj (Lf.obj K)) ≫ g'.map (RU.map γ) =
        RT.map (g.map γ) ≫ σg.app (Lh.obj K) := (σg.naturality γ).symm
    have h₃ : σf.app (Lf.obj K) ≫ f'.map (RT.map (ag.unit.app (Lf.obj K) ≫ g.map γ)) =
        RS.map (f.map (ag.unit.app (Lf.obj K) ≫ g.map γ)) ≫ σf.app (g.obj (Lh.obj K)) :=
      (σf.naturality _).symm
    calc _ = af'.unit.app (RS.obj K) ≫ f'.map (Φf.natTrans.app K) ≫
          f'.map (ag'.unit.app (RT.obj (Lf.obj K)) ≫ g'.map (Φg.natTrans.app (Lf.obj K)) ≫
            g'.map (RU.map γ)) := by
          rw [← f'.map_comp, ← f'.map_comp, g'.map_comp, g'.map_comp,
            ← Category.assoc (ag'.unit.app _), h₁, Category.assoc]
      _ = RS.map (af.unit.app K) ≫ σf.app (Lf.obj K) ≫
          f'.map (RT.map (ag.unit.app (Lf.obj K) ≫ g.map γ) ≫ σg.app (Lh.obj K)) := by
          rw [← Category.assoc (af'.unit.app _), hf, ← Category.assoc (ag'.unit.app _), hg,
            Category.assoc, Category.assoc]
          congr 3
          erw [h₂]
          rw [RT.map_comp, Category.assoc]
      _ = RS.map (af.unit.app K ≫ f.map (ag.unit.app (Lf.obj K) ≫ g.map γ)) ≫
          σf.app (g.obj (Lh.obj K)) ≫ f'.map (σg.app (Lh.obj K)) := by
          rw [f'.map_comp, ← Category.assoc (σf.app _), h₃, RS.map_comp, Category.assoc,
            Category.assoc]
      _ = _ := by
          rw [f.map_comp, hu, RS.map_comp, Category.assoc]
  have hR : af'.unit.app (RS.obj K) ≫ f'.map (ag'.unit.app (Lf'.obj (RS.obj K))) ≫
      f'.map (g'.map ((leftAdjointCompIso af' ag' ah' e').hom.app (RS.obj K) ≫
        Φh.natTrans.app K)) =
      RS.map (ah.unit.app K) ≫ (mateEquiv ah ah' Φh).natTrans.app (Lh.obj K) ≫
        e'.inv.app (RU.obj (Lh.obj K)) := by
    have h₁ : e'.inv.app (Lh'.obj (RS.obj K)) ≫ f'.map (g'.map (Φh.natTrans.app K)) =
        h'.map (Φh.natTrans.app K) ≫ e'.inv.app (RU.obj (Lh.obj K)) :=
      (e'.inv.naturality (Φh.natTrans.app K)).symm
    rw [g'.map_comp, f'.map_comp, ← Category.assoc (f'.map (ag'.unit.app _)), ← Category.assoc,
      hu', Category.assoc, h₁, ← Category.assoc, hh, Category.assoc]
  apply ((af'.comp ag').homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  simp only [Adjunction.comp_unit_app, Functor.comp_map, Category.assoc]
  rw [hL, hR]
  have H' := H (Lh.obj K)
  have key : σf.app (g.obj (Lh.obj K)) ≫ f'.map (σg.app (Lh.obj K)) =
      RS.map (e.hom.app (Lh.obj K)) ≫ (mateEquiv ah ah' Φh).natTrans.app (Lh.obj K) ≫
        e'.inv.app (RU.obj (Lh.obj K)) := by
    have h := congrArg (fun t ↦ t ≫ e'.inv.app (RU.obj (Lh.obj K))) H'
    simp only [Category.assoc] at h
    have hi : e'.hom.app (RU.obj (Lh.obj K)) ≫ e'.inv.app (RU.obj (Lh.obj K)) = 𝟙 _ :=
      e'.hom_inv_id_app _
    rw [hi] at h
    erw [Category.comp_id] at h
    exact h.symm
  have hi : RS.map (e.inv.app (Lh.obj K)) ≫ RS.map (e.hom.app (Lh.obj K)) = 𝟙 _ := by
    rw [← RS.map_comp, e.inv_hom_id_app, RS.map_id]
  rw [key, ← Category.assoc (RS.map (e.inv.app _)), hi, Category.id_comp]

end CategoryTheory.Adjunction

open Stacks.EtaleCohomology

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) {X Y Z : B.Scheme} (a : X ⟶ Y) (b : Y ⟶ Z)

private theorem comp_aux₁ {C : Type*} [Category* C] {A₁ A₂ A₃ A₄ A₅ A₆ : C} {i : A₁ ⟶ A₂}
    {m : A₂ ⟶ A₃} {p : A₃ ⟶ A₄} {q : A₄ ⟶ A₅} {r : A₂ ⟶ A₆} {s : A₆ ⟶ A₄} {x : A₁ ⟶ A₆}
    {y : A₆ ⟶ A₅} (h₁ : m ≫ p = r ≫ s) (h₂ : i ≫ r = x) (h₃ : s ≫ q = y) :
    ((i ≫ m) ≫ p) ≫ q = x ≫ y := by
  rw [Category.assoc i, h₁, Category.assoc, Category.assoc, h₃, ← Category.assoc, h₂]

private theorem comp_aux₂ {C : Type*} [Category* C] {A₁ A₂ A₃ A₄ A₅ A₆ : C} {k : A₁ ⟶ A₂}
    {i : A₂ ⟶ A₃} {q : A₃ ⟶ A₄} {p₁ : A₄ ⟶ A₅} {p₂ : A₅ ⟶ A₆} {r : A₃ ⟶ A₆} {s : A₂ ⟶ A₆}
    {z : A₁ ⟶ A₆} (h₁ : q ≫ p₁ ≫ p₂ = r) (h₂ : i ≫ r = s) (h₃ : k ≫ s = z) :
    ((k ≫ i ≫ q) ≫ p₁) ≫ p₂ = z := by
  rw [Category.assoc, Category.assoc, Category.assoc, h₁, h₂, h₃]

/-- The comparison of base changes on the two sites is compatible with the first projections. -/
theorem toEtaleSiteBaseChangeIso_left_fst {S T : B.Scheme} (f : T ⟶ S)
    (V : SmallEtale B S.obj S.property) :
    ((toEtaleSiteBaseChangeIso B f).hom.app V).left ≫
        pullback.fst ((toEtaleSite B S.obj S.property).obj V).hom (B.inclusion.map f) =
      B.inclusion.map (pullback.fst V.obj.hom f) :=
  PreservesPullback.iso_hom_fst B.inclusion V.obj.hom f

/-- The comparison of base changes on the two sites is compatible with composition of morphisms of
schemes. -/
theorem toEtaleSiteBaseChangeIso_comp (V : SmallEtale B Z.obj Z.property) :
    (toEtaleSiteBaseChangeIso B a).hom.app ((AlgebraicGeometry.smallEtaleBaseChange B b).obj V) ≫
        (Stacks.EtaleCohomology.smallEtaleBaseChange (B.inclusion.map a)).map
          ((toEtaleSiteBaseChangeIso B b).hom.app V) =
      (toEtaleSite B X.obj X.property).map
          ((smallEtaleBaseChange_compIso B X Y Z a b).val.hom.app V) ≫
        (toEtaleSiteBaseChangeIso B (a ≫ b)).hom.app V ≫
        (smallEtaleBaseChangeComp' (B.inclusion.map a) (B.inclusion.map b)
          (B.inclusion.map (a ≫ b)) (B.inclusion.map_comp a b)).hom.app
            ((toEtaleSite B Z.obj Z.property).obj V) := by
  refine smallEtaleBaseChange_hom_ext (B.inclusion.map a) (pullback.hom_ext ?_ ?_)
  · have h₁ := toEtaleSiteBaseChangeIso_left_fst B a
      ((AlgebraicGeometry.smallEtaleBaseChange B b).obj V)
    have h₂ := toEtaleSiteBaseChangeIso_left_fst B b V
    have h₃ := toEtaleSiteBaseChangeIso_left_fst B (a ≫ b) V
    have h₄ := smallEtaleBaseChange_map_left_fst (B.inclusion.map a)
      ((toEtaleSiteBaseChangeIso B b).hom.app V)
    have h₅ := smallEtaleBaseChangeComp'_fst_fst (B.inclusion.map a) (B.inclusion.map b)
      (B.inclusion.map (a ≫ b)) (B.inclusion.map_comp a b) ((toEtaleSite B Z.obj Z.property).obj V)
    have h₆ : B.inclusion.map
        ((smallEtaleBaseChange_compIso B X Y Z a b).val.hom.app V).hom.left ≫
          B.inclusion.map (pullback.fst V.obj.hom (a ≫ b)) =
        B.inclusion.map (pullback.fst ((AlgebraicGeometry.smallEtaleBaseChange B b).obj V).obj.hom
          a) ≫ B.inclusion.map (pullback.fst V.obj.hom b) :=
      (B.inclusion.map_comp _ _).symm.trans ((congrArg B.inclusion.map
        (smallEtaleBaseChange_compIso_hom_app_left_fst B a b V)).trans (B.inclusion.map_comp _ _))
    exact (comp_aux₁ h₄ h₁ h₂).trans (comp_aux₂ h₅ h₃ h₆).symm
  · refine (Category.assoc _ _ _).trans ?_
    refine (smallEtaleBaseChange_fst_snd (B.inclusion.map a) (B.inclusion.map b) _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact (smallEtaleBaseChange_fst_snd (B.inclusion.map a) (B.inclusion.map b) _).symm

variable (A : Type (u + 2)) [Category.{u + 1} A]

/-- The comparison of direct images on the two sites is restriction along the comparison of base
changes. -/
theorem toEtaleSitePushforwardBaseChangeIso_hom_app {S T : B.Scheme} (f : T ⟶ S)
    (N : Sheaf T.obj.smallEtaleTopology A) (V : SmallEtale B S.obj S.property) :
    ((toEtaleSitePushforwardBaseChangeIso B f A).hom.app N).hom.app (op V) =
      N.obj.map ((toEtaleSiteBaseChangeIso B f).hom.app V).op := by
  refine (congrArg (fun t ↦ t ≫ _) ((Category.id_comp _).trans (N.obj.map_id _))).trans ?_
  refine (Category.id_comp _).trans ?_
  refine (congrArg (fun t ↦ _ ≫ t) ((Category.comp_id _).trans (N.obj.map_id _))).trans ?_
  exact Category.comp_id _

/-- The isomorphism `(f ≫ g)_* ≅ g_* f_*` is restriction along the comparison of base changes. -/
theorem smallEtalePushforwardComp'_hom_app_app {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (fg : X ⟶ Z) (hfg : fg = f ≫ g) (N : Sheaf X.smallEtaleTopology A) (U : Z.Etale) :
    ((smallEtalePushforwardComp' f g fg hfg A).hom.app N).hom.app (op U) =
      N.obj.map ((smallEtaleBaseChangeComp' f g fg hfg).hom.app U).op :=
  Category.id_comp _

/-- The comparison of direct images on the two sites is compatible with composition. -/
theorem toEtaleSitePushforwardBaseChangeIso_comp (N : Sheaf X.obj.smallEtaleTopology A) :
    ((toEtaleSite B Z.obj Z.property).sheafPushforwardContinuous A
        (topology B Z.obj Z.property) Z.obj.smallEtaleTopology).map
          ((smallEtalePushforwardComp' (B.inclusion.map a) (B.inclusion.map b)
            (B.inclusion.map (a ≫ b)) (B.inclusion.map_comp a b) A).hom.app N) ≫
        (toEtaleSitePushforwardBaseChangeIso B (a ≫ b) A).hom.app N =
      (toEtaleSitePushforwardBaseChangeIso B b A).hom.app
          ((smallEtalePushforward (B.inclusion.map a) A).obj N) ≫
        ((AlgebraicGeometry.smallEtaleBaseChange B b).sheafPushforwardContinuous A
          (topology B Z.obj Z.property) (topology B Y.obj Y.property)).map
            ((toEtaleSitePushforwardBaseChangeIso B a A).hom.app N) ≫
        (Functor.sheafPushforwardContinuousComp' (smallEtaleBaseChange_compIso B X Y Z a b).val
          A _ _ _).hom.app (((toEtaleSite B X.obj X.property).sheafPushforwardContinuous A
            (topology B X.obj X.property) X.obj.smallEtaleTopology).obj N) := by
  refine Sheaf.hom_ext (NatTrans.ext (funext fun V ↦ ?_))
  obtain ⟨V⟩ := V
  have h₁ := smallEtalePushforwardComp'_hom_app_app A (B.inclusion.map a) (B.inclusion.map b)
    (B.inclusion.map (a ≫ b)) (B.inclusion.map_comp a b) N
    ((toEtaleSite B Z.obj Z.property).obj V)
  have h₂ := toEtaleSitePushforwardBaseChangeIso_hom_app B A (a ≫ b) N V
  have h₃ := toEtaleSitePushforwardBaseChangeIso_hom_app B A b
    ((smallEtalePushforward (B.inclusion.map a) A).obj N) V
  have h₄ := toEtaleSitePushforwardBaseChangeIso_hom_app B A a N
    ((AlgebraicGeometry.smallEtaleBaseChange B b).obj V)
  let e := (smallEtaleBaseChange_compIso B X Y Z a b).val
  have hi : (toEtaleSite B X.obj X.property).map (e.inv.app V) ≫
      (toEtaleSite B X.obj X.property).map (e.hom.app V) = 𝟙 _ := by
    rw [← Functor.map_comp, e.inv_hom_id_app, CategoryTheory.Functor.map_id]
  have hs := toEtaleSiteBaseChangeIso_comp B a b V
  have hs' : (toEtaleSite B X.obj X.property).map (e.inv.app V) ≫
      (toEtaleSiteBaseChangeIso B a).hom.app ((AlgebraicGeometry.smallEtaleBaseChange B b).obj V) ≫
        (Stacks.EtaleCohomology.smallEtaleBaseChange (B.inclusion.map a)).map
          ((toEtaleSiteBaseChangeIso B b).hom.app V) =
      (toEtaleSiteBaseChangeIso B (a ≫ b)).hom.app V ≫
        (smallEtaleBaseChangeComp' (B.inclusion.map a) (B.inclusion.map b)
          (B.inclusion.map (a ≫ b)) (B.inclusion.map_comp a b)).hom.app
            ((toEtaleSite B Z.obj Z.property).obj V) :=
    (congrArg (fun t ↦ (toEtaleSite B X.obj X.property).map (e.inv.app V) ≫ t) hs).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (fun t ↦ t ≫ _) hi).trans
        (Category.id_comp _)))
  have hN := congrArg (fun t ↦ N.obj.map t.op) hs'
  simp only [op_comp, Functor.map_comp] at hN
  refine (congrArg₂ (fun s t ↦ s ≫ t) h₁ h₂).trans (hN.symm.trans ?_)
  refine (Category.assoc _ _ _).trans ?_
  refine congrArg₂ (fun s t ↦ s ≫ t) h₃.symm (congrArg₂ (fun s t ↦ s ≫ t) h₄.symm ?_)
  exact (Category.id_comp _).symm

end AlgebraicGeometry.SmallEtale

namespace AlgebraicGeometry.Scheme

variable (Λ : Type (u + 1)) [CommRing Λ]

/-- `Λ`-modules have limits of size `u`; the instance at the universe needed here. -/
local instance hasLimitsOfSize_moduleCat_succ : HasLimitsOfSize.{u, u} (ModuleCat.{u + 1} Λ) :=
  ModuleCat.hasLimitsOfSize.{u, u, u + 1}

/-- Inverse image of sheaves of `Λ`-modules commutes with restriction to the bounded small étale
site, naturally in the sheaf. -/
noncomputable def boundedSiteInverseImageIso (B : BigEtaleSite.{u}) {S T : B.Scheme} (f : T ⟶ S) :
    etaleModuleToBoundedSite.{u, u + 1} Λ B S.property ⋙
        (AlgebraicGeometry.smallEtaleBaseChange B f).sheafPullback (ModuleCat.{u + 1} Λ)
          (SmallEtale.topology B S.obj S.property) (SmallEtale.topology B T.obj T.property) ≅
      etaleModuleInverseImage.{u, u + 1} Λ (B.inclusion.map f) ⋙
        etaleModuleToBoundedSite.{u, u + 1} Λ B T.property :=
  SmallEtale.restrictionPullbackBaseChangeIso B (ModuleCat.{u + 1} Λ) f
    (etaleModuleInverseImageAdj.{u, u + 1} Λ (B.inclusion.map f))
    (Functor.sheafAdjunctionContinuous (AlgebraicGeometry.smallEtaleBaseChange B f)
      (ModuleCat.{u + 1} Λ) (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property))

/-- The isomorphisms `boundedSiteInverseImageIso` are compatible with the composition
isomorphisms of inverse images on the two sites. -/
theorem boundedSiteInverseImageIso_comp (B : BigEtaleSite.{u}) {X Y Z : B.Scheme} (a : X ⟶ Y)
    (b : Y ⟶ Z) (K : EtaleModules.{u, u + 1} Λ Z.obj) :
    (smallEtaleSheafPullback B (ModuleCat.{u + 1} Λ) a).map
          ((boundedSiteInverseImageIso Λ B b).hom.app K) ≫
        (boundedSiteInverseImageIso Λ B a).hom.app _ ≫
        (etaleModuleToBoundedSite.{u, u + 1} Λ B X.property).map
          ((etaleModuleInverseImageCompIso'.{u, u + 1} Λ (B.inclusion.map a) (B.inclusion.map b)
            (B.inclusion.map (a ≫ b)) (B.inclusion.map_comp a b)).inv.app K) =
      (smallEtaleSheafPullbackCompIso B X Y Z a b (ModuleCat.{u + 1} Λ)).hom.app _ ≫
        (boundedSiteInverseImageIso Λ B (a ≫ b)).hom.app K := by
  refine Adjunction.map_comp_leftAdjointCompIso
    (etaleModuleInverseImageAdj.{u, u + 1} Λ (B.inclusion.map b))
    (etaleModuleInverseImageAdj.{u, u + 1} Λ (B.inclusion.map a))
    (etaleModuleInverseImageAdj.{u, u + 1} Λ (B.inclusion.map (a ≫ b)))
    (Functor.sheafAdjunctionContinuous (AlgebraicGeometry.smallEtaleBaseChange B b)
      (ModuleCat.{u + 1} Λ) _ _)
    (Functor.sheafAdjunctionContinuous (AlgebraicGeometry.smallEtaleBaseChange B a)
      (ModuleCat.{u + 1} Λ) _ _)
    (Functor.sheafAdjunctionContinuous (AlgebraicGeometry.smallEtaleBaseChange B (a ≫ b))
      (ModuleCat.{u + 1} Λ) _ _) _ _ _ _ _ (fun N ↦ ?_) K
  have hm {S T : B.Scheme} (f : T ⟶ S) := SmallEtale.mateEquiv_restrictionPullbackBaseChange B
    (ModuleCat.{u + 1} Λ) f (etaleModuleInverseImageAdj.{u, u + 1} Λ (B.inclusion.map f))
    (Functor.sheafAdjunctionContinuous (AlgebraicGeometry.smallEtaleBaseChange B f)
      (ModuleCat.{u + 1} Λ) (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property))
  have hma (N) := congrArg (fun t ↦ NatTrans.app t N) (hm a)
  have hmb (N) := congrArg (fun t ↦ NatTrans.app t N) (hm b)
  have hmh (N) := congrArg (fun t ↦ NatTrans.app t N) (hm (a ≫ b))
  have h := SmallEtale.toEtaleSitePushforwardBaseChangeIso_comp B a b (ModuleCat.{u + 1} Λ) N
  refine (congrArg (fun t ↦ _ ≫ t) (hmh N)).trans (h.trans ?_)
  refine congrArg₂ (fun s t ↦ s ≫ t) (hmb _).symm ?_
  exact congrArg (fun t ↦ ((AlgebraicGeometry.smallEtaleBaseChange B b).sheafPushforwardContinuous
    (ModuleCat.{u + 1} Λ) (SmallEtale.topology B Z.obj Z.property)
    (SmallEtale.topology B Y.obj Y.property)).map t ≫ _) (hma N).symm

/-- `boundedSiteInverseImageIso_comp` with the composite named. -/
theorem boundedSiteInverseImageIso_comp' (B : BigEtaleSite.{u}) {X Y Z : B.Scheme} (a : X ⟶ Y)
    (b : Y ⟶ Z) (h : X ⟶ Z) (e : a ≫ b = h) (e' : B.inclusion.map h = B.inclusion.map a ≫
      B.inclusion.map b) (K : EtaleModules.{u, u + 1} Λ Z.obj) :
    (smallEtaleSheafPullback B (ModuleCat.{u + 1} Λ) a).map
          ((boundedSiteInverseImageIso Λ B b).hom.app K) ≫
        (boundedSiteInverseImageIso Λ B a).hom.app _ ≫
        (etaleModuleToBoundedSite.{u, u + 1} Λ B X.property).map
          ((etaleModuleInverseImageCompIso'.{u, u + 1} Λ (B.inclusion.map a) (B.inclusion.map b)
            (B.inclusion.map h) e').inv.app K) =
      ((smallEtaleSheafPullbackCompIso B X Y Z a b (ModuleCat.{u + 1} Λ)).app _ ≪≫
        eqToIso (congrArg (fun f : X ⟶ Z ↦
          ((AlgebraicGeometry.smallEtaleBaseChange B f).sheafPullback (ModuleCat.{u + 1} Λ)
            (SmallEtale.topology B Z.obj Z.property) (SmallEtale.topology B X.obj X.property)).obj
              ((etaleModuleToBoundedSite.{u, u + 1} Λ B Z.property).obj K)) e)).hom ≫
        (boundedSiteInverseImageIso Λ B h).hom.app K := by
  subst e
  refine (boundedSiteInverseImageIso_comp Λ B a b K).trans ?_
  exact congrArg (fun t ↦ t ≫ _) (Category.comp_id _).symm

end AlgebraicGeometry.Scheme
