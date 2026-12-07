/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import SGA.Foundations.Cohomology.DerivedBaseChange
import SGA.Foundations.Cohomology.DerivedComparison
import StacksFrontier.Algebra.Homology.RightDerivedCoEdge

/-!
# The base change maps on derived functors, in terms of edge maps

Let `E : A ⥤ A'` and `D : B ⥤ B'` be exact functors with right adjoints `R` and `S`. Let `F : A ⥤ B` and
`G : A' ⥤ B'` be additive functors and `σ : R ⋙ F ≅ G ⋙ S`. By adjunction, `σ` gives maps
`D (F X) ⟶ G (E X)`, and these give maps `θ_p : D (Rᵖ F (X)) ⟶ Rᵖ G (E X)` (`derivedBaseChange`).

`homEquiv_derivedBaseChange`: the map `Rᵖ F (X) ⟶ S (Rᵖ G (E X))` that corresponds to `θ_p` by adjunction
is the composite

`Rᵖ F (X) ⟶ Rᵖ F (R E X) ⟶ Rᵖ (R ⋙ F) (E X) ≅ Rᵖ (G ⋙ S) (E X) ⟶ S (Rᵖ G (E X))`

of the unit, of the first edge map of the Leray spectral sequence of `(R, F)`, and of the second edge map
of the Leray spectral sequence of `(G, S)`. The edge maps are those of the Stacks library (`RightDerivedEdge.edge` and
`RightDerivedCoEdge.secondEdge`).
-/

noncomputable section

open CategoryTheory Limits

namespace CategoryTheory

open Stacks.Cohomology Stacks.Cohomology.RightDerivedCoEdge

section Homology

variable {B B' : Type*} [Category* B] [Abelian B] [Category* B'] [Abelian B'] (D : B ⥤ B') [D.Additive]
  [PreservesFiniteLimits D] [PreservesFiniteColimits D] (K : CochainComplex B ℕ) (p : ℕ)

/-- The isomorphism `D (Hᵖ K) ≅ Hᵖ (D K)` of an exact functor, on cycles. -/
lemma map_homologyπ_comp_mapHomologyIsoOfExact :
    D.map (K.homologyπ p) ≫ (mapHomologyIsoOfExact D K p).hom =
      mapCycles D K p ≫ ((D.mapHomologicalComplex (.up ℕ)).obj K).homologyπ p := by
  let h := (K.sc p).leftHomologyData
  let DK := (D.mapHomologicalComplex (.up ℕ)).obj K
  let ci : K.cycles p ≅ h.K := h.cyclesIso
  let hi : K.homology p ≅ h.H := h.homologyIso
  let ci' : DK.cycles p ≅ D.obj h.K := (h.map D).cyclesIso
  let hi' : DK.homology p ≅ D.obj h.H := (h.map D).homologyIso
  have a : K.homologyπ p ≫ hi.hom = ci.hom ≫ h.π := h.homologyπ_comp_homologyIso_hom
  have b : DK.homologyπ p ≫ hi'.hom = ci'.hom ≫ D.map h.π := (h.map D).homologyπ_comp_homologyIso_hom
  have c : ci.hom ≫ h.i = K.iCycles p := h.cyclesIso_hom_comp_i
  have d : ci'.hom ≫ D.map h.i = DK.iCycles p := (h.map D).cyclesIso_hom_comp_i
  have e : (mapHomologyIsoOfExact D K p).inv = hi'.hom ≫ D.map hi.inv :=
    congrArg Iso.hom (h.mapHomologyIso_eq D)
  have e₃ : mapCycles D K p ≫ ci'.hom = D.map ci.hom := by
    have hmono : Mono (D.map h.i) := inferInstance
    rw [← cancel_mono (D.map h.i), Category.assoc, ← D.map_comp, c, d]
    exact mapCycles_i D K p
  rw [← cancel_mono (mapHomologyIsoOfExact D K p).inv, Category.assoc, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, e, reassoc_of% b, reassoc_of% e₃, ← D.map_comp, ← D.map_comp, ← reassoc_of% a,
    Iso.hom_inv_id, Category.comp_id]

variable {D} {S : B' ⥤ B} [S.Additive] [PreservesFiniteLimits S] (adj : D ⊣ S)

/-- The unit of an adjunction, on complexes. -/
def unitComplexMap : K ⟶ (S.mapHomologicalComplex (.up ℕ)).obj ((D.mapHomologicalComplex (.up ℕ)).obj K) where
  f n := adj.unit.app (K.X n)
  comm' i j _ := (adj.unit.naturality (K.d i j)).symm

/-- The unit of an adjunction, on the cohomology of a complex. -/
lemma unit_homology :
    adj.unit.app (K.homology p) ≫ S.map (mapHomologyIsoOfExact D K p).hom =
      HomologicalComplex.homologyMap (unitComplexMap K adj) p ≫
        homologyToMapHomology S ((D.mapHomologicalComplex (.up ℕ)).obj K) p := by
  have hcyc : adj.unit.app (K.cycles p) ≫ S.map (mapCycles D K p) ≫
      mapCycles S ((D.mapHomologicalComplex (.up ℕ)).obj K) p =
        HomologicalComplex.cyclesMap (unitComplexMap K adj) p := by
    rw [← cancel_mono (HomologicalComplex.iCycles _ p), Category.assoc, Category.assoc, mapCycles_i,
      HomologicalComplex.cyclesMap_i, ← S.map_comp, mapCycles_i]
    exact adj.unit_naturality (K.iCycles p)
  have hu : K.homologyπ p ≫ adj.unit.app (K.homology p) =
      adj.unit.app (K.cycles p) ≫ S.map (D.map (K.homologyπ p)) := adj.unit.naturality (K.homologyπ p)
  rw [← cancel_epi (K.homologyπ p), HomologicalComplex.homologyπ_naturality_assoc, ← hcyc,
    Category.assoc, Category.assoc, mapCycles_comp_homologyπ_comp_homologyToMapHomology,
    ← Category.assoc, hu, Category.assoc, ← S.map_comp, ← S.map_comp,
    map_homologyπ_comp_mapHomologyIsoOfExact]

end Homology

section BaseChange

variable {A B A' B' : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B] [Category* A'] [Abelian A']
  [Category* B'] [Abelian B'] [HasInjectiveResolutions A] [HasInjectiveResolutions A']
  {E : A ⥤ A'} [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]
  {D : B ⥤ B'} [D.Additive] [PreservesFiniteLimits D] [PreservesFiniteColimits D]
  {R : A' ⥤ A} [R.Additive] {S : B' ⥤ B} [S.Additive] [PreservesFiniteLimits S]
  {F : A ⥤ B} [F.Additive] {G : A' ⥤ B'} [G.Additive]
  (adjE : E ⊣ R) (adjD : D ⊣ S) (σ : R ⋙ F ⟶ G ⋙ S) (θ : F ⋙ D ⟶ E ⋙ G)

/-- The base change map `D (Rᵖ F (X)) ⟶ Rᵖ G (E X)` corresponds to the composite of the unit, of the
first edge map, of `σ` and of the second edge map. -/
theorem homEquiv_derivedBaseChange [R.PreservesInjectiveObjects]
    (hθ : ∀ X, adjD.homEquiv _ _ (θ.app X) = F.map (adjE.unit.app X) ≫ σ.app (E.obj X)) (X : A) (p : ℕ) :
    adjD.homEquiv _ _ (derivedBaseChange E (D := D) θ X p) =
      (F.rightDerived p).map (adjE.unit.app X) ≫ (RightDerivedEdge.edge R F p).app (E.obj X) ≫
        (NatTrans.rightDerived σ p).app (E.obj X) ≫ secondEdgeApp G S p (E.obj X) := by
  let I := injectiveResolution X
  let J := injectiveResolution (E.obj X)
  let L := injectiveResolution (R.obj (E.obj X))
  let φ : (E.mapHomologicalComplex (.up ℕ)).obj I.cocomplex ⟶ J.cocomplex := (I.mapExact E).desc _ (𝟙 _)
  have hφ : E.map (I.ι.f 0) ≫ φ.f 0 = J.ι.f 0 :=
    ((I.mapExact E).ι_desc _ (𝟙 _)).trans (Category.id_comp _)
  let FI := (F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let GJ := (G.mapHomologicalComplex (.up ℕ)).obj J.cocomplex
  let RJ := (R.mapHomologicalComplex (.up ℕ)).obj J.cocomplex
  let SGJ := (S.mapHomologicalComplex (.up ℕ)).obj GJ
  let FRJ := (F.mapHomologicalComplex (.up ℕ)).obj RJ
  -- the maps of complexes
  let u : (D.mapHomologicalComplex (.up ℕ)).obj FI ⟶ GJ := baseChangeComplexMap E θ I J φ
  let α : I.cocomplex ⟶ RJ := unitComplexMap I.cocomplex adjE ≫ (R.mapHomologicalComplex (.up ℕ)).map φ
  let β : L.cocomplex ⟶ RJ := RightDerivedEdge.resolutionComparison R (E.obj X)
  let γ : I.cocomplex ⟶ L.cocomplex := InjectiveResolution.desc (adjE.unit.app X) L I
  let s : FRJ ⟶ SGJ :=
    { f := fun n ↦ σ.app (J.cocomplex.X n)
      comm' := fun i j _ ↦ (σ.naturality (J.cocomplex.d i j)).symm }
  -- the isomorphisms with the derived functors
  let x : (F.rightDerived p).obj X ⟶ FI.homology p := (I.isoRightDerivedObj F p).hom
  let y : GJ.homology p ⟶ (G.rightDerived p).obj (E.obj X) := (J.isoRightDerivedObj G p).inv
  let l : (F.rightDerived p).obj (R.obj (E.obj X)) ⟶
    ((F.mapHomologicalComplex (.up ℕ)).obj L.cocomplex).homology p := (L.isoRightDerivedObj F p).hom
  let z : ((R ⋙ F).rightDerived p).obj (E.obj X) ≅ FRJ.homology p := J.isoRightDerivedObj (R ⋙ F) p
  let z' : ((G ⋙ S).rightDerived p).obj (E.obj X) ≅ SGJ.homology p := J.isoRightDerivedObj (G ⋙ S) p
  have hγ : I.ι.f 0 ≫ γ.f 0 = adjE.unit.app X ≫ L.ι.f 0 := InjectiveResolution.desc_commutes_zero _ _ _
  have hβ : L.ι.f 0 ≫ β.f 0 = R.map (J.ι.f 0) := RightDerivedEdge.ι_f_zero_comp_resolutionComparison R _
  have h₁ : (F.rightDerived p).map (adjE.unit.app X) ≫ l =
      x ≫ HomologicalComplex.homologyMap ((F.mapHomologicalComplex (.up ℕ)).map γ) p :=
    InjectiveResolution.isoRightDerivedObj_hom_naturality _ I L γ hγ F p
  have h₂ : (RightDerivedEdge.edge R F p).app (E.obj X) =
      l ≫ HomologicalComplex.homologyMap ((F.mapHomologicalComplex (.up ℕ)).map β) p ≫ z.inv :=
    RightDerivedEdge.edge_app_eq R F p J L β hβ
  have h₃ : (NatTrans.rightDerived σ p).app (E.obj X) = z.hom ≫ HomologicalComplex.homologyMap s p ≫ z'.inv :=
    InjectiveResolution.rightDerived_app_eq σ J p
  have h₄ : z'.inv ≫ secondEdgeApp G S p (E.obj X) = homologyToMapHomology S GJ p ≫ S.map y :=
    isoRightDerivedObjComp_inv_comp_secondEdgeApp G S p J
  have h₅ : HomologicalComplex.homologyMap ((F.mapHomologicalComplex (.up ℕ)).map γ) p ≫
      HomologicalComplex.homologyMap ((F.mapHomologicalComplex (.up ℕ)).map β) p =
        HomologicalComplex.homologyMap ((F.mapHomologicalComplex (.up ℕ)).map α) p := by
    rw [← HomologicalComplex.homologyMap_comp, ← Functor.map_comp]
    refine RightDerivedEdge.homologyMap_map_eq_of_aug F I (K := RJ)
      (fun n ↦ RightDerivedEdge.injective_mapHomologicalComplex_obj R _ J.injective n) (γ ≫ β) α ?_ p
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, reassoc_of% hγ]
    refine (Category.assoc _ _ _).trans ((congrArg (adjE.unit.app X ≫ ·) hβ).trans ?_)
    change _ = I.ι.f 0 ≫ adjE.unit.app (I.cocomplex.X 0) ≫ R.map (φ.f 0)
    have hu : I.ι.f 0 ≫ adjE.unit.app (I.cocomplex.X 0) = adjE.unit.app X ≫ R.map (E.map (I.ι.f 0)) :=
      adjE.unit.naturality (I.ι.f 0)
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ R.map (φ.f 0)) hu).symm
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (adjE.unit.app X ≫ ·) ?_
    exact (congrArg R.map hφ).symm.trans (R.map_comp _ _)
  have h₆ : (F.mapHomologicalComplex (.up ℕ)).map α ≫ s =
      unitComplexMap FI adjD ≫ (S.mapHomologicalComplex (.up ℕ)).map u := by
    ext n
    change F.map (adjE.unit.app (I.cocomplex.X n) ≫ R.map (φ.f n)) ≫ σ.app (J.cocomplex.X n) =
      adjD.unit.app (F.obj (I.cocomplex.X n)) ≫ S.map (θ.app (I.cocomplex.X n) ≫ G.map (φ.f n))
    have hσ : F.map (R.map (φ.f n)) ≫ σ.app (J.cocomplex.X n) =
      σ.app (E.obj (I.cocomplex.X n)) ≫ S.map (G.map (φ.f n)) := σ.naturality (φ.f n)
    have hθ' := hθ (I.cocomplex.X n)
    rw [Adjunction.homEquiv_unit] at hθ'
    rw [F.map_comp, Category.assoc, hσ, S.map_comp, ← Category.assoc, ← Category.assoc, hθ']
  have h₇ : derivedBaseChange E (D := D) θ X p = D.map x ≫ (mapHomologyIsoOfExact D FI p).hom ≫
      HomologicalComplex.homologyMap u p ≫ y := by
    have e : derivedBaseChange E (D := D) θ X p = (D.map x ≫ (mapHomologyIsoOfExact D FI p).hom) ≫
      HomologicalComplex.homologyMap u p ≫ y := rfl
    rw [e, Category.assoc]
  have h₈ : HomologicalComplex.homologyMap ((S.mapHomologicalComplex (.up ℕ)).map u) p ≫
      homologyToMapHomology S GJ p = homologyToMapHomology S _ p ≫ S.map (HomologicalComplex.homologyMap u p) :=
    homologyToMapHomology_naturality S u p
  have h₉ : x ≫ adjD.unit.app (FI.homology p) = adjD.unit.app _ ≫ S.map (D.map x) := adjD.unit.naturality x
  have hu := unit_homology FI p adjD
  calc adjD.homEquiv _ _ (derivedBaseChange E (D := D) θ X p)
      = adjD.unit.app _ ≫ S.map (D.map x ≫ (mapHomologyIsoOfExact D FI p).hom ≫
          HomologicalComplex.homologyMap u p ≫ y) := by rw [Adjunction.homEquiv_unit, h₇]
    _ = x ≫ (adjD.unit.app (FI.homology p) ≫ S.map (mapHomologyIsoOfExact D FI p).hom) ≫
          S.map (HomologicalComplex.homologyMap u p) ≫ S.map y := by
        rw [S.map_comp, S.map_comp, S.map_comp, ← reassoc_of% h₉, Category.assoc]
    _ = x ≫ HomologicalComplex.homologyMap ((F.mapHomologicalComplex (.up ℕ)).map α ≫ s) p ≫
          homologyToMapHomology S GJ p ≫ S.map y := by
        rw [hu, h₆, HomologicalComplex.homologyMap_comp, Category.assoc, Category.assoc,
          reassoc_of% h₈]
    _ = (F.rightDerived p).map (adjE.unit.app X) ≫ (l ≫
          HomologicalComplex.homologyMap ((F.mapHomologicalComplex (.up ℕ)).map β) p ≫ z.inv) ≫
          (z.hom ≫ HomologicalComplex.homologyMap s p ≫ z'.inv) ≫ secondEdgeApp G S p (E.obj X) := by
        rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, h₄, z.inv_hom_id_assoc,
          reassoc_of% h₁, reassoc_of% h₅, HomologicalComplex.homologyMap_comp, Category.assoc]
    _ = _ := by rw [← h₂, ← h₃]

end BaseChange

end CategoryTheory
