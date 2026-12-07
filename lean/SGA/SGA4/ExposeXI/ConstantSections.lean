/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXI.Effaceable
import SGA.Foundations.Topology.LocallyConstantCovering

/-!
# Sections of constant sheaves on the complex points are constant on étale neighbourhoods

`exists_constMap`: let `Y` be smooth over `ℂ`, `U` étale over `Y`, `M` a finite group. A section of `M` over `U(ℂ)` (as a
map `ℤ[Φ U] → M`) is constant on an étale neighbourhood of any given point of `U(ℂ)`. This is degree `0` of SGA 4 XI 4.4;
it uses the Riemann existence theorem for the covering of `U(ℂ)` by an open and closed subset.
-/

open CategoryTheory CategoryTheory.Limits Topology TopologicalSpace Abelian Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.ComplexPoints
open SGA.SGA1.ExposeXII
open TopCat.SheafCohomology TopCat.SheafH
open Stacks.Cohomology.AbelianColimit (sheafPullback)

namespace SGA.SGA4.ExposeXI

/-- The inclusion of an open and closed subset is a covering map. -/
theorem isCoveringMap_subtypeVal {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsClopen K) :
    IsCoveringMap (Subtype.val : K → X) := by
  intro x
  by_cases hx : x ∈ K
  · refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit)
      ⟨inferInstance, K, hx, hK.2, hK.2.preimage continuous_subtype_val,
        { toFun := fun e => (e.1, ())
          invFun := fun z => ⟨z.1, z.1.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }, fun _ => rfl⟩
  · refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Empty) ?_
    refine IsEvenlyCovered.of_preimage_eq_empty _ (hK.1.isOpen_compl.mem_nhds hx) ?_
    refine Set.eq_empty_of_forall_notMem fun e he => he e.2

universe u in
/-- The set of points where a section of a constant sheaf vanishes is open and closed. -/
theorem isClopen_zero {X : TopCat.{u}} (M : AddCommGrpCat.{u})
    (t : ((cst X).obj M).obj.obj (op (⊤ : TopologicalSpace.Opens X))) :
    IsClopen {x : X | grm ((cst X).obj M) ⊤ x (Opens.mem_top x) t = 0} := by
  have hopen : ∀ m : M, IsOpen {x : X | grm ((cst X).obj M) ⊤ x (Opens.mem_top x) t =
      grm ((cst X).obj M) ⊤ x (Opens.mem_top x) (Weil.ConstantSheafSections.constSection (X := X) M ⊤ m)} := by
    intro m
    convert isOpen_grm_eq ((cst X).obj M) t (Weil.ConstantSheafSections.constSection (X := X) M ⊤ m) using 1
    ext x
    exact ⟨fun h => ⟨Opens.mem_top x, Opens.mem_top x, h⟩, fun ⟨_, _, h⟩ => h⟩
  have hz : {x : X | grm ((cst X).obj M) ⊤ x (Opens.mem_top x) t = 0} =
      {x : X | grm ((cst X).obj M) ⊤ x (Opens.mem_top x) t =
        grm ((cst X).obj M) ⊤ x (Opens.mem_top x)
          (Weil.ConstantSheafSections.constSection (X := X) M ⊤ (0 : M))} := by
    ext x
    have h0 : Weil.ConstantSheafSections.constSection (X := X) M ⊤ (0 : M) = 0 := map_zero _
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, h0, map_zero]
  refine ⟨⟨?_⟩, hz ▸ hopen 0⟩
  have hc : {x : X | grm ((cst X).obj M) ⊤ x (Opens.mem_top x) t = 0}ᶜ =
      ⋃ (m : M) (_ : m ≠ 0), {x : X | grm ((cst X).obj M) ⊤ x (Opens.mem_top x) t =
        grm ((cst X).obj M) ⊤ x (Opens.mem_top x) (Weil.ConstantSheafSections.constSection (X := X) M ⊤ m)} := by
    ext x
    have hb := Weil.ConstantSheafSections.germ_constSection_top_bijective (X := X) M x
    have h0 : Weil.ConstantSheafSections.constSection (X := X) M ⊤ (0 : M) = 0 := map_zero _
    simp only [Set.mem_compl_iff, Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨m, hm⟩ := hb.2 (grm ((cst X).obj M) ⊤ x (Opens.mem_top x) t)
      refine ⟨m, fun hm0 => hx ?_, hm.symm⟩
      subst hm0
      refine hm.symm.trans ?_
      change grm ((cst X).obj M) ⊤ x (Opens.mem_top x) _ = 0
      rw [h0, map_zero]
    · rintro ⟨m, hm0, hm⟩ hx
      apply hm0
      apply hb.1
      refine Eq.trans ?_ (Eq.trans (hm.symm.trans hx) ?_)
      · rfl
      · change 0 = grm ((cst X).obj M) ⊤ x (Opens.mem_top x) _
        rw [h0, map_zero]
  rw [hc]
  exact isOpen_biUnion fun m _ => hopen m

universe u in
theorem pullback_map_sub_app {X E : TopCat.{u}} (p : E ⟶ X) {F G : AbSh X} (φ φ' : F ⟶ G)
    (W : TopologicalSpace.Opens E) (s : ((sheafPullback p).obj F).obj.obj (op W)) :
    ((sheafPullback p).map (φ - φ')).hom.app (op W) s =
      ((sheafPullback p).map φ).hom.app (op W) s - ((sheafPullback p).map φ').hom.app (op W) s := by
  rw [Functor.map_sub]
  rfl

universe u in
theorem unitSec_naturality {X E : TopCat.{u}} (p : E ⟶ X) {F G : AbSh X} (φ : F ⟶ G)
    (s : F.obj.obj (op (⊤ : TopologicalSpace.Opens X))) :
    ((sheafPullback p).map φ).hom.app (op ⊤) (unitSec p F ⊤ s) = unitSec p G ⊤ (φ.hom.app (op ⊤) s) :=
  (ConcreteCategory.congr_hom (congrArg (fun ψ => ψ.hom.app (op ⊤))
    ((pullbackAdjunction p).unit.naturality φ)) s).symm

universe u in
theorem grm_unitSec_eq_zero {X E : TopCat.{u}} (p : E ⟶ X) (G : AbSh X)
    (t : G.obj.obj (op (⊤ : TopologicalSpace.Opens X))) (e : E)
    (h : grm G ⊤ (p e) (Opens.mem_top _) t = 0) :
    grm ((sheafPullback p).obj G) ((TopologicalSpace.Opens.map p).obj ⊤) e (Opens.mem_top (p e)) (unitSec p G ⊤ t) = 0 := by
  have h1 := Stacks.Topology.germ_ambientSection p (C := AddCommGrpCat.{u}) G
    (le_refl ((TopologicalSpace.Opens.map p).obj ⊤)) e (Opens.mem_top (p e)) t
  have h2 := ConcreteCategory.congr_hom
    (Stacks.Topology.ambientSection_eq_unit p (C := AddCommGrpCat.{u}) G ⊤) t
  refine ((congrArg _ h2.symm).trans h1).trans ?_
  have h3 := congrArg (Stacks.Topology.ambientStalkHom p (C := AddCommGrpCat.{u}) G e) h
  exact h3.trans (map_zero (Stacks.Topology.ambientStalkHom p (C := AddCommGrpCat.{u}) G e).hom)

universe u in
/-- The inverse image of a global section vanishes where the section vanishes. -/
theorem unitSec_eq_zero {X E : TopCat.{u}} (p : E ⟶ X) (G : AbSh X)
    (t : G.obj.obj (op (⊤ : TopologicalSpace.Opens X)))
    (h : ∀ e : E, grm G ⊤ (p e) (Opens.mem_top _) t = 0) : unitSec p G ⊤ t = 0 := by
  refine TopCat.Presheaf.section_ext ((sheafPullback p).obj G) _ _ _ fun e he => ?_
  exact (grm_unitSec_eq_zero p G t e (h e)).trans (map_zero (grm ((sheafPullback p).obj G) _ e he)).symm

/-- A section of a constant sheaf on the points of a ring dies on an étale neighbourhood of a point where it
vanishes. -/
theorem exists_kill_zero (C : Type) [CommRing C] [Algebra ℂ C] [Algebra.FiniteType ℂ C] (M : AddCommGrpCat.{1})
    (ξ : CategoryTheory.Sheaf.H.{1} ((cst.{1} (An C)).obj M) 0) (c : Points ℂ C)
    (hc : grm ((cst.{1} (An C)).obj M) ⊤ ⟨c⟩ (Opens.mem_top _)
      (CategoryTheory.Sheaf.H.equiv₀ _ isTerminalTop ξ) = 0) :
    ∃ (B : EtaleAlg C) (b : Points ℂ B.B), Points.proj C B.B b = c ∧
      cohomologyPullback (anProj C B.B) ((cst.{1} (An C)).obj M) 0 ξ = 0 := by
  let t := CategoryTheory.Sheaf.H.equiv₀ ((cst.{1} (An C)).obj M) isTerminalTop ξ
  let K : Set (An C) := {x | grm ((cst.{1} (An C)).obj M) ⊤ x (Opens.mem_top x) t = 0}
  have hK : IsClopen K := isClopen_zero M t
  let p : TopCat.of K ⟶ An C := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨B, e, he⟩ := exists_etale_of_covering C p (isCoveringMap_subtypeVal hK) fun x =>
    (Set.finite_singleton x).preimage Subtype.val_injective.injOn
  let k : TopCat.of K := ⟨⟨c⟩, hc⟩
  refine ⟨B, (e.inv k).down, ?_, ?_⟩
  · have h1 : (anProj C B.B : An B.B ⟶ An C) ⟨(e.inv k).down⟩ = ⟨c⟩ := by
      rw [← he]
      exact congrArg p (ConcreteCategory.congr_hom e.inv_hom_id k)
    exact congrArg ULift.down h1
  · apply (CategoryTheory.Sheaf.H.equiv₀ _ isTerminalTop).injective
    rw [equiv₀_cohomologyPullback, map_zero]
    refine unitSec_eq_zero (anProj C B.B) _ t fun b => ?_
    have h1 : (anProj C B.B : An B.B ⟶ An C) b = p (e.hom b) := by rw [← he]; rfl
    rw [h1]
    exact (e.hom b).2

variable {Y : Scheme.{0}} (y : Y ⟶ Spec (.of ℂ)) [LocallyOfFiniteType y]

omit [LocallyOfFiniteType y] in
/-- The map `ℤ[Φ U] → M` given by an element of `M`. -/
theorem exists_constMap' (U : Y.Etale) (M : AddCommGrpCat.{1}) (m : M) :
    ∃ φ : freeAb.{1} (secSheaf y U) ⟶ (cst.{1} (analyticSpace y)).obj M,
      ∀ (W : TopologicalSpace.Opens (analyticSpace y)) (s : Secs y U W),
        φ.hom.app (op W) (br s) = Weil.ConstantSheafSections.constSection (X := analyticSpace y) M W m :=
  exists_freeAb_hom (Φ := secSheaf y U) _ (fun W _ =>
    Weil.ConstantSheafSections.constSection (X := analyticSpace y) M W m)
    fun _ _ h _ => Weil.ConstantSheafSections.constSection_res (X := analyticSpace y) M h m

/-- The map `ℤ[Φ U] → M` given by an element of `M`. -/
noncomputable def constMap (U : Y.Etale) (M : AddCommGrpCat.{1}) (m : M) :
    freeAb.{1} (secSheaf y U) ⟶ (cst.{1} (analyticSpace y)).obj M := (exists_constMap' y U M m).choose

omit [LocallyOfFiniteType y] in
theorem constMap_br (U : Y.Etale) (M : AddCommGrpCat.{1}) (m : M)
    {W : TopologicalSpace.Opens (analyticSpace y)} (s : Secs y U W) :
    (constMap y U M m).hom.app (op W) (br s) =
      Weil.ConstantSheafSections.constSection (X := analyticSpace y) M W m :=
  (exists_constMap' y U M m).choose_spec W s

omit [LocallyOfFiniteType y] in
theorem freeMap_br {U V : Y.Etale} (f : V ⟶ U) {W : TopologicalSpace.Opens (analyticSpace y)} (s : Secs y V W) :
    (freeMap y f).hom.app (op W) (br s) =
      br (Φ := secSheaf y U) (((sectionsFunctor y).map f).hom.app (op W) s) := br_map _ s

omit [LocallyOfFiniteType y] in
theorem freeMap_constMap {U V : Y.Etale} (f : V ⟶ U) (M : AddCommGrpCat.{1}) (m : M) :
    freeMap y f ≫ constMap y U M m = constMap y V M m := by
  refine freeAb_hom_ext _ _ fun W s => ?_
  have h1 : (freeMap y f ≫ constMap y U M m).hom.app (op W) (br s) =
      (constMap y U M m).hom.app (op W) ((freeMap y f).hom.app (op W) (br s)) := rfl
  rw [h1, freeMap_br, constMap_br, constMap_br]

/-- The section of the constant sheaf on `U(ℂ)` given by a map `ℤ[Φ U] → M`. -/
noncomputable def secOfMap (U : Y.Etale) (M : AddCommGrpCat.{1})
    (φ : freeAb.{1} (secSheaf y U) ⟶ (cst.{1} (analyticSpace y)).obj M) :
    ((cst.{1} (analyticSpace (U.hom ≫ y))).obj M).obj.obj
      (op (⊤ : TopologicalSpace.Opens (analyticSpace (U.hom ≫ y)))) :=
  ((constantSheafIsoPullback (etMap y U)).inv.app M).hom.app (op ⊤)
    (((sheafPullback (etMap y U)).map φ).hom.app (op ⊤) (taut y U (etMap y U) (etMap_apply y U)))

theorem secOfMap_sub (U : Y.Etale) (M : AddCommGrpCat.{1})
    (φ φ' : freeAb.{1} (secSheaf y U) ⟶ (cst.{1} (analyticSpace y)).obj M) :
    secOfMap y U M (φ - φ') = secOfMap y U M φ - secOfMap y U M φ' := by
  rw [secOfMap]
  refine (congrArg (((constantSheafIsoPullback (etMap y U)).inv.app M).hom.app (op ⊤))
    (pullback_map_sub_app (etMap y U) φ φ' ⊤ _)).trans ?_
  exact map_sub (((constantSheafIsoPullback (etMap y U)).inv.app M).hom.app (op ⊤)).hom _ _

theorem secOfMap_constMap (U : Y.Etale) (M : AddCommGrpCat.{1}) (m : M) :
    secOfMap y U M (constMap y U M m) =
      Weil.ConstantSheafSections.constSection (X := analyticSpace (U.hom ≫ y)) M ⊤ m := by
  have h1 : ((sheafPullback (etMap y U)).map (constMap y U M m)).hom.app (op ⊤)
      (taut y U (etMap y U) (etMap_apply y U)) =
      unitSec (etMap y U) ((cst.{1} (analyticSpace y)).obj M) ⊤
        (Weil.ConstantSheafSections.constSection (X := analyticSpace y) M ⊤ m) := by
    refine section_ext_secs y U _ _ _ fun W s => ?_
    rw [map_taut_res, constMap_br]
    have h2 := ambSec_map (etMap y U) ((cst.{1} (analyticSpace y)).obj M) (le_top : W ≤ ⊤)
      (secImage_le y U (etMap y U) (etMap_apply y U) s) (fun _ _ => Opens.mem_top _)
      (Weil.ConstantSheafSections.constSection (X := analyticSpace y) M ⊤ m)
    rw [Weil.ConstantSheafSections.constSection_res (X := analyticSpace y) M (le_top : W ≤ ⊤) m] at h2
    exact h2
  have h3 := ConcreteCategory.congr_hom (constantSheafIsoPullback_unit (etMap y U) M) m
  have h4 := ConcreteCategory.congr_hom (congrArg (fun ψ => ψ.hom.app (op ⊤))
    ((constantSheafIsoPullback (etMap y U)).hom_inv_id_app M))
    (Weil.ConstantSheafSections.constSection (X := analyticSpace (U.hom ≫ y)) M ⊤ m)
  refine Eq.trans ?_ h4
  exact congrArg (((constantSheafIsoPullback (etMap y U)).inv.app M).hom.app (op ⊤)) (h1.trans h3.symm)

/-- A section of `M` over `U(ℂ)` is constant on an étale neighbourhood of a given point. -/
theorem exists_constMap [Smooth y] (U : Y.Etale) (M : AddCommGrpCat.{1})
    (φ : freeAb.{1} (secSheaf y U) ⟶ (cst.{1} (analyticSpace y)).obj M) (u : ComplexPoints (U.hom ≫ y)) :
    ∃ (m : M) (V : Y.Etale) (f : V ⟶ U) (v : ComplexPoints (V.hom ≫ y)), etaleHomMap y f v = u ∧
      freeMap y f ≫ φ = constMap y V M m := by
  have hU : Etale U.hom := U.prop
  obtain ⟨n, C, g, hget, c, hg, hc⟩ := exists_etaleAlg_of_smooth (X := U.left) (U.hom ≫ y) u
  have := C.finiteType
  -- subtract the value at the point
  obtain ⟨m, hm⟩ := (Weil.ConstantSheafSections.germ_constSection_top_bijective
    (X := analyticSpace (U.hom ≫ y)) M ⟨u⟩).2
    (grm ((cst.{1} (analyticSpace (U.hom ≫ y))).obj M) ⊤ ⟨u⟩ (Opens.mem_top _) (secOfMap y U M φ))
  let φ' := φ - constMap y U M m
  have hφ' : grm ((cst.{1} (analyticSpace (U.hom ≫ y))).obj M) ⊤ ⟨u⟩ (Opens.mem_top _)
      (secOfMap y U M φ') = 0 := by
    rw [secOfMap_sub, secOfMap_constMap, map_sub, sub_eq_zero]
    exact hm.symm
  let w := anToEt y U g hg
  let ξ : Ext.{1} (freeAb.{1} (secSheaf y U)) ((cst.{1} (analyticSpace y)).obj M) 0 := Ext.mk₀ φ'
  let η := CategoryTheory.Sheaf.H.map (constIsoAn y U M w).hom 0 (cohomologyPullback w _ 0
    (extToH (etMap y U) (freeAb.{1} (secSheaf y U)) (taut y U (etMap y U) (etMap_apply y U))
      ((cst.{1} (analyticSpace y)).obj M) 0 ξ))
  have hη : CategoryTheory.Sheaf.H.equiv₀ _ isTerminalTop η =
      ((constantSheafIsoPullback w).inv.app M).hom.app (op ⊤)
        (unitSec w ((cst.{1} (analyticSpace (U.hom ≫ y))).obj M) ⊤ (secOfMap y U M φ')) := by
    have h1 := CategoryTheory.Sheaf.H.equiv₀_naturality isTerminalTop (constIsoAn y U M w).hom
      (cohomologyPullback w _ 0 (extToH (etMap y U) (freeAb.{1} (secSheaf y U))
        (taut y U (etMap y U) (etMap_apply y U)) ((cst.{1} (analyticSpace y)).obj M) 0 ξ))
    refine h1.symm.trans ?_
    have h2 := equiv₀_cohomologyPullback w _ (extToH (etMap y U) (freeAb.{1} (secSheaf y U))
        (taut y U (etMap y U) (etMap_apply y U)) ((cst.{1} (analyticSpace y)).obj M) 0 ξ)
    have h3 := equiv₀_extToH_mk₀ (etMap y U) (freeAb.{1} (secSheaf y U))
      (taut y U (etMap y U) (etMap_apply y U)) φ'
    refine (congrArg ((constIsoAn y U M w).hom.hom.app (op ⊤)) (h2.trans (congrArg _ h3))).trans ?_
    have h4 := unitSec_naturality w ((constantSheafIsoPullback (etMap y U)).inv.app M)
      (((sheafPullback (etMap y U)).map φ').hom.app (op ⊤) (taut y U (etMap y U) (etMap_apply y U)))
    exact congrArg (((constantSheafIsoPullback w).inv.app M).hom.app (op ⊤)) h4
  have hgerm : grm ((cst.{1} (An C.B)).obj M) ⊤ ⟨c⟩ (Opens.mem_top _)
      (CategoryTheory.Sheaf.H.equiv₀ _ isTerminalTop η) = 0 := by
    rw [hη]
    have hwc : w ⟨c⟩ = (⟨u⟩ : analyticSpace (U.hom ≫ y)) := ULift.ext _ _ (ComplexPoints.ext hc)
    have h1 : grm ((sheafPullback w).obj ((cst.{1} (analyticSpace (U.hom ≫ y))).obj M)) ⊤ ⟨c⟩ (Opens.mem_top _)
        (unitSec w ((cst.{1} (analyticSpace (U.hom ≫ y))).obj M) ⊤ (secOfMap y U M φ')) = 0 :=
      grm_unitSec_eq_zero w _ _ ⟨c⟩ (by rw [hwc]; exact hφ')
    have h2 := TopCat.Presheaf.stalkFunctor_map_germ_apply (X := An C.B) (C := AddCommGrpCat.{1}) ⊤ ⟨c⟩
      (Opens.mem_top _) ((constantSheafIsoPullback w).inv.app M).hom
      (unitSec w ((cst.{1} (analyticSpace (U.hom ≫ y))).obj M) ⊤ (secOfMap y U M φ'))
    refine h2.symm.trans ?_
    refine (congrArg _ h1).trans ?_
    exact map_zero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{1} (⟨c⟩ : An C.B)).map
      ((constantSheafIsoPullback w).inv.app M).hom).hom
  obtain ⟨B, b, hb, hkill⟩ := exists_kill_zero C.B M η c hgerm
  obtain ⟨V, f, v, hv, hf⟩ := exists_kill_ext_of y U M 0 ξ g hg B b hkill
  refine ⟨m, V, f, v, ComplexPoints.ext (by rw [hv, hb, hc]), ?_⟩
  rw [Ext.mk₀_comp_mk₀] at hf
  have hf' : freeMap y f ≫ φ' = 0 := (Ext.mk₀_bijective _ _).1 (hf.trans (Ext.mk₀_zero _ _).symm)
  rw [Preadditive.comp_sub, sub_eq_zero] at hf'
  rw [hf', freeMap_constMap]

end SGA.SGA4.ExposeXI
