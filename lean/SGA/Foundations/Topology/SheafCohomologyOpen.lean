/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Topology.SheafCohomologyLocal

/-!
# Cohomology of open subspaces as `Ext` groups

* `TopCat.SheafH.freeOpen W`: the abelian sheaf with `Hom(freeOpen W, G) = G(W)`
  (`TopCat.SheafH.freeOpenHomEquiv`).
* `TopCat.SheafH.extOpenToH`: the map `Extⁿ(freeOpen W, G) → Hⁿ(E, p⁻¹ G)` for `p : E → Y` with image in
  `W`; it is bijective if `p` is an open embedding with image `W` (`extOpenToH_bijective`) and compatible with
  restriction (`extOpenToH_restrict`).
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Abelian Opposite
open Stacks.Cohomology.AbelianColimit (sheafPullback)
open TopCat.SheafCohomology Topology

universe u

namespace TopCat.SheafH

variable {X Y Z : TopCat.{u}}

/-- The free abelian sheaf on an open subset. -/
noncomputable def freeOpen (W : Opens Y) : AbSh Y :=
  (presheafToSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}).obj
    (yoneda.obj W ⋙ AddCommGrpCat.free)

/-- Maps from the free abelian sheaf on `W` are sections over `W`. -/
noncomputable def freeOpenHomEquiv (W : Opens Y) (G : AbSh Y) :
    (freeOpen W ⟶ G) ≃ G.obj.obj (op W) :=
  ((sheafificationAdjunction (Opens.grothendieckTopology Y) AddCommGrpCat.{u}).homEquiv _ _).trans
    (ModuleSheafCohomology.freeEvaluationHomAddEquiv W G.obj).toEquiv

theorem freeOpenHomEquiv_comp (W : Opens Y) {G G' : AbSh Y} (φ : freeOpen W ⟶ G) (ψ : G ⟶ G') :
    freeOpenHomEquiv W G' (φ ≫ ψ) = ψ.hom.app (op W) (freeOpenHomEquiv W G φ) := by
  have h := (sheafificationAdjunction (Opens.grothendieckTopology Y)
    AddCommGrpCat.{u}).homEquiv_naturality_right (X := yoneda.obj W ⋙ AddCommGrpCat.free) φ ψ
  exact congrArg (ModuleSheafCohomology.freeEvaluationHomAddEquiv W G'.obj) h

/-- The universal section of the free abelian sheaf on `W`. -/
noncomputable def freeOpenSec (W : Opens Y) : (freeOpen W).obj.obj (op W) :=
  freeOpenHomEquiv W _ (𝟙 _)

theorem freeOpenHomEquiv_apply (W : Opens Y) {G : AbSh Y} (φ : freeOpen W ⟶ G) :
    freeOpenHomEquiv W G φ = φ.hom.app (op W) (freeOpenSec W) := by
  rw [freeOpenSec, ← freeOpenHomEquiv_comp, Category.id_comp]

/-- The map of free abelian sheaves given by `W' ≤ W`. -/
noncomputable def freeOpenMap {W' W : Opens Y} (h : W' ≤ W) : freeOpen W' ⟶ freeOpen W :=
  (freeOpenHomEquiv W' _).symm ((freeOpen W).obj.map (homOfLE h).op (freeOpenSec W))

theorem freeOpenMap_sec {W' W : Opens Y} (h : W' ≤ W) :
    (freeOpenMap h).hom.app (op W') (freeOpenSec W') =
      (freeOpen W).obj.map (homOfLE h).op (freeOpenSec W) := by
  rw [← freeOpenHomEquiv_apply, freeOpenMap, Equiv.apply_symm_apply]

theorem freeOpenHomEquiv_freeOpenMap_comp {W' W : Opens Y} (h : W' ≤ W) {G : AbSh Y}
    (φ : freeOpen W ⟶ G) :
    freeOpenHomEquiv W' G (freeOpenMap h ≫ φ) = G.obj.map (homOfLE h).op (freeOpenHomEquiv W G φ) := by
  rw [freeOpenHomEquiv_comp, freeOpenMap, Equiv.apply_symm_apply, freeOpenHomEquiv_apply]
  exact ConcreteCategory.congr_hom (φ.hom.naturality (homOfLE h).op) (freeOpenSec W)

/-- The inverse image over `V` of a section over `W`, for `p(V) ⊆ W`. -/
noncomputable def ambSec (p : X ⟶ Y) (F : AbSh Y) {W : Opens Y} {V : Opens X}
    (h : V ≤ (Opens.map p).obj W) (s : F.obj.obj (op W)) :
    ((sheafPullback p).obj F).obj.obj (op V) :=
  ((sheafPullback p).obj F).obj.map (homOfLE h).op (unitSec p F W s)

theorem ambSec_eq_ambientSection (p : X ⟶ Y) (F : AbSh Y) {W : Opens Y} {V : Opens X}
    (h : V ≤ (Opens.map p).obj W) (s : F.obj.obj (op W)) :
    ambSec p F h s = Stacks.Topology.ambientSection p (C := AddCommGrpCat.{u}) F h s := by
  refine TopCat.Presheaf.section_ext ((sheafPullback p).obj F) _ _ _ fun x hx => ?_
  refine Eq.trans ?_ (Stacks.Topology.germ_ambientSection p (C := AddCommGrpCat.{u}) F h x hx s).symm
  have h1 := TopCat.Presheaf.germ_res_apply (X := X) ((sheafPullback p).obj F).obj (homOfLE h) x hx
    (unitSec p F W s)
  refine h1.trans ?_
  have h2 := Stacks.Topology.germ_ambientSection p (C := AddCommGrpCat.{u}) F
    (le_refl ((Opens.map p).obj W)) x (h hx) s
  have h3 := ConcreteCategory.congr_hom
    (Stacks.Topology.ambientSection_eq_unit p (C := AddCommGrpCat.{u}) F W) s
  exact (congrArg _ h3.symm).trans h2

theorem ambSec_naturality (p : X ⟶ Y) {F G : AbSh Y} (φ : F ⟶ G) {W : Opens Y} {V : Opens X}
    (h : V ≤ (Opens.map p).obj W) (s : F.obj.obj (op W)) :
    ((sheafPullback p).map φ).hom.app (op V) (ambSec p F h s) =
      ambSec p G h (φ.hom.app (op W) s) := by
  have h1 := ConcreteCategory.congr_hom (((sheafPullback p).map φ).hom.naturality (homOfLE h).op)
    (unitSec p F W s)
  refine h1.trans ?_
  have h2 := ConcreteCategory.congr_hom (congrArg (fun ψ => ψ.hom.app (op W))
    ((pullbackAdjunction p).unit.naturality φ)) s
  exact congrArg _ h2.symm

theorem ambSec_map (p : X ⟶ Y) (F : AbSh Y) {W W' : Opens Y} (hW : W' ≤ W) {V : Opens X}
    (h : V ≤ (Opens.map p).obj W') (h' : V ≤ (Opens.map p).obj W) (s : F.obj.obj (op W)) :
    ambSec p F h (F.obj.map (homOfLE hW).op s) = ambSec p F h' s := by
  rw [ambSec_eq_ambientSection, ambSec_eq_ambientSection]
  exact Stacks.Topology.ambientSection_map_apply p (C := AddCommGrpCat.{u}) F (homOfLE hW) h h' s

theorem ambSec_res (p : X ⟶ Y) (F : AbSh Y) {W : Opens Y} {V V' : Opens X} (hV : V' ≤ V)
    (h : V ≤ (Opens.map p).obj W) (s : F.obj.obj (op W)) :
    ((sheafPullback p).obj F).obj.map (homOfLE hV).op (ambSec p F h s) =
      ambSec p F (hV.trans h) s := by
  rw [ambSec, ambSec, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- Inverse images of sections are compatible with composition. -/
theorem ambSec_comp (p : X ⟶ Y) (v : Z ⟶ X) (F : AbSh Y) {W : Opens Y} {V : Opens X} {V' : Opens Z}
    (h : V ≤ (Opens.map p).obj W) (h' : V' ≤ (Opens.map v).obj V) (s : F.obj.obj (op W)) :
    ((pullbackCompIso p v).hom.app F).hom.app (op V')
        (ambSec (v ≫ p) F (W := W) (fun _ hx => h (h' hx)) s) =
      ambSec v ((sheafPullback p).obj F) h' (ambSec p F h s) := by
  have h1 := ConcreteCategory.congr_hom (congrArg (fun ψ => ψ.hom.app (op W))
    (pullbackCompIso_unit p v F)) s
  have h2 := ConcreteCategory.congr_hom (((pullbackCompIso p v).hom.app F).hom.naturality
    (homOfLE (show V' ≤ (Opens.map (v ≫ p)).obj W from fun _ hx => h (h' hx))).op)
    (unitSec (v ≫ p) F W s)
  refine h2.trans ?_
  refine (congrArg _ h1).trans ?_
  refine Eq.trans ?_ (ambSec_map v ((sheafPullback p).obj F) h h'
    (fun _ hx => h (h' hx)) (unitSec p F W s)).symm
  rfl

/-- The map `Extⁿ(freeOpen W, G) → Hⁿ(X, p⁻¹ G)` for `p : X → Y` with image in `W`. -/
noncomputable def extOpenToH (p : X ⟶ Y) (W : Opens Y) (h : ⊤ ≤ (Opens.map p).obj W) (G : AbSh Y)
    (n : ℕ) : Ext.{u} (freeOpen W) G n →+ CategoryTheory.Sheaf.H.{u} ((sheafPullback p).obj G) n :=
  extToH p (freeOpen W) (ambSec p _ h (freeOpenSec W)) G n

/-- For an open embedding with image `W`, the map `Extⁿ(freeOpen W, G) → Hⁿ(X, p⁻¹ G)` is bijective. -/
theorem extOpenToH_bijective (p : X ⟶ Y) (hp : IsOpenEmbedding p) (W : Opens Y)
    (hW : (W : Set Y) = Set.range p) (h : ⊤ ≤ (Opens.map p).obj W) (G : AbSh Y) (n : ℕ) :
    Function.Bijective (extOpenToH p W h G n) := by
  refine extToH_bijective p _ _ hp.isLocalHomeomorph (fun G => ?_) n G
  have h1 : (fun φ : freeOpen W ⟶ G => ((sheafPullback p).map φ).hom.app (op ⊤)
      (ambSec p _ h (freeOpenSec W))) =
      (fun s => Stacks.Topology.ambientSection p (C := AddCommGrpCat.{u}) G h s) ∘
        freeOpenHomEquiv W G := by
    funext φ
    rw [ambSec_naturality, ambSec_eq_ambientSection, Function.comp_apply, freeOpenHomEquiv_apply]
  rw [h1]
  refine Function.Bijective.comp ⟨?_, ?_⟩ (freeOpenHomEquiv W G).bijective
  · exact TopCat.Sheaf.ambientSection_injective p G ⊤ W (by simp [hW]) h
  · exact fun t => TopCat.Sheaf.exists_ambientSection_eq p hp.isOpenMap G ⊤
      hp.injective.injOn W (by simp [hW]) h t

/-- The maps `extOpenToH` are compatible with restriction. -/
theorem extOpenToH_restrict (p : X ⟶ Y) (v : Z ⟶ X) {W' W : Opens Y} (hW : W' ≤ W)
    (h : ⊤ ≤ (Opens.map p).obj W) (h' : ⊤ ≤ (Opens.map (v ≫ p)).obj W') (G : AbSh Y) (n : ℕ)
    (x : Ext.{u} (freeOpen W) G n) :
    extOpenToH (v ≫ p) W' h' G n ((Ext.mk₀ (freeOpenMap hW)).comp x (zero_add n)) =
      CategoryTheory.Sheaf.H.map ((pullbackCompIso p v).inv.app G) n
        (cohomologyPullback v _ n (extOpenToH p W h G n x)) := by
  refine extToH_comp p v (freeOpenMap hW) _ _ ?_ G n x
  rw [ambSec_naturality, freeOpenMap_sec]
  refine (ambSec_map (v ≫ p) (freeOpen W) hW h' (fun _ _ => h True.intro) _).trans ?_
  have h1 := ambSec_comp p v (freeOpen W) (V' := ⊤) h (fun _ _ => True.intro) (freeOpenSec W)
  have h2 := congrArg (((pullbackCompIso p v).inv.app (freeOpen W)).hom.app (op ⊤)) h1
  have h3 := ConcreteCategory.congr_hom (congrArg (fun ψ => ψ.hom.app (op ⊤))
    ((pullbackCompIso p v).hom_inv_id_app (freeOpen W)))
    (ambSec (v ≫ p) (freeOpen W) (W := W) (V := ⊤) (fun _ _ => h True.intro) (freeOpenSec W))
  refine h3.symm.trans (h2.trans (congrArg _ ?_))
  exact ConcreteCategory.congr_hom (((sheafPullback v).obj ((sheafPullback p).obj
    (freeOpen W))).obj.map_id (op ⊤)) (unitSec v ((sheafPullback p).obj (freeOpen W)) ⊤
      (ambSec p (freeOpen W) h (freeOpenSec W)))

end TopCat.SheafH
