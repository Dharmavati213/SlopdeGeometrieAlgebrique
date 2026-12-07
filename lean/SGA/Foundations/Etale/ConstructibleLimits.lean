/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.BoundedSiteInverseImage
import SGA.Foundations.Etale.ConstructibleModules
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.LimitCategory.ModuleEssSurj

/-!
# Constructible sheaves on a limit of schemes

Let `X = lim X_i` be the limit of a directed system of quasi-compact quasi-separated schemes with
affine transition morphisms, and `Λ` a noetherian ring. Stacks proves that the category of
constructible sheaves of `Λ`-modules on `X` is the colimit of those on the `X_i` (Stacks 09YU (3)),
for sheaves on the bounded small étale sites. This file transports the three parts of that
statement to mathlib's small étale sites:

* `exists_iso_inverseImage_of_isLimit`: every constructible sheaf on `X` is the inverse image of a
  constructible sheaf on some `X_i`;
* `exists_inverseImage_map_eq_of_isLimit`: two morphisms between constructible sheaves on `X_i`
  which agree on `X` agree on some `X_j`;
* `exists_inverseImage_map_of_isLimit`: every morphism on `X` between inverse images of
  constructible sheaves on `X_i` comes from some `X_j`.

## References

* [SGA 4, Exposé IX, 2.7.4], [Stacks Project, Tag 09YU].
-/

universe u

open CategoryTheory Limits Opposite Stacks.EtaleCohomology

namespace AlgebraicGeometry.Scheme

variable (Λ : Type (u + 1)) [CommRing Λ]

attribute [local instance] hasLimitsOfSize_moduleCat_succ

private theorem map_comp₃ {C E : Type*} [Category* C] [Category* E] (P : C ⥤ E) {X Y Z W : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) : P.map (f ≫ g ≫ h) = P.map f ≫ P.map g ≫ P.map h := by
  rw [P.map_comp, P.map_comp]

/-- The diagram chase in the proof of `exists_inverseImage_map_of_isLimit`. -/
private theorem comp_eq_of_isos {C : Type*} [Category* C] {X₁ X₂ X₃ X₄ X₅ Y₁ Y₂ Y₃ Y₄ Y₅ : C}
    (k : X₁ ≅ X₅) (φ : X₅ ≅ X₄) (u : X₁ ≅ X₂) (v : X₂ ≅ X₃) (w : X₄ ≅ X₃) (k' : Y₁ ≅ Y₅)
    (φ' : Y₅ ≅ Y₄) (u' : Y₁ ≅ Y₂) (v' : Y₂ ≅ Y₃) (w' : Y₄ ≅ Y₃)
    (hX : u.hom ≫ v.hom ≫ w.inv = k.hom ≫ φ.hom) (hY : u'.hom ≫ v'.hom ≫ w'.inv = k'.hom ≫ φ'.hom)
    (b : X₁ ⟶ Y₁) (a : X₄ ⟶ Y₄) (β₂ : X₂ ⟶ Y₂) (β₃ : X₃ ⟶ Y₃)
    (h₂ : β₂ = u.inv ≫ b ≫ u'.hom) (h₃ : β₂ ≫ v'.hom = v.hom ≫ β₃)
    (hb : k.inv ≫ b ≫ k'.hom = φ.hom ≫ a ≫ φ'.inv) :
    w.hom ≫ β₃ ≫ w'.inv = a := by
  have hX' : w.hom ≫ v.inv ≫ u.inv = φ.inv ≫ k.inv := by
    have : u ≪≫ v ≪≫ w.symm = k ≪≫ φ := Iso.ext hX
    simpa using congrArg Iso.inv this
  have h₄ : β₃ = v.inv ≫ u.inv ≫ b ≫ u'.hom ≫ v'.hom := by
    rw [← cancel_epi v.hom, ← h₃, h₂]
    simp
  have hb' : b = k.hom ≫ φ.hom ≫ a ≫ φ'.inv ≫ k'.inv := by
    rw [← cancel_epi k.inv, ← cancel_mono k'.hom]
    simpa using hb
  rw [h₄]
  simp only [Category.assoc]
  rw [hY, hb', reassoc_of% hX']
  simp

variable {I : Type u} [Preorder I] (D : Iᵒᵖ ⥤ Scheme.{u}) (c : Cone D)

/-- A big étale site containing the schemes of a diagram and the point of a cone over it. -/
noncomputable def coneSite : BigEtaleSite.{u} :=
  BigEtaleSite.ofSet (Set.range fun o : Option I ↦ o.elim c.pt fun i ↦ D.obj (op i))

/-- The schemes of the diagram belong to `coneSite D c`. -/
theorem coneSite_contains_obj (i : Iᵒᵖ) : (coneSite D c).Contains (D.obj i) :=
  BigEtaleSite.contains_ofSet _ ⟨some i.unop, rfl⟩

/-- The point of the cone belongs to `coneSite D c`. -/
theorem coneSite_contains_pt : (coneSite D c).Contains c.pt :=
  BigEtaleSite.contains_ofSet _ ⟨none, rfl⟩

/-- The diagram `D` in the category of schemes of `coneSite D c`. -/
noncomputable abbrev coneSiteDiagram : Iᵒᵖ ⥤ (coneSite D c).Scheme :=
  ObjectProperty.lift _ D (coneSite_contains_obj D c)

variable [Nonempty I] [IsDirected I (· ≤ ·)] [IsNoetherianRing Λ] (hc : IsLimit c)
  (haff : ∀ {p q : Iᵒᵖ} (e : p ⟶ q), IsAffineHom (D.map e))
  [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]

include hc haff

/-- Let `X = lim X_i` be the limit of a directed system of quasi-compact quasi-separated schemes
with affine transition morphisms. Every constructible sheaf of `Λ`-modules on `X_ét` is isomorphic
to the inverse image of a constructible sheaf on some `X_i` (Stacks 09YU, transported to mathlib's
site). -/
theorem exists_iso_inverseImage_of_isLimit (F : EtaleModules.{u, u + 1} Λ c.pt)
    (hF : IsConstructibleEtaleModule Λ F) :
    ∃ (i : I) (G : EtaleModules.{u, u + 1} Λ (D.obj (op i))), IsConstructibleEtaleModule Λ G ∧
      Nonempty ((etaleModuleInverseImage.{u, u + 1} Λ (c.π.app (op i))).obj G ≅ F) := by
  let B := coneSite D c
  let hX := coneSite_contains_pt D c
  let EX := SmallEtale.sheafEquiv B c.pt hX (ModuleCat.{u + 1} Λ)
  obtain ⟨i, G, hG, ⟨e⟩⟩ := smallEtaleStagesEssSurj_isConstructibleModuleSheaf B Λ
    (coneSiteDiagram D c) c hX hc haff (fun p ↦ inferInstanceAs (CompactSpace (D.obj (op p))))
    (fun p ↦ inferInstanceAs (QuasiSeparatedSpace (D.obj (op p))))
    ((etaleModuleToBoundedSite.{u, u + 1} Λ B hX).obj F)
    ((isConstructibleEtaleModule_iff_isConstructibleModuleSheaf.{u, u + 1} Λ B hX F).1 hF)
  let Ei := SmallEtale.sheafEquiv B (D.obj (op i)) (coneSite_contains_obj D c (op i))
    (ModuleCat.{u + 1} Λ)
  let p : B.obj c.pt hX ⟶ (coneSiteDiagram D c).obj (op i) :=
    ObjectProperty.homMk (c.π.app (op i))
  refine ⟨i, Ei.functor.obj G, ?_, ⟨?_⟩⟩
  · rw [isConstructibleEtaleModule_iff_isConstructibleModuleSheaf.{u, u + 1} Λ B
      (coneSite_contains_obj D c (op i))]
    exact isConstructibleModuleSheaf_congr.{u, u + 1, u + 1} B Λ _ (Ei.unitIso.app G) hG
  · exact EX.inverse.preimageIso
      (((boundedSiteInverseImageIso Λ B p).app (Ei.functor.obj G)).symm ≪≫
      (smallEtaleStageProjection B (ModuleCat.{u + 1} Λ) (coneSiteDiagram D c) c hX i).mapIso
        (Ei.unitIso.app G).symm ≪≫ e)

/-- Let `X = lim X_i` be the limit of a directed system of quasi-compact quasi-separated schemes
with affine transition morphisms. Two morphisms between constructible sheaves of `Λ`-modules on
`(X_i)_ét` which agree on `X` agree on some `X_j`, `j ≥ i` (Stacks 09YU, transported to mathlib's
site). -/
theorem exists_inverseImage_map_eq_of_isLimit {i : I}
    {F G : EtaleModules.{u, u + 1} Λ (D.obj (op i))} (hF : IsConstructibleEtaleModule Λ F)
    (hG : IsConstructibleEtaleModule Λ G) (a b : F ⟶ G)
    (h : (etaleModuleInverseImage.{u, u + 1} Λ (c.π.app (op i))).map a =
      (etaleModuleInverseImage.{u, u + 1} Λ (c.π.app (op i))).map b) :
    ∃ (j : I) (hij : i ≤ j), (etaleModuleInverseImage.{u, u + 1} Λ (D.map (homOfLE hij).op)).map a =
      (etaleModuleInverseImage.{u, u + 1} Λ (D.map (homOfLE hij).op)).map b := by
  let B := coneSite D c
  let hX := coneSite_contains_pt D c
  let R (k : I) := etaleModuleToBoundedSite.{u, u + 1} Λ B (coneSite_contains_obj D c (op k))
  let p : B.obj c.pt hX ⟶ (coneSiteDiagram D c).obj (op i) :=
    ObjectProperty.homMk (c.π.app (op i))
  have hB : ((smallEtaleStageProjection B (ModuleCat.{u + 1} Λ) (coneSiteDiagram D c) c hX i).map
      ((R i).map a)) = (smallEtaleStageProjection B (ModuleCat.{u + 1} Λ) (coneSiteDiagram D c) c
        hX i).map ((R i).map b) := by
    have ha := (boundedSiteInverseImageIso Λ B p).hom.naturality a
    have hb := (boundedSiteInverseImageIso Λ B p).hom.naturality b
    refine (((boundedSiteInverseImageIso Λ B p).app G).cancel_iso_hom_right _ _).1 ?_
    refine ha.trans (Eq.trans ?_ hb.symm)
    exact congrArg (fun t ↦ _ ≫ (etaleModuleToBoundedSite.{u, u + 1} Λ B hX).map t) h
  have hstages := smallEtaleStagesColimit_isConstructibleModuleSheaf B Λ
    (coneSiteDiagram D c) c hX hc haff (fun p ↦ inferInstanceAs (CompactSpace (D.obj (op p))))
    (fun p ↦ inferInstanceAs (QuasiSeparatedSpace (D.obj (op p))))
  have hF' := (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf.{u, u + 1} Λ B
    (coneSite_contains_obj D c (op i)) F).1 hF
  have hG' := (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf.{u, u + 1} Λ B
    (coneSite_contains_obj D c (op i)) G).1 hG
  obtain ⟨j, hij, hj⟩ := hstages.faithful i ((R i).obj F) ((R i).obj G) hF' hG'
    ((R i).map a) ((R i).map b) hB
  refine ⟨j, hij, ?_⟩
  let q : (coneSiteDiagram D c).obj (op j) ⟶ (coneSiteDiagram D c).obj (op i) :=
    (coneSiteDiagram D c).map (homOfLE hij).op
  have ha := (boundedSiteInverseImageIso Λ B q).hom.naturality a
  have hb := (boundedSiteInverseImageIso Λ B q).hom.naturality b
  refine (R j).map_injective ?_
  refine (((boundedSiteInverseImageIso Λ B q).app F).cancel_iso_hom_left _ _).1 ?_
  refine ha.symm.trans (Eq.trans ?_ hb)
  exact congrArg (fun t ↦ t ≫ _) hj

/-- Let `X = lim X_i` be the limit of a directed system of quasi-compact quasi-separated schemes
with affine transition morphisms. Every morphism on `X` between the inverse images of two
constructible sheaves of `Λ`-modules on `(X_i)_ét` is the inverse image of a morphism on some `X_j`,
`j ≥ i` (Stacks 09YU, transported to mathlib's site); the inverse images through `X_j` and directly
are identified by the composition isomorphism `etaleModuleInverseImageCompIso'`. -/
theorem exists_inverseImage_map_of_isLimit {i : I}
    {F G : EtaleModules.{u, u + 1} Λ (D.obj (op i))} (hF : IsConstructibleEtaleModule Λ F)
    (hG : IsConstructibleEtaleModule Λ G)
    (a : (etaleModuleInverseImage.{u, u + 1} Λ (c.π.app (op i))).obj F ⟶
      (etaleModuleInverseImage.{u, u + 1} Λ (c.π.app (op i))).obj G) :
    ∃ (j : I) (hij : i ≤ j)
      (b : (etaleModuleInverseImage.{u, u + 1} Λ (D.map (homOfLE hij).op)).obj F ⟶
        (etaleModuleInverseImage.{u, u + 1} Λ (D.map (homOfLE hij).op)).obj G),
      (etaleModuleInverseImageCompIso'.{u, u + 1} Λ (c.π.app (op j)) (D.map (homOfLE hij).op)
            (c.π.app (op i)) (c.w (homOfLE hij).op).symm).hom.app F ≫
          (etaleModuleInverseImage.{u, u + 1} Λ (c.π.app (op j))).map b ≫
          (etaleModuleInverseImageCompIso'.{u, u + 1} Λ (c.π.app (op j)) (D.map (homOfLE hij).op)
            (c.π.app (op i)) (c.w (homOfLE hij).op).symm).inv.app G = a := by
  let B := coneSite D c
  let hX := coneSite_contains_pt D c
  let R (k : I) := etaleModuleToBoundedSite.{u, u + 1} Λ B (coneSite_contains_obj D c (op k))
  let p : B.obj c.pt hX ⟶ (coneSiteDiagram D c).obj (op i) :=
    ObjectProperty.homMk (c.π.app (op i))
  have hstages := smallEtaleStagesColimit_isConstructibleModuleSheaf B Λ
    (coneSiteDiagram D c) c hX hc haff (fun p ↦ inferInstanceAs (CompactSpace (D.obj (op p))))
    (fun p ↦ inferInstanceAs (QuasiSeparatedSpace (D.obj (op p))))
  have hF' := (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf.{u, u + 1} Λ B
    (coneSite_contains_obj D c (op i)) F).1 hF
  have hG' := (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf.{u, u + 1} Λ B
    (coneSite_contains_obj D c (op i)) G).1 hG
  obtain ⟨j, hij, b, hb⟩ := hstages.full i ((R i).obj F) ((R i).obj G) hF' hG'
    ((boundedSiteInverseImageIso Λ B p).hom.app F ≫
      (etaleModuleToBoundedSite.{u, u + 1} Λ B hX).map a ≫
        (boundedSiteInverseImageIso Λ B p).inv.app G)
  let q : (coneSiteDiagram D c).obj (op j) ⟶ (coneSiteDiagram D c).obj (op i) :=
    (coneSiteDiagram D c).map (homOfLE hij).op
  let r : B.obj c.pt hX ⟶ (coneSiteDiagram D c).obj (op j) :=
    ObjectProperty.homMk (c.π.app (op j))
  let b' : (etaleModuleInverseImage.{u, u + 1} Λ (D.map (homOfLE hij).op)).obj F ⟶
      (etaleModuleInverseImage.{u, u + 1} Λ (D.map (homOfLE hij).op)).obj G :=
    (R j).preimage ((boundedSiteInverseImageIso Λ B q).inv.app F ≫ b ≫
      (boundedSiteInverseImageIso Λ B q).hom.app G)
  refine ⟨j, hij, b', (etaleModuleToBoundedSite.{u, u + 1} Λ B hX).map_injective ?_⟩
  have hw : r ≫ q = p := B.inclusion.map_injective (c.w (homOfLE hij).op)
  have hw' : c.π.app (op i) = c.π.app (op j) ≫ D.map (homOfLE hij).op :=
    (c.w (homOfLE hij).op).symm
  let γ := etaleModuleInverseImageCompIso'.{u, u + 1} Λ (c.π.app (op j)) (D.map (homOfLE hij).op)
    (c.π.app (op i)) hw'
  let Pj := smallEtaleStageProjection B (ModuleCat.{u + 1} Λ) (coneSiteDiagram D c) c hX j
  refine (map_comp₃ _ _ _ _).trans ?_
  exact comp_eq_of_isos
    (smallEtaleStageComparison B (ModuleCat.{u + 1} Λ) (coneSiteDiagram D c) c hX hij ((R i).obj F))
    ((boundedSiteInverseImageIso Λ B p).app F)
    (Pj.mapIso ((boundedSiteInverseImageIso Λ B q).app F))
    ((boundedSiteInverseImageIso Λ B r).app _)
    ((etaleModuleToBoundedSite.{u, u + 1} Λ B hX).mapIso (γ.app F))
    (smallEtaleStageComparison B (ModuleCat.{u + 1} Λ) (coneSiteDiagram D c) c hX hij ((R i).obj G))
    ((boundedSiteInverseImageIso Λ B p).app G)
    (Pj.mapIso ((boundedSiteInverseImageIso Λ B q).app G))
    ((boundedSiteInverseImageIso Λ B r).app _)
    ((etaleModuleToBoundedSite.{u, u + 1} Λ B hX).mapIso (γ.app G))
    (boundedSiteInverseImageIso_comp' Λ B r q p hw hw' F)
    (boundedSiteInverseImageIso_comp' Λ B r q p hw hw' G)
    (Pj.map b) ((etaleModuleToBoundedSite.{u, u + 1} Λ B hX).map a) (Pj.map ((R j).map b')) _
    ((congrArg Pj.map ((R j).map_preimage _)).trans (map_comp₃ _ _ _ _))
    ((boundedSiteInverseImageIso Λ B r).hom.naturality b') hb

end AlgebraicGeometry.Scheme
