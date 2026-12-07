/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXI.HomSchemeAnyBase
import SGA.SGA3.ExposeIX.RigiditySeparated
import SGA.SGA3.ExposeX.QuasiIsotrivial

/-!
# SGA 3, Exposé VI_B, 10.2 and Exposé IX, 5.1 over any base

* `exists_homSections_model`, `exists_homSections_eq`: VI_B 10.2. Homomorphisms of group schemes over a limit come from a member of the system,
  and two of them which agree over the limit agree over some member of the system.
* `exists_opens_agreeOver_of_finitePresentation`: IX 5.1 over any base. Let `u, v : H ⟶ G` be homomorphisms, with `H` of multiplicative type
  and of finite type, and `G` of finite presentation. If `u_s = v_s` and `u_s` is central, then `u = v` over a neighbourhood of `s`.
* `isClopen_agree_of_finitePresentation`, `agreeOver_of_forall_of_finitePresentation`: IX 5.3.
* `isCentralHom_of_forall_of_finitePresentation`: IX 5.6 b).
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX GroupScheme

namespace SGA.SGA3.ExposeXI

section Sections

variable {S : Scheme.{u}} {H G : Grp (Over S)} {T T' : Over S}

/-- The homomorphism `φ` over `T`, as a morphism `H × T ⟶ G`. -/
noncomputable def sectionsMap (φ : HomSections H G T) : H.X ⊗ T ⟶ G.X := φ.app (snd H.X T) (fst H.X T)

lemma lift_sectionsMap (φ : HomSections H G T) {Z : Over S} (f : Z ⟶ T) (x : Z ⟶ H.X) : lift x f ≫ sectionsMap φ = φ.app f x := by
  rw [sectionsMap, ← φ.app_comp, lift_snd, lift_fst]

lemma sectionsMap_injective {φ ψ : HomSections H G T} (h : sectionsMap φ = sectionsMap ψ) : φ = ψ :=
  HomSections.ext_app fun Z f x ↦ by rw [← lift_sectionsMap, ← lift_sectionsMap, h]

lemma whiskerLeft_sectionsMap (φ : HomSections H G T) (g : T' ⟶ T) : (H.X ◁ g) ≫ sectionsMap φ = sectionsMap (φ.res g) := by
  have h : H.X ◁ g = lift (fst H.X T') (snd H.X T' ≫ g) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [whiskerLeft_fst, lift_fst]
    · rw [whiskerLeft_snd, lift_snd]
  rw [h, lift_sectionsMap]
  rfl

/-- A homomorphism over `T`, from a morphism `H × T ⟶ G`. -/
noncomputable def sectionsOfMap (f : H.X ⊗ T ⟶ G.X)
    (hf : lift ((fst (H.X ⊗ H.X) T ≫ fst H.X H.X) * (fst (H.X ⊗ H.X) T ≫ snd H.X H.X)) (snd _ _) ≫ f =
      (lift (fst (H.X ⊗ H.X) T ≫ fst H.X H.X) (snd _ _) ≫ f) * (lift (fst (H.X ⊗ H.X) T ≫ snd H.X H.X) (snd _ _) ≫ f)) :
    HomSections H G T :=
  HomSections.mk' (fun _ t x ↦ lift x t ≫ f) (fun Z t x y ↦ by
    have h : lift (lift x y) t ≫ _ = lift (lift x y) t ≫ _ := congrArg (lift (lift x y) t ≫ ·) hf
    have e (a : (H.X ⊗ H.X) ⊗ T ⟶ H.X) : lift (lift x y) t ≫ lift a (snd _ _) ≫ f = lift (lift (lift x y) t ≫ a) t ≫ f := by
      rw [← Category.assoc, comp_lift, lift_snd]
    rw [MonObj.comp_mul, e, e, e, MonObj.comp_mul, lift_fst_assoc, lift_fst_assoc, lift_fst, lift_snd] at h
    exact h) fun _ _ t h x ↦ by rw [← Category.assoc, comp_lift]

lemma sectionsMap_sectionsOfMap (f : H.X ⊗ T ⟶ G.X) (hf) : sectionsMap (sectionsOfMap (H := H) f hf) = f := by
  change lift (fst H.X T) (snd H.X T) ≫ f = f
  rw [lift_fst_snd, Category.id_comp]

/-- The values of the homomorphism `φ` over `T` commute with all points of `G`. -/
def IsCentralSections (φ : HomSections H G T) : Prop :=
  ∀ ⦃Z : Over S⦄ (f : Z ⟶ T) (x : Z ⟶ H.X) (g : Z ⟶ G.X), Commute g (φ.app f x)

lemma IsCentralSections.res {φ : HomSections H G T} (hφ : IsCentralSections φ) (g : T' ⟶ T) : IsCentralSections (φ.res g) :=
  fun _ f x y ↦ hφ (f ≫ g) x y

lemma agreeOver_homOfSectionsOver (φ ψ : HomSections H G T) (P : Over T.left) :
    AgreeOver (homOfSectionsOver φ) (homOfSectionsOver ψ) P ↔ φ.res (mapHom P) = ψ.res (mapHom P) := by
  constructor
  · intro h
    refine HomSections.ext_app fun Z f x ↦ ?_
    let Z' : Over T.left := Over.mk (f.left ≫ P.hom)
    let i : Z ⟶ (Over.map T.hom).obj Z' := Over.homMk (𝟙 _) ((Category.id_comp _).trans ((Category.assoc _ _ _).trans (Over.w f)))
    let i' : (Over.map T.hom).obj Z' ⟶ Z := Over.homMk (𝟙 _) ((Category.id_comp _).trans ((Category.assoc _ _ _).trans (Over.w f)).symm)
    have hi : i ≫ i' = 𝟙 _ := Over.OverMorphism.ext (Category.id_comp _)
    have hf : f ≫ mapHom P = i ≫ mapHom Z' := Over.OverMorphism.ext (Category.id_comp _).symm
    have h1 := h (Over.homMk f.left rfl : Z' ⟶ P) ((GroupScheme.pointsMulEquiv T.hom H.X Z').symm (i' ≫ x))
    have h2 := congrArg (GroupScheme.pointsMulEquiv T.hom G.X Z') h1
    have e1 := comp_homOfSectionsOver φ ((GroupScheme.pointsMulEquiv T.hom H.X Z').symm (i' ≫ x))
    have e2 := comp_homOfSectionsOver ψ ((GroupScheme.pointsMulEquiv T.hom H.X Z').symm (i' ≫ x))
    rw [MulEquiv.apply_symm_apply] at e1 e2
    have h3 : φ.app (mapHom Z') (i' ≫ x) = ψ.app (mapHom Z') (i' ≫ x) := e1.symm.trans (h2.trans e2)
    have hx : x = i ≫ i' ≫ x := by rw [← Category.assoc, hi, Category.id_comp]
    rw [HomSections.res_app, HomSections.res_app, hf, hx, φ.app_comp, ψ.app_comp, h3]
  · intro h Z z x
    refine (GroupScheme.pointsMulEquiv T.hom G.X Z).injective ?_
    refine (comp_homOfSectionsOver φ x).trans (Eq.trans ?_ (comp_homOfSectionsOver ψ x).symm)
    have hz : (mapHom Z : (Over.map T.hom).obj Z ⟶ T) = (Over.map T.hom).map z ≫ mapHom P := Over.OverMorphism.ext (Over.w z).symm
    have h1 := congrArg (fun χ : HomSections H G ((Over.map T.hom).obj P) ↦
      χ.app ((Over.map T.hom).map z) (GroupScheme.pointsMulEquiv T.hom H.X Z x)) h
    rw [hz]
    exact h1

lemma centralOver_homOfSectionsOver (φ : HomSections H G T) (P : Over T.left) :
    CentralOver (homOfSectionsOver φ) P ↔ IsCentralSections (φ.res (mapHom P)) := by
  constructor
  · intro h Z f x g
    let Z' : Over T.left := Over.mk (f.left ≫ P.hom)
    let i : Z ⟶ (Over.map T.hom).obj Z' := Over.homMk (𝟙 _) ((Category.id_comp _).trans ((Category.assoc _ _ _).trans (Over.w f)))
    let i' : (Over.map T.hom).obj Z' ⟶ Z := Over.homMk (𝟙 _) ((Category.id_comp _).trans ((Category.assoc _ _ _).trans (Over.w f)).symm)
    have hi : i ≫ i' = 𝟙 _ := Over.OverMorphism.ext (Category.id_comp _)
    have hf : f ≫ mapHom P = i ≫ mapHom Z' := Over.OverMorphism.ext (Category.id_comp _).symm
    have h1 := h (Over.homMk f.left rfl : Z' ⟶ P) ((GroupScheme.pointsMulEquiv T.hom H.X Z').symm (i' ≫ x))
      ((GroupScheme.pointsMulEquiv T.hom G.X Z').symm (i' ≫ g))
    have e1 := comp_homOfSectionsOver φ ((GroupScheme.pointsMulEquiv T.hom H.X Z').symm (i' ≫ x))
    rw [MulEquiv.apply_symm_apply] at e1
    have h2 := congrArg (GroupScheme.pointsMulEquiv T.hom G.X Z') h1.eq
    have h3 : (i' ≫ g) * φ.app (mapHom Z') (i' ≫ x) = φ.app (mapHom Z') (i' ≫ x) * (i' ≫ g) := by
      rw [← e1]
      refine Eq.trans ?_ (h2.trans ?_)
      · refine Eq.trans ?_ (map_mul (GroupScheme.pointsMulEquiv T.hom G.X Z') _ _).symm
        rw [MulEquiv.apply_symm_apply]
        rfl
      · refine (map_mul (GroupScheme.pointsMulEquiv T.hom G.X Z') _ _).trans ?_
        rw [MulEquiv.apply_symm_apply]
        rfl
    have hx : x = i ≫ i' ≫ x := by rw [← Category.assoc, hi, Category.id_comp]
    have hg : g = i ≫ i' ≫ g := by rw [← Category.assoc, hi, Category.id_comp]
    rw [HomSections.res_app, hf, hx, hg, φ.app_comp]
    change _ * _ = _ * _
    rw [← MonObj.comp_mul, h3, MonObj.comp_mul]
  · intro h Z z x g
    have hz : (mapHom Z : (Over.map T.hom).obj Z ⟶ T) = (Over.map T.hom).map z ≫ mapHom P := Over.OverMorphism.ext (Over.w z).symm
    have h1 := h ((Over.map T.hom).map z) (GroupScheme.pointsMulEquiv T.hom H.X Z x) (GroupScheme.pointsMulEquiv T.hom G.X Z g)
    have e1 := comp_homOfSectionsOver φ x
    rw [hz] at e1
    refine (GroupScheme.pointsMulEquiv T.hom G.X Z).injective ?_
    refine (map_mul (GroupScheme.pointsMulEquiv T.hom G.X Z) _ _).trans (Eq.trans ?_ (map_mul (GroupScheme.pointsMulEquiv T.hom G.X Z) _ _).symm)
    have h2 := h1.eq
    rw [HomSections.res_app] at h2
    refine (congrArg (_ * ·) e1).trans (h2.trans (congrArg (· * _) e1.symm))

/-- A homomorphism of base changes is determined by the homomorphism over `T` which it defines. -/
lemma homOfSectionsOver_sectionsOfHom (u : (GroupScheme.baseChange T.hom).obj H ⟶ (GroupScheme.baseChange T.hom).obj G) :
    homOfSectionsOver (sectionsOfHom u) = u := by
  refine Grp.hom_ext _ _ ?_
  have key {Z : Over T.left} (x : Z ⟶ ((GroupScheme.baseChange T.hom).obj H).X) :
      x ≫ (homOfSectionsOver (sectionsOfHom u)).hom.hom = x ≫ u.hom.hom := by
    refine (GroupScheme.pointsMulEquiv T.hom G.X Z).injective ?_
    refine (comp_homOfSectionsOver _ x).trans ?_
    have hZ : overLeft (mapHom Z) = Z := rfl
    have h1 : leftPoints H (mapHom Z) (GroupScheme.pointsMulEquiv T.hom H.X Z x) = x := by
      refine (GroupScheme.pointsMulEquiv T.hom H.X Z).injective ?_
      refine (MulEquiv.apply_symm_apply (GroupScheme.pointsMulEquiv T.hom H.X Z) _).trans ?_
      refine Over.OverMorphism.ext ?_
      change 𝟙 _ ≫ (GroupScheme.pointsMulEquiv T.hom H.X Z x).left = _
      rw [Category.id_comp]
    have h2 : (sectionsOfHom u).app (mapHom Z) (GroupScheme.pointsMulEquiv T.hom H.X Z x) =
        (leftPoints G (mapHom Z)).symm (leftPoints H (mapHom Z) (GroupScheme.pointsMulEquiv T.hom H.X Z x) ≫ u.hom.hom) := rfl
    rw [h2, h1]
    refine (leftPoints G (mapHom Z)).injective ?_
    refine (MulEquiv.apply_symm_apply _ _).trans ?_
    refine (GroupScheme.pointsMulEquiv T.hom G.X Z).injective ?_
    refine Eq.trans ?_ (MulEquiv.apply_symm_apply (GroupScheme.pointsMulEquiv T.hom G.X Z) _).symm
    refine Over.OverMorphism.ext ?_
    change (GroupScheme.pointsMulEquiv T.hom G.X Z (x ≫ u.hom.hom)).left = 𝟙 _ ≫ (GroupScheme.pointsMulEquiv T.hom G.X Z (x ≫ u.hom.hom)).left
    rw [Category.id_comp]
  simpa using key (𝟙 _)

end Sections

section Limit

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {E : I ⥤ Scheme.{u}} [∀ {i j} (f : i ⟶ j), IsAffineHom (E.map f)]
  [∀ i, CompactSpace (E.obj i)] [∀ i, QuasiSeparatedSpace (E.obj i)] {c : Cone E} (hc : IsLimit c) {j : I} {H G : Grp (Over (E.obj j))}
  [QuasiCompact H.X.hom] [QuasiSeparated H.X.hom]

include hc in
/-- VI_B 10.2, existence: let `H` and `G` be group schemes over `E j`, with `H` quasi-compact and quasi-separated and `G` locally of finite
presentation. Every homomorphism `H ⟶ G` over the limit comes from a homomorphism over a member of the system. (SGA: both are of finite
presentation.) -/
theorem exists_homSections_model [LocallyOfFinitePresentation G.X.hom] (φ : HomSections H G (stageInf c j)) :
    ∃ (l : Over j) (ψ : HomSections H G (stage E l)), ψ.res (stagePi c l) = φ := by
  obtain ⟨l, b, hb⟩ := stageHom_exists hc (sectionsMap φ)
  -- the map is multiplicative over the limit
  let x : (H.X ⊗ H.X) ⊗ stage E l ⟶ H.X := fst _ _ ≫ fst _ _
  let y : (H.X ⊗ H.X) ⊗ stage E l ⟶ H.X := fst _ _ ≫ snd _ _
  have hlift {k : Over j} (w : H.X ⊗ stageInf c j ⟶ G.X) (p : stageInf c j ⟶ stage E k) (d : H.X ⊗ stage E k ⟶ G.X) (hd : (H.X ◁ p) ≫ d = w)
      {Z : Over (E.obj j)} (f : Z ⟶ stageInf c j) (z : Z ⟶ H.X) : lift z (f ≫ p) ≫ d = lift z f ≫ w := by
    rw [← hd, ← Category.assoc, lift_whiskerLeft]
  have hmul : ((H.X ⊗ H.X) ◁ stagePi c l) ≫ lift (x * y) (snd _ _) ≫ b =
      ((H.X ⊗ H.X) ◁ stagePi c l) ≫ ((lift x (snd _ _) ≫ b) * (lift y (snd _ _) ≫ b)) := by
    have e (a : (H.X ⊗ H.X) ⊗ stage E l ⟶ H.X) : ((H.X ⊗ H.X) ◁ stagePi c l) ≫ lift a (snd _ _) ≫ b =
        φ.app (snd _ _) (((H.X ⊗ H.X) ◁ stagePi c l) ≫ a) := by
      rw [← Category.assoc, comp_lift, whiskerLeft_snd, hlift _ _ _ hb, lift_sectionsMap]
    rw [MonObj.comp_mul, e, e, e, MonObj.comp_mul, φ.app_mul]
  obtain ⟨k, g, hg⟩ := stageHom_unique hc _ _ hmul
  let f : H.X ⊗ stage E k ⟶ G.X := (H.X ◁ stageMap E g) ≫ b
  have hf : lift ((fst (H.X ⊗ H.X) (stage E k) ≫ fst H.X H.X) * (fst (H.X ⊗ H.X) (stage E k) ≫ snd H.X H.X)) (snd _ _) ≫ f =
      (lift (fst (H.X ⊗ H.X) (stage E k) ≫ fst H.X H.X) (snd _ _) ≫ f) *
        (lift (fst (H.X ⊗ H.X) (stage E k) ≫ snd H.X H.X) (snd _ _) ≫ f) := by
    have e (a : H.X ⊗ H.X ⟶ H.X) : ((H.X ⊗ H.X) ◁ stageMap E g) ≫ lift (fst _ _ ≫ a) (snd _ _) ≫ b = lift (fst _ _ ≫ a) (snd _ _) ≫ f := by
      rw [← Category.assoc, comp_lift, whiskerLeft_snd, whiskerLeft_fst_assoc, ← Category.assoc, lift_whiskerLeft]
    have h1 : x * y = fst _ _ ≫ (fst H.X H.X * snd H.X H.X) := (MonObj.comp_mul _ _ _).symm
    rw [h1, e, MonObj.comp_mul] at hg
    refine hg.trans ?_
    rw [MonObj.comp_mul]
    exact congrArg₂ (· * ·) (e (fst H.X H.X)) (e (snd H.X H.X))
  refine ⟨k, sectionsOfMap f hf, sectionsMap_injective ?_⟩
  rw [← whiskerLeft_sectionsMap, sectionsMap_sectionsOfMap, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, stagePi_stageMap, hb]

include hc in
/-- VI_B 10.2, uniqueness: two homomorphisms over a member of the system which agree over the limit agree over some member of the system. -/
theorem exists_homSections_eq [LocallyOfFiniteType G.X.hom] {k : Over j} (ψ ψ' : HomSections H G (stage E k))
    (h : ψ.res (stagePi c k) = ψ'.res (stagePi c k)) : ∃ (l : Over j) (g : l ⟶ k), ψ.res (stageMap E g) = ψ'.res (stageMap E g) := by
  obtain ⟨l, g, hg⟩ := stageHom_unique hc (sectionsMap ψ) (sectionsMap ψ') (by
    rw [whiskerLeft_sectionsMap, whiskerLeft_sectionsMap, h])
  exact ⟨l, g, sectionsMap_injective (by rw [← whiskerLeft_sectionsMap, ← whiskerLeft_sectionsMap, hg])⟩

/-- The underlying scheme over `E j` of a scheme over the limit can be formed through every member of the system. -/
noncomputable def stageIso {l : Over j} (P : Over c.pt) :
    (Over.map (stageInf c j).hom).obj P ≅ (Over.map (stage E l).hom).obj ((Over.map (c.π.app l.left)).obj P) :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ (P.hom ≫ c.π.app l.left) ≫ E.map l.hom = P.hom ≫ c.π.app j
    rw [Category.id_comp, Category.assoc, c.w l.hom])

omit [IsCofiltered I] [∀ {i j} (f : i ⟶ j), IsAffineHom (E.map f)] [∀ i, CompactSpace (E.obj i)] [∀ i, QuasiSeparatedSpace (E.obj i)] in
lemma stageIso_mapHom {l : Over j} (P : Over c.pt) :
    (stageIso (E := E) (l := l) P).hom ≫ mapHom (T := stage E l) ((Over.map (c.π.app l.left)).obj P) =
      mapHom (T := stageInf c j) P ≫ stagePi c l := Over.OverMorphism.ext (Category.id_comp _)

omit [IsCofiltered I] [∀ {i j} (f : i ⟶ j), IsAffineHom (E.map f)] [∀ i, CompactSpace (E.obj i)] [∀ i, QuasiSeparatedSpace (E.obj i)]
  [QuasiCompact H.X.hom] [QuasiSeparated H.X.hom] in
/-- Agreement over a scheme over the limit can be checked at a member of the system. -/
lemma agreeOver_stage_iff {l : Over j} (ψ ψ' : HomSections H G (stage E l)) (P : Over c.pt) :
    AgreeOver (homOfSectionsOver (ψ.res (stagePi c l))) (homOfSectionsOver (ψ'.res (stagePi c l))) P ↔
      AgreeOver (homOfSectionsOver ψ) (homOfSectionsOver ψ') ((Over.map (c.π.app l.left)).obj P) := by
  refine (agreeOver_homOfSectionsOver (T := stageInf c j) _ _ P).trans (Iff.trans ?_ (agreeOver_homOfSectionsOver ψ ψ' _).symm)
  rw [← res_comp, ← res_comp, ← stageIso_mapHom, res_comp, res_comp]
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg (HomSections.res _) h⟩
  -- restriction along an isomorphism is injective
  have key (χ : HomSections H G ((Over.map (stage E l).hom).obj ((Over.map (c.π.app l.left)).obj P))) :
      (χ.res (stageIso (E := E) (l := l) P).hom).res (stageIso (E := E) (l := l) P).inv = χ := by
    refine HomSections.ext_app fun Z f x ↦ ?_
    rw [HomSections.res_app, HomSections.res_app, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← key (ψ.res _), ← key (ψ'.res _), h]

omit [IsCofiltered I] [∀ {i j} (f : i ⟶ j), IsAffineHom (E.map f)] [∀ i, CompactSpace (E.obj i)] [∀ i, QuasiSeparatedSpace (E.obj i)]
  [QuasiCompact H.X.hom] [QuasiSeparated H.X.hom] in
/-- A homomorphism which is central over a scheme over the limit is central at a member of the system. -/
lemma centralOver_stage {l : Over j} (ψ : HomSections H G (stage E l)) (P : Over c.pt)
    (h : CentralOver (homOfSectionsOver (ψ.res (stagePi c l))) P) :
    CentralOver (homOfSectionsOver ψ) ((Over.map (c.π.app l.left)).obj P) := by
  have h1 : IsCentralSections ((ψ.res (stagePi c l)).res (mapHom (T := stageInf c j) P)) :=
    (centralOver_homOfSectionsOver (T := stageInf c j) (ψ.res (stagePi c l)) P).mp h
  rw [← res_comp, ← stageIso_mapHom, res_comp] at h1
  refine (centralOver_homOfSectionsOver ψ _).mpr fun Z f x g ↦ ?_
  have h2 := h1 (f ≫ (stageIso (E := E) (l := l) P).inv) x g
  rw [HomSections.res_app, Category.assoc, Iso.inv_hom_id, Category.comp_id] at h2
  exact h2

end Limit

section Rigidity

/-- "Central" descends along faithfully flat and quasi-compact morphisms. -/
lemma centralOver_of_fpqc {S : Scheme.{u}} {H G : Grp (Over S)} {u : H ⟶ G} {P P' : Over S} (f : P' ⟶ P) [Flat f.left] [Surjective f.left]
    [QuasiCompact f.left] (h : CentralOver u P') : CentralOver u P := by
  intro T t x g
  have hsq := IsPullback.of_hasPullback t f
  have hsql : IsPullback (pullback.fst t f).left (pullback.snd t f).left t.left f.left := hsq.map (Over.forget S)
  have h1 : Flat (pullback.fst t f).left := MorphismProperty.of_isPullback (P := @Flat) hsql.flip ‹_›
  have h2 : Surjective (pullback.fst t f).left := MorphismProperty.of_isPullback (P := @Surjective) hsql.flip ‹_›
  have h3 : QuasiCompact (pullback.fst t f).left := MorphismProperty.of_isPullback (P := @QuasiCompact) hsql.flip ‹_›
  have := epi_of_fpqc (pullback.fst t f)
  change _ * _ = _ * _
  rw [← cancel_epi (pullback.fst t f), MonObj.comp_mul, MonObj.comp_mul, ← Category.assoc]
  exact h (pullback.snd t f) _ _

/-- "Central" over the fibre at a point and over an extension of its residue field. -/
lemma centralOver_fibre_of {S : Scheme.{u}} {H G : Grp (Over S)} {u : H ⟶ G} (P : Over S) (p : P.left)
    (h : CentralOver u (Over.mk (P.left.fromSpecResidueField p ≫ P.hom))) : CentralOver u (fibreOver (P.hom p)) := by
  let f : Over.mk (P.left.fromSpecResidueField p ≫ P.hom) ⟶ fibreOver (P.hom p) :=
    Over.homMk (Spec.map (P.hom.residueFieldMap p)) (P.hom.SpecMap_residueFieldMap_fromSpecResidueField p)
  have h1 : Flat f.left := by
    let := (P.hom.residueFieldMap p).hom.toAlgebra
    exact Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat (S.residueField (P.hom p))
      (P.left.residueField p)))
  have h2 : Surjective f.left := by
    refine ⟨fun y ↦ ⟨IsLocalRing.closedPoint (P.left.residueField p), ?_⟩⟩
    exact Subsingleton.elim (α := PrimeSpectrum (S.residueField (P.hom p))) _ _
  have h3 : QuasiCompact f.left := inferInstanceAs (QuasiCompact (Spec.map (P.hom.residueFieldMap p)))
  exact centralOver_of_fpqc f h

variable {S : Scheme.{u}} {H G H' G' : Grp (Over S)} {u v : H ⟶ G}

lemma agreeOver_iso_iff (eH : H ≅ H') (eG : G ≅ G') (P : Over S) :
    AgreeOver (eH.inv ≫ u ≫ eG.hom) (eH.inv ≫ v ≫ eG.hom) P ↔ AgreeOver u v P := by
  have h1 : eH.hom.hom.hom ≫ eH.inv.hom.hom = 𝟙 _ := congr(($(eH.hom_inv_id)).hom.hom)
  have h2 : eG.hom.hom.hom ≫ eG.inv.hom.hom = 𝟙 _ := congr(($(eG.hom_inv_id)).hom.hom)
  constructor
  · intro h T t x
    have h3 : (x ≫ eH.hom.hom.hom) ≫ eH.inv.hom.hom ≫ u.hom.hom ≫ eG.hom.hom.hom =
        (x ≫ eH.hom.hom.hom) ≫ eH.inv.hom.hom ≫ v.hom.hom ≫ eG.hom.hom.hom := h t (x ≫ eH.hom.hom.hom)
    have h4 := congrArg (· ≫ eG.inv.hom.hom) h3
    simpa only [Category.assoc, reassoc_of% h1, h2, Category.comp_id] using h4
  · intro h T t x
    have h3 : (x ≫ eH.inv.hom.hom) ≫ u.hom.hom = (x ≫ eH.inv.hom.hom) ≫ v.hom.hom := h t _
    change x ≫ eH.inv.hom.hom ≫ u.hom.hom ≫ eG.hom.hom.hom = x ≫ eH.inv.hom.hom ≫ v.hom.hom ≫ eG.hom.hom.hom
    rw [← Category.assoc, ← Category.assoc, h3, Category.assoc, Category.assoc]

lemma centralOver_iso (eH : H ≅ H') (eG : G ≅ G') {P : Over S} (h : CentralOver u P) : CentralOver (eH.inv ≫ u ≫ eG.hom) P := by
  intro T t x g
  have h2 : eG.inv.hom.hom ≫ eG.hom.hom.hom = 𝟙 _ := congr(($(eG.inv_hom_id)).hom.hom)
  have h1 := h t (x ≫ eH.inv.hom.hom) (g ≫ eG.inv.hom.hom)
  have h3 : ((g ≫ eG.inv.hom.hom) * ((x ≫ eH.inv.hom.hom) ≫ u.hom.hom)) ≫ eG.hom.hom.hom =
      (((x ≫ eH.inv.hom.hom) ≫ u.hom.hom) * (g ≫ eG.inv.hom.hom)) ≫ eG.hom.hom.hom := congrArg (· ≫ eG.hom.hom.hom) h1.eq
  rw [MonObj.mul_comp, MonObj.mul_comp, Category.assoc, h2, Category.comp_id, Category.assoc, Category.assoc] at h3
  exact h3

/-- IX 5.1 over an affine base, for a diagonalizable group. -/
lemma exists_opens_agreeOver_spec (A : CommRingCat.{u}) {M : Type u} [CommGroup M] [Group.FG M] {H G : Grp (Over (Spec A))} {u v : H ⟶ G}
    (hH : IsSplitBy H M) [LocallyOfFinitePresentation G.X.hom] [QuasiCompact G.X.hom] [QuasiSeparated G.X.hom] (s : Spec A)
    (huv : AgreeOver u v (fibreOver s)) (hu : CentralOver u (fibreOver s)) :
    ∃ U : (Spec A).Opens, s ∈ U ∧ AgreeOver u v (Over.mk U.ι) := by
  let E := Algebra.FGSubalgebra.schemeDiagram ℤ A
  let c : Cone E := Algebra.FGSubalgebra.specCone ℤ A
  have hc : IsLimit c := Algebra.FGSubalgebra.isLimitSpecCone ℤ A
  obtain ⟨i, G', h1, h2, h3, ⟨eG⟩⟩ := exists_grp_model (E := E) (c := c) hc G
  let H' : Grp (Over (E.obj i)) := Grp.mk (diagonalizableGroup (E.obj i) M)
  have q1 : QuasiCompact H'.X.hom := inferInstanceAs (QuasiCompact (diagonalizableGroup (E.obj i) M).hom)
  have q2 : QuasiSeparated H'.X.hom := inferInstanceAs (QuasiSeparated (diagonalizableGroup (E.obj i) M).hom)
  obtain ⟨eH₀⟩ := hH
  let eH : H ≅ (GroupScheme.baseChange (c.π.app i)).obj H' := eH₀ ≪≫ (baseChangeDiagonalizableGroupIso (c.π.app i)).symm
  let u' : (GroupScheme.baseChange (stageInf c i).hom).obj H' ⟶ (GroupScheme.baseChange (stageInf c i).hom).obj G' := eH.inv ≫ u ≫ eG.hom
  let v' : (GroupScheme.baseChange (stageInf c i).hom).obj H' ⟶ (GroupScheme.baseChange (stageInf c i).hom).obj G' := eH.inv ≫ v ≫ eG.hom
  -- the homomorphisms come from a member of the system
  obtain ⟨l₁, ψ₁, hψ₁⟩ := exists_homSections_model hc (sectionsOfHom (T := stageInf c i) u')
  obtain ⟨l₂, ψ₂, hψ₂⟩ := exists_homSections_model hc (sectionsOfHom (T := stageInf c i) v')
  let l := IsCofiltered.min l₁ l₂
  let g₁ : l ⟶ l₁ := IsCofiltered.minToLeft _ _
  let g₂ : l ⟶ l₂ := IsCofiltered.minToRight _ _
  let a : HomSections H' G' (stage E l) := ψ₁.res (stageMap E g₁)
  let b : HomSections H' G' (stage E l) := ψ₂.res (stageMap E g₂)
  have ha : homOfSectionsOver (a.res (stagePi c l)) = u' := by
    have : a.res (stagePi c l) = sectionsOfHom (T := stageInf c i) u' := by rw [← hψ₁, ← stagePi_stageMap g₁, res_comp]
    rw [this]
    exact homOfSectionsOver_sectionsOfHom (T := stageInf c i) u'
  have hb : homOfSectionsOver (b.res (stagePi c l)) = v' := by
    have : b.res (stagePi c l) = sectionsOfHom (T := stageInf c i) v' := by rw [← hψ₂, ← stagePi_stageMap g₂, res_comp]
    rw [this]
    exact homOfSectionsOver_sectionsOfHom (T := stageInf c i) v'
  have hagree (P : Over (Spec A)) : AgreeOver u v P ↔ AgreeOver (homOfSectionsOver a) (homOfSectionsOver b) ((Over.map (c.π.app l.left)).obj P) := by
    have h4 := agreeOver_stage_iff (c := c) a b P
    rw [ha, hb] at h4
    exact (agreeOver_iso_iff eH eG P).symm.trans h4
  have hcentral (P : Over (Spec A)) (hP : CentralOver u P) : CentralOver (homOfSectionsOver a) ((Over.map (c.π.app l.left)).obj P) :=
    centralOver_stage (c := c) a P (ha ▸ centralOver_iso eH eG hP)
  -- the noetherian case
  let S₀ : Scheme.{u} := E.obj l.left
  have hN : IsNoetherian S₀ := inferInstanceAs (IsNoetherian ((Algebra.FGSubalgebra.schemeDiagram ℤ A).obj l.left))
  let π : Spec A ⟶ S₀ := c.π.app l.left
  let P₀ : Over S₀ := Over.mk π
  have hHm : IsMultiplicativeType ((GroupScheme.baseChange (stage E l).hom).obj H') :=
    (isMultiplicativeType_diagonalizableGroup (E.obj i) M).baseChange _
  have hHf : LocallyOfFiniteType ((GroupScheme.baseChange (stage E l).hom).obj H').X.hom := by
    have : LocallyOfFiniteType H'.X.hom := inferInstanceAs (LocallyOfFiniteType (diagonalizableGroup (E.obj i) M).hom)
    exact inferInstanceAs (LocallyOfFiniteType (pullback.snd H'.X.hom (stage E l).hom))
  have huv₀ : AgreeOver (homOfSectionsOver a) (homOfSectionsOver b) (fibreOver (S := S₀) (π s)) :=
    (agreeOver_fibre_iff P₀ s).mp ((hagree _).mp huv)
  have hu₀ : CentralOver (homOfSectionsOver a) (fibreOver (S := S₀) (π s)) := centralOver_fibre_of P₀ s (hcentral _ hu)
  obtain ⟨U₀, hsU, hU⟩ := exists_opens_agreeOver (S := S₀) hHm (π s) huv₀ hu₀
  exact ⟨π ⁻¹ᵁ U₀, hsU, (hagree _).mpr (hU.of_hom (Over.homMk (π ∣_ U₀) (morphismRestrict_ι π U₀)))⟩

variable (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom] [LocallyOfFinitePresentation G.X.hom] [QuasiCompact G.X.hom]
  [QuasiSeparated G.X.hom]

include hH in
/-- IX 5.1 over any base: let `u, v : H ⟶ G` be homomorphisms, with `H` of multiplicative type and of finite type, and `G` of finite
presentation. Let `s` be a point of `S` such that `u_s = v_s` and `u_s` is central. Then `u` and `v` agree over an open neighbourhood of `s`. -/
theorem exists_opens_agreeOver_of_finitePresentation (s : S) (huv : AgreeOver u v (fibreOver s)) (hu : CentralOver u (fibreOver s)) :
    ∃ U : S.Opens, s ∈ U ∧ AgreeOver u v (Over.mk U.ι) := by
  -- pass to an étale neighbourhood which is affine, where `H` is diagonalizable
  obtain ⟨V, f, y, hf, hy, M, _, hM⟩ := exists_etale_isDiagonalizable hH s
  obtain ⟨_, ⟨W, hW, rfl⟩, hyW, -⟩ := V.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  let A : CommRingCat.{u} := Γ(V, W)
  let i : Spec A ⟶ V := IsAffineOpen.fromSpec hW
  obtain ⟨z, hz⟩ : y ∈ Set.range i := by
    rw [IsAffineOpen.range_fromSpec]
    exact hyW
  let k : Spec A ⟶ S := i ≫ f
  have hkz : k z = s := by rw [Scheme.Hom.comp_apply, hz, hy]
  have hMk : IsSplitBy ((GroupScheme.baseChange k).obj H) M := IsSplitBy.of_comp hM i rfl
  have hne : Nonempty (Spec A) := ⟨z⟩
  have hfg : LocallyOfFiniteType ((GroupScheme.baseChange k).obj H).X.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd H.X.hom k))
  have : Group.FG M := IsSplitBy.fg (𝟙 (Spec A)) (IsSplitBy.baseChange hMk (𝟙 _))
  have g1 : LocallyOfFinitePresentation ((GroupScheme.baseChange k).obj G).X.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd G.X.hom k))
  have g2 : QuasiCompact ((GroupScheme.baseChange k).obj G).X.hom := inferInstanceAs (QuasiCompact (pullback.snd G.X.hom k))
  have g3 : QuasiSeparated ((GroupScheme.baseChange k).obj G).X.hom := inferInstanceAs (QuasiSeparated (pullback.snd G.X.hom k))
  let r : (Over.map k).obj (fibreOver z) ⟶ fibreOver s := by
    subst hkz
    exact Over.homMk (Spec.map (k.residueFieldMap z)) (k.SpecMap_residueFieldMap_fromSpecResidueField z)
  obtain ⟨O, hzO, hO⟩ := exists_opens_agreeOver_spec A hMk (u := (GroupScheme.baseChange k).map u) (v := (GroupScheme.baseChange k).map v) z
    ((agreeOver_baseChange_iff k _).mpr (huv.of_hom r)) ((hu.of_hom r).baseChange k)
  -- descend
  have hke : Etale k := by
    have : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion (IsAffineOpen.fromSpec hW))
    infer_instance
  obtain ⟨U, W', g, h, hU, a1, a2, a3, hgh⟩ := exists_fpqc_of_flat k O z hzO
  refine ⟨U, hkz ▸ hU, ?_⟩
  have h4 := (agreeOver_baseChange_iff k _).mp hO
  let p : Over.mk (g ≫ U.ι) ⟶ Over.mk U.ι := Over.homMk g rfl
  have b1 : Flat p.left := a1
  have b2 : Surjective p.left := a2
  have b3 : QuasiCompact p.left := a3
  exact AgreeOver.of_fpqc p (h4.of_hom (Over.homMk h hgh))

include hH in
/-- IX 5.1 for a set of points: if `u_s` is central when `u_s = v_s`, the points `s` with `u_s = v_s` form an open subset. -/
theorem isOpen_agree_of_finitePresentation (hu : ∀ s, AgreeOver u v (fibreOver s) → CentralOver u (fibreOver s)) :
    IsOpen {s : S | AgreeOver u v (fibreOver s)} := by
  refine isOpen_iff_forall_mem_open.mpr fun s hs ↦ ?_
  obtain ⟨U, hsU, hU⟩ := exists_opens_agreeOver_of_finitePresentation hH s hs (hu s hs)
  refine ⟨U, fun t ht ↦ ?_, U.isOpen, hsU⟩
  exact (agreeOver_fibre_iff (Over.mk U.ι) ⟨t, ht⟩).mp (hU.of_hom (Over.homMk (U.toScheme.fromSpecResidueField ⟨t, ht⟩) rfl))

include hH in
/-- IX 5.3, first part, over any base: if moreover `G` is separated, the points `s` with `u_s = v_s` form an open and closed subset. (SGA: `v` is
trivial.) -/
theorem isClopen_agree_of_finitePresentation [IsSeparated G.X.hom] (hu : ∀ s, AgreeOver u v (fibreOver s) → CentralOver u (fibreOver s)) :
    IsClopen {s : S | AgreeOver u v (fibreOver s)} :=
  ⟨isClosed_agree u v hH, isOpen_agree_of_finitePresentation hH hu⟩

include hH in
/-- IX 5.3, second part, over any base: `u` and `v` agree over every scheme `P` whose image lies in the subset where `u_s = v_s`. -/
theorem agreeOver_of_forall_of_finitePresentation (hu : ∀ s, AgreeOver u v (fibreOver s) → CentralOver u (fibreOver s)) (P : Over S)
    (hP : ∀ p : P.left, AgreeOver u v (fibreOver (P.hom p))) : AgreeOver u v P := by
  refine AgreeOver.of_openCover fun p ↦ ?_
  obtain ⟨U, hsU, hU⟩ := exists_opens_agreeOver_of_finitePresentation hH (P.hom p) (hP p) (hu _ (hP p))
  refine ⟨P.hom ⁻¹ᵁ U, hsU, hU.of_hom (Over.homMk (P.hom ∣_ U) ?_)⟩
  exact morphismRestrict_ι P.hom U

include hH in
/-- IX 5.2 over any base: a homomorphism `u : H ⟶ G` which is trivial over the fibre at `s` is trivial over a neighbourhood of `s`. -/
theorem exists_opens_trivial_of_finitePresentation (u : H ⟶ G) (s : S) (hs : TrivialOver u (fibreOver s)) :
    ∃ U : S.Opens, s ∈ U ∧ TrivialOver u (Over.mk U.ι) := by
  obtain ⟨U, hsU, hU⟩ := exists_opens_agreeOver_of_finitePresentation (u := trivialHom H G) (v := u) hH s hs.symm (centralOver_trivialHom _)
  exact ⟨U, hsU, hU.symm⟩

include hH in
/-- IX 5.3, first part, over any base: the points `s` such that `u_s` is trivial form an open and closed subset. -/
theorem isClopen_trivial_of_finitePresentation [IsSeparated G.X.hom] (u : H ⟶ G) : IsClopen {s : S | TrivialOver u (fibreOver s)} := by
  have h := isClopen_agree_of_finitePresentation (u := trivialHom H G) (v := u) hH fun _ _ ↦ centralOver_trivialHom _
  convert h using 2
  ext s
  exact ⟨AgreeOver.symm, AgreeOver.symm⟩

include hH in
/-- IX 5.3, second part, over any base: `u` is trivial over the schemes whose image lies in the subset where `u_s` is trivial. -/
theorem trivialOver_of_forall_of_finitePresentation (u : H ⟶ G) (P : Over S) (hP : ∀ p : P.left, TrivialOver u (fibreOver (P.hom p))) :
    TrivialOver u P :=
  (agreeOver_of_forall_of_finitePresentation (u := trivialHom H G) (v := u) hH (fun _ _ ↦ centralOver_trivialHom _) P
    fun p ↦ (hP p).symm).symm

include hH in
/-- IX 5.6 b) over any base: a homomorphism `u : H ⟶ G` which is central over all fibres is central. -/
theorem isCentralHom_of_forall_of_finitePresentation (u : H ⟶ G) (hu : ∀ s, CentralOver u (fibreOver s)) : IsCentralHom u := by
  -- compare `u` with its conjugate by the universal point of `G`, over the scheme `G`
  let P : Over S := G.X
  let φ : HomSections H G P := HomSections.mk' (fun _ _ x ↦ x ≫ u.hom.hom) (fun _ _ x y ↦ MonObj.mul_comp _ _ _) fun _ _ _ _ _ ↦ Category.assoc _ _ _
  let ψ : HomSections H G P := HomSections.mk' (fun _ g x ↦ g * (x ≫ u.hom.hom) * g⁻¹)
    (fun _ g x y ↦ by rw [MonObj.mul_comp]; group) fun _ _ g h x ↦ by
      rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, Category.assoc]
  have hcφ (Z : Over P.left) (hZ : ∀ z : Z.left, CentralOver u (fibreOver (P.hom (Z.hom z)))) (hZ1 : CentralOver u ((Over.map P.hom).obj Z)) :
      CentralOver (homOfSectionsOver φ) Z ∧ AgreeOver (homOfSectionsOver φ) (homOfSectionsOver ψ) Z := by
    refine ⟨(centralOver_homOfSectionsOver φ Z).mpr fun W f x g ↦ hZ1 f x g, (agreeOver_homOfSectionsOver φ ψ Z).mpr ?_⟩
    refine HomSections.ext_app fun W f x ↦ ?_
    have h := hZ1 f x (f ≫ mapHom Z)
    change x ≫ u.hom.hom = (f ≫ mapHom Z) * (x ≫ u.hom.hom) * (f ≫ mapHom Z)⁻¹
    rw [h.eq, mul_inv_cancel_right]
  have hfib (p : P.left) : CentralOver u ((Over.map P.hom).obj (fibreOver p)) := by
    let f : (Over.map P.hom).obj (fibreOver p) ⟶ fibreOver (P.hom p) :=
      Over.homMk (Spec.map (P.hom.residueFieldMap p)) (P.hom.SpecMap_residueFieldMap_fromSpecResidueField p)
    exact (hu _).of_hom f
  have g1 : LocallyOfFinitePresentation ((GroupScheme.baseChange P.hom).obj G).X.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd G.X.hom P.hom))
  have g2 : QuasiCompact ((GroupScheme.baseChange P.hom).obj G).X.hom := inferInstanceAs (QuasiCompact (pullback.snd G.X.hom P.hom))
  have g3 : QuasiSeparated ((GroupScheme.baseChange P.hom).obj G).X.hom := inferInstanceAs (QuasiSeparated (pullback.snd G.X.hom P.hom))
  have g4 : LocallyOfFiniteType ((GroupScheme.baseChange P.hom).obj H).X.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd H.X.hom P.hom))
  have h1 (p : P.left) := hcφ (fibreOver p) (fun _ ↦ hu _) (hfib p)
  have h2 : AgreeOver (homOfSectionsOver φ) (homOfSectionsOver ψ) (𝟙_ (Over P.left)) :=
    agreeOver_of_forall_of_finitePresentation (hH.baseChange P.hom) (fun p _ ↦ (h1 p).1) _ fun p ↦ (h1 _).2
  have h3 := (agreeOver_homOfSectionsOver φ ψ _).mp h2
  intro T x g
  let i : T ⟶ (Over.map P.hom).obj (𝟙_ (Over P.left)) := Over.homMk g.left (by
    change g.left ≫ 𝟙 _ ≫ G.X.hom = T.hom
    rw [Category.id_comp]
    exact Over.w g)
  have hi : i ≫ mapHom (𝟙_ (Over P.left)) = g := Over.OverMorphism.ext (Category.comp_id _)
  have h4 := congrArg (fun χ : HomSections H G _ ↦ χ.app i x) h3
  have h5 : x ≫ u.hom.hom = (i ≫ mapHom (𝟙_ (Over P.left))) * (x ≫ u.hom.hom) * (i ≫ mapHom (𝟙_ (Over P.left)))⁻¹ := h4
  rw [hi, eq_mul_inv_iff_mul_eq] at h5
  exact h5.symm

end Rigidity

end SGA.SGA3.ExposeXI
