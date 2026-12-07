/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Sites.Point.Category
import SGA.Foundations.StrictLocalizationLimit
import SGA.SGA4.ExposeVIII.SpecializationArrows

/-!
# SGA 4, Exposé VIII, 7.2, 7.6, 7.7 and 7.9: the category of geometric points

* 7.2: the geometric points of a scheme `X` form a category, with the specialization arrows
  (`GeometricPoints X`).
* 7.7: a specialization arrow gives a map of stalks, and this is compatible with composition
  (`specializationHom`, `specializationHom_comp`).
* 7.9 a): the functor from the geometric points of `X` to the points of the étale site is fully faithful
  (`GeometricPoints.toPointsFullyFaithful`).
* 7.6: the geometric points of the strict localization at `ξ` are the same as the geometric points of
  `X` with a specialization arrow to `ξ`, as an equivalence of categories
  (`isEquivalence_strictLocalizationToOver`).

The fields are separably closed, and in the universe of `X`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite

noncomputable section

namespace SGA.SGA4.ExposeVIII

/-- A geometric point of a scheme `X`: a map from the spectrum of a separably closed field to `X`. -/
structure GeometricPoints (X : Scheme.{u}) : Type (u + 1) where
  /-- the field -/
  K : Type u
  [field : Field K]
  [isSepClosed : IsSepClosed K]
  /-- the map to `X` -/
  hom : Spec (.of K) ⟶ X

namespace GeometricPoints

attribute [instance] field isSepClosed

variable {X : Scheme.{u}}

/-- VIII.7.2: the category of geometric points of `X`. The arrows are the specialization arrows. -/
instance : Category (GeometricPoints X) where
  Hom ξ' ξ := SpecializationArrow ξ'.hom ξ.hom
  id ξ := ⟨𝟙 _, Category.id_comp _⟩
  comp φ ψ := ⟨φ.1 ≫ ψ.1, by rw [Category.assoc, ψ.2, φ.2]⟩

theorem comp_val {ξ₁ ξ₂ ξ₃ : GeometricPoints X} (φ : ξ₁ ⟶ ξ₂) (ψ : ξ₂ ⟶ ξ₃) :
    (φ ≫ ψ).1 = φ.1 ≫ ψ.1 := rfl

theorem id_val (ξ : GeometricPoints X) : (𝟙 ξ : ξ ⟶ ξ).1 = 𝟙 _ := rfl

theorem hom_ext {ξ₁ ξ₂ : GeometricPoints X} {φ ψ : ξ₁ ⟶ ξ₂} (h : φ.1 = ψ.1) : φ = ψ := Subtype.ext h

/-- The point of the étale site given by a geometric point. -/
noncomputable abbrev point (ξ : GeometricPoints X) : X.smallEtaleTopology.Point :=
  Scheme.pointSmallEtale ξ.hom

/-- A specialization arrow `ξ' → ξ` sends the lifts of `ξ` to an étale scheme `V` to lifts of `ξ'`. -/
noncomputable def mapLift {ξ' ξ : GeometricPoints X} (φ : ξ' ⟶ ξ) (V : X.Etale)
    (v : ξ.point.fiber.obj V) : ξ'.point.fiber.obj V :=
  (Over.homMk (ξ'.hom.toSpecStrictLocalization ≫ φ.1 ≫ ξ.hom.etaleNbhdHom V v) (by
    change (ξ'.hom.toSpecStrictLocalization ≫ φ.1 ≫ ξ.hom.etaleNbhdHom V v) ≫ V.hom = ξ'.hom
    rw [Category.assoc, Category.assoc, Scheme.Hom.etaleNbhdHom_comp_hom, φ.2,
      Scheme.Hom.toSpecStrictLocalization_fromSpecStrictLocalization]) :
    Over.mk ξ'.hom ⟶ (Scheme.Etale.forget X).obj V)

theorem mapLift_left {ξ' ξ : GeometricPoints X} (φ : ξ' ⟶ ξ) (V : X.Etale)
    (v : ξ.point.fiber.obj V) : CommaMorphism.left (mapLift φ V v) =
      ξ'.hom.toSpecStrictLocalization ≫ φ.1 ≫ ξ.hom.etaleNbhdHom V v := rfl

theorem etaleNbhdHom_mapLift {ξ' ξ : GeometricPoints X} (φ : ξ' ⟶ ξ) (V : X.Etale)
    (v : ξ.point.fiber.obj V) :
    ξ'.hom.etaleNbhdHom V (mapLift φ V v) = φ.1 ≫ ξ.hom.etaleNbhdHom V v := by
  refine ξ'.hom.etaleNbhdHom_eq _ ?_ rfl
  rw [Category.assoc, Scheme.Hom.etaleNbhdHom_comp_hom, φ.2]

theorem lift_ext {ξ : GeometricPoints X} {V : X.Etale} {v w : ξ.point.fiber.obj V}
    (h : CommaMorphism.left v = CommaMorphism.left w) : v = w := Over.OverMorphism.ext h

/-- The map of points of the étale site given by a specialization arrow. -/
noncomputable def pointHom {ξ' ξ : GeometricPoints X} (φ : ξ' ⟶ ξ) : ξ'.point ⟶ ξ.point where
  hom :=
    { app := fun V => ↾(mapLift φ V)
      naturality := fun V W g => by
        ext v
        refine lift_ext ?_
        change ξ'.hom.toSpecStrictLocalization ≫ φ.1 ≫
            ξ.hom.etaleNbhdHom W (ξ.point.fiber.map g v) =
          (ξ'.hom.toSpecStrictLocalization ≫ φ.1 ≫ ξ.hom.etaleNbhdHom V v) ≫ g.left
        rw [← Scheme.Hom.etaleNbhdHom_naturality, Category.assoc, Category.assoc] }

/-- VIII.7.8 (∗): the functor from the geometric points of `X` to the points of the étale site. -/
noncomputable def toPoints : GeometricPoints X ⥤ X.smallEtaleTopology.Point where
  obj ξ := ξ.point
  map φ := pointHom φ
  map_id ξ := by
    refine GrothendieckTopology.Point.hom_ext (NatTrans.ext (funext fun V => ?_))
    ext v
    refine lift_ext ?_
    change ξ.hom.toSpecStrictLocalization ≫ 𝟙 _ ≫ ξ.hom.etaleNbhdHom V v = _
    rw [Category.id_comp]
    exact Scheme.Hom.toSpecStrictLocalization_etaleNbhdHom _ _ _
  map_comp {ξ₁ ξ₂ ξ₃} φ ψ := by
    refine GrothendieckTopology.Point.hom_ext (NatTrans.ext (funext fun V => ?_))
    ext v
    refine lift_ext ?_
    change ξ₁.hom.toSpecStrictLocalization ≫ (φ.1 ≫ ψ.1) ≫ ξ₃.hom.etaleNbhdHom V v =
      ξ₁.hom.toSpecStrictLocalization ≫ φ.1 ≫ ξ₂.hom.etaleNbhdHom V (mapLift ψ V v)
    rw [etaleNbhdHom_mapLift, Category.assoc]

theorem toPoints_map_app {ξ' ξ : GeometricPoints X} (φ : ξ' ⟶ ξ) (V : X.Etale)
    (v : ξ.point.fiber.obj V) : (toPoints.map φ).hom.app V v = mapLift φ V v := rfl

/-- VIII.7.7: the specialization homomorphism `F_ξ → F_ξ'` of a specialization arrow `ξ' → ξ`, natural in
the sheaf `F`. A germ of a section of `F` on an étale neighbourhood `V` of `ξ` goes to the germ of the
same section at the lift of `ξ'` to `V` that the arrow gives. (SGA defines it with the sections over the
strict localizations, as in 4.8.) -/
noncomputable def specializationHom {ξ' ξ : GeometricPoints X} (φ : ξ' ⟶ ξ) :
    ξ.point.sheafFiber (A := Type u) ⟶ ξ'.point.sheafFiber :=
  (pointHom φ).sheafFiber

/-- VIII.7.7: the specialization homomorphism on germs. -/
theorem specializationHom_germ {ξ' ξ : GeometricPoints X} (φ : ξ' ⟶ ξ)
    (F : Sheaf X.smallEtaleTopology (Type u)) (V : X.Etale) (v : ξ.point.fiber.obj V) :
    ξ.point.toPresheafFiber V v F.obj ≫ (specializationHom φ).app F =
      ξ'.point.toPresheafFiber V (mapLift φ V v) F.obj := by
  change ξ.point.toPresheafFiber V v F.obj ≫ (pointHom φ).presheafFiber.app F.obj = _
  simp only [GrothendieckTopology.Point.Hom.presheafFiber_app,
    GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc]
  rfl

theorem specializationHom_id (ξ : GeometricPoints X) : specializationHom (𝟙 ξ) = 𝟙 _ := by
  have h : pointHom (𝟙 ξ) = 𝟙 ξ.point := toPoints.map_id ξ
  rw [specializationHom, h, GrothendieckTopology.Point.Hom.sheafFiber_id]

/-- VIII.7.7: the specialization homomorphisms are compatible with composition. -/
theorem specializationHom_comp {ξ₁ ξ₂ ξ₃ : GeometricPoints X} (φ : ξ₁ ⟶ ξ₂) (ψ : ξ₂ ⟶ ξ₃) :
    specializationHom (φ ≫ ψ) = specializationHom ψ ≫ specializationHom φ := by
  have h : pointHom (φ ≫ ψ) = pointHom φ ≫ pointHom ψ := toPoints.map_comp φ ψ
  rw [specializationHom, h, GrothendieckTopology.Point.Hom.sheafFiber_comp]
  rfl

/-! ### 7.9 a): the functor is fully faithful -/

theorem toPoints_map_injective {ξ' ξ : GeometricPoints X} {φ ψ : ξ' ⟶ ξ}
    (h : toPoints.map φ = toPoints.map ψ) : φ = ψ := by
  refine (bijective_specializationArrow ξ'.hom ξ.hom).1 (Subtype.ext ?_)
  refine ξ.hom.isLimitAffineEtaleNbhdCone.hom_ext fun k => ?_
  have h₁ := ConcreteCategory.congr_hom
    (congrArg (fun t : ξ'.point ⟶ ξ.point => t.hom.app k.nbhd) h) k.point
  have h₂ : mapLift φ k.nbhd k.point = mapLift ψ k.nbhd k.point := h₁
  have h₃ := congrArg CommaMorphism.left h₂
  rw [mapLift_left, mapLift_left] at h₃
  exact (Category.assoc _ _ _).trans (h₃.trans (Category.assoc _ _ _).symm)

theorem exists_toPoints_map_eq {ξ' ξ : GeometricPoints X} (τ : ξ'.point ⟶ ξ.point) :
    ∃ φ : ξ' ⟶ ξ, toPoints.map φ = τ := by
  -- the arrow to the limit of the affine étale neighbourhoods of `ξ`
  let c : Cone ξ.hom.affineEtaleNbhdDiagram :=
    { pt := Spec (.of ξ'.K)
      π :=
        { app := fun k => CommaMorphism.left (τ.hom.app k.nbhd k.point)
          naturality := fun k k' g => by
            have h₁ := ConcreteCategory.congr_hom
              (τ.hom.naturality (ξ.hom.affineEtaleNbhdFunctor.map g).1) k.point
            have h₂ : ξ.point.fiber.map (ξ.hom.affineEtaleNbhdFunctor.map g).1 k.point = k'.point :=
              (ξ.hom.affineEtaleNbhdFunctor.map g).2
            have h₃ : τ.hom.app k'.nbhd k'.point =
                ξ'.point.fiber.map (ξ.hom.affineEtaleNbhdFunctor.map g).1
                  (τ.hom.app k.nbhd k.point) := by
              rw [← h₂]
              exact h₁
            change 𝟙 _ ≫ CommaMorphism.left (τ.hom.app k'.nbhd k'.point) = _
            rw [Category.id_comp, h₃]
            rfl } }
  let l : Spec (.of ξ'.K) ⟶ Spec ξ.hom.strictLocalization := ξ.hom.isLimitAffineEtaleNbhdCone.lift c
  have hl : ∀ k : ξ.hom.AffineEtaleNbhd, l ≫ ξ.hom.etaleNbhdHom k.nbhd k.point =
      CommaMorphism.left (τ.hom.app k.nbhd k.point) := fun k =>
    ξ.hom.isLimitAffineEtaleNbhdCone.fac c k
  have hl' : l ≫ ξ.hom.fromSpecStrictLocalization = ξ'.hom := by
    have : IsCofiltered ξ.hom.AffineEtaleNbhd := inferInstance
    obtain ⟨k⟩ := IsCofiltered.nonempty (C := ξ.hom.AffineEtaleNbhd)
    rw [← ξ.hom.etaleNbhdHom_comp_hom k.nbhd k.point, ← Category.assoc, hl]
    exact Over.w (τ.hom.app k.nbhd k.point)
  obtain ⟨φ, hφ⟩ := (bijective_specializationArrow ξ'.hom ξ.hom).2 ⟨l, hl'⟩
  have hφ' : ξ'.hom.toSpecStrictLocalization ≫ φ.1 = l := congrArg Subtype.val hφ
  refine ⟨φ, GrothendieckTopology.Point.hom_ext (NatTrans.ext (funext fun V => ?_))⟩
  ext v
  -- compare on an affine neighbourhood over `V`
  obtain ⟨k, ⟨g⟩⟩ := ξ.hom.exists_affineEtaleNbhdFunctor_hom ⟨V, v⟩
  have hg : ξ.point.fiber.map g.1 k.point = v := g.2
  have hk : mapLift φ k.nbhd k.point = τ.hom.app k.nbhd k.point := by
    refine lift_ext ?_
    rw [mapLift_left, ← Category.assoc, hφ', hl]
  have n₁ := ConcreteCategory.congr_hom ((toPoints.map φ).hom.naturality g.1) k.point
  have n₂ := ConcreteCategory.congr_hom (τ.hom.naturality g.1) k.point
  have n₃ : (toPoints.map φ).hom.app V (ξ.point.fiber.map g.1 k.point) =
      τ.hom.app V (ξ.point.fiber.map g.1 k.point) :=
    n₁.trans ((congrArg (ξ'.point.fiber.map g.1) hk).trans n₂.symm)
  rw [hg] at n₃
  exact n₃

/-- VIII.7.9 a): the functor from the geometric points of `X`, with the specialization arrows, to the
points of the étale site of `X` is fully faithful. -/
noncomputable def toPointsFullyFaithful : (toPoints (X := X)).FullyFaithful where
  preimage τ := (exists_toPoints_map_eq τ).choose
  map_preimage τ := (exists_toPoints_map_eq τ).choose_spec
  preimage_map φ := toPoints_map_injective (exists_toPoints_map_eq (toPoints.map φ)).choose_spec

/-! ### 7.6: the geometric points of a strict localization -/

section StrictLocalization

variable (ξ : GeometricPoints X)

/-- The geometric point of `X` given by a geometric point of the strict localization at `ξ`. -/
noncomputable abbrev image (t : GeometricPoints (Spec ξ.hom.strictLocalization)) :
    GeometricPoints X :=
  ⟨t.K, t.hom ≫ ξ.hom.fromSpecStrictLocalization⟩

theorem isIso_strictLocalizationMap (t : GeometricPoints (Spec ξ.hom.strictLocalization)) :
    IsIso (ξ.hom.fromSpecStrictLocalization.strictLocalizationMap t.hom) :=
  Scheme.Hom.isIso_strictLocalizationMap_of_weaklyEtale _ _

/-- The isomorphism of the strict localization at `t` with the strict localization of `X` at the image
of `t` (the last remark in 7.6). -/
noncomputable def strictLocalizationIso (t : GeometricPoints (Spec ξ.hom.strictLocalization)) :
    Spec t.hom.strictLocalization ≅ Spec (image ξ t).hom.strictLocalization :=
  @asIso _ _ _ _ _ (isIso_strictLocalizationMap ξ t)

theorem strictLocalizationIso_hom_comp (t : GeometricPoints (Spec ξ.hom.strictLocalization)) :
    (strictLocalizationIso ξ t).hom ≫ (image ξ t).hom.fromSpecStrictLocalization =
      t.hom.fromSpecStrictLocalization ≫ ξ.hom.fromSpecStrictLocalization :=
  Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization t.hom _

/-- The specialization arrow from the image of `t` to `ξ`. -/
noncomputable def toBase (t : GeometricPoints (Spec ξ.hom.strictLocalization)) : image ξ t ⟶ ξ :=
  ⟨(strictLocalizationIso ξ t).inv ≫ t.hom.fromSpecStrictLocalization, by
    rw [Category.assoc, ← strictLocalizationIso_hom_comp, Iso.inv_hom_id_assoc]⟩

theorem strictLocalizationIso_hom_toBase (t : GeometricPoints (Spec ξ.hom.strictLocalization)) :
    (strictLocalizationIso ξ t).hom ≫ (toBase ξ t).1 = t.hom.fromSpecStrictLocalization :=
  Iso.hom_inv_id_assoc _ _

/-- The arrow of geometric points of `X` given by an arrow of geometric points of the strict
localization at `ξ`. -/
noncomputable def imageMap {t t' : GeometricPoints (Spec ξ.hom.strictLocalization)} (φ : t ⟶ t') :
    image ξ t ⟶ image ξ t' :=
  ⟨(strictLocalizationIso ξ t).inv ≫ φ.1 ≫ (strictLocalizationIso ξ t').hom, by
    rw [Category.assoc, Category.assoc, strictLocalizationIso_hom_comp, ← Category.assoc φ.1, φ.2,
      ← strictLocalizationIso_hom_comp, Iso.inv_hom_id_assoc]⟩

theorem imageMap_toBase {t t' : GeometricPoints (Spec ξ.hom.strictLocalization)} (φ : t ⟶ t') :
    imageMap ξ φ ≫ toBase ξ t' = toBase ξ t := by
  refine hom_ext ?_
  change ((strictLocalizationIso ξ t).inv ≫ φ.1 ≫ (strictLocalizationIso ξ t').hom) ≫
    (toBase ξ t').1 = (strictLocalizationIso ξ t).inv ≫ t.hom.fromSpecStrictLocalization
  rw [Category.assoc, Category.assoc, strictLocalizationIso_hom_toBase, φ.2]

/-- VIII.7.6: the functor that sends a geometric point of the strict localization at `ξ` to its image in
`X`, with the specialization arrow to `ξ`. -/
noncomputable def strictLocalizationToOver :
    GeometricPoints (Spec ξ.hom.strictLocalization) ⥤ Over ξ where
  obj t := Over.mk (toBase ξ t)
  map φ := Over.homMk (imageMap ξ φ) (imageMap_toBase ξ φ)
  map_id t := by
    refine Over.OverMorphism.ext (hom_ext ?_)
    change (strictLocalizationIso ξ t).inv ≫ 𝟙 _ ≫ (strictLocalizationIso ξ t).hom = 𝟙 _
    rw [Category.id_comp, Iso.inv_hom_id]
  map_comp {t₁ t₂ t₃} φ ψ := by
    refine Over.OverMorphism.ext (hom_ext ?_)
    change (strictLocalizationIso ξ t₁).inv ≫ (φ.1 ≫ ψ.1) ≫ (strictLocalizationIso ξ t₃).hom =
      ((strictLocalizationIso ξ t₁).inv ≫ φ.1 ≫ (strictLocalizationIso ξ t₂).hom) ≫
        (strictLocalizationIso ξ t₂).inv ≫ ψ.1 ≫ (strictLocalizationIso ξ t₃).hom
    simp only [Category.assoc, Iso.hom_inv_id_assoc]

theorem faithful_strictLocalizationToOver : (strictLocalizationToOver ξ).Faithful where
  map_injective {t t'} φ ψ h := by
    have h₁ := congrArg (fun a => a.left.1) h
    have h₂ : (strictLocalizationIso ξ t).inv ≫ φ.1 ≫ (strictLocalizationIso ξ t').hom =
      (strictLocalizationIso ξ t).inv ≫ ψ.1 ≫ (strictLocalizationIso ξ t').hom := h₁
    rw [cancel_epi, cancel_mono] at h₂
    exact hom_ext h₂

theorem full_strictLocalizationToOver : (strictLocalizationToOver ξ).Full where
  map_surjective {t t'} a := by
    let b : Spec (image ξ t).hom.strictLocalization ⟶ Spec (image ξ t').hom.strictLocalization :=
      a.left.1
    have hb : b ≫ (toBase ξ t').1 = (toBase ξ t).1 := congrArg Subtype.val (Over.w a)
    let φ : t ⟶ t' := ⟨(strictLocalizationIso ξ t).hom ≫ b ≫ (strictLocalizationIso ξ t').inv, by
      have h : (strictLocalizationIso ξ t').inv ≫ t'.hom.fromSpecStrictLocalization =
        (toBase ξ t').1 := rfl
      rw [Category.assoc, Category.assoc, h, hb, strictLocalizationIso_hom_toBase]⟩
    refine ⟨φ, Over.OverMorphism.ext (hom_ext ?_)⟩
    change (strictLocalizationIso ξ t).inv ≫ ((strictLocalizationIso ξ t).hom ≫ b ≫
      (strictLocalizationIso ξ t').inv) ≫ (strictLocalizationIso ξ t').hom = b
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]

theorem essSurj_strictLocalizationToOver : (strictLocalizationToOver ξ).EssSurj where
  mem_essImage a := by
    let ξ' : GeometricPoints X := a.left
    let φ : ξ' ⟶ ξ := a.hom
    let t : GeometricPoints (Spec ξ.hom.strictLocalization) :=
      ⟨ξ'.K, ξ'.hom.toSpecStrictLocalization ≫ φ.1⟩
    -- both pairs correspond to the geometric point `t`
    have h₁ : (⟨t.hom ≫ ξ.hom.fromSpecStrictLocalization, toBase ξ t⟩ :
        Σ η : Spec (.of ξ'.K) ⟶ X, SpecializationArrow η ξ.hom) = ⟨ξ'.hom, φ⟩ := by
      refine (bijective_points_strictLocalization (Ω' := ξ'.K) ξ.hom).1 ?_
      change (image ξ t).hom.toSpecStrictLocalization ≫ (toBase ξ t).1 = t.hom
      have h₂ : t.hom.toSpecStrictLocalization ≫ (strictLocalizationIso ξ t).hom =
          (image ξ t).hom.toSpecStrictLocalization :=
        Scheme.Hom.toSpecStrictLocalization_strictLocalizationMap t.hom _
      rw [← h₂, Category.assoc, strictLocalizationIso_hom_toBase]
      exact Scheme.Hom.toSpecStrictLocalization_fromSpecStrictLocalization _
    refine ⟨t, ⟨eqToIso ?_⟩⟩
    have h₃ : ∀ p : Σ η : Spec (.of ξ'.K) ⟶ X, SpecializationArrow η ξ.hom, p = ⟨ξ'.hom, φ⟩ →
        (Over.mk (Y := (⟨ξ'.K, p.1⟩ : GeometricPoints X)) (X := ξ) p.2 : Over ξ) = a := by
      rintro _ rfl
      rfl
    exact h₃ _ h₁

/-- VIII.7.6: the geometric points of the strict localization at `ξ` are the same as the geometric points
of `X` with a specialization arrow to `ξ`: the functor `Pt(X̄(ξ)) → Pt(X)/ξ` is an equivalence. -/
theorem isEquivalence_strictLocalizationToOver : (strictLocalizationToOver ξ).IsEquivalence :=
  have := faithful_strictLocalizationToOver ξ
  have := full_strictLocalizationToOver ξ
  have := essSurj_strictLocalizationToOver ξ
  { }

end StrictLocalization

end GeometricPoints

end SGA.SGA4.ExposeVIII
