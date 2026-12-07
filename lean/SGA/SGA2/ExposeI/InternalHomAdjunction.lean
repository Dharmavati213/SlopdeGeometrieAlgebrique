/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeI.LocallyClosedSupportInternalHom
import SGA.SGA2.ExposeI.ClosedSupportAdjunction
import SGA.SGA2.ExposeI.InternalHomBifunctor

/-!
# SGA 2, Exposé I, 1.5: `ℋom(i_!(G), F) = i_* ℋom(G, i^!(F))`

`Z` is a locally closed subspace of `X` and `i : Z → X` is the inclusion. `F` is an abelian sheaf on `X`
and `G` is an abelian sheaf on `Z`.

The sections of `ℋom(A, F)` over `U` are the morphisms `A → F_U`, where `F_U(V) = F(V ∩ U)`. So 1.5
follows from the adjunction 1.3 and from the fact that `i^!` commutes with `F ↦ F_U`
(`IntersectionCompatible`). This fact is proved for an open and for a closed subspace.

* `internalHomAdjunctionIso`: 1.5 from such an adjunction, natural in `F`;
* `internalHomAdjunctionIso_precomp`: it is natural in `G`;
* `internalHomClosedIso`, `internalHomLocallyClosedIso`: 1.5.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace TopCat Topology

set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA2.ExposeI

/-- The functor `F ↦ F_U`, with `F_U(V) = F(V ∩ U)`. -/
def intersectionSheafFunctor {X : TopCat.{u}} (U : Opens X) :
    Sheaf AddCommGrpCat.{u} X ⥤ Sheaf AddCommGrpCat.{u} X where
  obj F := intersectionSectionsSheaf F U
  map f := intersectionSectionsSheafMap f U

/-- A functor `R` from sheaves on `X` to sheaves on `Z` is compatible with intersections along
`i : Z → X` if `R(F_U) = R(F)_{i⁻¹U}`, functorially in `F` and `U`. -/
structure IntersectionCompatible {X Z : TopCat.{u}} (i : Z ⟶ X)
    (R : Sheaf AddCommGrpCat.{u} X ⥤ Sheaf AddCommGrpCat.{u} Z) where
  /-- The isomorphism `R(F_U) = R(F)_{i⁻¹U}`. -/
  iso (U : Opens X) : intersectionSheafFunctor U ⋙ R ≅
    R ⋙ intersectionSheafFunctor ((Opens.map i).obj U)
  /-- The isomorphism is compatible with restriction to a smaller open set. -/
  map_restrict {U U' : Opens X} (k : U' ⟶ U) (F : Sheaf AddCommGrpCat.{u} X) :
    R.map (intersectionSectionsSheafRestrict F k) ≫ (iso U').hom.app F =
      (iso U).hom.app F ≫ intersectionSectionsSheafRestrict (R.obj F) ((Opens.map i).map k)

section General

variable {X Z : TopCat.{u}} {i : Z ⟶ X}
  {L : Sheaf AddCommGrpCat.{u} Z ⥤ Sheaf AddCommGrpCat.{u} X}
  {R : Sheaf AddCommGrpCat.{u} X ⥤ Sheaf AddCommGrpCat.{u} Z}

/-- The compatibility with intersections of a composed functor. -/
def IntersectionCompatible.comp {Y : TopCat.{u}} {j : Y ⟶ Z}
    {R' : Sheaf AddCommGrpCat.{u} Z ⥤ Sheaf AddCommGrpCat.{u} Y}
    (h : IntersectionCompatible i R) (h' : IntersectionCompatible j R') :
    IntersectionCompatible (j ≫ i) (R ⋙ R') where
  iso U := NatIso.ofComponents (fun F =>
      R'.mapIso ((h.iso U).app F) ≪≫ (h'.iso ((Opens.map i).obj U)).app (R.obj F)) (fun {F F'} f => by
    have h1 := (h.iso U).hom.naturality f
    have h2 := (h'.iso ((Opens.map i).obj U)).hom.naturality (R.map f)
    dsimp at h1 h2 ⊢
    rw [← Category.assoc, ← R'.map_comp, h1, R'.map_comp, Category.assoc]
    erw [h2]
    rw [Category.assoc])
  map_restrict {U U'} k F := by
    have h1 := h.map_restrict k F
    have h2 := h'.map_restrict ((Opens.map i).map k) (R.obj F)
    change R'.map (R.map _) ≫ R'.map ((h.iso U').hom.app F) ≫ _ =
      (R'.map ((h.iso U).hom.app F) ≫ _) ≫ _
    rw [← Category.assoc, ← R'.map_comp, h1, R'.map_comp, Category.assoc]
    erw [h2]
    rw [Category.assoc]
    rfl

private theorem comp_squares {C : Type*} [Category C] {A B D E A' B' D' E' : C} {a : A ⟶ A'}
    {b : A ⟶ B} {b' : A' ⟶ B'} {c : B ⟶ B'} {d : B ⟶ D} {d' : B' ⟶ D'} {r : D ⟶ D'} {m : D ⟶ E}
    {m' : D' ⟶ E'} {r' : E ⟶ E'} (h1 : a ≫ b' = b ≫ c) (h2 : c ≫ d' = d ≫ r) (h3 : r ≫ m' = m ≫ r') :
    a ≫ b' ≫ d' ≫ m' = (b ≫ d ≫ m) ≫ r' := by
  rw [reassoc_of% h1, reassoc_of% h2, h3]
  simp only [Category.assoc]

/-- Compatibility with intersections passes to an isomorphic functor. -/
def IntersectionCompatible.ofIso {R' : Sheaf AddCommGrpCat.{u} X ⥤ Sheaf AddCommGrpCat.{u} Z}
    (h : IntersectionCompatible i R) (e : R ≅ R') : IntersectionCompatible i R' where
  iso U := Functor.isoWhiskerLeft _ e.symm ≪≫ h.iso U ≪≫ Functor.isoWhiskerRight e _
  map_restrict {U U'} k F := by
    have h1 := e.inv.naturality (intersectionSectionsSheafRestrict F k)
    have h2 := h.map_restrict k F
    have h3 : intersectionSectionsSheafRestrict (R.obj F) ((Opens.map i).map k) ≫
        intersectionSectionsSheafMap (e.hom.app F) ((Opens.map i).obj U') =
        intersectionSectionsSheafMap (e.hom.app F) ((Opens.map i).obj U) ≫
          intersectionSectionsSheafRestrict (R'.obj F) ((Opens.map i).map k) := by
      apply CategoryTheory.Sheaf.hom_ext
      apply NatTrans.ext
      funext W
      exact (e.hom.app F).hom.naturality _
    change R'.map _ ≫ e.inv.app _ ≫ (h.iso U').hom.app F ≫ intersectionSectionsSheafMap (e.hom.app F) _ =
      (e.inv.app _ ≫ (h.iso U).hom.app F ≫ intersectionSectionsSheafMap (e.hom.app F) _) ≫ _
    exact comp_squares h1 h2 h3

variable [L.Additive] (adj : L ⊣ R) (h : IntersectionCompatible i R)

/-- The sections of `ℋom(L(G), F)` over `U` and those of `ℋom(G, R(F))` over `i⁻¹U`. -/
def internalHomAdjunctionSections (G : Sheaf AddCommGrpCat.{u} Z) (F : Sheaf AddCommGrpCat.{u} X)
    (U : Opens X) :
    (abelianSheafHom (Opens.grothendieckTopology X) (L.obj G) F).obj.obj (op U) ≃+
      (abelianSheafHom (Opens.grothendieckTopology Z) G (R.obj F)).obj.obj
        (op ((Opens.map i).obj U)) :=
  (internalHomIntersectionEquiv (L.obj G) F U).trans
    ((adj.homAddEquiv G (intersectionSectionsSheaf F U)).trans
      ((sheafHomAddCongr (Iso.refl G) ((h.iso U).app F)).trans
        (internalHomIntersectionEquiv G (R.obj F) ((Opens.map i).obj U)).symm))

theorem internalHomIntersectionEquiv_internalHomAdjunctionSections
    (G : Sheaf AddCommGrpCat.{u} Z) (F : Sheaf AddCommGrpCat.{u} X) (U : Opens X)
    (φ : (abelianSheafHom (Opens.grothendieckTopology X) (L.obj G) F).obj.obj (op U)) :
    internalHomIntersectionEquiv G (R.obj F) ((Opens.map i).obj U)
        (internalHomAdjunctionSections adj h G F U φ) =
      adj.homEquiv G _ (internalHomIntersectionEquiv (L.obj G) F U φ) ≫ (h.iso U).hom.app F := by
  refine (AddEquiv.apply_symm_apply _ _).trans ?_
  change 𝟙 G ≫ _ = _
  rw [Category.id_comp]
  rfl

theorem internalHomAdjunctionSections_restrict (G : Sheaf AddCommGrpCat.{u} Z)
    (F : Sheaf AddCommGrpCat.{u} X) {U U' : Opens X} (k : U' ⟶ U)
    (φ : (abelianSheafHom (Opens.grothendieckTopology X) (L.obj G) F).obj.obj (op U)) :
    internalHomAdjunctionSections adj h G F U'
        ((abelianSheafHom (Opens.grothendieckTopology X) (L.obj G) F).obj.map k.op φ) =
      (abelianSheafHom (Opens.grothendieckTopology Z) G (R.obj F)).obj.map ((Opens.map i).map k).op
        (internalHomAdjunctionSections adj h G F U φ) := by
  apply (internalHomIntersectionEquiv G (R.obj F) _).injective
  rw [internalHomIntersectionEquiv_internalHomAdjunctionSections, internalHomIntersectionEquiv_restrict,
    internalHomIntersectionEquiv_restrict, internalHomIntersectionEquiv_internalHomAdjunctionSections,
    adj.homEquiv_naturality_right, Category.assoc, h.map_restrict, Category.assoc]

theorem internalHomAdjunctionSections_naturality (G : Sheaf AddCommGrpCat.{u} Z)
    {F F' : Sheaf AddCommGrpCat.{u} X} (f : F ⟶ F') (U : Opens X)
    (φ : (abelianSheafHom (Opens.grothendieckTopology X) (L.obj G) F).obj.obj (op U)) :
    internalHomAdjunctionSections adj h G F' U
        ((abelianSheafHomMap (Opens.grothendieckTopology X) (L.obj G) f).hom.app (op U) φ) =
      (abelianSheafHomMap (Opens.grothendieckTopology Z) G (R.map f)).hom.app
        (op ((Opens.map i).obj U)) (internalHomAdjunctionSections adj h G F U φ) := by
  apply (internalHomIntersectionEquiv G (R.obj F') _).injective
  rw [internalHomIntersectionEquiv_internalHomAdjunctionSections,
    internalHomIntersectionEquiv_naturality, internalHomIntersectionEquiv_naturality,
    internalHomIntersectionEquiv_internalHomAdjunctionSections, adj.homEquiv_naturality_right,
    Category.assoc, Category.assoc]
  exact congrArg _ ((h.iso U).hom.naturality f)

theorem internalHomAdjunctionSections_precomp {G G' : Sheaf AddCommGrpCat.{u} Z} (g : G ⟶ G')
    (F : Sheaf AddCommGrpCat.{u} X) (U : Opens X)
    (φ : (abelianSheafHom (Opens.grothendieckTopology X) (L.obj G') F).obj.obj (op U)) :
    internalHomAdjunctionSections adj h G F U
        (((abelianSheafHomPrecomp (Opens.grothendieckTopology X) (L.map g)).app F).hom.app (op U) φ) =
      ((abelianSheafHomPrecomp (Opens.grothendieckTopology Z) g).app (R.obj F)).hom.app
        (op ((Opens.map i).obj U)) (internalHomAdjunctionSections adj h G' F U φ) := by
  apply (internalHomIntersectionEquiv G (R.obj F) _).injective
  rw [internalHomIntersectionEquiv_internalHomAdjunctionSections, internalHomIntersectionEquiv_precomp,
    internalHomIntersectionEquiv_precomp, internalHomIntersectionEquiv_internalHomAdjunctionSections,
    adj.homEquiv_naturality_left, Category.assoc]

/-- The isomorphism `ℋom(L(G), F) = i_* ℋom(G, R(F))`, natural in `F`, for an adjunction `L ⊣ R`
whose right adjoint is compatible with intersections. -/
def internalHomAdjunctionIso (G : Sheaf AddCommGrpCat.{u} Z) :
    abelianSheafHomFunctor (Opens.grothendieckTopology X) (L.obj G) ≅
      R ⋙ abelianSheafHomFunctor (Opens.grothendieckTopology Z) G ⋙
        Sheaf.pushforward AddCommGrpCat.{u} i :=
  NatIso.ofComponents (fun F => (fullyFaithfulSheafToPresheaf _ _).preimageIso
      (NatIso.ofComponents
        (fun U => (internalHomAdjunctionSections adj h G F U.unop).toAddCommGrpIso)
        (fun {U U'} k => by
          ext φ
          exact internalHomAdjunctionSections_restrict adj h G F k.unop φ)))
    (fun {F F'} f => by
      apply CategoryTheory.Sheaf.hom_ext
      apply NatTrans.ext
      funext U
      ext φ
      exact internalHomAdjunctionSections_naturality adj h G f U.unop φ)

theorem internalHomAdjunctionIso_hom_app (G : Sheaf AddCommGrpCat.{u} Z)
    (F : Sheaf AddCommGrpCat.{u} X) (U : Opens X)
    (φ : (abelianSheafHom (Opens.grothendieckTopology X) (L.obj G) F).obj.obj (op U)) :
    ((internalHomAdjunctionIso adj h G).hom.app F).hom.app (op U) φ =
      internalHomAdjunctionSections adj h G F U φ :=
  rfl

/-- The isomorphism `ℋom(L(G), F) = i_* ℋom(G, R(F))` is natural in `G`. -/
theorem internalHomAdjunctionIso_precomp {G G' : Sheaf AddCommGrpCat.{u} Z} (g : G ⟶ G')
    (F : Sheaf AddCommGrpCat.{u} X) :
    (abelianSheafHomPrecomp (Opens.grothendieckTopology X) (L.map g)).app F ≫
        (internalHomAdjunctionIso adj h G).hom.app F =
      (internalHomAdjunctionIso adj h G').hom.app F ≫
        (Sheaf.pushforward AddCommGrpCat.{u} i).map
          ((abelianSheafHomPrecomp (Opens.grothendieckTopology Z) g).app (R.obj F)) := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  ext φ
  exact internalHomAdjunctionSections_precomp adj h g F U.unop φ

end General

section Cases

variable {X : TopCat.{u}}

/-- The restriction to an open subspace is compatible with intersections. -/
def intersectionCompatibleSheafRestrict (V : Opens X) :
    IntersectionCompatible V.inclusion' (V.sheafRestrict (C := AddCommGrpCat.{u})) where
  iso U := NatIso.ofComponents (fun F => (fullyFaithfulSheafToPresheaf _ _).preimageIso
      (NatIso.ofComponents
        (fun W => F.obj.mapIso (eqToIso (congrArg op (show
          V.isOpenEmbedding.functor.obj W.unop ⊓ U =
            V.isOpenEmbedding.functor.obj (W.unop ⊓ (Opens.map V.inclusion').obj U) by
          ext x
          simp only [Opens.coe_inf, Set.mem_inter_iff]
          constructor
          · rintro ⟨⟨w, hw, rfl⟩, hx⟩
            exact ⟨w, ⟨hw, hx⟩, rfl⟩
          · rintro ⟨w, ⟨hw, hx⟩, rfl⟩
            exact ⟨⟨w, hw, rfl⟩, hx⟩))))
        (fun k => by
          change F.obj.map _ ≫ F.obj.map _ = F.obj.map _ ≫ F.obj.map _
          rw [← F.obj.map_comp, ← F.obj.map_comp]
          congr 1)))
    (fun {F F'} f => by
      apply CategoryTheory.Sheaf.hom_ext
      apply NatTrans.ext
      funext W
      exact (f.hom.naturality _).symm)
  map_restrict k F := by
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext W
    change F.obj.map _ ≫ F.obj.map _ = F.obj.map _ ≫ F.obj.map _
    rw [← F.obj.map_comp, ← F.obj.map_comp]
    congr 1

/-- The sections of `(i^!F)_{i⁻¹U}` over `W`, compared with those of `i^!(F_U)`. -/
def closedIntersectionSections (Z : Closeds X) (F : Sheaf AddCommGrpCat.{u} X) (U : Opens X)
    (W : Opens (TopCat.of (Z : Set X))) :
    (underlineGammaZ F Z).presheaf.obj
        (op ((closedOpenExtension Z).obj (W ⊓ (Opens.map (closedInclusion Z)).obj U))) ≃+
      (underlineGammaZ (intersectionSectionsSheaf F U) Z).presheaf.obj
        (op ((closedOpenExtension Z).obj W)) :=
  (underlineGammaZSectionsEquiv F Z
      ((closedOpenExtension Z).obj (W ⊓ (Opens.map (closedInclusion Z)).obj U))).trans
    ((gammaZSections_restrict_addEquiv_of_cover F (V' := (closedOpenExtension Z).obj W ⊓ U)
      ((closedOpenExtension_le_iff Z).2 fun z hz =>
        (⟨(closedOpenExtension_mem Z W z.1 z.2).1 hz.1, hz.2⟩ :
          z ∈ W ⊓ (Opens.map (closedInclusion Z)).obj U))
      (by
        intro x hx
        by_cases hxZ : x ∈ Z
        · have hm : (⟨x, hxZ⟩ : Z) ∈ W ⊓ (Opens.map (closedInclusion Z)).obj U :=
            (closedOpenExtension_mem Z _ x hxZ).1 hx
          exact Or.inl ⟨(closedOpenExtension_mem Z _ x hxZ).2 hm.1, hm.2⟩
        · exact Or.inr ⟨hx, hxZ⟩)).trans
      ((intersectionGammaZSectionsEquiv F Z ((closedOpenExtension Z).obj W) U).symm.trans
        (underlineGammaZSectionsEquiv (intersectionSectionsSheaf F U) Z
          ((closedOpenExtension Z).obj W)).symm))

theorem le_closedOpenExtension_inf (Z : Closeds X) (U : Opens X)
    (W : Opens (TopCat.of (Z : Set X))) :
    (closedOpenExtension Z).obj W ⊓ U ≤
      (closedOpenExtension Z).obj (W ⊓ (Opens.map (closedInclusion Z)).obj U) :=
  (closedOpenExtension_le_iff Z).2 fun z hz =>
    (⟨(closedOpenExtension_mem Z W z.1 z.2).1 hz.1, hz.2⟩ :
      z ∈ W ⊓ (Opens.map (closedInclusion Z)).obj U)

theorem underlineGammaZSectionsEquiv_closedIntersectionSections (Z : Closeds X)
    (F : Sheaf AddCommGrpCat.{u} X) (U : Opens X) (W : Opens (TopCat.of (Z : Set X)))
    (s : (underlineGammaZ F Z).presheaf.obj
      (op ((closedOpenExtension Z).obj (W ⊓ (Opens.map (closedInclusion Z)).obj U)))) :
    (underlineGammaZSectionsEquiv (intersectionSectionsSheaf F U) Z _
        (closedIntersectionSections Z F U W s)).val =
      F.obj.map (homOfLE (le_closedOpenExtension_inf Z U W)).op
        (underlineGammaZSectionsEquiv F Z _ s).val := by
  unfold closedIntersectionSections
  simp only [AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  rfl

/-- The isomorphism `(i^!F)_{i⁻¹U} = i^!(F_U)` for a closed subspace. -/
def closedIntersectionIso (Z : Closeds X) (U : Opens X) (F : Sheaf AddCommGrpCat.{u} X) :
    intersectionSectionsSheaf ((iUpperShriek_closed Z).obj F) ((Opens.map (closedInclusion Z)).obj U) ≅
      (iUpperShriek_closed Z).obj (intersectionSectionsSheaf F U) :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (NatIso.ofComponents
      (fun W => (closedIntersectionSections Z F U W.unop).toAddCommGrpIso)
      (fun {W W'} k => by
        ext s
        apply (underlineGammaZSectionsEquiv (intersectionSectionsSheaf F U) Z _).injective
        apply Subtype.ext
        refine (underlineGammaZSectionsEquiv_closedIntersectionSections Z F U W'.unop _).trans ?_
        refine Eq.trans ?_ (congrArg Subtype.val (underlineGammaZSectionsEquiv_restrict
          (intersectionSectionsSheaf F U) Z ((closedOpenExtension Z).map k.unop)
          (closedIntersectionSections Z F U W.unop s))).symm
        refine Eq.trans ?_ (congrArg (fun t => (intersectionSectionsSheaf F U).obj.map
          ((closedOpenExtension Z).map k.unop).op t)
          (underlineGammaZSectionsEquiv_closedIntersectionSections Z F U W.unop s)).symm
        refine (congrArg (fun t => F.obj.map _ t) (congrArg Subtype.val
          (underlineGammaZSectionsEquiv_restrict F Z ((closedOpenExtension Z).map
            ((rightIntersectionFunctor ((Opens.map (closedInclusion Z)).obj U)).map k.unop)) s))).trans ?_
        change F.obj.map _ (F.obj.map _ _) = F.obj.map _ (F.obj.map _ _)
        rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← F.obj.map_comp,
          ← F.obj.map_comp]
        congr 1))

theorem closedIntersectionIso_hom_app (Z : Closeds X) (U : Opens X) (F : Sheaf AddCommGrpCat.{u} X)
    (W : Opens (TopCat.of (Z : Set X)))
    (s : (underlineGammaZ F Z).presheaf.obj
      (op ((closedOpenExtension Z).obj (W ⊓ (Opens.map (closedInclusion Z)).obj U)))) :
    (closedIntersectionIso Z U F).hom.hom.app (op W) s = closedIntersectionSections Z F U W s :=
  rfl

theorem closedIntersectionIso_naturality (Z : Closeds X) (U : Opens X)
    {F F' : Sheaf AddCommGrpCat.{u} X} (f : F ⟶ F') :
    intersectionSectionsSheafMap ((iUpperShriek_closed Z).map f)
        ((Opens.map (closedInclusion Z)).obj U) ≫ (closedIntersectionIso Z U F').hom =
      (closedIntersectionIso Z U F).hom ≫
        (iUpperShriek_closed Z).map (intersectionSectionsSheafMap f U) := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext W
  ext s
  apply (underlineGammaZSectionsEquiv (intersectionSectionsSheaf F' U) Z _).injective
  apply Subtype.ext
  refine (underlineGammaZSectionsEquiv_closedIntersectionSections Z F' U W.unop _).trans ?_
  refine Eq.trans ?_ (congrArg Subtype.val (underlineGammaZSectionsEquiv_naturality
    (intersectionSectionsSheafMap f U) Z _ (closedIntersectionSections Z F U W.unop s))).symm
  refine Eq.trans ?_ (congrArg (fun t => (intersectionSectionsSheafMap f U).hom.app _ t)
    (underlineGammaZSectionsEquiv_closedIntersectionSections Z F U W.unop s)).symm
  refine (congrArg (fun t => F'.obj.map _ t) (congrArg Subtype.val
    (underlineGammaZSectionsEquiv_naturality f Z _ s))).trans ?_
  exact (f.hom.naturality_apply _ _).symm

theorem closedIntersectionIso_restrict (Z : Closeds X) {U U' : Opens X} (k : U' ⟶ U)
    (F : Sheaf AddCommGrpCat.{u} X) :
    intersectionSectionsSheafRestrict ((iUpperShriek_closed Z).obj F)
        ((Opens.map (closedInclusion Z)).map k) ≫ (closedIntersectionIso Z U' F).hom =
      (closedIntersectionIso Z U F).hom ≫
        (iUpperShriek_closed Z).map (intersectionSectionsSheafRestrict F k) := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext W
  ext s
  apply (underlineGammaZSectionsEquiv (intersectionSectionsSheaf F U') Z _).injective
  apply Subtype.ext
  refine (underlineGammaZSectionsEquiv_closedIntersectionSections Z F U' W.unop _).trans ?_
  refine Eq.trans ?_ (congrArg Subtype.val (underlineGammaZSectionsEquiv_naturality
    (intersectionSectionsSheafRestrict F k) Z _ (closedIntersectionSections Z F U W.unop s))).symm
  refine Eq.trans ?_ (congrArg (fun t => (intersectionSectionsSheafRestrict F k).hom.app _ t)
    (underlineGammaZSectionsEquiv_closedIntersectionSections Z F U W.unop s)).symm
  refine (congrArg (fun t => F.obj.map _ t) (congrArg Subtype.val
    (underlineGammaZSectionsEquiv_restrict F Z ((closedOpenExtension Z).map
      (homOfLE (inf_le_inf_left W.unop ((Opens.map (closedInclusion Z)).map k).le))) s))).trans ?_
  change F.obj.map _ (F.obj.map _ _) = F.obj.map _ (F.obj.map _ _)
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← F.obj.map_comp,
    ← F.obj.map_comp]
  congr 1

/-- The functor `i^!` for a closed subspace is compatible with intersections. -/
def intersectionCompatibleClosed (Z : Closeds X) :
    IntersectionCompatible (closedInclusion Z) (iUpperShriek_closed Z) where
  iso U := NatIso.ofComponents (fun F => (closedIntersectionIso Z U F).symm) (fun {F F'} f => by
    have e := closedIntersectionIso_naturality Z U f
    exact (Iso.comp_inv_eq _).2 ((Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).2 e)).symm)
  map_restrict k F := by
    have e := closedIntersectionIso_restrict Z k F
    exact (Iso.comp_inv_eq _).2 ((Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).2 e)).symm

instance iBang_closed_additive_of_pushforward (Z : Closeds X) : (iBang_closed Z).Additive :=
  (closedSupportAdjunction Z).left_adjoint_additive

/-- I.1.5 for a closed subspace `Z`: the isomorphism `ℋom(i_!(G), F) = i_* ℋom(G, i^!(F))`, functorial
in `F`. It is functorial in `G` by `internalHomAdjunctionIso_precomp`. -/
def internalHomClosedIso (Z : Closeds X) (G : Sheaf AddCommGrpCat.{u} (TopCat.of (Z : Set X))) :
    abelianSheafHomFunctor (Opens.grothendieckTopology X) ((iBang_closed Z).obj G) ≅
      iUpperShriek_closed Z ⋙
        abelianSheafHomFunctor (Opens.grothendieckTopology (TopCat.of (Z : Set X))) G ⋙
          Sheaf.pushforward AddCommGrpCat.{u} (closedInclusion Z) :=
  internalHomAdjunctionIso (closedSupportAdjunction Z) (intersectionCompatibleClosed Z) G

/-- The functor `i^!` for a locally closed subspace is compatible with intersections. -/
def intersectionCompatibleLocallyClosed (W : LocallyClosedIn X) :
    IntersectionCompatible (closedInclusion (X := (Opens.toTopCat X).obj W.V) W.ZV ≫ W.V.inclusion')
      (iUpperShriek_locallyClosed W) :=
  ((intersectionCompatibleSheafRestrict W.V).ofIso (openPullbackSheafRestrictIso W.V).symm).comp
    (intersectionCompatibleClosed (X := (Opens.toTopCat X).obj W.V) W.ZV)

instance iBang_locallyClosed_additive_of_adjunction (W : LocallyClosedIn X) :
    (iBang_locallyClosed W).Additive := by
  have := iBang_closed_additive_of_pushforward (X := (Opens.toTopCat X).obj W.V) W.ZV
  unfold iBang_locallyClosed
  infer_instance

/-- I.1.5: for a locally closed subspace `Z`, the isomorphism `ℋom(i_!(G), F) = i_* ℋom(G, i^!(F))`,
functorial in `F`. -/
def internalHomLocallyClosedIso (W : LocallyClosedIn X)
    (G : Sheaf AddCommGrpCat.{u} (TopCat.of (W.ZV : Set W.V))) :
    abelianSheafHomFunctor (Opens.grothendieckTopology X) ((iBang_locallyClosed W).obj G) ≅
      iUpperShriek_locallyClosed W ⋙
        abelianSheafHomFunctor (Opens.grothendieckTopology (TopCat.of (W.ZV : Set W.V))) G ⋙
          Sheaf.pushforward AddCommGrpCat.{u}
            (closedInclusion (X := (Opens.toTopCat X).obj W.V) W.ZV ≫ W.V.inclusion') :=
  internalHomAdjunctionIso (locallyClosedSupportAdjunction W)
    (intersectionCompatibleLocallyClosed W) G

/-- I.1.5: the isomorphism `ℋom(i_!(G), F) = i_* ℋom(G, i^!(F))` is functorial in `G`. -/
theorem internalHomLocallyClosedIso_precomp (W : LocallyClosedIn X)
    {G G' : Sheaf AddCommGrpCat.{u} (TopCat.of (W.ZV : Set W.V))} (g : G ⟶ G')
    (F : Sheaf AddCommGrpCat.{u} X) :
    (abelianSheafHomPrecomp (Opens.grothendieckTopology X) ((iBang_locallyClosed W).map g)).app F ≫
        (internalHomLocallyClosedIso W G).hom.app F =
      (internalHomLocallyClosedIso W G').hom.app F ≫
        (Sheaf.pushforward AddCommGrpCat.{u}
          (closedInclusion (X := (Opens.toTopCat X).obj W.V) W.ZV ≫ W.V.inclusion')).map
          ((abelianSheafHomPrecomp (Opens.grothendieckTopology (TopCat.of (W.ZV : Set W.V))) g).app
            ((iUpperShriek_locallyClosed W).obj F)) :=
  internalHomAdjunctionIso_precomp (locallyClosedSupportAdjunction W)
    (intersectionCompatibleLocallyClosed W) g F

end Cases

end SGA.SGA2.ExposeI
