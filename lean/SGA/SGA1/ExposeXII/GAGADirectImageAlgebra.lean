/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGAFinite
import SGA.SGA1.ExposeXII.GAGACoveringAlgebra
import SGA.Foundations.Analytic.ModulesDirectImageMul
import SGA.Foundations.Analytic.AffineOverOfModule

/-!
# SGA 1, Exposé XII, 4.6: GAGA for the algebra `p_* 𝒪_Y` of a space `p : Y → X^an`

Let `X` be H-projective over `ℂ`, `p : Y → X^an` a morphism of locally ringed spaces, `F` a coherent
`𝒪_X`-module and `θ : F^an ≅ p_* 𝒪_Y` an isomorphism of `𝒪_{X^an}`-modules (by XII.4.4 there is one
if `p_* 𝒪_Y` is coherent). Then the multiplication of `p_* 𝒪_Y` comes from one of `F`
(`AnalyticGluing.directImageEmbedding`):
* `F → φ_* F^an` is injective on sections, for every `𝒪_X`-module `F` (`injective_unit_app`: the
  maps `𝒪_{X,φ(x)} → 𝒪_{X^an,x}` are faithfully flat);
* `1` comes from `Γ(X, F)` by GAGA in degree `0` (XII.4.3);
* the products come from a morphism `F ⟶ ℋom(F, F)` by GAGA for morphisms (XII.4.4), as in
  `GAGACoveringAlgebra`.

Hence `F ≅ f_* 𝒪_{X'}` for a finite morphism `f : X' → X`, with the multiplication read in
`p_* 𝒪_Y` (`AnalyticGluing.exists_isFinite_of_iso_directImage`): `X' = Spec_X F`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry TensorProduct

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

open LocallyRingedSpace LocallyRingedSpace.Modules

section Injective

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))]

/-- A section of an `𝒪_X`-module whose image in `F^an` vanishes has zero germs at the closed points
(XII.2.1: `𝒪_{X,φ(x)} → 𝒪_{X^an,x}` is faithfully flat). -/
lemma germ_eq_zero_of_unit_app_eq_zero (F : X.Modules) (V : X.Opens) (s : Γ(F, V))
    (hs : ((pullbackPushforwardAdjunction (toScheme X)).unit.app F).val.app (op V) s = 0)
    (x : analyticSpace X) (hx : x ∈ analyticOpen V) :
    F.presheaf.germ V ((toScheme X).base x) hx s = 0 := by
  let _ := ((toScheme X).stalkMap x).hom.toAlgebra
  have : Module.FaithfullyFlat (X.presheaf.stalk ((toScheme X).base x))
      ((analyticSpace X).presheaf.stalk x) :=
    (isComparison_toScheme.isComparisonHom x).faithfullyFlat
  have h := pullbackStalkLinearEquiv_germ_unit (toScheme X) F x V hx s
  have h0 : pullbackStalkLinearEquiv x (toScheme X) F
      (((pullback (toScheme X)).obj F).presheaf.germ ((Opens.map (toScheme X).base).obj V) x hx
        (((pullbackPushforwardAdjunction (toScheme X)).unit.app F).val.app (op V) s)) = 0 := by
    refine (congrArg (fun t ↦ pullbackStalkLinearEquiv x (toScheme X) F
      (((pullback (toScheme X)).obj F).presheaf.germ ((Opens.map (toScheme X).base).obj V) x hx t))
      hs).trans ?_
    erw [map_zero, map_zero]
  have hinj := Module.FaithfullyFlat.tensorProduct_mk_injective
    (A := X.presheaf.stalk ((toScheme X).base x)) (B := (analyticSpace X).presheaf.stalk x)
    (F.presheaf.stalk ((toScheme X).base x))
  apply hinj
  rw [map_zero]
  exact h.symm.trans h0

/-- `F → φ_* F^an` is injective on sections, for every `𝒪_X`-module `F`. -/
theorem injective_unit_app (F : X.Modules) (V : X.Opens) :
    Function.Injective
      (((pullbackPushforwardAdjunction (toScheme X)).unit.app F).val.app (op V)) := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of ℂ))
  refine (injective_iff_map_eq_zero (((pullbackPushforwardAdjunction (toScheme X)).unit.app
    F).val.app (op V)).hom).mpr fun s hs ↦ ?_
  have hcl (p : X) (hp : p ∈ closedPoints X) (hpV : p ∈ V) : F.presheaf.germ V p hpV s = 0 := by
    rw [← range_toScheme_base] at hp
    obtain ⟨x, rfl⟩ := hp
    exact germ_eq_zero_of_unit_app_eq_zero F V s hs x hpV
  refine TopCat.Presheaf.section_ext (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X) V s 0
    fun q hq ↦ ?_
  obtain ⟨p, hp, hpcl⟩ := nonempty_inter_closedPoints (Z := closure {q} ∩ (V : Set X))
    ⟨q, subset_closure rfl, hq⟩
    (isClosed_closure.isLocallyClosed.inter V.isOpen.isLocallyClosed)
  have hqp : q ⤳ p := specializes_iff_mem_closure.mpr hp.1
  have hspec : F.presheaf.germ V q hq s =
      F.presheaf.stalkSpecializes hqp (F.presheaf.germ V p hp.2 s) :=
    (congrArg (fun φ ↦ φ.hom s) (F.presheaf.germ_stalkSpecializes hp.2 hqp)).symm
  change F.presheaf.germ V q hq s = F.presheaf.germ V q hq 0
  rw [hspec, hcl p hpcl hp.2, map_zero, map_zero]

end Injective

section General

variable {Y Z : LocallyRingedSpace.{0}} (f : Y ⟶ Z)

/-- The image under the unit `M → f_* f^* M` of the restriction of a global section `u` is the
restriction of its image `pullbackGlobalSectionsMap f M u`. -/
private lemma unit_app_map_top (M : Z.Modules) (V : Opens Z) (u : M.presheaf.obj (op ⊤)) :
    ((pullbackPushforwardAdjunction f).unit.app M).val.app (op V)
      (M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op u) =
    ((pullback f).obj M).presheaf.map (homOfLE (le_top : (Opens.map f.base).obj V ≤ ⊤)).op
      (pullbackGlobalSectionsMap f M u) := by
  rw [pullbackGlobalSectionsMap_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  erw [PresheafOfModules.naturality_apply]
  rfl

/-- If `f^* μ ≫ c = m'` for a morphism `μ : M ⟶ ℋom(M, M)` and a comparison
`c : f^* ℋom(M, M) ⟶ ℋom(f^* M, f^* M)` satisfying the section formula, then the unit
`M → f_* f^* M` carries `μ(s)(t)` to `m'(f^* s)(f^* t)`. -/
private lemma unit_app_homOn_app {M : Z.Modules} (μ : M ⟶ sheafHom M M)
    {c : (pullback f).obj (sheafHom M M) ⟶ sheafHom ((pullback f).obj M) ((pullback f).obj M)}
    (hc : IsSheafHomPullbackComparison f c)
    (m' : (pullback f).obj M ⟶ sheafHom ((pullback f).obj M) ((pullback f).obj M))
    (hμ : (pullback f).map μ ≫ c = m') (U : Opens Z) (s t : M.presheaf.obj (op U)) :
    ((pullbackPushforwardAdjunction f).unit.app M).val.app (op U)
      (HomOn.app (M := M) (N := M) (μ.val.app (op U) s) U le_rfl t) =
    HomOn.app (M := (pullback f).obj M) (N := (pullback f).obj M)
      (m'.val.app (op ((Opens.map f.base).obj U))
        (((pullbackPushforwardAdjunction f).unit.app M).val.app (op U) s))
      ((Opens.map f.base).obj U) le_rfl
      (((pullbackPushforwardAdjunction f).unit.app M).val.app (op U) t) := by
  rw [← hc U U le_rfl (μ.val.app (op U) s) t, Adjunction.homEquiv_unit]
  have key : μ ≫ (pullbackPushforwardAdjunction f).unit.app (sheafHom M M) ≫
      (pushforward f).map c =
      (pullbackPushforwardAdjunction f).unit.app M ≫ (pushforward f).map m' := by
    rw [← hμ, Functor.map_comp, ← Category.assoc, ← Category.assoc,
      ← (pullbackPushforwardAdjunction f).unit_naturality]
  have h2 := congrArg (fun g : M ⟶ (pushforward f).obj
    (sheafHom ((pullback f).obj M) ((pullback f).obj M)) ↦ g.val.app (op U) s) key
  exact congrArg (fun φ : HomOn ((pullback f).obj M) ((pullback f).obj M)
    ((Opens.map f.base).obj U) ↦ φ.app ((Opens.map f.base).obj U) le_rfl
      (((pullbackPushforwardAdjunction f).unit.app M).val.app (op U) t)) h2

end General

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [IsHProjective (X ↘ Spec (.of ℂ))]
  {Y : LocallyRingedSpace.{0}} {p : Y ⟶ analyticSpace X} (F : X.Modules)
  (θ : (analytification X).obj F ≅ (pushforward p).obj (SheafOfModules.unit Y.ringCatSheaf))

/-- The map `Γ(U, F) → Γ(p⁻¹ φ⁻¹ U, 𝒪_Y)`, `s ↦ θ(φ^* s)`. -/
def directImageSectionMap (U : X.Opens) :
    Γ(F, U) →+ Y.presheaf.obj (op ((Opens.map p.base).obj (analyticOpen U))) where
  toFun s := θ.hom.val.app (op (analyticOpen U))
    (((pullbackPushforwardAdjunction (toScheme X)).unit.app F).val.app (op U) s)
  map_zero' := by
    erw [map_zero, map_zero]
  map_add' s t := by
    erw [map_add, map_add]

lemma directImageSectionMap_apply (U : X.Opens) (s : Γ(F, U)) :
    directImageSectionMap F θ U s = θ.hom.val.app (op (analyticOpen U))
      (((pullbackPushforwardAdjunction (toScheme X)).unit.app F).val.app (op U) s) :=
  rfl

lemma injective_directImageSectionMap (U : X.Opens) :
    Function.Injective (directImageSectionMap F θ U) := by
  intro s t h
  apply injective_unit_app F U
  have h' := congrArg (θ.inv.val.app (op (analyticOpen U))) h
  have hid (z : ((analytification X).obj F).val.obj (op (analyticOpen U))) :
      θ.inv.val.app (op (analyticOpen U)) (θ.hom.val.app (op (analyticOpen U)) z) = z :=
    congrArg (fun g : (analytification X).obj F ⟶ (analytification X).obj F ↦
      g.val.app (op (analyticOpen U)) z) θ.hom_inv_id
  exact (hid _).symm.trans (h'.trans (hid _))

lemma directImageSectionMap_map {U V : X.Opens} (j : V ⟶ U) (s : Γ(F, U)) :
    directImageSectionMap F θ V (F.presheaf.map j.op s) =
      Y.presheaf.map ((Opens.map p.base).map ((Opens.map (toScheme X).base).map j)).op
        (directImageSectionMap F θ U s) := by
  have h₁ := PresheafOfModules.naturality_apply
    ((pullbackPushforwardAdjunction (toScheme X)).unit.app F).val j.op s
  have h₂ := PresheafOfModules.naturality_apply θ.hom.val
    ((Opens.map (toScheme X).base).map j).op
    (((pullbackPushforwardAdjunction (toScheme X)).unit.app F).val.app (op U) s)
  exact (congrArg (θ.hom.val.app (op (analyticOpen V))) h₁).trans h₂

lemma directImageSectionMap_smul (U : X.Opens) (a : Γ(X, U)) (s : Γ(F, U)) :
    directImageSectionMap F θ U (a • s) =
      (show Y.presheaf.obj (op ((Opens.map p.base).obj (analyticOpen U))) from
        (p ≫ toScheme X).c.app (op U) a) * directImageSectionMap F θ U s := by
  rw [directImageSectionMap_apply]
  erw [(((pullbackPushforwardAdjunction (toScheme X)).unit.app F).val.app (op U)).hom.map_smul,
    (θ.hom.val.app (op (analyticOpen U))).hom.map_smul]
  rfl

variable [F.IsCoherent]

/-- XII.4.6 (algebra part), unit: `1` is the image of a section of `F` over `U`. -/
theorem exists_directImageSectionMap_eq_one (U : X.Opens) :
    ∃ s, directImageSectionMap F θ U s = 1 := by
  have hbij := (bijective_pullbackCohomologyMap_zero_iff (toScheme X) F).mp
    (projectiveCohomologyComparisonStatement X F 0)
  obtain ⟨u, hu⟩ := hbij.2 (θ.inv.val.app (op ⊤)
    (1 : Y.presheaf.obj (op ((Opens.map p.base).obj ⊤))))
  refine ⟨F.presheaf.map (homOfLE le_top).op u, ?_⟩
  rw [directImageSectionMap_apply]
  erw [unit_app_map_top (toScheme X) F U u, hu, PresheafOfModules.naturality_apply θ.hom.val]
  have h : θ.hom.val.app (op ⊤) (θ.inv.val.app (op ⊤)
      (1 : Y.presheaf.obj (op ((Opens.map p.base).obj ⊤)))) =
      (1 : Y.presheaf.obj (op ((Opens.map p.base).obj ⊤))) :=
    congrArg (fun g : (pushforward p).obj (SheafOfModules.unit Y.ringCatSheaf) ⟶
      (pushforward p).obj (SheafOfModules.unit Y.ringCatSheaf) ↦ g.val.app (op ⊤)
        (1 : Y.presheaf.obj (op ((Opens.map p.base).obj ⊤)))) θ.inv_hom_id
  erw [h]
  exact map_one (directImageRes p (le_top : analyticOpen U ≤ ⊤))

/-- XII.4.6 (algebra part), products: the image of `Γ(U, F)` is closed under products. -/
theorem exists_directImageSectionMap_eq_mul (U : X.Opens) (s t : Γ(F, U)) :
    ∃ r, directImageSectionMap F θ U r =
      directImageSectionMap F θ U s * directImageSectionMap F θ U t := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of ℂ))
  have := isFinitePresentation_of_isCoherent F
  have := isCoherent_sheafHom (Z := X) F F
  have hc := isSheafHomPullbackComparison_sheafHomPullbackComparison (toScheme X) F F
  have : IsIso (sheafHomPullbackComparison (toScheme X) F F) :=
    isIso_of_isSheafHomPullbackComparison (toScheme X) flat_stalkMap_toScheme hc
  let m' : (analytification X).obj F ⟶
      sheafHom ((analytification X).obj F) ((analytification X).obj F) :=
    θ.hom ≫ directImageMul p ≫ sheafHomMap θ.hom θ.inv
  obtain ⟨μ, hμ⟩ := (bijective_analytification_map_of_isHProjective X F
    (sheafHom (X := X.toLocallyRingedSpace) F F)).2
      (m' ≫ inv (sheafHomPullbackComparison (toScheme X) F F))
  refine ⟨HomOn.app (M := F) (N := F) (μ.val.app (op U) s) U le_rfl t, ?_⟩
  have h := unit_app_homOn_app (toScheme X) μ hc m' (by
    change (analytification X).map μ ≫ _ = _
    rw [hμ, Category.assoc, IsIso.inv_hom_id, Category.comp_id]) U s t
  rw [directImageSectionMap_apply]
  erw [h]
  have h5 (z : Y.presheaf.obj (op ((Opens.map p.base).obj (analyticOpen U)))) :
      θ.hom.val.app (op (analyticOpen U)) (θ.inv.val.app (op (analyticOpen U)) z) = z :=
    congrArg (fun g : (pushforward p).obj (SheafOfModules.unit Y.ringCatSheaf) ⟶
      (pushforward p).obj (SheafOfModules.unit Y.ringCatSheaf) ↦
      g.val.app (op (analyticOpen U)) z) θ.inv_hom_id
  exact (h5 _).trans (directImageMul_val_app_app p (analyticOpen U) _ _)

/-- The structure map of the direct image of `𝒪_Y` to `X`, as a presheaf of rings. -/
def directImageEmbedding :
    ModuleEmbedding F ((p ≫ toScheme X).base _* Y.presheaf) (p ≫ toScheme X).c where
  toFun U := directImageSectionMap F θ U
  injective := injective_directImageSectionMap F θ
  map_res j s := directImageSectionMap_map F θ j s
  map_smul := directImageSectionMap_smul F θ
  one_mem := exists_directImageSectionMap_eq_one F θ
  mul_mem := exists_directImageSectionMap_eq_mul F θ

/-- **XII.4.6, GAGA for the algebra `p_* 𝒪_Y`** (`X` H-projective over `ℂ`): if `F^an ≅ p_* 𝒪_Y` as
`𝒪_{X^an}`-modules, with `F` coherent, then `F ≅ f_* 𝒪_{X'}` for a finite morphism `f : X' → X`,
such that `Γ(f⁻¹ U, 𝒪_{X'}) ≅ Γ(U, F) → Γ(p⁻¹ φ⁻¹ U, 𝒪_Y)` are ring maps. -/
theorem exists_isFinite_of_iso_directImage :
    ∃ (X' : Scheme.{0}) (f : X' ⟶ X) (_ : IsFinite f)
      (E : (Scheme.Modules.pushforward f).obj (SheafOfModules.unit X'.ringCatSheaf) ≅ F),
      ∀ U : X.Opens, ∃ e : Γ(X', f ⁻¹ᵁ U) →+*
          Y.presheaf.obj (op ((Opens.map p.base).obj (analyticOpen U))),
        ∀ r : Γ(X', f ⁻¹ᵁ U), directImageSectionMap F θ U (E.hom.val.app (op U) r) = e r :=
  have : F.IsQuasicoherent := Scheme.Modules.IsCoherent.isQuasicoherent
  have : F.IsFiniteType := Scheme.Modules.IsCoherent.isFiniteType
  (directImageEmbedding F θ).exists_isFinite

end AnalyticGluing

end SGA.SGA1.ExposeXII
