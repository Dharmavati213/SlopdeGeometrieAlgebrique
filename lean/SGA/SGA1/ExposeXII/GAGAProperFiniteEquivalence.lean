/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGAProperEssSurj
import SGA.SGA1.ExposeXII.GAGAProperFinite
import SGA.SGA1.ExposeXII.GAGAFiniteEquivalence
import SGA.SGA1.ExposeXII.EtaleLocalIsomorphism
import SGA.SGA1.ExposeXII.CoveringAnalyticSpace
import SGA.SGA1.ExposeXII.RiemannProjective

/-!
# SGA 1, Exposé XII, 4.6 and 5.1 for proper schemes

Let `X` be proper over `ℂ`.

* XII.4.6, finite case (`finiteAnalyticEquivalenceAt_false_of_isProper`): `X' ↦ X'^an` is an
  equivalence
  between finite `X`-schemes and Hausdorff analytic spaces finite over `X^an`.
* XII.5.1 (`isEquivalence_schemePointsFunctor_of_isProper`): `X' ↦ X'(ℂ)` is an equivalence between
  finite
  étale `X`-schemes and finite coverings of `X(ℂ)`. A finite covering is an analytic space finite
  over
  `X^an`, so it is `X'^an` for a finite `X'`, and `X'` is étale over `X` because `X'^an → X^an` is
  a local
  isomorphism.
* XII.4.6 in full (`finiteAnalyticEquivalenceStatement : FiniteAnalyticEquivalenceStatement`).
* XII.5.2 for proper `X` (`nonempty_etaleFundamentalGroup_continuousMulEquiv_of_isProper`).

The proof of the finite case is the one of `SGA.SGA1.ExposeXII.GAGADirectImageAlgebra` and
`SGA.SGA1.ExposeXII.GAGAFiniteEssSurj` (`X` H-projective), with XII.4.3 and XII.4.4 for proper `X`.
The declarations with the same names as there are in the namespace `AnalyticGluing.ProperCase`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry AnalyticGeometry TensorProduct

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

namespace ProperCase

open LocallyRingedSpace LocallyRingedSpace.Modules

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

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))]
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
    (cohomologyComparisonStatement X F 0)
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
  obtain ⟨μ, hμ⟩ := (bijective_analytification_map_of_isProper X F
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

/-- **XII.4.6, GAGA for the algebra `p_* 𝒪_Y`** (`X` proper over `ℂ`): if `F^an ≅ p_* 𝒪_Y` as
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

/-- **XII.4.6, finite case, essential surjectivity for one space, for `X` proper**: if `p : Y →
X^an` is
finite, `Y` is a Hausdorff analytic space, and `p_* 𝒪_Y` is of finite presentation, then `Y ≅
X'^an` over
`X^an` for a finite `X`-scheme `X'`. -/
theorem exists_iso_analyticSpace_of_isFinitePresentation (X : Scheme.{0})
    [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))] {Y : LocallyRingedSpace.{0}}
    [T2Space Y] (p : Y ⟶ analyticSpace X)
    (hY : IsAnalyticSpaceOver ℂ Y (p ≫ structureMorphism X)) (hp : IsFiniteMap p)
    (hfp : SheafOfModules.IsFinitePresentation.{0}
      ((pushforward p).obj (SheafOfModules.unit Y.ringCatSheaf))) :
    ∃ (X' : Scheme.{0}) (_ : X'.Over (Spec (.of ℂ)))
      (_ : LocallyOfFiniteType (X' ↘ Spec (.of ℂ))) (_ : IsSeparated (X' ↘ Spec (.of ℂ)))
      (f' : X' ⟶ X) (_ : f'.IsOver (Spec (.of ℂ))) (e : Y ≅ analyticSpace X'),
      IsFinite f' ∧ e.hom ≫ analyticMap f' = p := by
  obtain ⟨F, hF, ⟨θ⟩⟩ := allAlgebraic_of_isProper X _ hfp
  obtain ⟨X', f, hf, E, he⟩ := exists_isFinite_of_iso_directImage F θ
  let _ : X'.Over (Spec (.of ℂ)) := ⟨f ≫ X ↘ Spec (.of ℂ)⟩
  have hfo : f.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have : LocallyOfFiniteType (X' ↘ Spec (.of ℂ)) := by
    change LocallyOfFiniteType (f ≫ X ↘ Spec (.of ℂ))
    infer_instance
  have : IsSeparated (X' ↘ Spec (.of ℂ)) := by
    change IsSeparated (f ≫ X ↘ Spec (.of ℂ))
    infer_instance
  have hs : analyticMap f ≫ structureMorphism X = structureMorphism X' := by
    change analyticMap f ≫ toScheme X ≫ (X ↘ Spec (.of ℂ)).toLRSHom =
      toScheme X' ≫ (f ≫ X ↘ Spec (.of ℂ)).toLRSHom
    rw [← Category.assoc, analyticMap_toScheme, Category.assoc]
    rfl
  have : T2Space (analyticSpace X').toPresheafedSpace := t2Space_analyticSpace
  have : T2Space Y.toPresheafedSpace := ‹T2Space Y›
  have : IsIso (directImageComparison (analyticMap_toScheme f)) :=
    isIso_directImageComparison_analyticMap f
  let β : (pullback (toScheme X)).obj
      ((pushforward f.toLRSHom).obj (SheafOfModules.unit X'.toLocallyRingedSpace.ringCatSheaf)) ≅
      (pushforward p).obj (SheafOfModules.unit Y.ringCatSheaf) :=
    (analytification X).mapIso E ≪≫ θ
  have hβ (V : X.Opens) (s : Γ(X', f ⁻¹ᵁ V)) :
      directImageSectionsTo β.hom V s = directImageSectionMap F θ V (E.hom.val.app (op V) s) := by
    have h := congrArg (fun k ↦ k.val.app (op V) s)
      ((pullbackPushforwardAdjunction (toScheme X)).unit.naturality E.hom)
    exact (congrArg (θ.hom.val.app (op (analyticOpen V))) h).symm
  have hone (V : X.Opens) : directImageSectionsTo β.hom V 1 = 1 := by
    obtain ⟨ρ, hρ⟩ := he V
    exact (hβ V 1).trans ((hρ 1).trans (map_one ρ))
  have hmul (V : X.Opens) (s t : Γ(X', f ⁻¹ᵁ V)) : directImageSectionsTo β.hom V (s * t) =
      directImageSectionsTo β.hom V s * directImageSectionsTo β.hom V t := by
    obtain ⟨ρ, hρ⟩ := he V
    refine (hβ V (s * t)).trans ((hρ (s * t)).trans ((map_mul ρ s t).trans ?_))
    exact congrArg₂ (· * ·) ((hβ V s).trans (hρ s)).symm ((hβ V t).trans (hρ t)).symm
  obtain ⟨e, hep⟩ := exists_iso_of_directImageComparison (analyticMap_toScheme f) (q := p)
    (isFiniteMap_analyticMap f).1.isClosedMap (isFiniteMap_analyticMap f).2
    (IsAnalyticSpaceOver.hasTrivialResidueExtensions_of_comp (t := structureMorphism X)
      (by rw [hs]; exact isAnalyticSpaceOver_analyticSpace))
    hp.1.isClosedMap hp.2 hY.hasTrivialResidueExtensions_of_comp
    (fun x ↦ by
      obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
        (Set.mem_univ ((toScheme X).base x)) isOpen_univ
      have : ((Scheme.Modules.pushforward f).obj
          (SheafOfModules.unit X'.ringCatSheaf)).IsQuasicoherent :=
        Scheme.Modules.IsCoherent.isQuasicoherent
      exact ⟨U, hxU, isBaseChangePullbackUnitGerm_toScheme
        ((Scheme.Modules.pushforward f).obj (SheafOfModules.unit X'.ringCatSheaf)) hU hxU⟩)
    β hone hmul
  exact ⟨X', _, inferInstance, inferInstance, f, hfo, e, hf, hep⟩

end ProperCase

end AnalyticGluing

open AnalyticGluing

/-- **XII.4.6, finite case, for `X` proper over `ℂ`**: the functor `X' ↦ X'^an` is an equivalence
from
finite `X`-schemes to Hausdorff analytic spaces finite over `X^an` (in the form of
`FiniteAnalyticEquivalenceAt`; universe `0`). -/
theorem finiteAnalyticEquivalenceAt_false_of_isProper (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [IsProper (X ↘ Spec (.of ℂ))] : FiniteAnalyticEquivalenceAt X false :=
  (finiteAnalyticEquivalenceAt_false_iff_of_isProper X).mpr fun Y p hY hT hp ↦
    have : T2Space Y := hT
    have : T2Space Y.toPresheafedSpace := hT
    ProperCase.exists_iso_analyticSpace_of_isFinitePresentation X p hY hp
      (isFinitePresentation_pushforward_unit
        isAnalyticSpaceOver_analyticSpace hY hp)

/-- The total space of a finite covering of `X(ℂ)` is Hausdorff. -/
lemma t2Space_finiteCovering {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] [IsSeparated (X ↘ Spec (.of ℂ))]
    (E : TopCat.FiniteCovering (TopCat.of (SchemePoints ℂ X))) : T2Space E.obj.left := by
  have hX : T2Space (SchemePoints ℂ X) := SchemePoints.t2Space ℂ X
  have hs := E.isCoveringMap.isSeparatedMap
  refine ⟨fun e e' hne ↦ ?_⟩
  by_cases h : E.obj.hom e = E.obj.hom e'
  · exact hs e e' h hne
  · obtain ⟨u, v, hu, hv, he, he', hd⟩ := t2_separation (X := SchemePoints ℂ X) h
    exact ⟨_, _, hu.preimage E.obj.hom.hom.continuous, hv.preimage E.obj.hom.hom.continuous, he,
        he',
      hd.preimage _⟩

/-- **XII.5.1 for `X` proper**, for one covering: every finite covering of `X(ℂ)` is `X'(ℂ)` for a
finite
étale `X`-scheme `X'`. -/
theorem mem_essImage_schemePointsFunctor_of_isProper (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [IsProper (X ↘ Spec (.of ℂ))] (E : TopCat.FiniteCovering (TopCat.of (SchemePoints ℂ X))) :
    (schemePointsFunctor ℂ X).essImage E := by
  have hT : T2Space (coveringAnalyticSpace E) := t2Space_finiteCovering E
  obtain ⟨X', i₁, i₂, i₃, f', i₄, e, hf, he⟩ :=
    (finiteAnalyticEquivalenceAt_false_iff_of_isProper X).mp
      (finiteAnalyticEquivalenceAt_false_of_isProper X) (coveringAnalyticSpace E)
      (coveringAnalyticMap E) (isAnalyticSpaceOver_coveringAnalyticSpace E) hT
      (isFiniteMap_coveringAnalyticMap E)
  -- the structure of `X'` over `ℂ` is the one through `X`
  have h : f' ≫ X ↘ Spec (.of ℂ) = X' ↘ Spec (.of ℂ) := CategoryTheory.comp_over f' _
  obtain ⟨g⟩ := i₁
  change f' ≫ X ↘ Spec (.of ℂ) = g at h
  subst h
  let _ : X'.Over (Spec (.of ℂ)) := .ofHom (f' ≫ X ↘ Spec (.of ℂ))
  have i₂' : LocallyOfFiniteType (X' ↘ Spec (.of ℂ)) := i₂
  have i₃' : IsSeparated (X' ↘ Spec (.of ℂ)) := i₃
  have i₄' : f'.IsOver (Spec (.of ℂ)) := i₄
  have hl : IsLocalIsomorphism (analyticMap f') := by
    have h := (isLocalIsomorphism_of_isIso e.inv).comp (isLocalIsomorphism_coveringAnalyticMap E)
    have h' : e.inv ≫ coveringAnalyticMap E = analyticMap f' := by
      rw [← he, Iso.inv_hom_id_assoc]
    rwa [h'] at h
  have het : Etale f' := (etale_iff_isLocalIsomorphism_analyticMap f').mpr hl
  let Y : FiniteEtaleCovering X := MorphismProperty.Over.mk ⊤ f' ⟨hf, het⟩
  -- the homeomorphism `X'(ℂ) ≃ E`
  let ψ : analyticSpace X' ≃ₜ E.obj.left :=
    { toFun := fun z ↦ e.inv.base z
      invFun := fun y ↦ e.hom.base y
      left_inv := fun z ↦ congrArg (fun k ↦ k.base z) e.inv_hom_id
      right_inv := fun y ↦ congrArg (fun k ↦ k.base y) e.hom_inv_id
      continuous_toFun := e.inv.base.hom.continuous
      continuous_invFun := e.hom.base.hom.continuous }
  have hψ : ∀ z, E.obj.hom (ψ z) = SchemePoints.map f' (pointsHomeomorph X' z) := fun z ↦ by
    rw [← pointsHomeomorph_coveringMap, ← pointsHomeomorph_analyticMap]
    congr 1
    have h' : e.inv ≫ coveringAnalyticMap E = analyticMap f' := by
      rw [← he, Iso.inv_hom_id_assoc]
    exact congrArg (fun k ↦ k.base z) h'
  refine ⟨Y, ⟨ObjectProperty.isoMk _ (Over.isoMk (TopCat.isoOfHomeo
    ((pointsHomeomorph X').symm.trans ψ)) ?_)⟩⟩
  refine TopCat.hom_ext (ContinuousMap.ext fun q ↦ ?_)
  obtain ⟨z, rfl⟩ := (pointsHomeomorph X').surjective q
  change E.obj.hom (ψ ((pointsHomeomorph X').symm (pointsHomeomorph X' z))) =
    SchemePoints.map f' (pointsHomeomorph X' z)
  rw [Homeomorph.symm_apply_apply, hψ]

/-- **XII.5.1 (Riemann existence theorem) for `X` proper over `ℂ`** (SGA: `X` locally of finite
type): the
functor `X' ↦ X'(ℂ)` from finite étale `X`-schemes to finite coverings of `X(ℂ)` is an equivalence.
-/
theorem isEquivalence_schemePointsFunctor_of_isProper (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [IsProper (X ↘ Spec (.of ℂ))] : (schemePointsFunctor ℂ X).IsEquivalence where
  essSurj := ⟨mem_essImage_schemePointsFunctor_of_isProper X⟩

/-- **XII.4.6, étale case, for `X` proper over `ℂ`**: the functor `X' ↦ X'^an` is an equivalence
from finite
étale `X`-schemes to Hausdorff analytic spaces finite and étale over `X^an` (in the form of
`FiniteAnalyticEquivalenceAt`; universe `0`). -/
theorem finiteAnalyticEquivalenceAt_true_of_isProper (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [IsProper (X ↘ Spec (.of ℂ))] : FiniteAnalyticEquivalenceAt X true :=
  have := isEquivalence_schemePointsFunctor_of_isProper X
  finiteAnalyticEquivalenceAt_true_of_essSurj X

/-- **XII.4.6** (finite and finite étale analytic spaces over `X^an`, `X` proper over `ℂ`). This
proves
`FiniteAnalyticEquivalenceStatement`; the conventions (universe `0`, Hausdorff spaces, finite =
proper with
finite fibres, étale = local isomorphism) are the ones explained there. -/
theorem finiteAnalyticEquivalenceStatement : FiniteAnalyticEquivalenceStatement :=
  finiteAnalyticEquivalenceStatement_iff.mpr fun X _ _ etale ↦ by
    cases etale
    · exact finiteAnalyticEquivalenceAt_false_of_isProper X
    · exact finiteAnalyticEquivalenceAt_true_of_isProper X

/-- **XII.5.2 for `X` proper over `ℂ`** (SGA: `X` locally of finite type): for `X` connected and
`x ∈ X(ℂ)`, the étale fundamental group of `X` at `x` is isomorphic, as a topological group, to the
profinite
completion of the topological fundamental group of `X(ℂ)`. Only the existence of an isomorphism is
stated. -/
theorem nonempty_etaleFundamentalGroup_continuousMulEquiv_of_isProper (X : Scheme.{0})
    [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))] (hX : ConnectedSpace X)
    (x : SchemePoints ℂ X) : Nonempty (ExposeV.etaleFundamentalGroup ℂ x.1 ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion
        (GrpCat.of (FundamentalGroup (SchemePoints ℂ X) x))) := by
  have := isEquivalence_schemePointsFunctor_of_isProper X
  have := SchemePoints.connectedComparison X hX
  have := locallyPathConnectedStatement X
  have := semilocallySimplyConnectedStatement X
  exact nonempty_etaleFundamentalGroup_continuousMulEquiv ℂ x

end SGA.SGA1.ExposeXII
