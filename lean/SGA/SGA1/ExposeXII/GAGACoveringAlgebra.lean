/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.CoveringAlgebra
import SGA.SGA1.ExposeXII.GAGASerreEssSurj
import SGA.Foundations.Analytic.ModulesHomMap

/-!
# SGA 1, Exposé XII, 4.6: GAGA for the algebra of a finite covering, multiplicative part

Let `X` be H-projective over `ℂ`, `E → X(ℂ)` a finite covering, `𝒜 = p_* p⁻¹ 𝒪_{X^an}` its
algebra (`AnalyticGluing.coveringAlgebra E`), `F` a coherent `𝒪_X`-module and `θ : F^an ≅ 𝒜`
(XII.4.4 provides one: `projectiveCoherentEquivalenceStatement`). For every open `U ⊆ X`, the image
of `Γ(U, F) → 𝒜(φ⁻¹(U))`, `s ↦ θ(φ^* s)` (`coveringSectionMap`), is a subalgebra:

* `one_mem_range_coveringSectionMap`: `1 ∈ 𝒜(X^an) = Γ(X^an, F^an)` comes from `Γ(X, F)` by GAGA
  in degree `0` (XII.4.3, `projectiveCohomologyComparisonStatement`);
* `mul_mem_range_coveringSectionMap`: the multiplication `𝒜 ⟶ ℋom(𝒜, 𝒜)`
  (`LocallyRingedSpace.coveringMul`) is, through `θ` (conjugation, `sheafHomMap θ θ⁻¹`) and
  `ℋom(F, F)^an ≅ ℋom(F^an, F^an)` (Stacks 0C6I, `sheafHomPullbackComparison`), the
  analytification of some `μ : F ⟶ ℋom(F, F)` (XII.4.4, full faithfulness,
  `bijective_analytification_map_of_isHProjective`); the section formula of the comparison gives
  `θ(φ^* (μ s t)) = θ(φ^* s) θ(φ^* t)`.

This is "GAGA for coherent algebras" (SGA 1 XII.4.6, proof) in the form used for XII.5.1.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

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

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [IsHProjective (X ↘ Spec (.of ℂ))]
  {E : TopCat.FiniteCovering (TopCat.of (SchemePoints ℂ X))}

/-- XII.4.6 (algebra part), unit: `1 ∈ 𝒜(φ⁻¹(U))` is the image of a section of `F` over `U`. -/
theorem one_mem_range_coveringSectionMap (F : X.Modules) [F.IsCoherent]
    (θ : (analytification X).obj F ≅ coveringAlgebra E) (U : X.Opens) :
    (1 : coveringSections (coveringMap E) (analyticOpen U)) ∈
      LinearMap.range (coveringSectionMap θ.hom U) := by
  have hbij := (bijective_pullbackCohomologyMap_zero_iff (toScheme X) F).mp
    (projectiveCohomologyComparisonStatement X F 0)
  obtain ⟨u, hu⟩ := hbij.2 (θ.inv.val.app (op ⊤) (coveringOne (coveringMap E) ⊤))
  refine ⟨F.presheaf.map (homOfLE le_top).op u, ?_⟩
  rw [coveringSectionMap_apply]
  erw [unit_app_map_top (toScheme X) F U u, hu, PresheafOfModules.naturality_apply θ.hom.val]
  have h : θ.hom.val.app (op ⊤) (θ.inv.val.app (op ⊤) (coveringOne (coveringMap E) ⊤)) =
      coveringOne (coveringMap E) ⊤ :=
    congrArg (fun g : coveringAlgebra E ⟶ coveringAlgebra E ↦
      g.val.app (op ⊤) (coveringOne (coveringMap E) ⊤)) θ.inv_hom_id
  erw [h]
  exact map_one (coveringRes (coveringMap E) (le_top : analyticOpen U ≤ ⊤))

/-- XII.4.6 (algebra part), products: the image of `Γ(U, F) → 𝒜(φ⁻¹(U))` is closed under
products. -/
theorem mul_mem_range_coveringSectionMap (F : X.Modules) [F.IsCoherent]
    (θ : (analytification X).obj F ≅ coveringAlgebra E) (U : X.Opens) :
    ∀ a b, a ∈ LinearMap.range (coveringSectionMap θ.hom U) →
      b ∈ LinearMap.range (coveringSectionMap θ.hom U) →
        a * b ∈ LinearMap.range (coveringSectionMap θ.hom U) := by
  rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of ℂ))
  have := isFinitePresentation_of_isCoherent F
  have := isCoherent_sheafHom (Z := X) F F
  have hc := isSheafHomPullbackComparison_sheafHomPullbackComparison (toScheme X) F F
  have : IsIso (sheafHomPullbackComparison (toScheme X) F F) :=
    isIso_of_isSheafHomPullbackComparison (toScheme X) flat_stalkMap_toScheme hc
  let m' : (analytification X).obj F ⟶
      sheafHom ((analytification X).obj F) ((analytification X).obj F) :=
    θ.hom ≫ coveringMul (coveringMap E) ≫ sheafHomMap θ.hom θ.inv
  obtain ⟨μ, hμ⟩ := (bijective_analytification_map_of_isHProjective X F
    (sheafHom (X := X.toLocallyRingedSpace) F F)).2
      (m' ≫ inv (sheafHomPullbackComparison (toScheme X) F F))
  refine ⟨HomOn.app (M := F) (N := F) (μ.val.app (op U) s) U le_rfl t, ?_⟩
  have h := unit_app_homOn_app (toScheme X) μ hc m' (by
    change (analytification X).map μ ≫ _ = _
    rw [hμ, Category.assoc, IsIso.inv_hom_id, Category.comp_id]) U s t
  rw [coveringSectionMap_apply]
  erw [h]
  have h5 (z : (coveringAlgebra E).presheaf.obj (op (analyticOpen U))) :
      θ.hom.val.app (op (analyticOpen U)) (θ.inv.val.app (op (analyticOpen U)) z) = z :=
    congrArg (fun g : coveringAlgebra E ⟶ coveringAlgebra E ↦
      g.val.app (op (analyticOpen U)) z) θ.inv_hom_id
  exact h5 _

end AnalyticGluing

end SGA.SGA1.ExposeXII
