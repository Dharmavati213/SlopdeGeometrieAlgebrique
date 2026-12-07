/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVI.SupportedExtGlobalMap
import SGA.SGA2.ExposeVII.HomDetection

/-!
# SGA 2, VI.2.3: the sheaves `ℰxtⁱ_Z(K_n, G)` vanish in the limit

This is the general case of `isZero_colimit_derivedSystem_spec`: `X` is any scheme, and near each point the conditions
of the affine case hold (`IsLocallyAdic`). The sheaves `ℰxtⁱ_Z(K_n, G)` and their limit commute with the restriction to
open subschemes (`nonempty_restrict_colimit_derivedSystem_iso`).
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

namespace SGA.SGA2.ExposeVI

set_option backward.isDefEq.respectTransparency false

section Abstract

universe w

variable {C D C' D' : Type*} [Category C] [Category D] [Category C'] [Category D'] [Abelian C] [Abelian D]
  [Abelian C'] [Abelian D'] [EnoughInjectives C] [EnoughInjectives C'] {J : Type w} [SmallCategory J]
  [HasColimitsOfShape J D] [HasColimitsOfShape J D']

/-- The limit of the systems of derived functors commutes with exact functors. -/
theorem nonempty_map_colimit_derivedSystem_iso (Φ : J ⥤ C ⥤ D) [∀ j, (Φ.obj j).Additive]
    (Φ' : J ⥤ C' ⥤ D') [∀ j, (Φ'.obj j).Additive] (G : C ⥤ C') [G.Additive] [G.PreservesHomology]
    [G.PreservesInjectiveObjects] (H : D ⥤ D') [H.Additive] [PreservesFiniteLimits H]
    [PreservesFiniteColimits H] [PreservesColimitsOfShape J H]
    (e : Φ.flip ⋙ (Functor.whiskeringRight J D D').obj H ≅ G ⋙ Φ'.flip) (i : ℕ) (A : C) :
    Nonempty (H.obj (colimit (derivedSystem Φ i A)) ≅ colimit (derivedSystem Φ' i (G.obj A))) := by
  let W := (Functor.whiskeringRight J D D').obj H
  have : W.Additive := ⟨NatTrans.ext (funext fun _ => H.map_add)⟩
  have : W.PreservesHomology := by
    have : PreservesFiniteLimits W := ⟨fun S _ _ => preservesLimitsOfShape_of_evaluation W S fun j =>
      inferInstanceAs (PreservesLimitsOfShape S ((evaluation J D).obj j ⋙ H))⟩
    have : PreservesFiniteColimits W := ⟨fun S _ _ => preservesColimitsOfShape_of_evaluation W S fun j =>
      inferInstanceAs (PreservesColimitsOfShape S ((evaluation J D).obj j ⋙ H))⟩
    exact Functor.preservesHomologyOfExact _
  let e₁ : derivedSystem Φ i A ⋙ H ≅ W.obj ((Φ.flip.rightDerived i).obj A) :=
    W.mapIso (derivedSystemIso Φ i A).symm
  let e₂ : W.obj ((Φ.flip.rightDerived i).obj A) ≅ ((Φ.flip ⋙ W).rightDerived i).obj A :=
    (ExposeI.rightDerivedPostcomposeIso Φ.flip W i).symm.app A
  let e₃ : ((Φ.flip ⋙ W).rightDerived i).obj A ≅ ((G ⋙ Φ'.flip).rightDerived i).obj A :=
    (ExposeI.rightDerivedFunctorIso e i).app A
  let e₄ : ((G ⋙ Φ'.flip).rightDerived i).obj A ≅ (Φ'.flip.rightDerived i).obj (G.obj A) :=
    (ExposeI.rightDerivedPrecomposeIso G Φ'.flip i).app A
  exact ⟨preservesColimitIso H _ ≪≫
    HasColimit.isoOfNatIso (e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ e₄ ≪≫ derivedSystemIso Φ' i (G.obj A))⟩

end Abstract

section Restriction

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f] (Z : Closeds X)

/-- `ℋom(F, Γ_Z -)` commutes with the restriction to an open subscheme. -/
def schemeHomGammaRestrictIso (F : X.Modules) :
    schemeHomGamma Z F ⋙ Scheme.Modules.restrictFunctor f ≅
      Scheme.Modules.restrictFunctor f ⋙
        schemeHomGamma (schemeClosedSupportPreimage f Z) (F.restrict f) :=
  Functor.isoWhiskerLeft (schemeGammaZFunctor Z) (schemeHomRestrictNatIso f F) ≪≫
    Functor.isoWhiskerRight (schemeGammaZRestrictNatIso f Z) (schemeHomFunctor (F.restrict f))

/-- The restriction of `ℋom(F, -)` is natural in `F`. -/
theorem schemeHomRestrictNatIso_precomp {E F : X.Modules} (a : E ⟶ F) (G : X.Modules) :
    (Scheme.Modules.restrictFunctor f).map ((schemeHomPrecomp a).app G) ≫
        (schemeHomRestrictNatIso f E).hom.app G =
      (schemeHomRestrictNatIso f F).hom.app G ≫
        (schemeHomPrecomp ((Scheme.Modules.restrictFunctor f).map a)).app
          ((Scheme.Modules.restrictFunctor f).obj G) := by
  ext U φ
  apply moduleLocalHom_ext
  intro V x
  rfl

/-- The restriction of `ℋom(F, Γ_Z -)` is natural in `F`. -/
theorem schemeHomGammaRestrictIso_precomp {E F : X.Modules} (a : E ⟶ F) (G : X.Modules) :
    (Scheme.Modules.restrictFunctor f).map ((schemeHomGammaPrecomp Z a).app G) ≫
        (schemeHomGammaRestrictIso f Z E).hom.app G =
      (schemeHomGammaRestrictIso f Z F).hom.app G ≫
        (schemeHomGammaPrecomp (schemeClosedSupportPreimage f Z)
          ((Scheme.Modules.restrictFunctor f).map a)).app ((Scheme.Modules.restrictFunctor f).obj G) := by
  have h1 := schemeHomRestrictNatIso_precomp f a ((schemeGammaZFunctor Z).obj G)
  have h2 := (schemeHomPrecomp ((Scheme.Modules.restrictFunctor f).map a)).naturality
    ((schemeGammaZRestrictNatIso f Z).hom.app G)
  change (Scheme.Modules.restrictFunctor f).map ((schemeHomPrecomp a).app ((schemeGammaZFunctor Z).obj G)) ≫
      (schemeHomRestrictNatIso f E).hom.app ((schemeGammaZFunctor Z).obj G) ≫
        (schemeHomFunctor (E.restrict f)).map ((schemeGammaZRestrictNatIso f Z).hom.app G) =
    ((schemeHomRestrictNatIso f F).hom.app ((schemeGammaZFunctor Z).obj G) ≫
        (schemeHomFunctor (F.restrict f)).map ((schemeGammaZRestrictNatIso f Z).hom.app G)) ≫ _
  rw [← Category.assoc, h1, Category.assoc, Category.assoc]
  exact congrArg (fun k => (schemeHomRestrictNatIso f F).hom.app ((schemeGammaZFunctor Z).obj G) ≫ k) h2.symm

variable (K : ℕᵒᵖ ⥤ X.Modules)

/-- The restriction to `Y` of the system `n ↦ ℋom(K_n, Γ_Z G)`. -/
def systemRestrictObjIso (G : X.Modules) :
    (schemeHomGammaSystem Z K).flip.obj G ⋙ Scheme.Modules.restrictFunctor f ≅
      (schemeHomGammaSystem (schemeClosedSupportPreimage f Z)
        (K ⋙ Scheme.Modules.restrictFunctor f)).flip.obj ((Scheme.Modules.restrictFunctor f).obj G) :=
  NatIso.ofComponents (fun n => (schemeHomGammaRestrictIso f Z (K.obj (op n))).app G)
    (fun a => schemeHomGammaRestrictIso_precomp f Z (K.map a.op) G)

/-- The restriction to `Y` of the system `n ↦ ℋom(K_n, Γ_Z G)` is natural in `G`. -/
def systemRestrictIso :
    (schemeHomGammaSystem Z K).flip ⋙
        (Functor.whiskeringRight ℕ X.Modules Y.Modules).obj (Scheme.Modules.restrictFunctor f) ≅
      Scheme.Modules.restrictFunctor f ⋙ (schemeHomGammaSystem (schemeClosedSupportPreimage f Z)
        (K ⋙ Scheme.Modules.restrictFunctor f)).flip :=
  NatIso.ofComponents (fun G => systemRestrictObjIso f Z K G)
    (fun g => NatTrans.ext (funext fun n => (schemeHomGammaRestrictIso f Z (K.obj (op n))).hom.naturality g))

/-- The limit of the sheaves `ℰxtⁱ_Z(K_n, G)` commutes with the restriction to an open subscheme. -/
theorem nonempty_restrict_colimit_derivedSystem_iso (i : ℕ) (G : X.Modules) :
    Nonempty ((Scheme.Modules.restrictFunctor f).obj (colimit (derivedSystem (schemeHomGammaSystem Z K) i G)) ≅
      colimit (derivedSystem (schemeHomGammaSystem (schemeClosedSupportPreimage f Z)
        (K ⋙ Scheme.Modules.restrictFunctor f)) i ((Scheme.Modules.restrictFunctor f).obj G))) := by
  have : (Scheme.Modules.restrictFunctor f).PreservesHomology := Functor.preservesHomologyOfExact _
  have := schemeModulesRestrict_preservesInjectiveObjects f
  exact nonempty_map_colimit_derivedSystem_iso (schemeHomGammaSystem Z K)
    (schemeHomGammaSystem (schemeClosedSupportPreimage f Z) (K ⋙ Scheme.Modules.restrictFunctor f))
    (Scheme.Modules.restrictFunctor f) (Scheme.Modules.restrictFunctor f) (systemRestrictIso f Z K) i G

end Restriction

section Global

variable {X : Scheme.{u}}

/-- Near each point of `X` there is a noetherian affine chart on which `Z` is the closed set of an ideal `I`, the modules
`K_n` are coherent, and the image of `K_{n+k}` in `K_n` lies in `I^k K_n`. -/
def IsLocallyAdic (Z : Closeds X) (K : ℕᵒᵖ ⥤ X.Modules) : Prop :=
  ∀ x : X, ∃ (R : CommRingCat.{u}) (_ : IsNoetherianRing R) (f : Spec R ⟶ X) (_ : IsOpenImmersion f)
    (I : Ideal R), x ∈ Set.range f ∧ ExposeII.affineSupportClosed I = schemeClosedSupportPreimage f Z ∧
    (∀ n, ((Scheme.Modules.restrictFunctor f).obj (K.obj (op n))).IsQuasicoherent) ∧
    (∀ n, Module.Finite R ((moduleSpecΓFunctor (R := R)).obj
      ((Scheme.Modules.restrictFunctor f).obj (K.obj (op n))))) ∧
    ∀ (n k : ℕ) (x : (moduleSpecΓFunctor (R := R)).obj
        ((Scheme.Modules.restrictFunctor f).obj (K.obj (op (n + k))))),
      ((moduleSpecΓFunctor (R := R)).map ((Scheme.Modules.restrictFunctor f).map
        (K.map (homOfLE (Nat.le_add_right n k)).op))).hom x ∈
        (I ^ k • ⊤ : Submodule R ((moduleSpecΓFunctor (R := R)).obj
          ((Scheme.Modules.restrictFunctor f).obj (K.obj (op n)))))

/-- A module is zero if it is zero on an open chart around each point. -/
theorem isZero_of_forall_exists_restrict (M : X.Modules)
    (h : ∀ x : X, ∃ (Y : Scheme.{u}) (f : Y ⟶ X) (_ : IsOpenImmersion f), x ∈ Set.range f ∧
      IsZero ((Scheme.Modules.restrictFunctor f).obj M)) : IsZero M := by
  refine ExposeVII.schemeModule_isZero_of_stalk_subsingleton _ fun x => ?_
  obtain ⟨Y, f, hf, ⟨y, rfl⟩, hM⟩ := h x
  refine not_nontrivial_iff_subsingleton.mp fun hx => ?_
  have hy : y ∈ ExposeVII.schemeModuleSupport (M.restrict f) := by
    rw [ExposeVII.schemeModuleSupport_restrict]
    exact hx
  have h0 := (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).mp
    ((SheafOfModules.toSheaf Y.ringCatSheaf).map_isZero hM) y
  exact not_nontrivial_iff_subsingleton.mpr (AddCommGrpCat.isZero_iff_subsingleton.mp h0) hy

/-- The sheaves `ℰxtⁱ_Z(K_n, G)` have limit zero, for `G` quasi-coherent. -/
theorem isZero_colimit_derivedSystem (Z : Closeds X) (K : ℕᵒᵖ ⥤ X.Modules) (hK : IsLocallyAdic Z K)
    (G : X.Modules) [G.IsQuasicoherent] (i : ℕ) :
    IsZero (colimit (derivedSystem (schemeHomGammaSystem Z K) i G)) := by
  refine isZero_of_forall_exists_restrict _ fun x => ?_
  obtain ⟨R, hR, f, hf, I, hx, hI, hqc, hfin, hadic⟩ := hK x
  refine ⟨Spec R, f, hf, hx, ?_⟩
  obtain ⟨e⟩ := nonempty_restrict_colimit_derivedSystem_iso f Z K i G
  have hG : ((Scheme.Modules.restrictFunctor f).obj G).IsQuasicoherent :=
    inferInstanceAs (G.restrict f).IsQuasicoherent
  have h := isZero_colimit_derivedSystem_spec I (K ⋙ Scheme.Modules.restrictFunctor f) hqc hfin hadic i
    ((Scheme.Modules.restrictFunctor f).obj G) hG
  rw [hI] at h
  exact h.of_iso e

end Global

end SGA.SGA2.ExposeVI
