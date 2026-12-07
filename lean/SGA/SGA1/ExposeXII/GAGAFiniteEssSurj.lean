/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGADirectImageAlgebra
import SGA.SGA1.ExposeXII.GAGACartanSerre
import SGA.Foundations.Analytic.ModulesDirectImageAlgebraIso
import SGA.Foundations.Analytic.AnalyticResidueExtension
import SGA.Foundations.Analytic.FiniteMapStatements

/-!
# SGA 1, Exposé XII, 4.6, finite case: essential surjectivity, given that `p_* 𝒪_Y` is coherent

Let `X` be H-projective over `ℂ` and `p : Y → X^an` a finite morphism from a Hausdorff analytic
space. If `p_* 𝒪_Y` is coherent (of finite presentation), then `Y ≅ X'^an` over `X^an` for a finite
`X`-scheme `X'` (`AnalyticGluing.exists_iso_analyticSpace_of_isFinitePresentation`). That
`p_* 𝒪_Y` is always coherent is Grauert's finite mapping theorem. In this file it is a hypothesis.
It is proved for structure sheaves in `SGA.Foundations.Analytic.FiniteMapGrauert`, and the
unconditional results are in `SGA.SGA1.ExposeXII.GAGAFiniteEquivalence`. Here:
* `finiteAnalyticEquivalenceAt_false_of_isFinitePresentation`: the finite case of XII.4.6 at `X`, if
  `p_* 𝒪_Y` is coherent for every finite `p : Y → X^an`;
* `finiteAnalyticEquivalenceAt_false_of_finiteMappingStatement`: the same, from
  `AnalyticGeometry.FiniteMappingStatement`.

SGA's proof, as formalized:
* GAGA (XII.4.4) gives a coherent `F` with `F^an ≅ p_* 𝒪_Y`, and the multiplication of `p_* 𝒪_Y`
  comes from `F`, so that `F ≅ f_* 𝒪_{X'}` for a finite `f : X' → X`
  (`AnalyticGluing.exists_isFinite_of_iso_directImage`);
* `(f^an)_* 𝒪_{X'^an} ≅ (f_* 𝒪_{X'})^an ≅ F^an ≅ p_* 𝒪_Y` as algebras, so `Y ≅ X'^an` over `X^an`
  (`LocallyRingedSpace.Modules.exists_iso_of_directImageComparison`).
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry AnalyticGeometry

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

open LocallyRingedSpace LocallyRingedSpace.Modules

/-- **XII.4.6, finite case, essential surjectivity for one space, for `X` H-projective**: if
`p : Y → X^an` is finite, `Y` is a Hausdorff analytic space, and `p_* 𝒪_Y` is of finite presentation
(hypothesis, Grauert's finite mapping theorem), then `Y ≅ X'^an` over `X^an` for a finite `X`-scheme
`X'`. -/
theorem exists_iso_analyticSpace_of_isFinitePresentation (X : Scheme.{0})
    [X.Over (Spec (.of ℂ))] [IsHProjective (X ↘ Spec (.of ℂ))] {Y : LocallyRingedSpace.{0}}
    [T2Space Y] (p : Y ⟶ analyticSpace X)
    (hY : IsAnalyticSpaceOver ℂ Y (p ≫ structureMorphism X)) (hp : IsFiniteMap p)
    (hfp : SheafOfModules.IsFinitePresentation.{0}
      ((pushforward p).obj (SheafOfModules.unit Y.ringCatSheaf))) :
    ∃ (X' : Scheme.{0}) (_ : X'.Over (Spec (.of ℂ)))
      (_ : LocallyOfFiniteType (X' ↘ Spec (.of ℂ))) (_ : IsSeparated (X' ↘ Spec (.of ℂ)))
      (f' : X' ⟶ X) (_ : f'.IsOver (Spec (.of ℂ))) (e : Y ≅ analyticSpace X'),
      IsFinite f' ∧ e.hom ≫ analyticMap f' = p := by
  obtain ⟨F, hF, ⟨θ⟩⟩ := (projectiveCoherentEquivalenceStatement X).2.2 _ hfp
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

end AnalyticGluing

open AnalyticGluing

/-- The structure sheaf is of finite presentation. -/
private lemma isFinitePresentation_unit (Y : LocallyRingedSpace.{0}) :
    SheafOfModules.IsFinitePresentation.{0} (SheafOfModules.unit Y.ringCatSheaf) :=
  inferInstance

/-- XII.4.6, finite case, for `X` H-projective, under the hypothesis that `p_* 𝒪_Y` is of finite
presentation for every Hausdorff analytic space `Y` finite over `X^an` (Grauert's finite mapping
theorem for structure sheaves). Unconditional version:
`finiteAnalyticEquivalenceAt_false_of_isHProjective`. -/
theorem finiteAnalyticEquivalenceAt_false_of_isFinitePresentation (X : Scheme.{0})
    [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))] [IsHProjective (X ↘ Spec (.of ℂ))]
    (H : ∀ (Y : LocallyRingedSpace.{0}) (p : Y ⟶ analyticSpace X),
      IsAnalyticSpaceOver ℂ Y (p ≫ structureMorphism X) → T2Space Y → IsFiniteMap p →
        SheafOfModules.IsFinitePresentation.{0} ((LocallyRingedSpace.Modules.pushforward p).obj
          (SheafOfModules.unit Y.ringCatSheaf))) :
    FiniteAnalyticEquivalenceAt X false :=
  (finiteAnalyticEquivalenceAt_false_iff_of_isHProjective X).mpr fun Y p hY hT hp ↦
    exists_iso_analyticSpace_of_isFinitePresentation X p hY hp (H Y p hY hT hp)

/-- **XII.4.6, finite case, for `X` H-projective, from Grauert's finite mapping theorem**: if
`AnalyticGeometry.FiniteMappingStatement` holds (hypothesis: Grauert's theorem for all coherent
modules, proved in this repository for structure sheaves only), then for `X`
H-projective over `ℂ` the functor `X' ↦ X'^an` is an equivalence from finite `X`-schemes to
Hausdorff analytic spaces finite over `X^an`. (SGA states it for `X` proper.) -/
theorem finiteAnalyticEquivalenceAt_false_of_finiteMappingStatement
    (hFM : FiniteMappingStatement) (X : Scheme.{0})
    [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))] [IsHProjective (X ↘ Spec (.of ℂ))] :
    FiniteAnalyticEquivalenceAt X false :=
  finiteAnalyticEquivalenceAt_false_of_isFinitePresentation X fun Y p hY hT hp ↦
    hFM (analyticSpace X) Y (structureMorphism X) p isAnalyticSpaceOver_analyticSpace hY
      t2Space_analyticSpace hT hp _ (isFinitePresentation_unit Y)

end SGA.SGA1.ExposeXII
