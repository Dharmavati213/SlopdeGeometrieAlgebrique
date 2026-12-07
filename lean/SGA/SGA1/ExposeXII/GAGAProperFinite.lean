/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGAProper
import SGA.SGA1.ExposeXII.GAGAFinite

/-!
# SGA 1, Exposé XII, 4.6 for proper schemes: full faithfulness

Let `X` be proper over `ℂ`. For finite `X`-schemes `X'` and `X''`, every morphism `X'^an → X''^an`
over `X^an` is `g^an` for exactly one `X`-morphism `g : X' → X''`
(`bijective_analyticMapOver_of_isFinite_of_isProper`). The proof is the one of
`SGA.SGA1.ExposeXII.GAGAFinite` (for `X` H-projective), with XII.4.4 (full faithfulness) for proper
`X` in place of the H-projective case.

So the finite case of XII.4.6 holds at `X` if and only if every finite analytic space over `X^an`
comes from a finite `X`-scheme (`finiteAnalyticEquivalenceAt_false_iff_of_isProper`). That last
point is proved in `SGA.SGA1.ExposeXII.GAGAProperFiniteEquivalence`.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry AnalyticGeometry

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

open LocallyRingedSpace.Modules

private lemma comp_comp_comp_eq {C : Type*} [Category C] {W₁ W₂ W₃ W₄ : C} (a : W₁ ⟶ W₂)
    (b : W₂ ⟶ W₃) (t : W₃ ⟶ W₄) (c : W₄ ⟶ W₃) (h : t ≫ c = 𝟙 W₃) :
    (a ≫ b ≫ t) ≫ c = a ≫ b := by
  rw [Category.assoc, Category.assoc, h, Category.comp_id]

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))]
  {X' X'' : Scheme.{0}} [X'.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X' ↘ Spec (.of ℂ))]
  [IsSeparated (X' ↘ Spec (.of ℂ))] [X''.Over (Spec (.of ℂ))]
  [LocallyOfFiniteType (X'' ↘ Spec (.of ℂ))] [IsSeparated (X'' ↘ Spec (.of ℂ))]
  (f' : X' ⟶ X) [f'.IsOver (Spec (.of ℂ))] (f'' : X'' ⟶ X) [f''.IsOver (Spec (.of ℂ))]

/-- **XII.4.6, finite case, fullness, for `X` proper**: for `f' : X' → X`, `f'' : X'' → X` finite,
every morphism `X'^an → X''^an` over `X^an` is `g^an` for an `X`-morphism `g : X' → X''`. -/
theorem surjective_analyticMapOver_of_isFinite_of_isProper [IsFinite f'] [IsFinite f''] : Function.Surjective (analyticMapOver f' f'') := by
  rintro ⟨h, hh⟩
  obtain ⟨θ, -, hθ⟩ := (isIso_directImageComparison_analyticMap f').out
  have := isIso_directImageComparison_analyticMap f''
  -- `h^♯` through the comparisons, and its algebraization
  obtain ⟨φ, hφ⟩ := (bijective_analytification_map_of_isProper X
    ((Scheme.Modules.pushforward f'').obj (SheafOfModules.unit X''.ringCatSheaf))
    ((Scheme.Modules.pushforward f').obj (SheafOfModules.unit X'.ringCatSheaf))).2
    (directImageComparison (analyticMap_toScheme f'') ≫ directImageUnitMap h hh ≫ θ)
  have hφ' : (pullback (toScheme X)).map φ ≫ directImageComparison (analyticMap_toScheme f') =
      directImageComparison (analyticMap_toScheme f'') ≫ directImageUnitMap h hh := by
    refine (congrArg (· ≫ directImageComparison (analyticMap_toScheme f')) hφ).trans ?_
    exact comp_comp_comp_eq _ _ _ _ hθ
  obtain ⟨g, hg, eg, hgφ⟩ := exists_hom_directImageUnitMap_eq f' f'' hh φ hφ'
  have : g.IsOver (Spec (.of ℂ)) :=
    ⟨by rw [← CategoryTheory.comp_over f'' (Spec (.of ℂ)), ← Category.assoc, hg,
      CategoryTheory.comp_over]⟩
  have eu' : analyticMap g ≫ analyticMap f'' = analyticMap f' := by
    rw [← analyticMap_comp, analyticMap_congr hg]
  -- `g^an` and `h` have the same direct image map
  have hnat := pullback_map_directImageUnitMap_comp_directImageComparison
    (analyticMap_toScheme f') (analyticMap_toScheme f'') g.toLRSHom eg (analyticMap g) eu'
    (analyticMap_toScheme g)
  have hstar : directImageUnitMap h hh = directImageUnitMap (analyticMap g) eu' := by
    refine (cancel_epi (directImageComparison (analyticMap_toScheme f''))).mp ?_
    refine hφ'.symm.trans (Eq.trans ?_ hnat)
    rw [hgφ]
    rfl
  refine ⟨⟨g, hg⟩, Subtype.ext (Eq.symm ?_)⟩
  exact eq_of_pushforward_analyticMap f'' hh eu' fun W s y hy₁ hy₂ ↦
    stalkMap_germ_eq_of_directImageUnitMap_eq hh eu' hstar W s y hy₁ hy₂

/-- **XII.4.6, finite case, full faithfulness, for `X` proper**: for `f' : X' → X`,
`f'' : X'' → X` finite, `g ↦ g^an` is a bijection from `X`-morphisms `X' → X''` to morphisms
`X'^an → X''^an` over `X^an`. This is the second of the three clauses of
`FiniteAnalyticEquivalenceStatement`, in the finite case. -/
theorem bijective_analyticMapOver_of_isFinite_of_isProper [IsFinite f'] [IsFinite f''] :
    Function.Bijective (analyticMapOver f' f'') :=
  ⟨injective_analyticMapOver f' f'', surjective_analyticMapOver_of_isFinite_of_isProper f' f''⟩

end AnalyticGluing

open AnalyticGluing

/-- XII.4.6, finite case, for `X` proper, reduced to its third clause: it holds at `X` if and only
if every Hausdorff `ℂ`-analytic space finite over `X^an` is `X'^an` over `X^an` for a finite
`X`-scheme `X'`. -/
theorem finiteAnalyticEquivalenceAt_false_iff_of_isProper (X : Scheme.{0})
    [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))] :
    FiniteAnalyticEquivalenceAt X false ↔
      ∀ (Y : LocallyRingedSpace.{0}) (p : Y ⟶ analyticSpace X),
        IsAnalyticSpaceOver ℂ Y (p ≫ structureMorphism X) → T2Space Y → IsFiniteMap p →
          ∃ (X' : Scheme.{0}) (_ : X'.Over (Spec (.of ℂ)))
            (_ : LocallyOfFiniteType (X' ↘ Spec (.of ℂ))) (_ : IsSeparated (X' ↘ Spec (.of ℂ)))
            (f' : X' ⟶ X) (_ : f'.IsOver (Spec (.of ℂ))) (e : Y ≅ analyticSpace X'),
            IsFinite f' ∧ e.hom ≫ analyticMap f' = p :=
  (finiteAnalyticEquivalenceAt_false_iff X).trans
    ⟨fun h ↦ h.2, fun h ↦ ⟨fun _ _ _ _ _ _ _ _ f' _ f'' _ _ _ ↦
      surjective_analyticMapOver_of_isFinite_of_isProper f' f'', h⟩⟩

end SGA.SGA1.ExposeXII
