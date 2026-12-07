/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.AnalyticFiniteDirectImage
import SGA.SGA1.ExposeXII.GAGASerre
import SGA.SGA1.ExposeXII.GAGAFiniteEtale
import SGA.Foundations.Analytic.AffineOverAlgebraHom
import SGA.Foundations.Analytic.ModulesDirectImageAlgebra
import StacksFrontier.AlgebraicGeometry.PushforwardCoherent
import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic

/-!
# SGA 1, Exposé XII, 4.6, finite case: full faithfulness for H-projective `X`

For `X` H-projective over `ℂ` and finite `X`-schemes `f' : X' → X`, `f'' : X'' → X`, every
morphism `h : X'^an → X''^an` over `X^an` is `g^an` for an `X`-morphism `g : X' → X''`
(`AnalyticGluing.surjective_analyticMapOver_of_isFinite`); with the injectivity of `g ↦ g^an`
(`AnalyticGluing.injective_analyticMapOver`) this is the full faithfulness half of XII.4.6 in the
finite (ramified) case.

SGA's proof, as formalized:
* `h` induces `h^♯ : (f''^an)_* 𝒪_{X''^an} ⟶ (f'^an)_* 𝒪_{X'^an}`
  (`LocallyRingedSpace.Modules.directImageUnitMap`);
* through the isomorphisms `θ : (f_* 𝒪)^an ≅ (f^an)_* 𝒪` (`isIso_directImageComparison_analyticMap`)
  it is a morphism `(f''_* 𝒪_{X''})^an ⟶ (f'_* 𝒪_{X'})^an` of analytifications of coherent sheaves
  (Stacks 01Y6), hence `φ^an` for a unique `φ : f''_* 𝒪_{X''} ⟶ f'_* 𝒪_{X'}` (XII.4.4, full
  faithfulness, for H-projective `X`: `bijective_analytification_map_of_isHProjective`);
* `φ` is a morphism of `𝒪_X`-algebras, because `h^♯` is multiplicative and
  `Γ(V, 𝒪_{X'}) → Γ(φ'⁻¹ V, 𝒪_{X'^an})` is injective (`injective_toScheme_c_app`: the stalk maps
  of `φ'` are faithfully flat and `X'` is Jacobson);
* `φ = g^♯` for an `X`-morphism `g` (Stacks 01SA, `exists_hom_over_of_sectionsRingHom`);
* `g^an` and `h` induce the same `(f''^an)_* 𝒪 ⟶ (f'^an)_* 𝒪` (naturality of `θ`,
  `pullback_map_directImageUnitMap_comp_directImageComparison`), so `g^an = h`
  (`eq_of_pushforward_analyticMap`).
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry AnalyticGeometry

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

open LocallyRingedSpace.Modules

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))]

/-- The comparison `φ : X^an → X` is injective on sections: `Γ(V, 𝒪_X) → Γ(φ⁻¹ V, 𝒪_{X^an})`. A
section whose image vanishes has zero germs at the closed points of `V` (the stalk maps of `φ` are
faithfully flat, XII.2.1), hence everywhere, every point of `V` specializing to a closed point of
`V` (`X` is Jacobson). -/
theorem injective_toScheme_c_app (V : X.Opens) :
    Function.Injective ((toScheme X).c.app (op V)) := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of ℂ))
  rw [injective_iff_map_eq_zero]
  intro s hs
  have hcl (p : X) (hp : p ∈ closedPoints X) (hpV : p ∈ V) : X.presheaf.germ V p hpV s = 0 := by
    rw [← range_toScheme_base] at hp
    obtain ⟨x, rfl⟩ := hp
    have hinj : Function.Injective ((toScheme X).stalkMap x).hom :=
      (isComparison_toScheme.isComparisonHom x).faithfullyFlat.injective
    apply hinj
    rw [map_zero]
    refine (LocallyRingedSpace.stalkMap_germ_apply (toScheme X) V x hpV s).trans ?_
    rw [hs, map_zero]
  refine TopCat.Presheaf.section_ext X.sheaf V s 0 fun q hq ↦ ?_
  obtain ⟨p, hp, hpcl⟩ := nonempty_inter_closedPoints (Z := closure {q} ∩ (V : Set X))
    ⟨q, subset_closure rfl, hq⟩
    (isClosed_closure.isLocallyClosed.inter V.isOpen.isLocallyClosed)
  have hqp : q ⤳ p := specializes_iff_mem_closure.mpr hp.1
  have hspec : X.presheaf.germ V q hq s =
      X.presheaf.stalkSpecializes hqp (X.presheaf.germ V p hp.2 s) :=
    (congrArg (fun φ ↦ φ.hom s) (X.presheaf.germ_stalkSpecializes hp.2 hqp)).symm
  change X.presheaf.germ V q hq s = X.presheaf.germ V q hq 0
  rw [hspec, hcl p hpcl hp.2, map_zero, map_zero]

variable {X' : Scheme.{0}} [X'.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X' ↘ Spec (.of ℂ))]
  [IsSeparated (X' ↘ Spec (.of ℂ))]

omit [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))] [X'.Over (Spec (.of ℂ))]
  [LocallyOfFiniteType (X' ↘ Spec (.of ℂ))] [IsSeparated (X' ↘ Spec (.of ℂ))] in
/-- The direct image `f_* 𝒪_{X'}` along a finite morphism is coherent (quasi-coherent, Stacks 02KG,
and of finite type, Stacks 01Y6). -/
instance isCoherent_pushforward_unit (f : X' ⟶ X) [IsFinite f] :
    ((Scheme.Modules.pushforward f).obj (SheafOfModules.unit X'.ringCatSheaf)).IsCoherent :=
  have : (SheafOfModules.unit X'.ringCatSheaf).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit X'
  have : (SheafOfModules.unit X'.ringCatSheaf).IsFiniteType :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isFiniteType_unit X'
  { isQuasicoherent :=
      Stacks.AlgebraicGeometry.AffinePushforward.pushforward_isQuasicoherent_of_isAffineHom f _
    isFiniteType :=
      Stacks.AlgebraicGeometry.PushforwardCoherent.isFiniteType_pushforward_of_isFinite f _ }

private lemma comp_comp_comp_eq {C : Type*} [Category C] {W₁ W₂ W₃ W₄ : C} (a : W₁ ⟶ W₂)
    (b : W₂ ⟶ W₃) (t : W₃ ⟶ W₄) (c : W₄ ⟶ W₃) (h : t ≫ c = 𝟙 W₃) :
    (a ≫ b ≫ t) ≫ c = a ≫ b := by
  rw [Category.assoc, Category.assoc, h, Category.comp_id]

section Main

variable {X'' : Scheme.{0}} [X''.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X'' ↘ Spec (.of ℂ))]
  [IsSeparated (X'' ↘ Spec (.of ℂ))]
  (f' : X' ⟶ X) [f'.IsOver (Spec (.of ℂ))] (f'' : X'' ⟶ X) [f''.IsOver (Spec (.of ℂ))]

/-- If `φ : f''_* 𝒪_{X''} ⟶ f'_* 𝒪_{X'}` satisfies `φ^an ≫ θ' = θ'' ≫ h^♯` for a morphism
`h : X'^an → X''^an` over `X^an`, then `φ = g^♯` for an `X`-morphism `g : X' → X''`
(`f'`, `f''` affine). -/
theorem exists_hom_directImageUnitMap_eq [IsAffineHom f'] [IsAffineHom f'']
    {h : analyticSpace X' ⟶ analyticSpace X''} (hh : h ≫ analyticMap f'' = analyticMap f')
    (φ : (pushforward f''.toLRSHom).obj
        (SheafOfModules.unit X''.toLocallyRingedSpace.ringCatSheaf) ⟶
      (pushforward f'.toLRSHom).obj (SheafOfModules.unit X'.toLocallyRingedSpace.ringCatSheaf))
    (hφ : (pullback (toScheme X)).map φ ≫ directImageComparison (analyticMap_toScheme f') =
      directImageComparison (analyticMap_toScheme f'') ≫ directImageUnitMap h hh) :
    ∃ (g : X' ⟶ X'') (_ : g ≫ f'' = f') (eg : g.toLRSHom ≫ f''.toLRSHom = f'.toLRSHom),
      directImageUnitMap g.toLRSHom eg = φ := by
  obtain ⟨g, hg, happ⟩ := exists_hom_over_of_sectionsRingHom (f := f') (f' := f'')
    (fun U ↦ directImageAlgebraHom (analyticMap_toScheme f') (analyticMap_toScheme f'') hh φ hφ U
      (injective_toScheme_c_app _))
    (fun U V j r ↦ directImageSectionsMap_map φ j r)
    (fun U a ↦ directImageAlgebraHom_c_app (analyticMap_toScheme f') (analyticMap_toScheme f'')
      hh φ hφ U (injective_toScheme_c_app _) a)
  subst hg
  refine ⟨g, rfl, rfl, directImageUnitMap_eq_of_forall φ rfl fun U r ↦ ?_⟩
  have h₁ := congrArg (fun k ↦ k.hom r) (happ U le_rfl)
  refine Eq.trans ?_ h₁
  change X'.presheaf.map _ (g.app (f'' ⁻¹ᵁ U) r) = X'.presheaf.map _ (g.app (f'' ⁻¹ᵁ U) r)
  congr 1

/-- **XII.4.6, finite case, fullness, for `X` H-projective**: for `f' : X' → X`, `f'' : X'' → X`
finite, every morphism `X'^an → X''^an` over `X^an` is `g^an` for an `X`-morphism
`g : X' → X''`. -/
theorem surjective_analyticMapOver_of_isFinite [IsHProjective (X ↘ Spec (.of ℂ))]
    [IsFinite f'] [IsFinite f''] : Function.Surjective (analyticMapOver f' f'') := by
  rintro ⟨h, hh⟩
  obtain ⟨θ, -, hθ⟩ := (isIso_directImageComparison_analyticMap f').out
  have := isIso_directImageComparison_analyticMap f''
  -- `h^♯` through the comparisons, and its algebraization
  obtain ⟨φ, hφ⟩ := (bijective_analytification_map_of_isHProjective X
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

/-- **XII.4.6, finite case, full faithfulness, for `X` H-projective**: for `f' : X' → X`,
`f'' : X'' → X` finite, `g ↦ g^an` is a bijection from `X`-morphisms `X' → X''` to morphisms
`X'^an → X''^an` over `X^an`. (SGA states it for `X` proper.) -/
theorem bijective_analyticMapOver_of_isFinite [IsHProjective (X ↘ Spec (.of ℂ))]
    [IsFinite f'] [IsFinite f''] : Function.Bijective (analyticMapOver f' f'') :=
  ⟨injective_analyticMapOver f' f'', surjective_analyticMapOver_of_isFinite f' f''⟩

end Main

end AnalyticGluing

open AnalyticGluing

/-- XII.4.6, finite case, for `X` H-projective, reduced to essential surjectivity: the finite case
holds at `X` iff every Hausdorff `ℂ`-analytic space finite over `X^an` is `X'^an` over `X^an` for
a finite `X`-scheme `X'`. The other two clauses (`f'^an` finite, and full faithfulness) are proved
(`isFiniteMap_analyticMap`, `bijective_analyticMapOver_of_isFinite`). -/
theorem finiteAnalyticEquivalenceAt_false_iff_of_isHProjective (X : Scheme.{0})
    [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))] [IsHProjective (X ↘ Spec (.of ℂ))] :
    FiniteAnalyticEquivalenceAt X false ↔
      ∀ (Y : LocallyRingedSpace.{0}) (p : Y ⟶ analyticSpace X),
        IsAnalyticSpaceOver ℂ Y (p ≫ structureMorphism X) → T2Space Y → IsFiniteMap p →
          ∃ (X' : Scheme.{0}) (_ : X'.Over (Spec (.of ℂ)))
            (_ : LocallyOfFiniteType (X' ↘ Spec (.of ℂ))) (_ : IsSeparated (X' ↘ Spec (.of ℂ)))
            (f' : X' ⟶ X) (_ : f'.IsOver (Spec (.of ℂ))) (e : Y ≅ analyticSpace X'),
            IsFinite f' ∧ e.hom ≫ analyticMap f' = p :=
  (finiteAnalyticEquivalenceAt_false_iff X).trans
    ⟨fun h ↦ h.2, fun h ↦ ⟨fun _ _ _ _ _ _ _ _ f' _ f'' _ _ _ ↦
      surjective_analyticMapOver_of_isFinite f' f'', h⟩⟩

end SGA.SGA1.ExposeXII
