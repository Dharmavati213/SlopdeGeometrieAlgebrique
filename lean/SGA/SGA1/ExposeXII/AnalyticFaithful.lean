/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGA

/-!
# SGA 1, Exposé XII, 4.5: `X ↦ X^an` is faithful

For `ℂ`-morphisms `f, g : X → Y` of separated `ℂ`-schemes locally of finite type, `f^an = g^an`
implies `f = g` (`AnalyticGluing.eq_of_analyticMap_eq`). This is the injectivity half of XII.4.5
(`AnalyticGluing.injective_analyticMapCLinear`), here without properness, and the injectivity
half of the full faithfulness in XII.4.6 for all `X`-schemes
(`AnalyticGluing.injective_analyticMapOver`).

Proof: `f ∘ φ = g ∘ φ` for `φ : X^an → X` (XII.1.2). The image of `φ` is the set of closed points
of `X`, and `φ` is faithfully flat on stalks (XII.2.1), so `f` and `g` agree at every closed point
`p`, together with their stalk maps there. In the Jacobson scheme `X` every point specializes to a
closed point, so the restrictions of `f` and `g` to small affine neighbourhoods `U` of closed
points (with `f(U), g(U)` in an affine `V`) induce the same homomorphism `Γ(V) → Γ(U)` (sections
of `𝒪_X` are determined by their germs at closed points), and these `U` cover `X`.
-/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Topology

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

open LocallyRingedSpaceComparison

variable {X Y : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [Y.Over (Spec (.of ℂ))] [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))] [IsSeparated (Y ↘ Spec (.of ℂ))]

omit [Y.Over (Spec (.of ℂ))] [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))]
  [IsSeparated (Y ↘ Spec (.of ℂ))] in
/-- Two morphisms `f, g : X → Y` with `f ∘ φ = g ∘ φ` (`φ : X^an → X`) have the same germs at
the closed points of `X`. -/
lemma germ_app_eq_of_toScheme_comp_eq {f g : X ⟶ Y}
    (hφ : toScheme X ≫ f.toLRSHom = toScheme X ≫ g.toLRSHom) {p : X} (hp : p ∈ closedPoints X)
    (V : Y.Opens) (hfp : f p ∈ V) (hgp : g p ∈ V) (s : Γ(Y, V)) :
    X.presheaf.germ (f ⁻¹ᵁ V) p hfp (f.app V s) = X.presheaf.germ (g ⁻¹ᵁ V) p hgp (g.app V s) := by
  rw [← range_toScheme_base] at hp
  obtain ⟨x, rfl⟩ := hp
  have hinj : Function.Injective ((toScheme X).stalkMap x).hom :=
    (isComparison_toScheme.isComparisonHom x).faithfullyFlat.injective
  apply hinj
  have key : ∀ (k₁ k₂ : analyticSpace X ⟶ Y.toLocallyRingedSpace) (_ : k₁ = k₂)
      (h₁ : k₁.base x ∈ V) (h₂ : k₂.base x ∈ V),
      (analyticSpace X).presheaf.germ _ x h₁ (k₁.c.app (op V) s) =
        (analyticSpace X).presheaf.germ _ x h₂ (k₂.c.app (op V) s) := by
    rintro k _ rfl _ _
    rfl
  have e₁ := PresheafedSpace.stalkMap_germ_apply (toScheme X).toHom (f ⁻¹ᵁ V) x hfp (f.app V s)
  have e₂ := PresheafedSpace.stalkMap_germ_apply (toScheme X).toHom (g ⁻¹ᵁ V) x hgp (g.app V s)
  exact e₁.trans ((key _ _ hφ hfp hgp).trans e₂.symm)

omit [Y.Over (Spec (.of ℂ))] [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))]
  [IsSeparated (Y ↘ Spec (.of ℂ))] in
/-- Two morphisms `f, g : X → Y` with `f ∘ φ = g ∘ φ` (`φ : X^an → X`) are equal. -/
theorem eq_of_toScheme_comp_eq {f g : X ⟶ Y}
    (hφ : toScheme X ≫ f.toLRSHom = toScheme X ≫ g.toLRSHom) : f = g := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of ℂ))
  have hpt (p : X) (hp : p ∈ closedPoints X) : f p = g p := by
    rw [← range_toScheme_base] at hp
    obtain ⟨x, rfl⟩ := hp
    exact base_apply_eq_of_eq hφ x
  -- every point specializes to a closed point of any open neighbourhood
  have hcl (q : X) (U : X.Opens) (hq : q ∈ U) : ∃ p ∈ closedPoints X, p ∈ U ∧ q ⤳ p := by
    obtain ⟨p, hp, hpcl⟩ := nonempty_inter_closedPoints (Z := closure {q} ∩ U)
      ⟨q, subset_closure rfl, hq⟩
      (isClosed_closure.isLocallyClosed.inter U.isOpen.isLocallyClosed)
    exact ⟨p, hpcl, hp.2, specializes_iff_mem_closure.mpr hp.1⟩
  refine Scheme.hom_ext_of_forall f g fun q ↦ ?_
  obtain ⟨p, hp, -, hqp⟩ := hcl q ⊤ trivial
  obtain ⟨V, hV, hfpV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top (f p))
  have hgpV : g p ∈ V := hpt p hp ▸ hfpV
  obtain ⟨U, hU, hpU, hUle⟩ := exists_isAffineOpen_mem_and_subset
    (show p ∈ f ⁻¹ᵁ V ⊓ g ⁻¹ᵁ V from ⟨hfpV, hgpV⟩)
  refine ⟨U, hqp.mem_open U.isOpen hpU, ?_⟩
  have e₁ : U ≤ f ⁻¹ᵁ V := fun z hz ↦ (hUle hz).1
  have e₂ : U ≤ g ⁻¹ᵁ V := fun z hz ↦ (hUle hz).2
  have happ : f.appLE V U e₁ = g.appLE V U e₂ := by
    ext s
    refine TopCat.Presheaf.section_ext X.sheaf U _ _ fun q' hq' ↦ ?_
    obtain ⟨p', hp', hp'U, hq'p'⟩ := hcl q' U hq'
    have hspec (t : Γ(X, U)) : X.presheaf.germ U q' hq' t =
        X.presheaf.stalkSpecializes hq'p' (X.presheaf.germ U p' hp'U t) :=
      (congrArg (fun φ ↦ φ.hom t) (X.presheaf.germ_stalkSpecializes hp'U hq'p')).symm
    change X.presheaf.germ U q' hq' _ = X.presheaf.germ U q' hq' _
    rw [hspec, hspec]
    congr 1
    simp only [Scheme.Hom.appLE, CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply]
    exact germ_app_eq_of_toScheme_comp_eq hφ hp' V (e₁ hp'U) (e₂ hp'U) s
  have : IsAffine V := hV
  have hres : f.resLE V U e₁ = g.resLE V U e₂ :=
    ext_of_isAffine (by simp only [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, happ])
  rw [← f.resLE_comp_ι e₁, ← g.resLE_comp_ι e₂, hres]

/-- XII.4.5, faithfulness: for `ℂ`-morphisms `f, g : X → Y` of separated `ℂ`-schemes locally of
finite type, `f^an = g^an` implies `f = g`. -/
theorem eq_of_analyticMap_eq {f g : X ⟶ Y} [f.IsOver (Spec (.of ℂ))] [g.IsOver (Spec (.of ℂ))]
    (h : analyticMap f = analyticMap g) : f = g :=
  eq_of_toScheme_comp_eq (by rw [← analyticMap_toScheme, ← analyticMap_toScheme, h])

/-- XII.4.5, injectivity half: `f ↦ f^an` is injective on `ℂ`-morphisms. SGA states XII.4.5 for
proper `X`, `Y`; injectivity holds for separated `X`, `Y` locally of finite type (separatedness
because `X^an` is built here for separated `X` only). Surjectivity is open
(`AnalyticFullyFaithfulStatement`). -/
theorem injective_analyticMapCLinear :
    Function.Injective (analyticMapCLinear (X := X) (Y := Y)) := fun f g h ↦ by
  have : f.1.IsOver (Spec (.of ℂ)) := ⟨f.2⟩
  have : g.1.IsOver (Spec (.of ℂ)) := ⟨g.2⟩
  exact Subtype.ext (eq_of_analyticMap_eq (congrArg Subtype.val h))

/-- XII.4.6, injectivity half of the full faithfulness, for all `X`-schemes (finite or not):
`g ↦ g^an` is injective on `X`-morphisms `X' → X''`. -/
theorem injective_analyticMapOver {X' X'' : Scheme.{0}} [X'.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (X' ↘ Spec (.of ℂ))] [IsSeparated (X' ↘ Spec (.of ℂ))]
    [X''.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X'' ↘ Spec (.of ℂ))]
    [IsSeparated (X'' ↘ Spec (.of ℂ))] (f' : X' ⟶ X) [f'.IsOver (Spec (.of ℂ))] (f'' : X'' ⟶ X)
    [f''.IsOver (Spec (.of ℂ))] : Function.Injective (analyticMapOver f' f'') := fun g₁ g₂ h ↦ by
  have : g₁.1.IsOver (Spec (.of ℂ)) :=
    ⟨by rw [← CategoryTheory.comp_over f'' (Spec (.of ℂ)), ← Category.assoc, g₁.2,
      CategoryTheory.comp_over]⟩
  have : g₂.1.IsOver (Spec (.of ℂ)) :=
    ⟨by rw [← CategoryTheory.comp_over f'' (Spec (.of ℂ)), ← Category.assoc, g₂.2,
      CategoryTheory.comp_over]⟩
  exact Subtype.ext (eq_of_analyticMap_eq (congrArg Subtype.val h))

end AnalyticGluing

end SGA.SGA1.ExposeXII
