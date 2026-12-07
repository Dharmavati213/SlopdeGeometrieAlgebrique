/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIII.ObstructionGroupReduction

/-!
# SGA 1, Exposé III, 5.2 and 5.3: the group of the extensions is a sheaf on `Y₀`

III.5.3: the extensions of `gₙ : Yₙ ⟶ Xₙ` to `Yₙ₊₁ ⟶ Xₙ₊₁` form a formally principal homogeneous sheaf under
`𝒢 = ℋom(g₀^* Ω_{X₀/S₀}, gr^{n+1}(𝒪_Y))`, a sheaf on `Y₀`. Other files have this with a sheaf on `Yₙ`. Here the sheaf is on
`Y₀`, as in SGA.

* `reducedExtensionGroup`: the sheaf `𝒢` on `Y₀`.
* `reducedExtensionGroupIso`: its direct image on `Yₙ₊₁` is the group of the extensions.
* `exists_simplyTransitive_addAction_reduced`: III.5.3. No condition on `X` is needed.
* `exists_nonempty_liftSet_of_smooth`: III.5.2: if `X` is smooth, there are extensions locally, so the sheaf is principal
  homogeneous.
* `exists_bijective_endomorphisms_reduced`: III.6.1: the endomorphisms of `Xₙ₊₁` that are the identity on `Xₙ` are the sections
  of a sheaf on `X₀`.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Stacks.Thickenings Stacks.Smooth Stacks.Cohomology.SheafTorsor
open Stacks.AlgebraicGeometry.InternalHomModules (sheafHomModules)

namespace SGA.SGA1.ExposeIII

attribute [local implicit_reducible]
  TopCat.Sheaf
  structureSheafRing
  SheafOfModules.toSheaf

section Reduction

variable {S' S₀ X' X₀ Y₀ Y Y' : Scheme.{u}} {p' : X' ⟶ S'} {s : S₀ ⟶ S'}
  {p₀ : X₀ ⟶ S₀} {jX : X₀ ⟶ X'} (hX : IsPullback jX p₀ p' s)
  (u : Y ⟶ Y') [IsClosedImmersion u] (w : Y₀ ⟶ Y) [IsClosedImmersion w]
  (h : Y ⟶ X') (g₀ : Y₀ ⟶ X₀) (hg₀ : g₀ ≫ jX = w ≫ h) (hsq : u.ker ^ 2 = ⊥) (hmul : (w ≫ u).ker * u.ker = ⊥)

/-- III.5.3: the sheaf `𝒢 = ℋom(g₀^* Ω_{X₀/S₀}, gr^{n+1}(𝒪_Y))` on `Y₀`. Here `gr^{n+1}(𝒪_Y)` is the ideal of `Yₙ` in `Yₙ₊₁`,
as a module on `Y₀` (`conormalOnReduction`). -/
noncomputable abbrev reducedExtensionGroup (p₀ : X₀ ⟶ S₀) (u : Y ⟶ Y') [IsClosedImmersion u] (w : Y₀ ⟶ Y)
    (g₀ : Y₀ ⟶ X₀) : Y₀.Modules :=
  sheafHomModules ((Scheme.Modules.pullback g₀).obj (Scheme.Hom.relativeDifferentials p₀)) (conormalOnReduction u w)

/-- III.5.3: the direct image of `𝒢` on `Yₙ₊₁`, as a sheaf of abelian groups. Its sections over `V` are the sections of `𝒢`
over the inverse image of `V` in `Y₀`. -/
noncomputable abbrev reducedExtensionGroupDirectImage (p₀ : X₀ ⟶ S₀) (u : Y ⟶ Y') [IsClosedImmersion u] (w : Y₀ ⟶ Y)
    (g₀ : Y₀ ⟶ X₀) : TopCat.Sheaf AddCommGrpCat.{u} Y'.carrier :=
  (SheafOfModules.toSheaf Y'.ringCatSheaf).obj
    ((Scheme.Modules.pushforward (w ≫ u)).obj (reducedExtensionGroup p₀ u w g₀))

/-- The inverse images on `Y₀` of `Ω_{X₀/S₀}` and of `Ω_{X'/S'}` agree; `X'` need not be smooth over `S'`. -/
noncomputable def pullbackDifferentialsIsoOfIsPullback :
    (Scheme.Modules.pullback (w ≫ h)).obj (Scheme.Hom.relativeDifferentials p') ≅
      (Scheme.Modules.pullback g₀).obj (Scheme.Hom.relativeDifferentials p₀) :=
  (Scheme.Modules.pullbackCongr hg₀.symm).app _ ≪≫
    ((Scheme.Modules.pullbackComp g₀ jX).app _).symm ≪≫
    (Scheme.Modules.pullback g₀).mapIso (pullbackRelativeDifferentialsIsoOfIsPullback hX)

include hX hg₀ hsq hmul in
/-- III.5.3: the group of the extensions, as a sheaf on `Yₙ₊₁`, is the direct image of the sheaf `𝒢` on `Y₀`. -/
noncomputable def reducedExtensionGroupIso :
    extensionGroupSheaf p' u h ≅ reducedExtensionGroupDirectImage p₀ u w g₀ :=
  extensionGroupSheafIso p' u h w (conormalOnReduction u w) (conormalSheafIsoOnReduction u w hsq hmul)
      (Stacks.SheafOfModules.canonicalSheafHom _ _) ≪≫
    (SheafOfModules.toSheaf Y'.ringCatSheaf).mapIso ((Scheme.Modules.pushforward (w ≫ u)).mapIso
      (AlgebraicGeometry.SheafHom.objIsoOfIsoLeft (pullbackDifferentialsIsoOfIsPullback hX w h g₀ hg₀)
        (Stacks.SheafOfModules.canonicalSheafHom _ (conormalOnReduction u w))
        (Stacks.SheafOfModules.canonicalSheafHom _ (conormalOnReduction u w))))

variable (q' : Y' ⟶ S')

include hX hg₀ hsq hmul in
/-- III.5.3, with the group on `Y₀`: let `X'` be a scheme over `S'`, `S₀ ⟶ S'` a morphism and `X₀ = X' ×_{S'} S₀`. Let
`u : Y ⟶ Y'` be a closed immersion of `S'`-schemes with ideal `J`, and `Y₀` a closed subscheme of `Y` with ideal `I` in `Y'`,
such that `J² = 0` and `I J = 0`. Let `h : Y ⟶ X'` be a morphism that induces `g₀ : Y₀ ⟶ X₀`. The sheaf on `Y'` of the
`S'`-morphisms `Y' ⟶ X'` which extend `h` is formally principal homogeneous under the sheaf `ℋom(g₀^* Ω_{X₀/S₀}, J)` on `Y₀`:
the group of its sections over the inverse image of `V` acts on the extensions over `V`, in a way compatible with restriction,
and for two extensions there is exactly one section that maps the first to the second.

SGA's case is `S' = Sₙ₊₁`, `X' = Xₙ₊₁`, `Y = Yₙ`, `Y' = Yₙ₊₁`, and `h` is the composed morphism `Yₙ ⟶ Xₙ ⟶ Xₙ₊₁`; an extension
of `gₙ : Yₙ ⟶ Xₙ` is the same as an extension of `h`. -/
theorem exists_simplyTransitive_addAction_reduced :
    ∃ act : ∀ V : Opens Y'.carrier, (reducedExtensionGroupDirectImage p₀ u w g₀).presheaf.obj (op V) →
        LiftSet p' u h q' V → LiftSet p' u h q' V,
      (∀ (V : Opens Y'.carrier) (b : LiftSet p' u h q' V), act V 0 b = b) ∧
      (∀ (V : Opens Y'.carrier) (σ τ : (reducedExtensionGroupDirectImage p₀ u w g₀).presheaf.obj (op V))
        (b : LiftSet p' u h q' V), act V (σ + τ) b = act V σ (act V τ b)) ∧
      (∀ (V V' : Opens Y'.carrier) (hle : V' ≤ V)
        (σ : (reducedExtensionGroupDirectImage p₀ u w g₀).presheaf.obj (op V)) (b : LiftSet p' u h q' V),
        (liftPresheaf p' u h q').map (homOfLE hle).op (act V σ b) =
          act V' ((reducedExtensionGroupDirectImage p₀ u w g₀).presheaf.map (homOfLE hle).op σ)
            ((liftPresheaf p' u h q').map (homOfLE hle).op b)) ∧
      ∀ (V : Opens Y'.carrier) (b c : LiftSet p' u h q' V), ∃! σ, act V σ b = c := by
  let E := reducedExtensionGroupIso hX u w h g₀ hg₀ hsq hmul
  -- the isomorphism on sections
  let i (V : Opens Y'.carrier) : (reducedExtensionGroupDirectImage p₀ u w g₀).presheaf.obj (op V) →+
      (extensionGroupSheaf p' u h).presheaf.obj (op V) := (E.inv.hom.app (op V)).hom
  have hb (V : Opens Y'.carrier) : Function.Bijective (i V) :=
    (((sheafSections (Opens.grothendieckTopology Y'.carrier) AddCommGrpCat.{u}).obj (op V)).mapIso
      E.symm).addCommGroupIsoToAddEquiv.bijective
  refine ⟨fun V σ b ↦ extensionAct p' q' u h hsq V (i V σ) b, fun V b ↦ ?_, fun V σ τ b ↦ ?_, fun V V' hle σ b ↦ ?_,
    fun V b c ↦ ?_⟩
  · dsimp only
    rw [map_zero]
    exact extensionAct_zero p' q' u h hsq V b
  · dsimp only
    rw [map_add]
    exact extensionAct_add p' q' u h hsq V _ _ b
  · have e : (extensionGroupSheaf p' u h).presheaf.map (homOfLE hle).op (i V σ) =
        i V' ((reducedExtensionGroupDirectImage p₀ u w g₀).presheaf.map (homOfLE hle).op σ) :=
      (ConcreteCategory.congr_hom (E.inv.hom.naturality (homOfLE hle).op) σ).symm
    refine (map_extensionAct p' q' u h hsq V V' hle (i V σ) b).trans ?_
    exact congrArg (fun z ↦ extensionAct p' q' u h hsq V' z ((liftPresheaf p' u h q').map (homOfLE hle).op b)) e
  · obtain ⟨σ, hσ, hσ'⟩ := existsUnique_extensionAct_eq p' q' u h hsq V b c
    obtain ⟨τ, hτ⟩ := (hb V).2 σ
    refine ⟨τ, ?_, fun τ' h' ↦ (hb V).1 ((hσ' _ h').trans hτ.symm)⟩
    dsimp only
    rw [hτ]
    exact hσ

include hsq in
/-- III.5.2: if `X'` is smooth over `S'` and `h` is an `S'`-morphism, then there are extensions locally on `Y'`. With
`exists_simplyTransitive_addAction_reduced`: the sheaf of the extensions is principal homogeneous under the sheaf
`ℋom(g₀^* Ω_{X₀/S₀}, J)` on `Y₀`. -/
theorem exists_nonempty_liftSet_of_smooth [Smooth p'] (hh : h ≫ p' = u ≫ q') (y : Y') :
    ∃ V : Opens Y'.carrier, y ∈ V ∧ Nonempty (LiftSet p' u h q' V) := by
  have hu : Function.Surjective u :=
    (Stacks.Thickenings.IsFirstOrderThickening.isThickening ⟨inferInstance, hsq⟩).2
  obtain ⟨z, rfl⟩ := hu y
  obtain ⟨V, hV, g, hg₁, hg₂⟩ := exists_extension_of_smooth p' q' u hu h hh z
  exact ⟨V, hV, ⟨⟨g, hg₁, hg₂⟩⟩⟩

end Reduction

section Endomorphisms

variable {S' S₀ X' X X₀ : Scheme.{u}} {p' : X' ⟶ S'} {s : S₀ ⟶ S'} {p₀ : X₀ ⟶ S₀} (u : X ⟶ X') [IsClosedImmersion u]
  (w : X₀ ⟶ X) [IsClosedImmersion w] (hX : IsPullback (w ≫ u) p₀ p' s) (hsq : u.ker ^ 2 = ⊥)
  (hmul : (w ≫ u).ker * u.ker = ⊥)

include hX hsq hmul in
/-- III.6.1, with the group on `X₀`: let `X'` be a scheme over `S'`, `u : X ⟶ X'` a closed subscheme with ideal `J`, and
`X₀ = X' ×_{S'} S₀` a closed subscheme of `X` with ideal `I` in `X'`, such that `J² = 0` and `I J = 0`. Over every open subset
`V` of `X'`, the `S'`-morphisms `V ⟶ X'` that are the inclusion on `V ∩ X` correspond to the sections of
`ℋom(Ω_{X₀/S₀}, J)` over the inverse image of `V` in `X₀`, in a way compatible with restriction, and the section `0`
corresponds to the inclusion. (These morphisms are automorphisms of `V`. That the bijection is an isomorphism of groups is
`autThickeningEquivHom`, for the global sections.) -/
theorem exists_bijective_endomorphisms_reduced :
    ∃ e : ∀ V : Opens X'.carrier, (reducedExtensionGroupDirectImage p₀ u w (𝟙 X₀)).presheaf.obj (op V) →
        LiftSet p' u u p' V,
      (∀ V, Function.Bijective (e V)) ∧ (∀ V, (e V 0).1 = Scheme.Opens.ι V) ∧
      ∀ (V V' : Opens X'.carrier) (hle : V' ≤ V)
        (σ : (reducedExtensionGroupDirectImage p₀ u w (𝟙 X₀)).presheaf.obj (op V)),
        (liftPresheaf p' u u p').map (homOfLE hle).op (e V σ) =
          e V' ((reducedExtensionGroupDirectImage p₀ u w (𝟙 X₀)).presheaf.map (homOfLE hle).op σ) := by
  obtain ⟨act, h₀, -, hres, huniq⟩ :=
    exists_simplyTransitive_addAction_reduced hX u w u (𝟙 X₀) (Category.id_comp _) hsq hmul p'
  -- the inclusion of an open subset
  let b (V : Opens X'.carrier) : LiftSet p' u u p' V := ⟨Scheme.Opens.ι V, rfl, morphismRestrict_ι u V⟩
  refine ⟨fun V σ ↦ act V σ (b V), fun V ↦ ⟨fun σ τ h ↦ ?_, fun c ↦ ?_⟩, fun V ↦ ?_, fun V V' hle σ ↦ ?_⟩
  · exact (huniq V (b V) (act V τ (b V))).unique h rfl
  · exact (huniq V (b V) c).exists
  · exact congrArg Subtype.val (h₀ V (b V))
  · refine (hres V V' hle σ (b V)).trans ?_
    congr 1
    exact Subtype.ext (X'.homOfLE_ι hle)

end Endomorphisms

end SGA.SGA1.ExposeIII
