/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import SGA.SGA4.ExposeIV.PullbackRightAdjoint
import StacksFrontier.CategoryTheory.Sites.Topos.MorphismOfTopoi

/-!
# SGA 4, Exposé IV, 5.2, 5.5.2 and 5.10: morphisms between induced topoi

* 5.2: the localization morphism `j_X : E/X → E` (`localizationMorphism`).
* 5.5.2: the morphism `E/X → E/Y` of an arrow `X → Y` (`overMorphism`).
* 5.10: the morphism `f_{/X} : E'/f^*X → E/X` of a morphism of topoi `f : E' → E`
  (`inducedMorphism`), and the square 5.10.1, which commutes up to isomorphism on the inverse images
  (`inducedMorphismSquare`).

In all three cases the inverse image functor is the one of SGA. The direct image functor is some right
adjoint of it.
-/

universe w u u'

open CategoryTheory Limits

namespace SGA.SGA4.ExposeIV

section Post

variable {E : Type u} [Category.{w} E] {E' : Type u'} [Category.{w} E']

/-- A left exact functor induces a left exact functor between slices. -/
theorem preservesFiniteLimits_post [HasFiniteLimits E] [HasPullbacks E'] (F : E ⥤ E')
    [PreservesFiniteLimits F] (X : E) : PreservesFiniteLimits (Over.post (X := X) F) := by
  have h₁ : PreservesLimitsOfShape WalkingCospan (Over.post (X := X) F) := by
    have : PreservesLimitsOfShape WalkingCospan (Over.post (X := X) F ⋙ Over.forget (F.obj X)) :=
      inferInstanceAs (PreservesLimitsOfShape WalkingCospan (Over.forget X ⋙ F))
    exact preservesLimitsOfShape_of_reflects_of_preserves _ (Over.forget (F.obj X))
  have h₂ : PreservesLimitsOfShape (Discrete PEmpty.{1}) (Over.post (X := X) F) := by
    have hT : IsTerminal ((Over.post (X := X) F).obj (Over.mk (𝟙 X))) :=
      Over.mkIdTerminal.ofIso (Over.isoMk (Iso.refl _) (by
        change 𝟙 _ ≫ F.map (𝟙 X) = 𝟙 _
        rw [F.map_id, Category.id_comp]))
    have := preservesTerminal_of_iso (Over.post (X := X) F)
      ((Over.post (X := X) F).mapIso (terminalIsTerminal.uniqueUpToIso Over.mkIdTerminal) ≪≫
        hT.uniqueUpToIso terminalIsTerminal)
    exact preservesLimitsOfShape_pempty_of_preservesTerminal _
  exact preservesFiniteLimits_of_preservesTerminal_and_pullbacks _

end Post

variable {E : Type u} [Category.{w} E] [IsTopos E] {E' : Type u'} [Category.{w} E'] [IsTopos E']

/-- IV.5.5.2: the morphism of topoi `E/X → E/Y` of an arrow `f : X → Y`. Its inverse image is the base
change along `f`. -/
noncomputable def overMorphism {X Y : E} (f : X ⟶ Y) : MorphismOfTopoi (Over X) (Over Y) :=
  have : (Over.pullback f).IsLeftAdjoint := isLeftAdjoint_pullback f
  { pushforward := (Over.pullback f).rightAdjoint
    inverseImage := Over.pullback f
    adj := Adjunction.ofIsLeftAdjoint _
    preservesFiniteLimits := inferInstance }

@[simp]
theorem overMorphism_inverseImage {X Y : E} (f : X ⟶ Y) :
    (overMorphism f).inverseImage = Over.pullback f := rfl

/-- IV.5.2: the functor `Y ↦ Y × X` from `E` to `E/X` has a right adjoint. -/
theorem isLeftAdjoint_star (X : E) : (Over.star X).IsLeftAdjoint := by
  have h₁ : (Over.pullback (terminal.from X)).IsLeftAdjoint := isLeftAdjoint_pullback _
  have e := Over.equivalenceOfIsTerminal (terminalIsTerminal (C := E))
  have h₂ : (Over.equivalenceOfIsTerminal (terminalIsTerminal (C := E))).inverse.IsLeftAdjoint :=
    inferInstance
  have h₃ : ((Over.equivalenceOfIsTerminal (terminalIsTerminal (C := E))).inverse ⋙
      Over.pullback (terminal.from X)).IsLeftAdjoint := Functor.isLeftAdjoint_comp _ _
  have a : Over.forget X ⊣ (Over.equivalenceOfIsTerminal (terminalIsTerminal (C := E))).inverse ⋙
      Over.pullback (terminal.from X) :=
    ((Over.mapPullbackAdj (terminal.from X)).comp
      (Over.equivalenceOfIsTerminal (terminalIsTerminal (C := E))).toAdjunction).ofNatIsoLeft
        (Over.forgetMapTerminal X terminalIsTerminal).symm
  exact Functor.isLeftAdjoint_of_iso (a.rightAdjointUniq (Over.forgetAdjStar X))

omit [IsTopos E] in
theorem star_hom [HasBinaryProducts E] (X Y : E) :
    ((Over.star X).obj Y).hom = (prod.fst : X ⨯ Y ⟶ X) :=
  (Over.star_obj_hom X Y).trans (prod.lift_fst _ _)

/-- IV.5.2: the localization morphism `j_X : E/X → E`. Its inverse image is `Y ↦ Y × X`. -/
noncomputable def localizationMorphism (X : E) : MorphismOfTopoi (Over X) E :=
  have : (Over.star X).IsLeftAdjoint := isLeftAdjoint_star X
  { pushforward := (Over.star X).rightAdjoint
    inverseImage := Over.star X
    adj := Adjunction.ofIsLeftAdjoint _
    preservesFiniteLimits :=
      have : PreservesLimits (Over.star X) := (Over.forgetAdjStar X).rightAdjoint_preservesLimits
      inferInstance }

@[simp]
theorem localizationMorphism_inverseImage (X : E) :
    (localizationMorphism X).inverseImage = Over.star X := rfl

/-- IV.5.2: the functor `Over.forget X` is left adjoint to the inverse image of `j_X`. -/
noncomputable def localizationAdjunction (X : E) :
    Over.forget X ⊣ (localizationMorphism X).inverseImage := Over.forgetAdjStar X

/-- IV.5.6: the morphism `j_X` is the composite of `E/X → E/Y` and `j_Y`, on the inverse images. -/
noncomputable def localizationMorphismComp {X Y : E} (f : X ⟶ Y) :
    (localizationMorphism Y).inverseImage ⋙ (overMorphism f).inverseImage ≅
      (localizationMorphism X).inverseImage :=
  Over.starPullbackIsoStar f

/-- IV.5.10.3: the morphism `f_{/X} : E'/f^*X → E/X` induced by a morphism of topoi `f : E' → E`. Its
inverse image sends `Y → X` to `f^*Y → f^*X`. -/
noncomputable def inducedMorphism (f : MorphismOfTopoi E' E) (X : E) :
    MorphismOfTopoi (Over (f.inverseImage.obj X)) (Over X) :=
  have := f.preservesFiniteLimits
  { pushforward := Over.post f.pushforward ⋙ Over.pullback (f.adj.unit.app X)
    inverseImage := Over.post f.inverseImage
    adj := Over.postAdjunctionLeft f.adj
    preservesFiniteLimits := preservesFiniteLimits_post f.inverseImage X }

@[simp]
theorem inducedMorphism_inverseImage (f : MorphismOfTopoi E' E) (X : E) :
    (inducedMorphism f X).inverseImage = Over.post f.inverseImage := rfl

/-- IV.5.10.1: the square of `f`, `f_{/X}`, `j_X` and `j_{f^*X}` commutes, on the inverse images. -/
noncomputable def inducedMorphismSquare (f : MorphismOfTopoi E' E) (X : E) :
    (localizationMorphism X).inverseImage ⋙ (inducedMorphism f X).inverseImage ≅
      f.inverseImage ⋙ (localizationMorphism (f.inverseImage.obj X)).inverseImage :=
  have := f.preservesFiniteLimits
  NatIso.ofComponents
    (fun Y => Over.isoMk (PreservesLimitPair.iso f.inverseImage X Y) (by
      have h₁ : prodComparison f.inverseImage X Y ≫ prod.fst = f.inverseImage.map prod.fst :=
        prodComparison_fst _ _ _
      exact (congrArg (prodComparison f.inverseImage X Y ≫ ·)
        (star_hom (f.inverseImage.obj X) (f.inverseImage.obj Y))).trans
          (h₁.trans (congrArg f.inverseImage.map (star_hom X Y)).symm)))
    (fun {Y Z} t => by
      refine Over.OverMorphism.ext ?_
      have h₁ := prodComparison_natural f.inverseImage (𝟙 X) t
      rw [CategoryTheory.Functor.map_id] at h₁
      exact (congrArg (f.inverseImage.map · ≫ prodComparison f.inverseImage X Z)
        (Over.star_map_left X t)).trans (h₁.trans (congrArg (prodComparison f.inverseImage X Y ≫ ·)
          (Over.star_map_left (f.inverseImage.obj X) (f.inverseImage.map t))).symm))

/-- The morphism `f_v : E'/Y' → E/Y` of an arrow `v : Y' → f^*Y` (VI.3.5 (ii)): the composite of
`E'/Y' → E'/f^*Y` and `f_{/Y}`. -/
noncomputable def inducedMorphismOfHom (f : MorphismOfTopoi E' E) {Y : E} {Y' : E'}
    (v : Y' ⟶ f.inverseImage.obj Y) : MorphismOfTopoi (Over Y') (Over Y) where
  pushforward := (overMorphism v).pushforward ⋙ (inducedMorphism f Y).pushforward
  inverseImage := (inducedMorphism f Y).inverseImage ⋙ (overMorphism v).inverseImage
  adj := (inducedMorphism f Y).adj.comp (overMorphism v).adj
  preservesFiniteLimits :=
    have := (inducedMorphism f Y).preservesFiniteLimits
    have := (overMorphism v).preservesFiniteLimits
    comp_preservesFiniteLimits _ _

@[simp]
theorem inducedMorphismOfHom_inverseImage (f : MorphismOfTopoi E' E) {Y : E} {Y' : E'}
    (v : Y' ⟶ f.inverseImage.obj Y) : (inducedMorphismOfHom f v).inverseImage =
      Over.post f.inverseImage ⋙ Over.pullback v := rfl

end SGA.SGA4.ExposeIV
