/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeIV.PresheafMorphisms
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit

/-!
# SGA 4, Exposé IV, 4.6.2: points of a presheaf topos that do not come from objects

For `C` the punctual category, the fully faithful functor `Hom(C, C') ⥤ Homtop(Ĉ, Ĉ')` of 4.6.2.1 is
`C' ⥤ Points(Ĉ')` (4.6.2.2), and SGA says it is not necessarily an equivalence (7.3.3). Here
`C' = ℕᵒᵖ`: the point at infinity, with inverse image `F ↦ colim_n F(n)` (`pointAtInfinity`;
filtered colimits commute with finite limits in `Type`), is not the point of any object
(`not_essSurj_presheafMorphismFunctor_punctual`). So 4.6.2.1 is not an equivalence in general.
-/

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeIV

/-- The inverse image of the point at infinity of the presheaf topos on `ℕᵒᵖ`:
`F ↦ colim_n F(n)`, as a presheaf on the punctual category. -/
noncomputable def pointAtInfinity :
    MorphismOfTopoi ((Discrete PUnit.{1})ᵒᵖ ⥤ Type) ((ℕᵒᵖ)ᵒᵖ ⥤ Type) where
  pushforward := lim ⋙ Functor.const ℕ ⋙ (opOp ℕ).ran
  inverseImage := (Functor.whiskeringLeft _ _ Type).obj (opOp ℕ) ⋙ colim ⋙
    Functor.const (Discrete PUnit.{1})ᵒᵖ
  adj := ((opOp ℕ).ranAdjunction Type).comp (colimConstAdj.comp constLimAdj)
  preservesFiniteLimits := by
    have : PreservesLimitsOfSize.{0, 0} ((Functor.whiskeringLeft _ _ Type).obj (opOp ℕ)) :=
      inferInstance
    have : PreservesLimitsOfSize.{0, 0} (Functor.const (Discrete PUnit.{1})ᵒᵖ : Type ⥤ _) :=
      (colimConstAdj (J := (Discrete PUnit.{1})ᵒᵖ) (C := Type)).rightAdjoint_preservesLimits
    have : PreservesFiniteLimits (colim : (ℕ ⥤ Type) ⥤ Type) := inferInstance
    have : PreservesFiniteLimits (colim ⋙ Functor.const (Discrete PUnit.{1})ᵒᵖ :
      (ℕ ⥤ Type) ⥤ _) := comp_preservesFiniteLimits _ _
    exact comp_preservesFiniteLimits _ _


/-- **IV 4.6.2**: for `C = ℕᵒᵖ`, the functor `C ⥤ Points(Ĉ)` of 4.6.2.2 is not essentially surjective:
the point at infinity is not the point of an object `m`, since on the presheaf represented by
`m + 1` its inverse image is not empty, while that of the point of `m` is. -/
theorem not_essSurj_presheafMorphismFunctor_punctual :
    ¬ (presheafMorphismFunctor (C := Discrete PUnit.{1}) (C' := ℕᵒᵖ)).EssSurj := by
  intro hS
  let f := (presheafMorphismFunctor (C := Discrete PUnit.{1}) (C' := ℕᵒᵖ)).objPreimage
    pointAtInfinity
  let e : presheafMorphism f ≅ pointAtInfinity :=
    (presheafMorphismFunctor (C := Discrete PUnit.{1}) (C' := ℕᵒᵖ)).objObjPreimageIso pointAtInfinity
  let pt : (Discrete PUnit.{1})ᵒᵖ := op ⟨⟨⟩⟩
  let m : ℕ := unop (f.obj (unop pt))
  let G : (ℕᵒᵖ)ᵒᵖ ⥤ Type := yoneda.obj (op (m + 1))
  let i := (MorphismOfTopoi.inverseImageFunctor _ _).mapIso e.op
  let x : (pointAtInfinity.inverseImage.obj G).obj pt :=
    colimit.ι (opOp ℕ ⋙ G) (m + 1) (𝟙 (op (m + 1)))
  let y : f.obj (unop pt) ⟶ op (m + 1) := (i.hom.app G).app pt x
  have : m + 1 ≤ m := leOfHom y.unop
  omega

end SGA.SGA4.ExposeIV
