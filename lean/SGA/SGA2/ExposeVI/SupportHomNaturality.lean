/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVI.LocallyClosedTensorSupportHom
import SGA.SGA2.ExposeVI.ModuleLocallyClosedSupportedHom

/-!
# SGA 2, VI.1.4: the isomorphisms (1.4.1) and (1.4.3) are natural in `F` and `G`

SGA says that the isomorphisms (1.4.1)–(1.4.3) are functorial in `F` and `G`. For (1.4.2) this is
`locallyClosedTensorSupportHomEquiv_naturality` and `locallyClosedTensorSupportHomEquiv_precomp`.
Here:

* `moduleLocallyClosedSupportedHomStructureEquiv_naturality`,
  `moduleLocallyClosedSupportedHomStructureEquiv_precomp`: (1.4.1),
  `Γ_Z(ℋom(F, G)) ≅ Hom(𝒪_{X,Z}, ℋom(F, G))`, is natural in `G` and in `F`;
* `moduleLocallyClosedSupportedHomEquiv_precomp`: (1.4.3), `Γ_Z(ℋom(F, G)) ≅ Hom(F, Γ_Z(G))`, is
  natural in `F` (it is natural in `G` because it is a component of an isomorphism of functors in `G`,
  `moduleLocallyClosedHomGammaFactorIso`).

`Z` is any locally closed subset of the space `X`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace TopCat

namespace SGA.SGA2.ExposeVI

set_option backward.isDefEq.respectTransparency false

variable {X : TopCat.{u}}

section Structure

variable (S : Sheaf CommRingCat.{u} X)

/-- VI.1.4.1 is natural in `G`: a map `a : G ⟶ H` acts on `Γ_Z(ℋom(F, -))` and on
`Hom(𝒪_{X,Z}, ℋom(F, -))` compatibly. -/
theorem moduleLocallyClosedSupportedHomStructureEquiv_naturality
    (F : SheafOfModules.{u} (commRingSheafToRing (Opens.grothendieckTopology X) S))
    {G H : SheafOfModules.{u} (commRingSheafToRing (Opens.grothendieckTopology X) S)}
    (a : G ⟶ H) (W : ExposeI.LocallyClosedIn X)
    (x : W.gamma (moduleSheafHomAb (Opens.grothendieckTopology X) F G)) :
    moduleLocallyClosedSupportedHomStructureEquiv S F H W
        ((ExposeI.gammaLocallyClosedFunctor W).map
          ((moduleSheafHomAbFunctor (Opens.grothendieckTopology X) F).map a) x) =
      moduleLocallyClosedSupportedHomStructureEquiv S F G W x ≫
        moduleSheafHomMap (Opens.grothendieckTopology X) F a := by
  have h := moduleLocallyClosedSupportHomEquiv_naturality
    (commRingSheafToRing (Opens.grothendieckTopology X) S) W
    (moduleSheafHomMap (Opens.grothendieckTopology X) F a)
    ((moduleLocallyClosedSupportHomEquiv (commRingSheafToRing (Opens.grothendieckTopology X) S) W
      (moduleSheafHom (Opens.grothendieckTopology X) F G)).symm x)
  rw [AddEquiv.apply_symm_apply] at h
  exact ((moduleLocallyClosedSupportHomEquiv _ W _).symm_apply_eq).mpr h.symm

/-- VI.1.4.1 is natural in `F`: a map `a : E ⟶ F` acts on `Γ_Z(ℋom(-, G))` and on
`Hom(𝒪_{X,Z}, ℋom(-, G))` compatibly. -/
theorem moduleLocallyClosedSupportedHomStructureEquiv_precomp
    {E F : SheafOfModules.{u} (commRingSheafToRing (Opens.grothendieckTopology X) S)} (a : E ⟶ F)
    (G : SheafOfModules.{u} (commRingSheafToRing (Opens.grothendieckTopology X) S))
    (W : ExposeI.LocallyClosedIn X)
    (x : W.gamma (moduleSheafHomAb (Opens.grothendieckTopology X) F G)) :
    moduleLocallyClosedSupportedHomStructureEquiv S E G W
        ((ExposeI.gammaLocallyClosedFunctor W).map
          (moduleSheafHomAbPrecomp (Opens.grothendieckTopology X) a G) x) =
      moduleLocallyClosedSupportedHomStructureEquiv S F G W x ≫
        moduleSheafHomPrecomp (Opens.grothendieckTopology X) a G := by
  have h := moduleLocallyClosedSupportHomEquiv_naturality
    (commRingSheafToRing (Opens.grothendieckTopology X) S) W
    (moduleSheafHomPrecomp (Opens.grothendieckTopology X) a G)
    ((moduleLocallyClosedSupportHomEquiv (commRingSheafToRing (Opens.grothendieckTopology X) S) W
      (moduleSheafHom (Opens.grothendieckTopology X) F G)).symm x)
  rw [AddEquiv.apply_symm_apply] at h
  exact ((moduleLocallyClosedSupportHomEquiv _ W _).symm_apply_eq).mpr h.symm

end Structure

section Gamma

variable (R : Sheaf RingCat.{u} X)

/-- The equivalence of VI.1.4.3 written as its four steps: from `Γ_Z` on the witness to `Γ_Z` on the
ambient open set, to local maps into `Γ_Z(G)`, to maps over the open set, to maps on `X` by the
restriction / direct image adjunction. -/
theorem moduleLocallyClosedSupportedHomEquiv_apply (F G : SheafOfModules.{u} R)
    (W : ExposeI.LocallyClosedIn X)
    (x : W.gamma (moduleSheafHomAb (Opens.grothendieckTopology X) F G)) :
    moduleLocallyClosedSupportedHomEquiv R F G W x =
      (moduleOpenRestrictionDirectImageAdjunction R W.V).homEquiv F _
          (moduleLocalHomSheafOverAddEquiv R F (moduleGammaZSheaf R W.closedHull G) W.V
            (moduleSupportedLocalHomEquiv R F G W.closedHull W.V
              (ExposeI.locallyClosedGammaAmbientEquiv W W.closedHull
                W.closedSupportOnOpen_closedHull _ x))) ≫
        (moduleGammaLocallyClosedFunctorCompositeIso R W).inv.app G :=
  rfl

/-- The middle steps of VI.1.4.3 turn precomposition of local maps into precomposition of
maps over the open set. -/
theorem moduleLocalHomSheafOverAddEquiv_precomp {E F : SheafOfModules.{u} R} (a : E ⟶ F)
    (G : SheafOfModules.{u} R) (Z : Closeds X) (U : Opens X)
    (y : ExposeI.gammaZSections (moduleSheafHomAb (Opens.grothendieckTopology X) F G) Z U) :
    moduleLocalHomSheafOverAddEquiv R E (moduleGammaZSheaf R Z G) U
        (moduleSupportedLocalHomEquiv R E G Z U
          (ExposeI.gammaZSectionsMap (moduleSheafHomAbPrecomp (Opens.grothendieckTopology X) a G)
            Z U y)) =
      (moduleOpenRestriction R U).map a ≫
        moduleLocalHomSheafOverAddEquiv R F (moduleGammaZSheaf R Z G) U
          (moduleSupportedLocalHomEquiv R F G Z U y) := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  ext z
  rfl

/-- VI.1.4.3 is natural in `F`: a map `a : E ⟶ F` acts on `Γ_Z(ℋom(-, G))` and on `Hom(-, Γ_Z(G))`
compatibly. -/
theorem moduleLocallyClosedSupportedHomEquiv_precomp {E F : SheafOfModules.{u} R} (a : E ⟶ F)
    (G : SheafOfModules.{u} R) (W : ExposeI.LocallyClosedIn X)
    (x : W.gamma (moduleSheafHomAb (Opens.grothendieckTopology X) F G)) :
    moduleLocallyClosedSupportedHomEquiv R E G W
        ((ExposeI.gammaLocallyClosedFunctor W).map
          (moduleSheafHomAbPrecomp (Opens.grothendieckTopology X) a G) x) =
      a ≫ moduleLocallyClosedSupportedHomEquiv R F G W x := by
  rw [moduleLocallyClosedSupportedHomEquiv_apply, moduleLocallyClosedSupportedHomEquiv_apply,
    ExposeI.locallyClosedGammaAmbientEquiv_naturality, moduleLocalHomSheafOverAddEquiv_precomp,
    Adjunction.homEquiv_naturality_left, Category.assoc]

end Gamma

end SGA.SGA2.ExposeVI
