/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.ModulesBaseChange
import SGA.Foundations.Cohomology.ClosedEmbeddingCohomology

/-!
# Comparison maps along a square of closed embeddings

Let
```
X' --i'--> P'
|φX        |φP
v          v
X  --i-->  P
```
be a commutative square of locally ringed spaces (`w : i' ≫ φP = φX ≫ i`) with `i`, `i'` closed
embeddings, and `F` an `𝒪_X`-module such that the base change morphism
`φP^* (i_* F) ⟶ i'_* (φX^* F)` (`LocallyRingedSpace.Modules.baseChangeMap`) is an isomorphism.
Then if the canonical map `Hⁿ(P, i_* F) → Hⁿ(P', φP^* i_* F)` is bijective, so is
`Hⁿ(X, F) → Hⁿ(X', φX^* F)`
(`LocallyRingedSpace.Modules.bijective_pullbackCohomologyMap_of_square`).

This reduces GAGA (SGA 1 XII.4.3) for a closed subscheme `X` of `ℙⁿ` to `ℙⁿ` (Serre, *GAGA*,
no. 13): `φ` are the canonical morphisms `X^an → X`, `(ℙⁿ)^an → ℙⁿ`, `i' = i^an`, and the base
change morphism is `(i_* F)^an ≅ i^an_* F^an`. The cohomological input is
`TopCat.Sheaf.bijective_globalCohomologyPullbackMap_of_square`.
-/

universe u

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Topology

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

variable {X Y : LocallyRingedSpace.{u}}

/-- On underlying abelian sheaves, `pushforwardCongr` is the transport of direct images along the
equality of the underlying continuous maps. -/
lemma toAbFunctor_map_pushforwardCongr_hom_app {f g : X ⟶ Y} (e : f = g) (M : X.Modules) :
    (toAbFunctor Y).map ((pushforwardCongr e).hom.app M) =
      (TopCat.Sheaf.abPushforwardEqIso (congrArg (fun k ↦ k.base) e)).hom.app M.toAbSheaf := by
  subst e
  rfl

variable {X P X' P' : LocallyRingedSpace.{u}} {i : X ⟶ P} {φX : X' ⟶ X} {φP : P' ⟶ P}
  {i' : X' ⟶ P'}

/-- **Comparison maps along a square of closed embeddings.** For a commutative square
`i' ≫ φP = φX ≫ i` of locally ringed spaces with `i`, `i'` closed embeddings and an `𝒪_X`-module
`F` whose base change morphism `φP^* (i_* F) ⟶ i'_* (φX^* F)` is an isomorphism: if
`Hⁿ(P, i_* F) → Hⁿ(P', φP^* i_* F)` is bijective, then so is `Hⁿ(X, F) → Hⁿ(X', φX^* F)`. -/
theorem bijective_pullbackCohomologyMap_of_square (w : i' ≫ φP = φX ≫ i)
    (hi : IsClosedEmbedding i.base) (hi' : IsClosedEmbedding i'.base) (F : X.Modules)
    [IsIso (baseChangeMap w F)] (n : ℕ)
    (h : Function.Bijective (pullbackCohomologyMap φP ((pushforward i).obj F) n)) :
    Function.Bijective (pullbackCohomologyMap φX F n) := by
  have w' : i'.base ≫ φP.base = φX.base ≫ i.base := congrArg (fun k ↦ k.base) w
  have hθ : (TopCat.Sheaf.abAdjunction φP.base).homEquiv _ _
        (abPullbackToPullback φP ((pushforward i).obj F)) ≫
        (TopCat.Sheaf.abPushforward φP.base).map ((toAbFunctor P').map (baseChangeMap w F)) =
      (TopCat.Sheaf.abPushforward i.base).map ((TopCat.Sheaf.abAdjunction φX.base).homEquiv _ _
        (abPullbackToPullback φX F)) ≫
        (toAbFunctor P).map ((pushforwardCongr w.symm).hom.app ((pullback φX).obj F)) := by
    have e1 : (TopCat.Sheaf.abAdjunction φP.base).homEquiv _ _
        (abPullbackToPullback φP ((pushforward i).obj F)) = (toAbFunctor P).map
          ((pullbackPushforwardAdjunction φP).unit.app ((pushforward i).obj F)) :=
      ((abAdjunction φP).homEquiv _ _).apply_symm_apply _
    have e2 : (TopCat.Sheaf.abAdjunction φX.base).homEquiv _ _ (abPullbackToPullback φX F) =
        (toAbFunctor X).map ((pullbackPushforwardAdjunction φX).unit.app F) :=
      ((abAdjunction φX).homEquiv _ _).apply_symm_apply _
    rw [e1, e2]
    have e := congrArg (toAbFunctor P).map (unit_comp_pushforward_map_baseChangeMap w F)
    rw [Functor.map_comp] at e
    refine e.trans ?_
    unfold baseChangeAdjoint
    exact (toAbFunctor P).map_comp
      ((pushforward i).map ((pullbackPushforwardAdjunction φX).unit.app F))
      ((pushforwardCongr w.symm).hom.app ((pullback φX).obj F))
  have : IsIso ((toAbFunctor P').map (baseChangeMap w F)) :=
    ((toAbFunctor P').mapIso (asIso (baseChangeMap w F))).isIso_hom
  exact @TopCat.Sheaf.bijective_globalCohomologyPullbackMap_of_square _ _ _ _ _ _ _ _ w' hi hi'
    _ _ (abPullbackToPullback φX F) _ (abPullbackToPullback φP ((pushforward i).obj F))
    ((toAbFunctor P').map (baseChangeMap w F)) this _
    (toAbFunctor_map_pushforwardCongr_hom_app w.symm _) hθ n h

end AlgebraicGeometry.LocallyRingedSpace.Modules
