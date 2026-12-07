/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.ModulesBaseChangeCohomology

/-!
# Comparison maps along a square of closed embeddings, from the subspace to the space

`AlgebraicGeometry.LocallyRingedSpace.Modules.bijective_pullbackCohomologyMap_of_square` says: for a
square of closed embeddings `i : X ⟶ P`, `i' : X' ⟶ P'` and an `𝒪_X`-module `F`, if
`Hⁿ(P, i_* F) → Hⁿ(P', (i_* F)')` is bijective, so is `Hⁿ(X, F) → Hⁿ(X', F')`. Here is the converse
(`bijective_pullbackCohomologyMap_pushforward_of_square`). The proof is the same: the two maps agree
up to the isomorphisms `Hⁿ(P, i_* F) ≅ Hⁿ(X, F)` and `Hⁿ(P', i'_* F') ≅ Hⁿ(X', F')`.
-/

universe u

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian Topology

namespace TopCat.Sheaf

variable {X P X' P' : TopCat.{u}} {i : X ⟶ P} {φX : X' ⟶ X} {φP : P' ⟶ P} {i' : X' ⟶ P'}

/-- The converse of `TopCat.Sheaf.bijective_globalCohomologyPullbackMap_of_square`. -/
theorem bijective_globalCohomologyPullbackMap_pushforward_of_square (w : i' ≫ φP = φX ≫ i)
    (hi : IsClosedEmbedding i) (hi' : IsClosedEmbedding i')
    {F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    {N : CategoryTheory.Sheaf (Opens.grothendieckTopology X') AddCommGrpCat.{u}}
    (a : (abPullback φX).obj F ⟶ N)
    {G' : CategoryTheory.Sheaf (Opens.grothendieckTopology P') AddCommGrpCat.{u}}
    (b : (abPullback φP).obj ((abPushforward i).obj F) ⟶ G')
    (θ : G' ⟶ (abPushforward i').obj N) [IsIso θ]
    (c : (abPushforward i).obj ((abPushforward φX).obj N) ⟶
      (abPushforward φP).obj ((abPushforward i').obj N))
    (hc : c = (abPushforwardEqIso w.symm).hom.app N)
    (hθ : (abAdjunction φP).homEquiv _ _ b ≫ (abPushforward φP).map θ =
      (abPushforward i).map ((abAdjunction φX).homEquiv _ _ a) ≫ c)
    (n : ℕ) (h : Function.Bijective (globalCohomologyPullbackMap a n)) :
    Function.Bijective (globalCohomologyPullbackMap b n) := by
  subst hc
  let εF : (abPullback i).obj ((abPushforward i).obj F) ⟶ F := (abAdjunction i).counit.app F
  let εN : (abPullback i').obj ((abPushforward i').obj N) ⟶ N := (abAdjunction i').counit.app N
  -- the two composites `Hⁿ(P, i_* F) → Hⁿ(X', N)` agree
  have key : (abPullbackCompIso φX i (φX ≫ i) rfl).inv.app ((abPushforward i).obj F) ≫
        (abPullback φX).map εF ≫ a =
      (abPullbackCompIso i' φP (φX ≫ i) w).inv.app ((abPushforward i).obj F) ≫
        (abPullback i').map (b ≫ θ) ≫ εN := by
    apply ((abAdjunction (φX ≫ i)).homEquiv _ _).injective
    rw [homEquiv_abPullbackCompIso_inv, homEquiv_abPullbackCompIso_inv]
    have e1 : (abAdjunction i).homEquiv _ _ εF = 𝟙 _ := by
      rw [Adjunction.homEquiv_unit, Adjunction.right_triangle_components]
    have e2 : (abAdjunction i').homEquiv _ _ εN = 𝟙 _ := by
      rw [Adjunction.homEquiv_unit, Adjunction.right_triangle_components]
    rw [e1, e2, Adjunction.homEquiv_naturality_right, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.assoc, reassoc_of% hθ]
    have hc : ∀ {f g : X' ⟶ P} (e : f = g) {A} (m : A ⟶ (abPushforward g).obj N),
        (m ≫ (abPushforwardEqIso e.symm).hom.app N) ≫ 𝟙 _ ≫ (abPushforwardEqIso e).hom.app N =
          m := by
      intro f g e A m
      subst e
      simp
    exact (Category.comp_id _).trans
      (hc w ((abPushforward i).map ((abAdjunction φX).homEquiv _ _ a))).symm
  have hpath (x : ((abPushforward i).obj F).H n) :
      globalCohomologyPullbackMap a n (globalCohomologyPullbackMap εF n x) =
        globalCohomologyPullbackMap εN n
          (CategoryTheory.Sheaf.H.map θ n (globalCohomologyPullbackMap b n x)) := by
    rw [globalCohomologyPullbackMap_comp (φX ≫ i) rfl, key,
      ← globalCohomologyPullbackMap_comp (φX ≫ i) w, globalCohomologyPullbackMap_comp_right]
  have hcomp : ⇑(globalCohomologyPullbackMap a n) ∘ ⇑(globalCohomologyPullbackMap εF n) =
      ⇑(globalCohomologyPullbackMap εN n) ∘ ⇑(CategoryTheory.Sheaf.H.map θ n) ∘
        ⇑(globalCohomologyPullbackMap b n) :=
    funext hpath
  have hεF := bijective_globalCohomologyPullbackMap_counit hi n F
  have h₁ := h.comp hεF
  rw [hcomp] at h₁
  rw [← Function.Bijective.of_comp_iff' (bijective_H_map_of_isIso θ n),
    ← Function.Bijective.of_comp_iff' (bijective_globalCohomologyPullbackMap_counit hi' n N)]
  exact h₁

end TopCat.Sheaf

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

variable {X P X' P' : LocallyRingedSpace.{u}} {i : X ⟶ P} {φX : X' ⟶ X} {φP : P' ⟶ P}
  {i' : X' ⟶ P'}

/-- The converse of `bijective_pullbackCohomologyMap_of_square`: for a commutative square
`i' ≫ φP = φX ≫ i` with `i`, `i'` closed embeddings and an `𝒪_X`-module `F` whose base change
morphism `φP^* (i_* F) ⟶ i'_* (φX^* F)` is an isomorphism: if `Hⁿ(X, F) → Hⁿ(X', φX^* F)` is
bijective, then so is `Hⁿ(P, i_* F) → Hⁿ(P', φP^* i_* F)`. -/
theorem bijective_pullbackCohomologyMap_pushforward_of_square (w : i' ≫ φP = φX ≫ i)
    (hi : IsClosedEmbedding i.base) (hi' : IsClosedEmbedding i'.base) (F : X.Modules)
    [IsIso (baseChangeMap w F)] (n : ℕ)
    (h : Function.Bijective (pullbackCohomologyMap φX F n)) :
    Function.Bijective (pullbackCohomologyMap φP ((pushforward i).obj F) n) := by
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
  exact @TopCat.Sheaf.bijective_globalCohomologyPullbackMap_pushforward_of_square _ _ _ _ _ _ _ _ w' hi hi'
    _ _ (abPullbackToPullback φX F) _ (abPullbackToPullback φP ((pushforward i).obj F))
    ((toAbFunctor P').map (baseChangeMap w F)) this _
    (toAbFunctor_map_pushforwardCongr_hom_app w.symm _) hθ n h

end AlgebraicGeometry.LocallyRingedSpace.Modules
