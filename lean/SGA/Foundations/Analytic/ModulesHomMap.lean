/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.ModulesHomStalk

/-!
# Functoriality of the Hom sheaf of a locally ringed space

For morphisms `α : M' ⟶ M` and `β : N ⟶ N'` of `𝒪_X`-modules, composition gives a morphism
`ℋom(M, N) ⟶ ℋom(M', N')`, `φ ↦ β ∘ φ ∘ α` (`LocallyRingedSpace.Modules.sheafHomMap`), the
functoriality of the internal Hom (EGA 0_I 4.1.1; Stacks Project, Tag 01CM). Local homomorphisms
are composed on the left with `HomOn.postcomp` (on the right with `HomOn.precomp`).
-/

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory Opposite TopologicalSpace

noncomputable section

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

variable {X : LocallyRingedSpace.{u}} {M M' N N' : X.Modules}

namespace HomOn

/-- Postcomposition of a local morphism with a morphism of module sheaves. -/
def postcomp (g : N ⟶ N') {U : Opens X} (φ : HomOn M N U) : HomOn M N' U where
  app V hV := (g.val.app (op V)).hom.comp (φ.app V hV)
  naturality {V W} hWV hV m := by
    change g.val.app (op W) (φ.app W (hWV.trans hV) (M.presheaf.map (homOfLE hWV).op m)) =
      N'.presheaf.map (homOfLE hWV).op (g.val.app (op V) (φ.app V hV m))
    rw [φ.naturality]
    exact PresheafOfModules.naturality_apply g.val (homOfLE hWV).op _

@[simp] lemma postcomp_app (g : N ⟶ N') {U : Opens X} (φ : HomOn M N U)
    (V : Opens X) (hV : V ≤ U) (m : M.presheaf.obj (op V)) :
    (φ.postcomp g).app V hV m = g.val.app (op V) (φ.app V hV m) := rfl

end HomOn

/-- The morphism `ℋom(M, N) ⟶ ℋom(M', N')`, `φ ↦ β ∘ φ ∘ α`, induced by `α : M' ⟶ M` and
`β : N ⟶ N'`. -/
def sheafHomMap (α : M' ⟶ M) (β : N ⟶ N') : sheafHom M N ⟶ sheafHom M' N' where
  val := PresheafOfModules.homMk
    { app V := AddCommGrpCat.ofHom
        { toFun φ := (HomOn.precomp α (φ : HomOn M N V.unop)).postcomp β
          map_zero' := by
            refine HomOn.ext (funext fun W ↦ funext fun hW ↦ LinearMap.ext fun x ↦ ?_)
            change β.val.app (op W) 0 = 0
            rw [map_zero]
          map_add' φ ψ := by
            refine HomOn.ext (funext fun W ↦ funext fun hW ↦ LinearMap.ext fun x ↦ ?_)
            change β.val.app (op W) (_ + _) = β.val.app (op W) _ + β.val.app (op W) _
            rw [map_add]
            rfl }
      naturality V V' i := by
        refine AddCommGrpCat.ext fun φ ↦ ?_
        exact HomOn.ext (funext fun W ↦ funext fun hW ↦ LinearMap.ext fun x ↦ rfl) }
    fun V f φ ↦ by
      refine HomOn.ext (funext fun W ↦ funext fun hW ↦ LinearMap.ext fun x ↦ ?_)
      change β.val.app (op W) (X.presheaf.map (homOfLE hW).op f • _) =
        X.presheaf.map (homOfLE hW).op f • β.val.app (op W) _
      exact (β.val.app (op W)).hom.map_smul _ _

lemma sheafHomMap_app_app (α : M' ⟶ M) (β : N ⟶ N') {V : Opens X}
    (φ : (sheafHom M N).presheaf.obj (op V)) (W : Opens X) (hW : W ≤ V)
    (x : M'.presheaf.obj (op W)) :
    HomOn.app (M := M') (N := N') ((sheafHomMap α β).val.app (op V) φ) W hW x =
      β.val.app (op W) (HomOn.app (M := M) (N := N) φ W hW (α.val.app (op W) x)) :=
  rfl

end AlgebraicGeometry.LocallyRingedSpace.Modules
