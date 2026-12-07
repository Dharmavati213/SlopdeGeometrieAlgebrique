/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Limits.Constructions.Filtered
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-!
# Finite colimits and filtered colimits give all colimits

A functor that commutes with finite colimits and with small filtered colimits commutes with all
small colimits: a sum is the filtered colimit of its finite partial sums.
-/

universe w v u v' u'

namespace CategoryTheory

namespace Limits

open CoproductsFromFiniteFiltered

variable {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B] (G : A ⥤ B)

theorem preservesCoproduct_of_finite_and_filtered [HasFiniteCoproducts A]
    [HasFilteredColimitsOfSize.{w, w} A] [PreservesFiniteCoproducts G]
    [PreservesFilteredColimitsOfSize.{w, w} G] {α : Type w} (M : α → A) :
    PreservesColimit (Discrete.functor M) G := by
  have : HasCoproduct M := ⟨⟨liftToFinsetColimitCocone (Discrete.functor M)⟩⟩
  let c := finiteSubcoproductsCocone M
  have hc : IsColimit (G.mapCocone c) := isColimitOfPreserves G (isColimitFiniteSubproductsCocone M)
  let L := liftToFinsetObj (Discrete.functor M)
  let inj (S : Finset (Discrete α)) (x : S) : M x.1.as ⟶ L.obj S :=
    Sigma.ι (fun y : S ↦ M y.1.as) x
  have hS (S : Finset (Discrete α)) : IsColimit (Cofan.mk (G.obj (L.obj S))
      fun x ↦ G.map (inj S x)) :=
    (isColimitMapCoconeCofanMkEquiv G _ _) (isColimitOfPreserves G
      (coproductIsCoproduct fun y : S ↦ M y.1.as))
  let a (S : Finset (Discrete α)) : G.obj (L.obj S) ⟶ G.obj (∐ M) := G.map (c.ι.app S)
  have hinj (S : Finset (Discrete α)) (x : S) :
      G.map (inj S x) ≫ a S = G.map (Sigma.ι M x.1.as) :=
    (G.map_comp _ _).symm.trans (congrArg G.map (Sigma.ι_desc _ _))
  have hmap {S T : Finset (Discrete α)} (h : S ⟶ T) (x : S) :
      G.map (inj S x) ≫ (L ⋙ G).map h = G.map (inj T ⟨x.1, leOfHom h x.2⟩) :=
    (G.map_comp _ _).symm.trans (congrArg G.map (Sigma.ι_desc _ _))
  refine preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct M)
    ((isColimitMapCoconeCofanMkEquiv G M (Sigma.ι M)).symm ?_)
  let d (t : Cofan fun j ↦ G.obj (M j)) (S : Finset (Discrete α)) : G.obj (L.obj S) ⟶ t.pt :=
    Cofan.IsColimit.desc (hS S) fun x ↦ t.inj x.1.as
  have hd (t : Cofan fun j ↦ G.obj (M j)) (S : Finset (Discrete α)) (x : S) :
      G.map (inj S x) ≫ d t S = t.inj x.1.as := Cofan.IsColimit.fac (hS S) _ x
  let s (t : Cofan fun j ↦ G.obj (M j)) : Cocone (L ⋙ G) :=
    { pt := t.pt
      ι :=
        { app := fun S ↦ d t S
          naturality := fun S T h ↦ Cofan.IsColimit.hom_ext (hS S) _ _ fun x ↦ by
            change G.map (inj S x) ≫ (L ⋙ G).map h ≫ d t T = G.map (inj S x) ≫ d t S ≫ 𝟙 _
            rw [← Category.assoc, hmap, hd, Category.comp_id, hd] } }
  let b (t : Cofan fun j ↦ G.obj (M j)) : G.obj (∐ M) ⟶ t.pt := hc.desc (s t)
  have hfac (t : Cofan fun j ↦ G.obj (M j)) (S : Finset (Discrete α)) : a S ≫ b t = d t S :=
    hc.fac (s t) S
  have key (t : Cofan fun j ↦ G.obj (M j)) (S : Finset (Discrete α)) (x : S) :
      G.map (Sigma.ι M x.1.as) ≫ b t = t.inj x.1.as := by
    rw [← hinj S x, Category.assoc, hfac, hd]
  have huniq (t : Cofan fun j ↦ G.obj (M j)) (m : G.obj (∐ M) ⟶ t.pt)
      (hm : ∀ j, G.map (Sigma.ι M j) ≫ m = t.inj j) : m = b t := by
    refine hc.hom_ext fun S ↦ Cofan.IsColimit.hom_ext (hS S) _ _ fun x ↦ ?_
    change G.map (inj S x) ≫ a S ≫ m = G.map (inj S x) ≫ a S ≫ b t
    rw [← Category.assoc, hinj, hm, hfac, hd]
  exact Cofan.IsColimit.mk _ b
    (fun t j ↦ key t {⟨j⟩} ⟨⟨j⟩, Finset.mem_singleton_self _⟩) (fun t m hm ↦ huniq t m hm)

/-- A functor that commutes with finite colimits and with small filtered colimits commutes with all
small colimits. -/
theorem preservesColimitsOfSize_of_finite_and_filtered [HasFiniteColimits A]
    [HasFilteredColimitsOfSize.{w, w} A] [PreservesFiniteColimits G]
    [PreservesFilteredColimitsOfSize.{w, w} G] : PreservesColimitsOfSize.{w, w} G := by
  have : HasCoproducts.{w} A := hasCoproducts_of_finite_and_filtered
  have h (α : Type w) : PreservesColimitsOfShape (Discrete α) G :=
    have (M : α → A) := preservesCoproduct_of_finite_and_filtered G M
    preservesColimitsOfShape_of_discrete G
  exact preservesColimits_of_preservesCoequalizers_and_coproducts G

end Limits

end CategoryTheory
