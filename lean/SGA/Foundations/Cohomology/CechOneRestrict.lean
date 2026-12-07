/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.CechOne

/-!
# The class of a Čech `1`-cocycle, restricted to a smaller open set

Let `U` be a family of open sets with union `W`, and `F` an abelian sheaf. `TopCat.Sheaf.cechOneToH'`
sends a Čech `1`-cocycle of `U` to its class in `H¹(W, F)`. If a family `V` refines `U` and has union
`W' ≤ W`, then the class of the restricted cocycle is the restriction of the class
(`TopCat.Sheaf.map_cechOneToH'`).
-/

universe w w' v u

open CategoryTheory Opposite TopologicalSpace Abelian TopCat.Presheaf

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}]

/-- Sections over `U'` from morphisms out of the free abelian sheaf `ℤ_U`, for `U' ⟶ U`. -/
lemma freeYonedaSheafHomAddEquiv_map (F : Sheaf J AddCommGrpCat.{v}) {U U' : C} (i : U' ⟶ U)
    (φ : (presheafToSheaf J _).obj (yoneda.obj U ⋙ AddCommGrpCat.free) ⟶ F) :
    freeYonedaSheafHomAddEquiv F U' ((presheafToSheaf J _).map
      (Functor.whiskerRight (yoneda.map i) AddCommGrpCat.free) ≫ φ) =
      F.obj.map i.op (freeYonedaSheafHomAddEquiv F U φ) := by
  simp only [freeYonedaSheafHomAddEquiv, AddEquiv.trans_apply, Adjunction.homAddEquiv_apply,
    Adjunction.homEquiv_naturality_left, freeYonedaHomAddEquiv_apply]
  generalize (sheafificationAdjunction J AddCommGrpCat.{v}).homEquiv _ _ φ = ψ
  have hψ : (yoneda.obj U ⋙ AddCommGrpCat.free).map i.op ≫ ψ.app (op U') =
      ψ.app (op U) ≫ F.obj.map i.op := ψ.naturality i.op
  have h2 := ConcreteCategory.congr_hom hψ (FreeAbelianGroup.of (𝟙 U))
  refine Eq.trans ?_ h2
  change ψ.app (op U') (FreeAbelianGroup.map _ (FreeAbelianGroup.of (𝟙 U'))) =
    ψ.app (op U') (FreeAbelianGroup.map _ (FreeAbelianGroup.of (𝟙 U)))
  rw [FreeAbelianGroup.map_of_apply, FreeAbelianGroup.map_of_apply]
  congr 2
  exact (Category.id_comp i).trans (Category.comp_id i).symm

variable [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]

/-- `H⁰(U, F) ≅ F(U)` commutes with restriction. -/
lemma H'.equiv₀_map (F : Sheaf J AddCommGrpCat.{v}) {U U' : C} (i : U' ⟶ U) (x : F.H' 0 U) :
    H'.equiv₀ F U' ((F.cohomologyPresheaf 0).map i.op x) = F.obj.map i.op (H'.equiv₀ F U x) := by
  let g := (presheafToSheaf J AddCommGrpCat.{v}).map
    (Functor.whiskerRight (yoneda.map i) AddCommGrpCat.free)
  let y : Ext ((presheafToSheaf J _).obj (yoneda.obj U ⋙ AddCommGrpCat.free)) F 0 := x
  have key : Ext.addEquiv₀ ((Ext.mk₀ g).comp y (zero_add 0)) = g ≫ Ext.addEquiv₀ y := by
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).surjective y
    rw [Ext.mk₀_comp_mk₀]
    exact (Ext.addEquiv₀.apply_symm_apply _).trans
      (congrArg (g ≫ ·) (Ext.addEquiv₀.apply_symm_apply f).symm)
  change freeYonedaSheafHomAddEquiv F U' (Ext.addEquiv₀ ((Ext.mk₀ g).comp y (zero_add 0))) = _
  rw [key]
  exact freeYonedaSheafHomAddEquiv_map F i _

end CategoryTheory.Sheaf

namespace TopCat.Sheaf

variable {X : TopCat.{u}}
  [HasExt.{w'} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]

/-- The connecting maps `Hᵖ(W, Q) → H^{p+1}(W, F)` commute with restriction. -/
lemma map_H'δ {S : ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X)
    AddCommGrpCat.{u})} (hS : S.ShortExact) {W W' : Opens X} (i : W' ⟶ W) (p : ℕ)
    (x : S.X₃.H' p W) :
    (S.X₁.cohomologyPresheaf (p + 1)).map i.op (H'δ hS W p x) =
      H'δ hS W' p ((S.X₃.cohomologyPresheaf p).map i.op x) := by
  let g := (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map
    (Functor.whiskerRight (yoneda.map i) AddCommGrpCat.free)
  let y : Ext ((presheafToSheaf _ _).obj (yoneda.obj W ⋙ AddCommGrpCat.free)) S.X₃ p := x
  exact (Ext.comp_assoc (Ext.mk₀ g) y hS.extClass (zero_add p) rfl (zero_add (p + 1))).symm

/-- The connecting map `Q(W) → H¹(W, F)` commutes with restriction. -/
lemma map_H'δSections {S : ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X)
    AddCommGrpCat.{u})} (hS : S.ShortExact) {W W' : Opens X} (i : W' ⟶ W)
    (q : S.X₃.obj.obj (op W)) :
    (S.X₁.cohomologyPresheaf 1).map i.op (H'δSections hS W q) =
      H'δSections hS W' (S.X₃.obj.map i.op q) := by
  rw [H'δSections_apply, H'δSections_apply]
  refine (map_H'δ hS i 0 _).trans (congrArg (H'δ hS W' 0) ?_)
  apply (CategoryTheory.Sheaf.H'.equiv₀ S.X₃ W').injective
  rw [CategoryTheory.Sheaf.H'.equiv₀_map, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

variable (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
  {ι : Type w} (U : ι → Opens X) {W : Opens X} (hW : ⨆ i, U i = W)

/-- The class of a Čech `1`-cocycle, restricted to a smaller open set `W'`, is the class of the
cocycle restricted to a covering `V` of `W'` with `V k ≤ U (τ k)`. -/
theorem map_cechOneToH' {κ : Type*} {V : κ → Opens X} (τ : κ → ι) (hτ : ∀ k, V k ≤ U (τ k))
    {W' : Opens X} (hV : ⨆ k, V k = W') (h : W' ≤ W) (c : cechCocycles U F.obj 1) :
    (F.cohomologyPresheaf 1).map (homOfLE h).op (cechOneToH' F U hW c) =
      cechOneToH' F V hV (cechCocyclesRefine F.obj τ hτ 1 c) := by
  let hS := injSeq_shortExact F
  obtain ⟨b, q, hq⟩ := exists_isCechOneLift (S := injSeq F) U hW c.1 c.2
  have hq' : IsCechOneLift (S := injSeq F) V hV (cechRefine F.obj τ hτ 1 c.1)
      (cechRefine (injSeq F).X₂.obj τ hτ 0 b) ((injSeq F).X₃.obj.map (homOfLE h).op q) := by
    refine ⟨?_, ?_⟩
    · rw [cechD_cechRefine, hq.cechD_eq, cechRefine_cechCochainMap]
    · rw [cechRefine_cechCochainMap, hq.cechCochainMap_eq, map_map_apply,
        cechRefine_cechAugmentation _ _ _ _ (hV.le.trans h)]
  refine (congrArg _ (cechOneToH'Of_eq hS hq)).trans ((map_H'δSections hS (homOfLE h) q).trans ?_)
  exact (cechOneToH'Of_eq hS (c := cechCocyclesRefine F.obj τ hτ 1 c) hq').symm

end TopCat.Sheaf
