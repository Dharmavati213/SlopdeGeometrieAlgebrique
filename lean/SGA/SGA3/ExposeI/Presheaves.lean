/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Comma.Presheaf.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Presheaf
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Sites.SheafHom

/-!
# SGA 3, Exposé I, §1: presheaves on a category

SGA writes `Ĉ` for the category of presheaves of sets on `C`. We use `Cᵒᵖ ⥤ Type v`, with
`[Category.{v} C]`. Everything here is mathlib's, recorded under SGA's numbers, except 1.7.1 (a).

* 1.1.1 (Yoneda), 1.2 (monomorphisms), 1.4.1 (`Ĉ/h_S ≃ (C/S)^`), 1.5 (compatibility with `C/S`),
  1.7.0 (a presheaf is a colimit of representable presheaves), 1.7 (the presheaf `Hom(F, G)`).
* 1.7.1 (a) is proved here without size conditions, with a morphism `E ⟶ Hom(F, G)` spelled out as
  a natural family of maps. (For `C = Sch/S`, `Hom(F, G)` takes values in a larger universe than
  `F` and `G`, so that such a family is not literally a morphism of presheaves.)

1.6.1, 1.7.1 (b), 1.7.2 are in `SliceFunctors`, 1.7.3 in `AutomorphismFunctors`, 1.8 (in part) in
`ConstantObjects`.
-/

universe w v u

open CategoryTheory Opposite Limits

namespace SGA.SGA3.ExposeI

variable {C : Type u} [Category.{v} C]

/-- I.1.1.1: the Yoneda bijection `Hom(h_X, F) = F(X)`. -/
alias yonedaBijection := CategoryTheory.yonedaEquiv

/-- I.1.1: the functor `X ↦ h_X` is fully faithful. -/
alias yonedaFullyFaithful := CategoryTheory.Yoneda.fullyFaithful

/-- I.1.2: a morphism of presheaves of sets is a monomorphism iff it is injective on sections. -/
theorem mono_iff_injective {F G : Cᵒᵖ ⥤ Type w} (φ : F ⟶ G) :
    Mono φ ↔ ∀ U, Function.Injective (φ.app U) := by
  rw [NatTrans.mono_iff_mono_app]
  exact forall_congr' fun _ ↦ CategoryTheory.mono_iff_injective _

/-- I.1.4.1: the equivalence `Ĉ/F ≃ (C/F)^`, for any presheaf `F` (SGA takes `F = h_S`; `C/F` is
`CostructuredArrow yoneda F`, which for `F = h_S` is `C/S`). -/
alias overEquivPresheaf := CategoryTheory.overEquivPresheafCostructuredArrow

/-- I.1.5: the equivalence of 1.4.1 is compatible with the Yoneda embedding of `C/F`. -/
alias overEquivPresheafYoneda :=
  CategoryTheory.CostructuredArrow.toOverCompOverEquivPresheafCostructuredArrow

/-- I.1.7.0: a presheaf of sets is the colimit of the representable presheaves over it. -/
alias isColimitOfRepresentables := CategoryTheory.Presheaf.isColimitTautologicalCocone

/-- I.1.7: the presheaf `Hom(F, G)`, with `Hom(F, G)(S) = Hom(F_S, G_S)`. -/
alias homPresheaf := CategoryTheory.presheafHom

/-- I.1.7: the global sections of `Hom(F, G)` are the morphisms `F ⟶ G`. -/
alias homPresheafSections := CategoryTheory.presheafHomSectionsEquiv

/-- A natural family of maps `E(S) → Hom(F_S, G_S)`, i.e. a morphism `E ⟶ Hom(F, G)`. -/
structure HomToHomPresheaf (E F G : Cᵒᵖ ⥤ Type w) where
  /-- The map `E(S) → Hom(F_S, G_S)`. -/
  app (S : Cᵒᵖ) : E.obj S → (presheafHom F G).obj S
  naturality {S S' : Cᵒᵖ} (f : S ⟶ S') (e : E.obj S) :
    app S' (E.map f e) = (presheafHom F G).map f (app S e)

/-- A morphism `φ : E × F ⟶ G` of presheaves, as a family of maps. -/
structure BiHom (E F G : Cᵒᵖ ⥤ Type w) where
  /-- The map `E(S) × F(S) → G(S)`. -/
  app (S : Cᵒᵖ) : E.obj S → F.obj S → G.obj S
  naturality {S S' : Cᵒᵖ} (f : S ⟶ S') (e : E.obj S) (x : F.obj S) :
    app S' (E.map f e) (F.map f x) = G.map f (app S e x)

variable {E F G : Cᵒᵖ ⥤ Type w}

/-- I.1.7.1 (a): `θ_φ`, for `φ : E × F ⟶ G`: the element `θ_φ(e)` is the family of maps
`x ↦ φ(e, x)`. -/
def BiHom.curry (φ : BiHom E F G) : HomToHomPresheaf E F G where
  app S e :=
    { app := fun T ↦ ↾fun x ↦ φ.app (op T.unop.left) (E.map T.unop.hom.op e) x
      naturality := fun T T' h ↦ by
        ext x
        have hE : E.map T'.unop.hom.op e = E.map h.unop.left.op (E.map T.unop.hom.op e) := by
          rw [← Functor.map_comp_apply, ← op_comp, Over.w]
        change φ.app _ (E.map T'.unop.hom.op e) (F.map h.unop.left.op x) =
          G.map h.unop.left.op (φ.app _ (E.map T.unop.hom.op e) x)
        rw [hE, φ.naturality] }
  naturality {S S'} f e := by
    refine NatTrans.ext (funext fun T ↦ ?_)
    ext x
    change φ.app _ (E.map T.unop.hom.op (E.map f e)) x =
      φ.app _ (E.map (T.unop.hom ≫ f.unop).op e) x
    rw [op_comp, Functor.map_comp_apply]
    rfl

/-- I.1.7.1 (a): the inverse of `φ ↦ θ_φ`: evaluate `θ(e)` at the identity of `S`. -/
def HomToHomPresheaf.uncurry (θ : HomToHomPresheaf E F G) : BiHom E F G where
  app S e x := (θ.app S e).app (op (Over.mk (𝟙 S.unop))) x
  naturality {S S'} f e x := by
    rw [θ.naturality]
    let g : (Over.map f.unop).obj (Over.mk (𝟙 S'.unop)) ⟶ Over.mk (𝟙 S.unop) :=
      Over.homMk f.unop (by simp)
    exact congr($((θ.app S e).naturality g.op) x)

/-- I.1.7.1 (a): `Hom(E × F, G) ≃ Hom(E, Hom(F, G))`, by `φ ↦ θ_φ`. -/
def biHomEquiv : BiHom E F G ≃ HomToHomPresheaf E F G where
  toFun := BiHom.curry
  invFun := HomToHomPresheaf.uncurry
  left_inv φ := by
    cases φ with
    | mk app _ =>
      refine (BiHom.mk.injEq ..).mpr ?_
      funext S e x
      change app S (E.map (𝟙 S) e) x = app S e x
      rw [Functor.map_id_apply]
  right_inv θ := by
    cases θ with
    | mk app nat =>
      refine (HomToHomPresheaf.mk.injEq ..).mpr ?_
      funext S e
      refine NatTrans.ext (funext fun T ↦ ?_)
      ext x
      change (app (op T.unop.left) (E.map T.unop.hom.op e)).app
        (op (Over.mk (𝟙 T.unop.left))) x = (app S e).app T x
      rw [nat]
      let g : (Over.map T.unop.hom).obj (Over.mk (𝟙 T.unop.left)) ⟶ T.unop :=
        Over.homMk (𝟙 _) (by simp)
      have h := congr($((app S e).naturality g.op) x)
      have hF : (((Over.forget S.unop).op ⋙ F).map g.op) x = x := Functor.map_id_apply F _ x
      have hG (y) : (((Over.forget S.unop).op ⋙ G).map g.op) y = y := Functor.map_id_apply G _ y
      exact (congrArg _ hF).symm.trans (h.trans (hG _))

end SGA.SGA3.ExposeI
