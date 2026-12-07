/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.SectionsStrictlyHenselian

/-!
# Sections of a direct image and base change

Let `X' ⟶ X` be over `g : Y' ⟶ Y`, and `F` a sheaf on `X` such that the base change map `g^* f_* F ⟶ f'_* h^* F` is an isomorphism.

* `RestrictsBijectively.pushforward`: if the sections of `F` do not change along `h : X' ⟶ X`, those of `f_* F` do not change along `g`.

This is the converse of `RestrictsBijectively.of_isIso_etaleBaseChangeMap`.
-/

universe u

open CategoryTheory Limits Opposite

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.Scheme

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {h : X' ⟶ X} {f' : X' ⟶ Y'}

/-- If the base change map `g^* f_* F ⟶ f'_* h^* F` is an isomorphism, and the sections of `F` do not change along `h`, then the sections of
`f_* F` do not change along `g`. -/
theorem RestrictsBijectively.pushforward (w : h ≫ f = f' ≫ g) (F : Sheaf X.smallEtaleTopology (Type u))
    [IsIso ((etaleBaseChangeMap w).app F)] (hh : RestrictsBijectively h F) : RestrictsBijectively g ((etalePushforward f).obj F) := by
  let β := (etaleBaseChangeMap w).app F
  have hβ : Function.Bijective (β.hom.app (op (Etale.top Y'))) := bijective_hom_app (asIso β) _
  let B := (etalePullback h).obj F
  have hf : Function.Bijective (F.obj.map (Etale.pullbackTopIso f).hom.op) :=
    (isIso_iff_bijective _).1 (inferInstanceAs (IsIso (F.obj.map (Etale.pullbackTopIso f).hom.op)))
  have hf' : Function.Bijective (B.obj.map (Etale.pullbackTopIso f').hom.op) :=
    (isIso_iff_bijective _).1 (inferInstanceAs (IsIso (B.obj.map (Etale.pullbackTopIso f').hom.op)))
  have key : B.obj.map (Etale.pullbackTopIso f').hom.op ∘ etaleSectionsRestrict h F =
      (β.hom.app (op (Etale.top Y')) ∘ etaleSectionsRestrict g ((etalePushforward f).obj F)) ∘
        F.obj.map (Etale.pullbackTopIso f).hom.op := by
    funext y
    simp only [Function.comp_apply]
    rw [etaleSectionsRestrict_eq, etaleSectionsRestrict_eq]
    let x := F.obj.map (Etale.pullbackTopIso f).hom.op y
    have h₁ : β.hom.app (op (Etale.top Y')) (((etalePullback g).obj ((etalePushforward f).obj F)).obj.map
        (Etale.pullbackTopIso g).inv.op (etaleUnitApp g ((etalePushforward f).obj F) (Etale.top Y) x)) =
          B.obj.map ((Etale.pullback f').map (Etale.pullbackTopIso g).inv).op
            (B.obj.map ((Etale.baseChangeComparison w).app (Etale.top Y)).op (etaleUnitApp h F _ x)) := by
      refine (NatTrans.naturality_apply β.hom (Etale.pullbackTopIso g).inv.op _).trans ?_
      exact congrArg (B.obj.map ((Etale.pullback f').map (Etale.pullbackTopIso g).inv).op) (etaleBaseChangeMap_app_unit w F _ x)
    have h₂ : etaleUnitApp h F _ x = B.obj.map ((Etale.pullback h).map (Etale.pullbackTopIso f).hom).op (etaleUnitApp h F _ y) :=
      ((isInverseImageMap_unit h F).naturality (Etale.pullbackTopIso f).hom y).symm
    refine Eq.trans ?_ h₁.symm
    rw [h₂]
    let z := etaleUnitApp h F (Etale.top X) y
    have e₁ : B.obj.map (Etale.pullbackTopIso f').hom.op (B.obj.map (Etale.pullbackTopIso h).inv.op z) =
        B.obj.map ((Etale.pullbackTopIso f').hom ≫ (Etale.pullbackTopIso h).inv).op z := by
      rw [op_comp, Functor.map_comp_apply]
    have e₂ : B.obj.map ((Etale.pullback f').map (Etale.pullbackTopIso g).inv).op (B.obj.map
        ((Etale.baseChangeComparison w).app (Etale.top Y)).op (B.obj.map ((Etale.pullback h).map (Etale.pullbackTopIso f).hom).op z)) =
          B.obj.map ((Etale.pullback f').map (Etale.pullbackTopIso g).inv ≫ (Etale.baseChangeComparison w).app (Etale.top Y) ≫
            (Etale.pullback h).map (Etale.pullbackTopIso f).hom).op z := by
      rw [op_comp, Functor.map_comp_apply]
      refine congrArg (B.obj.map ((Etale.pullback f').map (Etale.pullbackTopIso g).inv).op) ?_
      rw [op_comp]
      exact (Functor.map_comp_apply B.obj _ _ z).symm
    refine e₁.trans (Eq.trans ?_ e₂.symm)
    refine congrArg (fun r : (Etale.pullback f').obj (Etale.top Y') ⟶ (Etale.pullback h).obj (Etale.top X) ↦ B.obj.map r.op z) ?_
    exact ((Etale.isTerminalTop X').ofIso (Etale.pullbackTopIso h).symm).hom_ext _ _
  have h₃ : Function.Bijective ((β.hom.app (op (Etale.top Y')) ∘ etaleSectionsRestrict g ((etalePushforward f).obj F)) ∘
      F.obj.map (Etale.pullbackTopIso f).hom.op) := by
    rw [← key]
    exact hf'.comp hh
  exact (Function.Bijective.of_comp_iff' hβ _).1 ((Function.Bijective.of_comp_iff _ hf).1 h₃)

end AlgebraicGeometry.Scheme
