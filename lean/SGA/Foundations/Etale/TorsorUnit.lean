/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.TorsorPullback

/-!
# The map from a sheaf of groups to its inverse image

Let `L` be a left adjoint of the direct image along a continuous functor `u : C ⥤ D`, preserving finite
limits, and `G` a sheaf of groups on `C`.

* `PresheafOfGroups.unit`: the map `G(U) → L(G)(u U)`, as a map of presheaves of groups.
* `Scheme.etaleUnitGroup`: the case of the inverse image along a morphism of schemes.
-/

universe w v' u' v u

open CategoryTheory Opposite Limits MonoidalCategory CartesianMonoidalCategory MonObj

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.PresheafOfGroups

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D} {u : C ⥤ D} [u.IsContinuous J K]
  {L : Sheaf J (Type w) ⥤ Sheaf K (Type w)} [PreservesFiniteLimits L]
  (adj : L ⊣ u.sheafPushforwardContinuous (Type w) J K)
  {G : Cᵒᵖ ⥤ GrpCat.{w}} (hG : Presieve.IsSheaf J (G ⋙ CategoryTheory.forget GrpCat))

/-- The map `A(U) → L(A)(u U)`. -/
def unitApp (A : Sheaf J (Type w)) (U : C) (x : A.obj.obj (op U)) : (L.obj A).obj.obj (op (u.obj U)) :=
  (adj.unit.app A).hom.app (op U) x

omit [PreservesFiniteLimits L] in
lemma unitApp_map {A B : Sheaf J (Type w)} (φ : A ⟶ B) (U : C) (x : A.obj.obj (op U)) :
    (L.map φ).hom.app (op (u.obj U)) (unitApp adj A U x) = unitApp adj B U (φ.hom.app (op U) x) :=
  (Sheaf.hom_app_congr _ (adj.unit.naturality φ) (op U) x).symm

omit [PreservesFiniteLimits L] in
lemma map_unitApp (A : Sheaf J (Type w)) {U V : C} (f : V ⟶ U) (x : A.obj.obj (op U)) :
    (L.obj A).obj.map (u.map f).op (unitApp adj A U x) = unitApp adj A V (A.obj.map f.op x) :=
  (NatTrans.naturality_apply (adj.unit.app A).hom f.op x).symm

lemma unitApp_mul (U : C) (x y : G.obj (op U)) :
    (show (PresheafOfGroups.map L G hG).obj (op (u.obj U)) from
      unitApp adj (toSheaf G hG) U (x * y : G.obj (op U))) =
        (show (PresheafOfGroups.map L G hG).obj (op (u.obj U)) from unitApp adj (toSheaf G hG) U x) *
        (show (PresheafOfGroups.map L G hG).obj (op (u.obj U)) from unitApp adj (toSheaf G hG) U y) := by
  let := Functor.Monoidal.ofChosenFiniteProducts L
  let := mapGrpObj L G hG
  let Γ := toSheaf G hG
  let xy : (Γ ⊗ Γ).obj.obj (op U) := (show G.obj (op U) × G.obj (op U) from (x, y))
  -- the image of `(x, y)` in `L(G) × L(G)`
  have h₁ : (inv (Functor.LaxMonoidal.μ L Γ Γ)).hom.app (op (u.obj U)) (unitApp adj (Γ ⊗ Γ) U xy) =
      (show (L.obj Γ ⊗ L.obj Γ).obj.obj (op (u.obj U)) from
        (unitApp adj Γ U x, unitApp adj Γ U y)) := by
    have hfst : inv (Functor.LaxMonoidal.μ L Γ Γ) ≫ fst (L.obj Γ) (L.obj Γ) = L.map (fst Γ Γ) := by
      rw [IsIso.inv_comp_eq, Functor.Monoidal.μ_fst]
    have hsnd : inv (Functor.LaxMonoidal.μ L Γ Γ) ≫ snd (L.obj Γ) (L.obj Γ) = L.map (snd Γ Γ) := by
      rw [IsIso.inv_comp_eq, Functor.Monoidal.μ_snd]
    refine _root_.Prod.ext ?_ ?_
    · exact (Sheaf.hom_app_congr _ hfst (op (u.obj U)) _).trans (unitApp_map adj (fst Γ Γ) U xy)
    · exact (Sheaf.hom_app_congr _ hsnd (op (u.obj U)) _).trans (unitApp_map adj (snd Γ Γ) U xy)
  have h₂ : inv (Functor.LaxMonoidal.μ L Γ Γ) ≫ μ[L.obj Γ] = L.map μ[Γ] := by
    rw [IsIso.inv_comp_eq, Functor.obj.μ_def]
  have h₃ := (Sheaf.hom_app_congr _ h₂ (op (u.obj U)) (unitApp adj (Γ ⊗ Γ) U xy)).trans
    (unitApp_map adj μ[Γ] U xy)
  refine Eq.trans h₃.symm ?_
  change (μ[L.obj Γ]).hom.app (op (u.obj U))
    ((inv (Functor.LaxMonoidal.μ L Γ Γ)).hom.app (op (u.obj U)) (unitApp adj (Γ ⊗ Γ) U xy)) = _
  rw [h₁]
  rfl

/-- The map from a sheaf of groups to its inverse image, over one object. -/
noncomputable def unitAppHom (U : C) :
    G.obj (op U) →* (PresheafOfGroups.map L G hG).obj (op (u.obj U)) :=
  MonoidHom.mk' (fun x ↦ (show (PresheafOfGroups.map L G hG).obj (op (u.obj U)) from
    unitApp adj (toSheaf G hG) U x)) fun x y ↦ unitApp_mul adj hG U x y

/-- The map from a sheaf of groups to its inverse image. -/
noncomputable def unit : G ⟶ u.op ⋙ PresheafOfGroups.map L G hG where
  app U := GrpCat.ofHom (Y := (PresheafOfGroups.map L G hG).obj (op (u.obj U.unop)))
    (unitAppHom adj hG U.unop)
  naturality U V f := by
    ext x
    exact (map_unitApp adj (toSheaf G hG) f.unop x).symm

end CategoryTheory.PresheafOfGroups

namespace AlgebraicGeometry.Scheme

variable {X X' : Scheme.{u}} (h : X' ⟶ X) {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat))

/-- The map from a sheaf of groups `G` on `X` to its inverse image on `X'`: `G(U) → (h^* G)(U ×_X X')`. -/
noncomputable def etaleUnitGroup : G ⟶ (Etale.pullback h).op ⋙ etalePullbackGroup h hG :=
  PresheafOfGroups.unit (L := etalePullback h) (etaleAdjunction h) hG

end AlgebraicGeometry.Scheme
