/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.SectionMap
import SGA.Foundations.Etale.SectionsRestrict

/-!
# Maps of sections and restriction of global sections

Let `Θ` be a map of sections from a sheaf `A` on `T` to a sheaf `A'` on `T'`, which makes `A'` the inverse image of `A`.

* `SectionMap.bijective_app_top_iff`: `A(T) → A'(T')` is bijective if and only if `Γ(T, A) → Γ(T', m^* A)` is
  (`RestrictsBijectively`).
* `SectionMap.bijective_app_iff`: the same for sections over étale schemes.
-/

universe u

open CategoryTheory Limits Opposite

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.Scheme.SectionMap

variable {T T' : Scheme.{u}} {m : T' ⟶ T} {A : Sheaf T.smallEtaleTopology (Type u)} {A' : Sheaf T'.smallEtaleTopology (Type u)}
  {Θ : SectionMap m A.obj A'.obj}

/-- The global sections of `A` and of its inverse image. -/
theorem bijective_app_top_iff (H : Θ.IsInverseImage) (hm : m ≫ (Etale.top T).hom = (Etale.top T').hom ≫ m) :
    Function.Bijective (Θ.app (W := Etale.top T) (V := Etale.top T') m hm) ↔ RestrictsBijectively m A := by
  have Hm := H.isInverseImageMap
  have h₁ : Θ.app (W := Etale.top T) (V := Etale.top T') m hm =
      Hm.toHom.hom.app (op (Etale.top T')) ∘ etaleSectionsRestrict m A := by
    funext x
    rw [Function.comp_apply, etaleSectionsRestrict_eq]
    refine Eq.trans ?_ (NatTrans.naturality_apply Hm.toHom.hom (Etale.pullbackTopIso m).inv.op (etaleUnitApp m A _ x)).symm
    rw [Hm.toHom_unit]
    refine (Θ.map_family (Etale.pullbackTopIso m).inv m hm ?_ x).symm
    rw [Etale.pullbackTopIso_inv_eq]
    exact pullback.lift_fst _ _ _
  rw [h₁]
  exact Function.Bijective.of_comp_iff' (RestrictsBijectively.bijective_hom_app (asIso Hm.toHom) _) _

/-- The sections over étale schemes `W` and `V`. -/
theorem bijective_app_iff (H : Θ.IsInverseImage) {W : T.Etale} {V : T'.Etale} (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ m)
    [Etale W.hom] [Etale V.hom] :
    Function.Bijective (Θ.app k hk) ↔ RestrictsBijectively k ((etalePullback W.hom).obj A) := by
  let A₁ := (etaleRestrict W.hom).obj A
  let A'₁ := (etaleRestrict V.hom).obj A'
  let Θ₁ : SectionMap k A₁.obj A'₁.obj := Θ.restrict W.hom V.hom k hk
  have H₁ : Θ₁.IsInverseImage := H.restrict W.hom V.hom k hk
  have hk₁ : k ≫ (Etale.top W.left).hom = (Etale.top V.left).hom ≫ k := (Category.comp_id k).trans (Category.id_comp k).symm
  have h₁ := bijective_app_top_iff H₁ hk₁
  let iW : (Etale.map W.hom).obj (Etale.top W.left) ≅ W := MorphismProperty.Over.isoMk (Iso.refl _) (by
    refine (Category.id_comp _).trans ?_
    exact (Category.id_comp _).symm)
  let iV : (Etale.map V.hom).obj (Etale.top V.left) ≅ V := MorphismProperty.Over.isoMk (Iso.refl _) (by
    refine (Category.id_comp _).trans ?_
    exact (Category.id_comp _).symm)
  have hk₂ : k ≫ W.hom = ((Etale.map V.hom).obj (Etale.top V.left)).hom ≫ m := by
    refine hk.trans ?_
    change V.hom ≫ m = (𝟙 V.left ≫ V.hom) ≫ m
    rw [Category.id_comp]
  -- the two maps agree
  have h₂ : Θ₁.app (W := Etale.top W.left) (V := Etale.top V.left) k hk₁ ∘ A.obj.map iW.hom.op =
      A'.obj.map iV.hom.op ∘ Θ.app k hk := by
    funext x
    refine (Θ.app_map (V := (Etale.map V.hom).obj (Etale.top V.left)) k _ iW.hom k hk₂ (Category.comp_id k) x).trans ?_
    exact (Θ.map_app k hk iV.hom k hk₂ (Category.id_comp k) x).symm
  have hbW : Function.Bijective (A.obj.map iW.hom.op) :=
    (isIso_iff_bijective _).1 (inferInstanceAs (IsIso (A.obj.map iW.hom.op)))
  have hbV : Function.Bijective (A'.obj.map iV.hom.op) :=
    (isIso_iff_bijective _).1 (inferInstanceAs (IsIso (A'.obj.map iV.hom.op)))
  rw [← Function.Bijective.of_comp_iff' hbV, ← h₂, Function.Bijective.of_comp_iff _ hbW, h₁]
  exact ⟨fun h ↦ h.of_iso ((etalePullbackIsoRestrict W.hom).app A).symm, fun h ↦ h.of_iso ((etalePullbackIsoRestrict W.hom).app A)⟩

end AlgebraicGeometry.Scheme.SectionMap
