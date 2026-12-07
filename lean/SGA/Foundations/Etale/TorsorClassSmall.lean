/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
import SGA.Foundations.Etale.Torsor

/-!
# The classes of torsors form a small set

A torsor under a sheaf of groups `G : Cᵒᵖ ⥤ GrpCat.{w}` is a sheaf of sets, so the torsors are in the next universe. But the classes of torsors form a
`w`-small set, if the site has a dense small subcategory: a torsor `P` is determined by the set of objects `c` of the subcategory with `P(c) ≠ ∅`, and,
after a choice of a point in each nonempty `P(c)`, by elements of the groups `G(c)`.

* `Torsor.small_H1`: the general statement.
* `AlgebraicGeometry.Scheme.small_H1`: the case of the étale site of a scheme, with affine étale schemes as subcategory.
-/

universe w v' u' v u

open CategoryTheory Opposite

namespace CategoryTheory

namespace Torsor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{w}}
  {D : Type w} [Category.{w} D] (K : D ⥤ C)

/-- The elements of the groups `G(c)` which describe the restriction maps of a torsor `P`, for points chosen in the nonempty sets `P(c)`. -/
noncomputable def gluingData (P : Torsor J G) :
    (D → Prop) × (∀ ⦃c d : D⦄, (d ⟶ c) → G.obj (op (K.obj d))) := by
  classical
  exact (fun c ↦ Nonempty (P.obj.obj (op (K.obj c))), fun c d f ↦
    if h : Nonempty (P.obj.obj (op (K.obj c))) then
      P.diff (h.map (P.obj.map (K.map f).op)).some (P.obj.map (K.map f).op h.some) else 1)

variable {K}

lemma diff_some_of_gluingData_eq {P Q : Torsor J G} (h : gluingData K P = gluingData K Q) {c d : D} (f : d ⟶ c)
    (hP : Nonempty (P.obj.obj (op (K.obj c)))) (hQ : Nonempty (Q.obj.obj (op (K.obj c))))
    (hP' : Nonempty (P.obj.obj (op (K.obj d)))) (hQ' : Nonempty (Q.obj.obj (op (K.obj d)))) :
    P.diff hP'.some (P.obj.map (K.map f).op hP.some) = Q.diff hQ'.some (Q.obj.map (K.map f).op hQ.some) := by
  have h₀ : (gluingData K P).2 (c := c) (d := d) f = (gluingData K Q).2 (c := c) (d := d) f := by rw [h]
  simpa only [gluingData, dite_eq_left hP, dite_eq_left hQ] using h₀

/-- Torsors with the same gluing data are isomorphic. -/
theorem nonempty_iso_of_gluingData_eq [K.IsCoverDense J] [K.IsLocallyFull J] {P Q : Torsor J G} (h : gluingData K P = gluingData K Q) :
    Nonempty (P ≅ Q) := by
  classical
  have hne (c : D) (hP : Nonempty (P.obj.obj (op (K.obj c)))) : Nonempty (Q.obj.obj (op (K.obj c))) :=
    (congrFun (congrArg (fun a : (D → Prop) × (∀ ⦃c d : D⦄, (d ⟶ c) → G.obj (op (K.obj d))) ↦ a.1) h) c).mp hP
  -- the map on the objects of the subcategory
  let φ (c : D) (x : P.obj.obj (op (K.obj c))) : Q.obj.obj (op (K.obj c)) :=
    P.diff (Nonempty.intro x).some x • (hne c ⟨x⟩).some
  have hφ (c : D) (x : P.obj.obj (op (K.obj c))) (g : G.obj (op (K.obj c))) : φ c (g • x) = g • φ c x := by
    change P.diff _ (g • x) • _ = g • P.diff _ x • _
    rw [diff_smul_right]
    exact (smul_smul _ _ _).symm
  let α : K.op ⋙ P.obj ⟶ K.op ⋙ Q.obj :=
    { app := fun c ↦ ↾(φ c.unop)
      naturality := by
        rintro ⟨c⟩ ⟨d⟩ ⟨f : d ⟶ c⟩
        ext x
        change φ d (P.obj.map (K.map f).op x) = Q.obj.map (K.map f).op (φ c x)
        have hP : Nonempty (P.obj.obj (op (K.obj c))) := ⟨x⟩
        have hP' : Nonempty (P.obj.obj (op (K.obj d))) := ⟨P.obj.map (K.map f).op x⟩
        have e₁ : x = P.diff hP.some x • hP.some := (P.diff_smul _ _).symm
        have e₂ := diff_some_of_gluingData_eq h f hP (hne c hP) hP' (hne d hP')
        have e₃ : φ c x = P.diff hP.some x • (hne c hP).some := rfl
        have e₄ : φ d (P.obj.map (K.map f).op hP.some) = Q.obj.map (K.map f).op (hne c hP).some := by
          change P.diff hP'.some _ • (hne d hP').some = _
          rw [e₂, diff_smul]
        rw [e₃, map_smul', ← e₄, ← hφ, ← map_smul', ← e₁] }
  let QS : Sheaf J (Type w) := ⟨Q.obj, (isSheaf_iff_isSheaf_of_type _ _).2 Q.isSheaf⟩
  let ψ : P.obj ⟶ QS.obj := Functor.IsCoverDense.sheafHom (G := K) (ℱ' := QS) α
  have hψ : Functor.whiskerLeft K.op ψ = α := Functor.IsCoverDense.sheafHom_restrict_eq (ℱ' := QS) α
  have hψ' (c : D) (x : P.obj.obj (op (K.obj c))) : ψ.app (op (K.obj c)) x = φ c x :=
    congrArg (fun a : K.op ⋙ P.obj ⟶ K.op ⋙ QS.obj ↦ a.app (op c) x) hψ
  let Ψ : P ⟶ Q :=
    { hom := ψ
      map_smul := by
        rintro ⟨U⟩ g x
        refine Functor.IsCoverDense.ext K QS U fun c f ↦ ?_
        have e₁ : Q.obj.map f.op (ψ.app (op U) (g • x)) = ψ.app (op (K.obj c)) (P.obj.map f.op (g • x)) :=
          (NatTrans.naturality_apply ψ f.op (g • x)).symm
        have e₂ : Q.obj.map f.op (ψ.app (op U) x) = ψ.app (op (K.obj c)) (P.obj.map f.op x) :=
          (NatTrans.naturality_apply ψ f.op x).symm
        have e₃ : Q.obj.map f.op (g • ψ.app (op U) x) = G.map f.op g • Q.obj.map f.op (ψ.app (op U) x) := Q.map_smul' _ _ _
        refine e₁.trans (Eq.trans ?_ e₃.symm)
        rw [e₂, map_smul', hψ', hψ', hφ] }
  exact ⟨@asIso _ _ _ _ Ψ (Torsor.isIso Ψ)⟩

variable (J G K) in
/-- The classes of torsors form a small set, on a site with a dense small subcategory. -/
theorem small_H1 [K.IsCoverDense J] [K.IsLocallyFull J] : Small.{w} (H1 J G) := by
  refine small_of_injective (β := (D → Prop) × (∀ ⦃c d : D⦄, (d ⟶ c) → G.obj (op (K.obj d)))) (f := fun c ↦ gluingData K (_root_.Quotient.out c)) ?_
  intro c c' h
  obtain ⟨i⟩ := nonempty_iso_of_gluingData_eq h
  rw [← _root_.Quotient.out_eq c, ← _root_.Quotient.out_eq c']
  exact _root_.Quotient.sound ⟨i⟩

end Torsor

end CategoryTheory

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u})

/-- A small category of affine étale schemes, with every affine étale scheme up to isomorphism. -/
noncomputable def smallAffineEtale : SmallModel.{u} X.AffineEtale ⥤ X.Etale :=
  (equivSmallModel X.AffineEtale).inverse ⋙ AffineEtale.Spec X

instance : (smallAffineEtale X).Full := inferInstanceAs ((equivSmallModel X.AffineEtale).inverse ⋙ AffineEtale.Spec X).Full

instance : (smallAffineEtale X).IsCoverDense X.smallEtaleTopology where
  is_cover U := by
    refine X.smallEtaleTopology.superset_covering ?_ (Functor.IsCoverDense.is_cover (G := AffineEtale.Spec X) U)
    rintro V f ⟨⟨c, a, b, rfl⟩⟩
    let i := (AffineEtale.Spec X).mapIso ((equivSmallModel X.AffineEtale).unitIso.app c)
    exact ⟨⟨(equivSmallModel X.AffineEtale).functor.obj c, a ≫ i.hom, i.inv ≫ b,
      (Category.assoc _ _ _).trans (congrArg (a ≫ ·) (i.hom_inv_id_assoc b))⟩⟩

/-- The classes of torsors on the étale site of a scheme form a small set. -/
instance small_H1 (G : X.Etaleᵒᵖ ⥤ GrpCat.{u}) : Small.{u} (H1 X.smallEtaleTopology G) :=
  Torsor.small_H1 X.smallEtaleTopology G (smallAffineEtale X)

end AlgebraicGeometry.Scheme
