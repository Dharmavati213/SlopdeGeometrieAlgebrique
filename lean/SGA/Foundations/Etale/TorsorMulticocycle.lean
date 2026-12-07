/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.ChangeOfGroup
import SGA.Foundations.Etale.TorsorCech

/-!
# Torsors given by a cocycle on a covering of `V × V`

Let `V` cover the final object of a site. A torsor with a section over `V` is given by a cocycle on `V × V`. Here the cocycle
is a section `g` over an object `R` which covers `V × V`, by two maps `d₀, d₁ : R ⟶ V`.

* `Torsor.Multicocycle`: the data.
* `Torsor.Multicocycle.oneCocycle`: the cocycle on `V × V`.
* `Torsor.Multicocycle.exists_homOver`: let `ψ : E ⟶ F` be a map of sheaves of groups and `P` an `F`-torsor with a section
  over `V`. If the image by `ψ` of a multicocycle of `E` is the cocycle of `P`, then there are an `E`-torsor `P₀` and an
  equivariant map `P₀ ⟶ P`.

## References

* [J. Giraud, *Cohomologie non abélienne*, III 3.6][giraud1971]
-/

universe w v u

open CategoryTheory Opposite

namespace CategoryTheory.Torsor

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (E : Cᵒᵖ ⥤ GrpCat.{w}) (V : C)

/-- A cocycle given by a section over an object which covers `V × V`. -/
structure Multicocycle where
  /-- The object which covers `V × V`. -/
  R : C
  /-- The first projection. -/
  d₀ : R ⟶ V
  /-- The second projection. -/
  d₁ : R ⟶ V
  covers {W : C} (a b : W ⟶ V) : ∃ S ∈ J W, ∀ ⦃Z : C⦄ (z : Z ⟶ W), S z → ∃ r : Z ⟶ R, r ≫ d₀ = z ≫ a ∧ r ≫ d₁ = z ≫ b
  /-- The section. -/
  g : E.obj (op R)
  mul_eq {W : C} (r₁ r₂ r₃ : W ⟶ R) (h₁ : r₁ ≫ d₁ = r₂ ≫ d₀) (h₂ : r₁ ≫ d₀ = r₃ ≫ d₀) (h₃ : r₂ ≫ d₁ = r₃ ≫ d₁) :
    E.map r₁.op g * E.map r₂.op g = E.map r₃.op g

namespace Multicocycle

variable {J E V} (M : Multicocycle J E V)
  (hE : Presieve.IsSheaf J (E ⋙ CategoryTheory.forget GrpCat))

include hE in
/-- The value of the section depends only on the two points of `V`. -/
lemma map_g_eq {W : C} (r r' : W ⟶ M.R) (h₀ : r ≫ M.d₀ = r' ≫ M.d₀) (h₁ : r ≫ M.d₁ = r' ≫ M.d₁) :
    E.map r.op M.g = E.map r'.op M.g := by
  obtain ⟨S, hS, h⟩ := M.covers (r ≫ M.d₁) (r ≫ M.d₁)
  refine (hE S hS).isSeparatedFor.ext fun Z z hz ↦ ?_
  obtain ⟨t, ht₀, ht₁⟩ := h z hz
  have e₁ := M.mul_eq (z ≫ r) t (z ≫ r) (by rw [ht₀, Category.assoc]) rfl (by rw [ht₁, Category.assoc])
  have e₂ := M.mul_eq (z ≫ r) t (z ≫ r') (by rw [ht₀, Category.assoc]) (by rw [Category.assoc, Category.assoc, h₀])
    (by rw [ht₁, Category.assoc, h₁])
  have e₃ := e₁.symm.trans e₂
  rw [op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply] at e₃
  exact e₃

include hE in
lemma existsUnique_value {W : C} (a b : W ⟶ V) : ∃! x : E.obj (op W), ∀ ⦃Z : C⦄ (z : Z ⟶ W) (r : Z ⟶ M.R),
    r ≫ M.d₀ = z ≫ a → r ≫ M.d₁ = z ≫ b → E.map z.op x = E.map r.op M.g := by
  obtain ⟨S, hS, h⟩ := M.covers a b
  choose r hr₀ hr₁ using fun (Z : C) (z : Z ⟶ W) (hz : S z) ↦ h z hz
  obtain ⟨x, hx, hxu⟩ := hE S hS (fun Z z hz ↦ E.map (r Z z hz).op M.g) fun Z₁ Z₂ Z g₁ g₂ f₁ f₂ h₁ h₂ w ↦ by
    change E.map g₁.op (E.map (r Z₁ f₁ h₁).op M.g) = E.map g₂.op (E.map (r Z₂ f₂ h₂).op M.g)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
    refine M.map_g_eq hE _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, hr₀, hr₀, reassoc_of% w]
    · rw [Category.assoc, Category.assoc, hr₁, hr₁, reassoc_of% w]
  have key {Z : C} (z : Z ⟶ W) (t : Z ⟶ M.R) (ht₀ : t ≫ M.d₀ = z ≫ a) (ht₁ : t ≫ M.d₁ = z ≫ b) :
      E.map z.op x = E.map t.op M.g := by
    refine (hE _ (J.pullback_stable z hS)).isSeparatedFor.ext fun Z' z' hz' ↦ ?_
    have hz'' : S (z' ≫ z) := hz'
    have h₁ : E.map (z' ≫ z).op x = E.map (r Z' (z' ≫ z) hz'').op M.g := hx (z' ≫ z) hz''
    change E.map z'.op (E.map z.op x) = E.map z'.op (E.map t.op M.g)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, h₁]
    refine M.map_g_eq hE _ _ ?_ ?_
    · rw [hr₀, Category.assoc, Category.assoc, ht₀]
    · rw [hr₁, Category.assoc, Category.assoc, ht₁]
  exact ⟨x, fun Z z t ↦ key z t, fun y hy ↦ hxu y fun Z z hz ↦ hy z _ (hr₀ Z z hz) (hr₁ Z z hz)⟩

/-- The value of the cocycle at two points of `V`. -/
noncomputable def value {W : C} (a b : W ⟶ V) : E.obj (op W) := (M.existsUnique_value hE a b).choose

lemma map_value {W : C} (a b : W ⟶ V) {Z : C} (z : Z ⟶ W) (r : Z ⟶ M.R) (h₀ : r ≫ M.d₀ = z ≫ a)
    (h₁ : r ≫ M.d₁ = z ≫ b) : E.map z.op (M.value hE a b) = E.map r.op M.g :=
  (M.existsUnique_value hE a b).choose_spec.1 z r h₀ h₁

lemma value_eq {W : C} (a b : W ⟶ V) {x : E.obj (op W)} (h : ∀ ⦃Z : C⦄ (z : Z ⟶ W) (r : Z ⟶ M.R),
    r ≫ M.d₀ = z ≫ a → r ≫ M.d₁ = z ≫ b → E.map z.op x = E.map r.op M.g) : M.value hE a b = x :=
  ((M.existsUnique_value hE a b).choose_spec.2 x h).symm

/-- The cocycle on `V × V`. -/
noncomputable def oneCocycle : PresheafOfGroups.OneCocycle E (fun _ : PUnit.{1} ↦ V) where
  ev _ _ _ a b := M.value hE a b
  ev_precomp _ _ W' W φ a b := by
    refine (M.value_eq hE _ _ fun Z z r h₀ h₁ ↦ ?_).symm
    rw [← Functor.map_comp_apply, ← op_comp]
    exact M.map_value hE a b (z ≫ φ) r (by rw [h₀, Category.assoc]) (by rw [h₁, Category.assoc])
  ev_trans _ _ _ W a b c := by
    refine (M.value_eq hE _ _ fun Z z r h₀ h₁ ↦ ?_).symm
    obtain ⟨S₁, hS₁, H₁⟩ := M.covers (z ≫ a) (z ≫ b)
    obtain ⟨S₂, hS₂, H₂⟩ := M.covers (z ≫ b) (z ≫ c)
    refine (hE _ (J.intersection_covering hS₁ hS₂)).isSeparatedFor.ext fun Z' z' hz' ↦ ?_
    obtain ⟨r₁, h₁₀, h₁₁⟩ := H₁ z' hz'.1
    obtain ⟨r₂, h₂₀, h₂₁⟩ := H₂ z' hz'.2
    have e₁ := M.map_value hE a b (z' ≫ z) r₁ (by rw [h₁₀, Category.assoc]) (by rw [h₁₁, Category.assoc])
    have e₂ := M.map_value hE b c (z' ≫ z) r₂ (by rw [h₂₀, Category.assoc]) (by rw [h₂₁, Category.assoc])
    change E.map z'.op (E.map z.op (M.value hE a b * M.value hE b c)) = E.map z'.op (E.map r.op M.g)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, map_mul, e₁, e₂]
    refine M.mul_eq r₁ r₂ (z' ≫ r) (by rw [h₁₁, h₂₀]) ?_ ?_
    · rw [h₁₀, Category.assoc, h₀]
    · rw [h₂₁, Category.assoc, h₁]

lemma oneCocycle_ev (i j : PUnit.{1}) {W : C} (a b : W ⟶ V) : (M.oneCocycle hE).ev i j a b = M.value hE a b := rfl

variable {F : Cᵒᵖ ⥤ GrpCat.{w}} (hF : Presieve.IsSheaf J (F ⋙ CategoryTheory.forget GrpCat)) (ψ : E ⟶ F)

include hE hF in
/-- If the image by `ψ : E ⟶ F` of a multicocycle is the cocycle of an `F`-torsor `P` with a section over `V`, then `P` comes
from an `E`-torsor. -/
theorem exists_homOver (hV : J.CoversTop (fun _ : PUnit.{1} ↦ V)) (P : Torsor J F) (p : P.obj.obj (op V))
    (h : ψ.app (op M.R) M.g = P.diff (P.obj.map M.d₁.op p) (P.obj.map M.d₀.op p)) :
    ∃ P₀ : Torsor J E, Nonempty (HomOver ψ P₀ P) := by
  let γ := M.oneCocycle hE
  let P₀ := γ.torsor hE hV
  let e := γ.torsorSection hE hV
  let Q := P₀.changeGroup ψ hF
  let ι : HomOver ψ P₀ Q := P₀.toChangeGroup ψ hF
  have hψ {W : C} (a b : W ⟶ V) : ψ.app (op W) (M.value hE a b) = P.diff (P.obj.map b.op p) (P.obj.map a.op p) := by
    obtain ⟨S, hS, H⟩ := M.covers a b
    refine (hF S hS).isSeparatedFor.ext fun Z z hz ↦ ?_
    obtain ⟨r, h₀, h₁⟩ := H z hz
    have e₁ : F.map z.op (ψ.app (op W) (M.value hE a b)) = ψ.app (op Z) (E.map z.op (M.value hE a b)) :=
      (NatTrans.naturality_apply ψ z.op _).symm
    have e₂ : ψ.app (op Z) (E.map r.op M.g) = F.map r.op (ψ.app (op M.R) M.g) := NatTrans.naturality_apply ψ r.op _
    change F.map z.op (ψ.app (op W) (M.value hE a b)) = F.map z.op (P.diff (P.obj.map b.op p) (P.obj.map a.op p))
    rw [e₁, M.map_value hE a b z r h₀ h₁, e₂, h, P.map_diff, P.map_diff, ← Functor.map_comp_apply,
      ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, ← op_comp,
      ← op_comp, h₀, h₁]
  have hcoh : (Q.cocycle fun i ↦ ι.hom.app _ (e i)).IsCohomologous (P.cocycle fun _ ↦ p) := by
    refine ⟨1, fun i j W a b ↦ ?_⟩
    have e₁ : (Q.cocycle fun i ↦ ι.hom.app _ (e i)).ev i j a b = ψ.app (op W) (M.value hE a b) := by
      rw [cocycle_ev, Torsor.diff_eq_iff, ← NatTrans.naturality_apply ι.hom, ← NatTrans.naturality_apply ι.hom,
        ← ι.map_smul]
      refine congrArg _ ?_
      have e₂ := γ.torsor_cocycle_ev hE hV i j a b
      rw [cocycle_ev, Torsor.diff_eq_iff] at e₂
      exact e₂
    have e₃ : (P.cocycle fun _ ↦ p).ev i j a b = P.diff (P.obj.map b.op p) (P.obj.map a.op p) := rfl
    rw [e₁, e₃, hψ]
    simp
  obtain ⟨φ⟩ := nonempty_iso_of_isCohomologous _ _ hV _ hcoh
  refine ⟨P₀, ⟨⟨ι.hom ≫ φ.hom.hom, fun W g x ↦ ?_⟩⟩⟩
  change φ.hom.hom.app W (ι.hom.app W (g • x)) = ψ.app W g • φ.hom.hom.app W (ι.hom.app W x)
  rw [ι.map_smul, hom_map_smul]

end Multicocycle

end CategoryTheory.Torsor
