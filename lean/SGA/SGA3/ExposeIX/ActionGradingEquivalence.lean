/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIX.DiagonalizableActions


/-!
# SGA 3, Exposé I, 4.7.3.1 over `Spec R`: actions of `D(M)` and gradings, as categories

Let `R` be a ring and `M` a commutative group.

* `GradedAlgebraCat R M`: `R`-algebras with a coaction of `R[M]` (an `M`-grading), and the algebra
  maps that respect the coactions.
* `ActionCat R M`: algebras `B` with an action of `D(M)` on `Spec B`, and the algebra maps whose
  spectrum is equivariant.
* `gradingToAction`: **4.7.3.1**, the functor; it is an equivalence (`IsEquivalence`). On objects
  it is `coactionEquivAct`, on morphisms `equivariant_iff_coaction` (both in
  `DiagonalizableActions`).

Difference with SGA: the base is affine and the schemes on which `D(M)` acts are affine; SGA has
quasi-coherent algebras over any `S`. The arrows of `ActionCat` go in the direction of the algebra
maps, so `ActionCat` is the opposite of the category of affine schemes with an action.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory

namespace SGA.SGA3.ExposeIX

variable {R : Type u} [CommRing R] {M : Type u} [CommGroup M]

lemma algPt_comp {B C D : Type u} [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]
    [CommRing D] [Algebra R D] (u : B →ₐ[R] C) (v : C →ₐ[R] D) :
    algPt (R := R) (v.comp u) = algPt v ≫ algPt u := by
  refine pr_injective ?_
  rw [pr_comp_algPt, pr_algPt, pr_algPt]
  rfl

lemma algPt_id {B : Type u} [CommRing B] [Algebra R B] :
    algPt (R := R) (AlgHom.id R B) = 𝟙 (specT R B) := by
  refine pr_injective ?_
  rw [pr_algPt]
  change _ = Scheme.Hom.toRingHom (𝟙 (Spec (.of B)))
  simp [Scheme.Hom.toRingHom, specΓ]
  rfl

variable (R M) in
/-- `R`-algebras with a coaction of `R[M]`, that is, with a grading by `M` (I.4.7.3). -/
structure GradedAlgebraCat where
  /-- The algebra. -/
  B : Type u
  [commRing : CommRing B]
  [algebra : Algebra R B]
  /-- The coaction. -/
  coact : B →ₐ[R] MonoidAlgebra B M
  isCoaction : GradedTorsor.IsCoaction coact

attribute [instance] GradedAlgebraCat.commRing GradedAlgebraCat.algebra

instance : Category (GradedAlgebraCat R M) where
  Hom X Y := {u : X.B →ₐ[R] Y.B //
    ∀ b, Y.coact (u b) = MonoidAlgebra.mapRingHom M (u : X.B →+* Y.B) (X.coact b)}
  id X := ⟨AlgHom.id R X.B, fun b ↦ by
    change _ = MonoidAlgebra.mapRingHom M (RingHom.id X.B) _
    rw [MonoidAlgebra.mapRingHom_id]
    rfl⟩
  comp f g := ⟨g.1.comp f.1, fun b ↦ by
    rw [AlgHom.comp_apply, g.2, f.2, ← RingHom.comp_apply, ← MonoidAlgebra.mapRingHom_comp]
    rfl⟩

variable (R M) in
/-- Affine schemes `Spec B` over `Spec R` with an action of `D(M)` (I.4.7.3). The morphisms from
`(B, act)` to `(B', act')` are the algebra maps `B → B'` whose spectrum is equivariant. -/
structure ActionCat where
  /-- The algebra. -/
  B : Type u
  [commRing : CommRing B]
  [algebra : Algebra R B]
  /-- The action. -/
  act : (Grp.mk (diagonalizableGroup (Spec (.of R)) M)).X ⊗ specT R B ⟶ specT R B
  isAct : IsAct act

attribute [instance] ActionCat.commRing ActionCat.algebra

instance : Category (ActionCat R M) where
  Hom X Y := {u : X.B →ₐ[R] Y.B // ∀ ⦃T : Over (Spec (.of R))⦄
    (g : T ⟶ diagonalizableGroup (Spec (.of R)) M) (x : T ⟶ specT R Y.B),
      (lift g x ≫ Y.act) ≫ algPt u = lift g (x ≫ algPt u) ≫ X.act}
  id X := ⟨AlgHom.id R X.B, fun T g x ↦ by rw [algPt_id]; simp⟩
  comp f g := ⟨g.1.comp f.1, fun T g' x ↦ by
    rw [algPt_comp, ← Category.assoc, g.2, ← Category.assoc, f.2, Category.assoc]⟩

lemma coactionEquivAct_spec {B : Type u} [CommRing B] [Algebra R B]
    (φ : {φ : B →ₐ[R] MonoidAlgebra B M // GradedTorsor.IsCoaction φ})
    ⦃T : Over (Spec (.of R))⦄ (g : T ⟶ diagonalizableGroup (Spec (.of R)) M)
    (x : T ⟶ specT R B) :
    pr (lift g x ≫ (coactionEquivAct φ).1) = (evalHom g x).comp (φ.1 : B →+* MonoidAlgebra B M) :=
  (exists_act_of_isCoaction φ.2).choose_spec.2 g x

/-- An object of `ActionCat` is determined by its algebra and its action. -/
lemma ActionCat.mk_act_eq {B : Type u} [CommRing B] [Algebra R B]
    {act act' : (Grp.mk (diagonalizableGroup (Spec (.of R)) M)).X ⊗ specT R B ⟶ specT R B}
    (h : IsAct act) (h' : IsAct act') (e : act' = act) :
    (⟨B, act', h'⟩ : ActionCat R M) = ⟨B, act, h⟩ := by
  subst e
  rfl

variable (R M) in
/-- **I.4.7.3.1** over `Spec R`: the functor from graded algebras to affine schemes with an action
of `D(M)`. -/
noncomputable def gradingToAction : GradedAlgebraCat R M ⥤ ActionCat R M where
  obj X := ⟨X.B, (coactionEquivAct ⟨X.coact, X.isCoaction⟩).1,
    (coactionEquivAct ⟨X.coact, X.isCoaction⟩).2⟩
  map {X Y} f := ⟨f.1, (equivariant_iff_coaction (coactionEquivAct_spec ⟨Y.coact, Y.isCoaction⟩)
    (coactionEquivAct_spec ⟨X.coact, X.isCoaction⟩) f.1).2 f.2⟩

instance : (gradingToAction R M).Faithful where
  map_injective {X Y a b} h := Subtype.ext (show a.1 = b.1 from
    congrArg (fun f : (gradingToAction R M).obj X ⟶ (gradingToAction R M).obj Y ↦ f.1) h)

instance : (gradingToAction R M).Full where
  map_surjective {X Y} g := ⟨⟨g.1, (equivariant_iff_coaction
    (coactionEquivAct_spec ⟨Y.coact, Y.isCoaction⟩)
    (coactionEquivAct_spec ⟨X.coact, X.isCoaction⟩) g.1).1 g.2⟩, rfl⟩

instance : (gradingToAction R M).EssSurj where
  mem_essImage Z := by
    let φ := coactionEquivAct.symm (⟨Z.act, Z.isAct⟩ : {act // IsAct act})
    let X : GradedAlgebraCat R M := ⟨Z.B, φ.1, φ.2⟩
    have hact : ((gradingToAction R M).obj X).act = Z.act :=
      congrArg Subtype.val (coactionEquivAct.apply_symm_apply _)
    exact ⟨X, ⟨eqToIso (ActionCat.mk_act_eq Z.isAct _ hact)⟩⟩

/-- **I.4.7.3.1** over `Spec R`: graded algebras and affine schemes with an action of `D(M)` are
equivalent categories. -/
instance : (gradingToAction R M).IsEquivalence where

end SGA.SGA3.ExposeIX
