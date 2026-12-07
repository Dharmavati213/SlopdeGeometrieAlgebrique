/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.DescentComplex

/-!
# SGA 4 Vbis 3.1: equivalences for descent, two simplicial directions

Let `L` be a presheaf of complexes of abelian groups on a category `D` (in SGA: `D = B/S`, and
`L(X) = R x_* x^* F`, see `UniversalDescent`). A simplicial object `X` gives the complex
`totalComplex L X`, the total complex of `L(X_0) → L(X_1) → ⋯`. A double simplicial object `W` gives
`doubleTotal L W`.

* 3.1.1: a map `f : X → X'` gives `η^f : totalComplex L X' → totalComplex L X`.
* 3.1.2: `f` is an equivalence for descent if `η^f` is a quasi-isomorphism.
* 3.1.4: a map of double simplicial objects that is an equivalence on each row is an equivalence.
* 3.1.6: an augmented double simplicial object whose rows are of descent is of descent.
* 3.1.7: `X` is of descent iff the double simplicial object `(n, m) ↦ X_m` is.

The order of the two directions does not matter (`doubleTotalFlipIso`).
-/

universe w v u

open CategoryTheory Limits Opposite HomologicalComplex₂ HomologicalComplex₂.ProductTotal
  CategoryTheory.CohomologicalDescent

namespace SGA.SGA4.ExposeVbis

variable {D : Type u} [Category.{v} D] (L : Dᵒᵖ ⥤ CochainComplex AddCommGrpCat.{w} ℤ)

theorem cochains_d (X : SimplicialObject D) (n : ℕ) :
    (cochains L X).d n (n + 1) = faceSum L X n :=
  CochainComplex.of_d (fun n => L.obj (op (X.obj (op (SimplexCategory.mk n))))) (faceSum L X) n

/-- The complex `L(X_0) → L(X_1) → ⋯`, functorial in `X`. -/
def cochainsFunctor : (SimplicialObject D)ᵒᵖ ⥤
    CochainComplex (CochainComplex AddCommGrpCat.{w} ℤ) ℕ where
  obj X := cochains L X.unop
  map f :=
    { f := fun n => L.map (f.unop.app _).op
      comm' := fun i j hij => by
        obtain rfl : i + 1 = j := hij
        rw [cochains_d, cochains_d]
        exact (map_faceSum L f.unop i).symm }
  map_id X := by
    ext1 n
    exact L.map_id _
  map_comp f g := by
    ext1 n
    exact L.map_comp _ _

/-- The total complex of `L(X_0) → L(X_1) → ⋯`. -/
abbrev totalComplex (X : SimplicialObject D) : CochainComplex AddCommGrpCat.{w} ℤ :=
  productTotal (cochains L X)

variable {L} in
/-- Vbis.3.1.1: the map `η^f` given by a map of simplicial objects. -/
def eta {X X' : SimplicialObject D} (f : X ⟶ X') : totalComplex L X' ⟶ totalComplex L X :=
  HomologicalComplex₂.ProductTotal.map ((cochainsFunctor L).map f.op)

/-- Vbis.3.1.2: `f` is an equivalence for descent. -/
def IsDescentEquivalence {X X' : SimplicialObject D} (f : X ⟶ X') : Prop :=
  QuasiIso (eta (L := L) f)

/-- The triple complex of a double simplicial object. -/
def tripleCochains (W : SimplicialObject (SimplicialObject D)) : TripleComplex.{w} :=
  cochains (cochainsFunctor L) W

/-- The total complex of a double simplicial object, the second direction first. -/
abbrev doubleTotal (W : SimplicialObject (SimplicialObject D)) :
    CochainComplex AddCommGrpCat.{w} ℤ :=
  (inner (tripleCochains L W)).productTotal

variable {L} in
/-- The map of triple complexes given by a map of double simplicial objects. -/
def tripleMap {W W' : SimplicialObject (SimplicialObject D)} (f : W ⟶ W') :
    tripleCochains L W' ⟶ tripleCochains L W where
  f n := (cochainsFunctor L).map (f.app _).op
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    change (cochainsFunctor L).map _ ≫ (cochains (cochainsFunctor L) W).d i (i + 1) =
      (cochains (cochainsFunctor L) W').d i (i + 1) ≫ (cochainsFunctor L).map _
    have h (V : SimplicialObject (SimplicialObject D)) :
        (cochains (cochainsFunctor L) V).d i (i + 1) = faceSum (cochainsFunctor L) V i :=
      CochainComplex.of_d (fun n => (cochainsFunctor L).obj (op (V.obj (op (SimplexCategory.mk n)))))
        (faceSum (cochainsFunctor L) V) i
    rw [h, h]
    exact (map_faceSum (cochainsFunctor L) f i).symm

variable {L} in
/-- The map of total complexes given by a map of double simplicial objects. -/
def doubleEta {W W' : SimplicialObject (SimplicialObject D)} (f : W ⟶ W') :
    doubleTotal L W' ⟶ doubleTotal L W :=
  HomologicalComplex₂.ProductTotal.map
    (((functor.{w}).mapHomologicalComplex (ComplexShape.up ℕ)).map (tripleMap f))

/-- Vbis.3.1.4: a map of double simplicial objects that is an equivalence for descent on each row
`W_n → W'_n` is an equivalence for descent. -/
theorem quasiIso_doubleEta {W W' : SimplicialObject (SimplicialObject D)} (f : W ⟶ W')
    (h : ∀ n : ℕ, IsDescentEquivalence L (f.app (op (SimplexCategory.mk n)))) :
    QuasiIso (doubleEta (L := L) f) :=
  quasiIso_map _ h

/-- The two orders of the directions give isomorphic total complexes. -/
def doubleTotalFlipIso (W : SimplicialObject (SimplicialObject D)) :
    doubleTotal L W ≅ (inner (tripleCochains L W).flip).productTotal :=
  flipIso (tripleCochains L W)

/-! ### Augmented double simplicial objects -/

section Augmented

variable {L} {S : D} (W : SimplicialObject (SimplicialObject D))
  (a : W ⟶ (SimplicialObject.const (SimplicialObject D)).obj ((SimplicialObject.const D).obj S))

/-- The row `W_n → S`, as an augmented simplicial object. -/
def rowAug (n : ℕ) : SimplicialObject.Augmented D :=
  ⟨W.obj (op (SimplexCategory.mk n)), S, a.app (op (SimplexCategory.mk n))⟩

/-- The map `L(S) → Tot L(X_•)` is compatible with maps over `S` (the triangle of Vbis.3.1.1). -/
theorem toTotal_comp_face {X X' : SimplicialObject D} (a : X ⟶ (SimplicialObject.const D).obj S)
    (a' : X' ⟶ (SimplicialObject.const D).obj S) (f : X ⟶ X') (h : f ≫ a' = a) :
    toTotal L (⟨X', S, a'⟩ : SimplicialObject.Augmented D) ≫ eta f =
      toTotal L (⟨X, S, a⟩ : SimplicialObject.Augmented D) := by
  have e : L.map (a'.app (op (SimplexCategory.mk 0))).op ≫
      ((cochainsFunctor L).map f.op).f 0 = L.map (a.app (op (SimplexCategory.mk 0))).op := by
    refine (L.map_comp _ _).symm.trans (congrArg (fun t => L.map (Quiver.Hom.op t)) ?_)
    exact congrArg (fun t => t.app (op (SimplexCategory.mk 0))) h
  have w' : (L.map (a'.app (op (SimplexCategory.mk 0))).op ≫
      ((cochainsFunctor L).map f.op).f 0) ≫ (cochains L X).d 0 1 = 0 := by
    rw [e]
    exact (congrArg (fun t => L.map (a.app (op (SimplexCategory.mk 0))).op ≫ t)
      (cochains_d L X 0)).trans (augmentation_comp_faceSum L ⟨X, S, a⟩)
  refine (toProductTotal_comp_map _ _ _ w').trans ?_
  unfold toTotal
  congr 1

/-- The maps `L(S) → Tot L(W_n)` of the rows, as a map from the constant double complex. -/
def rowMap : cochains L ((SimplicialObject.const D).obj S) ⟶ inner (tripleCochains L W) where
  f n := toTotal L (rowAug W a n)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    have h₁ : (inner (tripleCochains L W)).d i (i + 1) =
        ∑ k : Fin (i + 2), (-1 : ℤ) ^ (k : ℕ) • eta (L := L) (W.δ k) := by
      have h : (tripleCochains L W).d i (i + 1) = faceSum (cochainsFunctor L) W i :=
        CochainComplex.of_d
          (fun n => (cochainsFunctor L).obj (op (W.obj (op (SimplexCategory.mk n)))))
          (faceSum (cochainsFunctor L) W) i
      refine (congrArg (functor.{w}).map h).trans ?_
      refine ((functor.{w}).map_sum _ _).trans ?_
      exact Finset.sum_congr rfl fun k _ => (functor.{w}).map_zsmul
    have h₂ : (cochains L ((SimplicialObject.const D).obj S)).d i (i + 1) =
        ∑ k : Fin (i + 2), (-1 : ℤ) ^ (k : ℕ) • 𝟙 (L.obj (op S)) := by
      refine (cochains_d L _ i).trans ?_
      exact Finset.sum_congr rfl fun k _ => congrArg _ (L.map_id (op S))
    refine (congrArg (fun t => toTotal L (rowAug W a i) ≫ t) h₁).trans
      (Eq.trans ?_ (congrArg (fun t => t ≫ toTotal L (rowAug W a (i + 1))) h₂).symm)
    refine (Preadditive.comp_sum _ _ _).trans (Eq.trans ?_ (Preadditive.sum_comp _ _ _).symm)
    refine Finset.sum_congr rfl fun k _ => ?_
    refine (Preadditive.comp_zsmul _ _ _).trans (Eq.trans ?_ (Preadditive.zsmul_comp _ _ _).symm)
    refine congrArg _ (Eq.trans ?_ (Category.id_comp _).symm)
    refine toTotal_comp_face _ _ (W.δ k) ?_
    exact (a.naturality (SimplexCategory.δ k).op).trans (Category.comp_id _)

/-- The map from `L(S)` to the total complex of the constant simplicial object. -/
def toConstTotal (L : Dᵒᵖ ⥤ CochainComplex AddCommGrpCat.{w} ℤ) (S : D) :
    L.obj (op S) ⟶ totalComplex L ((SimplicialObject.const D).obj S) :=
  toTotal L (SimplicialObject.Augmented.const.obj S)

theorem quasiIso_toConstTotal (S : D) : QuasiIso (toConstTotal L S) :=
  (hasDescent_iff_quasiIso L _).1 (hasDescent_of_extraDegeneracy
    (SimplicialObject.Augmented.ExtraDegeneracy.const S))

/-- The map `L(S) → Tot L(W)` for an augmented double simplicial object `W → S`. -/
def toDoubleTotal : L.obj (op S) ⟶ doubleTotal L W :=
  toConstTotal L S ≫ HomologicalComplex₂.ProductTotal.map (rowMap W a)

/-- Vbis.3.1.6: if each row `W_n → S` is of descent for `L`, so is `W → S`: the map from `L(S)` to the
total complex of `W` is a quasi-isomorphism. -/
theorem quasiIso_toDoubleTotal (h : ∀ n, HasDescent L (rowAug W a n)) :
    QuasiIso (toDoubleTotal (L := L) W a) := by
  have h₁ := quasiIso_toConstTotal (L := L) S
  have h₂ : QuasiIso (HomologicalComplex₂.ProductTotal.map (rowMap (L := L) W a)) :=
    quasiIso_map _ fun n => (hasDescent_iff_quasiIso L _).1 (h n)
  exact quasiIso_comp (toConstTotal L S) (HomologicalComplex₂.ProductTotal.map (rowMap W a))

/-- Vbis.3.1.7, one direction: if `X → S` is of descent, so is the double simplicial object
`(n, m) ↦ X_m`. -/
theorem quasiIso_toDoubleTotal_const {X : SimplicialObject D}
    (b : X ⟶ (SimplicialObject.const D).obj S)
    (h : HasDescent L (⟨X, S, b⟩ : SimplicialObject.Augmented D)) :
    QuasiIso (toDoubleTotal (L := L) ((SimplicialObject.const (SimplicialObject D)).obj X)
      ((SimplicialObject.const (SimplicialObject D)).map b)) :=
  quasiIso_toDoubleTotal _ _ fun _ => h

end Augmented

end SGA.SGA4.ExposeVbis
