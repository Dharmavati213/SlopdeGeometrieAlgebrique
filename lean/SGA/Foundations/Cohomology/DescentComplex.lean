/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.ProductTotal
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.AlgebraicTopology.ExtraDegeneracy
import Mathlib.AlgebraicTopology.CechNerve

/-!
# Descent for a presheaf of complexes

Let `L` be a presheaf of complexes of abelian groups on a category `D`, and let `A : X_• → S` be an
augmented simplicial object of `D`. We form the complex

`0 → L(S) → L(X_0) → L(X_1) → ⋯`

of complexes (`augCochains L A`). We say that `L` satisfies descent for `A` (`HasDescent L A`) when
its total complex is acyclic. Equivalently, `L(S) → Tot L(X_•)` is a quasi-isomorphism
(`hasDescent_iff_quasiIso`).

* `HasDescent` depends only on `A` and `L` up to isomorphism, and on `L` up to quasi-isomorphism.
* It holds when `A` has an extra degeneracy (for example, a Čech nerve of a map with a section).
* `hasDescent_of_bifunctor`: the comparison of two augmented simplicial objects through a double
  one.
-/

universe w v v' u u' v₁ u₁ v₂ u₂

open CategoryTheory Limits Opposite HomologicalComplex₂ HomologicalComplex₂.ProductTotal

namespace CategoryTheory.CohomologicalDescent

section Complex

variable {D : Type u} [Category.{v} D] {𝒜 : Type u'} [Category.{v'} 𝒜] [Preadditive 𝒜]
  (L : Dᵒᵖ ⥤ 𝒜) (X : SimplicialObject D) (A : SimplicialObject.Augmented D)

/-- The alternating sum of the faces `L(X_n) → L(X_{n+1})`. -/
def faceSum (n : ℕ) : L.obj (op (X.obj (op (SimplexCategory.mk n)))) ⟶
    L.obj (op (X.obj (op (SimplexCategory.mk (n + 1))))) :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • L.map (X.δ i).op

theorem faceSum_comp (n : ℕ) : faceSum L X n ≫ faceSum L X (n + 1) = 0 :=
  AlgebraicTopology.AlternatingCofaceMapComplex.d_squared (X.rightOp ⋙ L) n

/-- The complex `L(X_0) → L(X_1) → ⋯` of a simplicial object. -/
def cochains : CochainComplex 𝒜 ℕ :=
  CochainComplex.of (fun n => L.obj (op (X.obj (op (SimplexCategory.mk n))))) (faceSum L X)
    (faceSum_comp L X)

theorem cochains_eq : cochains L X =
    (AlgebraicTopology.alternatingCofaceMapComplex 𝒜).obj (X.rightOp ⋙ L) := rfl

theorem augmentation_comp_faceSum :
    L.map (A.hom.app (op (SimplexCategory.mk 0))).op ≫ faceSum L A.left 0 = 0 := by
  have h (i : Fin 2) : A.left.δ i ≫ A.hom.app (op (SimplexCategory.mk 0)) =
      A.hom.app (op (SimplexCategory.mk 1)) := by
    simp [SimplicialObject.δ]
  have h' (i : Fin 2) : L.map (A.hom.app (op (SimplexCategory.mk 0))).op ≫ L.map (A.left.δ i).op =
      L.map (A.hom.app (op (SimplexCategory.mk 1))).op := by
    rw [← L.map_comp, ← op_comp, h]
  rw [faceSum, Fin.sum_univ_two, Preadditive.comp_add, Preadditive.comp_zsmul,
    Preadditive.comp_zsmul, h', h']
  simp

theorem naturality_faceSum {L L' : Dᵒᵖ ⥤ 𝒜} (φ : L ⟶ L') (n : ℕ) :
    faceSum L X n ≫ φ.app _ = φ.app _ ≫ faceSum L' X n := by
  rw [faceSum, faceSum, Preadditive.comp_sum, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun k _ => by
    rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, φ.naturality]

theorem map_faceSum {X Y : SimplicialObject D} (f : X ⟶ Y) (n : ℕ) :
    faceSum L Y n ≫ L.map (f.app _).op = L.map (f.app _).op ≫ faceSum L X n := by
  rw [faceSum, faceSum, Preadditive.comp_sum, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun k _ => by
    rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, ← L.map_comp, ← L.map_comp, ← op_comp,
      ← op_comp]
    congr 3
    exact (f.naturality _).symm

/-- The terms `L(S)`, `L(X_0)`, `L(X_1)`, …. -/
def augX : ℕ → 𝒜
  | 0 => L.obj (op A.right)
  | n + 1 => L.obj (op (A.left.obj (op (SimplexCategory.mk n))))

/-- The differentials of `L(S) → L(X_0) → L(X_1) → ⋯`. -/
def augD : ∀ n : ℕ, augX L A n ⟶ augX L A (n + 1)
  | 0 => L.map (A.hom.app (op (SimplexCategory.mk 0))).op
  | n + 1 => faceSum L A.left n

theorem augD_comp (n : ℕ) : augD L A n ≫ augD L A (n + 1) = 0 := by
  rcases n with _ | n
  · exact augmentation_comp_faceSum L A
  · exact faceSum_comp L A.left n

/-- The complex `L(S) → L(X_0) → L(X_1) → ⋯` of an augmented simplicial object. -/
def augCochains : CochainComplex 𝒜 ℕ :=
  CochainComplex.of (augX L A) (augD L A) (augD_comp L A)

theorem augCochains_d (n : ℕ) : (augCochains L A).d n (n + 1) = augD L A n :=
  CochainComplex.of_d (augX L A) (augD L A) n

/-- The components of the map given by a morphism of presheaves. -/
def augMapF {L L' : Dᵒᵖ ⥤ 𝒜} (φ : L ⟶ L') : ∀ n : ℕ, augX L A n ⟶ augX L' A n
  | 0 => φ.app _
  | _ + 1 => φ.app _

/-- `augCochains` is functorial in the presheaf. -/
def augMap {L L' : Dᵒᵖ ⥤ 𝒜} (φ : L ⟶ L') : augCochains L A ⟶ augCochains L' A where
  f := augMapF A φ
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    rw [augCochains_d, augCochains_d]
    rcases i with _ | i
    · exact (φ.naturality _).symm
    · exact (naturality_faceSum A.left φ i).symm

variable (𝒜) in
/-- `augCochains`, as a functor in the presheaf. -/
def augFunctor : (Dᵒᵖ ⥤ 𝒜) ⥤ CochainComplex 𝒜 ℕ where
  obj L := augCochains L A
  map φ := augMap A φ
  map_id L := by
    ext n
    rcases n with _ | n <;> rfl
  map_comp φ ψ := by
    ext n
    rcases n with _ | n <;> rfl

variable {A} in
/-- The components of the isomorphism given by an isomorphism of augmented simplicial objects. -/
def augIsoF {A' : SimplicialObject.Augmented D} (e : A ≅ A') : ∀ n : ℕ, augX L A n ≅ augX L A' n
  | 0 => L.mapIso (SimplicialObject.Augmented.point.mapIso e).symm.op
  | n + 1 => L.mapIso ((SimplicialObject.Augmented.drop.mapIso e).symm.app
      (op (SimplexCategory.mk n))).op

variable {A} in
/-- `augCochains` depends on the augmented simplicial object up to isomorphism. -/
def augIso {A' : SimplicialObject.Augmented D} (e : A ≅ A') :
    augCochains L A ≅ augCochains L A' :=
  HomologicalComplex.Hom.isoOfComponents (augIsoF L e) (by
    intro i j hij
    obtain rfl : i + 1 = j := hij
    rw [augCochains_d, augCochains_d]
    rcases i with _ | i
    · change L.map _ ≫ L.map _ = L.map _ ≫ L.map _
      rw [← L.map_comp, ← L.map_comp]
      exact congrArg (fun t => L.map (Quiver.Hom.op t))
        (congrArg (fun t => t.app (op (SimplexCategory.mk 0))) e.inv.w).symm
    · exact (map_faceSum L (SimplicialObject.Augmented.drop.map e.inv) i).symm)

/-- The image of an augmented simplicial object by a functor. -/
abbrev mapAug {D' : Type u₁} [Category.{v₁} D'] (G : D ⥤ D') : SimplicialObject.Augmented D' :=
  ((SimplicialObject.Augmented.whiskering D D').obj G).obj A

/-- `augCochains` of a composite `L ∘ G` is `augCochains L` of the image by `G`. -/
def augCompIso {D' : Type u₁} [Category.{v₁} D'] (G : D' ⥤ D)
    (A : SimplicialObject.Augmented D') :
    augCochains (G.op ⋙ L) A ≅ augCochains L (mapAug A G) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => match n with
    | 0 => Iso.refl _
    | _ + 1 => Iso.refl _) (by
    intro i j hij
    obtain rfl : i + 1 = j := hij
    rw [augCochains_d, augCochains_d]
    rcases i with _ | i
    · exact (Category.id_comp _).trans ((congrArg (fun t => L.map (Quiver.Hom.op t))
        (Category.comp_id _)).trans (Category.comp_id _).symm)
    · exact (Category.id_comp _).trans (Category.comp_id _).symm)

/-- Evaluation of `augCochains` through an additive functor. -/
def augPostIso {𝒜' : Type*} [Category 𝒜'] [Preadditive 𝒜'] (T : 𝒜 ⥤ 𝒜') [T.Additive] :
    (T.mapHomologicalComplex (ComplexShape.up ℕ)).obj (augCochains L A) ≅
      augCochains (L ⋙ T) A :=
  HomologicalComplex.Hom.isoOfComponents (fun n => match n with
    | 0 => Iso.refl _
    | _ + 1 => Iso.refl _) (by
    intro i j hij
    obtain rfl : i + 1 = j := hij
    rw [augCochains_d, Functor.mapHomologicalComplex_obj_d, augCochains_d]
    rcases i with _ | i
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
    · refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
      change faceSum (L ⋙ T) A.left i = T.map (faceSum L A.left i)
      rw [faceSum, faceSum, T.map_sum]
      exact Finset.sum_congr rfl fun k _ => (T.map_zsmul).symm)

end Complex

section Contraction

variable {K : DoubleComplex.{w}}

/-- A double complex with a contraction in the first direction has an acyclic total complex. -/
theorem acyclic_of_contraction (s : ∀ p, K.X (p + 1) ⟶ K.X p) (h₀ : K.d 0 1 ≫ s 0 = 𝟙 _)
    (h : ∀ p, K.d (p + 1) (p + 1 + 1) ≫ s (p + 1) + s p ≫ K.d p (p + 1) = 𝟙 _) :
    K.productTotal.Acyclic := by
  rw [acyclic_iff]
  intro n x hx
  have hx' (p : ℕ) (q : ℤ) (hq : ((p + 1 : ℕ) : ℤ) + q = n + 1 + 1) :
      (K.d p (p + 1)).f q (x ⟨(p, q), by push_cast at hq ⊢; omega⟩) =
        (-1 : ℤ) ^ p • (K.X (p + 1)).d (q - 1) q
          (x ⟨(p + 1, q - 1), by push_cast at hq ⊢; omega⟩) := by
    have e := (total_d_succ K (n + 1) x p q (q - 1) (by omega) hq (by push_cast at hq ⊢; omega)
      (by push_cast at hq ⊢; omega)).symm.trans (congrFun hx ⟨(p + 1, q), hq⟩)
    rw [neg_one_pow_succ_smul] at e
    exact sub_eq_zero.1 ((sub_eq_add_neg _ _).trans e)
  have hs (p : ℕ) (a b : ℤ) (z : (K.X (p + 1)).X a) :
      (K.X p).d a b ((s p).f a z) = (s p).f b ((K.X (p + 1)).d a b z) := by
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, (s p).comm]
  refine ⟨fun i => (s i.1.1).f i.1.2 (x ⟨(i.1.1 + 1, i.1.2), by
    have := i.2
    push_cast
    omega⟩), ?_⟩
  funext ⟨⟨p, q⟩, hpq⟩
  rcases p with _ | p
  · refine (total_d_zero K n _ q (q - 1) (by omega) hpq (by push_cast at hpq ⊢; omega)).trans ?_
    refine (hs 0 (q - 1) q _).trans ?_
    have e := hx' 0 q (by push_cast at hpq ⊢; omega)
    rw [pow_zero, one_smul] at e
    refine (congrArg ((s 0).f q) e).symm.trans ?_
    exact ConcreteCategory.congr_hom (congrArg (fun t => HomologicalComplex.Hom.f t q) h₀) _
  · refine (total_d_succ K n _ p q (q - 1) (by omega) hpq (by push_cast at hpq ⊢; omega)
      (by push_cast at hpq ⊢; omega)).trans ?_
    have e := hx' (p + 1) q (by push_cast at hpq ⊢; omega)
    refine (add_comm _ _).trans ?_
    refine Eq.trans (congrArg₂ (· + ·) ?_ rfl) (ConcreteCategory.congr_hom
      (congrArg (fun t => HomologicalComplex.Hom.f t q) (h p)) _)
    refine (congrArg _ (hs (p + 1) (q - 1) q _)).trans ?_
    refine Eq.trans ?_ (congrArg ((s (p + 1)).f q) e).symm
    exact (map_zsmul ((s (p + 1)).f q).hom _ _).symm

theorem toProductTotal_comp_map {K L : DoubleComplex.{w}} {M : CochainComplex AddCommGrpCat.{w} ℤ}
    (ε : M ⟶ K.X 0) (w : ε ≫ K.d 0 1 = 0) (φ : K ⟶ L) (w' : (ε ≫ φ.f 0) ≫ L.d 0 1 = 0) :
    toProductTotal ε w ≫ HomologicalComplex₂.ProductTotal.map φ =
      toProductTotal (ε ≫ φ.f 0) w' := by
  ext n x
  funext ⟨⟨p, q⟩, h⟩
  rcases p with _ | p
  · rfl
  · exact map_zero ((φ.f (p + 1)).f q).hom

end Contraction

section Descent

variable {D : Type u} [Category.{v} D] (L : Dᵒᵖ ⥤ CochainComplex AddCommGrpCat.{w} ℤ)
  (A : SimplicialObject.Augmented D)

/-- `L` satisfies descent for the augmented simplicial object `A : X_• → S`: the total complex of
`0 → L(S) → L(X_0) → L(X_1) → ⋯` is acyclic. -/
def HasDescent : Prop := (productTotal (augCochains L A)).Acyclic

/-- The map `L(S) → Tot L(X_•)`. -/
def toTotal : L.obj (op A.right) ⟶ productTotal (cochains L A.left) :=
  toProductTotal (K := cochains L A.left) (L.map (A.hom.app (op (SimplexCategory.mk 0))).op)
    ((congrArg (fun t => L.map (A.hom.app (op (SimplexCategory.mk 0))).op ≫ t)
      (CochainComplex.of_d (fun n => L.obj (op (A.left.obj (op (SimplexCategory.mk n)))))
        (faceSum L A.left) 0)).trans (augmentation_comp_faceSum L A))

/-- The complex `L(S) → L(X_0) → ⋯` without its first term. -/
def shiftIso : shift (augCochains L A) ≅ cochains L A.left :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j hij
    obtain rfl : i + 1 = j := hij
    rw [shift_d, augCochains_d]
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    exact CochainComplex.of_d (fun n => L.obj (op (A.left.obj (op (SimplexCategory.mk n)))))
      (faceSum L A.left) i)

/-- `L` satisfies descent for `X_• → S` iff `L(S) → Tot L(X_•)` is a quasi-isomorphism. -/
theorem hasDescent_iff_quasiIso : HasDescent L A ↔ QuasiIso (toTotal L A) := by
  have e : toTotal L A = toProductTotal (first (augCochains L A)) (first_comp_d _) ≫
      HomologicalComplex₂.ProductTotal.map (shiftIso L A).hom := by
    have w' : (first (augCochains L A) ≫ (shiftIso L A).hom.f 0) ≫
        (cochains L A.left).d 0 1 = 0 := by
      rw [Category.assoc, (shiftIso L A).hom.comm, ← Category.assoc, first_comp_d, zero_comp]
    refine Eq.trans ?_ (toProductTotal_comp_map _ _ _ w').symm
    have : first (augCochains L A) ≫ (shiftIso L A).hom.f 0 =
        L.map (A.hom.app (op (SimplexCategory.mk 0))).op :=
      (Category.comp_id _).trans (augCochains_d L A 0)
    unfold toTotal
    congr 1
  have : QuasiIso (HomologicalComplex₂.ProductTotal.map (shiftIso L A).hom) :=
    quasiIso_map _ fun p => by
      have : IsIso ((shiftIso L A).hom.f p) := inferInstance
      infer_instance
  rw [HasDescent, acyclic_iff_quasiIso, e]
  exact (quasiIso_iff_comp_right (toProductTotal (first (augCochains L A)) (first_comp_d _))
    (HomologicalComplex₂.ProductTotal.map (shiftIso L A).hom)).symm

variable {L A}

theorem hasDescent_iff_of_iso {A' : SimplicialObject.Augmented D} (e : A ≅ A') :
    HasDescent L A ↔ HasDescent L A' :=
  acyclic_iff_of_iso (augIso L e)

theorem hasDescent_iff_of_presheafIso {L' : Dᵒᵖ ⥤ CochainComplex AddCommGrpCat.{w} ℤ}
    (e : L ≅ L') : HasDescent L A ↔ HasDescent L' A :=
  acyclic_iff_of_iso ((augFunctor _ A).mapIso e)

/-- Descent only depends on the presheaf of complexes up to quasi-isomorphism. -/
theorem hasDescent_iff_of_quasiIso {L' : Dᵒᵖ ⥤ CochainComplex AddCommGrpCat.{w} ℤ} (φ : L ⟶ L')
    (h : ∀ X, QuasiIso (φ.app X)) : HasDescent L A ↔ HasDescent L' A :=
  acyclic_iff_of_quasiIso (augMap A φ) fun p => by
    rcases p with _ | p <;> exact h _

theorem hasDescent_comp_iff {D' : Type u₁} [Category.{v₁} D'] (G : D' ⥤ D)
    (A : SimplicialObject.Augmented D') : HasDescent (G.op ⋙ L) A ↔ HasDescent L (mapAug A G) :=
  acyclic_iff_of_iso (augCompIso L G A)

/-- The contraction given by an extra degeneracy. -/
def contraction (L : Dᵒᵖ ⥤ CochainComplex AddCommGrpCat.{w} ℤ)
    (ed : SimplicialObject.Augmented.ExtraDegeneracy A) :
    ∀ p, augX L A (p + 1) ⟶ augX L A p
  | 0 => L.map ed.s'.op
  | p + 1 => L.map (ed.s p).op

/-- Descent holds for an augmented simplicial object with an extra degeneracy. -/
theorem hasDescent_of_extraDegeneracy (ed : SimplicialObject.Augmented.ExtraDegeneracy A) :
    HasDescent L A := by
  refine acyclic_of_contraction (K := augCochains L A) (contraction L ed) ?_ fun p => ?_
  · rw [augCochains_d]
    change L.map _ ≫ L.map _ = 𝟙 (L.obj _)
    rw [← L.map_comp, ← op_comp, ed.s'_comp_ε]
    exact L.map_id _
  · rw [augCochains_d, augCochains_d]
    rcases p with _ | p
    · change faceSum L A.left 0 ≫ L.map _ + L.map _ ≫ L.map _ = 𝟙 (L.obj _)
      rw [faceSum, Fin.sum_univ_two, Preadditive.add_comp, Preadditive.zsmul_comp,
        Preadditive.zsmul_comp, ← L.map_comp, ← L.map_comp, ← L.map_comp, ← op_comp, ← op_comp,
        ← op_comp, ed.s_comp_δ₀, ed.s₀_comp_δ₁]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, op_id,
        CategoryTheory.Functor.map_id]
      exact neg_add_cancel_right _ _
    · change faceSum L A.left (p + 1) ≫ L.map _ + L.map _ ≫ faceSum L A.left p = 𝟙 (L.obj _)
      rw [faceSum, faceSum, Fin.sum_univ_succ, Preadditive.add_comp, Preadditive.sum_comp,
        Preadditive.comp_sum, Preadditive.zsmul_comp, ← L.map_comp, ← op_comp, ed.s_comp_δ₀]
      have (i : Fin (p + 2)) : ((-1 : ℤ) ^ ((i.succ : Fin (p + 3)) : ℕ) •
          L.map (A.left.δ i.succ).op) ≫ L.map (ed.s (p + 1)).op =
          -(L.map (ed.s p).op ≫ ((-1 : ℤ) ^ (i : ℕ) • L.map (A.left.δ i).op)) := by
        rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, ← L.map_comp, ← L.map_comp, ← op_comp,
          ← op_comp, ed.s_comp_δ, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
      rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_neg_distrib, Fin.val_zero, pow_zero,
        one_smul, op_id, L.map_id]
      exact neg_add_cancel_right _ _

/-- **Comparison of two augmented simplicial objects.** Let `F(x, y)` be a presheaf of complexes in
two variables, `X → S` and `Y → T` augmented simplicial objects. Assume descent along `Y` for
`F(S, -)` and each `F(X_n, -)`, and descent along `X` for each `F(-, Y_n)`. Then there is descent
along `X` for `F(-, T)`. -/
theorem hasDescent_of_bifunctor {D₁ : Type u₁} [Category.{v₁} D₁] {D₂ : Type u₂}
    [Category.{v₂} D₂] (F : D₁ᵒᵖ ⥤ D₂ᵒᵖ ⥤ CochainComplex AddCommGrpCat.{w} ℤ)
    (X : SimplicialObject.Augmented D₁) (Y : SimplicialObject.Augmented D₂)
    (h₀ : HasDescent (F.obj (op X.right)) Y)
    (h₁ : ∀ n : ℕ, HasDescent (F.obj (op (X.left.obj (op (SimplexCategory.mk n))))) Y)
    (h₂ : ∀ n : ℕ, HasDescent (F.flip.obj (op (Y.left.obj (op (SimplexCategory.mk n))))) X) :
    HasDescent (F.flip.obj (op Y.right)) X := by
  let E : TripleComplex.{w} := augCochains (F ⋙ augFunctor _ Y) X
  have e (q : ℕ) : E.flip.X q ≅ augCochains ((F ⋙ augFunctor _ Y) ⋙
      HomologicalComplex.eval _ _ q) X := augPostIso _ _ (HomologicalComplex.eval _ _ q)
  have e₀ : E.flip.X 0 ≅ augCochains (F.flip.obj (op Y.right)) X :=
    e 0 ≪≫ (augFunctor _ X).mapIso (NatIso.ofComponents (fun _ => Iso.refl _) (fun f =>
      (Category.comp_id _).trans (Category.id_comp _).symm))
  have e₁ (n : ℕ) : E.flip.X (n + 1) ≅
      augCochains (F.flip.obj (op (Y.left.obj (op (SimplexCategory.mk n))))) X :=
    e (n + 1) ≪≫ (augFunctor _ X).mapIso (NatIso.ofComponents (fun _ => Iso.refl _) (fun f =>
      (Category.comp_id _).trans (Category.id_comp _).symm))
  refine (acyclic_iff_of_iso e₀).1 (acyclic_flip_X_zero E (fun p => ?_) fun q => ?_)
  · rcases p with _ | p
    · exact h₀
    · exact h₁ p
  · exact (acyclic_iff_of_iso (e₁ q)).2 (h₂ q)

end Descent

end CategoryTheory.CohomologicalDescent
