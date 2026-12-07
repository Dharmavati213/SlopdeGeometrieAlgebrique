/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicTopology.ExtraDegeneracy
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Sites.Sheafification
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Category.ModuleCat.Colimits

/-!
# Sums of copies of a sheaf, indexed by a presheaf of sets

Let `T` be a presheaf of sets and `F` a presheaf of modules on a site. Write `T ⊗ F` for the presheaf
`V ↦ ∐_{t ∈ T(V)} F(V)`.

* `copowerFunctor`: the functor `T ↦ T ⊗ F`;
* `copowerHomEquiv`: the maps `T ⊗ F → G`;
* `copowerAugmented`: the simplicial presheaf `n ↦ T^{n + 1} ⊗ F`, with its map to `F`;
* `quasiIso_sheafify_copowerAugmented`: if `T` is locally non-empty, this becomes a resolution of `F` after
  sheafification.

The proof: at an object `V` with an element `t₀ ∈ T(V)`, putting `t₀` in front of a sequence is an extra
degeneracy, so the complex is contractible there.
-/

universe t w v u v' u'

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology

namespace CategoryTheory

/-! ### Powers of a set, as a simplicial set -/

section Powers

/-- The simplicial set with `n`-simplices the sequences `(t₀, …, tₙ)` of elements of `S`. -/
@[simps]
def powersSimplicial (S : Type w) : SimplicialObject (Type w) where
  obj n := Fin (n.unop.len + 1) → S
  map f := ↾fun t i => t (f.unop.toOrderHom i)

/-- The same, with its map to a point. -/
def powersAugmented (S : Type w) : SimplicialObject.Augmented (Type w) where
  left := powersSimplicial S
  right := PUnit
  hom := { app := fun _ => ↾fun _ => PUnit.unit }

private theorem cons_succAbove_zero {S : Type w} {n : ℕ} (s₀ : S) (t : Fin (n + 1) → S) (i : Fin (n + 1)) :
    Fin.cons (α := fun _ => S) s₀ t (Fin.succAbove 0 i) = t i := by
  rw [Fin.succAbove_zero, Fin.cons_succ]

private theorem cons_succAbove_succ {S : Type w} {n : ℕ} (s₀ : S) (t : Fin (n + 2) → S) (i : Fin (n + 2))
    (j : Fin (n + 2)) : Fin.cons (α := fun _ => S) s₀ t (Fin.succAbove i.succ j) =
      Fin.cons (α := fun _ => S) s₀ (fun l => t (Fin.succAbove i l)) j := by
  cases j using Fin.cases with
  | zero => rw [Fin.succ_succAbove_zero, Fin.cons_zero, Fin.cons_zero]
  | succ j => rw [Fin.succ_succAbove_succ, Fin.cons_succ, Fin.cons_succ]

private theorem cons_predAbove_succ {S : Type w} {n : ℕ} (s₀ : S) (t : Fin (n + 1) → S) (i : Fin (n + 1))
    (j : Fin (n + 3)) : Fin.cons (α := fun _ => S) s₀ t (Fin.predAbove i.succ j) =
      Fin.cons (α := fun _ => S) s₀ (fun l => t (Fin.predAbove i l)) j := by
  cases j using Fin.cases with
  | zero => rw [Fin.predAbove_right_zero, Fin.cons_zero, Fin.cons_zero]
  | succ j => rw [Fin.succ_predAbove_succ, Fin.cons_succ, Fin.cons_succ]

/-- If `S` has an element, the simplicial set of sequences has an extra degeneracy: put this element in front
of each sequence. -/
def powersExtraDegeneracy (S : Type w) (s₀ : S) : (powersAugmented S).ExtraDegeneracy where
  s' := ↾fun _ _ => s₀
  s n := ↾fun t => Fin.cons (α := fun _ => S) s₀ t
  s'_comp_ε := by ext; rfl
  s₀_comp_δ₁ := by
    ext t
    refine funext fun (i : Fin 1) => ?_
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  s_comp_δ₀ n := by
    ext t
    refine funext fun (i : Fin (n + 1)) => ?_
    exact cons_succAbove_zero s₀ t i
  s_comp_δ n i := by
    ext t
    refine funext fun (j : Fin (n + 2)) => ?_
    exact cons_succAbove_succ s₀ t i j
  s_comp_σ n i := by
    ext t
    refine funext fun (j : Fin (n + 3)) => ?_
    exact cons_predAbove_succ s₀ t i j

end Powers

/-! ### Sums of copies of a presheaf -/

section Copower

variable {D : Type u} [Category.{v} D] {A : Type u'} [Category.{v'} A] [HasCoproducts.{w} A]

/-- For functors `T` and `F`, the functor `V ↦ ∐_{t ∈ T(V)} F(V)`, as a functor of `T`. -/
noncomputable def copowerFunctor (F : D ⥤ A) : (D ⥤ Type w) ⥤ (D ⥤ A) where
  obj T :=
    { obj := fun V => (sigmaConst.obj (F.obj V)).obj (T.obj V)
      map := fun {V W} f => (sigmaConst.map (F.map f)).app (T.obj V) ≫
        (sigmaConst.obj (F.obj W)).map (T.map f)
      map_id := fun V => by
        rw [F.map_id, T.map_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
        exact Category.comp_id _
      map_comp := fun {V W Z} f g => by
        rw [F.map_comp, T.map_comp, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
          NatTrans.comp_app, Category.assoc, Category.assoc, NatTrans.naturality_assoc] }
  map τ :=
    { app := fun V => (sigmaConst.obj (F.obj V)).map (τ.app V)
      naturality := fun {V W} f => by
        show (_ ≫ _) ≫ _ = _ ≫ _ ≫ _
        rw [Category.assoc, ← CategoryTheory.Functor.map_comp, τ.naturality, CategoryTheory.Functor.map_comp,
          NatTrans.naturality_assoc] }
  map_id T := NatTrans.ext (funext fun V => CategoryTheory.Functor.map_id (sigmaConst.obj (F.obj V)) _)
  map_comp τ τ' := NatTrans.ext (funext fun V =>
    CategoryTheory.Functor.map_comp (sigmaConst.obj (F.obj V)) (τ.app V) (τ'.app V))

variable (T : D ⥤ Type w) (F : D ⥤ A)

/-- The inclusion of the summand `t`. -/
noncomputable def copowerι (V : D) (t : T.obj V) : F.obj V ⟶ ((copowerFunctor F).obj T).obj V :=
  Sigma.ι (fun _ : T.obj V => F.obj V) t

variable {T F}

theorem copower_hom_ext {V : D} {X : A} {f g : ((copowerFunctor F).obj T).obj V ⟶ X}
    (h : ∀ t, copowerι T F V t ≫ f = copowerι T F V t ≫ g) : f = g :=
  Sigma.hom_ext _ _ h

@[reassoc]
theorem copowerι_map {V W : D} (f : V ⟶ W) (t : T.obj V) :
    copowerι T F V t ≫ ((copowerFunctor F).obj T).map f = F.map f ≫ copowerι T F W (T.map f t) := by
  show Sigma.ι (fun _ : T.obj V => F.obj V) t ≫ (Limits.Sigma.map fun _ => F.map f) ≫
    Limits.Sigma.map' (g := fun _ : T.obj W => F.obj W) (T.map f) (fun _ => 𝟙 (F.obj W)) = _
  rw [← Category.assoc, Sigma.ι_map, Category.assoc, Sigma.ι_comp_map', Category.id_comp]
  rfl

@[reassoc]
theorem copowerι_app {T' : D ⥤ Type w} (τ : T ⟶ T') (V : D) (t : T.obj V) :
    copowerι T F V t ≫ ((copowerFunctor F).map τ).app V = copowerι T' F V (τ.app V t) := by
  show Sigma.ι (fun _ : T.obj V => F.obj V) t ≫
    Limits.Sigma.map' (g := fun _ : T'.obj V => F.obj V) (τ.app V) (fun _ => 𝟙 (F.obj V)) = _
  rw [Sigma.ι_comp_map', Category.id_comp]
  rfl

/-- A map out of the sum, given by one map for each summand. -/
noncomputable def copowerDesc {V : D} {X : A} (φ : T.obj V → (F.obj V ⟶ X)) :
    ((copowerFunctor F).obj T).obj V ⟶ X :=
  Sigma.desc φ

@[reassoc (attr := simp)]
theorem copowerι_desc {V : D} {X : A} (φ : T.obj V → (F.obj V ⟶ X)) (t : T.obj V) :
    copowerι T F V t ≫ copowerDesc φ = φ t :=
  Sigma.ι_desc _ _

/-- A map out of `V ↦ ∐_{T(V)} F(V)` is a family of maps `F(V) → G(V)`, one for each `t ∈ T(V)`,
compatible with the maps `V → W`. -/
noncomputable def copowerHomEquiv {G : D ⥤ A} : (((copowerFunctor F).obj T) ⟶ G) ≃
    { φ : ∀ V, T.obj V → (F.obj V ⟶ G.obj V) //
      ∀ {V W} (f : V ⟶ W) (t : T.obj V), F.map f ≫ φ W (T.map f t) = φ V t ≫ G.map f } where
  toFun α := ⟨fun V t => copowerι T F V t ≫ α.app V, fun f t => by
    rw [← copowerι_map_assoc, α.naturality, Category.assoc]⟩
  invFun φ :=
    { app := fun V => copowerDesc (φ.1 V)
      naturality := fun V W f => copower_hom_ext fun t => by
        rw [copowerι_map_assoc, copowerι_desc, φ.2, copowerι_desc_assoc] }
  left_inv α := NatTrans.ext (funext fun V => copower_hom_ext fun t => copowerι_desc _ _)
  right_inv φ := Subtype.ext (funext fun V => funext fun t => copowerι_desc _ _)

theorem copowerHomEquiv_apply {G : D ⥤ A} (α : ((copowerFunctor F).obj T) ⟶ G) (V : D) (t : T.obj V) :
    (copowerHomEquiv α).1 V t = copowerι T F V t ≫ α.app V := rfl

theorem copowerHomEquiv_comp {G G' : D ⥤ A} (α : ((copowerFunctor F).obj T) ⟶ G) (β : G ⟶ G') (V : D)
    (t : T.obj V) : (copowerHomEquiv (α ≫ β)).1 V t = (copowerHomEquiv α).1 V t ≫ β.app V :=
  (Category.assoc _ _ _).symm

variable (T F) in
/-- The sum of the identities, `∐_{T(V)} F(V) → F(V)`. -/
noncomputable def copowerSum : (copowerFunctor F).obj T ⟶ F :=
  copowerHomEquiv.symm ⟨fun _ _ => 𝟙 _, fun f t => by rw [Category.comp_id, Category.id_comp]⟩

@[reassoc (attr := simp)]
theorem copowerι_sum (V : D) (t : T.obj V) : copowerι T F V t ≫ (copowerSum T F).app V = 𝟙 _ :=
  Sigma.ι_desc _ _

/-! ### The augmented simplicial presheaf -/

variable (T F)

/-- The simplicial functor `n ↦ (V ↦ T(V)^{n + 1})`. -/
@[simps]
def powersFunctor : SimplicialObject (D ⥤ Type w) where
  obj n :=
    { obj := fun V => Fin (n.unop.len + 1) → T.obj V
      map := fun f => ↾fun t i => T.map f (t i)
      map_id := fun V => by
        ext t i
        exact congrArg (fun h => h (t i)) (congrArg ConcreteCategory.hom (T.map_id V))
      map_comp := fun f g => by
        ext t i
        exact congrArg (fun h => h (t i)) (congrArg ConcreteCategory.hom (T.map_comp f g)) }
  map f := { app := fun V => ↾fun t i => t (f.unop.toOrderHom i) }

/-- The simplicial functor `n ↦ (V ↦ ∐_{T(V)^{n + 1}} F(V))`, with its map to `F`. -/
noncomputable def copowerAugmented : SimplicialObject.Augmented (D ⥤ A) where
  left := powersFunctor T ⋙ copowerFunctor F
  right := F
  hom :=
    { app := fun n => copowerSum _ F
      naturality := fun n m f => by
        refine NatTrans.ext (funext fun V => ?_)
        refine copower_hom_ext fun t => ?_
        show copowerι _ F V t ≫ ((copowerFunctor F).map ((powersFunctor T).map f)).app V ≫
          (copowerSum _ F).app V = copowerι _ F V t ≫ (copowerSum _ F).app V ≫ 𝟙 _
        rw [copowerι_app_assoc, copowerι_sum, copowerι_sum_assoc] }

/-- At an object `V` where `T(V)` has an element, this augmented simplicial object has an extra degeneracy. -/
noncomputable def copowerExtraDegeneracy (V : D) (t₀ : T.obj V) :
    (((SimplicialObject.Augmented.whiskering _ _).obj ((evaluation D A).obj V)).obj
      (copowerAugmented T F)).ExtraDegeneracy where
  s' := copowerι _ F V (fun _ => t₀)
  s n := (sigmaConst.obj (F.obj V)).map ((powersExtraDegeneracy (T.obj V) t₀).s n)
  s'_comp_ε := (congrArg (copowerι ((powersFunctor T).obj (op ⦋0⦌)) F V (fun _ => t₀) ≫ ·)
    (Category.comp_id _)).trans (copowerι_sum _ _)
  s₀_comp_δ₁ := by
    refine (CategoryTheory.Functor.map_comp (sigmaConst.obj (F.obj V)) _ _).symm.trans ?_
    refine (congrArg (sigmaConst.obj (F.obj V)).map
      ((powersExtraDegeneracy (T.obj V) t₀).s₀_comp_δ₁)).trans ?_
    refine copower_hom_ext (T := (powersFunctor T).obj (op ⦋0⦌)) fun t => ?_
    refine (Sigma.ι_comp_map' _ _ _).trans ?_
    refine (Category.id_comp _).trans ?_
    symm
    refine (congrArg (copowerι ((powersFunctor T).obj (op ⦋0⦌)) F V t ≫ ·)
      (congrArg (· ≫ copowerι ((powersFunctor T).obj (op ⦋0⦌)) F V (fun _ => t₀)) (Category.comp_id _))).trans ?_
    exact copowerι_sum_assoc _ _ _
  s_comp_δ₀ n := by
    refine (CategoryTheory.Functor.map_comp (sigmaConst.obj (F.obj V)) _ _).symm.trans ?_
    exact (congrArg (sigmaConst.obj (F.obj V)).map
      ((powersExtraDegeneracy (T.obj V) t₀).s_comp_δ₀ n)).trans (CategoryTheory.Functor.map_id _ _)
  s_comp_δ n i := by
    refine (CategoryTheory.Functor.map_comp (sigmaConst.obj (F.obj V)) _ _).symm.trans ?_
    exact (congrArg (sigmaConst.obj (F.obj V)).map
      ((powersExtraDegeneracy (T.obj V) t₀).s_comp_δ n i)).trans (CategoryTheory.Functor.map_comp _ _ _)
  s_comp_σ n i := by
    refine (CategoryTheory.Functor.map_comp (sigmaConst.obj (F.obj V)) _ _).symm.trans ?_
    exact (congrArg (sigmaConst.obj (F.obj V)).map
      ((powersExtraDegeneracy (T.obj V) t₀).s_comp_σ n i)).trans (CategoryTheory.Functor.map_comp _ _ _)

end Copower

/-! ### The augmentation of the alternating complex -/

/-- The augmentation of the alternating complex in degree `0`. -/
theorem ε_app_f_zero {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
    (X : SimplicialObject.Augmented C) :
    (AlternatingFaceMapComplex.ε.app X).f 0 =
      X.hom.app (op ⦋0⦌) ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 X.right).inv := by
  simp [AlternatingFaceMapComplex.ε, ChainComplex.toSingle₀Equiv]

private theorem map_comp_inv_comp_map_hom {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {X Y Z : C} (a : X ⟶ Y) (i : Z ≅ Y) {W : D} (b : F.obj Y ⟶ W) :
    F.map (a ≫ i.inv) ≫ F.map i.hom ≫ b = F.map a ≫ b := by
  rw [← Category.assoc, ← F.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The augmentation of the alternating complex commutes with additive functors. -/
theorem mapHomologicalComplex_map_ε {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] [HasZeroObject C] [HasZeroObject D] (F : C ⥤ D) [F.Additive]
    (X : SimplicialObject.Augmented C) :
    (F.mapHomologicalComplex (ComplexShape.down ℕ)).map (AlternatingFaceMapComplex.ε.app X) ≫
        (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.down ℕ) 0).hom.app X.right =
      (alternatingFaceMapComplexCompMapHomologicalComplexIso F).hom.app X.left ≫
        AlternatingFaceMapComplex.ε.app
          (((SimplicialObject.Augmented.whiskering C D).obj F).obj X) := by
  apply HomologicalComplex.to_single_hom_ext
  let Y := ((SimplicialObject.Augmented.whiskering C D).obj F).obj X
  have h1 : F.map ((AlternatingFaceMapComplex.ε.app X).f 0) ≫
      ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.down ℕ) 0).hom.app X.right).f 0 =
      F.map (X.hom.app (op ⦋0⦌)) ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (F.obj X.right)).inv := by
    rw [ε_app_f_zero, HomologicalComplex.singleMapHomologicalComplex_hom_app_self]
    exact map_comp_inv_comp_map_hom F _ (HomologicalComplex.singleObjXSelf _ 0 X.right) _
  have h2 : (AlternatingFaceMapComplex.ε.app Y).f 0 = F.map (X.hom.app (op ⦋0⦌)) ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (F.obj X.right)).inv := by
    rw [ε_app_f_zero]
    exact congrArg (· ≫ _) (Category.comp_id _)
  refine (HomologicalComplex.comp_f _ _ _).trans (h1.trans ?_)
  exact h2.symm.trans (Category.id_comp _).symm

/-- The augmentation of the alternating complex stays a quasi-isomorphism, or not, when an additive functor
is applied before or after the complex is formed. -/
theorem quasiIso_map_ε_iff {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [Abelian D] [HasZeroObject C] (F : C ⥤ D) [F.Additive] (X : SimplicialObject.Augmented C) :
    QuasiIso ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map (AlternatingFaceMapComplex.ε.app X)) ↔
      QuasiIso (AlternatingFaceMapComplex.ε.app
        (((SimplicialObject.Augmented.whiskering C D).obj F).obj X)) :=
  quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk
    ((alternatingFaceMapComplexCompMapHomologicalComplexIso F).app X.left)
    ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.down ℕ) 0).app X.right)
    (mapHomologicalComplex_map_ε F X).symm)

/-! ### Sheafification -/

section Sheafification

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {Λ : Type*} [Ring Λ]
  [HasSheafify J (ModuleCat.{w} Λ)] [J.WEqualsLocallyBijective (ModuleCat.{w} Λ)]

/-- A map of presheaves that is an isomorphism on a covering of each object becomes an isomorphism after
sheafification. -/
theorem isIso_presheafToSheaf_map_of_covering {P Q : Cᵒᵖ ⥤ ModuleCat.{w} Λ} (f : P ⟶ Q)
    (hf : ∀ V : C, ∃ R ∈ J V, ∀ ⦃V' : C⦄ (g : V' ⟶ V), R g → IsIso (f.app (op V'))) :
    IsIso ((presheafToSheaf J (ModuleCat.{w} Λ)).map f) := by
  rw [← J.W_iff, J.W_iff_isLocallyBijective]
  refine ⟨⟨fun {V} x y hxy => ?_⟩, ⟨fun {V} s => ?_⟩⟩
  · obtain ⟨R, hR, h⟩ := hf V.unop
    refine J.superset_covering (fun V' g hg => ?_) hR
    have := h g hg
    have h1 : f.app (op V') (P.map g.op x) = f.app (op V') (P.map g.op y) := by
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, f.naturality,
        ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hxy]
    exact (ConcreteCategory.bijective_of_isIso (f.app (op V'))).1 h1
  · obtain ⟨R, hR, h⟩ := hf V
    refine J.superset_covering (fun V' g hg => ?_) hR
    have := h g hg
    exact (ConcreteCategory.bijective_of_isIso (f.app (op V'))).2 _

/-- A map of complexes of presheaves that is a quasi-isomorphism on a covering of each object becomes a
quasi-isomorphism after sheafification. -/
theorem quasiIso_presheafToSheaf_map_of_covering {ι : Type*} {c : ComplexShape ι}
    {K L : HomologicalComplex (Cᵒᵖ ⥤ ModuleCat.{w} Λ) c} (f : K ⟶ L)
    (hf : ∀ V : C, ∃ R ∈ J V, ∀ ⦃V' : C⦄ (g : V' ⟶ V), R g →
      QuasiIso ((((evaluation Cᵒᵖ (ModuleCat.{w} Λ)).obj (op V')).mapHomologicalComplex c).map f)) :
    QuasiIso (((presheafToSheaf J (ModuleCat.{w} Λ)).mapHomologicalComplex c).map f) := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have h1 : IsIso ((presheafToSheaf J (ModuleCat.{w} Λ)).map (HomologicalComplex.homologyMap f i)) := by
    refine isIso_presheafToSheaf_map_of_covering J _ fun V => ?_
    obtain ⟨R, hR, h⟩ := hf V
    refine ⟨R, hR, fun V' g hg => ?_⟩
    have := h g hg
    have h2 : IsIso (HomologicalComplex.homologyMap
      ((((evaluation Cᵒᵖ (ModuleCat.{w} Λ)).obj (op V')).mapHomologicalComplex c).map f) i) := inferInstance
    have h3 := ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor _ c i).map f) ((evaluation Cᵒᵖ (ModuleCat.{w} Λ)).obj (op V'))
    have h4 : IsIso (ShortComplex.homologyMap (((evaluation Cᵒᵖ (ModuleCat.{w} Λ)).obj (op V')).mapShortComplex.map
      ((HomologicalComplex.shortComplexFunctor _ c i).map f))) := h2
    have h5 : IsIso (((evaluation Cᵒᵖ (ModuleCat.{w} Λ)).obj (op V')).map (ShortComplex.homologyMap
        ((HomologicalComplex.shortComplexFunctor _ c i).map f))) := by
      rw [← isIso_comp_left_iff (ShortComplex.mapHomologyIso _ _).hom, ← h3]
      infer_instance
    exact h5
  have h3 := ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor _ c i).map f) (presheafToSheaf J (ModuleCat.{w} Λ))
  have h5 : IsIso (ShortComplex.homologyMap ((presheafToSheaf J (ModuleCat.{w} Λ)).mapShortComplex.map
      ((HomologicalComplex.shortComplexFunctor _ c i).map f))) := by
    rw [← isIso_comp_right_iff _ (ShortComplex.mapHomologyIso _ _).hom, h3]
    have : IsIso ((presheafToSheaf J (ModuleCat.{w} Λ)).map (ShortComplex.homologyMap
      ((HomologicalComplex.shortComplexFunctor _ c i).map f))) := h1
    infer_instance
  exact h5

/-- A presheaf of sets `T` is locally non-empty if every object is covered by objects `V` with an element in
`T(V)`. -/
def LocallyNonempty (T : Cᵒᵖ ⥤ Type t) : Prop :=
  ∀ V : C, ∃ R ∈ J V, ∀ ⦃V' : C⦄ (g : V' ⟶ V), R g → Nonempty (T.obj (op V'))

/-- Let `T` be a presheaf of sets that is locally non-empty, and `F` a presheaf of modules. The augmented
simplicial presheaf `n ↦ (V ↦ ∐_{T(V)^{n + 1}} F(V))` gives a resolution of the sheaf associated to `F`, after
sheafification. -/
theorem quasiIso_sheafify_copowerAugmented [HasCoproducts.{t} (ModuleCat.{w} Λ)] (T : Cᵒᵖ ⥤ Type t)
    (hT : LocallyNonempty J T) (F : Cᵒᵖ ⥤ ModuleCat.{w} Λ) :
    QuasiIso (AlternatingFaceMapComplex.ε.app (((SimplicialObject.Augmented.whiskering _ _).obj
      (presheafToSheaf J (ModuleCat.{w} Λ))).obj (copowerAugmented T F))) := by
  rw [← quasiIso_map_ε_iff]
  refine quasiIso_presheafToSheaf_map_of_covering J _ fun V => ?_
  obtain ⟨R, hR, h⟩ := hT V
  refine ⟨R, hR, fun V' g hg => ?_⟩
  obtain ⟨t₀⟩ := h g hg
  rw [quasiIso_map_ε_iff]
  exact (copowerExtraDegeneracy T F (op V') t₀).homotopyEquiv.quasiIso_hom

end Sheafification

end CategoryTheory
