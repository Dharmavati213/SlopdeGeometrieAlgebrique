/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.RepresentableGluing
import SGA.SGA3.ExposeX.ClassificationPrincipal

/-!
# Group schemes over a disjoint union

Let `W i` be a family of schemes, and `G i` a group scheme over `W i`, for every `i`.

* `sigmaPoints`: a morphism to a scheme over `∐ W i` is a family of morphisms over the `W i`.
* `exists_grp_sigma`: there is a group scheme over `∐ W i` whose base change to `W i` is isomorphic to `G i`, for every `i`.
* `exists_hom_sigma`: homomorphisms over the `W i` come from a homomorphism over `∐ W i`.
* `exists_iso_sigma`: isomorphisms over the `W i` come from an isomorphism over `∐ W i`.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX GroupScheme

namespace SGA.SGA3.ExposeX

variable {J : Type u} (W : J → Scheme.{u})

section Points

variable (X : ∀ i, Over (W i))

/-- The disjoint union of the `W i`-schemes `X i`, as a scheme over the disjoint union of the `W i`. -/
noncomputable abbrev sigmaOver : Over (∐ W) := Over.mk (Limits.Sigma.map fun i ↦ (X i).hom)

/-- The part over `W i` of the disjoint union. -/
noncomputable def sigmaOverIso (i : J) : (Over.pullback (Sigma.ι W i)).obj (sigmaOver W X) ≅ X i :=
  (Over.isoMk (Scheme.isPullback_sigmaι_sigmaMap (fun i ↦ (X i).hom) i).isoPullback
    (Scheme.isPullback_sigmaι_sigmaMap (fun i ↦ (X i).hom) i).isoPullback_hom_snd).symm

lemma sigmaOverIso_hom_left_ι (i : J) : (sigmaOverIso W X i).hom.left ≫ Sigma.ι (fun i ↦ (X i).left) i =
    pullback.fst (sigmaOver W X).hom (Sigma.ι W i) :=
  (Scheme.isPullback_sigmaι_sigmaMap (fun i ↦ (X i).hom) i).isoPullback_inv_fst

variable {W X} in
/-- The morphism over `W i` defined by a morphism over the disjoint union. -/
noncomputable def sigmaPart {T : Over (∐ W)} (φ : T ⟶ sigmaOver W X) (i : J) : (Over.pullback (Sigma.ι W i)).obj T ⟶ X i :=
  (Over.pullback (Sigma.ι W i)).map φ ≫ (sigmaOverIso W X i).hom

variable {W X} in
lemma sigmaPart_left_ι {T : Over (∐ W)} (φ : T ⟶ sigmaOver W X) (i : J) :
    (sigmaPart φ i).left ≫ Sigma.ι (fun i ↦ (X i).left) i = pullback.fst T.hom (Sigma.ι W i) ≫ φ.left := by
  rw [sigmaPart, Over.comp_left, Category.assoc, sigmaOverIso_hom_left_ι]
  exact (isPullback_pullback_map_left (Sigma.ι W i) φ).w.symm

variable {W X} in
lemma sigmaPart_comp {T T' : Over (∐ W)} (g : T' ⟶ T) (φ : T ⟶ sigmaOver W X) (i : J) :
    sigmaPart (g ≫ φ) i = (Over.pullback (Sigma.ι W i)).map g ≫ sigmaPart φ i := by
  rw [sigmaPart, sigmaPart, Functor.map_comp, Category.assoc]

/-- A morphism to the disjoint union of the `X i` is a family of morphisms over the `W i`. -/
theorem bijective_sigmaPart (T : Over (∐ W)) : Function.Bijective fun φ : T ⟶ sigmaOver W X ↦ sigmaPart φ := by
  constructor
  · intro φ ψ h
    ext1
    refine Scheme.Cover.hom_ext ((sigmaOpenCover W).pullback₁ T.hom) _ _ fun (i : J) ↦ ?_
    change pullback.fst T.hom (Sigma.ι W i) ≫ φ.left = pullback.fst T.hom (Sigma.ι W i) ≫ ψ.left
    rw [← sigmaPart_left_ι, ← sigmaPart_left_ι, show sigmaPart φ = sigmaPart ψ from h]
  · intro x
    obtain ⟨f, hf⟩ := exists_glue_sigma W T.hom (Y := ∐ fun i ↦ (X i).left)
      fun i ↦ (x i).left ≫ Sigma.ι (fun i ↦ (X i).left) i
    have hw : f ≫ (sigmaOver W X).hom = T.hom := by
      refine Scheme.Cover.hom_ext ((sigmaOpenCover W).pullback₁ T.hom) _ _ fun (i : J) ↦ ?_
      change pullback.fst T.hom (Sigma.ι W i) ≫ f ≫ Limits.Sigma.map (fun i ↦ (X i).hom) =
        pullback.fst T.hom (Sigma.ι W i) ≫ T.hom
      have h1 : (x i).left ≫ (X i).hom = pullback.snd T.hom (Sigma.ι W i) := Over.w (x i)
      rw [reassoc_of% (hf i), Sigma.ι_map, pullback.condition, reassoc_of% h1]
    refine ⟨Over.homMk f hw, funext fun i ↦ ?_⟩
    ext1
    rw [← cancel_mono (Sigma.ι (fun i ↦ (X i).left) i)]
    exact (sigmaPart_left_ι (Over.homMk f hw) i).trans (hf i)

end Points

section Group

variable (G : ∀ i, Grp (Over (W i)))

/-- The group functor of the disjoint union of the groups `G i`. -/
noncomputable def sigmaFunctor : (Over (∐ W))ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of (∀ i, (Over.pullback (Sigma.ι W i)).obj T.unop ⟶ (G i).X)
  map {T T'} g := GrpCat.ofHom
    { toFun x i := (Over.pullback (Sigma.ι W i)).map g.unop ≫ x i
      map_one' := funext fun i ↦ MonObj.comp_one _
      map_mul' x y := funext fun i ↦ MonObj.comp_mul _ _ _ }
  map_id T := GrpCat.hom_ext (MonoidHom.ext fun x ↦ funext fun i ↦ by
    change (Over.pullback (Sigma.ι W i)).map (𝟙 T.unop) ≫ x i = x i
    rw [CategoryTheory.Functor.map_id, Category.id_comp])
  map_comp {T T' T''} g g' := GrpCat.hom_ext (MonoidHom.ext fun x ↦ funext fun i ↦ by
    change (Over.pullback (Sigma.ι W i)).map (g'.unop ≫ g.unop) ≫ x i =
      (Over.pullback (Sigma.ι W i)).map g'.unop ≫ (Over.pullback (Sigma.ι W i)).map g.unop ≫ x i
    rw [Functor.map_comp, Category.assoc])

/-- The disjoint union of the schemes `G i` represents this functor. -/
noncomputable def sigmaRepresentableBy : (sigmaFunctor W G ⋙ forget GrpCat).RepresentableBy (sigmaOver W fun i ↦ (G i).X) where
  homEquiv {T} := Equiv.ofBijective (fun φ ↦ sigmaPart φ) (bijective_sigmaPart W (fun i ↦ (G i).X) T)
  homEquiv_comp f φ := funext fun i ↦ sigmaPart_comp f φ i

variable {W} in
/-- The unit of the adjunction between the base change to `W i` and the composition with `W i ⟶ ∐ W`. -/
noncomputable def sigmaUnit (i : J) (Y : Over (W i)) :
    Y ⟶ (Over.pullback (Sigma.ι W i)).obj ((Over.map (Sigma.ι W i)).obj Y) :=
  (Over.mapPullbackAdj (Sigma.ι W i)).unit.app Y

/-- Group schemes over the parts of a disjoint union define a group scheme over the disjoint union. -/
theorem exists_grp_sigma : ∃ A : Grp (Over (∐ W)), ∀ i, Nonempty ((GroupScheme.baseChange (Sigma.ι W i)).obj A ≅ G i) := by
  let X : Over (∐ W) := sigmaOver W fun i ↦ (G i).X
  let _ : GrpObj X := GrpObj.ofRepresentableBy X (sigmaFunctor W G) (sigmaRepresentableBy W G)
  let ρ : yonedaGrpObj X ≅ sigmaFunctor W G := yonedaGrpObjIsoOfRepresentableBy X (sigmaFunctor W G) (sigmaRepresentableBy W G)
  have hmul {T : Over (∐ W)} (x y : T ⟶ X) (i : J) : sigmaPart (x * y) i = sigmaPart x i * sigmaPart y i :=
    congrFun (map_mul (ρ.hom.app (op T)).hom x y) i
  refine ⟨Grp.mk X, fun i ↦ ?_⟩
  let κ : (Over.pullback (Sigma.ι W i)).obj X ≅ (G i).X := sigmaOverIso W (fun i ↦ (G i).X) i
  have key {Y : Over (W i)} (y : Y ⟶ (Over.pullback (Sigma.ι W i)).obj X) :
      y ≫ κ.hom = sigmaUnit i Y ≫ sigmaPart (pointsMulEquiv (Sigma.ι W i) X Y y) i := by
    have h1 : y = sigmaUnit i Y ≫ (Over.pullback (Sigma.ι W i)).map (pointsMulEquiv (Sigma.ι W i) X Y y) :=
      (((Over.mapPullbackAdj (Sigma.ι W i)).homEquiv Y X).apply_symm_apply y).symm.trans
        ((Over.mapPullbackAdj (Sigma.ι W i)).homEquiv_unit _ _ _)
    rw [sigmaPart, ← Category.assoc, ← h1]
  have hκ {Y : Over (W i)} (x y : Y ⟶ ((GroupScheme.baseChange (Sigma.ι W i)).obj (Grp.mk X)).X) :
      (x * y) ≫ κ.hom = (x ≫ κ.hom) * (y ≫ κ.hom) := by
    have h2 : pointsMulEquiv (Sigma.ι W i) X Y (x * y) =
      pointsMulEquiv (Sigma.ι W i) X Y x * pointsMulEquiv (Sigma.ι W i) X Y y := map_mul _ _ _
    refine (key (x * y)).trans ((congrArg (fun z ↦ sigmaUnit i Y ≫ sigmaPart z i) h2).trans ?_)
    rw [hmul, MonObj.comp_mul]
    exact congrArg₂ (· * ·) (key x).symm (key y).symm
  let ε : yonedaGrpObj ((GroupScheme.baseChange (Sigma.ι W i)).obj (Grp.mk X)).X ≅ yonedaGrpObj (G i).X :=
    NatIso.ofComponents (fun Y ↦ MulEquiv.toGrpIso
      { toFun := fun y : Y.unop ⟶ ((GroupScheme.baseChange (Sigma.ι W i)).obj (Grp.mk X)).X ↦ y ≫ κ.hom
        invFun := fun y ↦ y ≫ κ.inv
        left_inv := fun y ↦ (Category.assoc _ _ _).trans ((congrArg (y ≫ ·) κ.hom_inv_id).trans (Category.comp_id _))
        right_inv := fun y ↦ (Category.assoc _ _ _).trans ((congrArg (y ≫ ·) κ.inv_hom_id).trans (Category.comp_id _))
        map_mul' := hκ }) fun {Y Y'} g ↦ by
      ext y
      let y' : Y.unop ⟶ (Over.pullback (Sigma.ι W i)).obj X := y
      change (g.unop ≫ y') ≫ κ.hom = g.unop ≫ y' ≫ κ.hom
      exact Category.assoc _ _ _
  exact ⟨yonedaGrpFullyFaithful.preimageIso ε⟩

/-- Homomorphisms over the parts of a disjoint union come from a homomorphism over the disjoint union. -/
theorem exists_hom_sigma {A B : Grp (Over (∐ W))} (u : ∀ i, (GroupScheme.baseChange (Sigma.ι W i)).obj A ⟶
    (GroupScheme.baseChange (Sigma.ι W i)).obj B) : ∃ v : A ⟶ B, ∀ i, (GroupScheme.baseChange (Sigma.ι W i)).map v = u i := by
  let φ (i : J) : pullback A.X.hom (Sigma.ι W i) ⟶ B.X.left := (u i).hom.hom.left ≫ pullback.fst B.X.hom (Sigma.ι W i)
  have hε (i : J) : (u i).hom.hom.left ≫ pullback.snd B.X.hom (Sigma.ι W i) = pullback.snd A.X.hom (Sigma.ι W i) :=
    Over.w (u i).hom.hom
  obtain ⟨ψ, hψ⟩ := exists_glue_sigma W A.X.hom φ
  have hw : ψ ≫ B.X.hom = A.X.hom := by
    refine Scheme.Cover.hom_ext ((sigmaOpenCover W).pullback₁ A.X.hom) _ _ fun (i : J) ↦ ?_
    change pullback.fst A.X.hom (Sigma.ι W i) ≫ ψ ≫ B.X.hom = pullback.fst A.X.hom (Sigma.ι W i) ≫ A.X.hom
    rw [reassoc_of% (hψ i), pullback.condition]
    refine (Category.assoc _ _ _).trans ((congrArg ((u i).hom.hom.left ≫ ·) pullback.condition).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ Sigma.ι W i) (hε i))
  let w : A.X ⟶ B.X := Over.homMk ψ hw
  have hu (i : J) : (Over.pullback (Sigma.ι W i)).map w = (u i).hom.hom := by
    ext1
    refine pullback.hom_ext ?_ ?_
    · exact (isPullback_pullback_map_left (Sigma.ι W i) w).w.symm.trans (hψ i)
    · exact (Over.w ((Over.pullback (Sigma.ι W i)).map w)).trans (Over.w (u i).hom.hom).symm
  have hmon : IsMonHom w := isMonHom_of_fpqc_local fun x ↦ by
    obtain ⟨i, y, rfl⟩ : ∃ (i : J) (y : W i), Sigma.ι W i y = x := (sigmaOpenCover W).exists_eq x
    refine ⟨(Sigma.ι W i).opensRange, W i, (Sigma.ι W i).isoOpensRange.hom, ⟨y, rfl⟩, inferInstance, inferInstance,
      inferInstance, ?_⟩
    have h4 : (Sigma.ι W i).isoOpensRange.hom ≫ (Sigma.ι W i).opensRange.ι = Sigma.ι W i :=
      Scheme.Hom.isoOpensRange_hom_ι _
    generalize (Sigma.ι W i).isoOpensRange.hom ≫ (Sigma.ι W i).opensRange.ι = k at h4 ⊢
    subst h4
    rw [hu]
    exact (u i).hom.isMonHom_hom
  exact ⟨Grp.ofHom (A := A.X) (B := B.X) w, fun i ↦ Grp.hom_ext _ _ (hu i)⟩

/-- Homomorphisms over a disjoint union are determined by their restrictions to the parts. -/
theorem hom_ext_sigma {A B : Grp (Over (∐ W))} {v w : A ⟶ B}
    (h : ∀ i, (GroupScheme.baseChange (Sigma.ι W i)).map v = (GroupScheme.baseChange (Sigma.ι W i)).map w) : v = w := by
  refine Grp.hom_ext _ _ (Over.OverMorphism.ext ?_)
  refine Scheme.Cover.hom_ext ((sigmaOpenCover W).pullback₁ A.X.hom) _ _ fun (i : J) ↦ ?_
  have e (k : A ⟶ B) : pullback.fst A.X.hom (Sigma.ι W i) ≫ k.hom.hom.left =
      ((GroupScheme.baseChange (Sigma.ι W i)).map k).hom.hom.left ≫ pullback.fst B.X.hom (Sigma.ι W i) :=
    (isPullback_pullback_map_left (Sigma.ι W i) k.hom.hom).w
  exact (e v).trans ((congrArg (fun k : (GroupScheme.baseChange (Sigma.ι W i)).obj A ⟶ (GroupScheme.baseChange (Sigma.ι W i)).obj B ↦
    k.hom.hom.left ≫ pullback.fst B.X.hom (Sigma.ι W i)) (h i)).trans (e w).symm)

/-- Isomorphisms over the parts of a disjoint union come from an isomorphism over the disjoint union. -/
theorem exists_iso_sigma {A B : Grp (Over (∐ W))} (u : ∀ i, (GroupScheme.baseChange (Sigma.ι W i)).obj A ≅
    (GroupScheme.baseChange (Sigma.ι W i)).obj B) : ∃ v : A ≅ B, ∀ i, (GroupScheme.baseChange (Sigma.ι W i)).map v.hom = (u i).hom := by
  obtain ⟨v, hv⟩ := exists_hom_sigma W fun i ↦ (u i).hom
  obtain ⟨w, hw⟩ := exists_hom_sigma W fun i ↦ (u i).inv
  refine ⟨⟨v, w, hom_ext_sigma W fun i ↦ ?_, hom_ext_sigma W fun i ↦ ?_⟩, hv⟩
  · rw [Functor.map_comp, hv, hw, (u i).hom_inv_id, CategoryTheory.Functor.map_id]
  · rw [Functor.map_comp, hv, hw, (u i).inv_hom_id, CategoryTheory.Functor.map_id]

end Group

end SGA.SGA3.ExposeX
