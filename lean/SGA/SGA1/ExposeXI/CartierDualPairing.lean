/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import SGA.Foundations.CommAlg.HopfDualPoints
import SGA.SGA1.ExposeXI.CartierDualFormula

/-!
# SGA 1, Exposé XI.6.11: the Cartier dual of a finite commutative group scheme

Let `A` be a finite commutative and cocommutative Hopf algebra over a field `k`, and `A^*` its dual Hopf algebra (`HopfDual`).
Let `D = Spec A` and `G = Spec A^*`.

* `cartierDualIso`: for every scheme `T` over `k`, the points of `G` with values in `T` are the homomorphisms `D_T ⟶ 𝔾_{m,T}`.
  So `G` is the sheaf of homomorphisms from `D` to `𝔾_m`.
* `h1EquivPicHomCartier`: the formula `H¹(S, G) ≅ Hom(D, Pic_S)` of XI.6.11 for this `G` and this `D`.

Every finite commutative group scheme is of the form `G = Spec A^*`, because a finite Hopf algebra is its own double dual
(`HopfDual.evalEquiv`).
-/

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped TensorProduct

namespace SGA.SGA1.ExposeXI

variable {k : Type u} [Field k]

section Coord

variable {R R' A : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] [CommRing A] [HopfAlgebra k A]

/-- The invertible functions on `Spec R × Spec A` are the units of `R ⊗ A`. -/
noncomputable def coordUnit : (Gm (Spec (.of k))).obj (op (specOver k R ⊗ specOver k A)) ≃* (R ⊗[k] A)ˣ :=
  (MulEquiv.ofBijective ((Gm (Spec (.of k))).map (specProd (k := k) R A).op).hom
    (ConcreteCategory.bijective_of_isIso ((Gm (Spec (.of k))).map (specProd (k := k) R A).op))).trans unitVal

lemma coordUnit_apply (m : (Gm (Spec (.of k))).obj (op (specOver k R ⊗ specOver k A))) :
    coordUnit m = unitVal (ev m (specMap Algebra.TensorProduct.includeLeft) (specMap Algebra.TensorProduct.includeRight)) :=
  rfl

/-- The value of a function at a point, in terms of its coordinates. -/
lemma unitVal_ev (m : (Gm (Spec (.of k))).obj (op (specOver k R ⊗ specOver k A))) (ρ : R →ₐ[k] R') (χ : A →ₐ[k] R') :
    (unitVal (ev m (specMap ρ) (specMap χ)) : R') =
      Algebra.TensorProduct.lift ρ χ (fun _ _ ↦ Commute.all _ _) (coordUnit m : R ⊗[k] A) := by
  rw [coordUnit_apply, ← unitVal_map, map_ev, specMap_comp, specMap_comp, Algebra.TensorProduct.lift_comp_includeLeft,
    Algebra.TensorProduct.lift_comp_includeRight']

lemma ev_extendPt [Algebra R R'] [IsScalarTower k R R'] (m : (Gm (Spec (.of k))).obj (op (specOver k R ⊗ specOver k A)))
    (χ : A →ₐ[k] R') : (unitVal (ev m (specMap (IsScalarTower.toAlgHom k R R')) (specMap χ)) : R') =
      (extendPt χ : R ⊗[k] A →ₐ[R] R') (coordUnit m : R ⊗[k] A) := by
  rw [unitVal_ev]
  rfl

/-- A function is a homomorphism if it is one at the universal point. -/
lemma isMult_of_universal (m : (Gm (Spec (.of k))).obj (op (specOver k R ⊗ specOver k A)))
    (h : IsGroupLikeElem R (coordUnit m : R ⊗[k] A)) : IsMult m := by
  let Q₂ := R ⊗[k] (A ⊗[k] A)
  let χ₁ : A →ₐ[k] Q₂ := (Algebra.TensorProduct.includeRight).comp Algebra.TensorProduct.includeLeft
  let χ₂ : A →ₐ[k] Q₂ := (Algebra.TensorProduct.includeRight).comp Algebra.TensorProduct.includeRight
  let ρ : R →ₐ[k] Q₂ := IsScalarTower.toAlgHom k R Q₂
  have huniv : ev m (specMap ρ) (specMap χ₁ * specMap χ₂) = ev m (specMap ρ) (specMap χ₁) * ev m (specMap ρ) (specMap χ₂) := by
    apply unitVal.injective
    rw [map_mul, specMap_mul]
    refine Units.ext ?_
    rw [Units.val_mul, ev_extendPt, ev_extendPt, ev_extendPt]
    have e₁ : restrictPt (extendPt χ₁ : R ⊗[k] A →ₐ[R] Q₂) = χ₁ := restrictPt_extendPt χ₁
    have e₂ : restrictPt (extendPt χ₂ : R ⊗[k] A →ₐ[R] Q₂) = χ₂ := restrictPt_extendPt χ₂
    have e₃ : extendPt (IsTwist.mulPoint χ₁ χ₂) = IsTwist.mulPoint (extendPt χ₁ : R ⊗[k] A →ₐ[R] Q₂) (extendPt χ₂) := by
      have h := extendPt_restrictPt (IsTwist.mulPoint (extendPt χ₁ : R ⊗[k] A →ₐ[R] Q₂) (extendPt χ₂))
      rw [restrictPt_mulPoint, e₁, e₂] at h
      exact h
    rw [e₃]
    change Algebra.TensorProduct.lift (extendPt χ₁ : R ⊗[k] A →ₐ[R] Q₂) (extendPt χ₂) (fun _ _ ↦ Commute.all _ _)
      (Coalgebra.comul (R := R) (coordUnit m : R ⊗[k] A)) = _
    rw [h.comul_eq_tmul_self]
    exact Algebra.TensorProduct.lift_tmul _ _ _ _ _
  let j : specOver k Q₂ ⟶ specOver k R ⊗ (specOver k A ⊗ specOver k A) :=
    specProd (k := k) R (A ⊗[k] A) ≫ specOver k R ◁ specProd (k := k) A A
  have hj : j = lift (specMap ρ) (lift (specMap χ₁) (specMap χ₂)) := by
    change specProd (k := k) R (A ⊗[k] A) ≫ specOver k R ◁ specProd (k := k) A A = _
    rw [specProd, lift_whiskerLeft, specProd, comp_lift, specMap_comp, specMap_comp]
    rfl
  intro T t d d'
  let p : T ⟶ specOver k Q₂ := lift t (lift d d') ≫ inv j
  have hp : p ≫ j = lift t (lift d d') := by simp [p]
  rw [hj, comp_lift, comp_lift] at hp
  have hp₁ : p ≫ specMap ρ = t := by simpa using congrArg (· ≫ fst _ _) hp
  have hp₂ : p ≫ specMap χ₁ = d := by simpa using congrArg (· ≫ snd _ _ ≫ fst _ _) hp
  have hp₃ : p ≫ specMap χ₂ = d' := by simpa using congrArg (· ≫ snd _ _ ≫ snd _ _) hp
  have h := congrArg ((Gm (Spec (.of k))).map p.op) huniv
  rw [map_mul, map_ev, map_ev, map_ev, MonObj.comp_mul, hp₁, hp₂, hp₃] at h
  exact h

/-- The coordinates of a homomorphism form a group-like element. -/
lemma isGroupLikeElem_of_isMult (m : (Gm (Spec (.of k))).obj (op (specOver k R ⊗ specOver k A))) (hm : IsMult m) :
    IsGroupLikeElem R (coordUnit m : R ⊗[k] A) := by
  let B := R ⊗[k] A
  let x : B := coordUnit m
  let ξ₁ : B →ₐ[R] B ⊗[R] B := Algebra.TensorProduct.includeLeft
  let ξ₂ : B →ₐ[R] B ⊗[R] B := Algebra.TensorProduct.includeRight
  have hval (ξ : B →ₐ[R] B ⊗[R] B) : (unitVal (ev m (specMap (IsScalarTower.toAlgHom k R (B ⊗[R] B)))
      (specMap (restrictPt ξ))) : B ⊗[R] B) = ξ x := by
    rw [ev_extendPt, extendPt_restrictPt]
  have h := congrArg unitVal (hm (specMap (IsScalarTower.toAlgHom k R (B ⊗[R] B))) (specMap (restrictPt ξ₁))
    (specMap (restrictPt ξ₂)))
  rw [map_mul, specMap_mul, ← restrictPt_mulPoint] at h
  have h' := congrArg Units.val h
  rw [Units.val_mul, hval, hval, hval] at h'
  have hcomul : Coalgebra.comul (R := R) x = x ⊗ₜ x := by
    have e : IsTwist.mulPoint ξ₁ ξ₂ x = Coalgebra.comul (R := R) x := by
      have e' : Algebra.TensorProduct.lift ξ₁ ξ₂ (fun _ _ ↦ Commute.all _ _) = AlgHom.id R (B ⊗[R] B) := by
        refine Algebra.TensorProduct.ext ?_ ?_
        · exact Algebra.TensorProduct.lift_comp_includeLeft ξ₁ ξ₂ fun _ _ ↦ Commute.all _ _
        · exact Algebra.TensorProduct.lift_comp_includeRight ξ₁ ξ₂ fun _ _ ↦ Commute.all _ _
      change Algebra.TensorProduct.lift ξ₁ ξ₂ (fun _ _ ↦ Commute.all _ _) (Coalgebra.comul (R := R) x) = _
      rw [e']
      rfl
    rw [← e, h']
    simp [ξ₁, ξ₂, Algebra.TensorProduct.tmul_mul_tmul]
  have hx : IsUnit x := Units.isUnit _
  refine ⟨?_, hcomul⟩
  have e := Coalgebra.rTensor_counit_comul (R := R) x
  rw [hcomul] at e
  have e' : Coalgebra.counit (R := R) x • x = x := by
    have := congrArg (TensorProduct.lid R B) e
    simpa using this
  have e'' : algebraMap R B (Coalgebra.counit (R := R) x) = 1 := by
    rw [Algebra.smul_def] at e'
    exact hx.mul_right_cancel (by rw [e', _root_.one_mul])
  have := congrArg (Coalgebra.counit (R := R) (A := B)) e''
  simpa using this

end Coord

section Pairing

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Coalgebra.IsCocomm k A] [Module.Finite k A]

variable (k A) in
/-- The Cartier dual of `Spec A`. -/
noncomputable abbrev cartierDual : Over (Spec (.of k)) := specOver k (HopfDual k A)

variable (k A) in
/-- The universal homomorphism, as a function on `G × D`. -/
noncomputable def cartierPairing : (Gm (Spec (.of k))).obj (op (cartierDual k A ⊗ specOver k A)) :=
  coordUnit.symm (HopfDual.pointsEquiv.symm (AlgHom.id k (HopfDual k A))).isGroupLikeElem_val.isUnit.unit

lemma isMult_cartierPairing : IsMult (cartierPairing k A) := by
  refine isMult_of_universal _ ?_
  rw [cartierPairing, MulEquiv.apply_symm_apply]
  exact (HopfDual.pointsEquiv.symm (AlgHom.id k (HopfDual k A))).isGroupLikeElem_val

/-- The homomorphism `D_T ⟶ 𝔾_{m,T}` that corresponds to a point of `G`. -/
noncomputable def cartierMap {T : Over (Spec (.of k))} (g : T ⟶ cartierDual k A) :
    (Gm (Spec (.of k))).obj (op (T ⊗ specOver k A)) := (Gm (Spec (.of k))).map (g ▷ specOver k A).op (cartierPairing k A)

lemma isMult_cartierMap {T : Over (Spec (.of k))} (g : T ⟶ cartierDual k A) : IsMult (cartierMap g) := fun T' t d d' ↦ by
  rw [cartierMap, ev_map, ev_map, ev_map, isMult_cartierPairing]

lemma map_cartierMap {T T' : Over (Spec (.of k))} (a : T' ⟶ T) (g : T ⟶ cartierDual k A) :
    (Gm (Spec (.of k))).map (a ▷ specOver k A).op (cartierMap g) = cartierMap (a ≫ g) := by
  rw [cartierMap, cartierMap, comp_whiskerRight, op_comp, Functor.map_comp]
  rfl

variable {R : Type u} [CommRing R] [Algebra k R]

/-- The coordinates of the homomorphism that corresponds to a point with values in an algebra. -/
lemma coordUnit_cartierMap (ψ : HopfDual k A →ₐ[k] R) :
    (coordUnit (cartierMap (specMap ψ)) : R ⊗[k] A) = (HopfDual.pointsEquiv.symm ψ).val := by
  have h := HopfDual.pointsEquiv_comp ψ (HopfDual.pointsEquiv.symm (AlgHom.id k (HopfDual k A)))
  rw [Equiv.apply_symm_apply, AlgHom.comp_id] at h
  rw [h, coordUnit_apply, cartierMap, ev_map, specMap_comp, unitVal_ev, cartierPairing, MulEquiv.apply_symm_apply]
  change Algebra.TensorProduct.lift ((Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] A).comp ψ)
    (Algebra.TensorProduct.includeRight : A →ₐ[k] R ⊗[k] A) (fun _ _ ↦ Commute.all _ _)
    (HopfDual.pointsEquiv.symm (AlgHom.id k (HopfDual k A))).val = _
  generalize (HopfDual.pointsEquiv.symm (AlgHom.id k (HopfDual k A))).val = z
  induction z with
  | zero => simp
  | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add a b ha hb => rw [map_add, ha, hb, map_add]

lemma exists_specMap_eq (g : specOver k R ⟶ cartierDual k A) : ∃ ψ : HopfDual k A →ₐ[k] R, specMap ψ = g :=
  ⟨(Spec.mapMulEquiv.symm g).ofConv, Spec.mapMulEquiv.apply_symm_apply g⟩

lemma cartierMap_injective_affine {g g' : specOver k R ⟶ cartierDual k A} (h : cartierMap g = cartierMap g') : g = g' := by
  obtain ⟨ψ, rfl⟩ := exists_specMap_eq g
  obtain ⟨ψ', rfl⟩ := exists_specMap_eq g'
  have e := congrArg (fun m ↦ (coordUnit m : R ⊗[k] A)) h
  simp only [coordUnit_cartierMap] at e
  rw [HopfDual.pointsEquiv.symm.injective (GroupLike.val_injective e)]

lemma cartierMap_surjective_affine {m : (Gm (Spec (.of k))).obj (op (specOver k R ⊗ specOver k A))} (hm : IsMult m) :
    ∃ g : specOver k R ⟶ cartierDual k A, cartierMap g = m := by
  refine ⟨specMap (HopfDual.pointsEquiv ⟨_, isGroupLikeElem_of_isMult m hm⟩), coordUnit.injective (Units.ext ?_)⟩
  rw [coordUnit_cartierMap, Equiv.symm_apply_apply]

lemma cartierMap_mul_affine (ψ ψ' : HopfDual k A →ₐ[k] R) :
    cartierMap (specMap ψ * specMap ψ') = cartierMap (specMap ψ) * cartierMap (specMap ψ') := by
  refine coordUnit.injective (Units.ext ?_)
  rw [map_mul, Units.val_mul, specMap_mul, coordUnit_cartierMap, coordUnit_cartierMap, coordUnit_cartierMap,
    ← GroupLike.val_mul]
  congr 1
  rw [Equiv.symm_apply_eq]
  refine AlgHom.ext fun f ↦ ?_
  rw [HopfDual.pointsEquiv_mul, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change Algebra.TensorProduct.lift ψ ψ' (fun _ _ ↦ Commute.all _ _) (Coalgebra.comul (R := k) f) = _
  generalize Coalgebra.comul (R := k) f = z
  induction z with
  | zero => simp
  | tmul a b => simp
  | add a b ha hb => rw [map_add, ha, hb, map_add, map_add]

/-- The correspondence between points and homomorphisms is compatible with products. -/
lemma cartierMap_mul {T : Over (Spec (.of k))} (g g' : T ⟶ cartierDual k A) :
    cartierMap (g * g') = cartierMap g * cartierMap g' := by
  let H := HopfDual k A
  let p : T ⟶ specOver k (H ⊗[k] H) := lift g g' ≫ inv (specProd (k := k) H H)
  have hp : p ≫ specProd (k := k) H H = lift g g' := by simp [p]
  rw [specProd, comp_lift] at hp
  have h₁ : p ≫ specMap Algebra.TensorProduct.includeLeft = g :=
    (lift_fst _ _).symm.trans ((congrArg (· ≫ fst _ _) hp).trans (lift_fst g g'))
  have h₂ : p ≫ specMap Algebra.TensorProduct.includeRight = g' :=
    (lift_snd _ _).symm.trans ((congrArg (· ≫ snd _ _) hp).trans (lift_snd g g'))
  have h := congrArg ((Gm (Spec (.of k))).map (p ▷ specOver k A).op)
    (cartierMap_mul_affine (A := A) (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
      Algebra.TensorProduct.includeRight)
  rw [map_mul, map_cartierMap, map_cartierMap, map_cartierMap, MonObj.comp_mul, h₁, h₂] at h
  exact h

section Cover

/-- The affine open subschemes of `T`, as points with values in algebras over `k`. -/
lemma exists_affine_cover (T : Over (Spec (.of k))) : ∃ (I : Type u) (R : I → Type u) (_ : ∀ i, CommRing (R i))
    (_ : ∀ i, Algebra k (R i)) (p : ∀ i, specOver k (R i) ⟶ T),
      Sieve.generate (Presieve.ofArrows (fun i ↦ specOver k (R i)) p) ∈ fpqc (Spec (.of k)) T := by
  let 𝒰 := T.left.affineOpenCover
  let _ (i : 𝒰.I₀) : Algebra k (𝒰.X i) := (Spec.preimage (𝒰.f i ≫ T.hom)).hom.toAlgebra
  have hg (i : 𝒰.I₀) : 𝒰.f i ≫ T.hom = Spec.map (CommRingCat.ofHom (algebraMap k (𝒰.X i))) := (Spec.map_preimage _).symm
  let p (i : 𝒰.I₀) : specOver k (𝒰.X i) ⟶ T := Over.homMk (𝒰.f i) (hg i)
  have hopen (i : 𝒰.I₀) : IsOpenImmersion (p i).left := inferInstanceAs (IsOpenImmersion (𝒰.f i))
  refine ⟨𝒰.I₀, fun i ↦ 𝒰.X i, inferInstance, inferInstance, p, generate_ofArrows_mem_fpqc p fun y ↦ ?_⟩
  obtain ⟨z, hz⟩ := 𝒰.covers y
  exact ⟨𝒰.idx y, z, hz⟩

/-- A point of `G` is determined by its homomorphism. -/
lemma cartierMap_injective {T : Over (Spec (.of k))} {g g' : T ⟶ cartierDual k A} (h : cartierMap g = cartierMap g') :
    g = g' := by
  obtain ⟨I, R, _, _, p, hp⟩ := exists_affine_cover T
  refine (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj (cartierDual k A)) _
    hp).isSeparatedFor.ext fun V a ha ↦ ?_
  obtain ⟨_, b, _, ⟨i⟩, rfl⟩ := ha
  have e : p i ≫ g = p i ≫ g' := cartierMap_injective_affine (by rw [← map_cartierMap, ← map_cartierMap, h])
  change (b ≫ p i) ≫ g = (b ≫ p i) ≫ g'
  rw [Category.assoc, e, Category.assoc]

/-- Every homomorphism `D_T ⟶ 𝔾_{m,T}` comes from a point of `G`. -/
lemma cartierMap_surjective {T : Over (Spec (.of k))} {m : (Gm (Spec (.of k))).obj (op (T ⊗ specOver k A))} (hm : IsMult m) :
    ∃ g : T ⟶ cartierDual k A, cartierMap g = m := by
  obtain ⟨I, R, _, _, p, hp⟩ := exists_affine_cover T
  let D := specOver k A
  let 𝒮 : Sieve T := Sieve.generate (Presieve.ofArrows (fun i ↦ specOver k (R i)) p)
  have hex ⦃V : Over (Spec (.of k))⦄ (a : V ⟶ T) (ha : 𝒮 a) :
      ∃ g : V ⟶ cartierDual k A, cartierMap g = (Gm (Spec (.of k))).map (a ▷ D).op m := by
    obtain ⟨_, b, _, ⟨i⟩, rfl⟩ := ha
    obtain ⟨g, hg⟩ := cartierMap_surjective_affine (m := (Gm (Spec (.of k))).map (p i ▷ D).op m) (fun T' t d d' ↦ by
      rw [ev_map, ev_map, ev_map, hm])
    refine ⟨b ≫ g, ?_⟩
    rw [← map_cartierMap, hg, comp_whiskerRight, op_comp, Functor.map_comp]
    rfl
  choose g hg using hex
  let x : Presieve.FamilyOfElements (yoneda.obj (cartierDual k A)) (𝒮 : Presieve T) := fun V a ha ↦ g a ha
  have hx : x.Compatible := by
    intro V₁ V₂ W b₁ b₂ a₁ a₂ h₁ h₂ hb
    refine cartierMap_injective ?_
    change cartierMap (b₁ ≫ g a₁ h₁) = cartierMap (b₂ ≫ g a₂ h₂)
    have e (V : Over (Spec (.of k))) (b : W ⟶ V) (a : V ⟶ T) (ha : 𝒮 a) :
        cartierMap (b ≫ g a ha) = (Gm (Spec (.of k))).map ((b ≫ a) ▷ D).op m := by
      rw [← map_cartierMap, hg, comp_whiskerRight, op_comp, Functor.map_comp]
      rfl
    rw [e, e, hb]
  obtain ⟨g₀, hg₀, -⟩ := GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj (cartierDual k A)) 𝒮 hp x hx
  refine ⟨g₀, ?_⟩
  refine (isSheaf_Gm (Spec (.of k)) _ ((fpqc (Spec (.of k))).pullback_stable (fst T D) hp)).isSeparatedFor.ext
    fun V w hw ↦ ?_
  have hw' : 𝒮 (w ≫ fst T D) := hw
  have e : w = lift (𝟙 V) (w ≫ snd T D) ≫ (w ≫ fst T D) ▷ D := by
    rw [lift_whiskerRight, Category.id_comp, ← comp_lift, lift_fst_snd, Category.comp_id]
  have e₁ : (Gm (Spec (.of k))).map ((w ≫ fst T D) ▷ D).op (cartierMap g₀) =
      (Gm (Spec (.of k))).map ((w ≫ fst T D) ▷ D).op m := by
    have h : (w ≫ fst T D) ≫ g₀ = g (w ≫ fst T D) hw' := hg₀ _ hw'
    rw [map_cartierMap, h, hg]
  have e₂ (m' : (Gm (Spec (.of k))).obj (op (T ⊗ D))) : (Gm (Spec (.of k))).map w.op m' =
      (Gm (Spec (.of k))).map (lift (𝟙 V) (w ≫ snd T D)).op ((Gm (Spec (.of k))).map ((w ≫ fst T D) ▷ D).op m') := by
    conv_lhs => rw [e, op_comp, Functor.map_comp]
    rfl
  change (Gm (Spec (.of k))).map w.op (cartierMap g₀) = (Gm (Spec (.of k))).map w.op m
  rw [e₂, e₂, e₁]

end Cover

variable (k A) in
/-- Cartier duality: the points of `G = Spec A^*` with values in `T` are the homomorphisms `D_T ⟶ 𝔾_{m,T}`, where
`D = Spec A`. -/
noncomputable def cartierDualIso : yonedaGrpObj (cartierDual k A) ≅
    dualGroup (fpqc (Spec (.of k))) (Gm (Spec (.of k))) (specOver k A) :=
  NatIso.ofComponents (fun T ↦ MulEquiv.toGrpIso (MulEquiv.ofBijective
    (MonoidHom.mk' (fun g : T.unop ⟶ cartierDual k A ↦
      (⟨cartierMap g, isMult_cartierMap g⟩ : dualSubgroup (fpqc (Spec (.of k))) (Gm (Spec (.of k))) (specOver k A) T.unop))
      fun g g' ↦ Subtype.ext (cartierMap_mul g g'))
    ⟨fun g g' h ↦ cartierMap_injective (congrArg Subtype.val h), fun m ↦ by
      obtain ⟨g, hg⟩ := cartierMap_surjective m.2
      exact ⟨g, Subtype.ext hg⟩⟩)) fun a ↦ by
    exact GrpCat.hom_ext (MonoidHom.ext fun g ↦ Subtype.ext (map_cartierMap a.unop g).symm)

/-- XI.6.11: let `S` be a proper scheme over an algebraically closed field `k`, with `H⁰(S, 𝒪_S) = k`. Let `D = Spec A` be a
finite commutative group scheme and `G = Spec A^*` its Cartier dual. Then `H¹(S, G) ≅ Hom(D, Pic_S)`, as groups. Here "proper"
can be replaced by "quasi-compact and quasi-separated, with a rational point `s₀`". -/
noncomputable def h1EquivPicHomCartier [IsAlgClosed k] {S : Over (Spec (.of k))} [QuasiCompact S.hom]
    [QuasiSeparated S.hom] (hS : IsIso S.hom.appTop) (s₀ : 𝟙_ (Over (Spec (.of k))) ⟶ S) :
    haveI : IsAffineHom (cartierDual k A).hom :=
      inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k (HopfDual k A)))))
    SheafH1 (fpqc (Spec (.of k))) (yonedaGrpObj (cartierDual k A)) S ≃*
      PicHom (fpqc (Spec (.of k))) (Gm (Spec (.of k))) S (specOver k A) :=
  haveI : IsAffineHom (cartierDual k A).hom :=
    inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k (HopfDual k A)))))
  haveI : LocallyOfFiniteType (cartierDual k A).hom := by
    have : IsFinite (cartierDual k A).hom := by
      change IsFinite (Spec.map (CommRingCat.ofHom (algebraMap k (HopfDual k A))))
      rw [IsFinite.SpecMap_iff]
      exact RingHom.finite_algebraMap.2 inferInstance
    infer_instance
  h1EquivPicHom (cartierDualIso k A) hS s₀

end Pairing

end SGA.SGA1.ExposeXI
