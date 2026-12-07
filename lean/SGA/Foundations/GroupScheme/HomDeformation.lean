/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.AffineGroupCohomology
import SGA.Foundations.GroupScheme.GroupCohomologyComparison
import SGA.Foundations.GroupScheme.HomLifting
import SGA.Foundations.GroupScheme.IntGModule
import SGA.Foundations.GroupScheme.ThickeningMap

/-!
# Lifting homomorphisms of group schemes along a thickening

Let `A` be a commutative Hopf algebra over `R`, flat over `R`, with affine group `H`. Let `F` be a functor from commutative
`R`-algebras to groups which sends fibre products of rings to fibre products, for example the functor of points of a group scheme.
Let `𝔟 ⊆ 𝔞 ⊆ J` be ideals with `J 𝔞 ⊆ 𝔟`, and let `T` be the module `V = 𝔞 / 𝔟` over `R / J` (`ThickeningModule`).

* `IsHomPoint 𝔞 u` (from `IntegralLiftingHopf`): the point `u ∈ F(A / 𝔞 A)` is a homomorphism `H → F` over `R / 𝔞`.
* `ThickeningModule.lieModule T hu`: for a homomorphism `u` over `R / J`, the group functor `D ↦ Lie(F)(D, D ⊗ V)` on algebras `D`
  with `J D = 0`, with the action of `H` through `u` and conjugation.
* `ThickeningModule.kerModule`: the group functor `C ↦ ker (F(C / 𝔟 C) → F(C / 𝔞 C))`, with the action of `H` by conjugation.
* `ThickeningModule.comparison_isGood`: the two modules have the same cohomology.
* `ThickeningModule.exists_isHomPoint`: if `H²(H, Lie(F)(-, V)) = 0`, a homomorphism over `R / 𝔞` which lifts to a map of functors
  over `R / 𝔟` lifts to a homomorphism over `R / 𝔟`.
* `ThickeningModule.exists_conj`: if `H¹(H, Lie(F)(-, V)) = 0`, two homomorphisms over `R / 𝔟` which are equal over `R / 𝔞` are
  conjugate by a point of `F(R / 𝔟)` which is trivial over `R / 𝔞`.

## References

* SGA 3, Exposé III, 2.0, 2.1, 2.6.
-/

universe u

open CategoryTheory Opposite TensorProduct AffOver

namespace GroupPoints

variable {R : Type u} [CommRing R]

section Functors

/-- The product of two points of `Spec A`. -/
lemma pointHom_mul {A : Type u} [CommRing A] [HopfAlgebra R A] {U : (AffOver R)ᵒᵖ} (x y : (groupFunctor R A).obj U) :
    pointHom (x * y) = (tensorLift (pointHom x) (pointHom y)).comp (Bialgebra.comulAlgHom R A) := by
  have e₁ : (tensorLift (pointHom x) (pointHom y)).comp Algebra.TensorProduct.includeLeft = pointHom x :=
    AlgHom.ext fun a ↦ by
      refine (tensorLift_tmul _ _ a 1).trans ?_
      rw [map_one, mul_one]
  have e₂ : (tensorLift (pointHom x) (pointHom y)).comp Algebra.TensorProduct.includeRight = pointHom y :=
    AlgHom.ext fun a ↦ by
      refine (tensorLift_tmul _ _ 1 a).trans ?_
      rw [map_one, one_mul]
  have h := AlgHom.comp_convMul_distrib (tensorLift (pointHom x) (pointHom y))
    (WithConv.toConv (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] A))
    (WithConv.toConv (Algebra.TensorProduct.includeRight : A →ₐ[R] A ⊗[R] A))
  rw [IsInvariantIntegral.ptL_mul_ptR (R := R) (A := A), e₁, e₂] at h
  exact h.symm

variable (F : CommAlgCat.{u} R ⥤ GrpCat.{u}) (𝔟 : Ideal R)

/-- The group functor `C ↦ F(C / 𝔟 C)`. -/
def quotFunctor : (AffOver R)ᵒᵖ ⥤ GrpCat.{u} where
  obj U := F.obj (CommAlgCat.of R (alg U ⧸ extIdeal 𝔟 (alg U)))
  map f := F.map (CommAlgCat.ofHom (redMap 𝔟 (algHom f)))
  map_id U := by
    have h : redMap 𝔟 (algHom (𝟙 U)) = AlgHom.id R _ := AlgHom.ext fun x ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      rfl
    rw [h]
    exact F.map_id _
  map_comp f g := by
    have h : redMap 𝔟 (algHom (f ≫ g)) = (redMap 𝔟 (algHom g)).comp (redMap 𝔟 (algHom f)) :=
      (redMap_comp_redMap _ _ _).symm
    rw [h]
    exact F.map_comp (CommAlgCat.ofHom (redMap 𝔟 (algHom f))) (CommAlgCat.ofHom (redMap 𝔟 (algHom g)))

lemma quotFunctor_map {U V : (AffOver R)ᵒᵖ} (f : U ⟶ V) (x : Pt F (alg U ⧸ extIdeal 𝔟 (alg U))) :
    ((quotFunctor F 𝔟).map f).hom x = pt F (redMap 𝔟 (algHom f)) x := rfl

variable {𝔟} {𝔞 : Ideal R}

/-- The reduction `F(C / 𝔟 C) → F(C / 𝔞 C)`. -/
def quotTrans (h : 𝔟 ≤ 𝔞) : quotFunctor F 𝔟 ⟶ quotFunctor F 𝔞 where
  app U := F.map (CommAlgCat.ofHom (trans (alg U) h))
  naturality U V f := by
    refine (F.map_comp _ _).symm.trans (Eq.trans ?_ (F.map_comp _ _))
    exact congrArg (fun φ ↦ F.map (CommAlgCat.ofHom φ)) (trans_comp_redMap h (algHom f))

lemma quotTrans_app (h : 𝔟 ≤ 𝔞) (U : (AffOver R)ᵒᵖ) (x : Pt F (alg U ⧸ extIdeal 𝔟 (alg U))) :
    ((quotTrans F h).app U).hom x = pt F (trans (alg U) h) x := rfl

variable {F} {A : Type u} [CommRing A] [HopfAlgebra R A]

/-- The value of a point `u ∈ F(A / 𝔞 A)` at a point of `Spec A`. -/
def value (u : Pt F (A ⧸ extIdeal 𝔞 A)) (U : (AffOver R)ᵒᵖ) (x : (groupFunctor R A).obj U) :
    Pt F (alg U ⧸ extIdeal 𝔞 (alg U)) := pt F (redMap 𝔞 (pointHom x)) u

lemma pt_value (u : Pt F (A ⧸ extIdeal 𝔞 A)) {U V : (AffOver R)ᵒᵖ} (f : U ⟶ V) (x : (groupFunctor R A).obj U) :
    pt F (redMap 𝔞 (algHom f)) (value u U x) = value u V (((groupFunctor R A).map f).hom x) := by
  rw [value, pt_pt, redMap_comp_redMap]
  rfl

lemma trans_value (h : 𝔟 ≤ 𝔞) (u : Pt F (A ⧸ extIdeal 𝔟 A)) (U : (AffOver R)ᵒᵖ) (x : (groupFunctor R A).obj U) :
    pt F (trans (alg U) h) (value u U x) = value (pt F (trans A h) u) U x := by
  rw [value, value, pt_pt, pt_pt, trans_comp_redMap]

lemma value_mul {u : Pt F (A ⧸ extIdeal 𝔞 A)} (hu : IsHomPoint F 𝔞 u) (U : (AffOver R)ᵒᵖ) (x y : (groupFunctor R A).obj U) :
    value u U (x * y) = value u U x * value u U y := by
  let l : A ⊗[R] A →ₐ[R] alg U := tensorLift (pointHom x) (pointHom y)
  have h : pointHom (x * y) = l.comp (Bialgebra.comulAlgHom R A) := pointHom_mul x y
  have hx : l.comp Algebra.TensorProduct.includeLeft = pointHom x := AlgHom.ext fun a ↦ by
    refine (tensorLift_tmul _ _ a 1).trans ?_
    rw [map_one, mul_one]
  have hy : l.comp Algebra.TensorProduct.includeRight = pointHom y := AlgHom.ext fun a ↦ by
    refine (tensorLift_tmul _ _ 1 a).trans ?_
    rw [map_one, one_mul]
  rw [value, h, ← redMap_comp_redMap, ← pt_pt, hu, map_mul, pt_pt, pt_pt, redMap_comp_redMap, redMap_comp_redMap, hx, hy]
  rfl

/-- The homomorphism of group functors defined by a point `u ∈ F(A / 𝔞 A)` which is a homomorphism. -/
noncomputable def valueHom {u : Pt F (A ⧸ extIdeal 𝔞 A)} (hu : IsHomPoint F 𝔞 u) : groupFunctor R A ⟶ quotFunctor F 𝔞 where
  app U := GrpCat.ofHom (X := (groupFunctor R A).obj U) (Y := (quotFunctor F 𝔞).obj U)
    (MonoidHom.mk' (M := (groupFunctor R A).obj U) (G := (quotFunctor F 𝔞).obj U) (value u U) (value_mul hu U))
  naturality U V f := by
    ext x
    exact (pt_value u f x).symm

lemma valueHom_app {u : Pt F (A ⧸ extIdeal 𝔞 A)} (hu : IsHomPoint F 𝔞 u) (U : (AffOver R)ᵒᵖ) (x : (groupFunctor R A).obj U) :
    ((valueHom hu).app U).hom x = value u U x := rfl

/-- The universal point of `Spec A`. -/
def idPoint (A : Type u) [CommRing A] [HopfAlgebra R A] : (groupFunctor R A).obj (spec R A) :=
  WithConv.toConv (AlgHom.id R A)

lemma value_idPoint (u : Pt F (A ⧸ extIdeal 𝔞 A)) : value u (spec R A) (idPoint A) = u := by
  have h : redMap 𝔞 (AlgHom.id R A) = AlgHom.id R _ := AlgHom.ext fun x ↦ by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  change pt F (redMap 𝔞 (AlgHom.id R A)) u = u
  rw [h, pt_id]

/-- A homomorphism of group functors defines a point of `F(A / 𝔞 A)` which is a homomorphism. -/
lemma isHomPoint_of_hom (g : groupFunctor R A ⟶ quotFunctor F 𝔞) :
    IsHomPoint F 𝔞 (show Pt F (A ⧸ extIdeal 𝔞 A) from (g.app (spec R A)).hom (idPoint A)) := by
  have nat (φ : A →ₐ[R] A ⊗[R] A) : pt F (redMap 𝔞 φ) ((g.app (spec R A)).hom (idPoint A)) =
      (g.app (spec R (A ⊗[R] A))).hom (show (groupFunctor R A).obj (spec R (A ⊗[R] A)) from WithConv.toConv φ) :=
    (congr($(g.naturality (specMap φ)).hom (idPoint A))).symm
  change pt F (redMap 𝔞 _) _ = pt F (redMap 𝔞 _) _ * pt F (redMap 𝔞 _) _
  rw [nat, nat, nat]
  refine Eq.trans (congrArg (g.app (spec R (A ⊗[R] A))).hom ?_) (map_mul (g.app (spec R (A ⊗[R] A))).hom _ _)
  exact congrArg WithConv.toConv (IsInvariantIntegral.ptL_mul_ptR (R := R) (A := A)).symm

end Functors

section Killed

variable (R) (J : Ideal R)

/-- The affine schemes over `Spec R` which are schemes over `Spec (R / J)`, i.e. the algebras `D` with `J D = 0`. -/
def killedBy : ObjectProperty (AffOver R) := fun U ↦ ∀ a ∈ J, algebraMap R U.unop a = 0

variable {R}

lemma killedBy_quot (C : Type u) [CommRing C] [Algebra R C] : killedBy R J (op (CommAlgCat.of R (C ⧸ extIdeal J C))) :=
  fun _ ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)

/-- The functor `C ↦ C / J C`. -/
def reduction : (AffOver R)ᵒᵖ ⥤ (killedBy R J).FullSubcategoryᵒᵖ where
  obj U := op ⟨op (CommAlgCat.of R (alg U ⧸ extIdeal J (alg U))), killedBy_quot J _⟩
  map f := (ObjectProperty.homMk (CommAlgCat.ofHom (redMap J (algHom f))).op).op
  map_id U := by
    refine Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (Quiver.Hom.unop_inj (CommAlgCat.hom_ext (AlgHom.ext fun x ↦ ?_))))
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  map_comp f g := by
    refine Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (Quiver.Hom.unop_inj (CommAlgCat.hom_ext (AlgHom.ext fun x ↦ ?_))))
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl

variable {J}

/-- The inclusion of the algebras killed by `J`. -/
abbrev incl (J : Ideal R) : (killedBy R J).FullSubcategoryᵒᵖ ⥤ (AffOver R)ᵒᵖ := (killedBy R J).ι.op

/-- The algebra of an object. -/
abbrev algK (D : (killedBy R J).FullSubcategoryᵒᵖ) : CommAlgCat.{u} R := alg ((incl J).obj D)

/-- The homomorphism of algebras of a map. -/
abbrev algHomK {D D' : (killedBy R J).FullSubcategoryᵒᵖ} (f : D ⟶ D') : algK D →ₐ[R] algK D' := algHom ((incl J).map f)

/-- A homomorphism to an algebra killed by `J` factors through the quotient by `J`. -/
def kill {C : Type u} [CommRing C] [Algebra R C] (D : (killedBy R J).FullSubcategoryᵒᵖ) (x : C →ₐ[R] algK D) :
    (C ⧸ extIdeal J C) →ₐ[R] algK D :=
  Ideal.Quotient.liftₐ _ x fun c hc ↦ by
    have hle : extIdeal J C ≤ RingHom.ker x := Ideal.map_le_iff_le_comap.mpr fun a ha ↦ by
      change x (algebraMap R C a) = 0
      rw [x.commutes]
      exact D.unop.property a ha
    exact hle hc

lemma kill_comp_red {C : Type u} [CommRing C] [Algebra R C] (D : (killedBy R J).FullSubcategoryᵒᵖ) (x : C →ₐ[R] algK D) :
    (kill D x).comp (red J C) = x := rfl

lemma comp_kill {C : Type u} [CommRing C] [Algebra R C] {D D' : (killedBy R J).FullSubcategoryᵒᵖ} (f : D ⟶ D')
    (x : C →ₐ[R] algK D) : (algHomK f).comp (kill D x) = kill D' ((algHomK f).comp x) := AlgHom.ext fun c ↦ by
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  rfl

lemma kill_comp_redMap {C C' : Type u} [CommRing C] [Algebra R C] [CommRing C'] [Algebra R C']
    (D : (killedBy R J).FullSubcategoryᵒᵖ) (φ : C →ₐ[R] C') (x : C' →ₐ[R] algK D) :
    (kill D x).comp (redMap J φ) = kill D (x.comp φ) := AlgHom.ext fun c ↦ by
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  rfl

variable {F : CommAlgCat.{u} R ⥤ GrpCat.{u}} {A : Type u} [CommRing A] [HopfAlgebra R A]

/-- The value of a point `u ∈ F(A / J A)` at a point of `Spec A` with values in an algebra killed by `J`. -/
def valueK (u : Pt F (A ⧸ extIdeal J A)) (D : (killedBy R J).FullSubcategoryᵒᵖ)
    (x : (incl J ⋙ groupFunctor R A).obj D) : Pt F (algK D) := pt F (kill D (pointHom x)) u

lemma pt_valueK (u : Pt F (A ⧸ extIdeal J A)) {D D' : (killedBy R J).FullSubcategoryᵒᵖ} (f : D ⟶ D')
    (x : (incl J ⋙ groupFunctor R A).obj D) :
    pt F (algHomK f) (valueK u D x) = valueK u D' (((incl J ⋙ groupFunctor R A).map f).hom x) := by
  rw [valueK, pt_pt, comp_kill]
  rfl

lemma valueK_mul {u : Pt F (A ⧸ extIdeal J A)} (hu : IsHomPoint F J u) (D : (killedBy R J).FullSubcategoryᵒᵖ)
    (x y : (incl J ⋙ groupFunctor R A).obj D) : valueK u D (x * y) = valueK u D x * valueK u D y := by
  let l : A ⊗[R] A →ₐ[R] algK D := tensorLift (pointHom x) (pointHom y)
  have h : pointHom (x * y) = l.comp (Bialgebra.comulAlgHom R A) := pointHom_mul x y
  have hx : l.comp Algebra.TensorProduct.includeLeft = pointHom x := AlgHom.ext fun a ↦ by
    refine (tensorLift_tmul _ _ a 1).trans ?_
    rw [map_one, mul_one]
  have hy : l.comp Algebra.TensorProduct.includeRight = pointHom y := AlgHom.ext fun a ↦ by
    refine (tensorLift_tmul _ _ 1 a).trans ?_
    rw [map_one, one_mul]
  rw [valueK, h, ← kill_comp_redMap, ← pt_pt, hu, map_mul, pt_pt, pt_pt, kill_comp_redMap, kill_comp_redMap, hx, hy]
  rfl

end Killed

section LieModule

variable {F : CommAlgCat.{u} R ⥤ GrpCat.{u}} (hF : IsGluing F) {J : Ideal R} {A : Type u} [CommRing A] [HopfAlgebra R A]
  {u : Pt F (A ⧸ extIdeal J A)} (hu : IsHomPoint F J u) (V : Type u) [AddCommGroup V] [Module R V]

/-- The two actions of `D` on `D ⊗ V` are equal. -/
instance isCentralScalar_tensor (D V : Type u) [CommRing D] [Algebra R D] [AddCommGroup V] [Module R V] :
    IsCentralScalar D (D ⊗[R] V) := inferInstance

/-- The Lie algebra is a commutative group. -/
@[reducible]
def lieKerCommGroup (hF : IsGluing F) (D N : Type u) [CommRing D] [Algebra R D] [AddCommGroup N] [Module D N]
    [Module Dᵐᵒᵖ N] [IsCentralScalar D N] [Module R N] [IsScalarTower R D N] : CommGroup (lieKer F D N) :=
  { (inferInstance : Group (lieKer F D N)) with
    mul_comm := fun x y ↦ Subtype.ext (lieKer_comm hF x.2 y.2) }

/-- The map `D ⊕ (D ⊗ V) → D' ⊕ (D' ⊗ V)` defined by a homomorphism `D → D'`. -/
noncomputable abbrev tszBase {D D' : Type u} [CommRing D] [Algebra R D] [CommRing D'] [Algebra R D'] (φ : D →ₐ[R] D') :
    Tsz D (D ⊗[R] V) →ₐ[R] Tsz D' (D' ⊗[R] V) :=
  tszMap φ (baseMap V φ).toAddMonoidHom (baseMap_smul φ)

lemma tszBase_comp {D D' D'' : Type u} [CommRing D] [Algebra R D] [CommRing D'] [Algebra R D'] [CommRing D''] [Algebra R D'']
    (φ : D →ₐ[R] D') (ψ : D' →ₐ[R] D'') : (tszBase V ψ).comp (tszBase V φ) = tszBase V (ψ.comp φ) := by
  refine AlgHom.ext fun x ↦ TrivSqZeroExt.ext ?_ ?_
  · exact (fst_tszMap ψ _ (baseMap_smul ψ) _).trans ((congrArg ψ (fst_tszMap φ _ (baseMap_smul φ) x)).trans
      (fst_tszMap (ψ.comp φ) _ (baseMap_smul (ψ.comp φ)) x).symm)
  · refine (snd_tszMap ψ _ (baseMap_smul ψ) _).trans ((congrArg (baseMap V ψ) (snd_tszMap φ _ (baseMap_smul φ) x)).trans
      (Eq.trans ?_ (snd_tszMap (ψ.comp φ) _ (baseMap_smul (ψ.comp φ)) x).symm))
    exact (LinearMap.rTensor_comp_apply V ψ.toLinearMap φ.toLinearMap x.snd).symm

lemma tszBase_id (D : Type u) [CommRing D] [Algebra R D] : tszBase V (AlgHom.id R D) = AlgHom.id R _ := by
  refine AlgHom.ext fun x ↦ TrivSqZeroExt.ext ?_ ?_
  · exact fst_tszMap (AlgHom.id R D) _ (baseMap_smul (AlgHom.id R D)) x
  · refine (snd_tszMap (AlgHom.id R D) _ (baseMap_smul (AlgHom.id R D)) x).trans ?_
    exact LinearMap.rTensor_id_apply V D x.snd

lemma tszBase_comp_tszInl {D D' : Type u} [CommRing D] [Algebra R D] [CommRing D'] [Algebra R D'] (φ : D →ₐ[R] D') :
    (tszBase V φ).comp (tszInl R D (D ⊗[R] V)) = (tszInl R D' (D' ⊗[R] V)).comp φ := tszMap_comp_tszInl _ _ _

variable {V} in
/-- The map on Lie algebras defined by a homomorphism of algebras. -/
noncomputable def lieMap {D D' : Type u} [CommRing D] [Algebra R D] [CommRing D'] [Algebra R D'] (φ : D →ₐ[R] D') :
    lieKer F D (D ⊗[R] V) →* lieKer F D' (D' ⊗[R] V) where
  toFun x := ⟨pt F (tszBase V φ) x.1, tszMap_mem_lieKer _ _ _ x.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

/-- The action of `F(D)` on the Lie algebra by conjugation. -/
def lieConj {D : Type u} [CommRing D] [Algebra R D] (g : Pt F D) : lieKer F D (D ⊗[R] V) →* lieKer F D (D ⊗[R] V) where
  toFun x := ⟨pt F (tszInl R D _) g * x.1 * (pt F (tszInl R D _) g)⁻¹, conj_mem_lieKer g x.2⟩
  map_one' := Subtype.ext (by
    change pt F (tszInl R D (D ⊗[R] V)) g * 1 * (pt F (tszInl R D (D ⊗[R] V)) g)⁻¹ = 1
    rw [mul_one, mul_inv_cancel])
  map_mul' x y := Subtype.ext (by
    change _ * (x.1 * y.1) * _ = _ * x.1 * _ * (_ * y.1 * _)
    simp only [mul_assoc, inv_mul_cancel_left])

variable {V}

lemma lieConj_coe {D : Type u} [CommRing D] [Algebra R D] (g : Pt F D) (x : lieKer F D (D ⊗[R] V)) :
    (lieConj V g x).1 = pt F (tszInl R D _) g * x.1 * (pt F (tszInl R D _) g)⁻¹ := rfl

lemma lieConj_one {D : Type u} [CommRing D] [Algebra R D] (x : lieKer F D (D ⊗[R] V)) : lieConj V (1 : Pt F D) x = x :=
  Subtype.ext (by rw [lieConj_coe, map_one, one_mul, inv_one, mul_one])

lemma lieConj_mul {D : Type u} [CommRing D] [Algebra R D] (g h : Pt F D) (x : lieKer F D (D ⊗[R] V)) :
    lieConj V (g * h) x = lieConj V g (lieConj V h x) :=
  Subtype.ext (by simp only [lieConj_coe, map_mul, mul_inv_rev, mul_assoc])

lemma lieMap_lieConj {D D' : Type u} [CommRing D] [Algebra R D] [CommRing D'] [Algebra R D'] (φ : D →ₐ[R] D') (g : Pt F D)
    (x : lieKer F D (D ⊗[R] V)) : lieMap φ (lieConj V g x) = lieConj V (pt F φ g) (lieMap φ x) := by
  refine Subtype.ext ?_
  change pt F (tszBase V φ) (pt F (tszInl R D _) g * x.1 * (pt F (tszInl R D _) g)⁻¹) =
    pt F (tszInl R D' _) (pt F φ g) * pt F (tszBase V φ) x.1 * (pt F (tszInl R D' _) (pt F φ g))⁻¹
  rw [map_mul, map_mul, map_inv, pt_pt, tszBase_comp_tszInl, pt_pt]

variable (V)

omit [AddCommGroup V] [Module R V] in
lemma valueK_one (hu : IsHomPoint F J u) (D : (killedBy R J).FullSubcategoryᵒᵖ) : valueK u D 1 = 1 := by
  have h := valueK_mul hu D 1 1
  rw [mul_one] at h
  exact left_eq_mul.mp h

variable {V} in
lemma lieMap_id {D : Type u} [CommRing D] [Algebra R D] (x : lieKer F D (D ⊗[R] V)) : lieMap (AlgHom.id R D) x = x :=
  Subtype.ext (by
    change pt F (tszBase V (AlgHom.id R D)) x.1 = x.1
    rw [tszBase_id, pt_id])

variable {V} in
lemma lieMap_comp {D D' D'' : Type u} [CommRing D] [Algebra R D] [CommRing D'] [Algebra R D'] [CommRing D''] [Algebra R D'']
    (φ : D →ₐ[R] D') (ψ : D' →ₐ[R] D'') (x : lieKer F D (D ⊗[R] V)) :
    lieMap (ψ.comp φ) x = lieMap ψ (lieMap φ x) :=
  Subtype.ext (by
    change pt F (tszBase V (ψ.comp φ)) x.1 = pt F (tszBase V ψ) (pt F (tszBase V φ) x.1)
    rw [pt_pt, tszBase_comp])

/-- The group functor `D ↦ Lie(F)(D, D ⊗ V)` on the algebras `D` with `J D = 0`, with the action of the group functor of `Spec A` through
a homomorphism `u` over `R / J` and conjugation. -/
noncomputable def lieModuleData : GModuleData.{u} (incl J ⋙ groupFunctor R A) where
  obj D := Additive (lieKer F (algK D) (algK D ⊗[R] V))
  addCommGroup D := letI := lieKerCommGroup hF (algK D) (algK D ⊗[R] V); Additive.addCommGroup
  res f := MonoidHom.toAdditive (lieMap (algHomK f))
  res_id _ x := congrArg Additive.ofMul (lieMap_id x.toMul)
  res_comp f g x := congrArg Additive.ofMul (lieMap_comp (algHomK f) (algHomK g) x.toMul)
  act D x := MonoidHom.toAdditive (lieConj V (valueK u D x))
  act_one D l := congrArg Additive.ofMul
    ((congrArg (fun g ↦ lieConj V g l.toMul) (valueK_one hu D)).trans (lieConj_one l.toMul))
  act_mul D x y l := congrArg Additive.ofMul
    ((congrArg (fun g ↦ lieConj V g l.toMul) (valueK_mul hu D x y)).trans (lieConj_mul _ _ l.toMul))
  res_act f x l := congrArg Additive.ofMul ((lieMap_lieConj (algHomK f) _ l.toMul).trans
    (congrArg (fun g ↦ lieConj V g (lieMap (algHomK f) l.toMul)) (pt_valueK u f x)))

/-- The group functor `D ↦ Lie(F)(D, D ⊗ V)` on the algebras `D` with `J D = 0`, as a module over the group functor of `Spec A`. -/
noncomputable def lieModule : GModule.{u} (intFunctor _) (incl J ⋙ groupFunctor R A) := (lieModuleData hF hu V).toGModule

end LieModule

section Commutative

variable {F : CommAlgCat.{u} R ⥤ GrpCat.{u}}

/-- The ideal `ker ψ` of square zero, as a map of square zero. -/
def kerSqZeroMap {C C' : Type u} [CommRing C] [Algebra R C] [CommRing C'] [Algebra R C'] (ψ : C →ₐ[R] C')
    (h : RingHom.ker ψ ^ 2 = ⊥) : SqZeroMap (AlgHom.id R C) (RingHom.ker ψ) where
  κ := (Submodule.subtype (RingHom.ker ψ)).toAddMonoidHom
  smul _ _ := rfl
  mul n n' := by
    have hn : n.1 * n'.1 ∈ RingHom.ker ψ ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul n.2 n'.2
    rwa [h] at hn

/-- The points which are trivial modulo an ideal of square zero commute with each other. -/
lemma commute_of_pt_eq_one (hF : IsGluing F) {C C' : Type u} [CommRing C] [Algebra R C] [CommRing C'] [Algebra R C']
    {ψ : C →ₐ[R] C'} (hψ : Function.Surjective ψ) (h : RingHom.ker ψ ^ 2 = ⊥) {x y : Pt F C} (hx : pt F ψ x = 1)
    (hy : pt F ψ y = 1) : x * y = y * x := by
  obtain ⟨-, h₂⟩ := (kerSqZeroMap ψ h).point_bijective hF hψ Subtype.val_injective
    (fun c ↦ ⟨fun hc ↦ ⟨⟨c, hc⟩, rfl⟩, by rintro ⟨n, hn⟩; exact hn ▸ n.2⟩)
  obtain ⟨x, rfl⟩ := (h₂ x).mp hx
  obtain ⟨y, rfl⟩ := (h₂ y).mp hy
  refine (SqZeroMap.point_mul _ hF x y).symm.trans (Eq.trans ?_ (SqZeroMap.point_mul _ hF y x))
  exact congrArg _ (Subtype.ext (lieKer_comm hF x.2 y.2))

end Commutative

namespace ThickeningModule

variable {F : CommAlgCat.{u} R ⥤ GrpCat.{u}} (hF : IsGluing F) {𝔟 𝔞 J : Ideal R} {V : Type u} [AddCommGroup V] [Module R V]
  (T : ThickeningModule 𝔟 𝔞 J V) {A : Type u} [CommRing A] [HopfAlgebra R A]

variable (F) in
/-- The points with values in `C / 𝔟 C` which are trivial modulo `𝔞`. -/
def kerTrans (C : Type u) [CommRing C] [Algebra R C] : Subgroup (Pt F (C ⧸ extIdeal 𝔟 C)) := (pt F (trans C T.le)).ker

lemma mem_kerTrans {C : Type u} [CommRing C] [Algebra R C] {x : Pt F (C ⧸ extIdeal 𝔟 C)} :
    x ∈ T.kerTrans F C ↔ pt F (trans C T.le) x = 1 := MonoidHom.mem_ker

include hF in
lemma commute_kerTrans {C : Type u} [CommRing C] [Algebra R C] {x y : Pt F (C ⧸ extIdeal 𝔟 C)} (hx : x ∈ T.kerTrans F C)
    (hy : y ∈ T.kerTrans F C) : x * y = y * x :=
  commute_of_pt_eq_one hF (trans_surjective T.le)
    (ker_trans_sq T.le ((Ideal.mul_mono_left T.le').trans T.mul_le)) hx hy

/-- The points which are trivial modulo `𝔞` are a commutative group. -/
@[reducible]
def kerTransCommGroup (C : Type u) [CommRing C] [Algebra R C] : CommGroup (T.kerTrans F C) :=
  { (inferInstance : Group (T.kerTrans F C)) with
    mul_comm := fun x y ↦ Subtype.ext (T.commute_kerTrans hF x.2 y.2) }

/-- The restriction maps. -/
def kerMap {C C' : Type u} [CommRing C] [Algebra R C] [CommRing C'] [Algebra R C'] (φ : C →ₐ[R] C') :
    T.kerTrans F C →* T.kerTrans F C' where
  toFun x := ⟨pt F (redMap 𝔟 φ) x.1, by
    rw [mem_kerTrans, pt_pt, trans_comp_redMap, ← pt_pt, T.mem_kerTrans.mp x.2, map_one]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

/-- Conjugation by a point. -/
def kerConj {C : Type u} [CommRing C] [Algebra R C] (g : Pt F (C ⧸ extIdeal 𝔟 C)) : T.kerTrans F C →* T.kerTrans F C where
  toFun x := ⟨g * x.1 * g⁻¹, (MonoidHom.normal_ker _).conj_mem _ x.2 g⟩
  map_one' := Subtype.ext (by
    change g * 1 * g⁻¹ = 1
    rw [mul_one, mul_inv_cancel])
  map_mul' x y := Subtype.ext (by
    change g * (x.1 * y.1) * g⁻¹ = g * x.1 * g⁻¹ * (g * y.1 * g⁻¹)
    simp only [mul_assoc, inv_mul_cancel_left])

lemma kerConj_coe {C : Type u} [CommRing C] [Algebra R C] (g : Pt F (C ⧸ extIdeal 𝔟 C)) (x : T.kerTrans F C) :
    (T.kerConj g x).1 = g * x.1 * g⁻¹ := rfl

lemma kerConj_one {C : Type u} [CommRing C] [Algebra R C] (x : T.kerTrans F C) : T.kerConj 1 x = x :=
  Subtype.ext (by rw [kerConj_coe, one_mul, inv_one, mul_one])

lemma kerConj_mul {C : Type u} [CommRing C] [Algebra R C] (g h : Pt F (C ⧸ extIdeal 𝔟 C)) (x : T.kerTrans F C) :
    T.kerConj (g * h) x = T.kerConj g (T.kerConj h x) :=
  Subtype.ext (by simp only [kerConj_coe, mul_inv_rev, mul_assoc])

include hF in
/-- Conjugation by `g` depends only on `g` modulo `𝔞`. -/
lemma kerConj_congr {C : Type u} [CommRing C] [Algebra R C] {g g' : Pt F (C ⧸ extIdeal 𝔟 C)}
    (h : pt F (trans C T.le) g = pt F (trans C T.le) g') : T.kerConj g = T.kerConj g' := by
  refine MonoidHom.ext fun x ↦ Subtype.ext ?_
  rw [kerConj_coe, kerConj_coe]
  have hg : g'⁻¹ * g ∈ T.kerTrans F C := by rw [mem_kerTrans, map_mul, map_inv, h, inv_mul_cancel]
  have e := T.commute_kerTrans hF hg x.2
  have e' : g = g' * (g'⁻¹ * g) := (mul_inv_cancel_left _ _).symm
  rw [e', mul_assoc g', e, mul_inv_rev]
  simp only [mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel, mul_one]

variable {u : Pt F (A ⧸ extIdeal 𝔟 A)} (hu : IsHomPoint F 𝔞 (pt F (trans A T.le) u))

include hu in
lemma trans_value_mul (U : (AffOver R)ᵒᵖ) (x y : (groupFunctor R A).obj U) :
    pt F (trans (alg U) T.le) (value u U (x * y)) = pt F (trans (alg U) T.le) (value u U x * value u U y) := by
  rw [trans_value, value_mul hu, map_mul, trans_value, trans_value]

include hu in
lemma trans_value_one (U : (AffOver R)ᵒᵖ) : pt F (trans (alg U) T.le) (value u U 1) = pt F (trans (alg U) T.le) 1 := by
  have h := T.trans_value_mul hu U 1 1
  rw [mul_one, map_mul] at h
  rw [map_one]
  exact left_eq_mul.mp h

/-- The group functor `C ↦ ker (F(C / 𝔟 C) → F(C / 𝔞 C))`, with the action of the group functor of `Spec A` through a point `u` which
is a homomorphism modulo `𝔞`, and conjugation. -/
noncomputable def kerModuleData : GModuleData.{u} (groupFunctor R A) where
  obj U := Additive (T.kerTrans F (alg U))
  addCommGroup U := letI := T.kerTransCommGroup hF (alg U); Additive.addCommGroup
  res f := MonoidHom.toAdditive (T.kerMap (algHom f))
  res_id U x := congrArg Additive.ofMul (Subtype.ext (by
    have h : redMap 𝔟 (AlgHom.id R (alg U)) = AlgHom.id R _ := AlgHom.ext fun x ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      rfl
    change pt F (redMap 𝔟 (AlgHom.id R (alg U))) x.toMul.1 = x.toMul.1
    rw [h, pt_id]))
  res_comp f g x := congrArg Additive.ofMul (Subtype.ext (by
    change pt F (redMap 𝔟 ((algHom g).comp (algHom f))) x.toMul.1 = pt F (redMap 𝔟 (algHom g))
      (pt F (redMap 𝔟 (algHom f)) x.toMul.1)
    rw [pt_pt, redMap_comp_redMap]))
  act U x := MonoidHom.toAdditive (T.kerConj (value u U x))
  act_one U m := congrArg Additive.ofMul
    ((congrArg (fun φ ↦ φ m.toMul) (T.kerConj_congr hF (T.trans_value_one hu U))).trans (T.kerConj_one m.toMul))
  act_mul U x y m := congrArg Additive.ofMul
    ((congrArg (fun φ ↦ φ m.toMul) (T.kerConj_congr hF (T.trans_value_mul hu U x y))).trans
      (T.kerConj_mul _ _ m.toMul))
  res_act f x m := congrArg Additive.ofMul (Subtype.ext (by
    change pt F (redMap 𝔟 (algHom f)) (value u _ x * m.toMul.1 * (value u _ x)⁻¹) = value u _ _ *
      pt F (redMap 𝔟 (algHom f)) m.toMul.1 * (value u _ _)⁻¹
    rw [map_mul, map_mul, map_inv, pt_value]))

/-- The group functor `C ↦ ker (F(C / 𝔟 C) → F(C / 𝔞 C))`, as a module over the group functor of `Spec A`. -/
noncomputable def kerModule : GModule.{u} (intFunctor _) (groupFunctor R A) := (T.kerModuleData hF hu).toGModule

/-- The point of `F(C / 𝔟 C)` of a section of `kerModule`. -/
def kerVal {U : (AffOver R)ᵒᵖ} (m : (T.kerModule hF hu).module.obj U) : T.kerTrans F (alg U) :=
  Additive.toMul (show Additive (T.kerTrans F (alg U)) from m)

/-- The lifting problem for homomorphisms. -/
noncomputable def liftingData : HomLiftingData (groupFunctor R A) (quotFunctor F 𝔟) (quotFunctor F 𝔞) (T.kerModule hF hu) where
  v := quotTrans F T.le
  f := valueHom hu
  j U m := (T.kerVal hF hu m).1
  map_j _ _ := rfl
  j_add _ _ _ := rfl
  j_injective U m m' h := congrArg Additive.ofMul (Subtype.ext h)
  v_eq_one_iff U e := ⟨fun h ↦ ⟨Additive.ofMul ⟨e, h⟩, rfl⟩, by
    rintro ⟨m, rfl⟩
    exact (T.kerVal hF hu m).2⟩
  conj U x e he m := by
    have he' : pt F (trans (alg U) T.le) e = pt F (trans (alg U) T.le) (value u U x) := he.trans (trans_value T.le u U x).symm
    exact congrArg (fun φ ↦ (φ (T.kerVal hF hu m)).1) (T.kerConj_congr hF he')

/-- The lift of the homomorphism modulo `𝔞` to a map of functors, defined by `u`. -/
noncomputable def mapLift : (T.liftingData hF hu).MapLift where
  toFun U x := value u U x
  map_toFun f x := pt_value u f x
  v_toFun U x := trans_value T.le u U x

section Comparison

variable (hu₀ : IsHomPoint F J (pt F (trans A (T.le.trans T.le')) u))

lemma kill_comp (C : Type u) [CommRing C] [Algebra R C] (x : A →ₐ[R] C) :
    kill ((reduction J).obj (spec R C)) ((red J C).comp x) = redMap J x := AlgHom.ext fun a ↦ by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  rfl

/-- The map from the Lie algebra to the points which are trivial modulo `𝔞`. -/
noncomputable def lieToKer (C : Type u) [CommRing C] [Algebra R C] :
    lieKer F (C ⧸ extIdeal J C) ((C ⧸ extIdeal J C) ⊗[R] V) →* T.kerTrans F C :=
  ((T.sqZeroMap C).pointHom hF).codRestrict (T.kerTrans F C) fun l ↦
    (T.sqZeroMap C).pt_point_eq_one hF (trans C T.le) (fun n ↦ (T.trans_eq_zero_iff C _).mpr ⟨n, rfl⟩) l

lemma lieToKer_coe (C : Type u) [CommRing C] [Algebra R C] (l : lieKer F (C ⧸ extIdeal J C) ((C ⧸ extIdeal J C) ⊗[R] V)) :
    (T.lieToKer hF C l).1 = (T.sqZeroMap C).point hF l := rfl

lemma kerMap_lieToKer {C C' : Type u} [CommRing C] [Algebra R C] [CommRing C'] [Algebra R C'] (φ : C →ₐ[R] C')
    (l : lieKer F (C ⧸ extIdeal J C) ((C ⧸ extIdeal J C) ⊗[R] V)) :
    T.kerMap φ (T.lieToKer hF C l) = T.lieToKer hF C' (lieMap (redMap J φ) l) :=
  Subtype.ext ((T.sqZeroMap C).pt_point hF (T.sqZeroMap C') (redMap 𝔟 φ) (redMap J φ)
    (trans_comp_redMap (T.le.trans T.le') φ).symm (baseMap V (redMap J φ)).toAddMonoidHom (baseMap_smul (redMap J φ))
    (T.κ_natural φ) l)

lemma kerConj_lieToKer {C : Type u} [CommRing C] [Algebra R C] (g : Pt F (C ⧸ extIdeal 𝔟 C))
    (l : lieKer F (C ⧸ extIdeal J C) ((C ⧸ extIdeal J C) ⊗[R] V)) :
    T.kerConj g (T.lieToKer hF C l) = T.lieToKer hF C (lieConj V (pt F (T.proj C) g) l) :=
  Subtype.ext ((T.sqZeroMap C).conj_point hF g l)

lemma lieToKer_bijective (C : Type u) [CommRing C] [Algebra R C] [Module.Flat R C] :
    Function.Bijective (T.lieToKer (F := F) hF C) := by
  obtain ⟨h₁, h₂⟩ := (T.sqZeroMap C).point_bijective hF (trans_surjective T.le) (T.κ_injective C) (T.trans_eq_zero_iff C)
  refine ⟨fun l l' h ↦ h₁ (congrArg Subtype.val h), fun m ↦ ?_⟩
  obtain ⟨l, hl⟩ := (h₂ m.1).mp m.2
  exact ⟨l, Subtype.ext hl⟩

lemma proj_value (U : (AffOver R)ᵒᵖ) (x : (groupFunctor R A).obj U) : pt F (T.proj (alg U)) (value u U x) =
    valueK (pt F (trans A (T.le.trans T.le')) u) ((reduction J).obj U) (((groupFunctor R A).map (specMap (red J (alg U)))).hom x) := by
  rw [trans_value]
  exact congrArg (fun φ ↦ pt F φ (pt F (trans A (T.le.trans T.le')) u)) (kill_comp (alg U) (pointHom x)).symm

/-- The comparison of the module `C ↦ ker (F(C / 𝔟 C) → F(C / 𝔞 C))` with the Lie algebra. -/
noncomputable def comparison : GModuleComparison (T.kerModule hF hu) (lieModule hF hu₀ V) where
  β := reduction J
  α U := ((groupFunctor R A).map (specMap (red J (alg U)))).hom
  map_α _ _ := rfl
  θ U :=
    { toFun l := Additive.ofMul (T.lieToKer hF (alg U) (Additive.toMul l))
      map_zero' := congrArg Additive.ofMul (map_one (T.lieToKer hF (alg U)))
      map_add' _ _ := congrArg Additive.ofMul ((T.lieToKer hF (alg U)).map_mul' _ _) }
  map_θ f l := congrArg Additive.ofMul (T.kerMap_lieToKer hF (algHom f) (Additive.toMul l))
  θ_smul U x l := congrArg Additive.ofMul (((T.kerConj_lieToKer hF (value u U x) (Additive.toMul l)).trans
    (congrArg (fun g ↦ T.lieToKer hF (alg U) (lieConj V g (Additive.toMul l))) (T.proj_value U x))).symm)

/-- The two modules have the same cohomology, if `A` is flat. -/
theorem comparison_isGood [Module.Flat R A] : (T.comparison hF hu hu₀).IsGood := by
  intro n
  let z := powerPoint R A n
  refine ⟨z.obj, z.point, (z.isUniversalPt (isTerminalSpec R)).isVersalPt, ?_, ?_⟩
  · intro D y
    obtain ⟨f, hf, hf'⟩ := z.isUniversalPt (isTerminalSpec R) (V := (incl J).obj D) y
    refine ⟨(ObjectProperty.homMk (CommAlgCat.ofHom (kill D (algHom f))).op).op, ?_, ?_⟩
    · exact hf
    · intro g hg
      refine Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (Quiver.Hom.unop_inj (CommAlgCat.hom_ext (AlgHom.ext fun c ↦ ?_))))
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
      have h := hf' (specMap (red J (alg z.obj)) ≫ (incl J).map g) hg
      exact congr(algHom $h c)
  · have hflat : Module.Flat R (alg z.obj) := flat_powerPoint R A n
    exact T.lieToKer_bijective hF (alg z.obj)

end Comparison

section Theorems

open Limits

include hF in
/-- Let `u₁` be a homomorphism over `R / 𝔞` which lifts to a map of functors `u` over `R / 𝔟`. If `H²(H, Lie(F)(-, V)) = 0`, then `u₁`
lifts to a homomorphism over `R / 𝔟`. -/
theorem exists_isHomPoint [Module.Flat R A] {u₀ : Pt F (A ⧸ extIdeal J A)} (hu₀ : IsHomPoint F J u₀)
    (hV : IsZero ((GModule.cohomology _ _ 2).obj (lieModule hF hu₀ V))) {u : Pt F (A ⧸ extIdeal 𝔟 A)}
    (hu : IsHomPoint F 𝔞 (pt F (trans A T.le) u)) (hu' : pt F (trans A (T.le.trans T.le')) u = u₀) :
    ∃ u' : Pt F (A ⧸ extIdeal 𝔟 A), IsHomPoint F 𝔟 u' ∧ pt F (trans A T.le) u' = pt F (trans A T.le) u := by
  subst hu'
  have h₀ : HomLiftingData.obstruction (T.mapLift hF hu) = 0 := by
    have : Subsingleton ((GModule.cohomology _ _ 2).obj (lieModule hF hu₀ V)) := AddCommGrpCat.subsingleton_of_isZero hV
    obtain ⟨c, hc⟩ := (GModuleComparison.cohomologyEquiv (T.comparison_isGood hF hu hu₀) 1).surjective
      (HomLiftingData.obstruction (T.mapLift hF hu))
    rw [← hc, Subsingleton.elim c 0, map_zero]
  obtain ⟨g, hg⟩ := (HomLiftingData.obstruction_eq_zero_iff _).mp h₀
  refine ⟨_, isHomPoint_of_hom g, ?_⟩
  have h := congr((($hg).app (spec R A)).hom (idPoint A))
  exact h.trans (value_idPoint _)

include hF in
/-- Let `u` and `u'` be two homomorphisms over `R / 𝔟` which are equal over `R / 𝔞`. If `H¹(H, Lie(F)(-, V)) = 0`, they are conjugate by a
point of `F(R / 𝔟)` which is trivial over `R / 𝔞`. -/
theorem exists_conj [Module.Flat R A] {u₀ : Pt F (A ⧸ extIdeal J A)} (hu₀ : IsHomPoint F J u₀)
    (hV : IsZero ((GModule.cohomology _ _ 1).obj (lieModule hF hu₀ V))) {u u' : Pt F (A ⧸ extIdeal 𝔟 A)}
    (hu : IsHomPoint F 𝔟 u) (hu' : IsHomPoint F 𝔟 u') (huu' : pt F (trans A T.le) u = pt F (trans A T.le) u')
    (hu'' : pt F (trans A (T.le.trans T.le')) u = u₀) :
    ∃ g : Pt F (R ⧸ extIdeal 𝔟 R), pt F (trans R T.le) g = 1 ∧ u' = pt F (redMap 𝔟 (Algebra.ofId R A)) g * u *
      (pt F (redMap 𝔟 (Algebra.ofId R A)) g)⁻¹ := by
  subst hu''
  have hua : IsHomPoint F 𝔞 (pt F (trans A T.le) u) := by
    have h := congrArg (pt F (trans (A ⊗[R] A) T.le)) hu
    simp only [map_mul, pt_pt, trans_comp_redMap] at h
    simpa only [IsHomPoint, pt_pt] using h
  let L := T.liftingData hF hua
  have hL (w : Pt F (A ⧸ extIdeal 𝔟 A)) (hw : IsHomPoint F 𝔟 w) (hw' : pt F (trans A T.le) w = pt F (trans A T.le) u) :
      valueHom hw ≫ L.v = L.f := by
    ext U x
    change pt F (trans (alg U) T.le) (value w U x) = value (pt F (trans A T.le) u) U x
    rw [trans_value, hw']
  let s := HomLiftingData.MapLift.ofHom (L := L) (valueHom hu) (hL u hu rfl)
  let s' := HomLiftingData.MapLift.ofHom (L := L) (valueHom hu') (hL u' hu' huu'.symm)
  have hs : s.IsHom := HomLiftingData.MapLift.isHom_ofHom _ _
  have hs' : s'.IsHom := HomLiftingData.MapLift.isHom_ofHom _ _
  have h₀ : (T.kerModule hF hua).toCohomology 0
      ⟨HomLiftingData.diff s s', HomLiftingData.diff_mem_cocycles hs hs'⟩ = 0 := by
    have : Subsingleton ((GModule.cohomology _ _ 1).obj (lieModule hF hu₀ V)) := AddCommGrpCat.subsingleton_of_isZero hV
    obtain ⟨c, hc⟩ := (GModuleComparison.cohomologyEquiv (T.comparison_isGood hF hua hu₀) 0).surjective
      ((T.kerModule hF hua).toCohomology 0 ⟨HomLiftingData.diff s s', HomLiftingData.diff_mem_cocycles hs hs'⟩)
    rw [← hc, Subsingleton.elim c 0, map_zero]
  obtain ⟨m, hm⟩ := (HomLiftingData.toCohomology_diff_eq_zero_iff hs hs').mp h₀
  refine ⟨(T.kerVal hF hua (m.1 (spec R R))).1, (T.kerVal hF hua (m.1 (spec R R))).2, ?_⟩
  have h := congrArg (fun s : L.MapLift ↦ s.toFun (spec R A) (idPoint A)) hm
  have e₁ : s'.toFun (spec R A) (idPoint A) = u' := value_idPoint u'
  have e₂ : s.toFun (spec R A) (idPoint A) = u := value_idPoint u
  have e₃ : pt F (redMap 𝔟 (Algebra.ofId R A)) (T.kerVal hF hua (m.1 (spec R R))).1 =
      (T.kerVal hF hua (m.1 (spec R A))).1 := congrArg (fun y ↦ (T.kerVal hF hua y).1) (m.2 (specMap (Algebra.ofId R A)))
  rw [e₃]
  refine (e₁.symm.trans h.symm).trans ?_
  exact congrArg (fun w : Pt F (A ⧸ extIdeal 𝔟 A) ↦ (T.kerVal hF hua (m.1 (spec R A))).1 * w *
    ((T.kerVal hF hua (m.1 (spec R A))).1)⁻¹) e₂

end Theorems

end ThickeningModule

end GroupPoints
