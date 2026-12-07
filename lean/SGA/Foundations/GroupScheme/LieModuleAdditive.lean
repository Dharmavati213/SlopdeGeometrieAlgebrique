/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.HomDeformation

/-!
# The Lie algebra with values in a module, as an additive functor of the module

Let `V` be an `R`-module. The functor `D ↦ Lie(F)(D, D ⊗ V)` is additive in `V` (`lieModuleMap_add`). So if its cohomology in some degree is
zero for `V = R / J`, then it is zero for all finitely generated projective modules over `R / J`
(`isZero_cohomology_lieModule_of_retract`).

## References

* SGA 3, Exposé III, 2.7, 2.8.
-/

universe u

open CategoryTheory Opposite TensorProduct AffOver Limits

namespace GroupPoints

variable {R : Type u} [CommRing R] {F : CommAlgCat.{u} R ⥤ GrpCat.{u}} (hF : IsGluing F)

section Sum

variable {D N : Type u} [CommRing D] [Algebra R D] [AddCommGroup N] [Module D N] [Module Dᵐᵒᵖ N] [IsCentralScalar D N]
  [Module R N] [IsScalarTower R D N]

include hF in
/-- The product of two points of the Lie algebra is their image under the sum `(D ⊕ N) ×_D (D ⊕ N) → D ⊕ N`. -/
lemma pt_tszSum {x y : Pt F (Tsz D N)} (hx : x ∈ lieKer F D N) (hy : y ∈ lieKer F D N)
    (z : Pt F (fibre (tszFst R D N) (tszFst R D N))) (h₁ : pt F (fibreFst _ _) z = x) (h₂ : pt F (fibreSnd _ _) z = y) :
    pt F tszSum z = x * y := by
  have key : z = pt F (tszLeft R D N) x * pt F (tszRight R D N) y := by
    refine fibre_ext hF (tszFst_surjective R) ?_ ?_
    · rw [map_mul, pt_pt, pt_pt, tszLeft, tszRight, fibreFst_comp_fibreLift, fibreFst_comp_fibreLift, pt_id,
        pt_inl_fst_of_mem hy, mul_one, h₁]
    · rw [map_mul, pt_pt, pt_pt, tszLeft, tszRight, fibreSnd_comp_fibreLift, fibreSnd_comp_fibreLift, pt_id,
        pt_inl_fst_of_mem hx, one_mul, h₂]
  rw [key, map_mul, pt_pt, pt_pt, tszSum_comp_tszLeft, tszSum_comp_tszRight, pt_id, pt_id]

end Sum

section Maps

variable {V V' V'' : Type u} [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V'] [AddCommGroup V''] [Module R V'']
  {D D' : Type u} [CommRing D] [Algebra R D] [CommRing D'] [Algebra R D']

/-- The map `D ⊕ (D ⊗ V) → D ⊕ (D ⊗ V')` defined by a linear map `V → V'`. -/
noncomputable abbrev tszCoeff (D : Type u) [CommRing D] [Algebra R D] (f : V →ₗ[R] V') : Tsz D (D ⊗[R] V) →ₐ[R] Tsz D (D ⊗[R] V') :=
  tszMap (AlgHom.id R D) (f.baseChange D).toAddMonoidHom fun d n ↦ map_smul (f.baseChange D) d n

lemma fst_tszCoeff (f : V →ₗ[R] V') (x : Tsz D (D ⊗[R] V)) : (tszCoeff D f x).fst = x.fst :=
  fst_tszMap (AlgHom.id R D) _ (fun d n ↦ map_smul (f.baseChange D) d n) x

lemma snd_tszCoeff (f : V →ₗ[R] V') (x : Tsz D (D ⊗[R] V)) : (tszCoeff D f x).snd = f.baseChange D x.snd :=
  snd_tszMap (AlgHom.id R D) _ (fun d n ↦ map_smul (f.baseChange D) d n) x

lemma tszCoeff_comp (f : V →ₗ[R] V') (g : V' →ₗ[R] V'') : (tszCoeff D g).comp (tszCoeff D f) = tszCoeff D (g ∘ₗ f) := by
  refine AlgHom.ext fun x ↦ TrivSqZeroExt.ext ?_ ?_
  · exact (fst_tszCoeff g _).trans ((fst_tszCoeff f x).trans (fst_tszCoeff (g ∘ₗ f) x).symm)
  · refine (snd_tszCoeff g _).trans (((congrArg (g.baseChange D) (snd_tszCoeff f x))).trans ?_)
    refine Eq.trans ?_ (snd_tszCoeff (g ∘ₗ f) x).symm
    exact congr($(LinearMap.baseChange_comp (A := D) f g) x.snd).symm

lemma tszCoeff_id : tszCoeff D (LinearMap.id : V →ₗ[R] V) = AlgHom.id R _ := by
  refine AlgHom.ext fun x ↦ TrivSqZeroExt.ext (fst_tszCoeff _ x) ((snd_tszCoeff _ x).trans ?_)
  exact congr($(LinearMap.baseChange_id (R := R) (A := D) (M := V)) x.snd)

lemma tszCoeff_comp_tszInl (f : V →ₗ[R] V') : (tszCoeff D f).comp (tszInl R D (D ⊗[R] V)) = tszInl R D (D ⊗[R] V') :=
  tszMap_comp_tszInl _ _ _

lemma tszFst_comp_tszCoeff (f : V →ₗ[R] V') : (tszFst R D (D ⊗[R] V')).comp (tszCoeff D f) = tszFst R D (D ⊗[R] V) :=
  tszFst_comp_tszMap _ _ _

lemma tszBase_comp_tszCoeff (φ : D →ₐ[R] D') (f : V →ₗ[R] V') :
    (tszBase V' φ).comp (tszCoeff D f) = (tszCoeff D' f).comp (tszBase V φ) := by
  refine AlgHom.ext fun x ↦ TrivSqZeroExt.ext ?_ ?_
  · refine (fst_tszMap φ _ (baseMap_smul φ) _).trans ((congrArg φ (fst_tszCoeff f x)).trans ?_)
    exact ((fst_tszCoeff f _).trans (fst_tszMap φ _ (baseMap_smul φ) x)).symm
  · refine (snd_tszMap φ _ (baseMap_smul φ) _).trans ((congrArg (baseMap V' φ) (snd_tszCoeff f x)).trans ?_)
    refine Eq.trans ?_ ((snd_tszCoeff f _).trans
      (congrArg (f.baseChange D') (snd_tszMap φ _ (baseMap_smul φ) x))).symm
    change baseMap V' φ (f.baseChange D x.snd) = f.baseChange D' (baseMap V φ x.snd)
    generalize x.snd = n
    induction n using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul d v => rfl

/-- The map on Lie algebras defined by a linear map. -/
noncomputable def lieCoeff (f : V →ₗ[R] V') : lieKer F D (D ⊗[R] V) →* lieKer F D (D ⊗[R] V') where
  toFun x := ⟨pt F (tszCoeff D f) x.1, by rw [mem_lieKer, pt_pt, tszFst_comp_tszCoeff, mem_lieKer.mp x.2]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

lemma lieCoeff_coe (f : V →ₗ[R] V') (x : lieKer F D (D ⊗[R] V)) : (lieCoeff f x).1 = pt F (tszCoeff D f) x.1 := rfl

lemma lieCoeff_id (x : lieKer F D (D ⊗[R] V)) : lieCoeff LinearMap.id x = x :=
  Subtype.ext (by rw [lieCoeff_coe, tszCoeff_id, pt_id])

lemma lieCoeff_comp (f : V →ₗ[R] V') (g : V' →ₗ[R] V'') (x : lieKer F D (D ⊗[R] V)) :
    lieCoeff (g ∘ₗ f) x = lieCoeff g (lieCoeff f x) :=
  Subtype.ext (by rw [lieCoeff_coe, lieCoeff_coe, lieCoeff_coe, pt_pt, tszCoeff_comp])

lemma lieMap_lieCoeff (φ : D →ₐ[R] D') (f : V →ₗ[R] V') (x : lieKer F D (D ⊗[R] V)) :
    lieMap φ (lieCoeff f x) = lieCoeff f (lieMap φ x) := Subtype.ext (by
  change pt F (tszBase V' φ) (pt F (tszCoeff D f) x.1) = pt F (tszCoeff D' f) (pt F (tszBase V φ) x.1)
  rw [pt_pt, pt_pt, tszBase_comp_tszCoeff])

lemma lieConj_lieCoeff (g : Pt F D) (f : V →ₗ[R] V') (x : lieKer F D (D ⊗[R] V)) :
    lieConj V' g (lieCoeff f x) = lieCoeff f (lieConj V g x) := Subtype.ext (by
  rw [lieConj_coe, lieCoeff_coe, lieCoeff_coe, lieConj_coe, map_mul, map_mul, map_inv, pt_pt, tszCoeff_comp_tszInl])

include hF in
/-- The map on Lie algebras is additive in the linear map. -/
lemma lieCoeff_add (f g : V →ₗ[R] V') (x : lieKer F D (D ⊗[R] V)) : lieCoeff (f + g) x = lieCoeff f x * lieCoeff g x := by
  let l : Tsz D (D ⊗[R] V) →ₐ[R] fibre (tszFst R D (D ⊗[R] V')) (tszFst R D (D ⊗[R] V')) :=
    fibreLift (tszCoeff D f) (tszCoeff D g) (by rw [tszFst_comp_tszCoeff, tszFst_comp_tszCoeff])
  have hl : tszSum.comp l = tszCoeff D (f + g) := AlgHom.ext fun y ↦ TrivSqZeroExt.ext (by
    refine (add_zero _).trans ((fst_tszCoeff f y).trans (fst_tszCoeff (f + g) y).symm)) (by
    refine (congrArg₂ (· + ·) (snd_tszCoeff f y) (snd_tszCoeff g y)).trans ?_
    exact (congr($(LinearMap.baseChange_add (A := D) f g) y.snd).symm).trans (snd_tszCoeff (f + g) y).symm)
  refine Subtype.ext ?_
  have e₁ : pt F (tszSum (R := R) (D := D) (N := D ⊗[R] V')) (pt F l x.1) = pt F (tszCoeff D (f + g)) x.1 := by
    rw [pt_pt, hl]
  refine e₁.symm.trans (pt_tszSum hF (lieCoeff f x).2 (lieCoeff g x).2 _ ?_ ?_)
  · rw [pt_pt, fibreFst_comp_fibreLift, lieCoeff_coe]
  · rw [pt_pt, fibreSnd_comp_fibreLift, lieCoeff_coe]

end Maps

section Module

variable {J : Ideal R} {A : Type u} [CommRing A] [HopfAlgebra R A] {u : Pt F (A ⧸ extIdeal J A)} (hu : IsHomPoint F J u)
  {V V' V'' : Type u} [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V'] [AddCommGroup V''] [Module R V'']

/-- The map of modules over the group functor of `Spec A` defined by a linear map. -/
noncomputable def lieModuleMap (f : V →ₗ[R] V') : lieModule hF hu V ⟶ lieModule hF hu V' :=
  GModuleData.homMk (P := lieModuleData hF hu V) (Q := lieModuleData hF hu V')
    (fun D ↦
      { toFun l := Additive.ofMul (lieCoeff (F := F) (D := algK D) f (Additive.toMul l))
        map_zero' := congrArg Additive.ofMul (map_one (lieCoeff (F := F) (D := algK D) f))
        map_add' _ _ := congrArg Additive.ofMul ((lieCoeff (F := F) (D := algK D) f).map_mul' _ _) })
    (fun _ _ φ x ↦ congrArg Additive.ofMul (lieMap_lieCoeff (algHomK φ) f (Additive.toMul x)).symm)
    (fun D x l ↦ congrArg Additive.ofMul (lieConj_lieCoeff (valueK u D x) f (Additive.toMul l)).symm)

lemma lieModuleMap_id : lieModuleMap hF hu (LinearMap.id : V →ₗ[R] V) = 𝟙 _ :=
  GModuleData.homMk_ext fun D x ↦
    congrArg Additive.ofMul (lieCoeff_id (Additive.toMul (show Additive (lieKer F (algK D) (algK D ⊗[R] V)) from x)))

lemma lieModuleMap_comp (f : V →ₗ[R] V') (g : V' →ₗ[R] V'') :
    lieModuleMap hF hu (g ∘ₗ f) = lieModuleMap hF hu f ≫ lieModuleMap hF hu g :=
  GModuleData.homMk_ext fun D x ↦
    congrArg Additive.ofMul (lieCoeff_comp f g (Additive.toMul (show Additive (lieKer F (algK D) (algK D ⊗[R] V)) from x)))

lemma lieModuleMap_add (f g : V →ₗ[R] V') : lieModuleMap hF hu (f + g) = lieModuleMap hF hu f + lieModuleMap hF hu g :=
  GModuleData.homMk_ext fun D x ↦
    congrArg Additive.ofMul (lieCoeff_add hF f g (Additive.toMul (show Additive (lieKer F (algK D) (algK D ⊗[R] V)) from x)))

/-- The maps of modules defined by linear maps, as an additive map. -/
noncomputable def lieModuleMapHom : (V →ₗ[R] V') →+ (lieModule hF hu V ⟶ lieModule hF hu V') where
  toFun := lieModuleMap hF hu
  map_zero' := by
    have h := lieModuleMap_add hF hu (0 : V →ₗ[R] V') 0
    rw [add_zero] at h
    exact left_eq_add.mp h
  map_add' := lieModuleMap_add hF hu

/-- If the cohomology of `D ↦ Lie(F)(D, D ⊗ W)` is zero, it is zero for every direct factor `V` of a finite direct sum of copies of `W`. -/
theorem isZero_cohomology_lieModule_of_retract {W : Type u} [AddCommGroup W] [Module R W] {k m : ℕ}
    (hW : IsZero ((GModule.cohomology _ _ k).obj (lieModule hF hu W))) (i : V →ₗ[R] (Fin m → W)) (p : (Fin m → W) →ₗ[R] V)
    (hip : p ∘ₗ i = LinearMap.id) : IsZero ((GModule.cohomology _ _ k).obj (lieModule hF hu V)) := by
  rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id, ← lieModuleMap_id]
  have h : (LinearMap.id : V →ₗ[R] V) =
      ∑ j : Fin m, (p ∘ₗ LinearMap.single R (fun _ : Fin m ↦ W) j) ∘ₗ (LinearMap.proj j ∘ₗ i) := by
    rw [← hip]
    refine LinearMap.ext fun v ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.proj_apply]
    rw [← map_sum]
    congr 1
    exact (Finset.univ_sum_single (i v)).symm
  have h' : lieModuleMap hF hu (LinearMap.id : V →ₗ[R] V) =
      ∑ j : Fin m, lieModuleMap hF hu (LinearMap.proj j ∘ₗ i) ≫
        lieModuleMap hF hu (p ∘ₗ LinearMap.single R (fun _ : Fin m ↦ W) j) := by
    conv_lhs => rw [h]
    refine (map_sum (lieModuleMapHom hF hu) _ _).trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    exact lieModuleMap_comp hF hu _ _
  rw [h', Functor.map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Functor.map_comp, hW.eq_of_tgt ((GModule.cohomology _ _ k).map (lieModuleMap hF hu (LinearMap.proj j ∘ₗ i))) 0, zero_comp]

end Module

end GroupPoints
