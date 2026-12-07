/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXVI.FieldInvarianceAnyScheme
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DirectImageCohomologyEdge
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.FirstFailureFunctionField
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.SmoothLimitBaseChangeStalks

/-!
# SGA 4, Exposé XVI, 1.6, for abelian sheaves

Let `k ⊂ K` be separably closed fields, `X` any scheme over `k`, and `p : X_K → X` the projection. Let `F` be a torsion
abelian sheaf on `X`, with orders that are invertible in `k`. Then `H^q(X, F) → H^q(X_K, p^* F)` is bijective for every `q`
(`bijective_sheafH_of_isSepClosed`). Moreover `F → p_* p^* F` is an isomorphism
(`isIso_unit_of_isSepClosed`), and `R^q p_* (p^* F) = 0` for `q ≥ 1` (`isZero_higherDirectImage_of_isSepClosed`).

The file `FieldInvarianceAnyScheme` has this for complexes, with cohomology written as maps in the derived category.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace SGA.SGA4.ExposeXVI

open Stacks.EtaleCohomology Stacks.EtaleCohomology.FirstFailureFunctionField

attribute [local instance] HasDerivedCategory.standard

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsSepClosed k] [IsSepClosed K]
  {X XK : Scheme.{u}} (f : X ⟶ Spec (.of k)) (p : XK ⟶ X) (fK : XK ⟶ Spec (.of K))
  (sq : IsPullback p fK f (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})

omit [IsSepClosed k] in
/-- A sheaf whose stalks are torsion of orders invertible in `k` satisfies the torsion condition of Stacks. -/
theorem hasTorsionOrdersInvertibleOn_spec
    (hF : ∀ (t : GeometricPoint X) (a : (Scheme.etaleStalkAb t).obj F), ∃ n : ℕ, (n : k) ≠ 0 ∧ n • a = 0) :
    HasTorsionOrdersInvertibleOn (Spec (.of k)) F := by
  refine (hasTorsionOrdersInvertibleOn_iff_forall_smallEtaleStalkAb F).2 fun t a => ?_
  obtain ⟨n, hn, ha⟩ := hF t a
  refine ⟨n, Nat.pos_of_ne_zero fun h => hn (by rw [h, Nat.cast_zero]), ?_, ha⟩
  have h := (IsUnit.mk0 (n : k) hn).map (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  rwa [map_natCast, ← Int.cast_natCast] at h

include sq in
/-- XVI.1.6, local form, degree zero: under the hypotheses of `bijective_sheafH_of_isSepClosed`, the arrow `F → p_* p^* F`
is an isomorphism. -/
theorem isIso_unit_of_isSepClosed
    (hF : ∀ (t : GeometricPoint X) (a : (Scheme.etaleStalkAb t).obj F), ∃ n : ℕ, (n : k) ≠ 0 ∧ n • a = 0) :
    IsIso ((smallEtaleAdjunctionAb p).unit.app F) := by
  have hE := hasTorsionOrdersInvertibleOn_homology_single (hasTorsionOrdersInvertibleOn_spec F hF)
  have hD := isIso_derivedUnit_baseChange_of_isSepClosed f p fK sq _ hE
  let s := DerivedCategory.Plus.singleFunctor (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) 0
  let sK := DerivedCategory.Plus.singleFunctor (Sheaf XK.smallEtaleTopology AddCommGrpCat.{u + 1}) 0
  let e : smallEtalePullbackAb p ⋙ sK ≅ s ⋙ (smallEtalePullbackAb p).rightDerivedFunctorPlus :=
    Stacks.DerivedFunctor.exactSingleFunctorRightDerivedPlusIso (smallEtalePullbackAb p) 0
  have hb : ∀ A : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1},
      Function.Bijective (fun φ : A ⟶ F => (smallEtalePullbackAb p).map φ) := by
    intro A
    have h₁ := bijective_map_of_isIso_unit (smallEtaleAdjunctionAb p).rightDerivedFunctorPlus (s.obj A) (s.obj F) hD
    have h₂ : Function.Bijective (fun φ : A ⟶ F =>
        (smallEtalePullbackAb p).rightDerivedFunctorPlus.map (s.map φ)) :=
      h₁.comp ((Functor.FullyFaithful.ofFullyFaithful s).homEquiv).bijective
    have h₃ : ∀ φ : A ⟶ F, (smallEtalePullbackAb p).rightDerivedFunctorPlus.map (s.map φ) =
        e.inv.app A ≫ sK.map ((smallEtalePullbackAb p).map φ) ≫ e.hom.app F := fun φ => by
      have h := e.hom.naturality φ
      rw [show sK.map ((smallEtalePullbackAb p).map φ) ≫ e.hom.app F = e.hom.app A ≫
        (smallEtalePullbackAb p).rightDerivedFunctorPlus.map (s.map φ) from h, Iso.inv_hom_id_app_assoc]
    constructor
    · intro φ ψ h
      refine h₂.1 ?_
      dsimp only at h ⊢
      rw [h₃, h₃, h]
    · intro χ
      obtain ⟨φ, hφ⟩ := h₂.2 (e.inv.app A ≫ sK.map χ ≫ e.hom.app F)
      refine ⟨φ, sK.map_injective ?_⟩
      dsimp only at hφ ⊢
      rw [h₃] at hφ
      exact (cancel_mono (e.hom.app F)).1 ((cancel_epi (e.inv.app A)).1 hφ)
  have hu : ∀ A : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1},
      Function.Bijective (fun φ : A ⟶ F => φ ≫ (smallEtaleAdjunctionAb p).unit.app F) := by
    intro A
    have h := ((smallEtaleAdjunctionAb p).homEquiv A ((smallEtalePullbackAb p).obj F)).bijective.comp (hb A)
    refine Eq.mpr (congrArg Function.Bijective (funext fun φ => ?_)) h
    rw [Function.comp_apply, Adjunction.homEquiv_unit]
    exact (smallEtaleAdjunctionAb p).unit.naturality φ
  obtain ⟨r, hr⟩ := (hu _).2 (𝟙 _)
  refine ⟨r, (hu F).1 ?_, hr⟩
  dsimp only at hr ⊢
  rw [Category.assoc, hr, Category.comp_id]
  exact (Category.id_comp _).symm

include sq in
/-- XVI.1.6, local form, positive degrees: under the hypotheses of `bijective_sheafH_of_isSepClosed`, one has
`R^q p_* (p^* F) = 0` for `q ≥ 1`. -/
theorem isZero_higherDirectImage_of_isSepClosed
    (hF : ∀ (t : GeometricPoint X) (a : (Scheme.etaleStalkAb t).obj F), ∃ n : ℕ, (n : k) ≠ 0 ∧ n • a = 0)
    (q : ℕ) (hq : 1 ≤ q) :
    IsZero ((Scheme.etaleHigherDirectImage p q).obj ((Scheme.etalePullbackAb p).obj F)) := by
  have hE := hasTorsionOrdersInvertibleOn_homology_single (hasTorsionOrdersInvertibleOn_spec F hF)
  have hD := isIso_derivedUnit_baseChange_of_isSepClosed f p fK sq _ hE
  have hz : IsZero ((DerivedCategory.Plus.homologyFunctor
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (q : ℤ)).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) :=
    DerivedCategory.Plus.isZero_homology_of_isLE _ 0 (q : ℤ) (by omega)
  have i₁ := (DerivedCategory.Plus.homologyFunctor
    (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (q : ℤ)).mapIso
      (@asIso _ _ _ _ ((smallEtaleAdjunctionAb p).rightDerivedFunctorPlus.unit.app
        ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) hD)
  have h₁ : IsZero (((smallEtalePushforwardAb p).rightDerived q).obj ((smallEtalePullbackAb p).obj F)) :=
    (hz.of_iso i₁.symm).of_iso ((baseChangeTargetIso (X' := X) (T := X) p p q).app F)
  exact h₁.of_iso (((smallEtalePushforwardAb p).rightDerived q).mapIso
    ((Scheme.etalePullbackAbIsoSmallEtalePullbackAb p).app F))

include sq in
/-- XVI.1.6, abelian sheaves: let `K/k` be an extension of separably closed fields, `X` any scheme over `k`, and
`p : X_K ⟶ X` its base change. Let `F` be an abelian sheaf on `X` such that each element of each stalk is killed by an
integer which is invertible in `k`. Then `H^q(X, F) → H^q(X_K, p^* F)` is bijective for every `q`. SGA has the same
condition, written with a set of primes `L` that does not contain the characteristic. -/
theorem bijective_sheafH_of_isSepClosed
    (hF : ∀ (t : GeometricPoint X) (a : (Scheme.etaleStalkAb t).obj F), ∃ n : ℕ, (n : k) ≠ 0 ∧ n • a = 0) (q : ℕ) :
    Function.Bijective (etaleCohomologyRestrictionMap.{u, 0, u + 1} p F q) := by
  have hu : IsIso ((etaleAbelianInverseImageDirectImageAdj.{u, 0} p).unit.app F) := by
    have h := isIso_unit_of_isSepClosed f p fK sq F hF
    have e := Adjunction.unit_leftAdjointUniq_hom_app (smallEtaleAdjunctionAb p)
      (etaleAbelianInverseImageDirectImageAdj.{u, 0} p) F
    rw [← e]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h (Functor.map_isIso _ _)
  have hedge := bijective_etaleCohomologyDirectImageEdge.{u, 0, u + 1} p q ((etaleAbelianInverseImage.{u, 0} p).obj F)
    fun n hn => isZero_higherDirectImage_of_isSepClosed f p fK sq F hF n hn
  let i := asIso ((etaleAbelianInverseImageDirectImageAdj.{u, 0} p).unit.app F)
  have hmap : Function.Bijective (Sheaf.H.map.{u + 1} i.hom q) := by
    constructor
    · intro x y hxy
      have h := congrArg (Sheaf.H.map.{u + 1} i.inv q) hxy
      simp only [Sheaf.H.map_apply, Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀,
        Iso.hom_inv_id, Abelian.Ext.comp_mk₀_id] at h
      exact h
    · intro y
      refine ⟨Sheaf.H.map.{u + 1} i.inv q y, ?_⟩
      simp only [Sheaf.H.map_apply, Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀,
        Iso.inv_hom_id, Abelian.Ext.comp_mk₀_id]
  have key : ∀ x : Sheaf.H.{u + 1} F q,
      etaleCohomologyDirectImageEdge.{u, 0, u + 1} p ((etaleAbelianInverseImage.{u, 0} p).obj F) q
        (Sheaf.H.map.{u + 1} i.hom q x) = etaleCohomologyRestrictionMap.{u, 0, u + 1} p F q x := by
    intro x
    rw [etaleCohomologyDirectImageEdge_apply, Sheaf.H.map_apply, Sheaf.H.map_apply,
      etaleCohomologyRestrictionMap_comp_mk₀.{u, 0, u + 1}, Abelian.Ext.comp_assoc_of_third_deg_zero,
      Abelian.Ext.mk₀_comp_mk₀]
    have ht : (etaleAbelianInverseImage.{u, 0} p).map i.hom ≫
        (etaleAbelianInverseImageDirectImageAdj.{u, 0} p).counit.app ((etaleAbelianInverseImage.{u, 0} p).obj F) =
          𝟙 _ := (etaleAbelianInverseImageDirectImageAdj.{u, 0} p).left_triangle_components F
    rw [ht]
    exact Abelian.Ext.comp_mk₀_id _
  have h := hedge.comp hmap
  exact (funext key : _ = _) ▸ h

end SGA.SGA4.ExposeXVI
