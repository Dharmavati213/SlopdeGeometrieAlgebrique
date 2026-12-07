/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.LocalAcyclicityFlatReduced
import SGA.Foundations.Etale.LocalAcyclicityMilnorOfBaseChange
import SGA.Foundations.Smooth.GeometricallyReduced
import SGA.Foundations.StrictHenselizationWeaklyEtale
import StacksFrontier.AlgebraicGeometry.Morphisms.WeaklyEtale.Normal
import StacksFrontier.AlgebraicGeometry.ProEtale.Site.GeometricPointStalk

/-!
# Strict localizations are weakly étale

* `Scheme.Hom.weaklyEtale_fromSpecStrictLocalization`: `Spec 𝒪^{sh}_{X,x̄} ⟶ X` is weakly étale.
* `weaklyEtale_SpecMap_stalkMap`: so are the maps of spectra of local rings of a weakly étale
  morphism.
* `isDomain_of_weaklyEtale_SpecMap`: a local ring which is weakly étale over a normal local domain
  is a domain (Stacks 0950).
* `Scheme.Hom.connectedSpace_milnorFibre_of_smooth_opens`: the Milnor fibres of a morphism which is
  smooth near the point are connected (SGA 4 XV 2.1 in degree `0`; Stacks 0EYS).
-/

universe u

open CategoryTheory Limits IsLocalRing

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- The canonical morphism `Spec 𝒪^{sh}_{X,x̄} ⟶ X` is weakly étale. -/
instance Scheme.Hom.weaklyEtale_fromSpecStrictLocalization {Ω : Type u} [Field Ω]
    (ξ : Spec (.of Ω) ⟶ X) : WeaklyEtale ξ.fromSpecStrictLocalization := by
  have h₁ : WeaklyEtale (Spec.map ξ.toStrictLocalization) := by
    apply weaklyEtale_specMap
    let := ξ.stalkAlgebra
    have e : ξ.toStrictLocalization.hom.toAlgebra =
        (inferInstance : Algebra (X.presheaf.stalk ξ.imagePoint) ξ.strictLocalization) :=
      Algebra.algebra_ext _ _ fun _ ↦ rfl
    rw [e]
    exact IsLocalRing.StrictHenselization.weaklyEtale (X.presheaf.stalk ξ.imagePoint) Ω
  have h₂ := weaklyEtale_fromSpecStalk X ξ.imagePoint
  exact inferInstanceAs (WeaklyEtale (Spec.map ξ.toStrictLocalization ≫
    X.fromSpecStalk ξ.imagePoint))

/-- The map of spectra of local rings induced by a weakly étale morphism is weakly étale. -/
theorem weaklyEtale_SpecMap_stalkMap (f : X ⟶ S) [WeaklyEtale f] (x : X) :
    WeaklyEtale (Spec.map (f.stalkMap x)) := by
  have h₁ := weaklyEtale_fromSpecStalk X x
  have h₂ := weaklyEtale_fromSpecStalk S (f x)
  have h₃ : WeaklyEtale (Spec.map (f.stalkMap x) ≫ S.fromSpecStalk (f x)) := by
    rw [Scheme.SpecMap_stalkMap_fromSpecStalk]
    infer_instance
  exact WeaklyEtale.of_comp _ (S.fromSpecStalk (f x))

/-- A local ring which is weakly étale over a normal domain is a domain (Stacks 0950). -/
theorem isDomain_of_weaklyEtale_SpecMap {Q R : CommRingCat.{u}} [IsDomain Q]
    [IsIntegrallyClosed Q] [IsLocalRing R] (φ : Q ⟶ R) [WeaklyEtale (Spec.map φ)] :
    IsDomain R := by
  have : IsNormal (Spec Q) := isNormal_spec_of_isIntegrallyClosed Q
  have := isNormal_of_weaklyEtale (Spec.map φ)
  have h := IsNormal.stalk_isDomain (X := Spec R) (closedPoint R)
  exact (stalkClosedPointIso R).commRingCatIsoToRingEquiv.symm.injective.isDomain
    (stalkClosedPointIso R).commRingCatIsoToRingEquiv.symm.toRingHom

/-- Smooth morphisms are universally `0`-acyclic (Stacks 0EYS). -/
theorem Scheme.Hom.isUniversallyZeroAcyclicBaseChange_of_smooth (f : X ⟶ S) [Smooth f] :
    f.IsUniversallyZeroAcyclicBaseChange :=
  f.isUniversallyZeroAcyclicBaseChange_of_flat_of_geometricallyReduced

/-- The Milnor fibres of a morphism which is smooth near the image of the geometric point are
connected (SGA 4 XV 2.1 in degree `0`; Stacks 0EYS). -/
theorem Scheme.Hom.connectedSpace_milnorFibre_of_smooth_opens (p : X ⟶ S) {W : X.Opens}
    [Smooth (W.ι ≫ p)] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X)
    (hξ : ξ.imagePoint ∈ W) {K : Type u} [Field K] [IsSepClosed K]
    (t : Spec (.of K) ⟶ Spec (ξ ≫ p).strictLocalization) :
    ConnectedSpace ↥(pullback (p.strictLocalizationMap ξ) t) := by
  have hr : Set.range ξ ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    have : y = closedPoint Ω := Subsingleton.elim _ _
    subst this
    exact hξ
  obtain ⟨ξ', rfl⟩ : ∃ ξ' : Spec (.of Ω) ⟶ W, ξ' ≫ W.ι = ξ :=
    ⟨IsOpenImmersion.lift W.ι ξ hr, IsOpenImmersion.lift_fac _ _ _⟩
  let c := (Scheme.Hom.strictLocalizationIsoOfEq (Category.assoc ξ' W.ι p))
  have hcomp := Scheme.Hom.strictLocalizationMap_comp p W.ι ξ'
  have hconn : ConnectedSpace ↥(pullback ((W.ι ≫ p).strictLocalizationMap ξ') (t ≫ c.hom)) :=
    Scheme.Hom.connectedSpace_milnorFibre_of_forall_isIso_etaleBaseChangeMap
      (fun _ _ s s' f' h _ _ g _ _ i e hsq F ↦
        isUniversallyZeroAcyclicBaseChange_of_smooth (W.ι ≫ p) s s' f' h g i e hsq F) ξ' (t ≫ c.hom)
  let m : pullback ((W.ι ≫ p).strictLocalizationMap ξ') (t ≫ c.hom) ⟶
      pullback (p.strictLocalizationMap (ξ' ≫ W.ι)) t :=
    pullback.map _ _ _ _ (W.ι.strictLocalizationMap ξ') (𝟙 _) c.inv
      (by
        rw [hcomp]
        exact (Category.assoc _ _ _).trans (congr_arg _ ((Category.assoc _ _ _).trans
          ((congr_arg _ c.hom_inv_id).trans (Category.comp_id _)))))
      ((Category.assoc _ _ _).trans ((congr_arg _ c.hom_inv_id).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm)))
  have : IsIso m := pullback.map_isIso _ _ _ _ _ _ _ _ _
  exact (asIso m).hom.homeomorph.connectedSpace_iff.1 hconn

end AlgebraicGeometry
