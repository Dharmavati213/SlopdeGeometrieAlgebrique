/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.GenericLocalAsphericity

/-!
# SGA 1, Exposé XIII, 3.3 and 3.4 a)

* `genericLocalAsphericityStatement`: XIII 3.3.
* `isUniversallyLocallyOneAspherical_of_field`: XIII 3.4 a). A scheme of finite type over a field `k` is universally locally `1`-aspherical for the primes which are
  invertible in `k`, if the schemes of finite type over an algebraic closure of `k` can be desingularized.
* `isUniversallyLocallyZeroAcyclic_of_field`: a scheme of finite type over a field is universally locally `0`-acyclic. This needs no resolution of singularities.

The hypothesis on resolution is the one of SGA. As everywhere in §3, it is only asked for integral schemes.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

/-- The dimension of a scheme does not increase after an algebraic extension of the base field. -/
lemma topologicalKrullDim_pullback_specMap_comp_le {X S : Scheme.{u}} (f : X ⟶ S) {k K : Type u} [Field k] [Field K] (φ : CommRingCat.of k ⟶ .of K)
    (hφ : φ.hom.IsIntegral) (s : Spec (.of k) ⟶ S) :
    topologicalKrullDim ↥(pullback f (Spec.map φ ≫ s) : Scheme.{u}) ≤ topologicalKrullDim ↥(pullback f s : Scheme.{u}) := by
  let c : pullback f (Spec.map φ ≫ s) ⟶ pullback f s := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map φ) (by rw [Category.assoc, pullback.condition])
  have hc₁ : c ≫ pullback.fst f s = pullback.fst _ _ := pullback.lift_fst _ _ _
  have hc₂ : c ≫ pullback.snd f s = pullback.snd _ _ ≫ Spec.map φ := pullback.lift_snd _ _ _
  have hc : IsPullback c (pullback.snd f (Spec.map φ ≫ s)) (pullback.snd f s) (Spec.map φ) := by
    refine IsPullback.of_right (h₁₂ := pullback.fst f s) (h₂₂ := s) (v₁₃ := f) ?_ hc₂ (IsPullback.of_hasPullback _ _)
    rw [hc₁]
    exact IsPullback.of_hasPullback _ _
  have hi : IsIntegralHom (Spec.map φ) := IsIntegralHom.SpecMap_iff.2 hφ
  have hci : IsIntegralHom c := MorphismProperty.of_isPullback hc.flip hi
  exact c.topologicalKrullDim_le_of_isIntegralHom

/-- **XIII 3.3**: the statement `GenericLocalAsphericityStatement`. SGA asks that all schemes of finite type of dimension at most `dim X_s` over an algebraic closure of `κ(s)`
can be desingularized. Here this is asked for integral schemes. -/
theorem genericLocalAsphericityStatement : GenericLocalAsphericityStatement.{u} := by
  intro X S _ f _ _ _ hres
  let η := genericPoint S
  let φ : CommRingCat.of (S.residueField η) ⟶ .of (AlgebraicClosure (S.residueField η)) := CommRingCat.ofHom (algebraMap _ _)
  have hφ : φ.hom.IsIntegral := algebraMap_isIntegral_iff.2 inferInstance
  let ρ : Spec (.of (AlgebraicClosure (S.residueField η))) ⟶ S := Spec.map φ ≫ S.fromSpecResidueField η
  have hρ : ρ.IsAlgebraicPoint := isAlgebraicPoint_of_eq φ hφ rfl
  have hgen : ρ (closedPoint _) = genericPoint S := (Scheme.Hom.comp_apply _ _ _).trans (Scheme.fromSpecResidueField_apply η _)
  exact exists_isUniversallyLocallyOneAspherical f ρ hρ hgen hres (topologicalKrullDim_pullback_specMap_comp_le f φ hφ (S.fromSpecResidueField η))

section Field

/-- An algebraic extension of a field gives an algebraic geometric point. -/
lemma isAlgebraicPoint_specMap_of_isIntegral {k K : Type u} [Field k] [Field K] (φ : CommRingCat.of k ⟶ .of K) (hφ : φ.hom.IsIntegral) :
    (Spec.map φ).IsAlgebraicPoint := by
  have h₁ : IsIntegralHom (Spec.map φ) := IsIntegralHom.SpecMap_iff.2 hφ
  have h₂ : Scheme.Hom.IsAlgebraicPoint (𝟙 (Spec (.of K))) := isAlgebraicPoint_of_mono _
  have h₃ := isAlgebraicPoint_comp_isIntegralHom h₂ (Spec.map φ)
  rwa [Category.id_comp] at h₃

/-- **XIII 3.4 a)**, for any algebraically closed field `K` which is algebraic over `k`. -/
theorem isUniversallyLocallyOneAspherical_of_specMap {k K : Type u} [Field k] [Field K] [IsAlgClosed K] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    [QuasiCompact f] [QuasiSeparated f] (φ : CommRingCat.of k ⟶ .of K) (hφ : φ.hom.IsIntegral) (hres : DesingularizableUpTo K (topologicalKrullDim X)) :
    ∃ V : (Spec (.of k)).Opens, (V : Set (Spec (.of k))).Nonempty ∧
      IsUniversallyLocallyOneAspherical (primesInvertibleOn (Spec (.of k))) (pullback.snd f V.ι) := by
  have h₁ : IsIntegralHom (Spec.map φ) := IsIntegralHom.SpecMap_iff.2 hφ
  have h₂ : IsIntegralHom (pullback.fst f (Spec.map φ)) := inferInstance
  exact exists_isUniversallyLocallyOneAspherical f (Spec.map φ) (isAlgebraicPoint_specMap_of_isIntegral φ hφ) (Subsingleton.elim _ _) hres
    (pullback.fst f (Spec.map φ)).topologicalKrullDim_le_of_isIntegralHom

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- The spectrum of a field has only one nonempty open subset. -/
lemma isUniversallyLocallyAcyclicFor_of_opens_field {P : ObjectProperty Scheme.{u}} {f : X ⟶ Spec (.of k)} {V : (Spec (.of k)).Opens}
    (hV : (V : Set (Spec (.of k))).Nonempty) (h : (pullback.snd f V.ι).IsUniversallyLocallyAcyclicFor P) : f.IsUniversallyLocallyAcyclicFor P := by
  have hVt : V = ⊤ := by
    refine TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun x ↦ ?_)
    obtain ⟨v, hv⟩ := hV
    rw [Subsingleton.elim x v]
    exact hv
  subst hVt
  have hi : IsIso (⊤ : (Spec (.of k)).Opens).ι := inferInstance
  have hsq : IsPullback (inv (pullback.fst f (⊤ : (Spec (.of k)).Opens).ι)) f (pullback.snd f (⊤ : (Spec (.of k)).Opens).ι) (inv (⊤ : (Spec (.of k)).Opens).ι) :=
    IsPullback.of_horiz_isIso ⟨by rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv, pullback.condition]⟩
  exact h.of_isPullback hsq

/-- A scheme of finite type over a field is universally locally `0`-acyclic. -/
theorem isUniversallyLocallyZeroAcyclic_of_field (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] : f.IsUniversallyLocallyZeroAcyclic := by
  obtain ⟨V, hV, h⟩ := exists_isUniversallyLocallyZeroAcyclic f
  exact isUniversallyLocallyAcyclicFor_of_opens_field hV h

/-- **XIII 3.4 a)**: let `X` be of finite type over a field `k`. If the integral schemes of finite type over an algebraic closure of `k`, of dimension at most `dim X`, can be
desingularized, then `X` is universally locally `1`-aspherical over `k`, for the primes which are invertible in `k`. -/
theorem isUniversallyLocallyOneAspherical_of_field (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [QuasiSeparated f]
    (hres : DesingularizableUpTo (AlgebraicClosure k) (topologicalKrullDim X)) : IsUniversallyLocallyOneAspherical (primesInvertibleOn (Spec (.of k))) f := by
  obtain ⟨V, hV, h⟩ := isUniversallyLocallyOneAspherical_of_specMap f (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
    (algebraMap_isIntegral_iff.2 inferInstance) hres
  exact isUniversallyLocallyAcyclicFor_of_opens_field hV h

end Field

end SGA.SGA1.ExposeXIII
