/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import StacksFrontier.AlgebraicGeometry.Morphisms.WeaklyEtale.Stalks
import StacksFrontier.RingTheory.WeaklyEtale.Field
import SGA.Foundations.StrictlyHenselianLift

/-!
# Fibres of weakly étale morphisms, and lifts to étale schemes

* `WeaklyEtale.eq_of_specializes`: two points of a fibre of a weakly étale morphism, one of which
  specializes to the other, are equal.
* `Scheme.exists_lift_of_closedPoint`: a morphism from a strictly henselian local scheme to `X` lifts to
  every étale `X`-scheme, through every point over the image of the closed point.

## References

* [Stacks Project, Tag 0CKR](https://stacks.math.columbia.edu/tag/0CKR)
-/

universe u

open CategoryTheory IsLocalRing TensorProduct

namespace AlgebraicGeometry

/-- The closed fibre of a weakly étale local homomorphism of local rings has only one prime ideal. -/
theorem _root_.Algebra.WeaklyEtale.eq_maximalIdeal (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [IsLocalRing A] [IsLocalRing B] [IsLocalHom (algebraMap A B)] [Algebra.WeaklyEtale A B] (P : Ideal B)
    [P.IsPrime] (hP : Ideal.map (algebraMap A B) (maximalIdeal A) ≤ P) : P = maximalIdeal B := by
  let _ : Field (A ⧸ maximalIdeal A) := Ideal.Quotient.field _
  have h₁ := structure_of_weaklyEtale_over_field.{u, u, u} (A ⧸ maximalIdeal A)
    ((A ⧸ maximalIdeal A) ⊗[A] B) inferInstance
  have h₂ : Algebra.IsIntegral (A ⧸ maximalIdeal A) ((A ⧸ maximalIdeal A) ⊗[A] B) := h₁.2.1
  have hle : maximalIdeal A ≤ P.comap (algebraMap A B) := Ideal.map_le_iff_le_comap.1 hP
  let _ : Algebra (A ⧸ maximalIdeal A) (B ⧸ P) := (Ideal.quotientMap P (algebraMap A B) hle).toAlgebra
  have : IsScalarTower A (A ⧸ maximalIdeal A) (B ⧸ P) := .of_algebraMap_eq' rfl
  let φ : (A ⧸ maximalIdeal A) ⊗[A] B →ₐ[A ⧸ maximalIdeal A] B ⧸ P :=
    AlgHom.liftEquiv A (A ⧸ maximalIdeal A) B _ (Ideal.Quotient.mkₐ A P)
  have hφ : Function.Surjective φ := fun z ↦ by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨1 ⊗ₜ b, by simp [φ]⟩
  have h₃ : Algebra.IsIntegral (A ⧸ maximalIdeal A) (B ⧸ P) := ⟨fun x ↦ by
    obtain ⟨c, rfl⟩ := hφ x
    exact (Algebra.IsIntegral.isIntegral c).map φ⟩
  have h₄ : IsField (B ⧸ P) := isField_of_isIntegral_of_isField' (Field.toIsField (A ⧸ maximalIdeal A))
  exact IsLocalRing.eq_maximalIdeal (Ideal.Quotient.maximal_of_isField P h₄)

/-- Two points of a fibre of a weakly étale morphism, one of which specializes to the other, are equal. -/
theorem WeaklyEtale.eq_of_specializes {X Y : Scheme.{u}} (f : X ⟶ Y) [WeaklyEtale f] {x x' : X}
    (h : x ⤳ x') (hf : f x = f x') : x = x' := by
  have hr : x ∈ Set.range (X.fromSpecStalk x') := by
    rw [Scheme.range_fromSpecStalk]
    exact h
  obtain ⟨P, rfl⟩ := hr
  have hc : Spec.map (f.stalkMap x') P = closedPoint (Y.presheaf.stalk (f x')) := by
    refine (Y.fromSpecStalk (f x')).isEmbedding.injective ?_
    refine Eq.trans ?_ (hf.trans Scheme.fromSpecStalk_closedPoint.symm)
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans
      (congr($(Scheme.SpecMap_stalkMap_fromSpecStalk f) P).trans (Scheme.Hom.comp_apply _ _ _))
  let _ := (f.stalkMap x').hom.toAlgebra
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (f x')) (X.presheaf.stalk x')) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x').hom)
  have : Algebra.WeaklyEtale (Y.presheaf.stalk (f x')) (X.presheaf.stalk x') :=
    (weaklyEtale_iff_stalkMap_weaklyEtale f).mp inferInstance x'
  have hPp : P.asIdeal.IsPrime := PrimeSpectrum.isPrime P
  have hP : Ideal.map (algebraMap (Y.presheaf.stalk (f x')) (X.presheaf.stalk x'))
      (maximalIdeal (Y.presheaf.stalk (f x'))) ≤ P.asIdeal := by
    rw [Ideal.map_le_iff_le_comap]
    exact (congrArg PrimeSpectrum.asIdeal hc).ge
  have h₁ := Algebra.WeaklyEtale.eq_maximalIdeal _ _ P.asIdeal hP
  have h₂ : P = closedPoint (X.presheaf.stalk x') := PrimeSpectrum.ext h₁
  rw [h₂, Scheme.fromSpecStalk_closedPoint]

/-- A morphism from a strictly henselian local scheme to `X` lifts to every étale `X`-scheme, through every
point over the image of the closed point. -/
theorem Scheme.exists_lift_of_closedPoint {A : CommRingCat.{u}} [IsStrictlyHenselian A] {X W : Scheme.{u}}
    (p : Spec A ⟶ X) (q : W ⟶ X) [Etale q] (w : W) (hw : q w = p (closedPoint A)) :
    ∃ k : Spec A ⟶ W, k ≫ q = p ∧ k (closedPoint A) = w := by
  let α : A ⟶ .of (ResidueField A) := CommRingCat.ofHom (IsLocalRing.residue A)
  have hα : IsLocalHom α.hom := inferInstanceAs (IsLocalHom (IsLocalRing.residue A))
  have hc : Spec.map α default = closedPoint A := by
    rw [Subsingleton.elim (default : Spec (.of (ResidueField A))) (closedPoint (ResidueField A))]
    exact Spec_closedPoint
  obtain ⟨l, hl, hlw⟩ := Scheme.exists_fac_of_etale_of_isSepClosed q (Spec.map α ≫ p) w (by
    rw [hw, Scheme.Hom.comp_apply, hc])
  obtain ⟨k, hk, hkl⟩ := Scheme.exists_lift_of_isStrictlyHenselian α p q l hl
  refine ⟨k, hk, ?_⟩
  rw [← hc, ← Scheme.Hom.comp_apply, hkl, hlw]

end AlgebraicGeometry
