/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIII.SmoothFormalLift
import SGA.Foundations.QuasiCoherent.AdditiveProjective
import StacksFrontier.AlgebraicGeometry.Descent.PushforwardQcohConjugate
import StacksFrontier.AlgebraicGeometry.Conormal.AffineModel
import StacksFrontier.AlgebraicGeometry.Conormal.IsoSquare

/-!
# The conormal sheaf of `Sₙ ⊂ Sₙ₊₁` for any ideal (III.5.3, III.6.9)

Let `A` be a ring, `I` an ideal and `Sₙ = Spec (A/Iⁿ⁺¹)`.

* `AdicGraded A I n`: the module `grⁿ⁺¹ = Iⁿ⁺¹/Iⁿ⁺²` over `A/I`, the ring of `S₀`.
* `conormalSheafIsoAdicGraded`: the conormal sheaf of `Sₙ ⊂ Sₙ₊₁` is the direct image of the
  quasi-coherent module `(grⁿ⁺¹)^~` on `S₀`. Nothing is assumed on `I`.

`LiftBandModuleAdic.lean` has the case of a maximal ideal, where `grⁿ⁺¹` is free.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace SGA.SGA1.ExposeIII

section Algebra

variable (A : Type u) [CommRing A] (I : Ideal A) (n : ℕ)

/-- `grⁿ⁺¹ = Iⁿ⁺¹/Iⁿ⁺²`, a module over `A/I` (written `A ⧸ I ^ (0 + 1)`, the ring of `S₀`). -/
abbrev AdicGraded : Type u := ↥(I ^ (n + 1)) ⧸ (I ^ (0 + 1) • ⊤ : Submodule A ↥(I ^ (n + 1)))

/-- The kernel of `A/Iⁿ⁺² → A/Iⁿ⁺¹`. -/
abbrev adicKernel : Ideal (A ⧸ I ^ (n + 1 + 1)) :=
  RingHom.ker (Ideal.Quotient.factorPow I (Nat.le_succ (n + 1)))

lemma mk_mem_adicKernel (x : A) :
    Ideal.Quotient.mk (I ^ (n + 1 + 1)) x ∈ adicKernel A I n ↔ x ∈ I ^ (n + 1) :=
  RingHom.mem_ker.trans Ideal.Quotient.eq_zero_iff_mem

/-- The projection `Iⁿ⁺¹ → Iⁿ⁺¹/Iⁿ⁺² ⊆ A/Iⁿ⁺²`. -/
def toAdicKernel : ↥(I ^ (n + 1)) →ₗ[A] adicKernel A I n where
  toFun x := ⟨Ideal.Quotient.mk _ x.1, (mk_mem_adicKernel A I n x).mpr x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma toAdicKernel_surjective : Function.Surjective (toAdicKernel A I n) := by
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨⟨x, (mk_mem_adicKernel A I n x).mp hy⟩, rfl⟩

lemma ker_toAdicKernel :
    LinearMap.ker (toAdicKernel A I n) = (I ^ (0 + 1) • ⊤ : Submodule A ↥(I ^ (n + 1))) := by
  ext x
  have h1 : x ∈ LinearMap.ker (toAdicKernel A I n) ↔ (x : A) ∈ I ^ (n + 1 + 1) := by
    rw [LinearMap.mem_ker, Subtype.ext_iff]
    exact Ideal.Quotient.eq_zero_iff_mem
  have h2 : x ∈ (I ^ (0 + 1) • ⊤ : Submodule A ↥(I ^ (n + 1))) ↔
      (x : A) ∈ I ^ (0 + 1) * I ^ (n + 1) := by
    have e : (I ^ (0 + 1) • ⊤ : Submodule A ↥(I ^ (n + 1))).map (I ^ (n + 1)).subtype =
        I ^ (0 + 1) * I ^ (n + 1) := by
      rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
      rfl
    rw [← e]
    refine ⟨fun h ↦ ⟨x, h, rfl⟩, ?_⟩
    rintro ⟨y, hy, hxy⟩
    rwa [← Subtype.ext hxy]
  rw [h1, h2, ← pow_add, show 0 + 1 + (n + 1) = n + 1 + 1 by omega]

/-- `grⁿ⁺¹` is the kernel of `A/Iⁿ⁺² → A/Iⁿ⁺¹`. -/
noncomputable def adicGradedEquiv : AdicGraded A I n ≃ₗ[A] adicKernel A I n :=
  (Submodule.quotEquivOfEq _ _ (ker_toAdicKernel A I n).symm).trans
    ((toAdicKernel A I n).quotKerEquivOfSurjective (toAdicKernel_surjective A I n))

/-- `A/Iⁿ⁺² → A/I`. -/
abbrev adicResidue : A ⧸ I ^ (n + 1 + 1) →+* A ⧸ I ^ (0 + 1) :=
  Ideal.Quotient.factorPow I (by omega)

/-- `grⁿ⁺¹` as a module over `A/Iⁿ⁺²` is the kernel of `A/Iⁿ⁺² → A/Iⁿ⁺¹`. -/
noncomputable def adicGradedLinearEquiv :
    (ModuleCat.restrictScalars (CommRingCat.ofHom (adicResidue A I n)).hom).obj
        (ModuleCat.of (A ⧸ I ^ (0 + 1)) (AdicGraded A I n)) ≃ₗ[A ⧸ I ^ (n + 1 + 1)]
      adicKernel A I n where
  __ := (adicGradedEquiv A I n).toAddEquiv
  map_smul' (r : A ⧸ I ^ (n + 1 + 1)) x := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact (adicGradedEquiv A I n).map_smul a x

/-- `grⁿ⁺¹` as a module over `A/Iⁿ⁺²` is the kernel of `A/Iⁿ⁺² → A/Iⁿ⁺¹`. -/
noncomputable def adicGradedIso :
    (ModuleCat.restrictScalars (CommRingCat.ofHom (adicResidue A I n)).hom).obj
        (ModuleCat.of (A ⧸ I ^ (0 + 1)) (AdicGraded A I n)) ≅
      ModuleCat.of (A ⧸ I ^ (n + 1 + 1)) (adicKernel A I n) :=
  (adicGradedLinearEquiv A I n).toModuleIso

end Algebra

section Sheaf

open Stacks.ClosedImmersion Stacks.ClosedImmersion.AffineConormal in
/-- The ideal sheaf of `Spec φ`, for a surjection of rings `φ : R ⟶ S`, is `(ker φ)^~`. -/
lemma nonempty_tilde_ker_iso_idealSheaf {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (hφ : Function.Surjective φ.hom) :
    Nonempty (tilde (ModuleCat.of R (RingHom.ker φ.hom)) ≅
      idealSheaf (Spec.map φ).toLRSHom.toShHom) := by
  let e : CommRingCat.of (R ⧸ RingHom.ker φ.hom) ≅ S :=
    (RingHom.quotientKerEquivOfSurjective hφ).toCommRingCatIso
  let E : Spec S ≅ Spec (CommRingCat.of (R ⧸ RingHom.ker φ.hom)) := Scheme.Spec.mapIso e.op
  have hE : Spec.map φ = E.hom ≫ quotImmersion R (RingHom.ker φ.hom) := by
    change _ = Spec.map e.hom ≫ Spec.map _
    rw [← Spec.map_comp]
    congr 1
  obtain ⟨Φ, -⟩ := exists_idealSheafIso_hom_comp_ι (RingedSpace.ringedSpaceIso E)
    (quotImmersion R (RingHom.ker φ.hom)).toLRSHom.toShHom (Spec.map φ).toLRSHom.toShHom
    (congrArg (fun g : Spec S ⟶ Spec R ↦ g.toLRSHom.toShHom) hE)
  exact ⟨tildeIdealSheafIso R (RingHom.ker φ.hom) ≪≫ Φ⟩

variable (A : Type u) [CommRing A] (I : Ideal A) (n : ℕ)

/-- The quasi-coherent module `(grⁿ⁺¹)^~` on `S₀ = Spec (A/I)`. -/
noncomputable abbrev adicGradedSheaf : (adicThickening A I 0).Modules :=
  tilde (R := CommRingCat.of (A ⧸ I ^ (0 + 1))) (ModuleCat.of _ (AdicGraded A I n))

/-- The ideal sheaf of `Sₙ ⊂ Sₙ₊₁` is the direct image of `(grⁿ⁺¹)^~` from `S₀`. -/
lemma nonempty_idealSheafIso_adicGraded :
    Nonempty (Stacks.ClosedImmersion.idealSheaf (adicThickeningSucc A I n).toLRSHom.toShHom ≅
      (Scheme.Modules.pushforward (adicThickeningZeroTo A I n ≫ adicThickeningSucc A I n)).obj
        (adicGradedSheaf A I n)) := by
  obtain ⟨e⟩ := nonempty_tilde_ker_iso_idealSheaf
    (CommRingCat.ofHom (Ideal.Quotient.factorPow I (Nat.le_succ (n + 1))))
    (Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (by omega)))
  have h : adicThickeningZeroTo A I n ≫ adicThickeningSucc A I n =
      Spec.map (CommRingCat.ofHom (adicResidue A I n)) :=
    adicThickeningZeroTo_comp_succ A I n
  refine ⟨e.symm ≪≫ (tilde.functor _).mapIso (adicGradedIso A I n).symm ≪≫
    (Stacks.Descent.restrictScalarsCompTildeIso
      (CommRingCat.ofHom (adicResidue A I n))).app _ ≪≫ ?_⟩
  exact (Scheme.Modules.pushforwardCongr h.symm).app _

/-- III.5.3, III.6.9: the conormal sheaf of `Sₙ ⊂ Sₙ₊₁` is the direct image of `(grⁿ⁺¹)^~` from
`S₀`, for every ideal `I` of `A`. -/
lemma nonempty_conormalSheafIso_adicGraded :
    Nonempty (Stacks.Conormal.conormalSheaf (adicThickeningSucc A I n) ≅
      (Scheme.Modules.pushforward (adicThickeningZeroTo A I n)).obj (adicGradedSheaf A I n)) := by
  obtain ⟨e⟩ := nonempty_idealSheafIso_adicGraded A I n
  exact ⟨Scheme.Hom.conormalSheafIsoPushforward (adicThickeningSucc A I n)
    (isFirstOrderThickening_adicThickeningSucc A I n).2 _ _ e⟩

end Sheaf

end SGA.SGA1.ExposeIII
