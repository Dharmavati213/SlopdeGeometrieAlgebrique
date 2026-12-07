/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.TensorFiniteLocal
import SGA.SGA1.ExposeXIII.RelativeAbhyankarGluing

/-!
# SGA 1, Exposé XIII, 5.5: one branch of the base

Let `O` be a strictly henselian local ring, `𝔭` a prime ideal and `C` a finite local `O`-algebra with
kernel `𝔭` (for instance a subring of an extension of `Frac O/𝔭`, finite over `O/𝔭`).

* `hasSections_quotientSpec_of_finite`: a covering which is trivial over `C` is trivial over `O/𝔭`.
* `hasSections_of_fEt_tensorProduct`: a covering which extends to `Spec (A' ⊗_O C)`, with `A'`
  strictly henselian over `O`, is trivial over `C`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace
open scoped TensorProduct

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV SGA.SGA1.ExposeIX

section

variable {O : Type u} [CommRing O] [IsStrictlyHenselian O] (C : Type u) [CommRing C] [IsLocalRing C]
  [Algebra O C] [Module.Finite O C]

/-- The morphism `Spec C ⟶ Spec O`. -/
noncomputable abbrev finiteSpec : Spec (.of C) ⟶ Spec (.of O) :=
  Spec.map (CommRingCat.ofHom (algebraMap O C))

/-- If the étale `π` is trivial over a finite local `O`-algebra `C` with kernel `𝔭`, it is trivial
over `O/𝔭`. -/
theorem hasSections_quotientSpec_of_finite {W V : Scheme.{u}} (q : W ⟶ Spec (.of O)) (π : V ⟶ W)
    [GeometricallyConnected q] [UniversallySubmersive q] [Etale π] [IsSeparated π] (𝔭 : Ideal O)
    [𝔭.IsPrime] (h𝔭 : RingHom.ker (algebraMap O C) = 𝔭)
    (h : HasSections (pullback.snd π (pullback.fst q (finiteSpec (O := O) C)))) :
    HasSections (pullback.snd π (pullback.fst q (quotientSpec (O := .of O) 𝔭))) := by
  let R := O ⧸ 𝔭
  let g : R →+* C := Ideal.Quotient.lift 𝔭 (algebraMap O C) fun x hx ↦ by rwa [← h𝔭] at hx
  have hginj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
    rw [← h𝔭]
    exact hx
  let _ : Algebra R C := g.toAlgebra
  have : IsScalarTower O R C := .of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite R C := Module.Finite.of_restrictScalars_finite O R C
  have : IsLocalRing R := .of_surjective' (Ideal.Quotient.mk 𝔭) Ideal.Quotient.mk_surjective
  have : IsSepClosed (ResidueField R) := by
    have hloc : IsLocalHom (algebraMap O R) :=
      IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
    have : Module.Finite O R := Module.Finite.quotient O 𝔭
    have : Algebra.IsIntegral (ResidueField O) (ResidueField R) := inferInstance
    exact Algebra.IsAlgebraic.isSepClosed (F := ResidueField O)
  have hgloc : IsLocalHom (algebraMap R C) := isLocalHom_of_finite (A := R) C
  have : IsLocalRing (C ⊗[R] C) := tensorProduct_of_finite
  let φ : CommRingCat.of R ⟶ CommRingCat.of C := CommRingCat.ofHom g
  have hconn : ConnectedSpace ↥(pullback (Spec.map φ) (Spec.map φ)) := by
    have : ConnectedSpace ↥(Spec (CommRingCat.of (C ⊗[R] C))) :=
      inferInstanceAs (ConnectedSpace (PrimeSpectrum (C ⊗[R] C)))
    exact (pullbackSpecIso R C C).hom.homeomorph.connectedSpace_iff.mpr this
  have hint : g.IsIntegral := (algebraMap_isIntegral_iff (R := R) (A := C)).mpr inferInstance
  have hsurj (x : PrimeSpectrum R) : x ∈ Set.range (PrimeSpectrum.comap g) :=
    have : FaithfulSMul R C := (faithfulSMul_iff_algebraMap_injective R C).mpr hginj
    Algebra.IsIntegral.comap_surjective R C x
  let q' : pullback q (quotientSpec (O := .of O) 𝔭) ⟶ Spec (.of R) := pullback.snd _ _
  have hq₁ : GeometricallyConnected q' := inferInstance
  have hq₂ : UniversallySubmersive q' := inferInstance
  refine hasSections_of_isIntegral q' (pullback.snd π (pullback.fst q (quotientSpec (O := .of O) 𝔭)))
    (J := PUnit.{u + 1}) (C := fun _ ↦ .of C) (φ := fun _ ↦ φ) (fun _ ↦ hint)
    (fun x ↦ ⟨PUnit.unit, hsurj x⟩) (closedPoint R) (fun _ ↦ hsurj _) (fun _ _ ↦ hconn) fun _ ↦ ?_
  rw [hasSections_pullback_snd_iff]
  have hcomp : Spec.map φ ≫ quotientSpec (O := .of O) 𝔭 = finiteSpec (O := O) C :=
    (Spec.map_comp _ _).symm
  refine h.pullback_snd_of_comp (pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _)
    (pullback.snd _ _) ?_) (pullback.lift_fst _ _ _)
  rw [Category.assoc, pullback.condition, ← hcomp, ← pullback.condition_assoc]

/-- Let `A'` be a strictly henselian local `O`-algebra. An étale covering of `Spec (A' ⊗_O C)` has
sections through every point after any base change `j : W' ⟶ Spec (A' ⊗_O C)`. -/
theorem hasSections_of_fEt_tensorProduct {A' : Type u} [CommRing A'] [IsStrictlyHenselian A']
    [Algebra O A'] [IsLocalHom (algebraMap O A')] (E : FEt (Spec (.of (A' ⊗[O] C))))
    {W' : Scheme.{u}} (j : W' ⟶ Spec (.of (A' ⊗[O] C))) :
    HasSections (pullback.snd E.hom j) := by
  have : IsLocalRing (A' ⊗[O] C) := tensorProduct_of_finite
  have : IsStrictlyHenselian (A' ⊗[O] C) := IsStrictlyHenselian.of_finite (A := A') _
  have : ConnectedSpace ↥(Spec (.of (A' ⊗[O] C))) :=
    inferInstanceAs (ConnectedSpace (PrimeSpectrum (A' ⊗[O] C)))
  have h := hasSections_of_isCompletelyDecomposed E
    (ExposeX.FEt.exists_iso_sigma_terminal_of_henselianLocalRing (A' ⊗[O] C) E)
  exact h.of_isPullback (IsPullback.of_hasPullback E.hom j)

end

end SGA.SGA1.ExposeXIII
