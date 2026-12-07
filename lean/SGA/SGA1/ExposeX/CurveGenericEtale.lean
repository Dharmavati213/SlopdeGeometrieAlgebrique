/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.Etale.Field
import SGA.SGA1.ExposeX.TameLiftingAlgebra

/-!
# A finite morphism of integral schemes is étale over a nonempty open set (characteristic 0)

Let `g : X ⟶ Y` be a finite dominant morphism of integral schemes, `Y` locally noetherian and of
characteristic `0`. Every nonempty affine open `U` of `Y` contains a nonempty basic open `D(s)` over
which `g` is étale (`exists_etale_morphismRestrict_basicOpen`).
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace SGA.SGA1.ExposeX

/-- In characteristic `0`, the fraction field of a finite domain over `R` is formally étale over
`R`. -/
theorem formallyEtale_of_isFractionRing {R S L : Type u} [CommRing R] [IsDomain R] [CharZero R]
    [CommRing S] [IsDomain S] [Algebra R S] [FaithfulSMul R S] [Module.Finite R S] [CommRing L]
    [Algebra S L] [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L] :
    Algebra.FormallyEtale R L := by
  let _ : Field L := IsFractionRing.toField S
  have hinj : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R S L]
    exact (IsFractionRing.injective S L).comp (FaithfulSMul.algebraMap_injective R S)
  have : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).mpr hinj
  let K := FractionRing R
  let _ : Algebra K L := FractionRing.liftAlgebra R L
  have : IsScalarTower R K L := FractionRing.isScalarTower_liftAlgebra R L
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective R K)
  have : Algebra.IsAlgebraic S L := IsLocalization.isAlgebraic L (nonZeroDivisors S)
  have : Algebra.IsAlgebraic R L := Algebra.IsAlgebraic.trans R S L
  have : Algebra.IsAlgebraic K L := (IsFractionRing.comap_isAlgebraic_iff (A := R)).mp inferInstance
  have : Algebra.IsSeparable K L := inferInstance
  have h1 : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable K L
  have h2 : Algebra.FormallyEtale R K := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors R)
  exact Algebra.FormallyEtale.comp R K L

/-- Ring form: a finite injective map of domains in characteristic `0`, with noetherian source, is
étale after inverting a nonzero element of the source. -/
theorem exists_etale_localizationAway {R S : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CharZero R] [CommRing S] [IsDomain S] [Algebra R S] [FaithfulSMul R S] [Module.Finite R S] :
    ∃ s : R, s ≠ 0 ∧ Algebra.Etale R (Localization.Away (algebraMap R S s)) := by
  have hinj : Function.Injective (algebraMap R S) := FaithfulSMul.algebraMap_injective R S
  have hbot : ∀ q : PrimeSpectrum S, q.asIdeal.comap (algebraMap R S) = ⊥ →
      q ∈ Algebra.etaleLocus R S := by
    intro q hq
    have hq0 : q.asIdeal = ⊥ := Ideal.eq_bot_of_comap_eq_bot hq
    change Algebra.FormallyEtale R (Localization.AtPrime q.asIdeal)
    have hL : IsFractionRing S (Localization.AtPrime q.asIdeal) := by
      have h1 : q.asIdeal.primeCompl = nonZeroDivisors S := by
        ext x
        rw [Ideal.mem_primeCompl_iff, hq0, Ideal.mem_bot, mem_nonZeroDivisors_iff_ne_zero]
      change IsLocalization (nonZeroDivisors S) _
      rw [← h1]
      infer_instance
    exact formallyEtale_of_isFractionRing (S := S)
  obtain ⟨s, hs, h⟩ := exists_notMem_forall_mem_etaleLocus (A := R) (B := S) ⊥ hbot
  refine ⟨s, hs, ?_⟩
  have : Algebra.FinitePresentation R S :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  rw [← Algebra.basicOpen_subset_etaleLocus_iff_etale]
  exact fun q hq ↦ h q hq

/-- **Generic étaleness of a finite morphism in characteristic `0`**: a finite dominant morphism
`g : X ⟶ Y` of integral schemes is étale over a nonempty basic open `D(s)` of every affine open `U`
of `Y` whose ring is noetherian of characteristic `0`. -/
theorem exists_etale_morphismRestrict_basicOpen {X Y : Scheme.{u}} (g : X ⟶ Y) [IsFinite g]
    [IsIntegral X] [IsIntegral Y] [IsDominant g] {U : Y.Opens} (hU : IsAffineOpen U)
    [Nonempty U] [IsNoetherianRing Γ(Y, U)] [CharZero Γ(Y, U)] :
    ∃ s : Γ(Y, U), s ≠ 0 ∧ Etale (g ∣_ Y.basicOpen s) := by
  have hV : IsAffineOpen (g ⁻¹ᵁ U) := hU.preimage g
  have hne : Nonempty (g ⁻¹ᵁ U : X.Opens) := by
    obtain ⟨y, hy⟩ := (IsDominant.denseRange (f := g)).exists_mem_open U.2
      (Set.nonempty_coe_sort.mp ‹Nonempty U›)
    exact ⟨⟨y, hy⟩⟩
  let _ : Algebra Γ(Y, U) Γ(X, g ⁻¹ᵁ U) := (g.app U).hom.toAlgebra
  have hinj : Function.Injective (g.app U).hom := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra ha0
    have h1 : (Y.basicOpen a : Set Y).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro h2
      exact ha0 ((basicOpen_eq_bot_iff a).mp (TopologicalSpace.Opens.ext h2))
    obtain ⟨x, hx⟩ := (IsDominant.denseRange (f := g)).exists_mem_open (Y.basicOpen a).2 h1
    have h2 : x ∈ g ⁻¹ᵁ Y.basicOpen a := hx
    rw [Scheme.preimage_basicOpen] at h2
    have ha' : g.app U a = 0 := ha
    rw [ha', Scheme.basicOpen_zero] at h2
    exact h2
  have : FaithfulSMul Γ(Y, U) Γ(X, g ⁻¹ᵁ U) := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : Module.Finite Γ(Y, U) Γ(X, g ⁻¹ᵁ U) := IsFinite.finite_app g U hU
  obtain ⟨s, hs, het⟩ := exists_etale_localizationAway (R := Γ(Y, U)) (S := Γ(X, g ⁻¹ᵁ U))
  refine ⟨s, hs, ?_⟩
  -- the open subset of `X` over `D(s)`
  set W : X.Opens := X.basicOpen (g.app U s) with hW
  have hWle : W ≤ g ⁻¹ᵁ U := X.basicOpen_le _
  have hWaff : IsAffineOpen W := hV.basicOpen _
  have hWpre : g ⁻¹ᵁ Y.basicOpen s = W := Scheme.preimage_basicOpen g s
  let _ : Algebra Γ(X, g ⁻¹ᵁ U) Γ(X, W) := (X.presheaf.map (homOfLE hWle).op).hom.toAlgebra
  have hloc : IsLocalization.Away (algebraMap Γ(Y, U) Γ(X, g ⁻¹ᵁ U) s) Γ(X, W) :=
    hV.isLocalization_basicOpen (g.app U s)
  let _ : Algebra Γ(Y, U) Γ(X, W) := (g.appLE U W hWle).hom.toAlgebra
  have : IsScalarTower Γ(Y, U) Γ(X, g ⁻¹ᵁ U) Γ(X, W) := .of_algebraMap_eq fun x ↦ rfl
  have het' : Algebra.Etale Γ(Y, U) Γ(X, W) :=
    Algebra.Etale.of_equiv ((IsLocalization.algEquiv
      (Submonoid.powers (algebraMap Γ(Y, U) Γ(X, g ⁻¹ᵁ U) s))
      (Localization.Away (algebraMap Γ(Y, U) Γ(X, g ⁻¹ᵁ U) s)) Γ(X, W)).restrictScalars Γ(Y, U))
  have h1 : Etale (Spec.map (g.appLE U W hWle)) := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.mpr het'
  have h2 : Etale (hWaff.fromSpec ≫ g) := by
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec g hU hWaff hWle]
    infer_instance
  have h3 : Etale (W.ι ≫ g) := by
    have : W.ι ≫ g = hWaff.isoSpec.hom ≫ hWaff.fromSpec ≫ g := by
      rw [← Category.assoc, IsAffineOpen.isoSpec_hom_fromSpec]
    rw [this]
    infer_instance
  have h4 : Etale (g ∣_ Y.basicOpen s ≫ (Y.basicOpen s).ι) := by
    rw [morphismRestrict_ι]
    have : (g ⁻¹ᵁ Y.basicOpen s).ι ≫ g = (X.isoOfEq hWpre).hom ≫ W.ι ≫ g := by
      rw [← Category.assoc, Scheme.isoOfEq_hom_ι]
    rw [this]
    infer_instance
  exact Etale.of_comp _ (Y.basicOpen s).ι

end SGA.SGA1.ExposeX
