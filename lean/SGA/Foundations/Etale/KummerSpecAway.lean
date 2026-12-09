/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Axiom Math, SlopdeGeometrieAlgebrique contributors
-/
-- Parts of this file are adapted from the Stacks Project in Lean by Axiom Math (Apache-2.0):
-- https://github.com/AxiomMath/Stacks/blob/012108f61d7f92a6ffc35ec3f263b6da5d438125/StacksFrontier/AlgebraicGeometry/EtaleCohomology/Purity/AffineLineCohomology.lean
-- They were changed for this repository.
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.AffineLineCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GaloisCohomology.MultiplicativeGroupGaloisModule
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Curves.MultiplicativeGroupCoefficientUniverse
import StacksFrontier.RingTheory.Localization.AwayPrimeUnits

/-!
# Kummer theory for a field `L = R[1/ϖ]`

Let `R` be a domain, `ϖ` a prime element of `R`, and `L` a field that is the localization `R[1/ϖ]`. Let `ℓ > 0`
be invertible in `L`, and suppose every unit of `R` is an `ℓ`-th power. Then

`H¹(Spec L, μ_ℓ) ≅ ℤ/ℓ`

(`AlgebraicGeometry.sheafHOneRootsOfUnitySpecAwayEquiv`). By the Kummer sequence and Hilbert 90 the left side is
`L^× / ℓ`, and every unit of `L` is `ϖ^k` times a unit of `R`.

The main case: `R` a strictly henselian discrete valuation ring, `ϖ` a uniformizer, `L` its fraction field,
`ℓ` invertible in `R`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry

variable {R : Type*} [CommRing R] [IsDomain R] {ϖ : R} (hϖ : Prime ϖ)
  (L : Type u) [Field L] [Algebra R L] [IsLocalization.Away ϖ L]

include hϖ in
/-- `H¹(Spec L, μ_ℓ) ≅ ℤ/ℓ` for a field `L = R[1/ϖ]`, `ϖ` prime in the domain `R`, when `ℓ > 0` is invertible in
`L` and every unit of `R` is an `ℓ`-th power. The Kummer class of `ϖ` goes to `1`. -/
def sheafHOneRootsOfUnitySpecAwayEquiv {ℓ : ℕ} (hℓ0 : 0 < ℓ) (hℓ : IsUnit (ℓ : L))
    (hroot : ∀ a : Rˣ, ∃ b : Rˣ, b ^ ℓ = a) :
    Sheaf.H.{u + 1} (Stacks.Kummer.rootsOfUnitySheaf.{u, 0} (Spec (.of L)) ℓ) 1 ≃+ ZMod ℓ := by
  set P := Spec (CommRingCat.of L)
  let eΓ : L ≃+* Γ(P, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of L)).symm.commRingCatIsoToRingEquiv
  have hX : IsUnit ((ℓ : ℕ) : Γ(P, ⊤)) := by
    simpa using hℓ.map eΓ
  let δ := Stacks.Kummer.kummerδ.{u + 1, u, 0} P hℓ0.ne' hX 0
  -- Hilbert 90, moved to the coefficient universe of the Kummer sequence
  haveI : Subsingleton (Sheaf.H.{u + 1}
      (Stacks.Kummer.multiplicativeSheaf.{u, 0} P) 1) :=
    Stacks.EtaleCohomology.subsingleton_sheafH_of_iso_ulift _ _
      (Stacks.EtaleCohomology.multiplicativeSheafUliftIso.{u, 0} P) 1
      (subsingleton_sheafH_multiplicativeSheaf_one L)
  have hδsurj : Function.Surjective δ := fun x =>
    (Stacks.Kummer.mem_range_kummerδ_iff.{u + 1, u, 0} P hℓ0.ne' hX 0 x).2
      (Subsingleton.elim _ _)
  let pw := Sheaf.H.map.{u + 1} (Stacks.Kummer.powMap.{u, 0} P ℓ) 0
  have hker : δ.ker = pw.range := by
    ext x
    exact (Stacks.Kummer.mem_range_sheafH_map_powMap_iff.{u + 1, u, 0} P hℓ0.ne' hX 0 x).symm
  letI : MorphismProperty.ContainsIdentities (@Etale.{u}) := ⟨fun _ => inferInstance⟩
  have hT : IsTerminal (Scheme.Etale.mk (𝟙 P)) := MorphismProperty.Over.mkIdTerminal _ _
  let E : Sheaf.H.{u + 1} (Stacks.Kummer.multiplicativeSheaf.{u, 0} P) 0 ≃+
      Additive (Γ(P, ⊤))ˣ :=
    (Sheaf.H.equiv₀ (Stacks.Kummer.multiplicativeSheaf.{u, 0} P) hT).trans AddEquiv.ulift
  have hE : ∀ y, E (pw y) = ℓ • E y := by
    intro y
    obtain ⟨a, ha⟩ := Stacks.Kummer.ofUnit_surjective
      (Sheaf.H.equiv₀ (Stacks.Kummer.multiplicativeSheaf.{u, 0} P) hT y)
    change (Sheaf.H.equiv₀ _ hT (pw y)).down = ℓ • (Sheaf.H.equiv₀ _ hT y).down
    rw [← Sheaf.H.equiv₀_naturality, ← ha, Stacks.Kummer.powMap_app_ofUnit]
    change Additive.ofMul (a ^ ℓ) = ℓ • Additive.ofMul a
    rw [ofMul_pow]
  letI : Algebra R Γ(P, ⊤) := (eΓ.toRingHom.comp (algebraMap R L)).toAlgebra
  let eA : L ≃ₐ[R] Γ(P, ⊤) := AlgEquiv.ofRingEquiv (f := eΓ) (fun _ => rfl)
  haveI : IsLocalization.Away ϖ Γ(P, ⊤) :=
    IsLocalization.isLocalization_of_algEquiv (Submonoid.powers ϖ) eA
  exact (Stacks.EtaleCohomology.Purity.addEquivQuotientOfSurjectiveOfKerEqRange δ hδsurj pw hker E
    hE).trans (Stacks.LocalizationAway.quotientRangeNsmulUnitsAwayEquiv hϖ Γ(P, ⊤) ℓ hroot)

include hϖ in
/-- `H¹(Spec L, μ_ℓ)` has `ℓ` elements, for `L = R[1/ϖ]` as in `sheafHOneRootsOfUnitySpecAwayEquiv`. -/
theorem natCard_sheafH_one_rootsOfUnity_spec_away {ℓ : ℕ} (hℓ0 : 0 < ℓ) (hℓ : IsUnit (ℓ : L))
    (hroot : ∀ a : Rˣ, ∃ b : Rˣ, b ^ ℓ = a) :
    Nat.card (Sheaf.H.{u + 1} (Stacks.Kummer.rootsOfUnitySheaf.{u, 0} (Spec (.of L)) ℓ) 1) = ℓ := by
  haveI : NeZero ℓ := ⟨hℓ0.ne'⟩
  rw [Nat.card_congr (sheafHOneRootsOfUnitySpecAwayEquiv hϖ L hℓ0 hℓ hroot).toEquiv, Nat.card_zmod]

end AlgebraicGeometry
