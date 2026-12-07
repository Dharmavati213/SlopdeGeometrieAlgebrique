/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXII.AsymptoticDirectImages
import StacksFrontier.AlgebraicGeometry.Algebraization.LefschetzCone.FiniteSheaves
import StacksFrontier.AlgebraicGeometry.CoherentPullback.Basic
import StacksFrontier.AlgebraicGeometry.SectionRingProjIso.Proper
import StacksFrontier.AlgebraicGeometry.SectionRingProjQuasicoherent.Isomorphism

/-!
# SGA 2, Exposé XII, 5.3 and 5.5: graded modules of finite type

Let `f : X → S` be proper, `S` affine and noetherian, `L` an ample invertible module on `X`, and `A = ⨁ Γ(X, L^m)`
(`m ≥ 0`). Let `G` be a quasi-coherent module on `X`.

* `isCoherent_iff_finite_twistModule` (5.3 in degree `0`): `G` is coherent if and only if the `A`-module
  `⨁ Γ(X, G(m))` (`m ≥ m₀`) is of finite type.
* `vanishing_tfae_of_finite` (5.5): `⨁ h_*(F(m))` is of finite type and `Rⁱh_*(F(m)) = 0` for `0 < i ≤ n` and `m` large, if
  and only if `g_*F` is coherent and `Rⁱg_*F = 0` for `0 < i ≤ n`, if and only if `g_*F` is coherent and has depth `> n + 1`
  outside `U`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TopologicalSpace
open Stacks.GradedSections (sectionRing)
open Stacks.TwistedSections (twistModule)
open Stacks.AmpleFiniteAvoidance (grading)
open Stacks.SectionRingProjMorphism (projHomOfIsAmple)

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeXII

section Monoidal

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

variable {X : Scheme.{u}} {R : Type u} [CommRing R] [IsNoetherianRing R] (f : X ⟶ Spec (.of R)) [IsProper f]
  (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (hL : Stacks.Ample.IsAmple X L)

include f hL in
/-- **XII.5.3** b): if `⨁ Γ(X, G(m))` (`m ≥ 0`) is of finite type over `⨁ Γ(X, L^m)`, the quasi-coherent module `G` is
coherent. `G` is the sheaf on `X = Proj(⨁ Γ(X, L^m))` that belongs to this graded module. -/
theorem isCoherent_of_finite_twistModule (G : X.Modules) [G.IsQuasicoherent]
    (h : Module.Finite (sectionRing L) (twistModule G L)) : SheafOfModules.IsCoherent G := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherianRing (sectionRing L) := Stacks.LefschetzCone.isNoetherianRing_sectionRing f L hL
  have h1 : SheafOfModules.IsCoherent (Stacks.SectionRingProjQuasicoherent.tildeModule L G) :=
    ProjectiveSpectrum.Proj.isCoherent_associatedModuleSheaf (grading L) (Stacks.TwistedSections.moduleGrading G L)
  have h2 : SheafOfModules.IsCoherent ((Stacks.SectionRingProjQuasicoherent.pullbackTildeFunctor L hL).obj G) :=
    isCoherent_pullback (projHomOfIsAmple L hL) (Stacks.SectionRingProjQuasicoherent.tildeModule L G)
  exact Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso (R := X.ringCatSheaf)
    (Stacks.SectionRingProjQuasicoherent.pullbackTildeIso L hL G).symm

/-- `G ≅ G(m)(-m)`. -/
def twistPowUntwistIso (G : X.Modules) (m : ℤ) :
    G ≅ Stacks.Divisors.twistPow L (Stacks.Divisors.twistPow L G m) (-m) :=
  (twistPowNegIso L G (-m) : G ≅ Stacks.Divisors.twistPow L (Stacks.Divisors.twistPow L G (- -m)) (-m)) ≪≫
    eqToIso (congrArg (fun a ↦ Stacks.Divisors.twistPow L (Stacks.Divisors.twistPow L G a) (-m)) (neg_neg m))

/-- If `G` is quasi-coherent, so is `G(m)`. -/
theorem isQuasicoherent_twistPow_of_quasicoherent (G : X.Modules) [G.IsQuasicoherent] (m : ℤ) :
    (Stacks.Divisors.twistPow L G m).IsQuasicoherent := by
  have hLq' : (Stacks.Ample.tensorPowModule X L m).IsQuasicoherent :=
    Stacks.AmpleGlobalGeneration.isQuasicoherent_tensorPowModule L _
  have hLq : (Stacks.Algebraization.tensorPowScheme X L m).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_of_iso (tensorPowSchemeIso L m).symm
  exact @AlgebraicGeometry.tensorSheaf_isQuasicoherent X.toRingedSpace G _ ‹_› hLq

include f hL in
/-- **XII.5.3**, in degree `0`: let `f : X → S` be proper, `S` affine and noetherian, `L` an ample invertible module on `X`,
`G` a quasi-coherent module on `X` and `m₀` an integer. Then `G` is coherent if and only if the graded module
`⨁ Γ(X, G(m))` (`m ≥ m₀`) is of finite type over `⨁ Γ(X, L^m)`. The module is written `⨁ Γ(X, G(m₀)(m))` (`m ≥ 0`).

SGA takes a graded algebra `𝒮` with `X ⊆ Proj(𝒮)`, over any locally noetherian base. -/
theorem isCoherent_iff_finite_twistModule (G : X.Modules) [G.IsQuasicoherent] (m₀ : ℤ) :
    SheafOfModules.IsCoherent G ↔
      Module.Finite (sectionRing L) (twistModule (Stacks.Divisors.twistPow L G m₀) L) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  refine ⟨fun hG ↦ ?_, fun h ↦ ?_⟩
  · have := Stacks.Divisors.isCoherent_twistPow L G m₀
    exact Stacks.AlgebraicGeometry.ProperAmpleCohomology.moduleFinite_twistModule_of_isCoherent f
      (Stacks.Divisors.twistPow L G m₀) L hL
  · have := isQuasicoherent_twistPow_of_quasicoherent L G m₀
    have := isCoherent_of_finite_twistModule f L hL _ h
    have := Stacks.Divisors.isCoherent_twistPow L (Stacks.Divisors.twistPow L G m₀) (-m₀)
    exact Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso (R := X.ringCatSheaf)
      (twistPowUntwistIso L G m₀)

include hL in
/-- **XII.5.5** over an affine base: let `f : X → S` be proper, `S = Spec R` with `R` noetherian, `L` an ample invertible
module on `X`, `Z ⊆ X` closed with complement `U`, with inclusion `g : U → X`, `h = f ∘ g`, `F` a quasi-coherent module on `U`,
and `m₀` an integer. The following are equivalent:
(i) `⨁ h_*(F(m))` (`m ≥ m₀`) is of finite type, and `Rⁱh_*(F(m)) = 0` for `0 < i ≤ n` and `m` large;
(ii) `g_*F` is coherent, and `Rⁱg_*F = 0` for `0 < i ≤ n`;
(ii bis) `g_*F` is coherent, and has depth `> n + 1` at the points of `Z`.

In (i), `h_*(F(m)) = f_*(g_*(F)(m))` is written as `Γ(X, g_*(F)(m))`. SGA takes any noetherian `S`, and modules over a graded
algebra `𝒮` with `X ⊆ Proj(𝒮)`; here they are modules over `⨁ Γ(X, L^m)`. -/
theorem vanishing_tfae_of_finite (Z : Closeds X) (F : (complementOpen Z).toScheme.Modules) [F.IsQuasicoherent] (n : ℕ)
    (m₀ : ℤ) :
    List.TFAE [
      Module.Finite (sectionRing L) (twistModule
        (Stacks.Divisors.twistPow L ((Scheme.Modules.pushforward (complementOpen Z).ι).obj F) m₀) L) ∧
        ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m → ∀ i : ℕ, 0 < i → i ≤ n → IsZero
          (((Scheme.Modules.pushforward ((complementOpen Z).ι ≫ f)).rightDerived i).obj (openTwist L (complementOpen Z) F m)),
      SheafOfModules.IsCoherent ((Scheme.Modules.pushforward (complementOpen Z).ι).obj F) ∧
        ∀ i : ℕ, 0 < i → i ≤ n → IsZero (((Scheme.Modules.pushforward (complementOpen Z).ι).rightDerived i).obj F),
      SheafOfModules.IsCoherent ((Scheme.Modules.pushforward (complementOpen Z).ι).obj F) ∧
        ∀ x : X, x ∈ Z → ((n + 2 : ℕ) : ℕ∞) ≤
          ExposeIII.moduleStalkDepth ((Scheme.Modules.pushforward (complementOpen Z).ι).obj F) x] := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hq : ((Scheme.Modules.pushforward (complementOpen Z).ι).obj F).IsQuasicoherent := by
    have : (((Scheme.Modules.pushforward (complementOpen Z).ι).rightDerivedPlus ((0 : ℕ) : ℤ)).obj F).IsQuasicoherent :=
      Stacks.AlgebraicGeometry.Tag01XJQcohInduction.higherDirectImage_isQuasicoherent (complementOpen Z).ι F _
    have : (((Scheme.Modules.pushforward (complementOpen Z).ι).rightDerived 0).obj F).IsQuasicoherent :=
      Scheme.Modules.isQuasicoherent_of_iso
        ((Stacks.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward (complementOpen Z).ι) 0).app F).symm
    exact Scheme.Modules.isQuasicoherent_of_iso
      ((Scheme.Modules.pushforward (complementOpen Z).ι).rightDerivedZeroIsoSelf.app F)
  have hc := isCoherent_iff_finite_twistModule f L hL ((Scheme.Modules.pushforward (complementOpen Z).ι).obj F) m₀
  rw [← hc]
  tfae_have 1 ↔ 2 := and_congr_right fun h ↦ (vanishing_tfae f L hL Z F n h).out 1 2
  tfae_have 2 ↔ 3 := and_congr_right fun h ↦ (vanishing_tfae f L hL Z F n h).out 2 3
  tfae_finish

end Monoidal

end SGA.SGA2.ExposeXII
