/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.SerreSurfaceQuotient
import StacksFrontier.AlgebraicGeometry.Blowup.RegularSurfaceBlowupGlobal
import StacksFrontier.AlgebraicGeometry.Blowup.StructureSheafPushforward
import StacksFrontier.AlgebraicGeometry.Blowup.RegularSurfaceExceptionalCurveGlobal
import StacksFrontier.AlgebraicGeometry.Blowup.ReesAlgebra.Proper
import StacksFrontier.AlgebraicGeometry.Blowup.Transform.Integral
import StacksFrontier.AlgebraicGeometry.Blowup.IsomorphismOffCenter.Basic
import StacksFrontier.AlgebraicGeometry.Chow.Setup.JacobsonDimension
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.CurveDeltaDimension

/-!
# Serre's surface: blowing up the point `a` (SGA 1, XI.3)

SGA: "Replacing now `X` by the scheme obtained by blowing up `a`, the preceding conditions remain
satisfied, but moreover `f` is a morphism `X₁ ⟶ ℙ¹`." This file makes the blow-up `X₁` of Serre's
surface `V` at `a`, with Stacks' global blow-up `blowUp (vanishingIdeal {a})`, and proves what SGA
uses about it. The morphism `f` is not made here.

* `blowUp_point`: for a regular integral surface `V` proper over a field and a closed point `a`,
  the blow-up `X₁ ⟶ V` at `a` is proper, `X₁` is proper over `k`, integral, regular, of dimension
  `2`; the blow-up is an isomorphism away from `a`, `π_* 𝒪_{X₁} = 𝒪_V`, and the exceptional curve
  is a projective line of the first kind.
* `exists_blowUp`: the same for Serre's surface and the point `a` under the base locus
  `x = y = 0`.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace IsLocalRing

noncomputable section

namespace SGA.SGA1.ExposeXI.SerreSurface

open FermatHypersurface ExposeV

section General

variable {k : Type u} [Field k] {V : Scheme.{u}} (v : V ⟶ Spec (.of k)) (a : V)
  (ha : IsClosed ({a} : Set V))

/-- The ideal sheaf of the reduced closed point `a`. -/
abbrev pointIdeal : V.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal (⟨{a}, ha⟩ : Closeds V)

/-- The blow-up `X₁` of `V` at the closed point `a`. -/
abbrev pointBlowUp : Scheme.{u} := blowUp (pointIdeal a ha)

/-- The blow-up morphism `π : X₁ ⟶ V`. -/
abbrev pointBlowUpToBase : pointBlowUp a ha ⟶ V := blowUpToBase (pointIdeal a ha)

/-- **The blow-up of a regular surface at a closed point.** Let `V` be an integral scheme, proper
over a field `k`, regular and of dimension `2`, and `a` a closed point. The blow-up
`π : X₁ ⟶ V` of `a` is proper, `X₁` is proper over `k`, integral, regular, of dimension `2`;
`π` is an isomorphism over every open not containing `a`; `π_* 𝒪_{X₁} = 𝒪_V`; the local ring
of `V` at `a` has dimension `2`; and the exceptional curve is a projective line over `κ(a)` of
the first kind (its normal sheaf is `𝒪(-1)`).

These are Stacks' results (Tags 02OS, 0AGR, 02ND, 02QO, EGA III 4.3.12, EGA IV 19.4.10) put
together. -/
theorem blowUp_point [IsProper v] [IsIntegral V] (hreg : IsRegular V)
    (hdim : topologicalKrullDim V = 2) :
    IsProper (pointBlowUpToBase a ha) ∧ IsProper (pointBlowUpToBase a ha ≫ v) ∧
      IsIntegral (pointBlowUp a ha) ∧ IsRegular (pointBlowUp a ha) ∧
      topologicalKrullDim (pointBlowUp a ha) = 2 ∧
      (∀ W : V.Opens, a ∉ W → IsIso (pointBlowUpToBase a ha ∣_ W)) ∧
      IsIso (pointBlowUpToBase a ha).c ∧
      ringKrullDim (V.presheaf.stalk a) = 2 ∧
      ∃ e : projectiveLineProj (ResidueField (V.presheaf.stalk a)) ≅
          (exceptionalIdeal (pointIdeal a ha)).subscheme,
        (exceptionalIdeal (pointIdeal a ha)).IsExceptionalCurveOfFirstKind
          (ResidueField (V.presheaf.stalk a)) e := by
  have : IsNoetherian V := isNoetherian_of_isProper v
  have hI := Stacks.ResolutionOfSurfaces.vanishingIdeal_singleton_ne_bot hdim a ha
  have hprop : IsProper (pointBlowUpToBase a ha) := inferInstance
  have hstalk : ringKrullDim (V.presheaf.stalk a) = 2 := by
    rw [← Stacks.Chow.topologicalKrullDim_eq_ringKrullDim_stalk_of_isClosed
      (Stacks.Chow.fieldChowSituation k) (fun _ _ ↦ rfl) v (𝟙 V) a ha, hdim]
  obtain ⟨hreg₁, hdim₁⟩ := isRegular_and_topologicalKrullDim_blowUp_vanishingIdeal_singleton V
    hreg hdim a ha
  refine ⟨hprop, inferInstance, isIntegral_blowUp _ hI, hreg₁, hdim₁, fun W haW ↦ ?_,
    isIso_c_blowUpToBase_vanishingIdeal_singleton hreg hdim a ha, hstalk,
    Stacks.Blowup.exists_isExceptionalCurveOfFirstKind_exceptionalIdeal_vanishingIdeal a ha
      (hreg.isRegularLocalRing_stalk a) hstalk⟩
  refine isIso_blowUpToBase_restrict_of_subset_compl_support _ W fun z hz hza ↦ haW ?_
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at hza
  rw [← Set.mem_singleton_iff.mp hza]
  exact hz

end General

variable {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ} [NeZero n] [NeZero (n : k)]
  {V : Scheme.{u}} {q : hypersurface k 4 n ⟶ V} (hTq : ∀ ζ, act k 4 n ζ ≫ q = q) [IsFinite q]
  (hsec : ∀ U, SectionsAreInvariant (act k 4 n) q hTq U)

include hsec in
/-- **XI.3, Serre's surface blown up at `a`.** Let `k` be algebraically closed, `n ≥ 2` not zero in
`k`, and `q : F ⟶ V` a quotient of the Fermat surface `xⁿ + yⁿ + zⁿ + tⁿ = 0` by `μ_n(k)`
(V.1.3: `q` finite and `𝒪_V = (q_* 𝒪_F)^G`), with `V` smooth and proper over `k` (as for the
quotient of `exists_quotient`, when `n ≥ 5` is prime). There is a closed point `a` of `V` whose
fibre is the base locus `x = y = 0`, and the blow-up `π : X₁ ⟶ V` of `a` has these properties:
`X₁` is proper over `k`, integral, regular, of dimension `2`; `π` is an isomorphism over every open
not containing `a`; `π_* 𝒪_{X₁} = 𝒪_V`; the exceptional curve is a projective line of the first
kind.

SGA does not list these properties; it uses them when it says that `X₁` is again a nonsingular
projective surface. We prove properness over `k`, not projectivity. -/
theorem exists_blowUp (v : V ⟶ Spec (.of k)) [IsProper v] [Smooth v] (hn : 2 ≤ n) :
    ∃ (a : V) (ha : IsClosed ({a} : Set V)), (∀ p, p ∈ baseLocus k n ↔ q p = a) ∧
      IsProper (pointBlowUpToBase a ha ≫ v) ∧ IsIntegral (pointBlowUp a ha) ∧
      IsRegular (pointBlowUp a ha) ∧ topologicalKrullDim (pointBlowUp a ha) = 2 ∧
      (∀ W : V.Opens, a ∉ W → IsIso (pointBlowUpToBase a ha ∣_ W)) ∧
      IsIso (pointBlowUpToBase a ha).c ∧
      ∃ e : projectiveLineProj (ResidueField (V.presheaf.stalk a)) ≅
          (exceptionalIdeal (pointIdeal a ha)).subscheme,
        (exceptionalIdeal (pointIdeal a ha)).IsExceptionalCurveOfFirstKind
          (ResidueField (V.presheaf.stalk a)) e := by
  obtain ⟨a, ha_closed, ha⟩ := exists_point hTq hsec
  have hsurj := (surjective_and_orbit_of_sectionsAreInvariant isRightAction_act (hTp := hTq)
    (fun U _ ↦ hsec U)).1
  have : Surjective q := ⟨hsurj⟩
  obtain ⟨-, hreg, hint, hdim⟩ := quotient_isRegular (q := q) v hn (NeZero.ne _)
  obtain ⟨-, h1, h2, h3, h4, h5, h6, -, h7⟩ := blowUp_point v a ha_closed hreg hdim
  exact ⟨a, ha_closed, ha, h1, h2, h3, h4, h5, h6, h7⟩

end SGA.SGA1.ExposeXI.SerreSurface
