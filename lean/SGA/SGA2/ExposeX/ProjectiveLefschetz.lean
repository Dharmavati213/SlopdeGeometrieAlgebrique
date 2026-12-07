/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Axiom Math, SlopdeGeometrieAlgebrique contributors
-/
-- Parts of this file are adapted from the Stacks Project in Lean by Axiom Math (Apache-2.0):
-- https://github.com/AxiomMath/Stacks/blob/012108f61d7f92a6ffc35ec3f263b6da5d438125/StacksFrontier/AlgebraicGeometry/Algebraization/LefschetzCompletedStalkDepthCriterion.lean
-- They were changed for this repository.
import SGA.SGA2.ExposeX.LefschetzTheorem
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.LefschetzZeroSchemeRestrictionFromDepth
import StacksFrontier.AlgebraicGeometry.Algebraization.LefschetzFiniteLocallyFreeEquivalence

/-!
# SGA 2, Exposé X, 2.2: `Lef` and `Leff` for an ample divisor on a proper scheme over a field

SGA 2 X.2.2: let `X` be proper over a field `K`, `L` an ample invertible `𝒪_X`-module,
`t ∈ Γ(X, L)` an `𝒪_X`-regular section and `Y = V(t)`. If `depth 𝒪_{X,x} ≥ 2` at every closed
point `x` of `X`, then `Lef(X, Y)`; if moreover `depth 𝒪_{X,y} ≥ 3` at every closed point `y` of
`Y`, then `Leff(X, Y)`. SGA defers the proof to Exposé XII.

Here the statement `ProjectiveLefschetzStatement` is proved (`projectiveLefschetzStatement`) from
the Stacks Project:

* `Lef(X, Y)` on every open `U ⊇ Y` is [Stacks, Tag 0EL2] for the powers of an ample invertible
  module (`Stacks.Algebraization.amplePowerSectionsCompleteFromDepth`) followed by the implication
  (2) ⇒ (3) of [Stacks, Tag 0EJZ], under the hypothesis `depth 𝒪_{X,x} + dim {x}‾ > 1` off `Y`;
* the effectivity half of `Leff(X, Y)` is the essential surjectivity half of
  [Stacks, Tag 0EL7] ([Stacks, Tag 0EL5] and the passage to the locus where the algebraization is
  free). The Stacks statement asks for `depth 𝒪_{X,x} + dim {x}‾ > 2` at *every* point off `Y`,
  closed points included, where SGA only asks for depth `≥ 2`; its proof uses the bound only at
  points specializing into `Y`, so it is rerun here with that weaker hypothesis
  (`isNeighbourhoodCompletionFiniteLocallyFree_zeroScheme`).

SGA's pointwise hypotheses at closed points give the Stacks bounds through the semicontinuity of
`depth 𝒪_{X,x} + dim {x}‾` along generizations (`depth_add_dimClosureAt_le_of_specializes`,
[Stacks, Tag 0FCC] and the dimension formula for schemes of finite type over a field).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

namespace SGA.SGA2.ExposeX

open Stacks.FundamentalGroup (Neighborhood)
open Stacks.Algebraization (dimClosureAt enatToEInt krullDimToEInt)

section Depth

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsLocallyNoetherian X]
  (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]

include f in
/-- On a scheme locally of finite type over a field, `depth 𝒪_{X,x} + dim {x}‾` does not drop
along a generization `x ⤳ y`: `depth 𝒪_{X,y} + dim {y}‾ ≤ depth 𝒪_{X,x} + dim {x}‾`. This is
[Stacks, Tag 0FCC] for `𝒪_{X,x}`, a localization of `𝒪_{X,y}` at a prime `𝔭`, together with
`dim 𝒪_{X,y}/𝔭 + dim {y}‾ = dim {x}‾`. -/
theorem depth_add_dimClosureAt_le_of_specializes {x y : X} (h : x ⤳ y) :
    (Module.depth (X.presheaf.stalk y) (maximalIdeal (X.presheaf.stalk y))
        (X.presheaf.stalk y) : WithBot ℕ∞) + dimClosureAt X y ≤
      (Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
        (X.presheaf.stalk x) : WithBot ℕ∞) + dimClosureAt X x := by
  let : Algebra (X.presheaf.stalk y) (X.presheaf.stalk x) :=
    (X.presheaf.stalkSpecializes h).hom.toAlgebra
  have := Stacks.StalkSpecialization.isLocalization_atPrime_stalkSpecializes h
  set P := (maximalIdeal (X.presheaf.stalk x)).under (X.presheaf.stalk y) with hP
  have key := Module.depth_le_depth_localized_add_ringKrullDim_quotient
    (X.presheaf.stalk y) P (X.presheaf.stalk x) (X.presheaf.stalk x)
    (Algebra.linearMap (X.presheaf.stalk y) (X.presheaf.stalk x))
  have hPx : X.fromSpecStalk y ⟨P, inferInstance⟩ = x := by
    have e := congrArg (fun g : Spec (X.presheaf.stalk x) ⟶ X => g.base (closedPoint _))
      (Scheme.SpecMap_stalkSpecializes_fromSpecStalk h)
    simp only [Scheme.Hom.comp_base, Scheme.fromSpecStalk_closedPoint] at e
    exact Eq.trans rfl e
  have hdim := Stacks.Algebraization.ringKrullDim_quotient_add_dimClosureAt k f y ⟨P, inferInstance⟩
  rw [hPx] at hdim
  calc _ ≤ ((Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
          (X.presheaf.stalk x) : WithBot ℕ∞) + ringKrullDim (X.presheaf.stalk y ⧸ P)) +
          dimClosureAt X y := add_le_add key le_rfl
    _ = _ := by rw [add_assoc, ← hdim]

variable [CompactSpace X]

include f in
/-- If `depth 𝒪_{X,y} ≥ n` at every closed point `y` of `{x}‾`, then
`depth 𝒪_{X,x} + dim {x}‾ ≥ n` (`X` quasi-compact, locally of finite type over a field). -/
theorem le_depth_add_dimClosureAt_of_isClosed (n : ℕ) {x : X} {Z : Set X} (hZ : IsClosed Z)
    (hxZ : (Z ∩ closure ({x} : Set X)).Nonempty)
    (h : ∀ y ∈ Z, IsClosed ({y} : Set X) →
      (n : ℕ∞) ≤ Module.depth (X.presheaf.stalk y) (maximalIdeal (X.presheaf.stalk y))
        (X.presheaf.stalk y)) :
    ((n : ℕ) : WithBot ℕ∞) ≤
      (Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
        (X.presheaf.stalk x) : WithBot ℕ∞) + dimClosureAt X x := by
  obtain ⟨y, hy, hycl⟩ := (hZ.inter isClosed_closure).exists_closed_singleton hxZ
  have hxy : x ⤳ y := specializes_iff_mem_closure.mpr hy.2
  have hmono := depth_add_dimClosureAt_le_of_specializes f hxy
  rw [Stacks.Algebraization.dimClosureAt_eq_zero_of_closure_singleton_eq hycl.closure_eq,
    add_zero] at hmono
  exact le_trans (by exact_mod_cast h y hy.1 hycl) hmono

include f in
/-- The hypothesis of X.2.2 (i) gives that of [Stacks, Tag 0ELC]: if `depth 𝒪_{X,x} ≥ 2` at every
closed point, then `depth 𝒪_{X,x} + dim {x}‾ > 1` everywhere. -/
theorem depthAddDimGtOneOutsideSupport_of_isClosed (Y : X.IdealSheafData)
    (h : ∀ x : X, IsClosed ({x} : Set X) →
      2 ≤ Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
        (X.presheaf.stalk x)) :
    Stacks.FundamentalGroup.DepthAddDimGtOneOutsideSupport X Y := by
  intro x _
  have key := le_depth_add_dimClosureAt_of_isClosed f 2 isClosed_univ
    ⟨x, trivial, subset_closure rfl⟩ fun y _ hy => h y hy
  have hm := Stacks.Algebraization.krullDimToEInt_mono key
  rw [Stacks.Algebraization.krullDimToEInt_add, Stacks.Algebraization.krullDimToEInt_coe] at hm
  refine lt_of_lt_of_le ?_ hm
  change ((1 : ℤ) : EInt) < ((2 : ℤ) : EInt)
  exact WithBotTop.coe_lt_coe.mpr (by norm_num)

end Depth

/-! ### The essential surjectivity half of [Stacks, Tag 0EL7], with SGA's hypotheses -/

section Effective

open Stacks.Algebraization

/-- The criterion of [Stacks, Tag 0EL5] at a point `q` of `V(𝓘)`, from the bound
`depth 𝒪_{X,x} + dim {x}‾ > 2` at the points `x ∉ V(𝓘)` specializing into `V(𝓘)` only (the
Stacks statement `two_lt_completedStalkDepth_add_of_two_lt_localDepthAddDimClosure` asks for it at
every `x ∉ V(𝓘)`; its proof uses it only at a generization of `q`). -/
theorem two_lt_completedStalkDepth_add_of_specializes {k : Type u} [Field k] {X : Scheme.{u}}
    [IsLocallyNoetherian X] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (J : X.IdealSheafData) (F : Stacks.Coherent.CoherentAdicSystems J)
    (hdepth : ∀ x : X, x ∉ J.support → (∃ q ∈ J.support, x ⤳ q) →
      ((2 : ℕ) : WithBot ℕ∞) < localDepthAddDimClosure X x)
    {q : X} (hq : q ∈ J.support)
    (hfree : Module.Free (completedLocalRing J q) (completedStalk J F q))
    (p : PrimeSpectrum (completedLocalRing J q)) (hp : ¬ completedLocalIdeal J q ≤ p.asIdeal) :
    ((2 : ℕ) : WithBot ℕ∞) < (completedStalkDepth J F q p : WithBot ℕ∞) +
      ringKrullDim (completedLocalRing J q ⧸ p.asIdeal) + dimClosureAt X q := by
  have hx := hdepth _ (fromSpecStalk_comap_notMem_support J q p hp)
    ⟨q, hq, (Scheme.range_fromSpecStalk (x := q)).subset ⟨_, rfl⟩⟩
  rw [localDepthAddDimClosure,
    ← depth_add_ringKrullDim_add_dimClosureAt_completedLocalRing k f J hq p] at hx
  refine hx.trans_le (add_le_add_left (add_le_add_left (WithBot.coe_le_coe.mpr ?_) _) _)
  have : Module.Finite (completedLocalRing J q) (completedStalk J F q) :=
    finite_completedStalk J F q
  have : Module.Free (Localization.AtPrime p.asIdeal)
      (LocalizedModule p.asIdeal.primeCompl (completedStalk J F q)) :=
    Module.free_of_isLocalizedModule p.asIdeal.primeCompl
      (LocalizedModule.mkLinearMap p.asIdeal.primeCompl (completedStalk J F q))
  rw [completedStalkDepth, Module.depth_eq_depth_of_linearEquiv _ (localizedRingEquiv p.asIdeal)]
  exact AlgebraicGeometry.depth_le_depth_of_free _ _

/-- The essential surjectivity half of [Stacks, Tag 0EL7] under the bound
`depth 𝒪_{X,x} + dim {x}‾ > 2` at the points `x ∉ Y` specializing into `Y = Z(s)` only: every
finite locally free formal module along `Y` is the completion of a finite locally free module on
an open neighbourhood of `Y`. -/
theorem isNeighbourhoodCompletionFiniteLocallyFree_zeroScheme (k : Type u) [Field k]
    {X : Scheme.{u}} [IsLocallyNoetherian X] (f : X ⟶ Spec (.of k)) [IsProper f]
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (hL : Stacks.Ample.IsAmple X L)
    (s : Γ(L, ⊤))
    (hdepth : ∀ x : X, x ∉ (zeroScheme X L s).support →
      (∃ q ∈ (zeroScheme X L s).support, x ⤳ q) →
      ((2 : ℕ) : WithBot ℕ∞) < localDepthAddDimClosure X x)
    (F : Stacks.Coherent.CoherentAdicSystems (zeroScheme X L s))
    (hF : IsFiniteLocallyFreeAdic (zeroScheme X L s) F) :
    IsNeighbourhoodCompletionFiniteLocallyFree (zeroScheme X L s) F := by
  obtain ⟨G, ⟨e⟩⟩ := isCompletionOfCoherent_of_two_lt_depth_add_dim k f L hL s F
    fun q hq p hp => two_lt_enatToEInt_add_krullDimToEInt_add
      (two_lt_completedStalkDepth_add_of_specializes f _ F hdepth hq
        (free_completedStalk_of_isFiniteLocallyFreeAdic _ F hF hq) p hp)
  obtain ⟨V, hV, hfree⟩ := exists_isFiniteLocallyFree_restrict_of_completion_iso _ F hF G e
  have : IsLocallyNoetherian V.toScheme := isLocallyNoetherian_of_isOpenImmersion V.ι
  exact ⟨V, hV, restrictCoherentModules V.ι G, hfree,
    ⟨(completionRestrictOpenIso V.ι _ G).symm ≪≫ Functor.isoWhiskerRight e _⟩⟩

end Effective

/-! ### X.2.2 -/

/-- X.2.2 (i), with Stacks' hypothesis: if `depth 𝒪_{X,x} + dim {x}‾ > 1` at every `x ∉ Y`, then
`Lef(X, Y)` for the zero scheme `Y` of a section of an ample invertible module on a proper scheme
over a field ([Stacks, Tag 0EL2], [Stacks, Tag 0EJZ]). -/
theorem lef_zeroScheme (K : Type u) [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
    [IsProper f] (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    (hL : Stacks.Ample.IsAmple X L) (t : Γ(L, ⊤))
    (hdepth : Stacks.FundamentalGroup.DepthAddDimGtOneOutsideSupport X (zeroScheme X L t)) :
    Lef X (zeroScheme X L t) := by
  have hamp : AlgebraicGeometry.Scheme.Modules.IsAmple X L :=
    (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X L).mpr hL
  have : IsNoetherian X := Stacks.FundamentalGroup.isNoetherian_of_isProper_of_isAmple K f L hamp
  intro W
  have : IsNoetherian (Neighborhood.open X (zeroScheme X L t) W).toScheme :=
    Stacks.Coherent.isNoetherian_of_isOpenImmersion (Neighborhood.open X (zeroScheme X L t) W).ι
  exact Stacks.Algebraization.sectionsCompleteFiniteLocallyFree_of_sectionsCompleteAmplePowers _
    ((Stacks.Algebraization.amplePowerSectionsCompleteFromDepth K f L hamp t hdepth).2 W)

/-- X.2.2: let `X` be proper over a field `K`, `L` an ample invertible `𝒪_X`-module,
`t ∈ Γ(X, L)` and `Y = V(t)`. (i) If `depth 𝒪_{X,x} ≥ 2` at every closed point `x`, then
`Lef(X, Y)`; (ii) if moreover `depth 𝒪_{X,y} ≥ 3` at every closed point `y ∈ Y`, then
`Leff(X, Y)`. The hypothesis that `t` is `𝒪_X`-regular is not used. -/
theorem projectiveLefschetzStatement : ProjectiveLefschetzStatement.{u} := by
  intro K _ X f _ _ L _ hL t _ h2
  have : IsNoetherian X := Stacks.FundamentalGroup.isNoetherian_of_isProper_of_isAmple K f L
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X L).mpr hL)
  have hlef := lef_zeroScheme K f L hL t
    (depthAddDimGtOneOutsideSupport_of_isClosed f _ h2)
  refine ⟨hlef, fun h3 => ⟨hlef, fun F hF => ?_⟩⟩
  refine isNeighbourhoodCompletionFiniteLocallyFree_zeroScheme K f L hL t
    (fun x _ ⟨q, hq, hxq⟩ => ?_) F hF
  have key := le_depth_add_dimClosureAt_of_isClosed f 3 (zeroScheme X L t).support.isClosed
    ⟨q, hq, specializes_iff_mem_closure.mp hxq⟩ fun y hy hycl => h3 y hy hycl
  exact lt_of_lt_of_le (by exact_mod_cast (show (2 : ℕ) < 3 by norm_num)) key

end SGA.SGA2.ExposeX
