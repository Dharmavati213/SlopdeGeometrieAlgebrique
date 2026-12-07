/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVII.DepthCriteria
import SGA.SGA2.ExposeVI.LocalCohomologyQuasicoherent
import SGA.SGA2.ExposeXII.FormalSections
import SGA.SGA2.ExposeXII.TwistDirectImages
import StacksFrontier.AlgebraicGeometry.AmpleNonvanishing.DerivedTwistDetection
import StacksFrontier.AlgebraicGeometry.AmpleTwistAcyclicity.Basic
import StacksFrontier.AlgebraicGeometry.Cohomology.KunnethLowDegree.Edge

/-!
# SGA 2, Exposé XII, 5.4 and 5.5: direct images of `F(m)` for `m` large

Let `f : X → S` be proper, `S` noetherian, `L` an invertible module on `X`, ample relative to `S`. Let `U ⊆ X` be open with
inclusion `g`, `h = f ∘ g`, and `F` a module on `U`. Write `F(m)` for `F ⊗ L^m`.

* `asymptoticMap`: the map `Rⁱh_*(F(m)) → f_*((Rⁱg_*F)(m))`.
* `exists_isIso_asymptoticMap` (5.4): if `Rⁱg_*F` is coherent for `i ≤ n`, this map is an isomorphism for `i ≤ n + 1` and
  `m` large.
* `isZero_of_forall_hom_twistPow_eq_zero`: a quasi-coherent module `G` is zero if no `G(m)`, with `m` large, has a nonzero
  section.
* `vanishing_tfae` (5.5): if `S` is affine and `g_*F` is coherent, the following are equivalent: `Rⁱh_*(F(m)) = 0` for
  `0 < i ≤ n` and `m` large; `Rⁱg_*F = 0` for `0 < i ≤ n`; `g_*F` has depth `> n + 1` outside `U`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace SGA.SGA2.ExposeXII

open Stacks.Divisors (twistPow)
open Stacks.Algebraization (tensorPowScheme)

attribute [local instance] HasDerivedCategory.standard

section Map

variable {X S : Scheme.{u}} (f : X ⟶ S) (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (U : X.Opens)
  (F : U.toScheme.Modules)

/-- The module `F(m)` on `U`. -/
abbrev openTwist (m : ℤ) : U.toScheme.Modules := twistPow (pullbackInvertible U.ι L) F m

/-- The map `Rⁱh_*(F(m)) → f_*(Rⁱg_*(F(m))) ≅ f_*((Rⁱg_*F)(m))`. -/
def asymptoticMap (m : ℤ) (i : ℕ) :
    ((Scheme.Modules.pushforward (U.ι ≫ f)).rightDerived i).obj (openTwist L U F m) ⟶
      (Scheme.Modules.pushforward f).obj (twistPow L (((Scheme.Modules.pushforward U.ι).rightDerived i).obj F) m) :=
  ((ExposeI.rightDerivedFunctorIso (Scheme.Modules.pushforwardComp U.ι f).symm i).hom.app (openTwist L U F m)) ≫
    ((Scheme.Modules.pushforward U.ι).rightDerivedEdge (Scheme.Modules.pushforward f) i).app (openTwist L U F m) ≫
      (Scheme.Modules.pushforward f).map ((rightDerivedPushforwardTwistIso U.ι L m i).hom.app F)

/-- The map is an isomorphism if `(R^qg_*F)(m)` has no higher direct images, for `q < i`. -/
theorem isIso_asymptoticMap_of_acyclic (m : ℤ) (i : ℕ)
    (h : ∀ q < i, isRightAcyclic (Scheme.Modules.pushforward f)
      (twistPow L (((Scheme.Modules.pushforward U.ι).rightDerived q).obj F) m)) : IsIso (asymptoticMap f L U F m i) := by
  have hinj := Stacks.KunnethLowDegree.preservesInjectiveObjects_pushforward U.ι
  have hedge : IsIso (((Scheme.Modules.pushforward U.ι).rightDerivedEdge (Scheme.Modules.pushforward f) i).app
      (openTwist L U F m)) := by
    refine Functor.isIso_rightDerivedEdge_app _ _ (isAcyclicClassFor_rightDerived (Scheme.Modules.pushforward f))
      (fun I hI p hp ↦ ?_) _ i fun q hq ↦ ?_
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
      have : Injective ((Scheme.Modules.pushforward U.ι).obj I) := hinj.injective_obj hI
      exact Functor.isZero_rightDerived_obj_injective_succ _ p _
    · exact (isRightAcyclic (Scheme.Modules.pushforward f)).prop_of_iso
        ((rightDerivedPushforwardTwistIso U.ι L m q).app F).symm (h q hq)
  have h₁ : IsIso ((ExposeI.rightDerivedFunctorIso (Scheme.Modules.pushforwardComp U.ι f).symm i).hom.app
      (openTwist L U F m)) := inferInstance
  have h₃ : IsIso ((Scheme.Modules.pushforward f).map ((rightDerivedPushforwardTwistIso U.ι L m i).hom.app F)) :=
    inferInstance
  exact IsIso.comp_isIso' h₁ (IsIso.comp_isIso' hedge h₃)

end Map

section Serre

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsNoetherian S] [IsProper f] (L : X.Modules)
  [Stacks.Ample.IsInvertibleModule X L] (hL : Stacks.RelativeAmple.IsRelativelyAmple f L)

include hL in
/-- Serre's theorem: if `G` is coherent, `G(m)` has no higher direct images for `m` large. -/
theorem exists_isRightAcyclic_twistPow (G : X.Modules) (hG : SheafOfModules.IsCoherent G) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → isRightAcyclic (Scheme.Modules.pushforward f) (twistPow L G (m : ℤ)) := by
  obtain ⟨m₀, hm₀⟩ :=
    Stacks.AlgebraicGeometry.AmpleTwistAcyclicity.exists_isZero_rightDerivedPlus_pushforward_tensorPowModule f G L hL
  refine ⟨m₀, fun m hm i hi ↦ ?_⟩
  refine (Stacks.DerivedIndexing.isZero_rightDerived_obj_iff (Scheme.Modules.pushforward f) i _).mpr ?_
  exact (hm₀ m i hm hi).of_iso (((Scheme.Modules.pushforward f).rightDerivedPlus (i : ℤ)).mapIso
    (Stacks.RelativeVeryAmple.tensorModulesMapIso X (Iso.refl G) (tensorPowSchemeIso L (m : ℤ))))

include hL in
/-- **XII.5.4**: let `f : X → S` be proper, `S` noetherian, `L` invertible on `X` and ample relative to `S`, `U ⊆ X` open with
inclusion `g`, `h = f ∘ g`, and `F` a module on `U`. If `Rⁱg_*F` is coherent for `i ≤ n`, then the map
`Rⁱh_*(F(m)) → f_*((Rⁱg_*F)(m))` is an isomorphism for `i ≤ n + 1` and `m` large.

SGA prints `G` for `F` on the right, and takes `X` in `Proj` of a graded algebra; here `f` is proper, as in the proof. `F` is
any module. -/
theorem exists_isIso_asymptoticMap (U : X.Opens) (F : U.toScheme.Modules) (n : ℕ)
    (hF : ∀ i ≤ n, SheafOfModules.IsCoherent (((Scheme.Modules.pushforward U.ι).rightDerived i).obj F)) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ i ≤ n + 1, IsIso (asymptoticMap f L U F (m : ℤ) i) := by
  have key : ∀ q : ℕ, ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → q ≤ n → isRightAcyclic (Scheme.Modules.pushforward f)
      (twistPow L (((Scheme.Modules.pushforward U.ι).rightDerived q).obj F) (m : ℤ)) := by
    intro q
    by_cases hq : q ≤ n
    · obtain ⟨m₀, hm₀⟩ := exists_isRightAcyclic_twistPow f L hL _ (hF q hq)
      exact ⟨m₀, fun m hm _ ↦ hm₀ m hm⟩
    · exact ⟨0, fun _ _ h ↦ absurd h hq⟩
  choose m₀ hm₀ using key
  refine ⟨(Finset.range (n + 1)).sup m₀, fun m hm i hi ↦ ?_⟩
  refine isIso_asymptoticMap_of_acyclic f L U F m i fun q hq ↦ ?_
  exact hm₀ q m ((Finset.le_sup (Finset.mem_range.2 (by omega))).trans hm) (by omega)

end Serre

section Detection

variable {X : Scheme.{u}} (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (hL : Stacks.Ample.IsAmple X L)

include hL in
/-- A quasi-coherent module `G` is zero if no `G(m)`, with `m` large, has a nonzero section. -/
theorem isZero_of_forall_hom_twistPow_eq_zero (G : X.Modules) [G.IsQuasicoherent] (m₀ : ℕ)
    (h : ∀ m : ℕ, m₀ ≤ m → ∀ φ : tensorPowScheme X L 0 ⟶ twistPow L G (m : ℤ), φ = 0) : IsZero G := by
  by_contra hG
  let N := twistPow L G (m₀ : ℤ)
  have hN : ¬ IsZero N := fun hN ↦ hG (by
    have h1 : IsZero ((twistPowFunctor L (m₀ : ℤ)).obj G) := hN
    rw [IsZero.iff_id_eq_zero] at h1 ⊢
    exact (twistPowFunctor L (m₀ : ℤ)).map_injective (by rw [CategoryTheory.Functor.map_id, h1, Functor.map_zero]))
  have hLq' : (Stacks.Ample.tensorPowModule X L (m₀ : ℤ)).IsQuasicoherent :=
    Stacks.AmpleGlobalGeneration.isQuasicoherent_tensorPowModule L _
  have hLq : (tensorPowScheme X L (m₀ : ℤ)).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_of_iso (tensorPowSchemeIso L (m₀ : ℤ)).symm
  have : N.IsQuasicoherent := @AlgebraicGeometry.tensorSheaf_isQuasicoherent X.toRingedSpace G _ ‹_› hLq
  obtain ⟨p, ψ, hψ⟩ := Stacks.AmpleNonvanishingChart.exists_hom_tensorPowModule_neg_ne_zero_of_isAmple L hL N hN
  -- twist by `p`
  let e₁ : tensorPowScheme X L 0 ≅ (twistPowFunctor L (p : ℤ)).obj (Stacks.Ample.tensorPowModule X L (-(p : ℤ))) :=
    eqToIso (by rw [neg_add_cancel]) ≪≫ (twistPowTensorPowIso L (-(p : ℤ)) (p : ℤ)).symm ≪≫
      (twistPowFunctor L (p : ℤ)).mapIso (tensorPowSchemeIso L _)
  let e₂ : (twistPowFunctor L (p : ℤ)).obj N ≅ twistPow L G ((m₀ + p : ℕ) : ℤ) :=
    twistPowTwistPowIso L G (m₀ : ℤ) (p : ℤ) ≪≫ eqToIso (by rw [Nat.cast_add])
  have h0 := h (m₀ + p) (Nat.le_add_right _ _) (e₁.hom ≫ (twistPowFunctor L (p : ℤ)).map ψ ≫ e₂.hom)
  refine hψ ((twistPowFunctor L (p : ℤ)).map_injective ?_)
  rw [Functor.map_zero, ← cancel_epi e₁.hom, ← cancel_mono e₂.hom, Category.assoc, h0, comp_zero, zero_comp]

end Detection

section Depth

variable {X : Scheme.{u}} [IsLocallyNoetherian X] (Z : Closeds X)

/-- The complement of `Z`. -/
abbrev complementOpen : X.Opens := Scheme.Modules.openComplementOf (Z : Set X) Z.isClosed

omit [IsLocallyNoetherian X] in
/-- The map `G → g_*(G|_U)` is an isomorphism if `G = g_*F`. -/
theorem isIso_toPushforwardRestrict_pushforward (F : (complementOpen Z).toScheme.Modules) :
    IsIso (Scheme.Modules.toPushforwardRestrict (Z : Set X) Z.isClosed
      ((Scheme.Modules.pushforward (complementOpen Z).ι).obj F)) := by
  have h := (Scheme.Modules.restrictAdjunction (complementOpen Z).ι).fullyFaithfulROfIsIsoCounit
  have hfull : (Scheme.Modules.pushforward (complementOpen Z).ι).Full := h.full
  have hfaith : (Scheme.Modules.pushforward (complementOpen Z).ι).Faithful := h.faithful
  have hfull' : (ExtensionByZeroModules.jPush (X := X.toTopCat) (complementOpen Z) X.ringCatSheaf).Full := hfull
  have hfaith' : (ExtensionByZeroModules.jPush (X := X.toTopCat) (complementOpen Z) X.ringCatSheaf).Faithful := hfaith
  have h1 := ((ExtensionByZeroModules.jStarAdjunction (X := X.toTopCat) (complementOpen Z)
    X.ringCatSheaf).isIso_unit_app_iff_mem_essImage
      (Y := (Scheme.Modules.pushforward (complementOpen Z).ι).obj F)).2 ⟨F, ⟨Iso.refl _⟩⟩
  exact IsIso.comp_isIso' h1 (Iso.isIso_hom _)

/-- **XII.5.5, (ii) ⇔ (ii bis)**: let `Z ⊆ X` be closed with complement `g : U → X`, and `F` a module on `U` such that
`g_*F` is coherent. Then `Rⁱg_*F = 0` for `0 < i ≤ n` if and only if `g_*F` has depth `≥ n + 2` at the points of `Z`. -/
theorem forall_isZero_rightDerived_iff_depth (F : (complementOpen Z).toScheme.Modules)
    (hF : SheafOfModules.IsCoherent ((Scheme.Modules.pushforward (complementOpen Z).ι).obj F)) (n : ℕ) :
    (∀ i : ℕ, 0 < i → i ≤ n → IsZero (((Scheme.Modules.pushforward (complementOpen Z).ι).rightDerived i).obj F)) ↔
      ∀ x : X, x ∈ Z → ((n + 2 : ℕ) : ℕ∞) ≤
        ExposeIII.moduleStalkDepth ((Scheme.Modules.pushforward (complementOpen Z).ι).obj F) x := by
  let G := (Scheme.Modules.pushforward (complementOpen Z).ι).obj F
  have : G.IsFinitePresentation := (ExposeVII.isCoherent_iff_isFinitePresentation _).mp hF
  have hiso := isIso_toPushforwardRestrict_pushforward Z F
  have h0 : IsZero ((Scheme.Modules.localCohomology (Z : Set X) 0).obj G) :=
    (isZero_kernel_of_mono (Scheme.Modules.toPushforwardRestrict (Z : Set X) Z.isClosed G)).of_iso
      (Scheme.Modules.localCohomologyZeroIso (Z : Set X) Z.isClosed G)
  have h1 : IsZero ((Scheme.Modules.localCohomology (Z : Set X) 1).obj G) :=
    (isZero_cokernel_of_epi (Scheme.Modules.toPushforwardRestrict (Z : Set X) Z.isClosed G)).of_iso
      (Scheme.Modules.localCohomologyOneIso (Z : Set X) Z.isClosed G)
  let e : (Scheme.Modules.restrictFunctor (complementOpen Z).ι).obj G ≅ F :=
    asIso ((Scheme.Modules.restrictAdjunction (complementOpen Z).ι).counit.app F)
  have hi : ∀ i : ℕ, 0 < i → (IsZero (((Scheme.Modules.pushforward (complementOpen Z).ι).rightDerived i).obj F) ↔
      IsZero ((Scheme.Modules.localCohomology (Z : Set X) (i + 1)).obj G)) := fun i hi ↦
    Iso.isZero_iff (((Scheme.Modules.pushforward (complementOpen Z).ι).rightDerived i).mapIso e.symm ≪≫
      Scheme.Modules.rightDerivedPushforwardRestrictIsoLocalCohomology (Z : Set X) Z.isClosed G i hi)
  rw [← ExposeVII.isZero_schemeLocalCohomology_iff_depth G Z (n + 2)]
  have hl : ∀ i, IsZero ((ExposeVI.schemeLocalCohomology Z i).obj G) ↔
      IsZero ((Scheme.Modules.localCohomology (Z : Set X) i).obj G) := fun i ↦
    Iso.isZero_iff ((ExposeVI.schemeLocalCohomologyIsoLocalCohomology Z i).app G)
  refine ⟨fun h i hin ↦ (hl i).2 ?_, fun h i h0i hin ↦ (hi i h0i).2 ((hl _).1 (h (i + 1) (by omega)))⟩
  match i with
  | 0 => exact h0
  | 1 => exact h1
  | i + 2 => exact (hi (i + 1) (by omega)).1 (h (i + 1) (by omega) (by omega))

end Depth

section Vanishing

variable {X W : Scheme.{u}} [IsAffine W] [IsNoetherian W] (f : X ⟶ W) [IsProper f] (L : X.Modules)
  [Stacks.Ample.IsInvertibleModule X L] (hL : Stacks.Ample.IsAmple X L)

omit [IsAffine W] [AlgebraicGeometry.IsNoetherian W] [IsProper f] in
/-- If `f_*N = 0`, then `N` has no nonzero sections. -/
theorem hom_eq_zero_of_isZero_pushforward {N : X.Modules} (hN : IsZero ((Scheme.Modules.pushforward f).obj N))
    (φ : tensorPowScheme X L 0 ⟶ N) : φ = 0 := by
  let e : (Scheme.Modules.pullback f).obj (SheafOfModules.unit W.ringCatSheaf) ≅ tensorPowScheme X L 0 :=
    Scheme.Modules.pullbackObjUnitIso f ≪≫ (Stacks.Ample.tensorPowModuleZeroIso X L).symm ≪≫
      (tensorPowSchemeIso L 0).symm
  rw [← cancel_epi e.hom, comp_zero]
  refine ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective ?_
  exact hN.eq_of_tgt _ _

include hL in
/-- **XII.5.5**, without the condition of finite type: let `f : X → S` be proper, `S` affine and noetherian, `L` an ample
invertible module on `X`, `Z ⊆ X` closed with complement `U`, with inclusion `g : U → X`, `h = f ∘ g`, and `F` a quasi-coherent
module on `U` such that `g_*F` is coherent. The following are equivalent:
(i) `Rⁱh_*(F(m)) = 0` for `0 < i ≤ n` and `m` large;
(ii) `Rⁱg_*F = 0` for `0 < i ≤ n`;
(ii bis) `g_*F` has depth `> n + 1` at the points of `Z`.

SGA takes any noetherian `S`. In (i), SGA asks that `⨁ h_*(F(m))` is of finite type; this says that `g_*F` is coherent. -/
theorem vanishing_tfae (Z : Closeds X) (F : (complementOpen Z).toScheme.Modules) [F.IsQuasicoherent] (n : ℕ)
    (hF : SheafOfModules.IsCoherent ((Scheme.Modules.pushforward (complementOpen Z).ι).obj F)) :
    List.TFAE [
      ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ i : ℕ, 0 < i → i ≤ n → IsZero
        (((Scheme.Modules.pushforward ((complementOpen Z).ι ≫ f)).rightDerived i).obj (openTwist L (complementOpen Z) F m)),
      ∀ i : ℕ, 0 < i → i ≤ n → IsZero (((Scheme.Modules.pushforward (complementOpen Z).ι).rightDerived i).obj F),
      ∀ x : X, x ∈ Z → ((n + 2 : ℕ) : ℕ∞) ≤
        ExposeIII.moduleStalkDepth ((Scheme.Modules.pushforward (complementOpen Z).ι).obj F) x] := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hL' : Stacks.RelativeAmple.IsRelativelyAmple f L :=
    (Stacks.RelativeAmpleAffineBase.isRelativelyAmple_iff_isAmple f L).mpr hL
  -- coherence in degrees where the direct images vanish
  have hcoh : ∀ k : ℕ, (∀ i : ℕ, 0 < i → i ≤ k →
      IsZero (((Scheme.Modules.pushforward (complementOpen Z).ι).rightDerived i).obj F)) → ∀ i ≤ k,
      SheafOfModules.IsCoherent (((Scheme.Modules.pushforward (complementOpen Z).ι).rightDerived i).obj F) := by
    intro k hk i hi
    rcases Nat.eq_zero_or_pos i with rfl | h
    · exact Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso (R := X.ringCatSheaf)
        ((Scheme.Modules.pushforward (complementOpen Z).ι).rightDerivedZeroIsoSelf.app F)
    · exact Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_isZero (R := X.ringCatSheaf) (hk i h hi)
  tfae_have 2 ↔ 3 := forall_isZero_rightDerived_iff_depth Z F hF n
  tfae_have 2 → 1 := by
    intro h
    obtain ⟨m₀, hm₀⟩ := exists_isIso_asymptoticMap f L hL' (complementOpen Z) F n (hcoh n h)
    refine ⟨m₀, fun m hm i h0 hi ↦ ?_⟩
    have := hm₀ m hm i (by omega)
    have h1 : IsZero ((Scheme.Modules.pushforward f).obj
        (twistPow L (((Scheme.Modules.pushforward (complementOpen Z).ι).rightDerived i).obj F) (m : ℤ))) :=
      (Scheme.Modules.pushforward f).map_isZero ((twistPowFunctor L (m : ℤ)).map_isZero (h i h0 hi))
    exact h1.of_iso (asIso (asymptoticMap f L (complementOpen Z) F (m : ℤ) i))
  tfae_have 1 → 2 := by
    rintro ⟨m₀, hm₀⟩ i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro h0 hi
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
      obtain ⟨m₁, hm₁⟩ := exists_isIso_asymptoticMap f L hL' (complementOpen Z) F k
        (hcoh k fun q hq hqk ↦ ih q (by omega) hq (by omega))
      have hqc : (((Scheme.Modules.pushforward (complementOpen Z).ι).rightDerived (k + 1)).obj F).IsQuasicoherent := by
        have : (((Scheme.Modules.pushforward (complementOpen Z).ι).rightDerivedPlus ((k + 1 : ℕ) : ℤ)).obj F).IsQuasicoherent :=
          Stacks.AlgebraicGeometry.Tag01XJQcohInduction.higherDirectImage_isQuasicoherent (complementOpen Z).ι F _
        exact Scheme.Modules.isQuasicoherent_of_iso
          ((Stacks.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward (complementOpen Z).ι) (k + 1)).app F).symm
      refine isZero_of_forall_hom_twistPow_eq_zero L hL _ (max m₀ m₁) fun m hm φ ↦ ?_
      have := hm₁ m (le_trans (le_max_right _ _) hm) (k + 1) le_rfl
      exact hom_eq_zero_of_isZero_pushforward f L ((hm₀ m (le_trans (le_max_left _ _) hm) (k + 1) h0 hi).of_iso
        (asIso (asymptoticMap f L (complementOpen Z) F (m : ℤ) (k + 1))).symm) φ
  tfae_finish

end Vanishing

end SGA.SGA2.ExposeXII
