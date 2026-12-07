/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.RegularQuotient
import SGA.SGA1.ExposeII.Field
import SGA.SGA2.ExposeXII.ComparisonInjective
import SGA.SGA2.ExposeXII.SectionDepth
import StacksFrontier.AlgebraicGeometry.Algebraization.CoherentTripleTwist
import StacksFrontier.AlgebraicGeometry.AmplePullback.Affine
import StacksFrontier.AlgebraicGeometry.Chow.RationalEquivalence.IntersectionInvertibleSheaf
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeRegular
import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk
import StacksFrontier.AlgebraicGeometry.Picard.SmoothCurveLocalDimension
import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Basic
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.AmpleTwistingSheaf
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothOfRelativeDimension
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.TwistAsTensorPower
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.MiddleVanishing

/-!
# SGA 2, Exposé XII, 3.7: the cohomology of a complete intersection

Let `X` be a complete intersection of dimension `n` in `ℙʳ_k`. The proof of SGA 2 XII.3.7 uses that
`Hⁱ(X, 𝒪_X(m)) = 0` for `0 < i < n` and all `m`, and that the local rings of `X` at the closed
points are quotients of regular local rings by regular sequences. Both are proved by cutting with one
hypersurface at a time (`IsGoodIntersection.cut`), starting from `ℙʳ_k`
(`isGoodIntersection_projectiveSpace`).
-/

universe u
open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing MonoidalCategory
namespace SGA.SGA2.ExposeXII
open Stacks.Divisors (twistPow)
attribute [local instance] HasDerivedCategory.standard AlgebraicGeometry.schemeModulesMonoidal
variable {X : Scheme.{u}}

theorem mono_whiskerLeft_of_isInvertible (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    {A B : X.Modules} (g : A ⟶ B) (hg : Mono g) : Mono (M ◁ g) := by
  let T : X.Modules ⥤ X.Modules := (Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
    ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)
      X.ringCatSheaf.2⟩).obj M
  have hM := Stacks.RelativeVeryAmple.stacksIsInvertible X M
  have hT : T.IsEquivalence :=
    Stacks.SheafOfModules.tensorLeftFunctor_isEquivalence X.presheaf X.ringCatSheaf.2 M
  have : T.PreservesMonomorphisms := inferInstance
  exact @Functor.map_mono _ _ _ _ T this _ _ g hg

/-- Let `N` be invertible, `s` a regular section of `N` with zero scheme `Z`, and `M` invertible. If
`Hⁿ(M ⊗ N) = 0` and `Hⁿ⁺¹(M) = 0`, then `Hⁿ(Z, (M ⊗ N)|_Z) = 0`. -/
theorem isZero_cohomologyOverField_pullback_zeroScheme (k : Type u) [Field k]
    (f : X ⟶ Spec (.of k)) (N : X.Modules) [Stacks.Ample.IsInvertibleModule X N] (s : Γ(N, ⊤))
    (hs : Mono (Stacks.EnriquesSeveriZariski.sectionHom N s)) (M : X.Modules)
    [Stacks.Ample.IsInvertibleModule X M] (n : ℕ)
    (h₁ : IsZero (cohomologyOverField k f (M ⊗ N) n))
    (h₂ : IsZero (cohomologyOverField k f M (n + 1))) :
    IsZero (cohomologyOverField k ((zeroScheme X N s).subschemeι ≫ f)
      ((Scheme.Modules.pullback (zeroScheme X N s).subschemeι).obj (M ⊗ N)) n) := by
  obtain ⟨s', rfl⟩ : ∃ s' : N.sections, s'.eval (op ⊤) = s :=
    ⟨(Stacks.NonvanishingSpelling.sectionsEquiv X N).symm s,
      (Stacks.NonvanishingSpelling.sectionsEquiv X N).apply_symm_apply s⟩
  have hg : N.unitHomEquiv.symm s' = Stacks.EnriquesSeveriZariski.sectionHom N (s'.eval (op ⊤)) :=
    congrArg N.unitHomEquiv.symm
      ((Stacks.NonvanishingSpelling.sectionsEquiv X N).symm_apply_apply s').symm
  have hmono : Mono ((ρ_ M).inv ≫ M ◁ N.unitHomEquiv.symm s') := by
    have h1 : Mono (N.unitHomEquiv.symm s') := hg ▸ hs
    have h2 := mono_whiskerLeft_of_isInvertible M (N.unitHomEquiv.symm s') h1
    exact @mono_comp _ _ _ _ _ _ (@IsSplitMono.mono _ _ _ _ _ inferInstance) _ h2
  obtain ⟨e, he⟩ := AlgebraicGeometry.exists_cokernelIso_unit_zeroScheme_twist' X N s' M
  obtain ⟨h, hS⟩ := ShortComplex.shortExact_of_cokernelIso _ hmono e he
  have h₃ := isZero_cohomologyOverField_X₃ k f hS n h₁ h₂
  exact (cohomologyOverFieldPushforwardIsoOfIsClosedImmersion k
    (zeroScheme X N (s'.eval (op ⊤))).subschemeι f _ n).isZero_iff.mpr h₃

/-- At a point of the zero scheme `Z` of a regular section, `𝒪_Z` is the quotient of `𝒪_X` by one
regular element. -/
theorem exists_ker_stalkMap_zeroScheme_eq_span (N : X.Modules) [Stacks.Ample.IsInvertibleModule X N]
    (s : Γ(N, ⊤)) (hs : Mono (Stacks.EnriquesSeveriZariski.sectionHom N s))
    (z : (zeroScheme X N s).subscheme) :
    ∃ a : X.presheaf.stalk ((zeroScheme X N s).subschemeι z),
      IsSMulRegular (X.presheaf.stalk ((zeroScheme X N s).subschemeι z)) a ∧
      RingHom.ker ((zeroScheme X N s).subschemeι.stalkMap z).hom = Ideal.span {a} := by
  set x := (zeroScheme X N s).subschemeι z with hx
  obtain ⟨U, hxU, -, ⟨e⟩⟩ := exists_affineOpens_linearEquiv_le X N x ⊤ trivial
  have hreg : IsRegular (e (N.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op s)) := by
    have h := isRegular_coordinate_of_isRegularSection X N
      ((Stacks.NonvanishingSpelling.sectionsEquiv X N).symm s) hs U e
    rwa [show ((Stacks.NonvanishingSpelling.sectionsEquiv X N).symm s).eval (op ⊤) = s from
      (Stacks.NonvanishingSpelling.sectionsEquiv X N).apply_symm_apply s] at h
  refine ⟨X.presheaf.germ U.1 x hxU (e (N.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op s)), ?_, ?_⟩
  · let : Algebra Γ(X, U.1) (X.presheaf.stalk x) := (X.presheaf.germ U.1 x hxU).hom.toAlgebra
    have : IsLocalization.AtPrime (X.presheaf.stalk x) (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal :=
      U.2.isLocalization_stalk ⟨x, hxU⟩
    have hflat : Module.Flat Γ(X, U.1) (X.presheaf.stalk x) :=
      IsLocalization.flat _ (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
    exact IsSMulRegular.of_flat (S := X.presheaf.stalk x) hreg.left.isSMulRegular
  · rw [← AlgebraicGeometry.IdealSheafData.stalk_ker_of_isClosedImmersion,
      Scheme.IdealSheafData.ker_subschemeι]
    exact Stacks.Divisors.stalk_zeroScheme_eq_span_germ N s U e _ rfl x hxU

open Stacks.Algebraization (tensorPowScheme)
open Stacks.AmpleProjectiveImmersion (projectiveSpaceTwistingSheaf)
open Stacks.AlgebraicGeometry.ProjTwistTensorPow (twistOver)

/-- The properties of a complete intersection of dimension `n` that the induction uses. -/
structure IsGoodIntersection (k : Type u) [Field k] (n : ℕ) (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] :
    Prop where
  isProper : IsProper f
  isAmple : Stacks.Ample.IsAmple X L
  isRegularQuotient (x : X) : IsClosed ({x} : Set X) → IsRegularQuotient (X.presheaf.stalk x) n
  isZero (i : ℕ) (m : ℤ) : 0 < i → i < n →
    IsZero (cohomologyOverField k f (tensorPowScheme X L m) i)

theorem isGoodIntersection_projectiveSpace (k : Type u) [Field k] (r : ℕ) :
    IsGoodIntersection k r (projectiveSpaceOver r (Spec (CommRingCat.of k)))
      (projectiveSpaceOver r (Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k))
      (projectiveSpaceTwistingSheaf r (Spec (CommRingCat.of k))) where
  isProper := inferInstance
  isAmple := Stacks.ProjectiveSpace.isAmple_projectiveSpaceTwistingSheaf r _
  isRegularQuotient x hx := by
    let f := projectiveSpaceOver r (Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k)
    have : SmoothOfRelativeDimension r f := inferInstance
    have : AlgebraicGeometry.Smooth f := SmoothOfRelativeDimension.smooth r f
    have hreg := SGA.SGA1.ExposeII.isRegularLocalRing_stalk_of_smooth_field k f x
    refine IsRegularQuotient.of_isRegularLocalRing ?_
    rw [← topologicalKrullDimAt_eq_ringKrullDim_stalk_of_closed_point f x hx]
    exact topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_over_field r f x
  isZero i m h0 hi := by
    have h1 := open Stacks.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.MiddleVanishing in
      isZero_Hgroup_twistOver_specOf_of_isZero k r m i
        (Stacks.ProjectiveSpace.Cohomology.isZero_twistCohomology k r m i (by omega))
    have e : tensorPowScheme _ (projectiveSpaceTwistingSheaf r (Spec (CommRingCat.of k))) m ≅
        twistOver r (Spec (CommRingCat.of k)) m :=
      Stacks.PowerFamilyBridge.tensorPowerIsoTensorPow _ _ _ m ≪≫
        Stacks.AlgebraicGeometry.ProjTwistTensorPow.tensorPowModuleProjectiveTwistIso r
          (Spec (CommRingCat.of k)) m
    refine (cohomologyOverFieldIso k _ e i).isZero_iff.mpr ?_
    rw [ModuleCat.isZero_iff_subsingleton]
    have := AddCommGrpCat.isZero_iff_subsingleton.mp h1
    exact (cohomologyOverFieldAddEquivHgroup k _ _ i).toEquiv.subsingleton

/-- Cutting by a hypersurface. -/
theorem IsGoodIntersection.cut {k : Type u} [Field k] {n : ℕ} {X : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of k)} {L : X.Modules} [Stacks.Ample.IsInvertibleModule X L]
    (h : IsGoodIntersection k (n + 1) X f L) (d : ℕ) (t : Γ(tensorPowScheme X L d, ⊤))
    (ht : Mono (Stacks.EnriquesSeveriZariski.sectionHom (tensorPowScheme X L d) t)) :
    let ι := (zeroScheme X (tensorPowScheme X L d) t).subschemeι
    IsGoodIntersection k n (zeroScheme X (tensorPowScheme X L d) t).subscheme (ι ≫ f)
      ((Scheme.Modules.pullback ι).obj L) := by
  intro ι
  have := h.isProper
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hinv := Stacks.Algebraization.isInvertibleModule_tensorPowScheme X L
  refine ⟨inferInstance, ?_, fun z hz ↦ ?_, fun i m h0 hi ↦ ?_⟩
  · exact Stacks.AmplePullback.isAmple_modulePullback_of_isAffineHom ι L h.isAmple
  · obtain ⟨a, ha, hker⟩ := exists_ker_stalkMap_zeroScheme_eq_span (tensorPowScheme X L d) t ht z
    have hcl : IsClosed ({ι z} : Set X) := by
      have := ι.isClosedEmbedding.isClosedMap _ hz
      rwa [Set.image_singleton] at this
    exact (h.isRegularQuotient (ι z) hcl).of_ker_eq_span (ι.stalkMap z).hom
      (ι.stalkMap_surjective z) a ha hker
  · let M := tensorPowScheme X L (m - d)
    have e : M ⊗ tensorPowScheme X L d ≅ tensorPowScheme X L m :=
      (Stacks.SheafOfModules.TensorPower.tensorPowerCoherence X.presheaf
        (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L).mulIso (m - d) d ≪≫
      Stacks.SheafOfModules.TensorPower.tensorPowerReindex X.presheaf
        (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L (by ring)
    have hZ := isZero_cohomologyOverField_pullback_zeroScheme k f (tensorPowScheme X L d) t ht M i
      ((cohomologyOverFieldIso k f e i).isZero_iff.mpr (h.isZero i m h0 (by omega)))
      (h.isZero (i + 1) (m - d) (by omega) (by omega))
    refine IsZero.of_iso hZ (cohomologyOverFieldIso k _ ?_ i)
    exact (Stacks.Algebraization.pullbackTensorPowSchemeIso ι L m).symm ≪≫
      (Scheme.Modules.pullback ι).mapIso e.symm

end SGA.SGA2.ExposeXII
