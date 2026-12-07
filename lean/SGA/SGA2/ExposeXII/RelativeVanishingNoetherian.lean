/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXII.BaseRestriction
import StacksFrontier.AlgebraicGeometry.AmpleTwistAcyclicity.Basic

/-!
# SGA 2, Exposé XII, 1.5 over any noetherian base

Let `f : X → S` be proper, `S` noetherian, `L` ample on `X` relative to `S`, and `F` coherent on `X` and flat over `S`. If
the depth of `F_s` is greater than `n` at the closed points of every fibre, then `Rⁱf_*(F(-m)) = 0` for `i ≤ n` and `m`
large (`exists_isZero_rightDerived_pushforward_twistPow_of_relativeDepth`).

Over an affine base this is `exists_isZero_Hgroup_twistPow_of_relativeDepth`. The general case follows, because `S` is
covered by finitely many affine open sets.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
open Stacks.Divisors (twistPow)
open Stacks.Algebraization (tensorPowScheme)

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeXII

/-- `(F ⊗ L^m)|_U ≅ F|_U ⊗ (L|_U)^m`. -/
def restrictTwistPowIso {X : Scheme.{u}} (U : X.Opens) (F L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (m : ℤ) :
    haveI := Stacks.InvertiblePullback.isInvertibleModule_pullback U.ι L
    (Scheme.Modules.restrictFunctor U.ι).obj (twistPow L F m) ≅
      twistPow ((Scheme.Modules.pullback U.ι).obj L) ((Scheme.Modules.restrictFunctor U.ι).obj F) m :=
  haveI := Stacks.InvertiblePullback.isInvertibleModule_pullback U.ι L
  (Scheme.Modules.restrictFunctorIsoPullback U.ι).app (twistPow L F m) ≪≫
    Stacks.RelativeVeryAmple.pullbackTensorModulesIso U.ι F (tensorPowScheme X L m) ≪≫
    Stacks.RelativeVeryAmple.tensorModulesMapIso U.toScheme
      (((Scheme.Modules.restrictFunctorIsoPullback U.ι).app F).symm)
      (Stacks.Algebraization.pullbackTensorPowSchemeIso U.ι L m)

/-- Over an affine base, `Rⁱg_*M` is zero if `Hⁱ(T, M)` is. -/
theorem isZero_rightDerivedPlus_pushforward_of_isZero_Hgroup {T W : Scheme.{u}} (g : T ⟶ W) [IsAffine W]
    [IsProper g] (M : T.Modules) [hM : M.IsQuasicoherent] (p : ℕ) (h : IsZero (Hgroup T.ringCatSheaf ⊤ p M)) :
    IsZero (((Scheme.Modules.pushforward g).rightDerivedPlus (p : ℤ)).obj M) := by
  have hmod : IsZero (((Stacks.Cohomology.sectionsFunctor T ⊤).rightDerived p).obj M) :=
    (Stacks.Cohomology.ModuleComparison.isZero_rightDerived_evaluation_iff_isZero_hgroup T.ringCatSheaf ⊤ p M).mpr h
  have hplus : IsZero (((Stacks.Cohomology.sectionsFunctor T ⊤).rightDerivedPlus (p : ℤ)).obj M) :=
    (Stacks.DerivedIndexing.isZero_rightDerived_obj_iff (Stacks.Cohomology.sectionsFunctor T ⊤) p M).mp hmod
  have hres : IsZero ((ModuleCat.restrictScalars (CommRingCat.Hom.hom (Scheme.Hom.appTop g))).obj
      (((Stacks.Cohomology.sectionsFunctor T ⊤).rightDerivedPlus (p : ℤ)).obj M)) :=
    Functor.map_isZero _ hplus
  have hiso := (Stacks.Cohomology.AffineBase.cohomologyIsoSectionsRightDerivedPushforward g (p : ℤ)).app
    (⟨M, hM⟩ : (SheafOfModules.isQuasicoherent T.ringCatSheaf).FullSubcategory)
  have hsec : IsZero ((Stacks.Cohomology.sectionsFunctor W ⊤).obj
      (((Scheme.Modules.pushforward g).rightDerivedPlus (p : ℤ)).obj M)) := hres.of_iso hiso.symm
  have : (((Scheme.Modules.pushforward g).rightDerivedPlus (p : ℤ)).obj M).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.Tag01XJQcohInduction.higherDirectImage_isQuasicoherent g M (p : ℤ)
  exact Stacks.AlgebraicGeometry.TopDegreeBaseChange.isZero_of_isZero_sections_of_isAffine _ hsec

/-- **XII.1.5** (and **1.6**): let `f : X → S` be proper, `S` noetherian, `L` ample on `X` relative to `S`, and `F` coherent
on `X` and flat over `S`. If, on every fibre, `F_s` has depth `> n` at the closed points, then `Rⁱf_*(F(m)) = 0` for
`i ≤ n` and all `m` below some bound.

Compared with SGA: the condition is on the depth, in all degrees `≤ n`, and on all fibres (SGA takes the condition
`Hⁱ_x(F_{s,x}) = 0` in one degree `i`, on one fibre, and shows that it holds near this fibre); `f` is proper with a
relatively ample module (in SGA: projective); the graded module `⨁ Rⁱf_*(F(m))` is not treated. -/
theorem exists_isZero_rightDerived_pushforward_twistPow_of_relativeDepth {X S : Scheme.{u}} (f : X ⟶ S)
    [IsNoetherian S] [IsProper f] (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    (hL : Stacks.RelativeAmple.IsRelativelyAmple f L) (F : X.Modules) [SheafOfModules.IsCoherent F]
    (hflat : IsFlatOver f.toLRSHom.toShHom F) (n : ℕ) (hdepth : HasRelativeDepthGT f F n) :
    ∃ m₀ : ℤ, ∀ m ≤ m₀, ∀ i ≤ n, IsZero (((Scheme.Modules.pushforward f).rightDerived i).obj (twistPow L F m)) := by
  classical
  have hFq : F.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent F
  obtain ⟨r, B, hBaff, hBcover⟩ := Stacks.AlgebraicGeometry.Tag01XJUniformVanishing.exists_fin_affineOpen_cover S
  have key : ∀ j : Fin r, ∃ m₀ : ℤ, ∀ m ≤ m₀, ∀ i ≤ n,
      IsZero (((Scheme.Modules.pushforward (f ∣_ B j)).rightDerivedPlus (i : ℤ)).obj
        ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ B j).ι).obj (twistPow L F m))) := by
    intro j
    have hWaff : IsAffine (B j).toScheme := hBaff j
    have hinv := Stacks.InvertiblePullback.isInvertibleModule_pullback (f ⁻¹ᵁ B j).ι L
    let F' : (f ⁻¹ᵁ B j).toScheme.Modules := (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ B j).ι).obj F
    have hF' : SheafOfModules.IsCoherent F' := Modules.isCoherent_restrict F (f ⁻¹ᵁ B j)
    have hF'q : F'.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent F'
    have hd : f ∣_ B j ≫ (B j).ι = (f ⁻¹ᵁ B j).ι ≫ f := morphismRestrict_ι f (B j)
    obtain ⟨m₀, hm₀⟩ := exists_isZero_Hgroup_twistPow_of_relativeDepth (f ∣_ B j)
      ((Scheme.Modules.pullback (f ⁻¹ᵁ B j).ι).obj L) (hL.2 (B j) (hBaff j)) F'
      (isFlatOver_restrict_base (f ⁻¹ᵁ B j).ι (B j).ι (f ∣_ B j) f hd hflat) n
      (hdepth.restrict_base (f ⁻¹ᵁ B j).ι (B j).ι (f ∣_ B j) f hd fun x hx ↦ by
        rw [Scheme.Opens.range_ι] at hx ⊢
        exact hx)
    refine ⟨m₀, fun m hm i hi ↦ ?_⟩
    have hq : (twistPow ((Scheme.Modules.pullback (f ⁻¹ᵁ B j).ι).obj L) F' m).IsQuasicoherent :=
      Stacks.Divisors.isQuasicoherent_twistPow _ F' m
    exact (isZero_rightDerivedPlus_pushforward_of_isZero_Hgroup (f ∣_ B j) _ i (hm₀ m hm i hi)).of_iso
      (((Scheme.Modules.pushforward (f ∣_ B j)).rightDerivedPlus (i : ℤ)).mapIso
        (restrictTwistPowIso (f ⁻¹ᵁ B j) F L m))
  choose m₀ hm₀ using key
  refine ⟨-(Finset.univ.sup fun j : Fin r ↦ (-m₀ j).toNat : ℕ), fun m hm i hi ↦ ?_⟩
  refine (Stacks.DerivedIndexing.isZero_rightDerived_obj_iff (Scheme.Modules.pushforward f) i _).mpr ?_
  refine Stacks.AlgebraicGeometry.TopDegreeBaseChange.isZero_of_isZero_restrict_cover B hBcover _ fun j ↦ ?_
  have hj : (-m₀ j).toNat ≤ Finset.univ.sup fun j : Fin r ↦ (-m₀ j).toNat :=
    Finset.le_sup (f := fun j : Fin r ↦ (-m₀ j).toNat) (Finset.mem_univ j)
  have hle : m ≤ m₀ j := by
    have h1 := Int.self_le_toNat (-m₀ j)
    omega
  exact IsZero.of_iso (hm₀ j m hle i hi)
    (ProjectiveCoherentImage.higherDirectImageRestrictObjIso f (B j) (twistPow L F m) i).symm

end SGA.SGA2.ExposeXII
