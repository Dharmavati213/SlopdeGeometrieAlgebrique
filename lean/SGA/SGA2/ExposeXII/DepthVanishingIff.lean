/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Axiom Math, SlopdeGeometrieAlgebrique contributors
-/
-- Parts of this file are adapted from the Stacks Project in Lean by Axiom Math (Apache-2.0):
-- https://github.com/AxiomMath/Stacks/blob/012108f61d7f92a6ffc35ec3f263b6da5d438125/StacksFrontier/AlgebraicGeometry/EnriquesSeveriZariski/H1Twist.lean
-- They were changed for this repository.
import SGA.Foundations.Cohomology.SectionSupportedAtPoint
import SGA.Foundations.Dimension.DepthTensorDrop
import SGA.SGA2.ExposeXII.DepthVanishingAll
import StacksFrontier.AlgebraicGeometry.Chow.CoherentCycle.CokernelMultiplicity
import StacksFrontier.AlgebraicGeometry.Modules.TensorStalkNaturality

/-!
# SGA 2, Exposé XII, 1.4: `Hⁱ(X, F(-m)) = 0` for `i ≤ n` iff `depth F_x > n` at closed points

Let `X` be proper over a field `k`, `L` an ample invertible `𝒪_X`-module and `F` a coherent
`𝒪_X`-module. `depthVanishingStatement` is XII.1.4, (i) ⇔ (ii), for every `n`: the direction
(ii) ⇒ (i) is in `SGA.SGA2.ExposeXII.DepthVanishingAll`, and (i) ⇒ (ii) is
`lt_sheafDepthAt_of_isZero_cohomologyOverField_twist` below.

SGA deduces XII.1.4 from duality. The proof of (i) ⇒ (ii) here is an induction on `n`. If
`depth F_x = 0` at a closed point `x`, every twist of `F` has a nonzero global section, supported at
`x`. In general, let `s` be a section of a power of `L` that vanishes at `x` and at no associated
point of `F`: the cokernel of `s` has vanishing `Hⁱ` in low degrees for `i ≤ n - 1`, so its depth at
`x`, which is `depth F_x - 1`, is `≥ n`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

namespace SGA.SGA2.ExposeXII

open Stacks.Algebraization (sheafDepthAt)
open Stacks.Divisors (twistPow powSection actionPow associatedPoints powSectionHom)
open Stacks.EnriquesSeveriZariski (cokernelModule)

attribute [local instance] HasDerivedCategory.standard

variable {X : Scheme.{u}} (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]

variable {L} in
/-- If the regular section `s` of `L^{⊗ n}` vanishes at `y`, the cokernel of multiplication by `s`
has depth `depth F_y - 1` at `y`. -/
theorem sheafDepthAt_cokernelModule_add_one [IsLocallyNoetherian X] {F : X.Modules}
    [SheafOfModules.IsCoherent F] {n : ℤ} {s : powSection L n} (hs : IsRegularSection L F n s)
    {y : X} (hy : y ∉ Stacks.Ample.nonvanishingLocus (Stacks.Algebraization.tensorPowScheme X L n)
      (AlgebraicGeometry.restrictTerminalTopEquiv _ s)) :
    sheafDepthAt (cokernelModule L F n s) y + 1 = sheafDepthAt F y := by
  have := Stacks.Algebraization.isInvertibleModule_tensorPowScheme X L n
  set R := X.presheaf.stalk y
  set g : Stacks.Ample.unitModule X ⟶ Stacks.Algebraization.tensorPowScheme X L n :=
    powSectionHom L n s with hg
  have hgs : g = Stacks.EnriquesSeveriZariski.sectionHom _
    (AlgebraicGeometry.restrictTerminalTopEquiv _ s) :=
      Stacks.Divisors.globalSectionHom_eq_sectionHom _ s
  obtain ⟨V, hyV, e, he⟩ := Stacks.InvertibleStalk.exists_germ_isStalkBasis
    (Stacks.Algebraization.tensorPowScheme X L n) y
  let a : R ≃ₗ[R] (Stacks.Ample.unitModule X).presheaf.stalk y :=
    (Stacks.Ample.unitStalkEquiv X y).symm
  let b : R ≃ₗ[R] (Stacks.Algebraization.tensorPowScheme X L n).presheaf.stalk y := he.coord.symm
  set σ := ((Stacks.Algebraization.tensorPowScheme X L n).presheaf.Γgerm y).hom
    (AlgebraicGeometry.restrictTerminalTopEquiv _ s) with hσ
  set r : R := he.coord σ with hr
  have hga : stalkLinearMap _ _ g y (a 1) = b r := by
    rw [hgs]
    refine (Stacks.EnriquesSeveriZariski.stalkLinearMap_sectionHom _ _ y _).trans ?_
    rw [show b r = σ from he.coord.symm_apply_apply σ,
      show Stacks.Ample.unitStalkEquiv X y (a 1) = 1 from LinearEquiv.apply_symm_apply _ _,
      one_smul]
  have hrm : r ∈ maximalIdeal R := by
    have h1 : σ ∈ Stacks.ModuleStalk.maximalSmul (Stacks.Algebraization.tensorPowScheme X L n) y :=
      not_not.mp hy
    have h2 := Submodule.mem_map_of_mem (f := he.coord.toLinearMap) h1
    rw [Stacks.ModuleStalk.maximalSmul, Submodule.map_smul''] at h2
    have h3 := Submodule.smul_mono (le_refl (maximalIdeal R)) (le_top : Submodule.map
      he.coord.toLinearMap ⊤ ≤ ⊤) h2
    rwa [Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id] at h3
  have hfin : Module.Finite R (F.presheaf.stalk y) :=
    AlgebraicGeometry.Scheme.Modules.finite_stalk_of_isCoherent F y
  -- `r` is regular on the stalk of the twist, hence on `F_y`
  have hreg : IsSMulRegular (F.presheaf.stalk y) r := by
    have hm := Stacks.Divisors.mono_actionPow_of_nonvanishing L F n 0 s hs
    have hact : Function.Injective (stalkLinearMap _ _ (actionPow L F n 0 s) y) :=
      (AlgebraicGeometry.SheafOfModules.mono_iff_injective_stalkMap (O := X.ringCatSheaf) _).mp
        hm y
    have hinj : Function.Injective
        (stalkLinearMap _ _ (Scheme.Modules.tensorRightMap g (twistPow L F 0)) y) := by
      let lu := Stacks.SheafOfModules.Invertible.tensorProductLeftUnitor X.presheaf
        (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) (twistPow L F 0)
      have key (w : (twistPow L F 0).presheaf.stalk y) :
          stalkLinearMap _ _ (actionPow L F n 0 s) y w =
            stalkLinearMap _ _ (Stacks.Divisors.actionTail L F n 0).hom y
              (stalkLinearMap _ _ (Scheme.Modules.tensorRightMap g (twistPow L F 0)) y
                (stalkLinearMap _ _ lu.inv y w)) :=
        (Scheme.Modules.stalkLinearMap_comp lu.inv
          (Scheme.Modules.tensorRightMap g (twistPow L F 0) ≫
            (Stacks.Divisors.actionTail L F n 0).hom) y w).trans
          (Scheme.Modules.stalkLinearMap_comp (Scheme.Modules.tensorRightMap g (twistPow L F 0))
            (Stacks.Divisors.actionTail L F n 0).hom y _)
      intro u v huv
      obtain ⟨u, rfl⟩ := (Stacks.EnriquesSeveriZariski.bijective_stalkLinearMap_of_inverse
        lu.inv lu.hom lu.inv_hom_id lu.hom_inv_id y).surjective u
      obtain ⟨v, rfl⟩ := (Stacks.EnriquesSeveriZariski.bijective_stalkLinearMap_of_inverse
        lu.inv lu.hom lu.inv_hom_id lu.hom_inv_id y).surjective v
      exact congrArg _ (hact ((key u).trans ((congrArg _ huv).trans (key v).symm)))
    have hinj' : Function.Injective (LinearMap.rTensor ((twistPow L F 0).presheaf.stalk y)
        (stalkLinearMap _ _ g y)) := by
      intro u v huv
      obtain ⟨u, rfl⟩ := (tensorStalkEquiv _ _ y).surjective u
      obtain ⟨v, rfl⟩ := (tensorStalkEquiv _ _ y).surjective v
      rw [← tensorStalkEquiv_tensorRightMap, ← tensorStalkEquiv_tensorRightMap] at huv
      exact congrArg _ (hinj ((tensorStalkEquiv _ _ y).injective huv))
    have h0 := Module.isSMulRegular_of_injective_rTensor a b _ r hga hinj'
    have := Stacks.Algebraization.isInvertibleModule_tensorPowScheme X L 0
    have : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property
      (Stacks.Algebraization.tensorPowScheme X L 0) := this.toAlgebraicGeometry
    let e := Stacks.Divisors.tensorInvertibleStalkEquiv F
      (Stacks.Algebraization.tensorPowScheme X L 0) y
    exact (e.isSMulRegular_congr r).mp h0
  have key := Module.depth_tensorProduct_cokernel_add_one (T := F.presheaf.stalk y)
    (maximalIdeal R) a b (stalkLinearMap _ _ g y) (stalkLinearMap _ _ (cokernel.π g) y)
    (Scheme.Modules.surjective_stalkLinearMap_cokernelπ g y)
    (LinearMap.exact_iff.mpr (Scheme.Modules.range_stalkLinearMap_eq_ker_cokernelπ g y).symm)
    r hga hrm hreg
  refine Eq.trans ?_ key
  exact congrArg (· + 1) (Module.depth_eq_depth_of_linearEquiv _ (tensorStalkEquiv _ F y))

/-- If `Hⁿ(S.X₂)` and `Hⁿ⁺¹(S.X₁)` vanish, so does `Hⁿ(S.X₃)`. -/
theorem isZero_cohomologyOverField_X₃ (k : Type u) [Field k] (f : X ⟶ Spec (.of k))
    {S : ShortComplex X.Modules} (hS : S.ShortExact) (n : ℕ)
    (h2 : IsZero (cohomologyOverField k f S.X₂ n))
    (h1 : IsZero (cohomologyOverField k f S.X₁ (n + 1))) :
    IsZero (cohomologyOverField k f S.X₃ n) := by
  obtain ⟨d, -, -, hex, -⟩ := exists_cohomologyOverField_longExactSequence k f hS
  have := ModuleCat.subsingleton_of_isZero h2
  have := ModuleCat.subsingleton_of_isZero h1
  rw [ModuleCat.isZero_iff_subsingleton]
  refine subsingleton_of_forall_eq 0 fun z ↦ ?_
  obtain ⟨w, rfl⟩ := (hex n z).mp (Subsingleton.elim _ _)
  rw [Subsingleton.elim w 0, map_zero]

/-- There is a section of a positive power of an ample `L` which is regular for `F` and vanishes at
a given closed point that is not associated to `F`. -/
theorem exists_isRegularSection_notMem [IsLocallyNoetherian X] [CompactSpace X]
    (hL : Stacks.Ample.IsAmple X L) (F : X.Modules) [SheafOfModules.IsCoherent F] {x : X}
    (hx : IsClosed ({x} : Set X)) (hxF : x ∉ associatedPoints F) :
    ∃ e : ℕ, 1 ≤ e ∧ ∃ s : powSection L (e : ℤ), IsRegularSection L F e s ∧
      x ∉ Stacks.Ample.nonvanishingLocus (Stacks.Algebraization.tensorPowScheme X L (e : ℤ))
        (AlgebraicGeometry.restrictTerminalTopEquiv _ s) := by
  obtain ⟨e, he, σ, -, hsub, hle⟩ :=
    Stacks.AmpleFiniteAffineNonvanishing.exists_affine_nonvanishingOpen_containing_finite L hL
      (AlgebraicGeometry.associatedPoints_finite F) ⟨{x}ᶜ, hx.isOpen_compl⟩
      fun y hy hyx ↦ hxF (hyx ▸ hy)
  have : AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L :=
    Stacks.RelativeVeryAmple.stacksIsInvertible X L
  let bridge : Stacks.Algebraization.tensorPowScheme X L (e : ℤ) ≅
      Stacks.Ample.tensorPowModule X L (e : ℤ) :=
    Stacks.PowerFamilyBridge.tensorPowerIsoTensorPow X.presheaf
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L (e : ℤ)
  have hback : bridge.hom.app ⊤
      (AlgebraicGeometry.restrictTerminalTopEquiv
        (Stacks.Algebraization.tensorPowScheme X L (e : ℤ))
        ((AlgebraicGeometry.restrictTerminalTopEquiv _).symm (bridge.inv.app ⊤ σ))) = σ := by
    rw [AddEquiv.apply_symm_apply]
    exact congrArg (fun φ : Stacks.Ample.tensorPowModule X L (e : ℤ) ⟶
      Stacks.Ample.tensorPowModule X L (e : ℤ) ↦ Scheme.Modules.Hom.app φ ⊤ σ) bridge.inv_hom_id
  have hloc := Stacks.Ample.nonvanishingLocus_congr bridge
    (AlgebraicGeometry.restrictTerminalTopEquiv (Stacks.Algebraization.tensorPowScheme X L (e : ℤ))
      ((AlgebraicGeometry.restrictTerminalTopEquiv _).symm (bridge.inv.app ⊤ σ)))
  rw [hback] at hloc
  refine ⟨e, he, (AlgebraicGeometry.restrictTerminalTopEquiv _).symm (bridge.inv.app ⊤ σ),
    fun y hy ↦ ?_, fun h ↦ ?_⟩
  · rw [← hloc]
    exact hsub hy
  · rw [← hloc] at h
    exact hle h rfl

variable (k : Type u) [Field k] (f : X ⟶ Spec (.of k)) [IsProper f]

/-- XII.1.4, (i) ⇒ (ii), for every `n`: let `X` be proper over a field `k`, `L` an ample invertible
`𝒪_X`-module and `F` a coherent `𝒪_X`-module with `Hⁱ(X, F ⊗ L^{⊗ m}) = 0` for `i ≤ n` and `m` small
enough. Then `depth F_x > n` at every closed point `x`.

Compared with SGA: `X` is proper with an ample `L` (SGA: `ℙʳ_k`, or projective with `𝒪_X(1)`). -/
theorem lt_sheafDepthAt_of_isZero_cohomologyOverField_twist (hL : Stacks.Ample.IsAmple X L) (n : ℕ)
    (F : X.Modules) [SheafOfModules.IsCoherent F]
    (h : ∃ m₀ : ℤ, ∀ m ≤ m₀, ∀ i ≤ n, IsZero (cohomologyOverField k f (twistPow L F m) i))
    (x : X) (hx : IsClosed ({x} : Set X)) : (n : ℕ∞) < sheafDepthAt F x := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := hL.compactSpace
  induction n generalizing F with
  | zero =>
    obtain ⟨m₀, h⟩ := h
    by_contra hcon
    have h1 : ¬ (1 : ℕ∞) ≤ sheafDepthAt (twistPow L F m₀) x := fun h1 ↦ hcon <| by
      rw [show sheafDepthAt (twistPow L F m₀) x = sheafDepthAt F x from
        Stacks.Divisors.depth_stalk_twistPow_eq L F m₀ x] at h1
      exact lt_of_lt_of_le (by simp) h1
    have : Module.Finite (X.presheaf.stalk x) ((twistPow L F m₀).presheaf.stalk x) :=
      AlgebraicGeometry.Scheme.Modules.finite_stalk_of_isCoherent (twistPow L F m₀) x
    obtain ⟨y, hy0, hy⟩ := exists_smul_eq_zero_of_not_one_le_depth h1
    obtain ⟨s, rfl⟩ := Scheme.Modules.exists_Γgerm_eq_of_smul_eq_zero _ hx y hy
    have hz := (h m₀ le_rfl 0 le_rfl).of_iso
      (cohomologyOverFieldZeroIso k f (twistPow L F m₀)).symm
    have : Subsingleton (globalSectionsOverField k f (twistPow L F m₀)) :=
      ModuleCat.subsingleton_of_isZero hz
    have hs : s = 0 :=
      Subsingleton.elim (α := globalSectionsOverField k f (twistPow L F m₀)) s 0
    exact hy0 (by rw [hs, map_zero])
  | succ n ih =>
    obtain ⟨m₀, h⟩ := h
    have h0 := ih F ⟨m₀, fun m hm i hi ↦ h m hm i (hi.trans n.le_succ)⟩
    obtain ⟨e, he, s, hs, hxs⟩ := exists_isRegularSection_notMem L hL F hx
      (Stacks.Divisors.notMem_associatedPoints_of_one_le_depth F x
        (le_trans (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
          (Order.add_one_le_of_lt h0)))
    have := Stacks.EnriquesSeveriZariski.isCoherent_cokernelModule L F (e : ℤ) s
    have hG := ih (cokernelModule L F e s) ⟨m₀ - e, fun m hm i hi ↦ by
      have := Stacks.Divisors.mono_actionPow_of_nonvanishing L F e m s hs
      exact (isZero_cohomologyOverField_X₃ k f
        (Stacks.Divisors.shortExact_actionOf_of_mono L F e m s) i
        (h (e + m) (by omega) i (hi.trans n.le_succ))
        (h m (by omega) (i + 1) (by omega))).of_iso
          (cohomologyOverFieldIso k f (Stacks.Divisors.cokernelActionPowIso L F e m s) i).symm⟩
    rw [← sheafDepthAt_cokernelModule_add_one hs hxs]
    have h1 := Order.add_one_le_of_lt hG
    refine lt_of_lt_of_le ?_ (add_le_add_left h1 1)
    exact_mod_cast Nat.lt_succ_self _

/-- **XII.1.4**, (i) ⇔ (ii), for every `n` (see `DepthVanishingStatement` for the comparison with
SGA). -/
theorem depthVanishingStatement : DepthVanishingStatement.{u} :=
  fun k _ _ f _ L _ hL F _ n ↦
    ⟨fun h ↦ lt_sheafDepthAt_of_isZero_cohomologyOverField_twist L k f hL n F h,
      exists_isZero_cohomologyOverField_twist_of_lt_sheafDepthAt L k f hL n F⟩

end SGA.SGA2.ExposeXII
