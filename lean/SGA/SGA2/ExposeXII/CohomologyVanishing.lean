/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeV.LocalCohomologyDualCompletion
import SGA.SGA2.ExposeXII.SheafExtDuality
import SGA.SGA2.ExposeXII.SheafExtStalk
import SGA.Foundations.Analytic.ModulesExactness
import StacksFrontier.AlgebraicGeometry.QuasiCoherent.ModuleSupportComplement

/-!
# SGA 2, Exposé XII, 1.3: `Hⁱ(X, F(-m)) = 0` for `m` large iff `Hⁱ_x(F_x) = 0` at closed points

Let `F` be coherent on `X = ℙʳ_k`. `exists_isZero_projectiveTwist_iff_localCohomology` is XII.1.3,
(i) ⇔ (iii). The proof is SGA's: both conditions are equivalent to `ℰxt^{r-i}(F, 𝒪) = 0`, the first
by duality on `X` and the second by duality over the regular local rings of `X`.

`isZero_localCohomology_iff_subsingleton_ext` is the local statement used (a corollary of V.2.1).
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry IsLocalRing

namespace SGA.SGA2.ExposeXII

open SGA.SGA2.ExposeVI
open Stacks.Divisors (twistPow)

section Local

variable {A : Type u} [CommRing A] [IsRegularLocalRing A]

/-- A finite module over a noetherian local ring is zero if its completion is. -/
theorem subsingleton_of_adicCompletion {A : Type u} [CommRing A] [IsLocalRing A] (M : Type u)
    [AddCommGroup M] [Module A M] [Module.Finite A M]
    (h : Subsingleton (AdicCompletion (maximalIdeal A) M)) : Subsingleton M := by
  have h₁ : (maximalIdeal A) • (⊤ : Submodule A M) = ⊤ := by
    refine (Submodule.eq_top_iff').mpr fun x ↦ ?_
    have h₂ : AdicCompletion.of (maximalIdeal A) M x = 0 := Subsingleton.elim _ _
    have h₃ := congrArg (fun z ↦ AdicCompletion.eval (maximalIdeal A) M 1 z) h₂
    simp only [map_zero, AdicCompletion.eval_of] at h₃
    have h₄ := (Submodule.Quotient.mk_eq_zero _).mp h₃
    rwa [pow_one] at h₄
  have h₅ : (⊤ : Submodule A M) = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot
    (maximalIdeal A) ⊤ Module.Finite.fg_top h₁.ge (IsLocalRing.maximalIdeal_le_jacobson _)
  exact (Submodule.subsingleton_iff A).mp (subsingleton_of_bot_eq_top h₅.symm)

/-- Over a regular local ring of dimension `r`, for a finite module `M` and `i + n = r`:
`Hⁱ_𝔪(M) = 0` if and only if `Extⁿ(M, A) = 0` (a corollary of V.2.1). -/
theorem isZero_localCohomology_iff_subsingleton_ext (r : ℕ) (hr : ringKrullDim A = r) (i n : ℕ)
    (h : i + n = r) (M : ModuleCat.{u} A) [Module.Finite A M] :
    IsZero ((_root_.localCohomology (maximalIdeal A) i).obj M) ↔
      Subsingleton (Abelian.Ext.{u} M (ModuleCat.of A A) n) := by
  rw [← ExposeIII.isZero_moduleExt_iff_subsingleton_ext]
  constructor
  · intro hz
    have h₁ := ExposeV.regularLocal_localCohomologyDualCompletionIso r hr i n h M
    have h₂ : IsZero ((ExposeIV.moduleHomDual
        ((_root_.localCohomology (maximalIdeal A) r).obj (ModuleCat.of A A))).obj
        (op ((_root_.localCohomology (maximalIdeal A) i).obj M))) :=
      ModuleCat.isZero_iff_subsingleton.mpr ⟨fun a b ↦ hz.eq_of_src a b⟩
    have : Module.Finite A (ExposeV.moduleExtValue M (ModuleCat.of A A) n) := inferInstance
    exact ModuleCat.isZero_iff_subsingleton.mpr (subsingleton_of_adicCompletion _
      (ModuleCat.subsingleton_of_isZero (h₂.of_iso h₁.symm)))
  · intro hz
    exact IsZero.of_iso (ModuleCat.isZero_iff_subsingleton.mpr ⟨fun a b ↦ hz.eq_of_src a b⟩)
      (ExposeV.regularLocal_localCohomologyHomIso r hr i n h M)

end Local

section Global

/-- A module of finite type on a quasi-compact scheme is zero if its stalks at the closed points are
zero. -/
theorem isZero_of_subsingleton_stalk_closedPoint {X : Scheme.{u}} [CompactSpace X] (E : X.Modules)
    [E.IsFiniteType]
    (h : ∀ x : X, IsClosed ({x} : Set X) → Subsingleton (E.presheaf.stalk x)) : IsZero E := by
  refine (AlgebraicGeometry.LocallyRingedSpace.Modules.isZero_iff_stalkFunctor_obj_isZero E).mpr fun x ↦ ?_
  refine ModuleCat.isZero_iff_subsingleton.mpr ?_
  by_contra hx
  have hne : (supportSet E).Nonempty := by
    have hx' : Nontrivial (E.presheaf.stalk x) := not_subsingleton_iff_nontrivial.mp hx
    exact ⟨x, exists_ne (0 : E.presheaf.stalk x)⟩
  obtain ⟨y, hy, hcl⟩ := (isClosed_supportSet E).exists_closed_singleton hne
  obtain ⟨a, ha⟩ := hy
  have := h y hcl
  exact ha (Subsingleton.elim (α := E.presheaf.stalk y) a 0)

variable (k : Type u) [Field k] (r : ℕ)

/-- **XII.1.3**, (ii bis) ⇔ (iii): for `F` coherent on `X = ℙʳ_k` and `i + n = r`,
`ℰxtⁿ(F, 𝒪) = 0` if and only if `Hⁱ_x(F_x) = 0` for every closed point `x`. -/
theorem isZero_schemeExt_unit_iff_localCohomology
    (F : (projectiveSpaceOver r (Spec (CommRingCat.of k))).Modules) [SheafOfModules.IsCoherent F]
    (i n : ℕ) (h : i + n = r) :
    IsZero ((schemeExt F n).obj (SheafOfModules.unit _)) ↔
      ∀ x : projectiveSpaceOver r (Spec (CommRingCat.of k)), IsClosed ({x} : Set _) →
        IsZero ((_root_.localCohomology (maximalIdeal
          ((projectiveSpaceOver r (Spec (CommRingCat.of k))).presheaf.stalk x)) i).obj
          (ModuleCat.of _ (F.presheaf.stalk x))) := by
  let X := projectiveSpaceOver r (Spec (CommRingCat.of k))
  let f := projectiveSpaceToSpec k r
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have hO : SheafOfModules.IsCoherent (SheafOfModules.unit X.ringCatSheaf) :=
    Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_unit
  have hE : SheafOfModules.IsCoherent ((schemeExt F n).obj (SheafOfModules.unit X.ringCatSheaf)) :=
    ExposeVII.schemeExt_isCoherent F _ inferInstance hO n
  have key (x : X) (hx : IsClosed ({x} : Set X)) :
      Subsingleton (((schemeExt F n).obj (SheafOfModules.unit X.ringCatSheaf)).presheaf.stalk x) ↔
        IsZero ((_root_.localCohomology (maximalIdeal (X.presheaf.stalk x)) i).obj
          (ModuleCat.of _ (F.presheaf.stalk x))) := by
    have : SmoothOfRelativeDimension r f := inferInstance
    have : AlgebraicGeometry.Smooth f := SmoothOfRelativeDimension.smooth r f
    have hreg : IsRegularLocalRing (X.presheaf.stalk x) :=
      SGA.SGA1.ExposeII.isRegularLocalRing_stalk_of_smooth_field k f x
    have hdim : ringKrullDim (X.presheaf.stalk x) = r := by
      rw [← topologicalKrullDimAt_eq_ringKrullDim_stalk_of_closed_point f x hx]
      exact topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_over_field r f x
    have : Module.Finite (X.presheaf.stalk x) (F.presheaf.stalk x) :=
      AlgebraicGeometry.Scheme.Modules.finite_stalk_of_isCoherent F x
    rw [subsingleton_stalk_schemeExt_iff F (SheafOfModules.unit X.ringCatSheaf) n x,
      isZero_localCohomology_iff_subsingleton_ext r hdim i n h
        (ModuleCat.of (X.presheaf.stalk x) (F.presheaf.stalk x))]
    exact subsingleton_ext_iff_of_iso (Iso.refl _)
      (Stacks.Ample.unitStalkEquiv X x).toModuleIso n
  constructor
  · intro hz x hx
    refine (key x hx).mp ?_
    exact ModuleCat.subsingleton_of_isZero
      (((AlgebraicGeometry.LocallyRingedSpace.Modules.isZero_iff_stalkFunctor_obj_isZero _).mp hz) x)
  · intro hz
    have := (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent
      ((schemeExt F n).obj (SheafOfModules.unit X.ringCatSheaf))).2
    exact isZero_of_subsingleton_stalk_closedPoint _ fun x hx ↦ (key x hx).mpr (hz x hx)

/-- **XII.1.3**, (i) ⇔ (iii): for `F` coherent on `X = ℙʳ_k` and `i ≤ r`, `Hⁱ(X, F(-m)) = 0` for `m`
large if and only if `Hⁱ_x(F_x) = 0` for every closed point `x`. For `i > r` both conditions hold. -/
theorem exists_isZero_projectiveTwist_iff_localCohomology
    (F : (projectiveSpaceOver r (Spec (CommRingCat.of k))).Modules) [SheafOfModules.IsCoherent F]
    (i : ℕ) (hi : i ≤ r) :
    (∃ m₀ : ℤ, ∀ m ≤ m₀, IsZero (cohomologyOverField k (projectiveSpaceToSpec k r)
      (twistPow (projectiveTwist k r) F m) i)) ↔
      ∀ x : projectiveSpaceOver r (Spec (CommRingCat.of k)), IsClosed ({x} : Set _) →
        IsZero ((_root_.localCohomology (maximalIdeal
          ((projectiveSpaceOver r (Spec (CommRingCat.of k))).presheaf.stalk x)) i).obj
          (ModuleCat.of _ (F.presheaf.stalk x))) :=
  (exists_isZero_projectiveTwist_iff_isZero_schemeExt_unit k r F i (r - i) (by omega)).trans
    (isZero_schemeExt_unit_iff_localCohomology k r F i (r - i) (by omega))

end Global

end SGA.SGA2.ExposeXII
