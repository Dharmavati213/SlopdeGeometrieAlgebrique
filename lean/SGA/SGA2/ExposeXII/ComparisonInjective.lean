/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXII.DepthVanishingAll
import StacksFrontier.AlgebraicGeometry.AmpleSectionConnected.NegativeTwist
import StacksFrontier.AlgebraicGeometry.AmpleSectionConnected.SectionPower
import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.CohomologyBridge
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeExactSequenceTwist
import StacksFrontier.AlgebraicGeometry.FormalGeometry.ZeroSchemeOpenNeighbourhood
import SGA.SGA2.ExposeXII.Comparison

/-!
# SGA 2, Exposé XII, 2.2 and 2.3: the comparison map in degree `n`

Let `X` be proper over a field, `L` ample, `t ∈ Γ(X, L)`, `Y = V(t)` with ideal `ℐ`, and let `F` be
coherent with `depth F_x > n` at the closed points of `X`. Suppose `t` is `F`-regular (here: `t`
vanishes at no associated point of `F`).

* `exists_injective_cohomologyOverFieldMap_unit`: XII.2.3, `Hⁱ(X, F) → Hⁱ(X_m, F_m)` is injective
  for `i ≤ n` and `m` large;
* `injective_zeroSchemeComparison`: XII.2.2, `Hⁱ(X, F) → lim_m Hⁱ(X_m, F_m)` is injective for
  `i ≤ n`. (For `i < n` it is bijective, without regularity of `t`:
  `SGA.SGA2.ExposeXII.Comparison`.)

The proof is SGA's: `Hⁱ(X, F(-m)) = 0` for `i ≤ n` and `m` large, by XII.1.4.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory

namespace SGA.SGA2.ExposeXII

open Stacks.Algebraization (sheafDepthAt)
open Stacks.Divisors (twistPow associatedPoints)
open Stacks.SheafOfModules.Invertible (sectionPow' sectionsDegreeOne tensorPowerModule')

attribute [local instance] HasDerivedCategory.standard AlgebraicGeometry.schemeModulesMonoidal

variable {X : Scheme.{u}} (L : X.Modules) [hLinv : Stacks.Ample.IsInvertibleModule X L]

/-- `(F ⊗ L^{⊗ -m}) ⊗ L^{⊗ m} ≅ F`. -/
noncomputable def twistNegTensorIso (F : X.Modules) (m : ℤ) :
    Scheme.Modules.tensorObj (twistPow L F (-m)) (Stacks.Algebraization.tensorPowScheme X L m) ≅
      F :=
  Stacks.SheafOfModules.Invertible.tensorProductAssociator X.presheaf
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) F
      (Stacks.Algebraization.tensorPowScheme X L (-m))
      (Stacks.Algebraization.tensorPowScheme X L m) ≪≫
    Stacks.SheafOfModules.Invertible.tensorProductIso X.presheaf
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) (Iso.refl F)
      ((Stacks.SheafOfModules.TensorPower.tensorPowerCoherence X.presheaf
        (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L).mulIso (-m) m ≪≫
      Stacks.SheafOfModules.TensorPower.tensorPowerReindex X.presheaf
        (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L
        (show -m + m = 0 by ring)) ≪≫
    Stacks.SheafOfModules.Invertible.tensorProductRightUnitor X.presheaf
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) F

/-- Let `N` be invertible, `s` a section of `N` that vanishes at no associated point of `M`, and `i`
the inclusion of its zero scheme. If `Hⁿ(M) = 0`, then `Hⁿ(M ⊗ N) → Hⁿ(i_* i^* (M ⊗ N))` is
injective. -/
theorem injective_cohomologyOverFieldMap_unit_of_isZero (k : Type u) [Field k]
    (f : X ⟶ Spec (.of k)) [IsLocallyNoetherian X] (N : X.Modules)
    [Stacks.Ample.IsInvertibleModule X N] (s : Γ(N, ⊤)) (M : X.Modules)
    [SheafOfModules.IsCoherent M]
    (hs : ∀ x ∈ associatedPoints M, x ∉ (zeroScheme X N s).support) (n : ℕ)
    (hM : IsZero (cohomologyOverField k f M n)) :
    Function.Injective (cohomologyOverFieldMap k f
      ((Scheme.Modules.pullbackPushforwardAdjunction (zeroScheme X N s).subschemeι).unit.app
        (Scheme.Modules.tensorObj M N)) n) := by
  obtain ⟨s', rfl⟩ : ∃ s' : N.sections, s'.eval (op ⊤) = s :=
    ⟨(Stacks.NonvanishingSpelling.sectionsEquiv X N).symm s,
      (Stacks.NonvanishingSpelling.sectionsEquiv X N).apply_symm_apply s⟩
  set g : Stacks.Ample.unitModule X ⟶ N := N.unitHomEquiv.symm s' with hg
  have hg' : g = Stacks.EnriquesSeveriZariski.sectionHom N (s'.eval (op ⊤)) :=
    congrArg N.unitHomEquiv.symm
      ((Stacks.NonvanishingSpelling.sectionsEquiv X N).symm_apply_apply s').symm
  let ru := Stacks.SheafOfModules.Invertible.tensorProductRightUnitor X.presheaf
    (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) M
  let φ : M ⟶ Scheme.Modules.tensorObj M N := ru.inv ≫ Scheme.Modules.tensorLeftMap M g
  have hMN : SheafOfModules.IsCoherent (Scheme.Modules.tensorObj M N) :=
    AlgebraicGeometry.SheafOfModules.isCoherent_tensorSheaf_of_isInvertible X M N
  have : (Scheme.Modules.tensorObj M N).IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent _
  have : M.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent M
  have hmono : Mono φ := by
    refine Stacks.AlgebraicGeometry.AssociatedPointsMono.mono_of_stalk_injective_on_associatedPoints
      φ fun x ↦ ?_
    by_cases hx : x ∈ associatedPoints M
    · refine Or.inl ?_
      have hbij : Function.Bijective (stalkLinearMap _ _ g x) := by
        rw [hg']
        exact Stacks.EnriquesSeveriZariski.bijective_stalkLinearMap_sectionHom _ _
          (Stacks.Algebraization.mem_nonvanishingOpen_of_notMem_support_zeroScheme N _ (hs x hx))
      have h1 := Stacks.EnriquesSeveriZariski.bijective_stalkLinearMap_tensorLeftMap M g x hbij
      have h2 := Stacks.EnriquesSeveriZariski.bijective_stalkLinearMap_of_inverse ru.inv ru.hom
        ru.inv_hom_id ru.hom_inv_id x
      exact (Stacks.EnriquesSeveriZariski.bijective_stalkLinearMap_comp _ _ x h2 h1).injective
    · exact Or.inr hx
  obtain ⟨e, he⟩ := AlgebraicGeometry.exists_cokernelIso_unit_zeroScheme_twist' X N s' M
  obtain ⟨h, hS⟩ := ShortComplex.shortExact_of_cokernelIso φ hmono e he
  obtain ⟨d, -, hex, -, -⟩ := exists_cohomologyOverField_longExactSequence k f hS
  have := ModuleCat.subsingleton_of_isZero hM
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨w, rfl⟩ := (hex n z).mp hz
  rw [Subsingleton.elim w 0, map_zero]

/-- Injectivity of `Hⁿ(F) → Hⁿ(i_* i^* F)` only depends on `F` up to isomorphism. -/
theorem injective_cohomologyOverFieldMap_unit_of_iso (k : Type u) [Field k]
    (f : X ⟶ Spec (.of k)) {Z : Scheme.{u}} (i : Z ⟶ X) {F G : X.Modules} (e : F ≅ G) (n : ℕ)
    (h : Function.Injective (cohomologyOverFieldMap k f
      ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app F) n)) :
    Function.Injective (cohomologyOverFieldMap k f
      ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app G) n) := by
  let R : X.Modules ⥤ X.Modules := Scheme.Modules.pullback i ⋙ Scheme.Modules.pushforward i
  have hnat := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.naturality e.inv
  intro z w hzw
  have hinv : Function.Injective (cohomologyOverFieldMap k f e.inv n) :=
    Stacks.EnriquesSeveriZariski.injective_cohomologyOverFieldMap_of_inverse k f e.inv e.hom
      e.inv_hom_id n
  refine hinv (h ?_)
  have key (z : cohomologyOverField k f G n) :
      cohomologyOverFieldMap k f ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app F) n
        (cohomologyOverFieldMap k f e.inv n z) =
      cohomologyOverFieldMap k f (R.map e.inv) n (cohomologyOverFieldMap k f
        ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app G) n z) := by
    have h1 := congrArg (fun φ : G ⟶ R.obj F ↦ cohomologyOverFieldMap k f φ n) hnat
    have h2 := cohomologyOverFieldMap_comp k f e.inv
      ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app F) n
    have h3 := cohomologyOverFieldMap_comp k f
      ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app G) (R.map e.inv) n
    exact ConcreteCategory.congr_hom (h2.symm.trans (h1.trans h3)) z
  rw [key, key, hzw]

variable (k : Type u) [Field k] (f : X ⟶ Spec (.of k)) [IsProper f]

/-- **XII.2.3 over a field, injectivity for `i ≤ n`**: let `X` be proper over a field `k`, `L`
ample, `t ∈ Γ(X, L)` with ideal `ℐ`, and `F` coherent with `depth F_x > n` at the closed points and
`t` vanishing at no associated point of `F`. Then `Hⁱ(X, F) → Hⁱ(X_m, F_m)` is injective for `i ≤ n`
and `m` large, `X_m = V(ℐᵐ)` (the target is written as the cohomology on `X` of the direct image).

Compared with SGA: `S = Spec k`; `X` is proper (SGA: projective). -/
theorem exists_injective_cohomologyOverFieldMap_unit (hL : Stacks.Ample.IsAmple X L) (t : Γ(L, ⊤))
    (F : X.Modules) [SheafOfModules.IsCoherent F] (n : ℕ)
    (hdepth : ∀ x : X, IsClosed ({x} : Set X) → (n : ℕ∞) < sheafDepthAt F x)
    (ht : ∀ x ∈ associatedPoints F, x ∉ (zeroScheme X L t).support) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ i ≤ n, Function.Injective (cohomologyOverFieldMap k f
      ((Scheme.Modules.pullbackPushforwardAdjunction
        (zeroScheme X L t ^ m).subschemeι).unit.app F) i) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨m₀, h⟩ := exists_isZero_cohomologyOverField_twist_of_lt_sheafDepthAt L k f hL n F hdepth
  refine ⟨max 1 (-m₀).toNat, fun m hm i hi ↦ ?_⟩
  have hm1 : m ≠ 0 := by
    have := (le_max_left _ _).trans hm
    omega
  have hm2 : -((1 * m : ℕ) : ℤ) ≤ m₀ := by
    have := (le_max_right _ _).trans hm
    have := Int.self_le_toNat (-m₀)
    push_cast
    omega
  have hinv : AlgebraicGeometry.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L :=
    Stacks.RelativeVeryAmple.stacksIsInvertible X L
  let N : X.Modules := tensorPowerModule' L ((1 * m : ℕ) : ℤ)
  have : Stacks.Ample.IsInvertibleModule X N :=
    Stacks.Algebraization.isInvertibleModule_tensorPowScheme X L ((1 * m : ℕ) : ℤ)
  let s : Γ(N, ⊤) := (sectionPow' L (sectionsDegreeOne L t) m).eval (op ⊤)
  have hZ : zeroScheme X N s = zeroScheme X L t ^ m := zeroScheme_sectionPow'_degreeOne L t m
  have hsupp : (zeroScheme X N s).support = (zeroScheme X L t).support := by
    rw [hZ, Scheme.IdealSheafData.support_pow _ _ hm1]
  have key := injective_cohomologyOverFieldMap_unit_of_isZero k f N s
    (twistPow L F (-((1 * m : ℕ) : ℤ))) (fun x hx ↦ by
      rw [hsupp]
      exact ht x ((Stacks.Divisors.associatedPoints_twist_eq L F _).subset hx)) i
    (h _ hm2 i hi)
  rw [hZ] at key
  exact injective_cohomologyOverFieldMap_unit_of_iso k f _ (twistNegTensorIso L F _) i key

include f in
/-- **XII.2.2 over a field, `i ≤ n`, injectivity**: let `X` be proper over a field `k`, `L` ample,
`t ∈ Γ(X, L)`, and `F` coherent with `depth F_x > n` at the closed points of `X` and `t` vanishing
at no associated point of `F`. Then `Hⁱ(X, F) → lim_m Hⁱ(X_m, F_m)` is injective for `i ≤ n`.

Compared with SGA: `S = Spec k`; `X` is proper (SGA: projective). SGA's two maps
`Hⁱ(X, F) → Hⁱ(X̂, F̂) → lim Hⁱ(X_m, F_m)` are stated through their composite; since the second one
is an isomorphism in SGA for `i ≤ n`, this is the same assertion. -/
theorem injective_zeroSchemeComparison (hL : Stacks.Ample.IsAmple X L) (t : Γ(L, ⊤))
    (F : X.Modules) [SheafOfModules.IsCoherent F] (n : ℕ)
    (hdepth : ∀ x : X, IsClosed ({x} : Set X) → (n : ℕ∞) < sheafDepthAt F x)
    (ht : ∀ x ∈ associatedPoints F, x ∉ (zeroScheme X L t).support) (i : ℕ) (hi : i ≤ n) :
    haveI : F.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent F
    Function.Injective (Stacks.Algebraization.zeroSchemeComparison X L t F i) := by
  have : F.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent F
  obtain ⟨m, hm⟩ := exists_injective_cohomologyOverFieldMap_unit L k f hL t F n hdepth ht
  have hinj := hm m le_rfl i hi
  intro z w hzw
  have hπ := Stacks.Algebraization.IdealTower.comparison_π
    (Stacks.Algebraization.zeroSchemeTowerIdeal X L t)
    (Stacks.Algebraization.zeroSchemeTowerIdeal_succ_le X L t) F i (op m)
  have key : ((Hfunctor X.ringCatSheaf ⊤ i).map
      ((Scheme.Modules.pullbackPushforwardAdjunction
        (zeroScheme X L t ^ m).subschemeι).unit.app F)) z =
      ((Hfunctor X.ringCatSheaf ⊤ i).map
      ((Scheme.Modules.pullbackPushforwardAdjunction
        (zeroScheme X L t ^ m).subschemeι).unit.app F)) w := by
    refine (ConcreteCategory.bijective_of_isIso (Stacks.Algebraization.IdealTower.cohomologyIso
      (Stacks.Algebraization.zeroSchemeTowerIdeal X L t)
      (Stacks.Algebraization.zeroSchemeTowerIdeal_succ_le X L t) F i (op m)).hom).injective ?_
    have h1 := ConcreteCategory.congr_hom hπ z
    have h2 := ConcreteCategory.congr_hom hπ w
    exact h1.symm.trans ((congrArg _ hzw).trans h2)
  let e := cohomologyOverFieldAddEquivHgroup k f F i
  refine e.symm.injective (hinj ?_)
  refine (cohomologyOverFieldAddEquivHgroup k f _ i).injective ?_
  have hz : cohomologyOverFieldAddEquivHgroup k f F i (e.symm z) = z := e.apply_symm_apply z
  have hw : cohomologyOverFieldAddEquivHgroup k f F i (e.symm w) = w := e.apply_symm_apply w
  refine (cohomologyOverFieldAddEquivHgroup_naturality k f _ i (e.symm z)).trans ?_
  refine Eq.trans ?_ (cohomologyOverFieldAddEquivHgroup_naturality k f _ i (e.symm w)).symm
  exact (congrArg _ hz).trans (key.trans (congrArg _ hw).symm)

end SGA.SGA2.ExposeXII
