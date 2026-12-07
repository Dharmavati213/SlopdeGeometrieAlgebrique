/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeX.TorsionSheavesDefinition
import StacksFrontier.AlgebraicGeometry.ContinuousCohomology.ForgetCoefficients
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.ConstantCoefficientVanishing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.IntegralSurjectiveCover
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GaloisCohomology.FiniteFieldCohomologicalDimension

/-!
# SGA 4, Exposé X, 2.1: fields of characteristic `p`

* Let `k` be a field of characteristic `p`. Then `cd_p k ≤ 1` (`etaleCohomologicalDimensionAt_le_one_of_charP`). SGA recalls this after 2.1.
* 2.1, the inequality, for every prime `ℓ`: `cd_ℓ k' ≤ cd_ℓ k + tr.deg(k'/k)` (`etaleCohomologicalDimensionAt_le_add_trdeg_of_prime`). The case
  `ℓ ≠ char k` is in the file `FieldExtensions`. SGA takes `k'/k` of finite type. Here it is any extension.

The proof of `cd_p k ≤ 1` has two steps. In degree two, one uses the cohomology of the Galois group `G`. By a standard reduction, it is enough to know
that every open subgroup of `G` has no cohomology in degree two with values in `ℤ/p`. The Stacks library proves this. Its reduction needs all primes at
once, so here it is done again for one prime. In degree `q > 2`, embed a sheaf `F` into the direct image of its inverse image on the separable closure of
`k`. The direct image has no cohomology in positive degrees. So `H^q` of `F` is `H^(q-1)` of the quotient.
-/

universe u v

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme Stacks.EtaleCohomology Stacks.GroupCohomology Stacks.GaloisCohomology
open IntermediateField

namespace SGA.SGA4.ExposeX

section Cochains

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {p : ℕ}

/-- Suppose that each open subgroup of `G` has no cohomology in degree two with values in `ℤ/p`. Then `G` has no cohomology in degree two with values in a
finite discrete module in which each element is killed by a power of `p`. -/
theorem vanishesTwo_of_finite_of_prime (hp : p.Prime) (hbase : ∀ U : OpenSubgroup G, VanishesTwo U (TrivialMod p)) :
    ∀ (n : ℕ) {A : Type v} [AddCommGroup A] [DistribMulAction G A] [Finite A], HasOpenStabilizers G A →
      (∀ a : A, ∃ k : ℕ, p ^ k • a = 0) → Nat.card A ≤ n → VanishesTwo G A := by
  intro n
  induction n with
  | zero =>
    intro A _ _ _ _ _ hcard
    exact absurd hcard (by simpa using Nat.card_pos.ne')
  | succ n ih =>
    intro A _ _ _ hA htor hcard
    by_cases htriv : ∀ a : A, a = 0
    · intro F _ _
      refine ⟨fun _ ↦ 0, IsLocallyConstant.const 0, ?_⟩
      funext q
      rw [htriv (F q)]
      simp [dOne]
    · obtain ⟨a₁, ha₁⟩ : ∃ a : A, a ≠ 0 := by simpa using htriv
      let N : AddSubgroup A := (nsmulAddMonoidHom p : A →+ A).ker
      have hNmem (a : A) : a ∈ N ↔ p • a = 0 := Iff.rfl
      have hNstable : ∀ (g : G), ∀ a ∈ N, g • a ∈ N := fun g a ha ↦
        (hNmem _).2 (by rw [smul_comm p g a, (hNmem a).1 ha, smul_zero])
      let := subDistribMulAction N hNstable
      let := quotDistribMulAction N hNstable
      have : Finite N := Subtype.finite
      -- an element of order `p`
      obtain ⟨a₀, ha₀, ha₀ne⟩ : ∃ a₀ : A, p • a₀ = 0 ∧ a₀ ≠ 0 := by
        classical
        have h := htor a₁
        have hpos : Nat.find h ≠ 0 := fun h0 ↦ ha₁ (by
          have h' := Nat.find_spec h
          rwa [h0, pow_zero, one_smul] at h')
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos
        refine ⟨p ^ j • a₁, ?_, Nat.find_min h (by omega)⟩
        rw [smul_smul, ← pow_succ', ← Nat.succ_eq_add_one, ← hj]
        exact Nat.find_spec h
      have hN₀ : (⟨a₀, (hNmem a₀).2 ha₀⟩ : N) ≠ 0 := fun hc ↦ ha₀ne (congrArg Subtype.val hc)
      have hNvan : VanishesTwo G N := by
        refine vanishesTwo_of_killed_by_prime hp ⊤ (by rw [Subgroup.coe_top]; exact isOpen_univ) ?_ (fun U _ ↦ hbase U)
          (hasOpenStabilizers_sub N hNstable hA) fun x ↦ Subtype.ext ((hNmem (x : A)).1 x.2)
        rw [Subgroup.index_top]
        exact hp.not_dvd_one
      have hcardN : 1 < Nat.card N := Finite.one_lt_card_iff_nontrivial.mpr (nontrivial_of_ne _ 0 hN₀)
      have hmul : Nat.card N * N.index = Nat.card A := AddSubgroup.card_mul_index N
      have hindexpos : 0 < N.index := Nat.card_pos
      have hcardq : Nat.card (A ⧸ N) ≤ n := by
        have h2 : Nat.card (A ⧸ N) = N.index := rfl
        nlinarith [hmul, hcardN, hindexpos, hcard]
      have hQtor (x : A ⧸ N) : ∃ k : ℕ, p ^ k • x = 0 := by
        induction x using QuotientAddGroup.induction_on with
        | H a => exact (htor a).imp fun k hk ↦ by rw [← QuotientAddGroup.mk_nsmul, hk, QuotientAddGroup.mk_zero]
      have hQvan : VanishesTwo G (A ⧸ N) := ih (A := A ⧸ N) (hasOpenStabilizers_quot N hNstable hA) hQtor hcardq
      exact vanishesTwo_of_shortExact hA (AddSubgroup.subtype N) Subtype.val_injective (subDistribMulAction_smul_coe N hNstable)
        (QuotientAddGroup.mk' N) (QuotientAddGroup.mk'_surjective N) (fun h m ↦ (quotDistribMulAction_smul_mk N hNstable h m).symm)
        (fun z hz ↦ ⟨⟨z, (QuotientAddGroup.eq_zero_iff z).1 hz⟩, rfl⟩) hNvan hQvan

/-- The same for any discrete module in which each element is killed by a power of `p`. -/
theorem vanishesTwo_of_prime (hp : p.Prime) (hbase : ∀ U : OpenSubgroup G, VanishesTwo U (TrivialMod p)) {M : Type v} [AddCommGroup M]
    [DistribMulAction G M] (hM : HasOpenStabilizers G M) (htor : ∀ m : M, ∃ k : ℕ, p ^ k • m = 0) : VanishesTwo G M := by
  intro F hFlc hF
  obtain ⟨N, hNfin, hNstable, hNsub⟩ := exists_finite_stable_addSubgroup hM
    (fun m ↦ (htor m).elim fun k hk ↦ ⟨p ^ k, pow_pos hp.pos k, hk⟩) hFlc.range_finite
  let := subDistribMulAction N hNstable
  have : Finite N := hNfin.to_subtype
  have hmem : ∀ q : G × G, F q ∈ N := fun q ↦ hNsub (Set.mem_range_self q)
  let F' : G × G → N := fun q ↦ ⟨F q, hmem q⟩
  have hF'lc : IsLocallyConstant F' := IsLocallyConstant.desc _ (fun z : N ↦ (z : M)) hFlc Subtype.val_injective
  have hF'coc : groupCohomology.IsCocycle₂ F' := fun g h j ↦ Subtype.ext <| by
    simpa only [AddSubgroup.coe_add, subDistribMulAction_smul_coe N hNstable, F'] using hF g h j
  have hNtor (x : N) : ∃ k : ℕ, p ^ k • x = 0 := (htor x).imp fun k hk ↦ Subtype.ext hk
  obtain ⟨x', hx'lc, hx'⟩ := vanishesTwo_of_finite_of_prime hp hbase (Nat.card N) (hasOpenStabilizers_sub N hNstable hM) hNtor le_rfl F' hF'lc hF'coc
  refine ⟨fun g ↦ (x' g : M), hx'lc.comp (fun z : N ↦ (z : M)), ?_⟩
  funext q
  have h3 : ((dOne x' q : N) : M) = dOne (fun g ↦ (x' g : M)) q := by
    obtain ⟨g₁, g₂⟩ := q
    simp only [dOne_apply, AddSubgroup.coe_add, AddSubgroup.coe_sub, subDistribMulAction_smul_coe N hNstable]
  rw [← h3, congrFun hx' q]

end Cochains

/-- Let `Ω/K` be a Galois extension with `Ω` separably closed of characteristic `p`. Then `Gal(Ω/K)` has no cohomology in degree two with values in a
discrete module in which each element is killed by a power of `p`. -/
theorem isZero_continuousGroupCohomology_two_of_charP {p : ℕ} [Fact p.Prime] (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    [IsSepClosed Ω] [CharP Ω p] (M : ContinuousGModule.{u, max u v} Gal(Ω/K)) (hM : ∀ m : M.obj.obj.V, ∃ k : ℕ, p ^ k • m = 0) :
    IsZero (continuousGroupCohomology.{u, v} Gal(Ω/K) 2 M) := by
  refine isZero_continuousGroupCohomology_two_of_vanishesTwo M ?_
  let := carrierAction M
  refine vanishesTwo_of_prime Fact.out (fun U ↦ ?_) (hasOpenStabilizers_carrier M) hM
  have : FiniteDimensional K (fixedField (U : Subgroup Gal(Ω/K))) := finiteDimensional_fixedField_of_isOpen (U : Subgroup Gal(Ω/K)) U.isOpen'
  exact vanishesTwo_of_continuousMulEquiv (fixedFieldContinuousMulEquiv (U : Subgroup Gal(Ω/K)) U.isOpen').symm (fun _ _ ↦ rfl)
    (vanishesTwo_trivialMod_of_charP p)

section Etale

attribute [local instance] GeometricPoint.residueFieldAlgebra
attribute [local instance] hasExt_smallEtaleSheaf_objectUniverse

variable {p : ℕ} (k : Type u) [Field k]

/-- Degree two: over a field of characteristic `p`, the étale cohomology of a sheaf killed by a power of `p` is zero in degree two. -/
theorem subsingleton_sheafH_two_of_charP [hp : Fact p.Prime] [CharP k p] (F : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{u + 1}) {m : ℕ}
    (hF : p ^ m • 𝟙 F = 0) : Subsingleton (Sheaf.H.{u + 1, u + 1} F 2) := by
  let B := BigEtaleSite.containing (Spec (.of k))
  have hK : B.Contains (Spec (.of k)) := BigEtaleSite.contains_containing _
  let sbar := GeometricPoint.ofAlgebraicClosure k
  refine (subsingleton_smallEtaleSheafH_iff_isZero_continuousGroupCohomology B k hK sbar F 2).2 ?_
  let κ := (Spec (.of k)).residueField (sbar.hom default)
  let ι : k →+* κ := ((Scheme.ΓSpecIso (.of k)).inv ≫ (Spec (.of k)).Γevaluation (sbar.hom default)).hom
  have : CharP κ p := charP_of_injective_ringHom ι.injective p
  have : CharP (GeometricPoint.separableClosure sbar) p :=
    charP_of_injective_ringHom (algebraMap κ (GeometricPoint.separableClosure sbar)).injective p
  refine isZero_continuousGroupCohomology_two_of_charP.{u, u + 1} (p := p) _ _ _ fun x ↦ ⟨m, ?_⟩
  -- the Galois module of `F` is killed by `p ^ m`
  let T₁ := smallEtaleSheafRestriction B k hK
  let T₂ := (etaleContinuousGModuleEquivalence.{u, u + 1} B k hK sbar).functor
  let T₃ := Stacks.ContinuousCohomology.continuousGModuleUnderlying.{u, u + 1} (GeometricPoint.absoluteGaloisGroup sbar)
  have h₁ : PreservesLimits T₁ := T₁.asEquivalence.symm.toAdjunction.rightAdjoint_preservesLimits
  have h₂ : PreservesLimits T₂ := T₂.asEquivalence.symm.toAdjunction.rightAdjoint_preservesLimits
  have a₁ : T₁.Additive := Functor.additive_of_preserves_binary_products T₁
  have a₂ : T₂.Additive := Functor.additive_of_preserves_binary_products T₂
  have h : p ^ m • 𝟙 (T₂.obj (T₁.obj F)) = 0 := nsmul_id_obj_eq_zero T₂ (nsmul_id_obj_eq_zero T₁ hF)
  have a₃ : T₃.Additive := ⟨fun {_ _ _ _} ↦ rfl⟩
  have h' : p ^ m • 𝟙 (T₃.obj (T₂.obj (T₁.obj F))) = 0 := nsmul_id_obj_eq_zero T₃ h
  exact congrArg (fun φ : T₃.obj (T₂.obj (T₁.obj F)) ⟶ T₃.obj (T₂.obj (T₁.obj F)) ↦ φ.hom x) h'

/-- A field `k` of characteristic `p` has `cd_p k ≤ 1`: `H^q(Spec k, F) = 0` for `q ≥ 2` and every sheaf `F` killed by a power of `p`. -/
theorem subsingleton_sheafH_of_charP [hp : Fact p.Prime] [CharP k p] {m : ℕ} (q : ℕ) (hq : 2 ≤ q) :
    ∀ F : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{u + 1}, p ^ m • 𝟙 F = 0 → Subsingleton (Sheaf.H.{u + 1, u + 1} F q) := by
  induction q, hq using Nat.le_induction with
  | base => exact fun F hF ↦ subsingleton_sheafH_two_of_charP k F hF
  | succ q hq ih =>
    intro F hF
    let π : Spec (.of (SeparableClosure k)) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k (SeparableClosure k)))
    have hint : IsIntegralHom π := by
      rw [IsIntegralHom.SpecMap_iff]
      exact algebraMap_isIntegral_iff.mpr inferInstance
    have hsurj : Surjective π := ⟨fun x ↦ ⟨(default : PrimeSpectrum (SeparableClosure k)), Subsingleton.elim (α := PrimeSpectrum k) _ _⟩⟩
    let η := (smallEtaleAdjunctionAb π).unit.app F
    have hη : Mono η := mono_smallEtaleUnitAb_of_surjective π F
    let S : ShortComplex (Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{u + 1}) := ShortComplex.mk η (cokernel.π η) (cokernel.condition η)
    have hS : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel η)) hη inferInstance
    let G := (smallEtalePullbackAb π).obj F
    have hG : p ^ m • 𝟙 G = 0 := nsmul_id_obj_eq_zero (smallEtalePullbackAb π) hF
    have hGvan : Subsingleton (Sheaf.H.{u + 1, u + 1} G (q + 1)) :=
      isTorsionVanishingBound_spec_of_isSepClosed (SeparableClosure k) (pow_pos hp.out.pos m) G
        ((forall_nsmul_eq_zero_iff_nsmul_id_eq_zero G).2 hG) (q + 1) (by exact_mod_cast q.succ_pos)
    have hX₂ : Subsingleton (Sheaf.H.{u + 1, u + 1} S.X₂ (q + 1)) := (sheafHSmallEtalePushforwardAddEquiv π G (q + 1)).symm.toEquiv.subsingleton
    have hX₂' : p ^ m • 𝟙 S.X₂ = 0 := by
      have h := (forall_nsmul_eq_zero_iff_nsmul_id_eq_zero G).2 hG
      exact (forall_nsmul_eq_zero_iff_nsmul_id_eq_zero ((smallEtalePushforwardAb π).obj G)).1 fun T x ↦ h _ x
    have hX₃ : p ^ m • 𝟙 S.X₃ = 0 := by
      have he : Epi S.g := hS.epi_g
      refine (cancel_epi S.g).1 ?_
      rw [Preadditive.comp_nsmul, Category.comp_id, comp_zero]
      have h := congrArg (· ≫ S.g) hX₂'
      simpa only [Preadditive.nsmul_comp, Category.id_comp, zero_comp] using h
    exact Stacks.ArtinSchreier.subsingleton_sheafH_X₁_of_shortExact hS q (q + 1) rfl (ih S.X₃ hX₃) hX₂

/-- A field `k` of characteristic `p` has `cd_p k ≤ 1`. (SGA recalls it after X.2.1.) -/
theorem etaleCohomologicalDimensionAt_le_one_of_charP (hp : p.Prime) [CharP k p] : etaleCohomologicalDimensionAt p (Spec (.of k)) ≤ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  refine (etaleCohomologicalDimensionAt_le_iff 1).2 fun m F hF q hq ↦ ?_
  have hq' : 1 < q := by exact_mod_cast hq
  exact subsingleton_sheafH_of_charP k q hq' F ((forall_nsmul_eq_zero_iff_nsmul_id_eq_zero F).1 hF)

/-- X.2.1, the inequality, for every prime `ℓ`: `cd_ℓ k' ≤ cd_ℓ k + tr.deg(k'/k)`. The extension `k'/k` need not be of finite type. (SGA also says
when the inequality is strict.) -/
theorem etaleCohomologicalDimensionAt_le_add_trdeg_of_prime (k' : Type u) [Field k'] [Algebra k k'] {ℓ : ℕ} (hℓ : ℓ.Prime) :
    etaleCohomologicalDimensionAt ℓ (Spec (.of k')) ≤ etaleCohomologicalDimensionAt ℓ (Spec (.of k)) + Cardinal.toENat (Algebra.trdeg k k') := by
  by_cases h : (ℓ : k) = 0
  · have : CharP k ℓ := (CharP.ringChar_of_prime_eq_zero hℓ h) ▸ ringChar.charP k
    have : CharP k' ℓ := charP_of_injective_algebraMap (algebraMap k k').injective ℓ
    by_cases htr : Algebra.trdeg k k' = 0
    · have : Algebra.IsAlgebraic k k' := trdeg_eq_zero_iff.1 htr
      rw [htr, map_zero, add_zero]
      exact (etaleCohomologicalDimensionAt_le_iff _).2 fun m ↦
        isTorsionVanishingBound_spec_of_isAlgebraic k k' (isTorsionVanishingBound_etaleCohomologicalDimensionAt m)
    · refine (etaleCohomologicalDimensionAt_le_one_of_charP k' hℓ).trans (le_add_left ?_)
      have h₁ : (1 : Cardinal) ≤ Algebra.trdeg k k' := Cardinal.one_le_iff_ne_zero.2 htr
      have h₂ : Cardinal.toENat 1 ≤ Cardinal.toENat (Algebra.trdeg k k') := Cardinal.toENat.monotone' h₁
      rwa [map_one] at h₂
  · exact etaleCohomologicalDimensionAt_le_add_trdeg k k' ℓ h

end Etale

end SGA.SGA4.ExposeX
