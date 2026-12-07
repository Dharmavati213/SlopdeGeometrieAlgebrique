/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVIII.ExtVanishing
import SGA.Foundations.Cohomology.DerivedHomDevissage
import SGA.Foundations.Cohomology.TorsionFactorization
import StacksFrontier.RingTheory.LocalCohomology.AffineLocalizationTriangle

/-!
# SGA 2, Exposé VIII: finiteness of `Ext^p_Y(N, A)`

Let `A` be a regular ring, `I` an ideal, `Y = V(I)` and `N` a finite `A`-module. Write
`W = RΓ_Y(A)` in `D(A)`, so that `Hom(N[0], W[p]) = Ext^p_Y(N, A)`. This file proves that this
`A`-module is finite if no point of `Y ∩ closure(Supp N ∖ Y)` has height `p`
(`finite_hom_localCohomology_of_forall_height_ne`; compare SGA 2 VII.2.3).

Proof. Let `N' ⊆ N` be the submodule of elements killed by a power of `I` and `N'' = N/N'`. Since
`N'` is `I`-power torsion, `Hom(N'[0], W[p]) = Ext^p(N', A)`, which is finite. Every map
`N''[0] ⟶ W[p]` factors through `T = N''/IⁿN''` for some `n`, and
`Hom(T[0], W[p]) = Ext^p(T, A) = 0`, because the support of `T` is contained in
`Y ∩ closure(Supp N ∖ Y)`.
-/

universe u

open CategoryTheory Limits Pretriangulated
open SGA.SGA2.ExposeV SGA.SGA2.ExposeIV

attribute [local instance 10000] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeVIII

open DerivedCategory

variable {A : Type u} [CommRing A]

/-- `Hom(N[0], M[p])` is the module `Ext^p(N, M)`. -/
noncomputable def moduleExtLinearEquivHom (N M : ModuleCat.{u} A) (p : ℕ) :
    moduleExtValue N M p ≃ₗ[A] ((singleFunctor (ModuleCat.{u} A) 0).obj N ⟶
      ((singleFunctor (ModuleCat.{u} A) 0).obj M)⟦(p : ℤ)⟧) :=
  (moduleExtLinearEquivAbelianExt N M p).trans (Abelian.Ext.homLinearEquiv (R := A))

/-- `Hom(N[0], M[p]) = 0` for `p < 0`. -/
theorem subsingleton_hom_single_shift_of_neg (N M : ModuleCat.{u} A) (p : ℤ) (hp : p < 0) :
    Subsingleton ((singleFunctor (ModuleCat.{u} A) 0).obj N ⟶
      ((singleFunctor (ModuleCat.{u} A) 0).obj M)⟦p⟧) := by
  refine ⟨fun x y => ?_⟩
  have h : ∀ z : (singleFunctor (ModuleCat.{u} A) 0).obj N ⟶
      ((singleFunctor (ModuleCat.{u} A) 0).obj M)⟦p⟧, z = 0 := fun z => by
    have hGE : (((singleFunctor (ModuleCat.{u} A) 0).obj M)⟦p⟧).IsGE 1 := by
      have h1 : (((singleFunctor (ModuleCat.{u} A) 0).obj M)⟦p⟧).IsGE (-p) :=
        TStructure.t.isGE_shift ((singleFunctor (ModuleCat.{u} A) 0).obj M) 0 p (-p) (by omega)
      exact TStructure.t.isGE_of_ge _ 1 (-p) (by omega)
    exact TStructure.t.zero z 0 1 (by omega)
  rw [h x, h y]

/-- A finite `I`-power torsion module is killed by a power of `I`. -/
theorem exists_pow_smul_eq_zero (I : Ideal A) (M : Type u) [AddCommGroup M] [Module A M]
    [Module.Finite A M] (hM : IsIPowerTorsion A M I) :
    ∃ n : ℕ, ∀ a ∈ I ^ n, ∀ m : M, a • m = 0 := by
  obtain ⟨t, ht⟩ := (inferInstance : Module.Finite A M).fg_top
  choose k hk using hM
  refine ⟨t.sup k, fun a ha m => ?_⟩
  have hm : m ∈ Submodule.span A (t : Set M) := ht ▸ Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem m hmt => exact (hk m).2 a (Ideal.pow_le_pow_right (Finset.le_sup hmt) ha)
  | zero => rw [smul_zero]
  | add m m' _ _ h h' => rw [smul_add, h, h', add_zero]
  | smul r m _ h => rw [smul_comm, h, smul_zero]

section LocalCohomology

variable [IsNoetherianRing A] (I : Ideal A)

/-- `RΓ_{V(I)}(A)`, as an object of `D(A)`. -/
noncomputable abbrev supportedRing : DerivedCategory (ModuleCat.{u} A) :=
  (Dualizing.derivedPowerTorsionProperty A I (IsNoetherian.noetherian I)).ι.obj
    ((Dualizing.localCohomologyFunctor A I (IsNoetherian.noetherian I)).obj
      ((singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)))

theorem supportedRing_isGE : (supportedRing I).IsGE 0 := by
  rw [isGE_iff]
  intro i hi
  exact Stacks.LocalCohomology.isZero_localCohomologyModule_of_neg A I
    (IsNoetherian.noetherian I) (ModuleCat.of A A) i hi

theorem supportedRing_isIPowerTorsion (i : ℤ) : IsIPowerTorsion A
    ((homologyFunctor (ModuleCat.{u} A) i).obj (supportedRing I)) I :=
  ((Dualizing.localCohomologyFunctor A I (IsNoetherian.noetherian I)).obj
      ((singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A))).property i

/-- The canonical map `RΓ_Y(A) ⟶ A`. -/
noncomputable def supportedCounit : supportedRing I ⟶
    (singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A) :=
  (Dualizing.localCohomologyAdjunction A I (IsNoetherian.noetherian I)).counit.app _

/-- Composition with `RΓ_Y(A) ⟶ A` is bijective on maps from a torsion object. -/
theorem bijective_comp_counit_of_torsion (S : DerivedCategory (ModuleCat.{u} A))
    (hS : Dualizing.derivedPowerTorsionProperty A I (IsNoetherian.noetherian I) S) :
    Function.Bijective (fun x : S ⟶ supportedRing I => x ≫ supportedCounit I) := by
  let P := Dualizing.derivedPowerTorsionProperty A I (IsNoetherian.noetherian I)
  let adj := Dualizing.localCohomologyAdjunction A I (IsNoetherian.noetherian I)
  let S' : P.FullSubcategory := ⟨S, hS⟩
  let e := ((P.fullyFaithfulι.homEquiv (X := S')
    (Y := (Dualizing.localCohomologyFunctor A I (IsNoetherian.noetherian I)).obj
      ((singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)))).symm.trans
      (adj.homEquiv S' ((singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A))).symm)
  have he : (fun x : S ⟶ supportedRing I => x ≫ supportedCounit I) = e := by
    funext x
    have h1 := adj.homEquiv_counit (X := S')
      (Y := (singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A))
      (g := (P.fullyFaithfulι.homEquiv (X := S')
        (Y := (Dualizing.localCohomologyFunctor A I (IsNoetherian.noetherian I)).obj
          ((singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)))).symm x)
    refine Eq.trans ?_ h1.symm
    rfl
  rw [he]
  exact e.bijective

/-- For `T` an `I`-power torsion module, `Hom(T[0], RΓ_Y(A)[p]) = Hom(T[0], A[p])`. -/
theorem bijective_comp_counit (T : ModuleCat.{u} A) (hT : IsIPowerTorsion A T I) (p : ℤ) :
    Function.Bijective (fun x : (singleFunctor (ModuleCat.{u} A) 0).obj T ⟶
        (supportedRing I)⟦p⟧ => x ≫ (supportedCounit I)⟦p⟧') := by
  let ε := supportedCounit I
  let F := shiftFunctor (DerivedCategory (ModuleCat.{u} A)) p
  let S := (singleFunctor (ModuleCat.{u} A) p).obj T
  let i : S⟦p⟧ ≅ (singleFunctor (ModuleCat.{u} A) 0).obj T :=
    ((singleFunctors (ModuleCat.{u} A)).shiftIso p 0 p (by omega)).app T
  have hS : Dualizing.derivedPowerTorsionProperty A I (IsNoetherian.noetherian I) S := by
    intro n
    by_cases hn : n = p
    · subst hn
      exact isIPowerTorsion_of_iso
        ((singleFunctorCompHomologyFunctorIso (ModuleCat.{u} A) n).app T).symm hT
    · have hz : IsZero ((homologyFunctor (ModuleCat.{u} A) n).obj S) := by
        rcases lt_or_gt_of_ne hn with h | h
        · exact isZero_of_isGE S p n h
        · exact isZero_of_isLE S p n h
      have := ModuleCat.subsingleton_of_isZero hz
      exact fun m => ⟨1, one_pos, fun a _ => Subsingleton.elim _ _⟩
  obtain ⟨hinj, hsurj⟩ := bijective_comp_counit_of_torsion I S hS
  constructor
  · intro x y hxy
    have hxy' : x ≫ F.map ε = y ≫ F.map ε := hxy
    rw [← cancel_epi i.hom, ← F.map_preimage (i.hom ≫ x), ← F.map_preimage (i.hom ≫ y)]
    congr 1
    refine hinj (F.map_injective ?_)
    change F.map (F.preimage (i.hom ≫ x) ≫ ε) = F.map (F.preimage (i.hom ≫ y) ≫ ε)
    rw [F.map_comp, F.map_comp, F.map_preimage, F.map_preimage, Category.assoc, Category.assoc,
      hxy']
  · intro y
    obtain ⟨x, hx⟩ := hsurj (F.preimage (i.hom ≫ y))
    have hx' : x ≫ ε = F.preimage (i.hom ≫ y) := hx
    refine ⟨i.inv ≫ F.map x, ?_⟩
    change (i.inv ≫ F.map x) ≫ F.map ε = y
    rw [Category.assoc, ← F.map_comp, hx', F.map_preimage, Iso.inv_hom_id_assoc]

end LocalCohomology

/-- **Finiteness of `Ext^p_Y(N, A)`** over a regular ring `A`: let `I` be an ideal, `Y = V(I)` and
`N` a finite `A`-module. If no prime `z ∈ Y` containing a prime of `Supp N ∖ Y` has height `p`,
then `Hom(N[0], RΓ_Y(A)[p])` is a finite `A`-module. -/
theorem finite_hom_localCohomology_of_forall_height_ne [IsRegularRing A] (I : Ideal A)
    (N : ModuleCat.{u} A) [Module.Finite A N] (p : ℤ)
    (h : ∀ w ∈ Module.support A N, ¬ I ≤ w.asIdeal → ∀ z : PrimeSpectrum A, w ≤ z →
      I ≤ z.asIdeal → ∀ k : ℕ, z.asIdeal.height = k → (k : ℤ) ≠ p) :
    Module.Finite A ((singleFunctor (ModuleCat.{u} A) 0).obj N ⟶ (supportedRing I)⟦p⟧) := by
  let N' : Submodule A N := I.primaryComponent N
  let S : ShortComplex (ModuleCat.{u} A) :=
    ShortComplex.mk (ModuleCat.ofHom N'.subtype) (ModuleCat.ofHom N'.mkQ) (by
      ext x; exact (Submodule.Quotient.mk_eq_zero N').mpr x.2)
  have hS : S.ShortExact :=
    { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mpr
        (LinearMap.exact_subtype_mkQ N')
      mono_f := (ModuleCat.mono_iff_injective _).mpr N'.injective_subtype
      epi_g := (ModuleCat.epi_iff_surjective _).mpr N'.mkQ_surjective }
  refine finite_hom_of_distinguished hS.singleTriangle hS.singleTriangle_distinguished
    ((supportedRing I)⟦p⟧) ?_ ?_
  · -- the torsion part
    have hT : IsIPowerTorsion A (ModuleCat.of A N') I :=
      ((Dualizing.powerTorsionFunctor.{u, u} A I).obj N).property
    have hb := bijective_comp_counit I (ModuleCat.of A N') hT p
    have hfin : Module.Finite A ((singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A N') ⟶
        ((singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A))⟦p⟧) := by
      rcases lt_or_ge p 0 with hp | hp
      · have := subsingleton_hom_single_shift_of_neg (ModuleCat.of A N') (ModuleCat.of A A) p hp
        infer_instance
      · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hp
        exact Module.Finite.equiv (moduleExtLinearEquivHom (ModuleCat.of A N') (ModuleCat.of A A) q)
    exact Module.Finite.equiv (LinearEquiv.ofBijective (Linear.rightComp A _ _) hb).symm
  · -- the torsion-free part: every map is zero
    have hzero : ∀ x : (singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A (N ⧸ N')) ⟶
        (supportedRing I)⟦p⟧, x = 0 := by
      intro x
      have hGE : ((supportedRing I)⟦p⟧).IsGE (-p) := by
        have := supportedRing_isGE I
        exact TStructure.t.isGE_shift (supportedRing I) 0 p (-p) (by omega)
      have htors : ∀ i, IsIPowerTorsion A
          ((homologyFunctor (ModuleCat.{u} A) i).obj ((supportedRing I)⟦p⟧)) I := fun i =>
        isIPowerTorsion_of_iso (((homologyFunctor (ModuleCat.{u} A) 0).shiftIso p i (p + i)
          rfl).app (supportedRing I)).symm (supportedRing_isIPowerTorsion I (p + i))
      obtain ⟨n, y, rfl⟩ := exists_factorization_of_isIPowerTorsion I _ (-p) hGE htors
        (ModuleCat.of A (N ⧸ N')) x
      let T : ModuleCat.{u} A :=
        ModuleCat.of A ((N ⧸ N') ⧸ (I ^ n • ⊤ : Submodule A (N ⧸ N')))
      have hkill : ∀ a ∈ I ^ n, ∀ t : T, a • t = 0 := by
        intro a ha t
        obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ t
        rw [← map_smul]
        exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul ha trivial)
      have hT : IsIPowerTorsion A T I := fun t =>
        ⟨n + 1, n.succ_pos, fun a ha => hkill a (Ideal.pow_le_pow_right n.le_succ ha) t⟩
      -- the support of `T`
      have hsupp : ∀ z ∈ Module.support A T, I ≤ z.asIdeal ∧
          ∃ w ∈ Module.support A N, ¬ I ≤ w.asIdeal ∧ w ≤ z := by
        intro z hz
        have hzN : z ∈ Module.support A (N ⧸ N') :=
          Module.support_subset_of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _) hz
        refine ⟨?_, ?_⟩
        · obtain ⟨t, ht⟩ := Module.mem_support_iff_exists_annihilator.mp hz
          have hle : I ^ n ≤ z.asIdeal := fun a ha =>
            ht ((Submodule.mem_annihilator_span_singleton _ _).mpr (hkill a ha t))
          by_cases hn : n = 0
          · subst hn
            exact absurd (hle (by simp : (1 : A) ∈ I ^ 0))
              ((Ideal.ne_top_iff_one _).mp z.isPrime.ne_top)
          · exact (z.isPrime.pow_le_iff hn).mp hle
        · have hann : Module.annihilator A (N ⧸ N') ≤ z.asIdeal :=
            Module.mem_support_iff_of_finite.mp hzN
          obtain ⟨w, hw, hwz⟩ := Ideal.exists_minimalPrimes_le hann
          have hwass :=
            Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes A (N ⧸ N') hw
          have hwp : w.IsPrime := hw.isPrime
          obtain ⟨-, t, ht⟩ := isAssociatedPrime_iff.mp
            (show IsAssociatedPrime w (N ⧸ N') from hwass)
          obtain ⟨m, rfl⟩ := N'.mkQ_surjective t
          refine ⟨⟨w, hwp⟩, Module.support_subset_of_surjective N'.mkQ N'.mkQ_surjective
            (Module.mem_support_iff_of_finite.mpr hw.1.2), fun hIw => ?_, hwz⟩
          -- `I m ⊆ N'`, so a power of `I` kills `m`
          have hIm : ∀ a ∈ I, a • m ∈ N' := fun a ha => by
            have h0 : a ∈ (⊥ : Submodule A (N ⧸ N')).colon {N'.mkQ m} := ht ▸ hIw ha
            rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← map_smul] at h0
            exact (Submodule.Quotient.mk_eq_zero N').mp h0
          have htN' : IsIPowerTorsion A N' I :=
            ((Dualizing.powerTorsionFunctor.{u, u} A I).obj N).property
          obtain ⟨k, hk⟩ := exists_pow_smul_eq_zero I N' htN'
          have hmN' : m ∈ N' := by
            refine (Ideal.primaryComponent_mem N I m).mpr ⟨k + 1, ?_⟩
            rw [Submodule.mem_torsionBySet_iff]
            rintro ⟨a, ha⟩
            change a • m = 0
            have ha' : a ∈ I ^ k * I := by rw [← pow_succ]; exact ha
            clear ha
            induction ha' using Submodule.mul_induction_on' with
            | mem_mul_mem b hb c hc =>
              rw [mul_smul]
              exact congrArg Subtype.val (hk b hb ⟨c • m, hIm c hc⟩)
            | add x _ y _ hx hy => rw [add_smul, hx, hy, add_zero]
          refine hwp.ne_top ((Ideal.eq_top_iff_one w).mpr ?_)
          rw [ht, Submodule.mem_colon_singleton, Submodule.mem_bot, one_smul]
          exact (Submodule.Quotient.mk_eq_zero N').mpr hmN'
      have hy : y = 0 := by
        refine (bijective_comp_counit I T hT p).1 ?_
        change y ≫ _ = (0 : _ ⟶ _) ≫ _
        rw [zero_comp]
        have hss : Subsingleton ((singleFunctor (ModuleCat.{u} A) 0).obj T ⟶
            ((singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A))⟦p⟧) := by
          rcases lt_or_ge p 0 with hp | hp
          · exact subsingleton_hom_single_shift_of_neg T (ModuleCat.of A A) p hp
          · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hp
            have hz := isZero_ext_of_forall_height_ne T q fun z hz hzq => by
              obtain ⟨hIz, w, hwN, hIw, hwz⟩ := hsupp z hz
              exact h w hwN hIw z hwz hIz q hzq rfl
            have := ModuleCat.subsingleton_of_isZero hz
            exact (moduleExtLinearEquivHom T (ModuleCat.of A A) q).symm.toEquiv.subsingleton
        exact Subsingleton.elim _ _
      rw [hy, comp_zero]
    have : Subsingleton ((singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A (N ⧸ N')) ⟶
        (supportedRing I)⟦p⟧) := ⟨fun x y => by rw [hzero x, hzero y]⟩
    have hf : Module.Finite A ((singleFunctor (ModuleCat.{u} A) 0).obj
        (ModuleCat.of A (N ⧸ N')) ⟶ (supportedRing I)⟦p⟧) := inferInstance
    exact hf

end SGA.SGA2.ExposeVIII
