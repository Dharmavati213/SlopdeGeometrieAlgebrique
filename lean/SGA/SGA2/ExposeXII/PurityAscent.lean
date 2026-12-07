/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXII.PuncturedSpectrumComplete
import SGA.SGA2.ExposeX.PureDescent
import SGA.SGA2.ExposeXII.NormalFlatnessDepth
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TopologicalInvarianceFundamental.Basic
import StacksFrontier.RingTheory.AdicCompletion.Flat.LimitExactness
import StacksFrontier.RingTheory.AdicCompletion.KerEval
import StacksFrontier.RingTheory.AdicCompletion.QuotientDimensionSplit

/-!
# SGA 2, Exposé XII, 4.7: ascent of purity along a normally flat ideal

Let `A` be a noetherian local ring and `J` a proper ideal such that `A` is normally flat along `J`
and `depth A/J ≥ 2`. If `A/J` is pure, so is `A` (`isPure_of_isNormallyFlat`).

As in SGA, the proof passes to the `J`-adic completion. There, coverings of `U` embed in coverings
of `U₀` (`fullyFaithful_pullback_puncturedι`), and coverings of `Spec A` are those of `Spec A/J`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

namespace SGA.SGA2.ExposeXII

open SGA.SGA1.ExposeV SGA.SGA2.ExposeX SGA.SGA2.ExposeXI

variable (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (J : Ideal A)

/-- **XII.4.7, pure case, `A` complete**: let `A` be a noetherian local ring and `J` a proper ideal
such that `A` is `J`-adically complete and `depth A/Jⁿ⁺¹ ≥ 2` for all `n`. If `A/J` is pure, so is
`A`. -/
theorem isPure_of_isPure_quotient_of_isAdicComplete [Nontrivial (A ⧸ J)] [IsAdicComplete J A]
    (hdepth : ∀ n : ℕ, 2 ≤ Module.depth A (maximalIdeal A) (A ⧸ J ^ (n + 1)))
    (hB : IsPure (A ⧸ J)) : IsPure A := by
  have hJ : J ≠ ⊤ := Ideal.Quotient.nontrivial_iff.mp inferInstance
  obtain ⟨F⟩ := fullyFaithful_pullback_puncturedι A J hJ hdepth
  have := F.full
  have := F.faithful
  -- `Et(Spec A) ≅ Et(Spec A/J)`
  have hpair : HenselianPair A J := by
    have : HenselianRing A J := IsAdicComplete.henselianRing A J
    exact henselianPair_of_henselianRing A J
  have h1 : (FEt.pullback (specQuotient A J)).IsEquivalence :=
    finiteEtaleBaseChange_isEquivalence_of_henselianPair A J hpair
  -- `Et(Spec A/J) ≅ Et(U₀)`
  set W := specQuotient A J ⁻¹ᵁ Stacks.puncturedSpectrum A with hW
  have h2 : (FEt.pullback W.ι).IsEquivalence := by
    rw [hW, specQuotient_preimage_puncturedSpectrum]
    exact (isPure_iff (A ⧸ J)).mp hB
  have hsq : puncturedι A J ≫ (Stacks.puncturedSpectrum A).ι = W.ι ≫ specQuotient A J :=
    morphismRestrict_ι _ _
  let e : FEt.pullback (Stacks.puncturedSpectrum A).ι ⋙ FEt.pullback (puncturedι A J) ≅
      FEt.pullback (specQuotient A J) ⋙ FEt.pullback W.ι :=
    (MorphismProperty.Over.pullbackComp (puncturedι A J) (Stacks.puncturedSpectrum A).ι).symm ≪≫
      MorphismProperty.Over.pullbackCongr hsq ≪≫ MorphismProperty.Over.pullbackComp W.ι _
  have : (FEt.pullback (Stacks.puncturedSpectrum A).ι ⋙
      FEt.pullback (puncturedι A J)).IsEquivalence := Functor.isEquivalence_of_iso e.symm
  have : (FEt.pullback (Stacks.puncturedSpectrum A).ι).Full := (Functor.FullyFaithful.ofCompFaithful
    (G := FEt.pullback (puncturedι A J)) (Functor.FullyFaithful.ofFullyFaithful
      (FEt.pullback (Stacks.puncturedSpectrum A).ι ⋙ FEt.pullback (puncturedι A J)))).full
  have : (FEt.pullback (Stacks.puncturedSpectrum A).ι).Faithful :=
    Functor.Faithful.of_comp _ (FEt.pullback (puncturedι A J))
  have : (FEt.pullback (Stacks.puncturedSpectrum A).ι).EssSurj :=
    Functor.essSurj_of_comp_fully_faithful _ (FEt.pullback (puncturedι A J))
  exact (isPure_iff A).2 { }

section Completion

variable {A J}

omit [IsLocalRing A] in
/-- `A → Â/(JÂ)ⁿ` is surjective with kernel `Jⁿ`, `Â` the `J`-adic completion. -/
theorem quotient_adicCompletion (n : ℕ) :
    Function.Surjective ((Ideal.Quotient.mk ((J.map (algebraMap A (AdicCompletion J A))) ^ n)).comp
      (algebraMap A (AdicCompletion J A))) ∧
    RingHom.ker ((Ideal.Quotient.mk ((J.map (algebraMap A (AdicCompletion J A))) ^ n)).comp
      (algebraMap A (AdicCompletion J A))) = J ^ n := by
  have hfg : J.FG := IsNoetherian.noetherian J
  have hker := AdicCompletion.ker_evalₐ J hfg n
  have hev (a : A) : AdicCompletion.evalₐ J n (algebraMap A (AdicCompletion J A) a) =
      Ideal.Quotient.mk (J ^ n) a := (AdicCompletion.evalₐ J n).commutes a
  constructor
  · intro z
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J n b)
    refine ⟨a, ?_⟩
    rw [RingHom.comp_apply, Ideal.Quotient.eq, ← hker, RingHom.mem_ker, map_sub]
    change AdicCompletion.evalₐ J n _ - AdicCompletion.evalₐ J n b = 0
    rw [hev, ha, sub_self]
  · ext a
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, ← hker,
      RingHom.mem_ker]
    change AdicCompletion.evalₐ J n _ = 0 ↔ _
    rw [hev, Ideal.Quotient.eq_zero_iff_mem]

/-- `A/Jⁿ ≅ Â/(JÂ)ⁿ`. -/
noncomputable def quotientEquivAdicCompletion (n : ℕ) :
    (A ⧸ J ^ n) ≃+* AdicCompletion J A ⧸ (J.map (algebraMap A (AdicCompletion J A))) ^ n :=
  (Ideal.quotEquivOfEq (quotient_adicCompletion n).2.symm).trans
    (RingHom.quotientKerEquivOfSurjective (quotient_adicCompletion n).1)

omit [IsNoetherianRing A] in
/-- The depth of a local ring only depends on the ring: for a surjection `A → B` of local rings
with kernel `K`, the depth of `B` is the depth of the `A`-module `A/K`. -/
theorem depth_eq_of_surjective {B : Type u} [CommRing B] [IsLocalRing B] (φ : A →+* B)
    (hφ : Function.Surjective φ) (K : Ideal A) (hK : RingHom.ker φ = K) :
    Module.depth B (maximalIdeal B) B = Module.depth A (maximalIdeal A) (A ⧸ K) := by
  let : Algebra A B := φ.toAlgebra
  let e : (A ⧸ K) ≃ₗ[A] B :=
    (Submodule.quotEquivOfEq _ _ hK.symm).trans
      ((Algebra.linearMap A B).quotKerEquivOfSurjective hφ)
  have hs : Function.Surjective (algebraMap A B) := hφ
  rw [Module.depth_eq_depth_of_linearEquiv _ e, Module.depth_eq_depth_map_algebraMap hs,
    IsLocalRing.map_maximalIdeal_of_surjective _ hs]

end Completion

/-- **XII.4.7, pure case**, under a weaker hypothesis: let `A` be a noetherian local ring of depth
`≥ 2` and `J` a proper ideal with `depth A/Jⁿ⁺¹ ≥ 2` for all `n`. If `A/J` is pure, so is `A`. -/
theorem isPure_of_isPure_quotient [Nontrivial (A ⧸ J)]
    (hA : 2 ≤ Module.depth A (maximalIdeal A) A)
    (hdepth : ∀ n : ℕ, 2 ≤ Module.depth A (maximalIdeal A) (A ⧸ J ^ (n + 1)))
    (hB : IsPure (A ⧸ J)) : IsPure A := by
  have hJ : J ≠ ⊤ := Ideal.Quotient.nontrivial_iff.mp inferInstance
  have hle : J ≤ maximalIdeal A := le_maximalIdeal hJ
  have hfg : J.FG := IsNoetherian.noetherian J
  let B := AdicCompletion J A
  have hloc : IsLocalRing B :=
    Stacks.AdicCompletionDimension.isLocalRing_adicCompletion_of_le_maximalIdeal J hle
  have hff : Module.FaithfullyFlat A B := AdicCompletion.faithfullyFlat_of_le_ringJacobson J
    (hle.trans (IsLocalRing.ringJacobson_eq_maximalIdeal (R := A)).ge)
  set J' : Ideal B := J.map (algebraMap A B) with hJ'
  have hcomplete : IsAdicComplete J' B := AdicCompletion.isAdicComplete_self J hfg
  have hnt (n : ℕ) : Nontrivial (B ⧸ J' ^ (n + 1)) := by
    have : Nontrivial (A ⧸ J ^ (n + 1)) := Ideal.Quotient.nontrivial_iff.mpr fun h ↦ hJ <|
      eq_top_iff.mpr (h.ge.trans (Ideal.pow_le_self n.succ_ne_zero))
    exact (quotientEquivAdicCompletion (A := A) (J := J) (n + 1)).injective.nontrivial
  have hdepthB (n : ℕ) : 2 ≤ Module.depth B (maximalIdeal B) (B ⧸ J' ^ (n + 1)) := by
    have hnt' : Nontrivial (AdicCompletion J A ⧸
      (J.map (algebraMap A (AdicCompletion J A))) ^ (n + 1)) := hnt n
    have h := depth_eq_of_surjective (A := A) _ (quotient_adicCompletion (J := J) (n + 1)).1 _
      (quotient_adicCompletion (n + 1)).2
    exact (hdepth n).trans_eq (h.symm.trans (depth_quotient_eq B (J' ^ (n + 1))))
  -- `B/J' ≅ A/J` is pure
  have hnt1 : Nontrivial (B ⧸ J') := by
    have := hnt 0
    rwa [zero_add, pow_one] at this
  let e1 : (A ⧸ J) ≃+* B ⧸ J' :=
    (Ideal.quotEquivOfEq (by rw [pow_one])).trans
      ((quotientEquivAdicCompletion (A := A) (J := J) 1).trans
        (Ideal.quotEquivOfEq (by rw [pow_one])))
  have hpureB : IsPure B :=
    isPure_of_isPure_quotient_of_isAdicComplete B J' hdepthB (hB.of_ringEquiv e1)
  -- descent along `Spec B ⟶ Spec A`
  let q : Spec (.of B) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A B))
  have hfs : Flat q ∧ Surjective q :=
    (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap A B))).mpr
      ((RingHom.faithfullyFlat_algebraMap_iff).mpr hff)
  have hflat : Flat q := hfs.1
  have hsurj : Surjective q := hfs.2
  have hmax : maximalIdeal B = (maximalIdeal A).map (algebraMap A B) := by
    have := AdicCompletion.isMaximal_map_of_le J (maximalIdeal A) hle hfg
    exact (IsLocalRing.eq_maximalIdeal this).symm
  have hpre (x : Spec (.of B)) : q x = closedPoint A ↔ x = closedPoint B := by
    change PrimeSpectrum.comap (algebraMap A B) x = closedPoint A ↔ x = closedPoint B
    constructor
    · intro h
      have hle' : maximalIdeal B ≤ PrimeSpectrum.asIdeal (R := B) x := by
        rw [hmax, Ideal.map_le_iff_le_comap]
        exact (congrArg PrimeSpectrum.asIdeal h).ge
      exact PrimeSpectrum.ext (R := B) (le_antisymm (le_maximalIdeal x.2.ne_top) hle')
    · rintro rfl
      have : IsLocalHom (algebraMap A B) := by
        refine ((IsLocalRing.local_hom_TFAE (algebraMap A B)).out 3 1).mp ?_
        exact hmax.ge
      exact IsLocalRing.comap_closedPoint (algebraMap A B)
  have hbij := isIso_presheaf_map_puncturedSpectrum A hA
  refine pureDescentStatement q (closedPointCloseds A) (fun V ↦ ?_) ?_
  · exact (ConcreteCategory.isIso_iff_bijective _).mp (hbij V)
  · have hZ : (⟨q.base ⁻¹' (closedPointCloseds A),
        (closedPointCloseds A).isClosed.preimage q.base.hom.continuous⟩ :
        TopologicalSpace.Closeds (Spec (.of B))) = closedPointCloseds B :=
      TopologicalSpace.Closeds.ext (Set.ext fun x ↦ hpre x)
    rw [hZ]
    exact hpureB

/-- **XII.4.7, pure case**: let `A` be a noetherian local ring and `J` a proper ideal such that
`A₀ = A/J` has depth `≥ 2` and `A` is normally flat along `J`. If `A₀` is pure, so is `A`.

Compared with SGA: SGA assumes `depth A₀ ≥ 3`; depth `≥ 2` is enough for the pure case. "`gr_J(A)`
free over `A₀`" is `IsNormallyFlat` (the same for these finite modules over the local ring `A₀`). -/
theorem isPure_of_isNormallyFlat [Nontrivial (A ⧸ J)] (hflat : IsNormallyFlat A J)
    (hdepth : 2 ≤ Module.depth (A ⧸ J) (maximalIdeal (A ⧸ J)) (A ⧸ J)) (hB : IsPure (A ⧸ J)) :
    IsPure A := by
  rw [depth_quotient_eq] at hdepth
  exact isPure_of_isPure_quotient A J (two_le_depth_of_isNormallyFlat A J hflat hdepth)
    (fun n ↦ hdepth.trans (depth_le_depth_quotient_pow A J hflat n)) hB

end SGA.SGA2.ExposeXII
