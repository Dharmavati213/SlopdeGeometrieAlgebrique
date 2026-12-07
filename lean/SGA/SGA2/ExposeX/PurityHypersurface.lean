/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeX.LocalLefschetz
import SGA.SGA2.ExposeX.PureDescent
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.PurityLocalCase.NeighbourhoodRestrictionEquivalence
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.PurityLocalCase.PuncturedComplement
import StacksFrontier.RingTheory.LocalCohomology.Deps.PuncturedSpectrumNonempty
import SGA.SGA2.ExposeXI.LocalLefschetz

/-!
# SGA 2, Exposé X, 3.9: the key lemma of the purity theorem

Let `A` be a noetherian local ring, quotient of a regular local ring, `t ∈ 𝔪` an `A`-regular
element such that `A` is `t`-adically complete, and `B = A/tA`. With `X' = Spec A`,
`Y' = Spec B`, `X`, `Y` their punctured spectra, SGA considers the square of restriction functors

```
Et(X') --a--> Et(X)
  |c            |b
Et(Y') --d--> Et(Y)
```

in which `c` is an equivalence (`A` is `t`-adically complete, [Stacks, Tag 09ZS]) and `b` is fully
faithful (`Lef(X, Y)`, X.2.1). X.3.9 (i): if `depth A_𝔭 ≥ 2` when `dim A/𝔭 = 1`, then `B` pure
(`d` an equivalence) implies `A` pure (`a` an equivalence): `b ∘ a ≅ d ∘ c` is an equivalence and
`b` is fully faithful.

This file proves X.3.9 in SGA's form (`purityHypersurfaceStatement`), on sga2-x2's X.2.1
(`localLefschetzStatement`, for the full faithfulness of `b`):

* `isPure_of_isPure_quotientRing_of_le_depth`: X.3.9 (i), SGA's argument;
* `isPure_quotientRing_of_isPure`: X.3.9 (ii); `d` is fully faithful by the square, and
  essentially surjective by [Stacks, Tag 0BPC] (`hasPurity_quotient_of_isPure`, `Purity.lean`)
  instead of SGA's `Leff` + X.3.3;
* `IsPure.of_ringEquiv`, `ringKrullDim_quotient_comap_eq_one`: purity is invariant under ring
  isomorphisms; the maximal ideals of `A_t` are the primes `𝔭 ∌ t` with `dim A/𝔭 = 1`.

The Krull-theorem step `SGA.SGA2.ExposeXI.eq_maximalIdeal_of_lt_of_forall_lt` is imported from
SGA 2 XI (it is commutative algebra and could move to `Foundations/CommAlg`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

namespace SGA.SGA2.ExposeX

open SGA.SGA1.ExposeV

namespace LocalLefschetz

variable (S : LocalLefschetzSituation.{u})

/-- The restriction `b : Et(X) → Et(Y)` of the punctured spectrum of `A` to that of `A/tA` is
fully faithful as soon as `Lef(X, Y)` holds: `Y ⟶ X` is the closed subscheme cut out by `t`
(`LocalLefschetzSituation.ker_U₀ToU`). -/
private lemma fullyFaithful_pullback_U₀ToU_aux (W : (Spec (.of S.A)).Opens) (hW : W = S.UOpen)
    (h : Lef (W : Scheme) (Scheme.IdealSheafData.ofIdealTop (Ideal.span
      {((Scheme.ΓSpecIso (CommRingCat.of S.A)).inv ≫ W.ι.appTop).hom S.f}))) :
    Nonempty (FEt.pullback S.U₀ToU).FullyFaithful := by
  subst hW
  rw [← S.ker_U₀ToU] at h
  have := h.fullyFaithful_pullback_subschemeι
  exact (nonempty_fullyFaithful_pullback_iff_of_fac _ _ (asIso S.U₀ToU.toImage)
    S.U₀ToU.toImage_imageι).2 this

/-- `b` is fully faithful under the hypotheses of X.2.1 (i). -/
theorem fullyFaithful_pullback_U₀ToU
    (hreg : ∃ (R : Type u) (_ : CommRing R) (_ : IsRegularLocalRing R) (f : R →+* S.A),
      Function.Surjective f)
    (htreg : IsSMulRegular S.A S.f) (hcomplete : IsAdicComplete S.principalIdeal S.A)
    (h1 : ∀ 𝔭 : Ideal S.A, ∀ _ : 𝔭.IsPrime, ringKrullDim (S.A ⧸ 𝔭) = 1 →
      2 ≤ Module.depth (Localization.AtPrime 𝔭) (maximalIdeal (Localization.AtPrime 𝔭))
        (Localization.AtPrime 𝔭)) :
    Nonempty (FEt.pullback S.U₀ToU).FullyFaithful :=
  fullyFaithful_pullback_U₀ToU_aux S _ S.UOpen_eq_complementZeroLocus.symm
    (localLefschetzStatement S.A S.f hreg S.f_mem_maximalIdeal htreg hcomplete h1).1

/-- The square of X.3.9: `b ∘ a ≅ d ∘ c`. -/
noncomputable def pullbackSquareIso :
    FEt.pullback S.UOpen.ι ⋙ FEt.pullback S.U₀ToU ≅
      FEt.pullback S.X₀ToX ⋙ FEt.pullback S.U₀Open.ι :=
  (MorphismProperty.Over.pullbackComp S.U₀ToU S.UOpen.ι).symm ≪≫
    MorphismProperty.Over.pullbackCongr S.U₀ToU_comp_immersion ≪≫
      MorphismProperty.Over.pullbackComp S.U₀Open.ι S.X₀ToX

/-- `B = A/tA` is pure exactly when `d : Et(Y') → Et(Y)` is an equivalence. -/
theorem isPure_quotientRing_iff :
    IsPure S.quotientRing ↔ (FEt.pullback S.U₀Open.ι).IsEquivalence := by
  rw [isPure_iff, S.U₀Open_eq_puncturedSpectrumOpen]

end LocalLefschetz

open LocalLefschetz

/-- **SGA 2 X.3.9 (i).** Let `A` be a noetherian local ring, quotient of a regular local ring,
`t ∈ 𝔪` an `A`-regular element with `A` complete for the `t`-adic topology, and suppose
`depth A_𝔭 ≥ 2` for every prime `𝔭` with `dim A/𝔭 = 1`. If `B = A/tA` is pure, so is `A`.
(`(A, t)` is a `LocalLefschetzSituation`, `B` its `quotientRing`.) -/
theorem isPure_of_isPure_quotientRing_of_le_depth (S : LocalLefschetzSituation.{u})
    (hreg : ∃ (R : Type u) (_ : CommRing R) (_ : IsRegularLocalRing R) (f : R →+* S.A),
      Function.Surjective f)
    (htreg : IsSMulRegular S.A S.f) (hcomplete : IsAdicComplete S.principalIdeal S.A)
    (h1 : ∀ 𝔭 : Ideal S.A, ∀ _ : 𝔭.IsPrime, ringKrullDim (S.A ⧸ 𝔭) = 1 →
      2 ≤ Module.depth (Localization.AtPrime 𝔭) (maximalIdeal (Localization.AtPrime 𝔭))
        (Localization.AtPrime 𝔭))
    (hB : IsPure S.quotientRing) : IsPure S.A := by
  obtain ⟨F⟩ := fullyFaithful_pullback_U₀ToU S hreg htreg hcomplete h1
  have := F.full
  have := F.faithful
  have : (FEt.pullback S.X₀ToX).IsEquivalence :=
    S.finiteEtaleBaseChange_X₀ToX_isEquivalence hcomplete
  have : (FEt.pullback S.U₀Open.ι).IsEquivalence := (isPure_quotientRing_iff S).1 hB
  have : (FEt.pullback S.UOpen.ι ⋙ FEt.pullback S.U₀ToU).IsEquivalence :=
    Functor.isEquivalence_of_iso (pullbackSquareIso S).symm
  have : (FEt.pullback S.UOpen.ι).Full := (Functor.FullyFaithful.ofCompFaithful
    (G := FEt.pullback S.U₀ToU)
    (Functor.FullyFaithful.ofFullyFaithful (FEt.pullback S.UOpen.ι ⋙ FEt.pullback S.U₀ToU))).full
  have : (FEt.pullback S.UOpen.ι).Faithful :=
    Functor.Faithful.of_comp (FEt.pullback S.UOpen.ι) (FEt.pullback S.U₀ToU)
  have : (FEt.pullback S.UOpen.ι).EssSurj :=
    Functor.essSurj_of_comp_fully_faithful _ (FEt.pullback S.U₀ToU)
  exact (isPure_iff S.A).2 { }

/-! ### X.3.9 (ii) -/

/-- Purity of a local ring (X.3.2) only depends on its isomorphism class. -/
theorem IsPure.of_ringEquiv {R R' : Type u} [CommRing R] [IsLocalRing R] [CommRing R']
    [IsLocalRing R'] (e : R ≃+* R') (h : IsPure R) : IsPure R' := by
  rw [isPure_iff] at h ⊢
  let φ : Spec (.of R') ⟶ Spec (.of R) := Spec.map e.toCommRingCatIso.hom
  have heq := AlgebraicGeometry.puncturedSpectrum_eq_preimage_of_ringEquiv e
  let ε : (Stacks.puncturedSpectrum R').toScheme ≅ (Stacks.puncturedSpectrum R).toScheme :=
    (Spec (.of R')).isoOfEq heq ≪≫ φ.preimageIso (Stacks.puncturedSpectrum R)
  have hsq : ε.hom ≫ (Stacks.puncturedSpectrum R).ι = (Stacks.puncturedSpectrum R').ι ≫ φ := by
    rw [Iso.trans_hom, Category.assoc, Scheme.Hom.preimageIso_hom_ι, ← Category.assoc,
      Scheme.isoOfEq_hom_ι]
  have : (FEt.pullback ((Stacks.puncturedSpectrum R').ι ≫ φ)).IsEquivalence := by
    rw [← hsq]
    exact (isEquivalence_pullback_iff_of_fac _ _ ε rfl).2 h
  exact FEt.isEquivalence_pullback_of_comp _ φ

/-- A maximal ideal `P` of `A_t`, for `A` noetherian local and `t ∈ 𝔪`, lies over a prime
`𝔭 ∌ t` of `A` with `dim A/𝔭 = 1` (every prime strictly above `𝔭` contains `t`, so is `𝔪` by
`SGA.SGA2.ExposeXI.eq_maximalIdeal_of_lt_of_forall_lt`). -/
theorem ringKrullDim_quotient_comap_eq_one {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] {t : A} (ht : t ∈ maximalIdeal A) (P : Ideal (Localization.Away t))
    [P.IsMaximal] :
    t ∉ P.comap (algebraMap A (Localization.Away t)) ∧
      ringKrullDim (A ⧸ P.comap (algebraMap A (Localization.Away t))) = 1 := by
  set p := P.comap (algebraMap A (Localization.Away t)) with hp_def
  have : p.IsPrime := Ideal.IsPrime.comap _
  have htp : t ∉ p := fun h ↦ (Ideal.IsMaximal.ne_top ‹P.IsMaximal›)
    (Ideal.eq_top_of_isUnit_mem P (Ideal.mem_comap.mp h)
      (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away t) t))
  have hmax : ∀ q : Ideal A, q.IsPrime → p < q → t ∈ q := by
    intro q hq hpq
    by_contra htq
    have hdisj : Disjoint (Submonoid.powers t : Set A) q := by
      rw [Set.disjoint_left]
      rintro _ ⟨n, rfl⟩ hn
      exact htq (hq.mem_of_pow_mem n hn)
    have hQ := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers t)
      (Localization.Away t) q hq hdisj
    have hPQ : P ≤ q.map (algebraMap A (Localization.Away t)) := by
      rw [← IsLocalization.map_under (Submonoid.powers t) (Localization.Away t) P]
      exact Ideal.map_mono hpq.le
    have heq := (‹P.IsMaximal›.eq_of_le hQ.ne_top hPQ)
    have hc := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers t)
      (Localization.Away t) hq hdisj
    rw [← heq] at hc
    exact hpq.ne hc
  refine ⟨htp, le_antisymm ?_ ?_⟩
  · refine Stacks.Algebraization.ringKrullDim_quotient_le_one_of_forall_prime_eq p ht
      fun Q hQ hpQ htQ ↦ ?_
    exact SGA.SGA2.ExposeXI.eq_maximalIdeal_of_lt_of_forall_lt ht htp hmax
      (lt_of_le_of_ne hpQ fun h ↦ htp (h ▸ htQ))
  · have : Nontrivial (A ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsPrime.ne_top ‹_›)
    have : IsLocalRing (A ⧸ p) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    refine Stacks.Divisors.one_le_ringKrullDim_of_ne_maximalIdeal (⊥ : Ideal (A ⧸ p)) fun h ↦ ?_
    have hpmax : p.IsMaximal :=
      Ideal.Quotient.maximal_of_isField p (IsLocalRing.isField_iff_maximalIdeal_eq.2 h.symm)
    exact htp ((IsLocalRing.eq_maximalIdeal hpmax).symm ▸ ht)

/-- **SGA 2 X.3.9 (ii).** Let `A` be a noetherian local ring, quotient of a regular local ring,
`t ∈ 𝔪` an `A`-regular element with `A` complete for the `t`-adic topology. Suppose that for
every prime `𝔭` with `dim A/𝔭 = 1`, `depth A_𝔭 ≥ 2`, `A_𝔭` is pure when `t ∉ 𝔭`, and
`depth A_𝔭 ≥ 3` when `t ∈ 𝔭`. If `A` is pure, so is `B = A/tA`.

In the square of the module docstring, `d ∘ c ≅ b ∘ a` is fully faithful (`a` and `c` are
equivalences, `b` is fully faithful by X.2.1), so `d` is; `d` is essentially surjective by
[Stacks, Tag 0BPC] (`hasPurity_quotient_of_isPure`), whose hypotheses `H¹_𝔪(B)`, `H²_𝔪(B)` finite
come from the depth conditions ([Stacks, Tag 0EFD], as in X.2.1), and whose purity hypothesis at
the maximal ideals of `A_t` is SGA's at the primes `𝔭 ∌ t` with `dim A/𝔭 = 1`
(`ringKrullDim_quotient_comap_eq_one`). SGA argues instead through `Leff(X, Y)` and X.3.3. -/
theorem isPure_quotientRing_of_isPure (S : LocalLefschetzSituation.{u})
    (hreg : ∃ (R : Type u) (_ : CommRing R) (_ : IsRegularLocalRing R) (f : R →+* S.A),
      Function.Surjective f)
    (htreg : IsSMulRegular S.A S.f) (hcomplete : IsAdicComplete S.principalIdeal S.A)
    (h1 : ∀ 𝔭 : Ideal S.A, ∀ _ : 𝔭.IsPrime, ringKrullDim (S.A ⧸ 𝔭) = 1 →
      2 ≤ Module.depth (Localization.AtPrime 𝔭) (maximalIdeal (Localization.AtPrime 𝔭))
        (Localization.AtPrime 𝔭))
    (h2 : ∀ 𝔭 : Ideal S.A, ∀ _ : 𝔭.IsPrime, ringKrullDim (S.A ⧸ 𝔭) = 1 →
      (S.f ∉ 𝔭 → IsPure (Localization.AtPrime 𝔭)) ∧
      (S.f ∈ 𝔭 → 3 ≤ Module.depth (Localization.AtPrime 𝔭)
        (maximalIdeal (Localization.AtPrime 𝔭)) (Localization.AtPrime 𝔭)))
    (hA : IsPure S.A) : IsPure S.quotientRing := by
  obtain ⟨F⟩ := fullyFaithful_pullback_U₀ToU S hreg htreg hcomplete h1
  have : (FEt.pullback S.X₀ToX).IsEquivalence :=
    S.finiteEtaleBaseChange_X₀ToX_isEquivalence hcomplete
  have : (FEt.pullback S.UOpen.ι).IsEquivalence := (isPure_iff S.A).1 hA
  -- `d` is fully faithful
  have hGD : (FEt.pullback S.X₀ToX ⋙ FEt.pullback S.U₀Open.ι).FullyFaithful :=
    ((Functor.FullyFaithful.ofFullyFaithful (FEt.pullback S.UOpen.ι)).comp F).ofIso
      (pullbackSquareIso S)
  have hD : (FEt.pullback S.U₀Open.ι).FullyFaithful :=
    ((Functor.FullyFaithful.ofFullyFaithful (FEt.pullback S.X₀ToX).inv).comp hGD).ofIso
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (FEt.pullback S.X₀ToX).asEquivalence.counitIso _ ≪≫
        Functor.leftUnitor _)
  have := hD.full
  have := hD.faithful
  -- `d` is essentially surjective
  obtain ⟨R, _, _, φ, hφ⟩ := hreg
  obtain ⟨omega, homega⟩ := exists_isDualizingComplex_of_surjective R φ hφ
  have hH1 := finite_localCohomologyModule_quotient S.A S.f 1 omega homega (fun p htp hpm => by
    have hlt := lt_depth_add_ringKrullDim_quotient S.A Set.univ
      (fun _ _ _ _ => trivial) 2 (fun q' _ hq' => h1 q'.asIdeal q'.2 hq') trivial hpm
    rw [← depth_localizedModule_quotient_add_one S.A htreg htp] at hlt
    exact lt_add_of_succ_lt_add_one_add (n := 1) (by exact_mod_cast hlt)) 1 le_rfl
  have hH2 := finite_localCohomologyModule_quotient S.A S.f 2 omega homega (fun p htp hpm => by
    have hlt := lt_depth_add_ringKrullDim_quotient S.A (PrimeSpectrum.zeroLocus {S.f})
      (PrimeSpectrum.isClosed_zeroLocus _).stableUnderSpecialization 3
      (fun q' hq' hdim => (h2 q'.asIdeal q'.2 hdim).2
        (Set.singleton_subset_iff.mp ((PrimeSpectrum.mem_zeroLocus _ _).mp hq')))
      ((PrimeSpectrum.mem_zeroLocus _ _).mpr (Set.singleton_subset_iff.mpr htp)) hpm
    rw [← depth_localizedModule_quotient_add_one S.A htreg htp] at hlt
    exact lt_add_of_succ_lt_add_one_add (n := 2) (by exact_mod_cast hlt)) 2 le_rfl
  have haway : ∀ (𝔭 : Ideal (Localization.Away S.f)) [𝔭.IsMaximal],
      IsPure (Localization.AtPrime 𝔭) := by
    intro P _
    obtain ⟨htp, hdim⟩ := ringKrullDim_quotient_comap_eq_one S.f_mem_maximalIdeal P
    have : (P.comap (algebraMap S.A (Localization.Away S.f))).IsPrime := Ideal.IsPrime.comap _
    exact IsPure.of_ringEquiv
      (IsLocalization.localizationLocalizationAtPrimeIsoLocalization (Submonoid.powers S.f)
        P).toRingEquiv
      ((h2 _ this hdim).1 htp)
  have hpur := hasPurity_quotient_of_isPure S hcomplete
    (mem_nonZeroDivisors_of_isSMulRegular S.A htreg) hH1 hH2 haway hA
  have : (FEt.pullback S.U₀Open.ι).EssSurj := by
    rw [S.U₀Open_eq_puncturedSpectrumOpen]
    exact hpur
  exact (isPure_quotientRing_iff S).2 { }

/-- **SGA 2 X.3.9** (both parts, as stated in `PurityHypersurfaceStatement`). -/
theorem purityHypersurfaceStatement : PurityHypersurfaceStatement.{u} :=
  fun S hreg htreg hcomplete h1 ↦
    ⟨isPure_of_isPure_quotientRing_of_le_depth S hreg htreg hcomplete h1,
      fun h2 ↦ isPure_quotientRing_of_isPure S hreg htreg hcomplete h1 h2⟩

end SGA.SGA2.ExposeX
