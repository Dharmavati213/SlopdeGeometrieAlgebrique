/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Dimension.CodimDepth
import StacksFrontier.AlgebraicGeometry.Algebraization.PuncturedSpectrumPicardInjectivitySGA2
import StacksFrontier.RingTheory.LocalCohomology.FinitenessDepthDimension
import StacksFrontier.RingTheory.LocalCohomology.HigherDegree.CohomologyWithSupportComparison
import StacksFrontier.RingTheory.DimensionFormula.OneGeneratorStep
import StacksFrontier.RingTheory.AdicCompletion.QuotientDimensionSplit
import StacksFrontier.RingTheory.Equidimensional.FlatLocal
import StacksFrontier.AlgebraicGeometry.LocalCohomology.FiniteLocallyFreeComplementAffine
import StacksFrontier.RingTheory.Depth.PrincipalDivisorDepthDimension

/-!
# The depth hypotheses of SGA 2 X.2.1

SGA 2 X.2.1 assumes, for a noetherian local ring `A`, quotient of a regular local ring, and an
`A`-regular `t ∈ 𝔪`, that `depth A_𝔭 ≥ 2` at the primes `𝔭` with `dim A/𝔭 = 1` (and, for
`Leff`, `depth A_𝔭 ≥ 3` at those containing `t`). SGA translates this, by VIII.2.3, into
`depth A_𝔭 ≥ 3 - dim A/𝔭` for all `𝔭 ≠ 𝔪`. The Stacks Project's results ([Stacks, Tag 0EKV],
[Stacks, Tag 0BLV]) ask instead for the finiteness of `H¹_𝔪(A/tA)` and `H²_𝔪(A/tA)`. This file
supplies the translation:

* `exists_isDualizingComplex_of_surjective`: a quotient of a regular local ring has a dualizing
  complex (as in [Stacks, Tag 0FIX] (1));
* `depth_stalk_le_depth_stalk_add_topCodim`: [Stacks, Tag 0FCC] for the local rings of a locally
  noetherian scheme;
* `lt_depth_add_ringKrullDim_quotient`: the codimension-one reduction (SGA 2 VIII.2.3,
  (ii) ⇒ (i), for `Spec A` and the closed point): if `depth A_𝔮 ≥ n` whenever `dim A/𝔮 = 1`,
  then `depth A_𝔭 + dim A/𝔭 > n` for all `𝔭 ≠ 𝔪`; also inside a specialization-stable set;
* `finite_localCohomologyModule_quotient`: [Stacks, Tag 0EFD] for `M = A/tA` and `T = {𝔪}`;
* `depth_localizedModule_quotient_add_one`: `depth (A/tA)_𝔭 + 1 = depth A_𝔭` for `t ∈ 𝔭` regular
  ([Stacks, Tag 090R]).
-/

universe u

open CategoryTheory IsLocalRing TopologicalSpace
open TopologicalSpace.IrreducibleCloseds (closureSingleton)
open IrreducibleClosedsCodim (topCodim)

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeX

/-- A noetherian ring which is a quotient of a regular local ring has a dualizing complex: the
regular local ring is Gorenstein, and dualizing complexes pass to rings essentially of finite type
([Stacks, Tag 0A7K]). -/
theorem exists_isDualizingComplex_of_surjective {A : Type u} [CommRing A] [IsNoetherianRing A]
    (R : Type u) [CommRing R] [IsRegularLocalRing R] (f : R →+* A)
    (hf : Function.Surjective f) :
    ∃ K : DerivedCategory (ModuleCat.{u} A), Dualizing.IsDualizingComplex K := by
  let _ : Algebra R A := f.toAlgebra
  have hEss : IsEssentiallyOfFiniteType R A (algebraMap R A) :=
    ⟨A, inferInstance, inferInstance,
      Algebra.FiniteType.of_surjective (Algebra.ofId R A) hf,
      IsUnit.submonoid A, inferInstance, inferInstance, inferInstance⟩
  obtain ⟨_, L, hL⟩ := Dualizing.exists_isDualizingComplex_of_isEssentiallyOfFiniteType hEss _
    (Dualizing.IsRegularLocalRing.isGorensteinLocalRing R)
  exact ⟨L, hL⟩

/-- [Stacks, Tag 0FCC] for the local rings of a locally noetherian scheme: for a specialization
`x ⤳ y`, `depth 𝒪_{X,y} ≤ depth 𝒪_{X,x} + codim({y}‾, {x}‾)`. -/
theorem depth_stalk_le_depth_stalk_add_topCodim {X : AlgebraicGeometry.Scheme.{u}}
    [AlgebraicGeometry.IsLocallyNoetherian X] {x y : X} (h : x ⤳ y) :
    (Module.depth (X.presheaf.stalk y) (maximalIdeal (X.presheaf.stalk y))
        (X.presheaf.stalk y) : WithBot ℕ∞) ≤
      (Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
          (X.presheaf.stalk x) : WithBot ℕ∞) +
        (topCodim (closureSingleton y) (closureSingleton x) : WithBot ℕ∞) := by
  let : Algebra (X.presheaf.stalk y) (X.presheaf.stalk x) :=
    (X.presheaf.stalkSpecializes h).hom.toAlgebra
  have := Stacks.StalkSpecialization.isLocalization_atPrime_stalkSpecializes h
  have key := Module.depth_le_depth_localized_add_ringKrullDim_quotient
    (X.presheaf.stalk y) ((maximalIdeal (X.presheaf.stalk x)).under (X.presheaf.stalk y))
    (X.presheaf.stalk x) (X.presheaf.stalk x)
    (Algebra.linearMap (X.presheaf.stalk y) (X.presheaf.stalk x))
  exact key.trans
    (add_le_add le_rfl (AlgebraicGeometry.Scheme.ringKrullDim_quotient_under_le_topCodim h))

section Chain

variable (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]

omit [IsNoetherianRing A] [IsLocalRing A] in
/-- The depth of `A_𝔭` is that of the local ring of `Spec A` at `𝔭`. -/
theorem depth_stalk_spec (p : PrimeSpectrum A) :
    Module.depth
        ((AlgebraicGeometry.Spec (.of A)).presheaf.stalk (id p : AlgebraicGeometry.Spec (.of A)))
        (maximalIdeal ((AlgebraicGeometry.Spec (.of A)).presheaf.stalk
          (id p : AlgebraicGeometry.Spec (.of A))))
        ((AlgebraicGeometry.Spec (.of A)).presheaf.stalk (id p : AlgebraicGeometry.Spec (.of A))) =
      Module.depth (Localization.AtPrime p.asIdeal) (maximalIdeal (Localization.AtPrime p.asIdeal))
        (Localization.AtPrime p.asIdeal) :=
  Module.depth_self_eq_of_ringEquiv
    (AlgebraicGeometry.Spec.stalkIso (.of A) p).commRingCatIsoToRingEquiv

omit [IsLocalRing A] in
/-- [Stacks, Tag 0FCC] for the localizations of `A`: for primes `𝔭 ⊆ 𝔮`,
`depth A_𝔮 ≤ depth A_𝔭 + codim(V(𝔮), V(𝔭))`. -/
theorem depth_localization_le_depth_add_topCodim {p q : PrimeSpectrum A} (h : p ⤳ q) :
    (Module.depth (Localization.AtPrime q.asIdeal) (maximalIdeal (Localization.AtPrime q.asIdeal))
        (Localization.AtPrime q.asIdeal) : WithBot ℕ∞) ≤
      (Module.depth (Localization.AtPrime p.asIdeal) (maximalIdeal (Localization.AtPrime p.asIdeal))
        (Localization.AtPrime p.asIdeal) : WithBot ℕ∞) +
        (topCodim (closureSingleton q) (closureSingleton p) : WithBot ℕ∞) := by
  have hs := depth_stalk_le_depth_stalk_add_topCodim (X := AlgebraicGeometry.Spec (.of A))
    (x := (id p : AlgebraicGeometry.Spec (.of A))) (y := (id q : AlgebraicGeometry.Spec (.of A))) h
  rw [depth_stalk_spec, depth_stalk_spec] at hs
  exact hs

omit [IsNoetherianRing A] in
/-- In `Spec A`, the codimension of the closed point in the closure of `𝔭` is `dim A/𝔭`. -/
theorem topCodim_closedPoint (p : PrimeSpectrum A) :
    (topCodim (closureSingleton (closedPoint A)) (closureSingleton p) : WithBot ℕ∞) =
      ringKrullDim (A ⧸ p.asIdeal) := by
  rw [topCodim_closureSingleton_eq_height_map_quotientMk p (closedPoint A)
    (le_maximalIdeal p.2.ne_top)]
  exact FlatLocalCatenary.fibre_height_eq p.asIdeal (le_maximalIdeal p.2.ne_top)

/-- The codimension-one reduction for the local rings of `A` (SGA 2 VIII.2.3, (ii) ⇒ (i), for
`Spec A` and its closed point, inside a set `Z` of primes stable under specialization): if
`depth A_𝔮 ≥ n` at every `𝔮 ∈ Z` with `dim A/𝔮 = 1`, then `depth A_𝔭 + dim A/𝔭 > n` at every
`𝔭 ∈ Z` other than `𝔪`. -/
theorem lt_depth_add_ringKrullDim_quotient (Z : Set (PrimeSpectrum A))
    (hZ : StableUnderSpecialization Z) (n : ℕ)
    (h : ∀ q ∈ Z, ringKrullDim (A ⧸ q.asIdeal) = 1 →
      (n : ℕ∞) ≤ Module.depth (Localization.AtPrime q.asIdeal)
        (maximalIdeal (Localization.AtPrime q.asIdeal)) (Localization.AtPrime q.asIdeal))
    {p : PrimeSpectrum A} (hp : p ∈ Z) (hpm : p ≠ closedPoint A) :
    ((n : ℕ∞) : WithBot ℕ∞) <
      (Module.depth (Localization.AtPrime p.asIdeal) (maximalIdeal (Localization.AtPrime p.asIdeal))
        (Localization.AtPrime p.asIdeal) : WithBot ℕ∞) + ringKrullDim (A ⧸ p.asIdeal) := by
  classical
  let d : PrimeSpectrum A → ℕ∞ := fun q => if q ∈ Z then
    Module.depth (Localization.AtPrime q.asIdeal) (maximalIdeal (Localization.AtPrime q.asIdeal))
      (Localization.AtPrime q.asIdeal) else ⊤
  have hc : ∀ q : PrimeSpectrum A, codimInClosure {closedPoint A} q =
      topCodim (closureSingleton (closedPoint A)) (closureSingleton q) := by
    intro q
    refine le_antisymm (codimInClosure_le rfl ?_) (le_iInf fun z => ?_)
    · exact specializes_iff_mem_closure.mp
        ((PrimeSpectrum.le_iff_specializes _ _).mp (le_maximalIdeal q.2.ne_top))
    · rw [show (z : PrimeSpectrum A) = closedPoint A from z.2.1]
  have hcd : ∀ q : PrimeSpectrum A,
      ((codimInClosure {closedPoint A} q : ℕ∞) : WithBot ℕ∞) = ringKrullDim (A ⧸ q.asIdeal) :=
    fun q => (hc q).symm ▸ topCodim_closedPoint A q
  have key := lt_add_codimInClosure_of_forall_codimInClosure_eq_one (Y := {closedPoint A}) d n
    (fun x y hxy _ _ => ?_) (fun y hy hcy => ?_) (x := p) hpm
  · have hdp : d p = Module.depth (Localization.AtPrime p.asIdeal)
        (maximalIdeal (Localization.AtPrime p.asIdeal)) (Localization.AtPrime p.asIdeal) := by
      simp only [d, hp, ite_true]
    rw [hdp] at key
    rw [← hcd p]
    exact_mod_cast key
  · by_cases hx : x ∈ Z
    · have hy : y ∈ Z := hZ hxy hx
      simp only [d, hx, hy, ite_true]
      exact_mod_cast depth_localization_le_depth_add_topCodim A hxy
    · simp only [d, hx, ite_false, top_add, le_top]
  · by_cases hyZ : y ∈ Z
    · simp only [d, hyZ, ite_true]
      refine h y hyZ ?_
      rw [← hcd y, hcy]
      rfl
    · simp only [d, hyZ, ite_false, le_top]

end Chain

section Finiteness

variable (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A] (t : A)

/-- [Stacks, Tag 0EFD] for `M = A/tA` and `T = {𝔪}`: if `A` has a dualizing complex and
`depth (A/tA)_𝔭 + dim A/𝔭 > s` at every prime `𝔭 ∋ t` other than `𝔪`, then `H^i_𝔪(A/tA)` is a
finite `A`-module for every `i ≤ s`. -/
theorem finite_localCohomologyModule_quotient (s : ℕ)
    (omega : DerivedCategory (ModuleCat.{u} A))
    (homega : Dualizing.IsDualizingComplex (A := A) (K := omega))
    (h : ∀ p : PrimeSpectrum A, t ∈ p.asIdeal → p ≠ closedPoint A →
      ((s : ℕ∞) : WithBot ℕ∞) <
        (Module.depth (Localization.AtPrime p.asIdeal)
            (maximalIdeal (Localization.AtPrime p.asIdeal))
            (LocalizedModule p.asIdeal.primeCompl (A ⧸ Ideal.span {t})) : WithBot ℕ∞) +
          ringKrullDim (A ⧸ p.asIdeal))
    (i : ℤ) (hi : i ≤ s) :
    Module.Finite A (Stacks.LocalCohomology.localCohomologyModule A (maximalIdeal A)
      (maximalIdeal A).fg_of_isNoetherianRing (ModuleCat.of A (A ⧸ Ideal.span {t})) i) := by
  have key := (Stacks.LocalCohomology.finite_localCohomologyWithSupportIn_iff_depth_add_dim A
    (PrimeSpectrum.zeroLocus ((maximalIdeal A : Ideal A) : Set A))
    (PrimeSpectrum.isClosed_zeroLocus _).stableUnderSpecialization s
    (A ⧸ Ideal.span {t}) omega homega).mpr ?_ i hi
  · exact (Module.finite_iff_of_moduleCat_iso
      (Stacks.LocalCohomology.localCohomologyWithSupportInIsoLocalCohomologyModule A
        (maximalIdeal A) (maximalIdeal A).fg_of_isNoetherianRing
        (ModuleCat.of A (A ⧸ Ideal.span {t})) i)).mp key
  intro p q hp hq hpq
  have hqmax : q.asIdeal = maximalIdeal A :=
    ((maximalIdeal.isMaximal A).eq_of_le q.2.ne_top ((PrimeSpectrum.mem_zeroLocus _ _).mp hq)).symm
  have hpm : p ≠ closedPoint A := by
    intro hc
    exact hp ((PrimeSpectrum.mem_zeroLocus _ _).mpr (by rw [hc]; exact le_rfl))
  set e : ℕ∞ := ((maximalIdeal A).map (Ideal.Quotient.mk p.asIdeal)).height with he
  have hdimq : ringKrullDim (Localization.AtPrime q.asIdeal ⧸
      p.asIdeal.map (algebraMap A (Localization.AtPrime q.asIdeal))) = (e : WithBot ℕ∞) := by
    rw [Stacks.AdicCompletionDimension.ringKrullDim_quotient_localizationAtPrime
      p.asIdeal q.asIdeal hpq, he]
    exact congrArg (fun J : Ideal A =>
      (((J.map (Ideal.Quotient.mk p.asIdeal)).height : ℕ∞) : WithBot ℕ∞)) hqmax
  have hdimp : (e : WithBot ℕ∞) = ringKrullDim (A ⧸ p.asIdeal) :=
    FlatLocalCatenary.fibre_height_eq p.asIdeal (le_maximalIdeal p.2.ne_top)
  rw [hdimq, ← Stacks.LocalCohomology.natCast_lt_add_iff_eint s _ e]
  by_cases htp : t ∈ p.asIdeal
  · have hp' := h p htp hpm
    rw [← hdimp, ← WithBot.coe_add] at hp'
    exact_mod_cast hp'
  · have : Subsingleton (LocalizedModule p.asIdeal.primeCompl (A ⧸ Ideal.span {t})) := by
      rw [LocalizedModule.subsingleton_iff]
      intro m
      refine ⟨t, htp, ?_⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (Ideal.span {t}) m
      change (Submodule.Quotient.mk (t • x) : A ⧸ Ideal.span {t}) = 0
      refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
      rw [smul_eq_mul]
      exact Ideal.mem_span_singleton.mpr ⟨x, rfl⟩
    rw [Module.depth_eq_top_of_subsingleton, top_add]
    exact lt_top_iff_ne_top.mpr (by simp)

omit [IsNoetherianRing A] [IsLocalRing A] in
/-- An `A`-regular element is a nonzerodivisor. -/
theorem mem_nonZeroDivisors_of_isSMulRegular {t : A} (ht : IsSMulRegular A t) :
    t ∈ nonZeroDivisors A := by
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun x hx => ht ?_, fun x hx => ht ?_⟩
  · change t * x = t * 0
    rw [hx, mul_zero]
  · change t * x = t * 0
    rw [mul_comm, hx, mul_zero]

omit [IsLocalRing A] in
/-- Dividing by an `A`-regular element `t ∈ 𝔭` lowers the depth of the local ring at `𝔭` by one:
`depth (A/tA)_𝔭 + 1 = depth A_𝔭` ([Stacks, Tag 090R]). -/
theorem depth_localizedModule_quotient_add_one {t : A} (ht : IsSMulRegular A t)
    {p : PrimeSpectrum A} (htp : t ∈ p.asIdeal) :
    Module.depth (Localization.AtPrime p.asIdeal) (maximalIdeal (Localization.AtPrime p.asIdeal))
        (LocalizedModule p.asIdeal.primeCompl (A ⧸ Ideal.span {t})) + 1 =
      Module.depth (Localization.AtPrime p.asIdeal) (maximalIdeal (Localization.AtPrime p.asIdeal))
        (Localization.AtPrime p.asIdeal) := by
  have he := Stacks.RingTheory.PrincipalDivisorDepth.depth_localizedModule_quotient_eq t p
  erw [he]
  exact (Module.depth_quotSMulTop_succ_eq_depth_and_exists_isRegular_append
    (maximalIdeal (Localization.AtPrime p.asIdeal)) (Localization.AtPrime p.asIdeal)).1 _
    ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ p.asIdeal t).mpr htp)
    (Stacks.RingTheory.PrincipalDivisorDepth.isSMulRegular_localization
      (mem_nonZeroDivisors_of_isSMulRegular A ht) p)

end Finiteness

/-- Arithmetic: from `n + 1 < (d + 1) + D` in `WithBot ℕ∞` follows `n < d + D`. -/
theorem lt_add_of_succ_lt_add_one_add {n : ℕ} {d : ℕ∞} {D : WithBot ℕ∞}
    (h : ((((n + 1 : ℕ) : ℕ∞)) : WithBot ℕ∞) < ((d + 1 : ℕ∞) : WithBot ℕ∞) + D) :
    (((n : ℕ∞)) : WithBot ℕ∞) < (d : WithBot ℕ∞) + D := by
  induction D using WithBot.recBotCoe with
  | bot => simp at h
  | coe e =>
    rw [← WithBot.coe_add] at h ⊢
    have h' := WithBot.coe_lt_coe.mp h
    refine WithBot.coe_lt_coe.mpr ?_
    induction d using ENat.recTopCoe with
    | top => simp
    | coe d =>
      induction e using ENat.recTopCoe with
      | top => simp
      | coe e =>
        norm_cast at h' ⊢
        omega

/-- Arithmetic: from `n < d + D` and `D ≤ 1` in `WithBot ℕ∞` follows `n ≤ d`. -/
theorem le_of_lt_add_of_le_one {n : ℕ} {d : ℕ∞} {D : WithBot ℕ∞}
    (h : (((n + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) < (d : WithBot ℕ∞) + D) (hD : D ≤ 1) :
    ((n + 1 : ℕ) : ℕ∞) ≤ d := by
  by_contra hcon
  have hd : d ≤ (n : ℕ∞) := by
    rw [not_le] at hcon
    exact Order.le_of_lt_add_one (by exact_mod_cast hcon)
  have h2 : (d : WithBot ℕ∞) + D ≤ (((n : ℕ∞) : WithBot ℕ∞)) + 1 :=
    add_le_add (WithBot.coe_le_coe.mpr hd) hD
  have h3 : (((n : ℕ∞) : WithBot ℕ∞)) + 1 = (((n + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    norm_cast
  exact absurd (h.trans_le (h2.trans h3.le)) (lt_irrefl _)

end SGA.SGA2.ExposeX
