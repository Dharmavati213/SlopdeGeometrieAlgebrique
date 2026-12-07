/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXI.Parafactorial
import StacksFrontier.AlgebraicGeometry.PicardGroup.PuncturedSpectrumRegular
import StacksFrontier.AlgebraicGeometry.PuncturedSpectrumPicard.CompleteIntersectionPicardTrivial
import StacksFrontier.AlgebraicGeometry.PicardGroup.OpenUFD
import StacksFrontier.AlgebraicGeometry.Properties.NormalDepthTwo
import StacksFrontier.RingTheory.RegularLocalRing.DepthBound
import StacksFrontier.RingTheory.Serre.Criterion
import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.FirstChernClassBijective
import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.CodimensionTwoOpen

/-!
# SGA 2, Exposé XI, 3.7.1–3.15: factorial and parafactorial local rings

SGA 2 XI.3.7.1–3.10 compare the Picard group with the divisor class group `Cl` of a noetherian
normal scheme: `lim Pic(U_i) ≅ Cl(X)` for a filter base of opens with complements of codimension
`≥ 2` and factorial local rings in their intersection (3.7.1, 3.8), whence a local criterion for
factoriality (3.9, 3.10): a noetherian local ring of dimension `≥ 2` is factorial iff its
localizations at the other primes are factorial and it is parafactorial. XI.3.11 is Serre's
criterion for normality, XI.3.13 lists parafactorial rings (regular of dimension `≥ 2`, complete
intersections of dimension `≥ 4`) and XI.3.14 deduces Samuel's conjecture.

"Factorial" is `IsDomain A ∧ UniqueFactorizationMonoid A`; `Cl` is the Weil divisor class group of
the Stacks Project in Lean (`AlgebraicGeometry.weilDivisorClassGroup`, defined for integral
schemes) and `Pic → Cl` its first Chern class (`AlgebraicGeometry.picardToWeilDivisorClassGroup`,
[Stacks, Tag 0BE7]).

## Main results

* `bijective_picardToWeilDivisorClassGroup_of_codim_two`, `weilDivisorClassEquivOfCodimTwo`:
  XI.3.8 for integral `X` ([Stacks, Tag 0BE9] and the codimension-two restriction of `Cl`).
* `isDomain_and_isIntegrallyClosed_atPrime_iff`: XI.3.11 ([Stacks, Tag 031S]).
* `uniqueFactorizationMonoid_of_isRegularLocalRing`, `isParafactorial_of_isRegularLocalRing`:
  XI.3.13 (i) ([Stacks, Tags 0AG0, 0F2H]).
* `isParafactorial_of_isCompleteIntersectionRing`: XI.3.13 (ii) ([Stacks, Tag 0F2I]).
* `isParafactorial_of_uniqueFactorizationMonoid`, `uniqueFactorizationMonoid_localization`:
  XI.3.10, (i) ⇒ (ii).
* `FactorialCriterionStatement` (XI.3.10), `FactorialPuncturedStatement` (XI.3.9),
  `ClassGroupColimitStatement` (XI.3.7.1), `SamuelStatement` (XI.3.14) and
  `DeterminantStatement` (XI.3.15) are statements; `samuelStatement_of_factorialCriterion`
  proves XI.3.14 from XI.3.10 and the permanence of complete intersections under localization
  (SGA's proof).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace

namespace SGA.SGA2.ExposeXI

/-! ### XI.3.7.1–XI.3.9: `Pic` and `Cl` -/

section ClassGroup

attribute [local instance] schemePicardGroupAddCommGroup

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- XI.3.8: let `X` be a locally noetherian integral scheme and `U ⊆ X` an open whose complement
has codimension `≥ 2`, such that `𝒪_{X,x}` is factorial for every `x ∈ U`. Then
`Pic(U) → Cl(U)` is an isomorphism ([Stacks, Tag 0BE9]); and `Cl(U) ≅ Cl(X)` is
`weilDivisorClassEquivOfCodimTwo`.

Compared with SGA: `X` is integral (SGA: noetherian and normal); `Y = X ∖ U`. -/
theorem bijective_picardToWeilDivisorClassGroup_of_codim_two (U : X.Opens) [Nonempty U]
    (hfac : ∀ x : X, x ∈ U → UniqueFactorizationMonoid (X.presheaf.stalk x)) :
    Function.Bijective (picardToWeilDivisorClassGroup U.toScheme) := by
  refine picardToWeilDivisorClassGroup_bijective_of_forall_uniqueFactorizationMonoid _ fun x ↦ ?_
  have := hfac x.1 x.2
  exact (U.stalkIso x).symm.commRingCatIsoToRingEquiv.toMulEquiv.uniqueFactorizationMonoid
    inferInstance

/-- XI.3.8, the isomorphism `Cl(X) ≅ Cl(X ∖ Y)` for `Y` of codimension `≥ 2` in a locally
noetherian integral scheme. -/
noncomputable def weilDivisorClassEquivOfCodimTwo (U : X.Opens) [Nonempty U]
    (hU : ∀ x : X, x ∉ U → (2 : ℕ∞) ≤ codimension (IrreducibleCloseds.closureSingleton x)) :
    weilDivisorClassGroup X ≃+ weilDivisorClassGroup U.toScheme :=
  haveI := isDominant_opensι U
  weilDivisorClassRestrictEquiv U hU

end ClassGroup

/-! ### XI.3.11: Serre's criterion -/

/-- XI.3.11 (Serre's criterion for normality), in the form of [Stacks, Tag 031S]: a noetherian
ring `R` is normal (every `R_𝔭` is an integrally closed domain) if and only if `R_𝔭` is regular
for `ht 𝔭 ≤ 1` and `depth R_𝔭 ≥ min(2, dim R_𝔭)` for every `𝔭`.

Compared with SGA: SGA states it for a local ring, with condition (i) "`A_𝔭` normal for
`dim A_𝔭 ≤ 1`", which is equivalent to "`A_𝔭` regular" (a normal local ring of dimension `≤ 1`
is a field or a discrete valuation ring). -/
theorem isDomain_and_isIntegrallyClosed_atPrime_iff {R : Type*} [CommRing R]
    [IsNoetherianRing R] :
    (∀ (p : Ideal R) [p.IsPrime],
        IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p)) ↔
      (∀ (p : Ideal R) [p.IsPrime], p.height ≤ 1 →
          IsRegularLocalRing (Localization.AtPrime p)) ∧
        ∀ (p : Ideal R) [p.IsPrime],
          min 2 (ringKrullDim (Localization.AtPrime p)) ≤
            (Module.depth (Localization.AtPrime p) (maximalIdeal (Localization.AtPrime p))
              (Localization.AtPrime p) : WithBot ℕ∞) :=
  isDomain_and_isIntegrallyClosed_atPrime_iff_isRegularLocalRing_and_min_two_le_depth

/-! ### XI.3.13: parafactorial rings -/

/-- XI.3.13 (i), first assertion (Auslander–Buchsbaum, [Stacks, Tag 0AG0]): a regular local ring
is factorial. -/
theorem uniqueFactorizationMonoid_of_isRegularLocalRing (A : Type u) [CommRing A]
    [IsRegularLocalRing A] : UniqueFactorizationMonoid A :=
  IsRegularLocalRing.uniqueFactorizationMonoid A

/-- XI.3.13 (i), second assertion: a regular local ring of dimension `≥ 2` is parafactorial
(`depth A = dim A ≥ 2`, and `Pic(U) = 0` by [Stacks, Tag 0F2H]). -/
theorem isParafactorial_of_isRegularLocalRing (A : Type u) [CommRing A] [IsRegularLocalRing A]
    (hdim : 2 ≤ ringKrullDim A) : IsParafactorial A :=
  isParafactorial_of_depth A (IsRegularLocalRing.two_le_depth_of_two_le_ringKrullDim A hdim)
    (Stacks.PicardUFD.subsingleton_picardGroup_puncturedSpectrum A)

open Stacks.PuncturedSpectrumPicard in
/-- XI.3.13 (ii): a noetherian local ring of dimension `≥ 4` which is a complete intersection is
parafactorial (`depth A = dim A ≥ 4` and `Pic(U) = 0` by [Stacks, Tag 0F2I]).

Compared with SGA: "complete intersection" is the Stacks Project's notion
(`LocalCompleteIntersection.IsCompleteIntersectionRing`, Tag 09Q3: the completion is a regular
local ring modulo a regular sequence), which SGA's complete intersections `R/(t₁, …, t_k)`, `R`
regular local, satisfy (not formalized here). -/
theorem isParafactorial_of_isCompleteIntersectionRing (A : Type u) [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A]
    (hA : LocalCompleteIntersection.IsCompleteIntersectionRing A) (hdim : 4 ≤ ringKrullDim A) :
    IsParafactorial A := by
  have hCM := isMaximalCohenMacaulay_of_isCompleteIntersectionRing A hA
  refine isParafactorial_of_depth A ?_
    (subsingleton_picardGroup_puncturedSpectrum_of_completeIntersection A hA hdim)
  have h : ((2 : ℕ∞) : WithBot ℕ∞) ≤ (Module.depth A (maximalIdeal A) A : WithBot ℕ∞) := by
    rw [hCM]
    exact le_trans (by norm_num) hdim
  exact_mod_cast h

/-! ### XI.3.10 -/

section Criterion

variable (A : Type u) [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]

omit [IsDomain A] [IsLocalRing A] [IsNoetherianRing A] in
/-- XI.3.10, (i) ⇒ (ii) a): the localizations of a factorial ring are factorial. -/
theorem uniqueFactorizationMonoid_localization [UniqueFactorizationMonoid A] (p : Ideal A)
    [p.IsPrime] : UniqueFactorizationMonoid (Localization.AtPrime p) :=
  inferInstance

/-- XI.3.10, (i) ⇒ (ii) b): a factorial noetherian local ring of dimension `≥ 2` is
parafactorial: it is normal, hence of depth `≥ 2` (XI.3.11), and every open of `Spec A`, in
particular the punctured spectrum, has trivial Picard group ([Stacks, Tag 0BDA]). -/
theorem isParafactorial_of_uniqueFactorizationMonoid [UniqueFactorizationMonoid A]
    (hdim : 2 ≤ ringKrullDim A) : IsParafactorial A :=
  isParafactorial_of_depth A (Stacks.NormalDepth.two_le_depth_of_isIntegrallyClosed A hdim)
    (Stacks.PicardUFD.subsingleton_picardGroup_open_spectrum A _)

end Criterion

/-- SGA 2 XI.3.10 (statement): a noetherian local ring `A` of dimension `≥ 2` is factorial if and
only if (a) `A_𝔭` is factorial for every prime `𝔭 ≠ 𝔪` and (b) `A` is parafactorial. "⇒" is
`uniqueFactorizationMonoid_localization` and `isParafactorial_of_uniqueFactorizationMonoid`; "⇐"
(via Serre's criterion and XI.3.9) is not formalized. -/
def FactorialCriterionStatement : Prop :=
  ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A], 2 ≤ ringKrullDim A →
    ((IsDomain A ∧ UniqueFactorizationMonoid A) ↔
      ((∀ (p : Ideal A) [p.IsPrime], p ≠ maximalIdeal A →
          IsDomain (Localization.AtPrime p) ∧ UniqueFactorizationMonoid (Localization.AtPrime p)) ∧
        IsParafactorial A))

/-- SGA 2 XI.3.9 (statement): a noetherian normal local domain `A` is factorial if and only if the
punctured spectrum `U` has trivial Picard group and `A_𝔭` is factorial for every prime
`𝔭 ≠ 𝔪`. -/
def FactorialPuncturedStatement : Prop :=
  ∀ (A : Type u) [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    [IsIntegrallyClosed A],
    UniqueFactorizationMonoid A ↔
      (Subsingleton (Stacks.puncturedSpectrum A).toScheme.picardGroup ∧
        ∀ (p : Ideal A) [p.IsPrime], p ≠ maximalIdeal A →
          UniqueFactorizationMonoid (Localization.AtPrime p))

/-- SGA 2 XI.3.7.1 (statement), for integral schemes: let `X` be a noetherian normal integral
scheme and `(U_i)` a filter base of opens whose complements have codimension `≥ 2`, such that
`𝒪_{X,x}` is factorial for every `x` in all the `U_i`. Then `lim_i Pic(U_i) → Cl(X)` is an
isomorphism; stated elementwise: every `Pic(U_i) → Cl(U_i) ≅ Cl(X)` is injective, and every class
of `Cl(X)` comes from some `Pic(U_i)` (`Cl(U_i) ≅ Cl(X)` is `weilDivisorClassEquivOfCodimTwo`). -/
def ClassGroupColimitStatement : Prop :=
  ∀ (X : Scheme.{u}) [IsIntegral X] [IsNoetherian X] [IsNormal X] (ι : Type u) [Nonempty ι]
    (U : ι → X.Opens) [∀ i, Nonempty (U i)], Directed (· ≥ ·) U →
    ∀ (hU : ∀ i, ∀ x : X, x ∉ U i → (2 : ℕ∞) ≤ codimension (IrreducibleCloseds.closureSingleton x)),
    (∀ x : X, (∀ i, x ∈ U i) → UniqueFactorizationMonoid (X.presheaf.stalk x)) →
      (∀ i, Function.Injective (picardToWeilDivisorClassGroup (U i).toScheme)) ∧
        ∀ c : weilDivisorClassGroup X, ∃ i, ∃ L,
          picardToWeilDivisorClassGroup (U i).toScheme L = weilDivisorClassEquivOfCodimTwo (U i)
            (hU i) c

/-! ### XI.3.14–XI.3.15 -/

/-- SGA 2 XI.3.14, Samuel's conjecture (statement): a noetherian local ring `A` which is a complete
intersection and is factorial in codimension `≤ 3` (`A_𝔭` factorial whenever `dim A_𝔭 ≤ 3`) is
factorial. "Complete intersection" is the Stacks Project's notion (Tag 09Q3). -/
def SamuelStatement : Prop :=
  ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
    LocalCompleteIntersection.IsCompleteIntersectionRing A →
    (∀ (p : Ideal A) [p.IsPrime], ringKrullDim (Localization.AtPrime p) ≤ 3 →
      IsDomain (Localization.AtPrime p) ∧ UniqueFactorizationMonoid (Localization.AtPrime p)) →
    IsDomain A ∧ UniqueFactorizationMonoid A

section Samuel

/-- Factoriality transported along a ring isomorphism. -/
theorem factorial_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (h : IsDomain R ∧ UniqueFactorizationMonoid R) : IsDomain S ∧ UniqueFactorizationMonoid S :=
  have := h.1
  ⟨MulEquiv.isDomain R e.symm.toMulEquiv, e.toMulEquiv.uniqueFactorizationMonoid h.2⟩

/-- A local ring is its own localization at its maximal ideal. -/
noncomputable def ringEquivLocalizationMaximalIdeal (A : Type*) [CommRing A] [IsLocalRing A] :
    A ≃+* Localization.AtPrime (maximalIdeal A) :=
  (IsLocalization.atUnits A (maximalIdeal A).primeCompl fun _ hx ↦
    (IsLocalRing.notMem_maximalIdeal.1 hx)).toRingEquiv

private lemma exists_natCast_ge_ringKrullDim (A : Type*) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] : ∃ n : ℕ, ringKrullDim A ≤ n := by
  rw [← maximalIdeal_height_eq_ringKrullDim]
  have h : (maximalIdeal A).height ≠ ⊤ := Ideal.height_ne_top_of_isPrime
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h
  exact ⟨n, by rw [← hn]; rfl⟩

private lemma four_le_of_not_le_three (A : Type*) [CommRing A] [IsLocalRing A]
    (h : ¬ ringKrullDim A ≤ 3) : 4 ≤ ringKrullDim A := by
  rw [← maximalIdeal_height_eq_ringKrullDim] at h ⊢
  have h' : (3 : ℕ∞) < (maximalIdeal A).height := by
    by_contra hc
    exact h (WithBot.coe_le_coe.2 (not_lt.1 hc))
  exact WithBot.coe_le_coe.2 (Order.add_one_le_of_lt h' : (4 : ℕ∞) ≤ _)

private lemma exists_lt_ringKrullDim_localization_le (A : Type*) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (p : Ideal A) [p.IsPrime] (hp : p ≠ maximalIdeal A) (n : ℕ)
    (hn : ringKrullDim A ≤ n) : ∃ m < n, ringKrullDim (Localization.AtPrime p) ≤ m := by
  have hlt : p.height < (maximalIdeal A).height := Ideal.height_strict_mono_of_isPrime
    (lt_of_le_of_ne (le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)) hp)
  rw [← maximalIdeal_height_eq_ringKrullDim] at hn
  have hn' : (maximalIdeal A).height ≤ n := by exact_mod_cast hn
  have hpn : p.height < n := hlt.trans_le hn'
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := Nat.exists_eq_add_one.2 (by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at hpn
    · exact h)
  refine ⟨k, by omega, ?_⟩
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p]
  have : p.height ≤ k := Order.le_of_lt_add_one (by exact_mod_cast hpn)
  exact_mod_cast this

/-- XI.3.14 (Samuel's conjecture) from XI.3.10, by SGA's proof: induction on `dim A`; for
`dim A ≥ 4` the localizations at the other primes are factorial by induction and `A` is
parafactorial by XI.3.13 (ii), hence factorial by XI.3.10. Besides XI.3.10 the proof uses that a
localization of a complete intersection is one (for SGA's complete intersections `R/(t)`, `R`
regular, this is immediate; for the Stacks Project's notion it is Avramov's theorem, not
formalized). -/
theorem samuelStatement_of_factorialCriterion (h310 : FactorialCriterionStatement.{u})
    (hloc : ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
      LocalCompleteIntersection.IsCompleteIntersectionRing A → ∀ (p : Ideal A) [p.IsPrime],
        LocalCompleteIntersection.IsCompleteIntersectionRing (Localization.AtPrime p)) :
    SamuelStatement.{u} := by
  suffices key : ∀ n : ℕ, ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
      ringKrullDim A ≤ n → LocalCompleteIntersection.IsCompleteIntersectionRing A →
      (∀ (p : Ideal A) [p.IsPrime], ringKrullDim (Localization.AtPrime p) ≤ 3 →
        IsDomain (Localization.AtPrime p) ∧ UniqueFactorizationMonoid (Localization.AtPrime p)) →
      IsDomain A ∧ UniqueFactorizationMonoid A by
    intro A _ _ _ hci hfac
    obtain ⟨n, hn⟩ := exists_natCast_ge_ringKrullDim A
    exact key n A hn hci hfac
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A _ _ _ hn hci hfac
  by_cases h3 : ringKrullDim A ≤ 3
  · have := hfac (maximalIdeal A)
      (by rwa [← ringKrullDim_eq_of_ringEquiv (ringEquivLocalizationMaximalIdeal A)])
    exact factorial_of_ringEquiv (ringEquivLocalizationMaximalIdeal A).symm this
  · have h4 := four_le_of_not_le_three A h3
    refine (h310 A (le_trans (by norm_num) h4)).2
      ⟨fun p _ hp ↦ ?_, isParafactorial_of_isCompleteIntersectionRing A hci h4⟩
    obtain ⟨m, hm, hdim⟩ := exists_lt_ringKrullDim_localization_le A p hp n hn
    refine ih m hm (Localization.AtPrime p) hdim (hloc A hci p) fun Q _ hQ ↦ ?_
    let e := IsLocalization.localizationLocalizationAtPrimeIsoLocalization p.primeCompl Q
    have hq := hfac (Q.comap (algebraMap A (Localization.AtPrime p)))
      (by rwa [ringKrullDim_eq_of_ringEquiv e.toRingEquiv])
    exact factorial_of_ringEquiv e.toRingEquiv hq

end Samuel

/-- SGA 2 XI.3.15 (statement): on a ringed space, a locally free module `ℒ` of finite type with a
finite resolution by free modules of finite type has trivial determinant. Stated for an
invertible module on a scheme (the case SGA uses, `det ℒ = ℒ`): if `ℒ` has a finite resolution
by free modules of finite type `0 → ℒ_n → ⋯ → ℒ_1 → ℒ → 0` (an exact sequence of composable
arrows, zero at both ends), then `ℒ ≅ 𝒪_X`. -/
def DeterminantStatement : Prop :=
  ∀ (X : Scheme.{u}) (L : X.Modules), Stacks.Ample.IsInvertibleModule X L →
    ∀ (n : ℕ) (F : ComposableArrows X.Modules (n + 2)), F.Exact → IsZero (F.obj 0) →
      IsZero (F.obj (Fin.last _)) →
      (∀ i : Fin (n + 3), 0 < i.val → i.val ≤ n →
        ∃ r : ℕ, Nonempty (F.obj i ≅ SheafOfModules.free (ULift.{u} (Fin r)))) →
      Nonempty (F.obj ⟨n + 1, by omega⟩ ≅ L) → Nonempty (L ≅ X.unitModule)

end SGA.SGA2.ExposeXI
