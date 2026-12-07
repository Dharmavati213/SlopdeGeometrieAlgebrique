/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.PurityRegularMorphism
import StacksFrontier.RingTheory.GRing.FormallySmoothCompletion
import StacksFrontier.RingTheory.Flat.NormalFibres
import StacksFrontier.RingTheory.IntegrallyClosed.Stability

/-!
# Formally smooth algebras over a noetherian ring

Let `O → C` be a formally smooth map of noetherian rings (for the discrete topologies). At a
prime `P` of `C` over `p` of `O`, the local homomorphism `O_p → C_P` is formally smooth, hence
formally smooth for the `𝔪`-adic topology, hence flat with geometrically regular closed fibre
(Stacks 07NQ, `(3) ⇒ (1)`). If `O` is normal, so is `C` (Stacks 0C22: the fibres are formally
smooth over fields, hence regular). Finally, if `t ∈ P` has a nonzero differential at `P`, the
closed fibre at `P` has dimension `≥ 1`.

This is how the regularity of `X'₁ = X₁[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)` over `S` enters SGA 1 XIII.5.5:
`𝒪^{sh}_{X,x̄}[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)` is formally étale over a polynomial ring over `𝒪_{S,s}`.

## Main results

* `Algebra.FormallySmooth.formallySmoothNAdic_algebraMap`: formal smoothness for the discrete
  topology implies formal smoothness for every adic topology.
* `Algebra.FormallySmooth.flat_and_isGeometricallyRegular`,
  `Algebra.FormallySmooth.flat_and_isGeometricallyRegular_atPrime`: Stacks 07NQ, `(3) ⇒ (1)`.
* `Algebra.FormallySmooth.isNormalRing`: a noetherian ring formally smooth over a noetherian
  normal ring is normal (Stacks 0C22 and 033C).
* `Algebra.FormallySmooth.one_le_ringKrullDim_closedFibre_atPrime`: the closed fibre at `P`
  has dimension `≥ 1` if some `t ∈ P` has `1 ⊗ dt ≠ 0` in `κ(P) ⊗ Ω_{C/O}`.

## References

* [Stacks Project, Tag 07NQ](https://stacks.math.columbia.edu/tag/07NQ)
* [Stacks Project, Tag 0C22](https://stacks.math.columbia.edu/tag/0C22)
* EGA 0_IV 19.7.1, EGA IV 6.5.4.
-/

universe u

open IsLocalRing
open scoped TensorProduct

namespace Algebra.FormallySmooth

/-- Formal smoothness for the discrete topology implies formal smoothness for the `I`-adic
topology, for any ideal `I`. -/
theorem formallySmoothNAdic_algebraMap {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FormallySmooth R S] (I : Ideal S) :
    (algebraMap R S).FormallySmoothNAdic.{u} I := by
  intro T _ J hJ f ψ hψ _
  let : Algebra R T := f.toAlgebra
  let ψ' : S →ₐ[R] T ⧸ J := { ψ with commutes' := fun r ↦ RingHom.congr_fun hψ r }
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_lift J ⟨2, hJ⟩ ψ'
  exact ⟨g.toRingHom, congrArg AlgHom.toRingHom hg, RingHom.ext g.commutes⟩

/-- Stacks 07NQ, `(3) ⇒ (1)`, for the discrete topology: a local homomorphism of noetherian
local rings which is formally smooth is flat, with geometrically regular closed fibre. -/
theorem flat_and_isGeometricallyRegular {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A]
    [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] [Algebra.FormallySmooth A B] :
    Module.Flat A B ∧
      Algebra.IsGeometricallyRegular (ResidueField A) (ResidueField A ⊗[A] B) := by
  have e : (algebraMap A B).toAlgebra = ‹Algebra A B› := Algebra.algebra_ext _ _ fun _ ↦ rfl
  have key : ∀ I J : Algebra A B, I = J →
      (letI := I; Module.Flat A B ∧
          Algebra.IsGeometricallyRegular (ResidueField A) (ResidueField A ⊗[A] B)) →
      (letI := J; Module.Flat A B ∧
        Algebra.IsGeometricallyRegular (ResidueField A) (ResidueField A ⊗[A] B)) := by
    rintro I J rfl h
    exact h
  exact key _ _ e (((flat_geometricallyRegular_specialFiber_formallySmooth_tfae
    (algebraMap A B)).out 3 1).mp (formallySmoothNAdic_algebraMap (maximalIdeal B)))

variable {O C : Type u} [CommRing O] [CommRing C] [IsNoetherianRing O] [IsNoetherianRing C]
  [Algebra O C] [Algebra.FormallySmooth O C]

omit [IsNoetherianRing O] [IsNoetherianRing C] in
/-- For `C` formally smooth over `O`, the local homomorphism `O_p → C_P` at a prime `P` of `C`
over `p` is formally smooth. -/
theorem localization_atPrime (P : Ideal C) [P.IsPrime] :
    letI := Localization.AtPrime.algebraOfLiesOver (P.under O) P
    Algebra.FormallySmooth (Localization.AtPrime (P.under O)) (Localization.AtPrime P) := by
  let _ := Localization.AtPrime.algebraOfLiesOver (P.under O) P
  have : Algebra.FormallySmooth O (Localization.AtPrime P) := inferInstance
  exact .localization_base (P.under O).primeCompl

/-- Stacks 07NQ, `(3) ⇒ (1)`, at a prime: if `C` is formally smooth over `O` (both noetherian),
then for every prime `P` of `C` over `p`, `O_p → C_P` is flat with geometrically regular closed
fibre. -/
theorem flat_and_isGeometricallyRegular_atPrime (P : Ideal C) [P.IsPrime] :
    letI := Localization.AtPrime.algebraOfLiesOver (P.under O) P
    Module.Flat (Localization.AtPrime (P.under O)) (Localization.AtPrime P) ∧
      Algebra.IsGeometricallyRegular (ResidueField (Localization.AtPrime (P.under O)))
        (ResidueField (Localization.AtPrime (P.under O)) ⊗[Localization.AtPrime (P.under O)]
          Localization.AtPrime P) := by
  let _ := Localization.AtPrime.algebraOfLiesOver (P.under O) P
  have : IsLocalHom (algebraMap (Localization.AtPrime (P.under O)) (Localization.AtPrime P)) :=
    inferInstanceAs (IsLocalHom (Localization.localRingHom (P.under O) P (algebraMap O C)
      Ideal.LiesOver.over))
  have := localization_atPrime (O := O) P
  exact flat_and_isGeometricallyRegular

/-- Stacks 0C22 for formally smooth algebras (EGA IV 17.5.7): a noetherian ring formally smooth
over a noetherian normal ring is normal. At a prime `P` over `p`, `O_p → C_P` is flat (07NQ) and
its fibres are noetherian and formally smooth over fields, hence regular, hence normal. -/
theorem isNormalRing (hO : IsNormalRing O) : IsNormalRing C := by
  intro P _
  let _ := Localization.AtPrime.algebraOfLiesOver (P.under O) P
  obtain ⟨hflat, -⟩ := flat_and_isGeometricallyRegular_atPrime (O := O) P
  have := localization_atPrime (O := O) P
  have hfib (q : Ideal (Localization.AtPrime (P.under O))) [q.IsPrime] :
      IsNormalRing (q.Fiber (Localization.AtPrime P)) := by
    have : IsNoetherianRing (q.Fiber (Localization.AtPrime P)) :=
      q.isNoetherianRing_fiber (Localization.AtPrime P)
    have : IsRegularRing (q.Fiber (Localization.AtPrime P)) :=
      isRegularRing_of_formallySmooth_field q.ResidueField _
    exact main_theorem0567 _
  have hOp := hO.isLocalization (P.under O).primeCompl (Localization.AtPrime (P.under O))
  exact (isNormalRing_of_flat_of_isNormalRing_fiber hOp hfib).of_isLocalRing

/-- A noetherian local ring formally smooth over a noetherian normal ring is a normal domain. -/
theorem isDomain_and_isIntegrallyClosed [IsLocalRing C] (hO : IsNormalRing O) :
    IsDomain C ∧ IsIntegrallyClosed C :=
  (isNormalRing (O := O) (C := C) hO).of_isLocalRing

omit [IsNoetherianRing O] [IsNoetherianRing C] [Algebra.FormallySmooth O C] in
/-- If `t ∈ P` and `1 ⊗ dt ≠ 0` in `κ(P) ⊗_C Ω_{C/O}`, then no `u * t` with `u ∉ P` lies in
`p C`, `p = P ∩ O`. -/
theorem mul_notMem_map_under_of_tmul_D_ne_zero (P : Ideal C) [P.IsPrime] {t : C} (ht : t ∈ P)
    (hd : (1 : P.ResidueField) ⊗ₜ[C] KaehlerDifferential.D O C t ≠ 0) {u : C} (hu : u ∉ P) :
    u * t ∉ (P.under O).map (algebraMap O C) := by
  let δ : C → P.ResidueField ⊗[C] Ω[C⁄O] :=
    fun c ↦ (1 : P.ResidueField) ⊗ₜ[C] KaehlerDifferential.D O C c
  have hmul (a b : C) : δ (a * b) =
      algebraMap C P.ResidueField a • δ b + algebraMap C P.ResidueField b • δ a := by
    simp only [δ, Derivation.leibniz, TensorProduct.tmul_add, TensorProduct.tmul_smul,
      algebraMap_smul]
  have hP (a : C) (ha : a ∈ P) : algebraMap C P.ResidueField a = 0 :=
    Ideal.algebraMap_residueField_eq_zero.mpr ha
  have hle : (P.under O).map (algebraMap O C) ≤ P := Ideal.map_comap_le
  have hzero : ∀ x ∈ (P.under O).map (algebraMap O C), δ x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨π, -, rfl⟩ := hx
      simp [δ]
    | zero => simp [δ]
    | add x y _ _ hx hy => simp only [δ, map_add, TensorProduct.tmul_add] at hx hy ⊢; rw [hx, hy,
        add_zero]
    | smul c x hxI hx =>
      rw [smul_eq_mul, hmul, hx, hP x (hle hxI), smul_zero, zero_smul, add_zero]
  intro hut
  have h := hzero _ hut
  rw [hmul, hP t ht, zero_smul, add_zero, smul_eq_zero] at h
  rcases h with h | h
  · exact hu (Ideal.algebraMap_residueField_eq_zero.mp h)
  · exact hd h

/-- The fibre dimension at a prime containing a coordinate: let `C` be formally smooth over
`O` (both noetherian), `P` a prime of `C` over `p` and `t ∈ P` with `1 ⊗ dt ≠ 0` in
`κ(P) ⊗_C Ω_{C/O}`. Then the closed fibre `κ(p) ⊗ C_P` of `O_p → C_P` has dimension `≥ 1`: it is
a regular local ring (07NQ), hence a domain, in which the image of `t` is a nonzero element of
the maximal ideal. -/
theorem one_le_ringKrullDim_closedFibre_atPrime (P : Ideal C) [P.IsPrime] {t : C} (ht : t ∈ P)
    (hd : (1 : P.ResidueField) ⊗ₜ[C] KaehlerDifferential.D O C t ≠ 0) :
    letI := Localization.AtPrime.algebraOfLiesOver (P.under O) P
    1 ≤ ringKrullDim (ResidueField (Localization.AtPrime (P.under O)) ⊗[Localization.AtPrime
      (P.under O)] Localization.AtPrime P) := by
  let _ := Localization.AtPrime.algebraOfLiesOver (P.under O) P
  set Op := Localization.AtPrime (P.under O)
  set CP := Localization.AtPrime P
  have : IsLocalHom (algebraMap Op CP) :=
    inferInstanceAs (IsLocalHom (Localization.localRingHom (P.under O) P (algebraMap O C)
      Ideal.LiesOver.over))
  obtain ⟨-, hreg⟩ := flat_and_isGeometricallyRegular_atPrime (O := O) P
  -- the closed fibre `Q = C_P / 𝔪_{O_p} C_P` is a regular local ring, hence a domain
  let e := ClosedFibre.ringEquivTensorProduct Op CP
  have : IsRegularRing (ClosedFibre Op CP) :=
    have := Algebra.IsGeometricallyRegular.isRegularRing (ResidueField Op)
      (ResidueField Op ⊗[Op] CP)
    IsRegularRing.of_ringEquiv e.symm
  have : IsRegularLocalRing (ClosedFibre Op CP) :=
    IsRegularLocalRing.of_isRegularRing_of_isLocalRing _
  have : IsDomain (ClosedFibre Op CP) := IsRegularLocalRing.isDomain _
  rw [← ringKrullDim_eq_of_ringEquiv e]
  -- the image of `t` is nonzero
  have hJ : (maximalIdeal Op).map (algebraMap Op CP) =
      ((P.under O).map (algebraMap O C)).map (algebraMap C CP) := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (P.under O) Op, Ideal.map_map, Ideal.map_map,
      ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]
  set J := (maximalIdeal Op).map (algebraMap Op CP)
  have ht0 : Ideal.Quotient.mk J (algebraMap C CP t) ≠ 0 := by
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem, hJ,
      IsLocalization.mem_map_algebraMap_iff P.primeCompl]
    rintro ⟨⟨⟨a, ha⟩, ⟨s, hs⟩⟩, h⟩
    rw [← map_mul] at h
    obtain ⟨⟨c, hc⟩, hcs⟩ := (IsLocalization.eq_iff_exists P.primeCompl CP).mp h
    refine mul_notMem_map_under_of_tmul_D_ne_zero P ht hd (u := c * s)
      (P.primeCompl.mul_mem hc hs) ?_
    have : c * s * t = c * a := by rw [← hcs]; ring
    rw [this]
    exact Ideal.mul_mem_left _ _ ha
  have htm : Ideal.Quotient.mk J (algebraMap C CP t) ∈ maximalIdeal (ClosedFibre Op CP) := by
    rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective]
    refine Ideal.mem_map_of_mem _ ?_
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P CP]
    exact Ideal.mem_map_of_mem _ ht
  refine Order.one_le_krullDim_iff.mpr ⟨⟨⊥, Ideal.isPrime_bot⟩,
    ⟨maximalIdeal _, (maximalIdeal.isMaximal _).isPrime⟩, ?_⟩
  refine lt_of_le_of_ne bot_le fun h ↦ ht0 ?_
  have h' : (⊥ : Ideal (ClosedFibre Op CP)) = maximalIdeal _ :=
    congrArg PrimeSpectrum.asIdeal h
  rw [← h'] at htm
  exact htm

end Algebra.FormallySmooth
