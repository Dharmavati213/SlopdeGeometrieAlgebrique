/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXIV.CartanStrictlyNilpotent
import SGA.SGA3.ExposeXIV.StrictlyLocallyNilpotent
import SGA.Foundations.CommAlg.FreeAway


/-!
# SGA 3, Exposé XIV, 2.2: SGA's definition of "strictly locally nilpotent"

`StrictlyLocallyNilpotent` defines a finite projective Lie algebra `L` over `A` to be strictly
locally nilpotent when its localization at every prime is strictly nilpotent. SGA asks instead that
on every open set where `L` has constant rank `r`, its Killing polynomial be `t ^ r`. The condition
is local, and the basic open sets `D(f)` over which `L` is free cover `Spec A`, so SGA's condition
is: on every `D(f)` over which `L` is free, the Killing polynomial is `t ^ rank`.
`isStrictlyLocallyNilpotent_iff_forall_away` proves that the two agree.

* From `D(f)` to the primes: `L` is free over some `D(f) ∋ p` (`SGA.Foundations.exists_free_away`),
  and strict nilpotence is stable under base change (`IsStrictlyNilpotent.baseChange`), here along
  `A_f → A_p` (`awayToAtPrime`).
* From the primes to `D(f)`: the Killing polynomial over `A_f` becomes `t ^ rank` in every `A_p`,
  `f ∉ p`, and an element of `A_f` that vanishes in all these `A_p` is zero
  (`eq_zero_of_awayToAtPrime`).
-/

universe u

open TensorProduct Polynomial

namespace SGA.SGA3.ExposeXIV


section Away

variable {A : Type u} [CommRing A]

/-- For `f ∉ p`, the map `A_f → A_p`. -/
noncomputable abbrev awayToAtPrime (f : A) (p : Ideal A) [p.IsPrime] (hf : f ∉ p) :
    Localization.Away f →+* Localization.AtPrime p :=
  IsLocalization.Away.lift f (IsLocalization.AtPrime.isUnit_to_map_iff _ p f |>.2 hf)

lemma awayToAtPrime_algebraMap (f : A) (p : Ideal A) [p.IsPrime] (hf : f ∉ p) (a : A) :
    awayToAtPrime f p hf (algebraMap A (Localization.Away f) a) =
      algebraMap A (Localization.AtPrime p) a :=
  IsLocalization.Away.lift_eq _ _ a

/-- An element of `A_f` which vanishes in every `A_p`, `f ∉ p`, is zero. -/
lemma eq_zero_of_awayToAtPrime (f : A) (x : Localization.Away f)
    (h : ∀ (p : Ideal A) [p.IsPrime] (hf : f ∉ p), awayToAtPrime f p hf x = 0) : x = 0 := by
  by_contra hx
  let I : Ideal (Localization.Away f) :=
    LinearMap.ker (LinearMap.toSpanSingleton (Localization.Away f) _ x)
  have hI : I ≠ ⊤ := fun htop ↦ hx (by
    have : (1 : Localization.Away f) ∈ I := htop ▸ Submodule.mem_top
    rwa [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, one_smul] at this)
  obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal _ hI
  set p : Ideal A := q.comap (algebraMap A (Localization.Away f))
  have hfp : f ∉ p := fun hmem ↦ hq.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem
    (IsLocalization.Away.algebraMap_isUnit f))
  obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, hxa⟩ := IsLocalization.surj (Submonoid.powers f) x
  simp only at hxa
  have ha : algebraMap A (Localization.AtPrime p) a = 0 := by
    rw [← IsLocalization.Away.lift_eq (S := Localization.Away f) f
      (IsLocalization.AtPrime.isUnit_to_map_iff _ p f |>.2 hfp),
      ← hxa, map_mul]
    change awayToAtPrime f p hfp x * _ = 0
    rw [h p hfp, zero_mul]
  obtain ⟨⟨s, hs⟩, hsa⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl _ a).1 ha
  apply hs
  change algebraMap A (Localization.Away f) s ∈ q
  apply hle
  rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hu : IsUnit (algebraMap A (Localization.Away f) (f ^ k)) :=
    IsLocalization.map_units _ (⟨f ^ k, k, rfl⟩ : Submonoid.powers f)
  apply hu.mul_left_injective
  dsimp only
  rw [zero_mul, mul_assoc, hxa, ← map_mul, show s * a = 0 from hsa, map_zero]

end Away


section Equiv

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Strict nilpotence (2.2) is stable under base change. -/
lemma IsStrictlyNilpotent.baseChange {R L : Type u} [CommRing R] [LieRing L] [LieAlgebra R L]
    [Module.Free R L] [Module.Finite R L] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : Module.Basis ι R L} (h : IsStrictlyNilpotent b) (R' : Type u) [CommRing R']
    [Algebra R R'] : IsStrictlyNilpotent (Algebra.TensorProduct.basis R' b) := by
  rcases subsingleton_or_nontrivial R' with hR' | hR'
  · exact Subsingleton.elim (α := Polynomial (MvPolynomial ι R')) _ _
  have : Nontrivial R := (algebraMap R R').domain_nontrivial
  have h' : (LieModule.toEnd R L L).toLinearMap.polyCharpoly b = X ^ Module.finrank R L := h
  change (LieModule.toEnd R' (R' ⊗[R] L) (R' ⊗[R] L)).toLinearMap.polyCharpoly _ =
    X ^ Module.finrank R' (R' ⊗[R] L)
  rw [polyCharpoly_toEnd_baseChange, h', Polynomial.map_pow, Polynomial.map_X,
    Module.finrank_baseChange]

variable {A : Type u} [CommRing A] {L : Type u} [LieRing L] [LieAlgebra A L]
  [Module.Finite A L] [Module.Projective A L]

/-- **XIV 2.2**, SGA's definition: a finite projective Lie algebra is strictly locally nilpotent
(at the primes) if and only if, on every basic open set `D(f)` over which it is free, its Killing
polynomial is `t ^ rank`. (SGA asks this on the open sets where the rank is constant; the condition
is local, and the basic open sets over which `L` is free cover `Spec A`.) -/
theorem isStrictlyLocallyNilpotent_iff_forall_away :
    IsStrictlyLocallyNilpotent A L ↔
      ∀ (f : A) (_ : Module.Free (Localization.Away f) (Localization.Away f ⊗[A] L)),
        letI := Classical.decEq (Module.Free.ChooseBasisIndex (Localization.Away f)
          (Localization.Away f ⊗[A] L))
        IsStrictlyNilpotent (Module.Free.chooseBasis (Localization.Away f)
          (Localization.Away f ⊗[A] L)) := by
  classical
  constructor
  · intro h f _
    set B := Localization.Away f
    set bf := Module.Free.chooseBasis B (B ⊗[A] L)
    rcases subsingleton_or_nontrivial B with hB | hB
    · exact Subsingleton.elim (α := Polynomial (MvPolynomial _ B)) _ _
    set P := (LieModule.toEnd B (B ⊗[A] L) (B ⊗[A] L)).toLinearMap.polyCharpoly bf
    change P = X ^ Module.finrank B (B ⊗[A] L)
    have hdeg : P.natDegree = Module.finrank B (B ⊗[A] L) := LinearMap.polyCharpoly_natDegree _ _
    rw [← hdeg]
    refine eq_X_pow_of_monic_of_coeff_eq_zero (LinearMap.polyCharpoly_monic _ _) fun k hk ↦ ?_
    refine MvPolynomial.ext _ _ fun m ↦ ?_
    rw [MvPolynomial.coeff_zero]
    refine eq_zero_of_awayToAtPrime f _ fun p _ hfp ↦ ?_
    set C := Localization.AtPrime p
    let : Algebra B C := (awayToAtPrime f p hfp).toAlgebra
    have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun a ↦
      (awayToAtPrime_algebraMap f p hfp a).symm
    have hC : IsStrictlyNilpotent (Algebra.TensorProduct.basis C bf) :=
      (h p).of_lieEquiv (cancelBaseChangeLieEquiv A B C L).symm _
    have hC' : P.map (MvPolynomial.map (algebraMap B C)) = X ^ Module.finrank B (B ⊗[A] L) := by
      have := hC
      change (LieModule.toEnd C (C ⊗[B] (B ⊗[A] L)) (C ⊗[B] (B ⊗[A] L))).toLinearMap.polyCharpoly
        _ = X ^ Module.finrank C (C ⊗[B] (B ⊗[A] L)) at this
      rwa [polyCharpoly_toEnd_baseChange, Module.finrank_baseChange] at this
    have := congrArg (fun Q ↦ (Q.coeff k).coeff m) hC'
    simp only [Polynomial.coeff_map, MvPolynomial.coeff_map, coeff_X_pow] at this
    rw [ite_eq_right_iff.2 fun h ↦ absurd h (by omega), MvPolynomial.coeff_zero] at this
    exact this
  · intro h p _
    obtain ⟨f, hf, hfree⟩ := SGA.Foundations.exists_free_away (M := L) ⟨p, inferInstance⟩
    set B := Localization.Away f
    set C := Localization.AtPrime p
    let : Algebra B C := (awayToAtPrime f p hf).toAlgebra
    have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun a ↦
      (awayToAtPrime_algebraMap f p hf a).symm
    exact ((h f hfree).baseChange C).of_lieEquiv (cancelBaseChangeLieEquiv A B C L) _

end Equiv

end SGA.SGA3.ExposeXIV
