/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.DiagonalizableKernel
import SGA.Foundations.GroupScheme.DiagonalizableExact
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.Ideal.Int
import Mathlib.Data.ZMod.QuotientRing

/-!
# SGA 3, Exposé XVII, 3.12: a nontrivial diagonalizable group contains some `μ_r`

* `exists_prime_surjective_addMonoidHom`: a nonzero finitely generated commutative group has a
  quotient of prime order (from a maximal subgroup, by mathlib's `IsCoatomic` for finite modules).
* `exists_mu_closedSubgroup_diagonalizable`: **3.12**, `D_S(M)`, for `M` nonzero and finitely
  generated, has a closed subgroup `D_S(ℤ/r) = μ_r`, `r` prime, by duality (VIII 3.2 b)).

SGA states the hypothesis as "`G` is diagonalizable, of finite type and distinct from the unit
group", that is, `G = D_S(M)` with `M` finitely generated and nonzero (for `S` nonempty).
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace SGA.SGA3.ExposeXVII

/-- A nonzero finitely generated commutative group has a quotient of prime order. -/
theorem exists_prime_surjective_addMonoidHom (A : Type*) [AddCommGroup A] [AddGroup.FG A]
    [Nontrivial A] : ∃ r : ℕ, r.Prime ∧ ∃ f : A →+ ZMod r, Function.Surjective f := by
  have : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.mpr inferInstance
  obtain ⟨N, hN, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule ℤ A)).resolve_left bot_ne_top
  have := isSimpleModule_iff_isCoatom.mpr hN
  obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp this
  obtain ⟨a, rfl⟩ := (IsPrincipalIdealRing.principal I).principal
  have ha : a ≠ 0 := by
    rintro rfl
    have : (Submodule.span ℤ {(0 : ℤ)} : Ideal ℤ) = ⊥ := by simp
    rw [this] at hI
    exact Int.not_isField (Ring.isField_iff_maximal_bot.mpr hI)
  have hp : Prime a := (Ideal.span_singleton_prime ha).mp hI.isPrime
  refine ⟨a.natAbs, Int.prime_iff_natAbs_prime.mp hp, ?_⟩
  let g : A →ₗ[ℤ] ℤ ⧸ Ideal.span {a} := e.toLinearMap.comp N.mkQ
  refine ⟨(Int.quotientSpanEquivZMod a).toAddMonoidHom.comp g.toAddMonoidHom, ?_⟩
  exact (Int.quotientSpanEquivZMod a).surjective.comp
    (e.surjective.comp (Submodule.mkQ_surjective N))

/-- XVII 3.12: let `M` be a nonzero finitely generated commutative group, and `S` a scheme. There
are a prime `r` and a closed subgroup of `D_S(M)` isomorphic to `μ_r = D_S(ℤ/r)`: the map
`D_S(u) : D_S(ℤ/r) ⟶ D_S(M)` of a surjection `u : M → ℤ/r` is a closed immersion and a
homomorphism. -/
theorem exists_mu_closedSubgroup_diagonalizable (S : Scheme.{u}) (M : Type u) [CommGroup M]
    [Group.FG M] [Nontrivial M] : ∃ r : ℕ, r.Prime ∧
      ∃ v : M →* Multiplicative (ULift.{u} (ZMod r)), Function.Surjective v ∧
        IsClosedImmersion (diagonalizableMap S v).left ∧ IsMonHom (diagonalizableMap S v) := by
  obtain ⟨r, hr, f, hf⟩ := exists_prime_surjective_addMonoidHom (Additive M)
  let v : M →* Multiplicative (ULift.{u} (ZMod r)) :=
    AddMonoidHom.toMultiplicative ((AddEquiv.ulift.symm.toAddMonoidHom).comp f)
  have hv : Function.Surjective v := AddEquiv.ulift.symm.surjective.comp hf
  exact ⟨r, hr, v, hv, isClosedImmersion_diagonalizableMap S hv, inferInstance⟩

end SGA.SGA3.ExposeXVII
