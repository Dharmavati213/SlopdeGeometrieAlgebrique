/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.RingTheory.LocalCohomology.ArtinianOverLocalRing
import StacksFrontier.RingTheory.LocalCohomology.LowDegree.ExactSequence

/-!
# SGA 2, Exposé XIII, 1.1: cofiniteness of local cohomology

SGA 2 XIII.1.1 (conjecture, "second affine finiteness theorem"): for a noetherian ring `A`, an
ideal `J` and a finite `A`-module `M`, the local cohomology modules `Hⁱ_J(M)` are `J`-cofinite,
i.e. `Hom_A(A/J, Hⁱ_J(M))` is a finite `A`-module.

The conjecture is false in general (R. Hartshorne, *Affine duality and cofinite modules*, Invent.
Math. 9 (1970), §3, as the translation's footnote says); it is recorded as
`CofinitenessStatement`. It holds for `J = 𝔪` the maximal ideal of a noetherian local ring
(`finite_hom_localCohomologyModule_maximalIdeal`): `Hⁱ_𝔪(M)` is artinian ([Stacks, Tag 0DX0]),
hence has a finite-dimensional socle ([Stacks, Tag 08Z8]), and `Hom_A(A/𝔪, H)` is the socle of
`H`. The editor's footnote states this for complete `A`; completeness is not needed.

Local cohomology is that of the Stacks Project in Lean
(`Stacks.LocalCohomology.localCohomologyModule A J hJ M i`, the cohomology of the derived
local-cohomology functor of [Stacks, Tag 0A6Q]), which is SGA's `Hⁱ_J(M) = Hⁱ_{V(J)}(Spec A, M̃)`.
-/

universe u

open CategoryTheory IsLocalRing

namespace SGA.SGA2.ExposeXIII

/-- SGA 2 XIII.1.1 (conjecture; **false** in general by Hartshorne's counterexample, Invent. Math.
9 (1970), §3): for every noetherian ring `A`, ideal `J`, finite `A`-module `M` and integer `i`,
`Hom_A(A/J, Hⁱ_J(M))` is a finite `A`-module. True for `J` the maximal ideal of a local ring
(`finite_hom_localCohomologyModule_maximalIdeal`). SGA suggests, if necessary, assuming `A` a
quotient of a regular ring; that is not part of this statement. -/
def CofinitenessStatement : Prop :=
  ∀ (A : Type u) [CommRing A] [IsNoetherianRing A] (J : Ideal A) (M : ModuleCat.{u} A)
    [Module.Finite A M] (i : ℤ),
    Module.Finite A (A ⧸ J →ₗ[A]
      Stacks.LocalCohomology.localCohomologyModule A J J.fg_of_isNoetherianRing M i)

/-- A linear map out of `A/J` is determined by the image of `1`. -/
private lemma eq_of_apply_one {A : Type u} [CommRing A] {J : Ideal A} {H : Type*}
    [AddCommGroup H] [Module A H] {φ ψ : A ⧸ J →ₗ[A] H} (h : φ 1 = ψ 1) : φ = ψ := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have ha : (Ideal.Quotient.mk J a : A ⧸ J) = a • (1 : A ⧸ J) := by
    rw [Algebra.smul_def, mul_one]
    rfl
  rw [ha, map_smul, map_smul, h]

/-- `Hom_A(A/𝔪, H)` is a finite `A`-module when `H` is an artinian module over a noetherian local
ring: evaluation at `1` embeds it in the socle of `H`, which is finite-dimensional over the
residue field ([Stacks, Tag 08Z8]). -/
theorem finite_hom_of_isArtinian (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (H : Type u) [AddCommGroup H] [Module A H] [IsArtinian A H] :
    Module.Finite A (A ⧸ maximalIdeal A →ₗ[A] H) := by
  have hsoc := ((Dualizing.isArtinian_iff_powerTorsion_and_finiteSocle A H).1
    inferInstance).2
  let S := Submodule.torsionBySet A H (maximalIdeal A : Set A)
  have hS : Module.IsTorsionBySet A S (maximalIdeal A : Set A) :=
    Submodule.torsionBySet_isTorsionBySet _
  let : Module (ResidueField A) S := hS.module
  have : Module.Finite (ResidueField A) S := hsoc
  have : IsScalarTower A (ResidueField A) S := Module.IsTorsionBySet.isScalarTower hS
  have : Module.Finite A (ResidueField A) :=
    Module.Finite.of_surjective (Algebra.linearMap A (ResidueField A))
      (Ideal.Quotient.mk_surjective)
  have : Module.Finite A S := Module.Finite.trans (ResidueField A) S
  let ev : (A ⧸ maximalIdeal A →ₗ[A] H) →ₗ[A] S :=
    { toFun := fun φ => ⟨φ 1, (Submodule.mem_torsionBySet_iff _ _).2 fun ⟨a, ha⟩ => by
        change a • φ 1 = 0
        rw [← map_smul, Algebra.smul_def, mul_one]
        change φ (Ideal.Quotient.mk _ a) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]⟩
      map_add' := fun φ ψ => rfl
      map_smul' := fun a φ => rfl }
  refine Module.Finite.of_injective ev fun φ ψ h => eq_of_apply_one ?_
  exact congrArg Subtype.val h

/-- XIII.1.1 for `J = 𝔪`: let `A` be a noetherian local ring with maximal ideal `𝔪` and `M` a
finite `A`-module. Then `Hom_A(A/𝔪, Hⁱ_𝔪(M))` is a finite `A`-module for every `i`: `Hⁱ_𝔪(M)` is
`𝔪`-cofinite ([Stacks, Tag 0DX0], [Stacks, Tag 08Z8]).

Compared with SGA: the special case `J = 𝔪` of the conjecture (which is false in general);
`A` need not be complete. -/
theorem finite_hom_localCohomologyModule_maximalIdeal (A : Type u) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (M : ModuleCat.{u} A) [Module.Finite A M] (i : ℤ) :
    Module.Finite A (A ⧸ maximalIdeal A →ₗ[A]
      Stacks.LocalCohomology.localCohomologyModule A (maximalIdeal A)
        (maximalIdeal A).fg_of_isNoetherianRing M i) := by
  have : IsArtinian A (Stacks.LocalCohomology.localCohomologyModule A (maximalIdeal A)
      (maximalIdeal A).fg_of_isNoetherianRing M i) :=
    Stacks.LocalCohomology.isArtinian_localCohomology_maximalIdeal A M i
  exact finite_hom_of_isArtinian A _

end SGA.SGA2.ExposeXIII
