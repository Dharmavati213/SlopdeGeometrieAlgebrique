/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.Homology.DerivedComplete.CompleteAdic
import StacksFrontier.Homology.DerivedComplete.PseudoCoherentComplete
import StacksFrontier.RingTheory.Dualizing.TorsionComplete.Equivalence
import StacksFrontier.RingTheory.LocalCohomology.LowDegree.ExactSequence

/-!
# SGA 2, XIII.1.2 (i): affine duality

Let `A` be a ring that is complete for the `J`-adic topology. SGA takes a complex `L` of free modules of finite type
and looks at `D_J(L) = Hom_J(L, C(A))`, where `C(A)` is an injective resolution of `A`. With `P = Hom(L, A)`, this is the
local cohomology complex `RΓ_J(P)`. Conjecture 1.2 (i) says that `D_J` is fully faithful. It is true:

* `bijective_localCohomologyDerived_map`: `Hom(P, Q) → Hom(RΓ_J(P), RΓ_J(Q))` is bijective for `P` and `Q` derived complete;
* `bijective_localCohomologyDerived_map_of_free`: so it is bijective for complexes of free modules of finite type.

Conjecture 1.2 (ii) says that the groups `Hⁱ(D_J(L))` are `J`-cofinite. This is like XIII.1.1, which is false
(`not_cofinitenessStatement`). But the ring of that counterexample is not complete, as 1.2 asks. So (ii) is not disproved here.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeXIII

attribute [local instance] Dualizing.hasProductsOfShape_nat_derivedCategory

variable (A : Type u) [CommRing A] (J : Ideal A) (hJ : J.FG)

/-- Local cohomology is fully faithful on derived complete complexes. (Stacks 0A6X.) -/
theorem bijective_localCohomologyDerived_map {P Q : DerivedCategory (ModuleCat.{u} A)}
    (hP : IsDerivedComplete J P) (hQ : IsDerivedComplete J Q) :
    Function.Bijective
      ((Stacks.LocalCohomology.localCohomologyDerived A J hJ).map : (P ⟶ Q) → _) := by
  let E := Dualizing.torsionCompleteEquivalence.{u, u} A J hJ
  let F := (Dualizing.derivedCompleteProperty.{u, u} A J).ι ⋙ Dualizing.localCohomologyFunctor A J hJ
  have hfull : F.Full := Functor.Full.of_iso E.2.2
  have hfaith : F.Faithful := Functor.Faithful.of_iso E.2.2
  let G := F ⋙ (Dualizing.derivedPowerTorsionProperty.{u, u} A J hJ).ι
  let hG : G.FullyFaithful := Functor.FullyFaithful.ofFullyFaithful G
  let P' : Dualizing.DerivedCompleteDerivedCategory.{u, u} A J := ⟨P, hP⟩
  let Q' : Dualizing.DerivedCompleteDerivedCategory.{u, u} A J := ⟨Q, hQ⟩
  have h1 := hG.map_bijective P' Q'
  have h2 := ((Dualizing.derivedCompleteProperty.{u, u} A J).fullyFaithfulι).map_bijective P' Q'
  exact (Function.Bijective.of_comp_iff _ h2).mp h1

/-- A bounded above complex of free modules of finite type is derived complete, if `A` is `J`-adically complete. -/
theorem isDerivedComplete_of_free [IsAdicComplete J A] (P : CochainComplex (ModuleCat.{u} A) ℤ)
    (b : ℤ) [P.IsStrictlyLE b] (hP : ∀ i, Module.Finite A (P.X i) ∧ Module.Free A (P.X i)) :
    IsDerivedComplete J (DerivedCategory.Q.obj P) :=
  isDerivedComplete_of_isPseudoCoherent A J
    ((isDerivedCompleteModule_of_isAdicComplete_and_adicCompletion_surjective A J A).1 inferInstance)
    _ ⟨P, ⟨⟨b, inferInstance⟩, hP⟩, ⟨Iso.refl _⟩⟩

/-- XIII.1.2 (i), which SGA states as a conjecture. Let `A` be complete for the `J`-adic topology, and let `P` and `Q` be bounded
above complexes of free modules of finite type. Then `Hom(P, Q) → Hom(RΓ_J(P), RΓ_J(Q))` is bijective.

Compared with SGA: `P` and `Q` are the duals `Hom(L, A)` of SGA's complexes, so the functor is covariant; that
`Hom_J(L, C(A))` is `RΓ_J(P)` is not proved here. The maps are taken in the derived category. `A` need not be regular; `J` is of finite
type. -/
theorem bijective_localCohomologyDerived_map_of_free [IsAdicComplete J A]
    (P Q : CochainComplex (ModuleCat.{u} A) ℤ) (b c : ℤ) [P.IsStrictlyLE b] [Q.IsStrictlyLE c]
    (hP : ∀ i, Module.Finite A (P.X i) ∧ Module.Free A (P.X i))
    (hQ : ∀ i, Module.Finite A (Q.X i) ∧ Module.Free A (Q.X i)) :
    Function.Bijective ((Stacks.LocalCohomology.localCohomologyDerived A J hJ).map :
      (DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj Q) → _) :=
  bijective_localCohomologyDerived_map A J hJ (isDerivedComplete_of_free A J P b hP)
    (isDerivedComplete_of_free A J Q c hQ)

end SGA.SGA2.ExposeXIII
