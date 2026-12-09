/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeI.GModules

/-!
# SGA 3, Exposé I, 5.1–5.2: cohomology of group functors

The standard complex of a `G`-`O`-module `F` is `GModule.cochains F`, a complex of `O`-modules. The
functors `H̲ⁿ(G, -)` and `Hⁿ(G, -)` are `GModule.cohomologyPresheaf` and `GModule.cohomology`.

SGA's groups `Hⁿ(G, F)` are modules over `Γ(O)`. Here `cohomology` has values in abelian groups;
the `Γ(O)`-module structure is `groupCohomologyModule` (`CohomologyModules`).

Universes: if `C` has objects in `Type u`, morphisms in `Type v`, if `O` and `G` have values in
`Type w` and `F` in `Type t`, the complexes have values in `Type (max u v w t)`. So the statements
about the coinduced module `Hom(G, P)` as a `G`-`O`-module of the same kind as `P` are made for
modules with values in `Type (max u v w t)`, as in SGA, where the category `C` belongs to the
universe in which the functors take their values.
-/

universe t w v u

open CategoryTheory Opposite Limits

namespace SGA.SGA3.ExposeI

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ RingCat.{w}} {G : Cᵒᵖ ⥤ GrpCat.{w}}

/-- I.5.1: the standard complex of a `G`-`O`-module, as a complex of `O`-modules. -/
alias standardComplex := CategoryTheory.GModule.cochains

/-- I.5.1: the differential of the standard complex,
`∂f(g₁, …, gₙ₊₁) = g₁ f(g₂, …) + ∑ (-1)ⁱ f(…, gᵢ gᵢ₊₁, …) + (-1)ⁿ⁺¹ f(g₁, …, gₙ)`
(the last term is the term `j = n` of the sum: `Fin.contractNth` then forgets the last element). -/
theorem standardComplex_d (M : GModule.{t} O G) (n : ℕ) (S : Cᵒᵖ)
    (φ : internalMapsSubgroup (groupPower G n) M.module S) (T : Cᵒᵖ) (f : S ⟶ T)
    (g : Fin (n + 1) → G.obj T) :
    (M.cochainsD n S φ).1 T f g = g 0 • φ.1 T f (Fin.tail g) +
      ∑ j : Fin (n + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) • φ.1 T f (Fin.contractNth j (· * ·) g) := rfl

/-- I.5.1: the global sections of the standard complex are the cochains which are functorial
families of maps `G(S)ⁿ → F(S)`. -/
noncomputable def globalCochainsEquiv (M : GModule.{t} O G) (n : ℕ) :
    (internalMaps (groupPower G n) M.module).globalSectionsSubgroup ≃+
      GModule.globalMaps (groupPower G n) M.module :=
  GModule.globalMapsEquiv _ _

/-- I.5.1: `H̲ⁿ(G, F)`, an `O`-module. -/
alias cohomologyPresheaf := CategoryTheory.GModule.cohomologyPresheaf

/-- I.5.1: `Hⁿ(G, F)`, as an abelian group (its `Γ(O)`-module structure is
`groupCohomologyModule`). -/
alias cohomology := CategoryTheory.GModule.cohomology

/-- I.5.1: the cocycles of degree `0` over `S` are the invariant sections of `F` over `S`; so
`H̲⁰(G, F) = F^G`. -/
alias cocycles_zero_iff := CategoryTheory.GModule.cochainsD_zero_eq_zero_iff

/-- I.5.2.0: the coinduced `G`-`O`-module `E(P) = Hom(G, P)` of an `O`-module `P`. -/
alias coinduced := CategoryTheory.GModule.coind

/-- I.5.2.0: the morphism `ε : E(P) ⟶ P`, `φ ↦ φ(1)`. -/
alias coinducedEval := CategoryTheory.GModule.coindEvalOne

/-- I.5.2.0.2 (i): `P ↦ E(P)` is right adjoint to the forgetful functor. -/
alias forgetAdjCoinduced := CategoryTheory.GModule.forgetAdjCoind

/-- I.5.2.0.2 (i): the bijection of the adjunction is composition with `ε`. -/
theorem coinducedHomEquiv_symm_apply (M : GModule.{max u v w t} O G)
    (P : PresheafOfModules.{max u v w t} O) (ψ : M ⟶ GModule.coind.{max u v w t} G P) :
    (GModule.coindHomEquiv.{t} M P).symm ψ = ψ.hom ≫ GModule.coindEvalOne.{t} G P := rfl

/-- I.5.2.0.2 (ii): if `I` is an injective `O`-module, `E(I)` is an injective `G`-`O`-module. -/
theorem injective_coinduced (I : PresheafOfModules.{max u v w t} O) [Injective I] :
    Injective ((GModule.coindFunctor.{t} (O := O) (G := G)).obj I) :=
  Injective.injective_of_adjoint (GModule.forgetAdjCoind.{t} (O := O) (G := G)) I

/-- I.5.2.0.3: the morphism `μ_M : M ⟶ E(M)` is a monomorphism. -/
alias mono_toCoinduced := CategoryTheory.GModule.mono_coindLiftHom

/-- I.5.2.0.3: `ε_M ∘ μ_M = id`; so `M` is a direct factor of `E(M)` as an `O`-module. -/
alias toCoinduced_eval := CategoryTheory.GModule.coindLift_id_coindEvalOne

/-- I.5.2.2: `Hⁿ(G, Hom(G, P)) = 0` for `n > 0`. -/
alias isZero_cohomology_coinduced := CategoryTheory.GModule.isZero_cohomology_coind

/-- I.5.2.2: `H̲ⁿ(G, Hom(G, P)) = 0` for `n > 0`. -/
alias isZero_cohomologyPresheaf_coinduced := CategoryTheory.GModule.isZero_cohomologyPresheaf_coind

section Representable

variable [HasFiniteProducts C] {G₀ : C} (r : (groupSets G).RepresentableBy G₀)

include r in
lemma nonempty_universalPoint (n : ℕ) (U : Cᵒᵖ) : Nonempty (UniversalPoint (groupPower G n) U) :=
  ⟨UniversalPoint.ofRepresentableBy r n U⟩

/-- I.5.2.3: if `G` is representable and `C` has finite products, the functors `Hⁿ(G, -)` form a
universal (effaceable) cohomological functor. This does not need `C` to be small. -/
theorem isUniversal_cohomology :
    (GModule.cohomologyDelta.{max u v w t} (O := O) (nonempty_universalPoint r)
      terminalIsTerminal).IsUniversal :=
  GModule.isUniversal_cohomologyDelta.{t} _ _

/-- I.5.2.3: if `G` is representable and `C` has finite products, the functors `H̲ⁿ(G, -)` form a
universal (effaceable) cohomological functor. This does not need `C` to be small. -/
theorem isUniversal_cohomologyPresheaf :
    (GModule.cohomologyPresheafDelta.{max u v w t} (O := O)
      (nonempty_universalPoint r)).IsUniversal :=
  GModule.isUniversal_cohomologyPresheafDelta.{t} _

/-- I.5.2.3: if moreover there are enough injective `G`-`O`-modules, the functors `Hⁿ(G, -)` are the
derived functors of `H⁰(G, -)`. -/
noncomputable def cohomologyIsoRightDerived [EnoughInjectives (GModule.{max u v w t} O G)] (n : ℕ) :
    GModule.cohomology.{max u v w t} O G n ≅
      (GModule.cohomology.{max u v w t} O G 0).rightDerived n :=
  GModule.cohomologyIsoRightDerived.{t} (nonempty_universalPoint r) terminalIsTerminal n

/-- I.5.2.3: if moreover there are enough injective `G`-`O`-modules, the functors `H̲ⁿ(G, -)` are
the derived functors of `H̲⁰(G, -)`. -/
noncomputable def cohomologyPresheafIsoRightDerived
    [EnoughInjectives (GModule.{max u v w t} O G)] (n : ℕ) :
    GModule.cohomologyPresheaf.{max u v w t} O G n ≅
      (GModule.cohomologyPresheaf.{max u v w t} O G 0).rightDerived n :=
  GModule.cohomologyPresheafIsoRightDerived.{t} (nonempty_universalPoint r) n

end Representable

section Small

variable {C : Type u} [SmallCategory C] {O : Cᵒᵖ ⥤ RingCat.{u}} {G : Cᵒᵖ ⥤ GrpCat.{u}}
  [HasFiniteProducts C] {G₀ : C} (r : (groupSets G).RepresentableBy G₀)

/-- I.5.2.1: if `C` is small with finite products and `G` is representable, the functors `Hⁿ(G, -)`
are the derived functors of `H⁰(G, -)` on the category of `G`-`O`-modules. -/
noncomputable def cohomologyIsoRightDerivedOfSmall (n : ℕ) :
    GModule.cohomology.{u} O G n ≅ (GModule.cohomology.{u} O G 0).rightDerived n :=
  cohomologyIsoRightDerived.{u} r n

/-- I.5.2.1: if `C` is small with finite products and `G` is representable, the functors `H̲ⁿ(G, -)`
are the derived functors of `H̲⁰(G, -)` on the category of `G`-`O`-modules. -/
noncomputable def cohomologyPresheafIsoRightDerivedOfSmall (n : ℕ) :
    GModule.cohomologyPresheaf.{u} O G n ≅
      (GModule.cohomologyPresheaf.{u} O G 0).rightDerived n :=
  cohomologyPresheafIsoRightDerived.{u} r n

end Small

end SGA.SGA3.ExposeI
