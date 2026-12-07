/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXVI.SmoothBaseChange

/-!
# SGA 4, Exposé XVI, 1.6, for any scheme

Let `k ⊂ K` be separably closed fields, and `X` any scheme over `k`. The cohomology of a torsion complex
on `X`, with orders invertible in `k`, is the cohomology of its inverse image on `X_K`
(`bijective_etaleCohomology_of_isSepClosed`). The file `SmoothBaseChange` has this for `X` quasi-compact
and quasi-separated.
-/

universe u v v' w w'

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA4.ExposeXVI

/-- If the unit of an adjunction `L ⊣ R` at `B` is an isomorphism, then `L` gives a bijection from the maps
`A → B` to the maps `L A → L B`. -/
theorem bijective_map_of_isIso_unit {C : Type w} [Category.{v} C] {D : Type w'} [Category.{v'} D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (A B : C) (h : IsIso (adj.unit.app B)) :
    Function.Bijective (fun φ : A ⟶ B => L.map φ) := by
  have key : ∀ φ : A ⟶ B, adj.homEquiv A (L.obj B) (L.map φ) = φ ≫ adj.unit.app B := fun φ => by
    rw [adj.homEquiv_unit]
    exact (adj.unit.naturality φ).symm
  constructor
  · intro φ ψ hφψ
    have h₁ : φ ≫ adj.unit.app B = ψ ≫ adj.unit.app B := by
      rw [← key, ← key]
      exact congrArg _ hφψ
    exact (cancel_mono _).1 h₁
  · intro ψ
    refine ⟨adj.homEquiv A (L.obj B) ψ ≫ inv (adj.unit.app B), ?_⟩
    refine (adj.homEquiv A (L.obj B)).injective ?_
    rw [key, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

attribute [local instance] HasDerivedCategory.standard

/-- XVI.1.6, abelian case, for any scheme: let `K/k` be an extension of separably closed fields, `X` a
scheme over `k`, `p : X_K ⟶ X` its base change, and `E ∈ D⁺(X_ét)` whose cohomology sheaves are torsion of
orders invertible in `k`. Then for every `q` the restriction map `H^q(X, E) → H^q(X_K, E|X_K)` is
bijective. Here `H^q(X, E)` is `Hom_{D⁺}(ℤ[-q], E)`; SGA has a sheaf in place of the complex `E`. The
identification of `Hom_{D⁺}(ℤ[-q], F[0])` with `Sheaf.H F q` is not formalized here. -/
theorem bijective_etaleCohomology_of_isSepClosed {k K : Type u} [Field k] [Field K]
    [Algebra k K] [IsSepClosed k] [IsSepClosed K] {X XK : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (p : XK ⟶ X) (fK : XK ⟶ Spec (.of K))
    (sq : IsPullback p fK f (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (E : DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}))
    (hE : ∀ q : ℤ, Stacks.EtaleCohomology.HasTorsionOrdersInvertibleOn (Spec (.of k))
      ((DerivedCategory.Plus.homologyFunctor (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
        q).obj E))
    (q : ℤ) :
    Function.Bijective
      (fun φ : (DerivedCategory.Plus.singleFunctor _ (-q)).obj
          (Stacks.EtaleCohomology.constantZ X) ⟶ E ↦
        (Stacks.EtaleCohomology.singleConstantZPullbackIso p (-q)).hom ≫
          (Stacks.EtaleCohomology.smallEtalePullbackAb p).rightDerivedFunctorPlus.map φ) := by
  have h := isIso_derivedUnit_baseChange_of_isSepClosed f p fK sq E hE
  have hb := bijective_map_of_isIso_unit
    (Stacks.EtaleCohomology.smallEtaleAdjunctionAb p).rightDerivedFunctorPlus
    ((DerivedCategory.Plus.singleFunctor _ (-q)).obj (Stacks.EtaleCohomology.constantZ X)) E h
  have hi : Function.Bijective (fun ψ : (Stacks.EtaleCohomology.smallEtalePullbackAb
      p).rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor _ (-q)).obj
        (Stacks.EtaleCohomology.constantZ X)) ⟶
      (Stacks.EtaleCohomology.smallEtalePullbackAb p).rightDerivedFunctorPlus.obj E =>
      (Stacks.EtaleCohomology.singleConstantZPullbackIso p (-q)).hom ≫ ψ) := by
    refine ⟨fun a b hab => (cancel_epi _).1 hab, fun b =>
      ⟨(Stacks.EtaleCohomology.singleConstantZPullbackIso p (-q)).inv ≫ b, ?_⟩⟩
    exact Iso.hom_inv_id_assoc _ _
  exact hi.comp hb

end SGA.SGA4.ExposeXVI
