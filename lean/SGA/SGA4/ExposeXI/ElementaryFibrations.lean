/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.ElementaryFibration
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.ElementaryFibrationNeighbourhoodExists

/-!
# SGA 4 XI §3: elementary fibrations and good neighbourhoods

SGA 4 XI 3.1: a morphism `f : X ⟶ S` is an *elementary fibration* if it extends to
`f̄ : X̄ ⟶ S` with `X ⊆ X̄` open, fibrewise dense, such that `f̄` is smooth and projective with
geometrically irreducible fibres of dimension `1`, and the complement `Y = X̄ ∖ X` (reduced) is
finite étale over `S` with nonempty fibres. XI 3.2: an `S`-scheme `X` is a *good neighbourhood*
relative to `S` if there is a tower `X = X_n → X_{n-1} → ⋯ → X_0 = S` of elementary fibrations.
XI 3.3: over an algebraically closed field `k`, every rational point of a smooth `k`-scheme has
an open neighbourhood which is a good neighbourhood relative to `Spec k`.

Formalized:

* XI 3.1 is Stacks' `AlgebraicGeometry.IsElementaryFibration` (`isElementaryFibration_iff`
  records its content);
* XI 3.2 is `IsGoodNeighbourhood` below (a tower of elementary fibrations ending in an
  isomorphism);
* XI 3.3, one step of the tower (`exists_isElementaryFibration_neighbourhood`): a closed point of
  a smooth irreducible `k`-scheme of dimension `d ≥ 1` (`k` algebraically closed) has an open
  neighbourhood which is an elementary fibration over an affine irreducible `k`-scheme smooth of
  dimension `d - 1` (Stacks' `existsElementaryFibrationNeighbourhood`).

Missing: XI 3.3 as stated (the induction on the dimension, which needs the restriction of an
elementary fibration to an open subscheme of its base and the passage from a smooth `k`-scheme to
its irreducible components); XI 2.1; §4 (comparison with classical cohomology, see
`SGA.SGA1.ExposeXII` for 4.3 (i)–(ii)).
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace SGA.SGA4.ExposeXI

/-- XI.3.1 (Stacks' `IsElementaryFibration`): `f : U ⟶ S` is an elementary fibration if and only
if there are an open immersion `j : U ⟶ X̄` and `f̄ : X̄ ⟶ S` with `j ≫ f̄ = f`, `f̄` smooth of
relative dimension `1`, projective, with geometrically irreducible fibres, and a reduced closed
subscheme `Z` of `X̄` with support `X̄ ∖ j(U)` which is finite, étale and surjective over `S`.
Exact: SGA's condition that `U` be dense in each fibre of `f̄` follows, the fibres of `f̄` being
irreducible curves and those of `Z` finite. -/
theorem isElementaryFibration_iff {U S : Scheme.{u}} (f : U ⟶ S) :
    IsElementaryFibration f ↔ ∃ (Xbar Z : Scheme.{u}) (j : U ⟶ Xbar) (fbar : Xbar ⟶ S)
      (i : Z ⟶ Xbar),
      IsOpenImmersion j ∧ j ≫ fbar = f ∧ SmoothOfRelativeDimension 1 fbar ∧
        IsProjectiveMorphism fbar ∧ GeometricallyIrreducible fbar ∧ IsClosedImmersion i ∧
        IsReduced Z ∧ Set.range i.base = (Set.range j.base)ᶜ ∧ IsFinite (i ≫ fbar) ∧
        Etale (i ≫ fbar) ∧ Surjective (i ≫ fbar) :=
  ⟨fun h ↦ h.exists_compactification, fun h ↦ ⟨h⟩⟩

/-- XI.3.2: `f : X ⟶ S` exhibits `X` as a *good neighbourhood* relative to `S`: `f` is a
composite `X = X_n → X_{n-1} → ⋯ → X_1 → X_0 ≅ S` of elementary fibrations `X_i → X_{i-1}`
followed by an isomorphism. SGA takes `X_0 = S`; allowing an isomorphism makes the notion
invariant under isomorphism of `S`-schemes. -/
inductive IsGoodNeighbourhood : {X S : Scheme.{u}} → (X ⟶ S) → Prop
  | ofIsIso {X S : Scheme.{u}} (f : X ⟶ S) [IsIso f] : IsGoodNeighbourhood f
  | comp {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S) :
      IsElementaryFibration f → IsGoodNeighbourhood g → IsGoodNeighbourhood (f ≫ g)

/-- An elementary fibration is a good neighbourhood (a tower of length one). -/
theorem IsGoodNeighbourhood.of_isElementaryFibration {X S : Scheme.{u}} {f : X ⟶ S}
    (hf : IsElementaryFibration f) : IsGoodNeighbourhood f := by
  simpa using IsGoodNeighbourhood.comp f (𝟙 S) hf (.ofIsIso (𝟙 S))

/-- XI.3.3, one step of the tower (Stacks' `existsElementaryFibrationNeighbourhood`): let `k` be
algebraically closed, `X` an irreducible `k`-scheme smooth of relative dimension `d ≥ 1` and `x`
a closed point of `X`. Then `x` has an open neighbourhood `U` with an elementary fibration
`f : U ⟶ S` over an affine irreducible `k`-scheme `S` smooth of relative dimension `d - 1`,
compatible with the structure morphisms. Iterating it gives XI 3.3 as stated (not formalized). -/
theorem exists_isElementaryFibration_neighbourhood (k : Type u) [Field k] [IsAlgClosed k]
    (X : Scheme.{u}) (p : X ⟶ Spec (.of k)) (d : ℕ) [SmoothOfRelativeDimension d p]
    [IrreducibleSpace X] (hd : 1 ≤ d) (x : X) (hx : IsClosed ({x} : Set X)) :
    ∃ (U : X.Opens) (S : Scheme.{u}) (q : S ⟶ Spec (.of k)) (f : U.toScheme ⟶ S),
      x ∈ U ∧ IsElementaryFibration f ∧ SmoothOfRelativeDimension (d - 1) q ∧
        IsAffine S ∧ IrreducibleSpace S ∧ f ≫ q = U.ι ≫ p :=
  Stacks.EtaleCohomology.existsElementaryFibrationNeighbourhood k X p d hd x hx

end SGA.SGA4.ExposeXI
