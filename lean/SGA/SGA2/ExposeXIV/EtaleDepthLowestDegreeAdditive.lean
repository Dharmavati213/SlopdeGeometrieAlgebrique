/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.EtaleDepthLowestDegree
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# SGA 2, XIV.1.5: the isomorphism of groups

`EtaleDepthLowestDegree` gives XIV.1.5 as a bijection `H^n_Y(X, K) = H⁰(X, ℋ^n_Y(K))`. Here we show that it is an
isomorphism of groups (`supportedCohomologyAddEquivSections`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite Stacks.EtaleCohomology Pretriangulated Triangulated

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeXIV

variable {X : Scheme.{u}}

theorem homEquivSectionsOfIsGE_add (C : EtaleDerived X) (m : ℤ) [hC : C.IsGE m]
    (x y : etaleConstantIntegers.{u, 0} X m ⟶ C) :
    homEquivSectionsOfIsGE C m (x + y) = homEquivSectionsOfIsGE C m x + homEquivSectionsOfIsGE C m y := by
  let A : EtaleDerived X := (DerivedCategory.singleFunctor _ 0).obj (integerSheaf X)
  let c : (C⟦m⟧)⟦-m⟧ ≅ C := (shiftFunctorCompIsoId (EtaleDerived X) m (-m) (by lia)).app C
  let e₁ : (etaleConstantIntegers.{u, 0} X m ⟶ C) ≃ (A⟦-m⟧ ⟶ (C⟦m⟧)⟦-m⟧) :=
    ((etaleConstantIntegersIsoShift.{u, 0} X m).homCongr c.symm)
  let e₂ : (A ⟶ C⟦m⟧) ≃ (A⟦-m⟧ ⟶ (C⟦m⟧)⟦-m⟧) :=
    (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor (EtaleDerived X) (-m))).homEquiv
  let e₃ := DerivedCategory.extSingleLinearEquivOfIsGE ℤ (integerSheaf X) C m
  let G := (DerivedCategory.homologyFunctor (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) m).obj C
  let adj := constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u + 1} (isTerminalEtaleMkId X)
  have h₁ : e₁ (x + y) = e₁ x + e₁ y := by
    change (etaleConstantIntegersIsoShift.{u, 0} X m).inv ≫ (x + y) ≫ c.inv =
      (etaleConstantIntegersIsoShift.{u, 0} X m).inv ≫ x ≫ c.inv +
        (etaleConstantIntegersIsoShift.{u, 0} X m).inv ≫ y ≫ c.inv
    rw [Preadditive.add_comp, Preadditive.comp_add]
  have h₂ (a b : A⟦-m⟧ ⟶ (C⟦m⟧)⟦-m⟧) : e₂.symm (a + b) = e₂.symm a + e₂.symm b := by
    refine e₂.injective ?_
    rw [e₂.apply_symm_apply]
    have h₃ : e₂ (e₂.symm a + e₂.symm b) = e₂ (e₂.symm a) + e₂ (e₂.symm b) :=
      (shiftFunctor (EtaleDerived X) (-m)).map_add
    rw [h₃, e₂.apply_symm_apply, e₂.apply_symm_apply]
  have h₄ (a b : integerSheaf X ⟶ G) : adj.homEquiv _ G (a + b) = adj.homEquiv _ G a + adj.homEquiv _ G b := by
    rw [adj.homEquiv_unit, adj.homEquiv_unit, adj.homEquiv_unit]
    have h₅ : ((sheafSections X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj (op (Scheme.Etale.mk (𝟙 X)))).map (a + b) =
        ((sheafSections X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj (op (Scheme.Etale.mk (𝟙 X)))).map a +
          ((sheafSections X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj (op (Scheme.Etale.mk (𝟙 X)))).map b := rfl
    rw [h₅, Preadditive.comp_add]
  change (adj.homEquiv _ G (e₃ (e₂.symm (e₁ (x + y))))) ⟨1⟩ =
    (adj.homEquiv _ G (e₃ (e₂.symm (e₁ x)))) ⟨1⟩ + (adj.homEquiv _ G (e₃ (e₂.symm (e₁ y)))) ⟨1⟩
  rw [h₁, h₂, map_add, h₄]
  rfl

/-- **XIV.1.5**: if `K` has étale `Y`-depth `≥ n`, then `H^n_Y(X, K) = H⁰(X, ℋ^n_Y(K))`, as groups. Here `C` is the cone of
`K → Rι_* ι^* K`, so that `ℋ^n_Y(K) = H^{n-1}(C)` and `H^n_Y(X, K) = Hom(ℤ_X[-(n-1)], C)`.

Compared with SGA: `K` need not be bounded below. -/
noncomputable def supportedCohomologyAddEquivSections {U : X.Opens} {K C : EtaleDerived X} {n : ℤ}
    (hK : HasEtaleDepthComplex U K n) {v : (openDerived U).obj K ⟶ C} {w : C ⟶ K⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (openUnit U K) v w ∈ distTriang (EtaleDerived X)) :
    (etaleConstantIntegers.{u, 0} X (n - 1) ⟶ C) ≃+
      (((DerivedCategory.homologyFunctor (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (n - 1)).obj
        C).obj.obj (op (Scheme.Etale.mk (𝟙 X)))) :=
  { supportedCohomologyEquivSections hK hT with
    map_add' := fun x y ↦ homEquivSectionsOfIsGE_add C (n - 1) (hC := hK v w hT) x y }

end SGA.SGA2.ExposeXIV
