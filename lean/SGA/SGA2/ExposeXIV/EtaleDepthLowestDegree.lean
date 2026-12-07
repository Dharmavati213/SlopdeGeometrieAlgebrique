/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.EtaleDepthConverse

/-!
# SGA 2, XIV.1.5: cohomology with support in the lowest degree

If a complex `K` has étale `Y`-depth `≥ n`, then `H^n_Y(X, K) = H⁰(X, ℋ^n_Y(K))`
(`supportedCohomologyEquivSections`).

Let `C` be the cone of `K → Rι_* ι^* K`. As in `EtaleDepthComplexes`, `ℋ^p_Y(K)` is `H^{p-1}(C)`, and
`H^p_Y(X, K)` is `Hom(ℤ_X[-(p-1)], C)`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite Stacks.EtaleCohomology Pretriangulated Triangulated

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeXIV

variable {X : Scheme.{u}}

/-- For a complex `C` in degrees `≥ m`, the maps from `ℤ_X[-m]` to `C` are the global sections of `H^m(C)`. -/
noncomputable def homEquivSectionsOfIsGE (C : EtaleDerived X) (m : ℤ) [hC : C.IsGE m] :
    (etaleConstantIntegers.{u, 0} X m ⟶ C) ≃
      (((DerivedCategory.homologyFunctor (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) m).obj C).obj.obj
        (op (Scheme.Etale.mk (𝟙 X)))) :=
  let A : EtaleDerived X := (DerivedCategory.singleFunctor _ 0).obj (integerSheaf X)
  let c : (C⟦m⟧)⟦-m⟧ ≅ C := (shiftFunctorCompIsoId (EtaleDerived X) m (-m) (by lia)).app C
  let e₁ : (etaleConstantIntegers.{u, 0} X m ⟶ C) ≃ (A⟦-m⟧ ⟶ (C⟦m⟧)⟦-m⟧) :=
    ((etaleConstantIntegersIsoShift.{u, 0} X m).homCongr c.symm)
  let e₂ : (A ⟶ C⟦m⟧) ≃ (A⟦-m⟧ ⟶ (C⟦m⟧)⟦-m⟧) :=
    (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor (EtaleDerived X) (-m))).homEquiv
  let e₃ : (A ⟶ C⟦m⟧) ≃ (integerSheaf X ⟶ (DerivedCategory.homologyFunctor _ m).obj C) :=
    (DerivedCategory.extSingleLinearEquivOfIsGE ℤ (integerSheaf X) C m).toEquiv
  let G := (DerivedCategory.homologyFunctor (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) m).obj C
  let e₄ : (integerSheaf X ⟶ G) ≃
      (AddCommGrpCat.of (ULift.{u + 1} ℤ) ⟶ G.obj.obj (op (Scheme.Etale.mk (𝟙 X)))) :=
    (constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u + 1} (isTerminalEtaleMkId X)).homEquiv _ G
  let e₅ : (AddCommGrpCat.of (ULift.{u + 1} ℤ) ⟶ G.obj.obj (op (Scheme.Etale.mk (𝟙 X)))) ≃
      G.obj.obj (op (Scheme.Etale.mk (𝟙 X))) :=
    { toFun ψ := ψ ⟨1⟩
      invFun a := AddCommGrpCat.ofHom ((zmultiplesHom _ a).comp
        (AddEquiv.ulift : ULift.{u + 1} ℤ ≃+ ℤ).toAddMonoidHom)
      left_inv ψ := by
        ext ⟨j⟩
        show j • ψ ⟨1⟩ = ψ ⟨j⟩
        rw [← map_zsmul]
        congr 1
        ext
        simp
      right_inv a := one_smul ℤ a }
  e₁.trans (e₂.symm.trans (e₃.trans (e₄.trans e₅)))

/-- **XIV.1.5**: if `K` has étale `Y`-depth `≥ n`, then `H^n_Y(X, K) = H⁰(X, ℋ^n_Y(K))`. Here `C` is the cone
of `K → Rι_* ι^* K`, so that `ℋ^n_Y(K) = H^{n-1}(C)` and `H^n_Y(X, K) = Hom(ℤ_X[-(n-1)], C)`.

Compared with SGA: `K` need not be bounded below. -/
noncomputable def supportedCohomologyEquivSections {U : X.Opens} {K C : EtaleDerived X} {n : ℤ}
    (hK : HasEtaleDepthComplex U K n) {v : (openDerived U).obj K ⟶ C} {w : C ⟶ K⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (openUnit U K) v w ∈ distTriang (EtaleDerived X)) :
    (etaleConstantIntegers.{u, 0} X (n - 1) ⟶ C) ≃
      (((DerivedCategory.homologyFunctor (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (n - 1)).obj
        C).obj.obj (op (Scheme.Etale.mk (𝟙 X)))) :=
  homEquivSectionsOfIsGE C (n - 1) (hC := hK v w hT)

end SGA.SGA2.ExposeXIV
