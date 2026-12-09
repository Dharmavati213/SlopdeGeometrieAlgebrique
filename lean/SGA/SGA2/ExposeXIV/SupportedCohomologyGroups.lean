/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.SupportedCohomologySheaves
import SGA.SGA2.ExposeXIV.EtaleDepthConverse
import SGA.Foundations.Triangulated.HomologicalVanishing

/-!
# SGA 2, XIV.1 and XIV.4.1: the groups `H^i_Y(X, K)` and depth

Let `U` be an open subset of `X` with complement `Y`. The group `H^i_Y(X, K)` is `H^i(X, RΓ_Y K)`, the
`i`-th cohomology group of `RΓ_Y K` (`supportedDerived`).

* `forall_subsingleton_etaleDerivedCohomology_iff`: the long exact sequence of the groups `H^i(X, -)` along a
  distinguished triangle `A ⟶ B ⟶ C ⟶ A[1]`, in the form "`H^i(X, A) = 0` for `i < n` if and only if
  `H^i(X, B) ⟶ H^i(X, C)` is bijective for `i < n - 1` and injective for `i = n - 1`".
* `forall_subsingleton_supported_iff`: `H^i_Y(X, K) = 0` for `i < n` if and only if the restriction
  `H^i(X, K) ⟶ H^i(U, K)` is bijective for `i < n - 1` and injective for `i = n - 1`.
* `hasEtaleDepthComplex_iff_forall_subsingleton`: for `K` bounded below, `K` has `Y`-depth `≥ n` if and only if
  `H^i_{Y'}(X', K|_{X'}) = 0` for all `X'` étale over `X` and all `i < n`, where `Y'` is the inverse image of `Y`.
  This is the form `(**)` of condition (i) in the proof of SGA 2 XIV.4.1.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology Pretriangulated

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeXIV

/-- `H^p(Y, M) ≅ Hom(ℤ_Y, M[p])` turns composition with `f` into composition with `f[p]`. -/
lemma etaleDerivedCohomologyEquivShiftedHom_comp (Y : Scheme.{u}) (p : ℤ) {M N : EtaleDerived Y}
    (x : etaleDerivedCohomology.{u, 0} Y p M) (f : M ⟶ N) :
    etaleDerivedCohomologyEquivShiftedHom.{u, 0} Y p N (x ≫ f) =
      etaleDerivedCohomologyEquivShiftedHom.{u, 0} Y p M x ≫ f⟦p⟧' := by
  change (shiftEquiv' _ (-p) p (by omega)).toAdjunction.homEquiv _ _
      ((etaleConstantIntegersIsoShift.{u, 0} Y p).inv ≫ x ≫ f) =
    (shiftEquiv' _ (-p) p (by omega)).toAdjunction.homEquiv _ _
      ((etaleConstantIntegersIsoShift.{u, 0} Y p).inv ≫ x) ≫ f⟦p⟧'
  exact (congrArg ((shiftEquiv' _ (-p) p (by omega)).toAdjunction.homEquiv _ _)
    (Category.assoc _ _ _).symm).trans
      ((shiftEquiv' _ (-p) p (by omega)).toAdjunction.homEquiv_naturality_right _ f)

/-- **The long exact sequence of the groups `H^i(X, -)`.** For a distinguished triangle `A ⟶ B ⟶ C ⟶ A[1]` of
complexes of abelian étale sheaves on `X`: `H^i(X, A) = 0` for all `i < n` if and only if
`H^i(X, B) ⟶ H^i(X, C)` is bijective for `i < n - 1` and injective for `i = n - 1`. -/
theorem forall_subsingleton_etaleDerivedCohomology_iff {X : Scheme.{u}} (T : Triangle (EtaleDerived X))
    (hT : T ∈ distTriang _) (n : ℤ) :
    (∀ k < n, Subsingleton (etaleDerivedCohomology.{u, 0} X k T.obj₁)) ↔
      (∀ k < n - 1, Function.Bijective (fun x : etaleDerivedCohomology.{u, 0} X k T.obj₂ ↦ x ≫ T.mor₂)) ∧
        Function.Injective (fun x : etaleDerivedCohomology.{u, 0} X (n - 1) T.obj₂ ↦ x ≫ T.mor₂) := by
  let E : EtaleDerived X := (DerivedCategory.singleFunctor _ 0).obj
    ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)))
  let e (k : ℤ) (M : EtaleDerived X) := (etaleDerivedCohomologyEquivShiftedHom.{u, 0} X k M).toEquiv
  have hconj (k : ℤ) : (fun x : E ⟶ T.obj₂⟦k⟧ ↦ x ≫ T.mor₂⟦k⟧') =
      e k T.obj₃ ∘ (fun x : etaleDerivedCohomology.{u, 0} X k T.obj₂ ↦ x ≫ T.mor₂) ∘ (e k T.obj₂).symm := by
    funext x
    simp only [Function.comp_apply, e, AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv,
      etaleDerivedCohomologyEquivShiftedHom_comp, AddEquiv.coe_toEquiv_symm, AddEquiv.apply_symm_apply]
  have hbij (k : ℤ) : Function.Bijective (fun x : etaleDerivedCohomology.{u, 0} X k T.obj₂ ↦ x ≫ T.mor₂) ↔
      Function.Bijective (fun x : E ⟶ T.obj₂⟦k⟧ ↦ x ≫ T.mor₂⟦k⟧') := by
    rw [hconj, Equiv.comp_bijective, Equiv.bijective_comp]
  have hinj (k : ℤ) : Function.Injective (fun x : etaleDerivedCohomology.{u, 0} X k T.obj₂ ↦ x ≫ T.mor₂) ↔
      Function.Injective (fun x : E ⟶ T.obj₂⟦k⟧ ↦ x ≫ T.mor₂⟦k⟧') := by
    rw [hconj, Equiv.comp_injective, Equiv.injective_comp]
  have hsub (k : ℤ) : Subsingleton (etaleDerivedCohomology.{u, 0} X k T.obj₁) ↔
      Subsingleton (ShiftedHom _ T.obj₁ k) :=
    (e k T.obj₁).subsingleton_congr
  simp only [hsub, hbij, hinj]
  exact forall_subsingleton_hom_shift_mor₁_iff _ T hT n

/-- **`H^i_Y(X, K) = 0` for `i < n` if and only if restriction to `U` is bijective below `n - 1` and injective
in degree `n - 1`.** Here `H^i_Y(X, K) = H^i(X, RΓ_Y K)`, and the restriction is `H^p(X, K) ⟶ H^p(U, K|_U)`. -/
theorem forall_subsingleton_supported_iff {X : Scheme.{u}} (U : X.Opens) (K : EtaleDerived X) (n : ℤ) :
    (∀ k < n, Subsingleton (etaleDerivedCohomology.{u, 0} X k ((supportedDerived U).obj K))) ↔
      ∀ p : ℤ, (p < n - 1 → Function.Bijective (etaleDerivedCohomologyRestriction.{u, 0} U.ι p K)) ∧
        (p = n - 1 → Function.Injective (etaleDerivedCohomologyRestriction.{u, 0} U.ι p K)) := by
  obtain ⟨a, δ, hT⟩ := supportedDerived_distTriang U K
  refine (forall_subsingleton_etaleDerivedCohomology_iff _ hT n).trans ?_
  let e (p : ℤ) : etaleDerivedCohomology.{u, 0} U.toScheme p
      ((etaleAbelianDerivedInverseImage.{u, 0} U.ι).obj K) ≃
      (etaleConstantIntegers.{u, 0} X p ⟶ (openDerived U).obj K) :=
    ((etaleConstantIntegersIso.{u, 0} U.ι p).homFromEquiv).trans
    ((etaleAbelianDerivedAdjunction.{u, 0} U.ι).homEquiv _ _)
  have he (p : ℤ) : (fun x : etaleDerivedCohomology.{u, 0} X p K ↦ x ≫ openUnit U K) =
      e p ∘ etaleDerivedCohomologyRestriction.{u, 0} U.ι p K := by
    funext x
    exact (restriction_eq p x).symm
  have hbij (p : ℤ) : Function.Bijective (fun x : etaleDerivedCohomology.{u, 0} X p K ↦ x ≫ openUnit U K) ↔
      Function.Bijective (etaleDerivedCohomologyRestriction.{u, 0} U.ι p K) := by
    rw [he, Equiv.comp_bijective]
  have hinj (p : ℤ) : Function.Injective (fun x : etaleDerivedCohomology.{u, 0} X p K ↦ x ≫ openUnit U K) ↔
      Function.Injective (etaleDerivedCohomologyRestriction.{u, 0} U.ι p K) := by
    rw [he, Equiv.comp_injective]
  change (∀ k < n - 1, Function.Bijective (fun x : etaleDerivedCohomology.{u, 0} X k K ↦ x ≫ openUnit U K)) ∧
    Function.Injective (fun x : etaleDerivedCohomology.{u, 0} X (n - 1) K ↦ x ≫ openUnit U K) ↔ _
  simp only [hbij, hinj]
  constructor
  · rintro ⟨h₁, h₂⟩ p
    exact ⟨h₁ p, fun hp ↦ hp ▸ h₂⟩
  · intro h
    exact ⟨fun p hp ↦ (h p).1 hp, (h (n - 1)).2 rfl⟩

/-- **Depth through the groups `H^i_{Y'}(X', -)`**, the form `(**)` of condition (i) in the proof of
SGA 2 XIV.4.1: a bounded below complex `K` has `Y`-depth `≥ n` if and only if, for every `g : X' ⟶ X` étale,
`H^i_{Y'}(X', g^* K) = 0` for all `i < n`, where `Y' = g⁻¹(Y)` is the complement of `g⁻¹(U)`. This is
XIV.1.1 3° (`hasEtaleDepthComplex_iff_restriction`) read through the long exact sequence of `H^i_{Y'}`. -/
theorem hasEtaleDepthComplex_iff_forall_subsingleton {X : Scheme.{u}} {U : X.Opens} {K : EtaleDerived X}
    {a : ℤ} (hK : K.IsGE a) {n : ℤ} :
    HasEtaleDepthComplex U K n ↔ ∀ (X' : Scheme.{u}) (g : X' ⟶ X) [Etale g], ∀ k < n,
      Subsingleton (etaleDerivedCohomology.{u, 0} X' k
        ((supportedDerived (g ⁻¹ᵁ U)).obj ((etaleAbelianDerivedInverseImage.{u, 0} g).obj K))) := by
  rw [hasEtaleDepthComplex_iff_restriction hK]
  simp only [forall_subsingleton_supported_iff]

end SGA.SGA2.ExposeXIV
