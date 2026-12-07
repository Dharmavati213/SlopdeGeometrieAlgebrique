/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.CechUnitPairing
import SGA.Foundations.Cohomology.ModulesRightDerived
import StacksFrontier.AlgebraicGeometry.DeRham.HodgeCohomology.HodgeDuality

/-!
# Serre duality with Čech cocycles

Let `X` be a smooth proper integral scheme of dimension `d` over a field `k = Γ(X, 𝒪_X)`, with a
covering `U` by affine opens. We write Serre duality for `𝒪_X` and the sheaf `Ωᵈ` of top forms with
Čech cocycles of `U`:

* `exists_cocycle_forall_eq_awCochain`: if `d = r + (q + 1)` and `H^{q+1}(X, 𝒪_X) ≠ 0`, there is a
  cocycle `b` of top forms of degree `r` such that every cocycle of top forms of degree `d` is the
  product of `b` and a cocycle of functions of degree `q + 1`, up to a coboundary.
* `subsingleton_of_lt`: `H^q(X, 𝒪_X) = 0` for `q > d`.

The proof uses the Serre duality of the Stacks library
(`Stacks.Duality.isPerfPair_tracePairing`), its comparison of cup products with products of Čech
cocycles (`Stacks.Duality.cupContraction_hypercohomologyToCohomologyModule`), and that `Hᵈ(X, Ωᵈ)`
has dimension `1` (`exists_smul_eq_of_ne_zero`).
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Opposite TopologicalSpace
open Stacks.Cech.Hypercohomology
open Stacks.SheafOfModules.Tensor (ringSheaf sheafTensor sheafTensorUnitIsoRight)

noncomputable section

namespace AlgebraicGeometry.CechDuality

section Duality

attribute [local instance 100000] HasDerivedCategory.standard

open Stacks.Cohomology.DerivedGlobalCupProduct
open Stacks.Cohomology.GlobalKunneth (baseRing baseSections)
open Stacks.Duality (sheafCohomology singleModule tensorModule dualizingModule topTrace
  cupContraction contractionMapOf tracePairing)
open Stacks.Cohomology.CechSheaf (SectionRing abSections)
open Stacks.Cech.CupProductSquare (hypercohomologyToCohomologyModule)
open AlgebraicGeometry.Scheme.Hom (relativeDifferentialForms)

/-- The structure sheaf of a scheme, as a module. -/
abbrev unitMod (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit (Stacks.SheafOfModules.Tensor.ringSheaf X.sheaf)

/-- The comparison of the two models of the cohomology of a module is bijective. -/
theorem bijective_hypercohomologyToCohomologyModule {X : Scheme.{u}} (F : X.Modules) (n : ℤ) :
    Function.Bijective (hypercohomologyToCohomologyModule X.toRingedSpace
      (singlePlus X.sheaf F 0) n) := by
  let e : hypercohomology X.sheaf (singlePlus X.sheaf F 0) n ≃+
      cohomologyModule (singleModule F) n :=
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} (baseRing X.toRingedSpace)) n).mapIso
      ((Stacks.Cohomology.DerivedSectionsModels.derivedSectionsFunctorIsoBaseSections
        X.toRingedSpace).app (singlePlus X.sheaf F 0))).toLinearEquiv.toAddEquiv
  exact e.bijective

/-- The comparison of the two models of the cohomology of a module is additive. -/
theorem hypercohomologyToCohomologyModule_zero {X : Scheme.{u}} (F : X.Modules) (n : ℤ) :
    hypercohomologyToCohomologyModule X.toRingedSpace (singlePlus X.sheaf F 0) n 0 = 0 :=
  map_zero _

theorem subsingleton_hypercohomology_iff {X : Scheme.{u}} (F : X.Modules) (n : ℕ) :
    Subsingleton (hypercohomology X.sheaf (singlePlus X.sheaf F 0) (n : ℤ)) ↔
      Subsingleton (F.H n) := by
  have e1 := (Scheme.Modules.H.linearEquivRightDerived F n).toEquiv
  have e2 := (rightDerivedIsoHypercohomology X F n).toLinearEquiv.toEquiv
  exact (e1.trans e2).subsingleton_congr.symm

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- `H⁰(X, 𝒪_X) ≅ Γ(X, 𝒪_X)`. -/
def unitZeroIso : cohomologyModule (singleModule (unitMod X)) 0 ≅
    ModuleCat.of (baseRing X.toRingedSpace) (baseRing X.toRingedSpace) :=
  (Stacks.Duality.homologyBaseSectionsSingleIso (X := X) 0).app (unitMod X) ≪≫
    (Stacks.RightDerivedPlus.rightDerivedPlusZeroIso
      (Stacks.Cohomology.DerivedSectionsLeray.sectionsOverOpen X.toRingedSpace ⊤)).app (unitMod X)

theorem exists_smul_unitZeroIso (hk : Function.Surjective (Stacks.Duality.globalRingHom f))
    (h : sheafCohomology f (unitMod X) 0) :
    ∃ c : k, h = c • (show sheafCohomology f (unitMod X) 0 from
      (unitZeroIso (X := X)).inv.hom (1 : baseRing X.toRingedSpace)) := by
  let h' : cohomologyModule (singleModule (unitMod X)) 0 := h
  obtain ⟨c, hc⟩ := hk ((unitZeroIso (X := X)).hom.hom h')
  refine ⟨c, ?_⟩
  change h' = (Stacks.Duality.globalRingHom f c) •
    (unitZeroIso (X := X)).inv.hom (1 : baseRing X.toRingedSpace)
  rw [hc, ← map_smul, smul_eq_mul, mul_one]
  exact (Iso.hom_inv_id_apply (unitZeroIso (X := X)) h').symm

variable [IsProper f] [Smooth f] [IsIntegral X]

omit [IsProper f] [Smooth f] [IsIntegral X] in
theorem isFiniteLocallyFree_unitMod :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} (unitMod X) :=
  have : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (unitMod X) 1 :=
    Stacks.SheafOfModules.Invertible.isFiniteLocallyFreeOfRank_one_unit (R := X.ringCatSheaf)
  AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree (unitMod X) 1

/-- The product `F ⊗ 𝒪 ⟶ F`. -/
def unitMu (F : X.Modules) : tensorModule F (unitMod X) ⟶ F :=
  smulPairing (O := X.sheaf) (F := F) (W := F) (𝟙 F)

omit [IsProper f] [Smooth f] [IsIntegral X] in
theorem bijective_unitMu (F T : X.Modules) : Function.Bijective (fun g : T ⟶ F ↦
    ((sheafTensor X.sheaf).map g).app (unitMod X) ≫ unitMu F) :=
  have : @IsIso (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.sheaf)) _ _ _
    (𝟙 F) := ⟨𝟙 F, Category.id_comp (𝟙 F), Category.id_comp (𝟙 F)⟩
  @bijective_smulPairing _ X.sheaf F F (𝟙 F) this T

omit [IsProper f] [Smooth f] [IsIntegral X] in
theorem bijective_unitMu_comp {F W : X.Modules} (e : F ≅ W) (T : X.Modules) :
    Function.Bijective (fun g : T ⟶ F ↦
      ((sheafTensor X.sheaf).map g).app (unitMod X) ≫ (unitMu F ≫ e.hom)) := by
  have hfun : (fun g : T ⟶ F ↦
      ((sheafTensor X.sheaf).map g).app (unitMod X) ≫ (unitMu F ≫ e.hom)) =
      (fun φ ↦ φ ≫ e.hom) ∘ (fun g : T ⟶ F ↦
        ((sheafTensor X.sheaf).map g).app (unitMod X) ≫ unitMu F) := by
    funext g
    exact (Category.assoc _ _ _).symm
  exact (congrArg Function.Bijective hfun).mpr <| (show Function.Bijective
      (fun φ : tensorModule T (unitMod X) ⟶ F ↦ φ ≫ e.hom) from
    ⟨fun φ φ' e' ↦ (Iso.cancel_iso_hom_right φ φ' e).1 e',
      fun φ ↦ ⟨φ ≫ e.inv, (Category.assoc _ _ _).trans
        ((congrArg (φ ≫ ·) e.inv_hom_id).trans (Category.comp_id φ))⟩⟩).comp (bijective_unitMu F T)

/-- The pairing `Hⁱ(X, F) × Hʲ(X, 𝒪) ⟶ Hⁿ(X, F)`. -/
def unitCup (F : X.Modules) (i j n : ℤ) (hij : i + j = n) :
    cohomologyModule (singleModule F) i ⊗ cohomologyModule (singleModule (unitMod X)) j ⟶
      cohomologyModule (singleModule F) n :=
  cupContraction (cupProductOnSpace X.toRingedSpace) (unitMu F) i j n hij

omit [IsProper f] [Smooth f] [IsIntegral X] in
theorem unitCup_tmul_smul (F : X.Modules) (i j n : ℤ) (hij : i + j = n)
    (g : baseRing X.toRingedSpace) (x : cohomologyModule (singleModule F) i)
    (y : cohomologyModule (singleModule (unitMod X)) j) :
    (unitCup F i j n hij).hom (x ⊗ₜ (g • y)) = g • (unitCup F i j n hij).hom (x ⊗ₜ y) :=
  (congrArg (unitCup F i j n hij).hom (TensorProduct.tmul_smul g x y)).trans
    (map_smul (unitCup F i j n hij).hom g _)

variable (d : ℕ) (hd : topologicalKrullDim X = d)

omit [Smooth f] [IsIntegral X] in
theorem tracePairing_unitMu_comp (hCM : AlgebraicGeometry.IsCohenMacaulay X)
    (hequi : TopologicalSpace.Equidimensional X)
    (e : dualizingModule f ≅ relativeDifferentialForms f d) (i j : ℤ) (hij : i + j = d)
    (ξ : sheafCohomology f (relativeDifferentialForms f d) i)
    (η : sheafCohomology f (unitMod X) j) :
    tracePairing f hCM hequi d hd (cupProductOnSpace X.toRingedSpace)
      (unitMu (relativeDifferentialForms f d) ≫ e.inv) i j hij ξ η =
    Scheme.Hom.hodgeTraceOfIso f hCM hequi d hd e
      ((unitCup (relativeDifferentialForms f d) i j d hij).hom (ξ ⊗ₜ η)) := by
  rw [Stacks.Duality.tracePairing_apply, Stacks.Duality.cupContraction_comp]
  rfl

include hd in
/-- **Serre duality, for functions and top forms**: there is a linear form `t` on `Hᵈ(X, Ωᵈ)` for
which the pairings `(ξ, η) ↦ t(ξ ∪ η)` of `Hⁱ(X, Ωᵈ)` and `Hʲ(X, 𝒪)`, `i + j = d`, are perfect. -/
theorem exists_trace_isPerfPair : ∃ t : sheafCohomology f (relativeDifferentialForms f d) d →ₗ[k] k,
    ∀ (i j : ℤ) (hij : i + j = d), ∃ B : sheafCohomology f (relativeDifferentialForms f d) i →ₗ[k]
      sheafCohomology f (unitMod X) j →ₗ[k] k, B.IsPerfPair ∧
      ∀ ξ η, B ξ η = t ((unitCup (relativeDifferentialForms f d) i j d hij).hom (ξ ⊗ₜ η)) := by
  have hequi : TopologicalSpace.Equidimensional X :=
    TopologicalSpace.Equidimensional.of_preirreducibleSpace X
  have : SmoothOfRelativeDimension d f :=
    smoothOfRelativeDimension_of_equidimensional k f hequi d hd
  have hCM : AlgebraicGeometry.IsCohenMacaulay X :=
    isCohenMacaulay_of_syntomic_over_field f (syntomic_of_smooth f)
  let e : dualizingModule f ≅ relativeDifferentialForms f d :=
    (Stacks.Duality.nonempty_relativeDualizingComplex_iso_and_relativeDualizingModule_iso_of_smooth
      f d).2.some
  refine ⟨Scheme.Hom.hodgeTraceOfIso f hCM hequi d hd e, fun i j hij ↦
    ⟨tracePairing f hCM hequi d hd (cupProductOnSpace X.toRingedSpace)
      (unitMu (relativeDifferentialForms f d) ≫ e.inv) i j hij, ?_, fun ξ η ↦ ?_⟩⟩
  · exact Stacks.Duality.isPerfPair_tracePairing f (canonicalOnePointComparison X.toRingedSpace)
      hCM hequi d hd isFiniteLocallyFree_unitMod _ (bijective_unitMu_comp e.symm) i j hij
  · exact tracePairing_unitMu_comp f d hd hCM hequi e i j hij ξ η

omit hd in
/-- `t` and the unit class detect the elements of `Hᵈ(X, Ωᵈ)`: two of them are proportional. -/
theorem exists_smul_eq_of_ne_zero (hd : topologicalKrullDim X = d)
    (hk : Function.Surjective (Stacks.Duality.globalRingHom f))
    (x y : sheafCohomology f (relativeDifferentialForms f d) d) (hx : x ≠ 0) :
    ∃ c : k, y = c • x := by
  obtain ⟨t, ht⟩ := exists_trace_isPerfPair f d hd
  obtain ⟨B, hB, -⟩ := ht d 0 (add_zero _)
  let e₀ : sheafCohomology f (unitMod X) 0 :=
    (unitZeroIso (X := X)).inv.hom (1 : baseRing X.toRingedSpace)
  have hdet (z : sheafCohomology f (relativeDifferentialForms f d) d) (hz : B z e₀ = 0) :
      z = 0 := by
    refine hB.bijective_left.1 (LinearMap.ext fun h ↦ ?_)
    obtain ⟨c, hc⟩ := exists_smul_unitZeroIso f hk h
    rw [hc, map_smul, map_smul, map_zero, LinearMap.zero_apply, smul_zero]
    exact (congrArg (c • ·) hz).trans (smul_zero c)
  have hx0 : B x e₀ ≠ 0 := fun h ↦ hx (hdet x h)
  refine ⟨B y e₀ / B x e₀, ?_⟩
  rw [← sub_eq_zero]
  refine hdet _ ?_
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    div_mul_cancel₀ _ hx0, sub_self]

include f in
/-- The cohomology of `𝒪_X` vanishes above the dimension. -/
theorem subsingleton_of_lt (hd : topologicalKrullDim X = d) (q : ℕ) (hq : d < q) :
    Subsingleton (hypercohomology X.sheaf (singlePlus X.sheaf (unitMod X) 0) (q : ℤ)) := by
  obtain ⟨t, ht⟩ := exists_trace_isPerfPair f d hd
  obtain ⟨B, hB, -⟩ := ht ((d : ℤ) - q) q (by ring)
  have hneg : Subsingleton (cohomologyModule (singleModule (relativeDifferentialForms f d))
      ((d : ℤ) - q)) := ModuleCat.subsingleton_of_isZero
    (Stacks.Duality.isZero_cohomologyModule_singleModule_of_neg _ (by omega))
  have hneg' : Subsingleton (sheafCohomology f (relativeDifferentialForms f d) ((d : ℤ) - q)) :=
    hneg
  have h : Subsingleton (sheafCohomology f (unitMod X) q) := ⟨fun a b ↦
    hB.bijective_right.1 (LinearMap.ext fun ξ ↦ by
      rw [Subsingleton.elim ξ 0, map_zero, map_zero])⟩
  refine ⟨fun a b ↦ (bijective_hypercohomologyToCohomologyModule (unitMod X) q).1 ?_⟩
  exact h.elim _ _

/-- The Čech product of forms and functions. -/
abbrev awCochain {I : Type u} (U : I → X.Opens) (F : X.Modules) {r s : ℕ}
    (b : CechCochains.Cochain U (abSections F) r)
    (a : CechCochains.Cochain U (abSections (unitMod X)) s) :
    CechCochains.Cochain U (abSections F) (r + s) :=
  cechAWCochain (O := X.sheaf) (F := F) (G := unitMod X) (H := F) U
    (smulBilinear (O := X.sheaf) (F := F) (W := F) (𝟙 F)) b a

omit [IsIntegral X] in
/-- The Čech product of cocycles computes the product of classes. -/
theorem unitCup_cechCocycleClass [IsAffineHom (pullback.diagonal (terminal.from X))] {I : Type u}
    (U : I → X.Opens) (hU : ⊤ = ⨆ i, U i) (F : X.Modules) [F.IsQuasicoherent] {r s : ℕ}
    (b : CechCochains.Cochain U (abSections F) r)
    (hb : CechCochains.cechD U (abSections F) r b = 0)
    (a : CechCochains.Cochain U (abSections (unitMod X)) s)
    (ha : CechCochains.cechD U (abSections (unitMod X)) s a = 0) :
    ∃ hba : CechCochains.cechD U (abSections F) (r + s) (awCochain U F b a) = 0,
    (unitCup F r s ((r + s : ℕ) : ℤ) (by push_cast; rfl)).hom
      (hypercohomologyToCohomologyModule X.toRingedSpace (singlePlus X.sheaf F 0) r
          (cechCocycleClass (O := X.sheaf) U hU F b hb) ⊗ₜ
        hypercohomologyToCohomologyModule X.toRingedSpace (singlePlus X.sheaf (unitMod X) 0) s
          (cechCocycleClass (O := X.sheaf) U hU (unitMod X) a ha)) =
      hypercohomologyToCohomologyModule X.toRingedSpace (singlePlus X.sheaf F 0) ((r + s : ℕ) : ℤ)
        (cechCocycleClass (O := X.sheaf) U hU F (awCochain U F b a) hba) := by
  have hqc : (unitMod X).IsQuasicoherent :=
    inferInstanceAs (SheafOfModules.unit X.ringCatSheaf).IsQuasicoherent
  have hF : CechComputes X.sheaf (singlePlus X.sheaf F 0) :=
    cechComputesSheaf_of_isQuasicoherent X F
  have hG : CechComputes X.sheaf (singlePlus X.sheaf (unitMod X) 0) :=
    cechComputesSheaf_of_isQuasicoherent X (unitMod X)
  let β := smulBilinear (O := X.sheaf) (F := F) (W := F) (𝟙 F)
  refine ⟨cechD_cechAWCochain (O := X.sheaf) U hU β b a hb ha, ?_⟩
  refine (Stacks.Duality.cupContraction_hypercohomologyToCohomologyModule' (unitMu F) β
    (bilinearPairing_smulBilinear (O := X.sheaf) (F := F) (W := F) (𝟙 F)) hF hG r s
    ((r + s : ℕ) : ℤ) (by push_cast; rfl) _ _).trans ?_
  exact congrArg _ (cup_cechCocycleClass (O := X.sheaf) U hU hF hG β b hb a ha)

omit [IsProper f] [Smooth f] [IsIntegral X] in
/-- The step from perfect pairings of classes to Čech cocycles. -/
theorem exists_cocycle_of_isPerfPair [IsAffineHom (pullback.diagonal (terminal.from X))]
    (F : X.Modules) [F.IsQuasicoherent] {r q : ℕ}
    (t : sheafCohomology f F ((r + (q + 1) : ℕ) : ℤ) →ₗ[k] k)
    (B : sheafCohomology f F (r : ℤ) →ₗ[k] sheafCohomology f (unitMod X) ((q + 1 : ℕ) : ℤ) →ₗ[k] k)
    (hB : B.IsPerfPair)
    (hBt : ∀ ξ η, B ξ η = t ((unitCup F r ((q + 1 : ℕ) : ℤ) ((r + (q + 1) : ℕ) : ℤ)
      (by push_cast; rfl)).hom (ξ ⊗ₜ η)))
    (hone : ∀ x y : sheafCohomology f F ((r + (q + 1) : ℕ) : ℤ), x ≠ 0 → ∃ c : k, y = c • x)
    (hne : ¬ Subsingleton (hypercohomology X.sheaf (singlePlus X.sheaf (unitMod X) 0)
      ((q + 1 : ℕ) : ℤ)))
    {I : Type u} (U : I → X.Opens) (hU : ⊤ = ⨆ i, U i) (hUa : ∀ i, IsAffineOpen (U i)) :
    ∃ b : CechCochains.Cochain U (abSections F) r, CechCochains.cechD U (abSections F) r b = 0 ∧
      ∀ c : CechCochains.Cochain U (abSections F) (r + (q + 1)),
        CechCochains.cechD U (abSections F) (r + (q + 1)) c = 0 →
        ∃ a : CechCochains.Cochain U (abSections (unitMod X)) (q + 1),
          CechCochains.cechD U (abSections (unitMod X)) (q + 1) a = 0 ∧
          ∃ γ : CechCochains.Cochain U (abSections F) (r + q),
            c = awCochain U F b a + CechCochains.cechD U (abSections F) (r + q) γ := by
  have hqc : (unitMod X).IsQuasicoherent :=
    inferInstanceAs (SheafOfModules.unit X.ringCatSheaf).IsQuasicoherent
  have hne' := not_subsingleton_iff_nontrivial.1 hne
  obtain ⟨x, hx⟩ := exists_ne (0 : hypercohomology X.sheaf (singlePlus X.sheaf (unitMod X) 0)
      ((q + 1 : ℕ) : ℤ))
  -- a class `η ≠ 0` of functions and a class `ξ` of forms with `ξ ∪ η ≠ 0`
  let η : sheafCohomology f (unitMod X) ((q + 1 : ℕ) : ℤ) :=
    hypercohomologyToCohomologyModule X.toRingedSpace (singlePlus X.sheaf (unitMod X) 0) _ x
  have hη : η ≠ 0 := fun h ↦ hx ((bijective_hypercohomologyToCohomologyModule (unitMod X) _).1
    (h.trans (hypercohomologyToCohomologyModule_zero (unitMod X) _).symm))
  obtain ⟨ξ, hξ⟩ : ∃ ξ, B ξ η ≠ 0 := by
    by_contra! hall
    exact hη (hB.bijective_right.1 (LinearMap.ext fun ξ ↦ (hall ξ).trans (by
      rw [map_zero, LinearMap.zero_apply])))
  obtain ⟨ξ', hξ'⟩ := (bijective_hypercohomologyToCohomologyModule F (r : ℤ)).2 ξ
  obtain ⟨b, hb, hbξ⟩ := exists_cechCocycleClass_eq U hU hUa F r ξ'
  refine ⟨b, hb, fun c hc ↦ ?_⟩
  let cup : sheafCohomology f F (r : ℤ) →
      sheafCohomology f (unitMod X) ((q + 1 : ℕ) : ℤ) →
      sheafCohomology f F ((r + (q + 1) : ℕ) : ℤ) := fun ξ η ↦
    (unitCup F r ((q + 1 : ℕ) : ℤ) ((r + (q + 1) : ℕ) : ℤ) (by push_cast; rfl)).hom (ξ ⊗ₜ η)
  have hcup : cup ξ η ≠ 0 := by
    intro h
    apply hξ
    rw [hBt]
    exact (congrArg t h).trans (map_zero t)
  let y : sheafCohomology f F ((r + (q + 1) : ℕ) : ℤ) :=
    hypercohomologyToCohomologyModule X.toRingedSpace (singlePlus X.sheaf F 0) _
      (cechCocycleClass (O := X.sheaf) U hU F c hc)
  obtain ⟨e, he⟩ := hone _ y hcup
  have hlin : cup ξ (e • η) = e • cup ξ η := by
    exact unitCup_tmul_smul F r ((q + 1 : ℕ) : ℤ) ((r + (q + 1) : ℕ) : ℤ) (by push_cast; rfl)
      (Stacks.Duality.globalRingHom f e) ξ η
  obtain ⟨x', hx'⟩ := (bijective_hypercohomologyToCohomologyModule (unitMod X)
    ((q + 1 : ℕ) : ℤ)).2 (e • η)
  obtain ⟨a, ha, hax⟩ := exists_cechCocycleClass_eq U hU hUa (unitMod X) (q + 1) x'
  refine ⟨a, ha, ?_⟩
  obtain ⟨hba, hprod⟩ := unitCup_cechCocycleClass U hU F b hb a ha
  rw [hax, hbξ, hx', hξ'] at hprod
  have hcls : cechCocycleClass (O := X.sheaf) U hU F c hc =
      cechCocycleClass (O := X.sheaf) U hU F (awCochain U F b a) hba :=
    (bijective_hypercohomologyToCohomologyModule F ((r + (q + 1) : ℕ) : ℤ)).1
      (he.trans (hlin.symm.trans hprod))
  have hsub : CechCochains.cechD U (abSections F) (r + (q + 1)) (c - awCochain U F b a) = 0 := by
    rw [map_sub, hc, hba, sub_zero]
  have hadd := cechCocycleClassAt_add (O := X.sheaf) U hU F 0 (awCochain U F b a)
    (c - awCochain U F b a) hba hsub
  have hzero : cechCocycleClass (O := X.sheaf) U hU F (c - awCochain U F b a) hsub = 0 := by
    have h1 := cechCocycleClassAt_congr (O := X.sheaf) U hU F 0
      (show awCochain U F b a + (c - awCochain U F b a) = c from add_sub_cancel _ _)
      ((congrArg (CechCochains.cechD U (abSections F) (r + (q + 1)))
        (add_sub_cancel (awCochain U F b a) c)).trans hc) hc
    have h2 := (hadd.symm.trans h1).trans hcls
    exact left_eq_add.1 h2.symm
  obtain ⟨γ, hγ⟩ := exists_cechD_eq_of_cechCocycleClass_eq_zero (q := r + q) U hU hUa F _ hsub hzero
  exact ⟨γ, by rw [← hγ, add_sub_cancel]⟩

/-- **Serre duality with Čech cocycles on a fixed affine covering.** Let `X` be smooth, proper and
integral over a field `k = Γ(X, 𝒪_X)`, of dimension `d = r + (q + 1)`, with `H^{q+1}(X, 𝒪_X) ≠ 0`.
There is a Čech cocycle `b` of `d`-forms of degree `r` such that each Čech cocycle `c` of `d`-forms
of degree `d` is the product of `b` and a Čech cocycle of functions of degree `q + 1`, up to a
coboundary. -/
theorem exists_cocycle_forall_eq_awCochain [IsAffineHom (pullback.diagonal (terminal.from X))]
    {r q : ℕ} (hd : topologicalKrullDim X = ((r + (q + 1) : ℕ) : WithBot ℕ∞))
    (hk : Function.Surjective (Stacks.Duality.globalRingHom f))
    (hne : ¬ Subsingleton (hypercohomology X.sheaf (singlePlus X.sheaf (unitMod X) 0)
      ((q + 1 : ℕ) : ℤ)))
    {I : Type u} (U : I → X.Opens) (hU : ⊤ = ⨆ i, U i) (hUa : ∀ i, IsAffineOpen (U i)) :
    ∃ b : CechCochains.Cochain U
        (abSections (relativeDifferentialForms f ((r + (q + 1) : ℕ) : ℤ))) r,
      CechCochains.cechD U (abSections (relativeDifferentialForms f ((r + (q + 1) : ℕ) : ℤ))) r b =
        0 ∧
      ∀ c : CechCochains.Cochain U
          (abSections (relativeDifferentialForms f ((r + (q + 1) : ℕ) : ℤ))) (r + (q + 1)),
        CechCochains.cechD U (abSections (relativeDifferentialForms f ((r + (q + 1) : ℕ) : ℤ)))
          (r + (q + 1)) c = 0 →
        ∃ a : CechCochains.Cochain U (abSections (unitMod X)) (q + 1),
          CechCochains.cechD U (abSections (unitMod X)) (q + 1) a = 0 ∧
          ∃ γ : CechCochains.Cochain U
              (abSections (relativeDifferentialForms f ((r + (q + 1) : ℕ) : ℤ))) (r + q),
            c = awCochain U (relativeDifferentialForms f ((r + (q + 1) : ℕ) : ℤ)) b a +
              CechCochains.cechD U
                (abSections (relativeDifferentialForms f ((r + (q + 1) : ℕ) : ℤ))) (r + q) γ := by
  have hFq := Scheme.Hom.isQuasicoherent_relativeDifferentialForms f (r + (q + 1))
  obtain ⟨t, ht⟩ := exists_trace_isPerfPair f (r + (q + 1)) hd
  obtain ⟨B, hB, hBt⟩ := ht r ((q + 1 : ℕ) : ℤ) (by push_cast; rfl)
  exact exists_cocycle_of_isPerfPair f (relativeDifferentialForms f ((r + (q + 1) : ℕ) : ℤ)) t B hB
    hBt (exists_smul_eq_of_ne_zero f (r + (q + 1)) hd hk) hne U hU hUa

end Duality

end AlgebraicGeometry.CechDuality
