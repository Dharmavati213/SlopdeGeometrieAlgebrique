/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.ReesCohomology
import SGA.Foundations.Cohomology.Thickening
import Mathlib.LinearAlgebra.TensorProduct.Basis
import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.QuasicoherentCriteria
import StacksFrontier.AlgebraicGeometry.DerivedAffineMorphism.PushforwardTExactness

/-!
# The Rees module of a flat module

Let `f : X ⟶ Spec A`, let `I ⊆ A` be an ideal and `B = ⊕ Iⁿ tⁿ` its Rees algebra. The Rees module
`⊕ Iⁿ M tⁿ` is a quotient of the inverse image `q^* M` on `X_B = X ×_A B`. If `M` is quasi-coherent
and flat over `A`, the two are the same, because `Iⁿ ⊗ M = Iⁿ M`.

* `CohomologyAux.reesTensorMap`: the map `B ⊗_A Γ(M, V) → Γ(q^* M, q⁻¹ V)`. It is surjective if `V` is
  affine (`reesTensorMap_surjective`).
* `CohomologyAux.reesFlatIso`: if `M` is flat over `A`, then `q^* M` is the Rees module.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite Polynomial TensorProduct

namespace AlgebraicGeometry.CohomologyAux

section Criterion

variable {X Y : Scheme.{u}}

/-- A module is zero if it has no nonzero sections over the affine open sets. -/
theorem isZero_of_affine_sections_eq_zero (N : X.Modules)
    (h : ∀ V : X.Opens, IsAffineOpen V → ∀ s : Γ(N, V), s = 0) : IsZero N := by
  rw [IsZero.iff_id_eq_zero]
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
  ext s
  exact section_ext_affine fun V hV _ ↦ (h V hV _).trans (h V hV _).symm

/-- Let `q : Y ⟶ X` be affine. A map of quasi-coherent modules on `Y` is a monomorphism if it is injective on the
sections over the inverse images of the affine open sets of `X`. -/
theorem mono_of_injective_app_preimage (q : Y ⟶ X) [IsAffineHom q] {F G : Y.Modules} [F.IsQuasicoherent]
    [G.IsQuasicoherent] (φ : F ⟶ G)
    (h : ∀ V : X.Opens, IsAffineOpen V → Function.Injective (φ.app (q ⁻¹ᵁ V))) : Mono φ := by
  have hK : (kernel φ).IsQuasicoherent := isQuasicoherent_kernel φ
  refine Preadditive.mono_of_isZero_kernel _
    (Stacks.AlgebraicGeometry.AffinePushforwardTExactness.isZero_of_isZero_pushforward_of_isAffineHom q _ hK ?_)
  refine isZero_of_affine_sections_eq_zero _ fun V hV ↦ ?_
  change ∀ s : Γ(kernel φ, q ⁻¹ᵁ V), s = 0
  intro s
  have h1 : φ.app (q ⁻¹ᵁ V) ((kernel.ι φ).app (q ⁻¹ᵁ V) s) = 0 :=
    (Scheme.Modules.Hom.comp_app_apply _ _ _ s).symm.trans
      (congrArg (fun ψ ↦ Scheme.Modules.Hom.app ψ (q ⁻¹ᵁ V) s) (kernel.condition φ))
  have h2 : (kernel.ι φ).app (q ⁻¹ᵁ V) s = 0 := h V hV (h1.trans (map_zero _).symm)
  exact app_injective_of_mono' (kernel.ι φ) (q ⁻¹ᵁ V) (h2.trans (map_zero _).symm)

end Criterion

variable {A : CommRingCat.{u}} (I : Ideal A) {X : Scheme.{u}} (f : X ⟶ Spec A) (M : X.Modules)

/-- The `A`-module structure on the sections of `M` over `V`. -/
noncomputable abbrev sectionsModule (V : X.Opens) : Module A Γ(M, V) :=
  Module.compHom Γ(M, V) (structMap f (V := V)).hom

/-- If `M` is flat over `Spec A`, its sections over an affine open are flat over `A`. -/
theorem flat_sectionsModule [M.IsQuasicoherent] (hM : IsFlatOver f.toLRSHom.toShHom M) {V : X.Opens}
    (hV : IsAffineOpen V) :
    letI := sectionsModule f M V
    Module.Flat A Γ(M, V) := by
  have h' := ((isFlatOver_tfae f M).out 1 2).mp hM
  have h := h' V hV ⊤ (isAffineOpen_top _) le_top
  let _ : Module Γ(Spec A, ⊤) Γ(M, V) := Module.compHom Γ(M, V) (f.appLE ⊤ V le_top).hom
  let _ := sectionsModule f M V
  let e : A ≃+* Γ(Spec A, ⊤) := (Scheme.ΓSpecIso A).symm.commRingCatIsoToRingEquiv
  let _ : Algebra A Γ(Spec A, ⊤) := e.toRingHom.toAlgebra
  have : IsScalarTower A Γ(Spec A, ⊤) Γ(M, V) := .of_algebraMap_smul fun _ _ ↦ rfl
  let e' : A ≃ₗ[A] Γ(Spec A, ⊤) := { e.toAddEquiv with map_smul' := fun a b ↦ map_mul e a b }
  have hf : Module.Flat A Γ(Spec A, ⊤) := Module.Flat.of_linearEquiv e'.symm
  exact Module.Flat.trans A Γ(Spec A, ⊤) Γ(M, V)

section Sections

/-- The ring map `B → Γ(X_B, q⁻¹ V)`. -/
noncomputable abbrev reesStruct (V : X.Opens) : reesAlgebra I →+* Γ(reesScheme I f, reesFst I f ⁻¹ᵁ V) :=
  (structMap (reesSnd I f) (V := reesFst I f ⁻¹ᵁ V)).hom

variable {V : X.Opens}

lemma reesStruct_algebraMap (hV : IsAffineOpen V) (a : A) :
    reesStruct I f V (algebraMap A (reesAlgebra I) a) =
      (reesFst I f).appLE V (reesFst I f ⁻¹ᵁ V) le_rfl (structMap f (V := V) a) :=
  (ConcreteCategory.congr_hom (isPushout_baseChange (isPullback_rees I f) hV).w a).symm

lemma appLE_smul_pullbackApp (r : Γ(X, V)) (m : Γ(M, V)) :
    (reesFst I f).appLE V (reesFst I f ⁻¹ᵁ V) le_rfl r • Scheme.Modules.pullbackApp (reesFst I f) M V m =
      Scheme.Modules.pullbackApp (reesFst I f) M V (r • m) := by
  rw [Scheme.Modules.pullbackApp_smul, Scheme.Hom.app_eq_appLE]

/-- The map `B ⊗_A Γ(M, V) → Γ(q^* M, q⁻¹ V)`, `b ⊗ m ↦ b • q^* m`, for `V` affine. -/
noncomputable def reesTensorMap (hV : IsAffineOpen V) :
    letI := sectionsModule f M V
    reesAlgebra I ⊗[A] Γ(M, V) →+ Γ((Scheme.Modules.pullback (reesFst I f)).obj M, reesFst I f ⁻¹ᵁ V) :=
  letI := sectionsModule f M V
  TensorProduct.liftAddHom
    { toFun := fun b ↦
        { toFun := fun m ↦ reesStruct I f V b • Scheme.Modules.pullbackApp (reesFst I f) M V m
          map_zero' := by rw [map_zero, smul_zero]
          map_add' := fun m m' ↦ by rw [map_add, smul_add] }
      map_zero' := by ext m; exact (congrArg (· • _) (map_zero _)).trans (zero_smul _ _)
      map_add' := fun b b' ↦ by ext m; exact (congrArg (· • _) (map_add _ b b')).trans (add_smul _ _ _) }
    (fun a b m ↦ by
      change reesStruct I f V (a • b) • Scheme.Modules.pullbackApp (reesFst I f) M V m =
        reesStruct I f V b • Scheme.Modules.pullbackApp (reesFst I f) M V (structMap f (V := V) a • m)
      rw [Algebra.smul_def, map_mul, reesStruct_algebraMap I f hV, mul_comm, mul_smul, appLE_smul_pullbackApp])

lemma reesTensorMap_tmul (hV : IsAffineOpen V) (b : reesAlgebra I) (m : Γ(M, V)) :
    letI := sectionsModule f M V
    reesTensorMap I f M hV (b ⊗ₜ m) = reesStruct I f V b • Scheme.Modules.pullbackApp (reesFst I f) M V m :=
  rfl

/-- The image of `B ⊗_A Γ(M, V)` is stable under `B`. -/
lemma reesStruct_smul_mem_range (hV : IsAffineOpen V) (b : reesAlgebra I)
    {y : Γ((Scheme.Modules.pullback (reesFst I f)).obj M, reesFst I f ⁻¹ᵁ V)}
    (hy : y ∈ (reesTensorMap I f M hV).range) : reesStruct I f V b • y ∈ (reesTensorMap I f M hV).range := by
  let _ := sectionsModule f M V
  obtain ⟨z, rfl⟩ := hy
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, smul_zero]; exact zero_mem _
  | tmul b' m =>
    refine ⟨(b * b') ⊗ₜ m, ?_⟩
    rw [reesTensorMap_tmul, reesTensorMap_tmul, map_mul, mul_smul]
  | add z z' hz hz' => rw [map_add, smul_add]; exact add_mem hz hz'

/-- The map `B ⊗_A Γ(M, V) → Γ(q^* M, q⁻¹ V)` is surjective. -/
theorem reesTensorMap_surjective [M.IsQuasicoherent] (hV : IsAffineOpen V) :
    Function.Surjective (reesTensorMap I f M hV) := by
  let _ := sectionsModule f M V
  let R := (reesTensorMap I f M hV).range
  -- the functions `c` such that `c • q^* m` lies in the image for all `m`
  let T : Subring Γ(reesScheme I f, reesFst I f ⁻¹ᵁ V) :=
    { carrier := {c | ∀ m, c • Scheme.Modules.pullbackApp (reesFst I f) M V m ∈ R}
      zero_mem' := fun m ↦ by rw [zero_smul]; exact zero_mem _
      one_mem' := fun m ↦ by
        refine ⟨1 ⊗ₜ m, ?_⟩
        rw [reesTensorMap_tmul, map_one]
      add_mem' := fun ha hb m ↦ by rw [add_smul]; exact add_mem (ha m) (hb m)
      neg_mem' := fun ha m ↦ by rw [neg_smul]; exact neg_mem (ha m)
      mul_mem' := fun {a b} ha hb m ↦ by
        obtain ⟨z, hz⟩ := hb m
        rw [mul_smul, ← hz]
        clear hz
        induction z using TensorProduct.induction_on with
        | zero => rw [map_zero, smul_zero]; exact zero_mem _
        | tmul b' m' =>
          rw [reesTensorMap_tmul, smul_smul, mul_comm, mul_smul]
          exact reesStruct_smul_mem_range I f M hV b' (ha m')
        | add z z' hz hz' => rw [map_add, smul_add]; exact add_mem hz hz' }
  have hcl := CommRingCat.closure_range_union_range_eq_top_of_isPushout
    (isPushout_baseChange (isPullback_rees I f) hV)
  have hle : Set.range ((reesFst I f).appLE V (reesFst I f ⁻¹ᵁ V) le_rfl) ∪
      Set.range ((Scheme.ΓSpecIso (reesRing I)).inv ≫
        (reesSnd I f).appLE ⊤ (reesFst I f ⁻¹ᵁ V) le_top) ⊆ T := by
    rintro _ (⟨r, rfl⟩ | ⟨b, rfl⟩) m
    · refine ⟨1 ⊗ₜ (r • m), ?_⟩
      rw [reesTensorMap_tmul, map_one, one_smul, appLE_smul_pullbackApp]
    · exact ⟨b ⊗ₜ m, reesTensorMap_tmul I f M hV b m⟩
  have hT : ∀ c, c ∈ T := fun c ↦ (Subring.closure_le.mpr hle) (hcl ▸ Subring.mem_top c)
  intro y
  refine (AddSubgroup.closure_le R).mpr ?_ (pullbackSections_mem_closure (reesFst I f) M hV (hV.preimage _) y)
  rintro _ ⟨c, m, rfl⟩
  exact hT c m

/-- The coefficients of the polynomial that belongs to an element of `B ⊗_A Γ(M, V)`. -/
lemma coeff_reesSecMap_reesTensorMap [M.IsQuasicoherent] (hV : IsAffineOpen V) (i : ℕ) :
    letI := sectionsModule f M V
    ∀ z : reesAlgebra I ⊗[A] Γ(M, V),
      (reesSecMap I f M hV ((Abelian.factorThruImage (reesUnit I f M)).app (reesFst I f ⁻¹ᵁ V)
        (reesTensorMap I f M hV z))).coeff i =
      TensorProduct.equivFinsuppOfBasisLeft (Polynomial.basisMonomials A)
        (((reesAlgebra I).val.toLinearMap).rTensor Γ(M, V) z) i := by
  let _ := sectionsModule f M V
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, PolynomialModule.coeff_zero, Finsupp.zero_apply]
  | tmul b m =>
    rw [reesTensorMap_tmul, reesSecMap_gen, reesRingMap_structure, LinearMap.rTensor_tmul,
      TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, PolynomialModule.smul_single_apply]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, Polynomial.coeff_map]
    rfl
  | add z z' hz hz' =>
    simp only [map_add, PolynomialModule.coeff_add, Finsupp.add_apply] at hz hz' ⊢
    rw [hz, hz']

/-- If `M` is flat over `A`, the map from the sections of `q^* M` to those of the Rees module is injective. -/
theorem injective_factorThruImage_reesUnit [M.IsQuasicoherent] (hM : IsFlatOver f.toLRSHom.toShHom M)
    (hV : IsAffineOpen V) :
    Function.Injective ((Abelian.factorThruImage (reesUnit I f M)).app (reesFst I f ⁻¹ᵁ V)) := by
  let _ := sectionsModule f M V
  have hflat : Module.Flat A Γ(M, V) := flat_sectionsModule f M hM hV
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨z, rfl⟩ := reesTensorMap_surjective I f M hV y
  have h1 : TensorProduct.equivFinsuppOfBasisLeft (Polynomial.basisMonomials A)
      (((reesAlgebra I).val.toLinearMap).rTensor Γ(M, V) z) = 0 := by
    ext i
    rw [← coeff_reesSecMap_reesTensorMap I f M hV i z, hy, map_zero]
    rfl
  have h2 : ((reesAlgebra I).val.toLinearMap).rTensor Γ(M, V) z = 0 :=
    (TensorProduct.equivFinsuppOfBasisLeft (Polynomial.basisMonomials A)).injective
      (h1.trans (map_zero _).symm)
  have h3 : z = 0 := Module.Flat.rTensor_preserves_injective_linearMap (M := Γ(M, V))
    (reesAlgebra I).val.toLinearMap Subtype.val_injective (h2.trans (map_zero _).symm)
  rw [h3, map_zero]

end Sections

/-- If `M` is flat over `A`, the map from `q^* M` to the Rees module is an isomorphism. -/
theorem isIso_factorThruImage_reesUnit [M.IsQuasicoherent] (hM : IsFlatOver f.toLRSHom.toShHom M) :
    IsIso (Abelian.factorThruImage (reesUnit I f M)) := by
  have := isQuasicoherent_reesSheaf I f M
  have : Mono (Abelian.factorThruImage (reesUnit I f M)) :=
    mono_of_injective_app_preimage (reesFst I f) _ fun _ hV ↦ injective_factorThruImage_reesUnit I f M hM hV
  exact isIso_of_mono_of_epi _

/-- If `M` is flat over `A`, then `q^* M` is the Rees module `⊕ Iⁿ M tⁿ`. -/
noncomputable def reesFlatIso [M.IsQuasicoherent] (hM : IsFlatOver f.toLRSHom.toShHom M) :
    (Scheme.Modules.pullback (reesFst I f)).obj M ≅ reesSheaf I f M :=
  have := isIso_factorThruImage_reesUnit I f M hM
  asIso (Abelian.factorThruImage (reesUnit I f M))

end AlgebraicGeometry.CohomologyAux
