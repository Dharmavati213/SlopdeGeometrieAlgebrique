/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeIV.FiniteCoinductionDuality
import SGA.SGA2.ExposeIV.SupportedFunctorDualityConditions


/-!
# IV.4.3, functor form: `T ∘ R` is a dualizing functor

Let `B` be a finite local algebra over the noetherian local ring `A`, and `R` restriction of scalars
from finite `B`-modules supported at `𝔪_B` to finite `A`-modules supported at `𝔪_A`. If `T` is a
dualizing functor for `A` (IV.3.1 (ii)), then so is `T ∘ R` for `B`; with IV.3.1 (i), its canonical
biduality maps are isomorphisms. The module form (`Hom_A(B, I)` is dualizing) is in
`FiniteCoinductionDuality`.
-/

noncomputable section
universe u
open CategoryTheory Limits Opposite ModuleCat IsLocalRing Functor
namespace SGA.SGA2.ExposeIV
set_option backward.isDefEq.respectTransparency false

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable [IsNoetherianRing A] [IsNoetherianRing B] [Module.Finite A B]

/-- Restriction of scalars along a finite algebra, on finite supported modules. -/
def supportedFiniteRestrictScalars (J : Ideal A) (K : Ideal B)
    (hJK : J.map (algebraMap A B) ≤ K) : SupportedFGModuleCat K ⥤ SupportedFGModuleCat J where
  obj M := by
    have := finite_restrictScalars_of_finite (A := A) M.obj.obj
    exact ⟨FGModuleCat.of A ((restrictScalars (algebraMap A B)).obj M.obj.obj),
      supported_restrictScalars_of_map_le J K hJK M.obj.obj M.property⟩
  map g := ObjectProperty.homMk (ObjectProperty.homMk
    ((restrictScalars (algebraMap A B)).map g.hom.hom))
  map_id M := by
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    exact (restrictScalars (algebraMap A B)).map_id _
  map_comp g h := by
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    exact (restrictScalars (algebraMap A B)).map_comp _ _

instance (J : Ideal A) (K : Ideal B) (hJK : J.map (algebraMap A B) ≤ K) :
    (supportedFiniteRestrictScalars J K hJK).Additive where
  map_add := by
    intro X Y g h
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    exact (restrictScalars (algebraMap A B)).map_add

/-- The Hom adjunction `Hom_A(M, I) = Hom_B(M, Hom_A(B, I))`, natural in the finite supported
`B`-module `M`. -/
def restrictScalarsHomFunctorIso (J : Ideal A) (K : Ideal B)
    (hJK : J.map (algebraMap A B) ≤ K) (I : ModuleCat.{u} A) :
    (supportedFiniteRestrictScalars J K hJK).op ⋙ supportedModuleHomFunctor J I ⋙
        forget₂ (ModuleCat A) AddCommGrpCat ≅
      supportedModuleHomFunctor K ((coextendScalars (algebraMap A B)).obj I) ⋙
        forget₂ (ModuleCat B) AddCommGrpCat :=
  NatIso.ofComponents (fun M ↦ (forget₂ (ModuleCat A) AddCommGrpCat).mapIso
      (coinducedHomDualIso (algebraMap A B) I M.unop.obj.obj).symm) (by
    intro M N g
    have h := coinducedHomDualIso_naturality (algebraMap A B) I g.unop.hom.hom
    have h' : (moduleHomDual I).map ((restrictScalars (algebraMap A B)).map g.unop.hom.hom).op ≫
        (coinducedHomDualIso (algebraMap A B) I (unop N).obj.obj).inv =
        (coinducedHomDualIso (algebraMap A B) I (unop M).obj.obj).inv ≫
          (restrictScalars (algebraMap A B)).map
            ((moduleHomDual ((coextendScalars (algebraMap A B)).obj I)).map g.unop.hom.hom.op) := by
      rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
    have := congrArg (forget₂ (ModuleCat A) AddCommGrpCat).map h'
    rw [Functor.map_comp, Functor.map_comp] at this
    exact this)

variable [IsLocalRing A] [IsLocalRing B]

/-- **IV.4.3**, functor form: if `T` is a dualizing functor for `A` (IV.3.1 (ii): exact, with
`T(k) ≅ k`), then `T ∘ R` is one for `B`, where `R` is restriction of scalars. The proof represents
`T` by an injective `I` (IV.3.1 (iii)) and uses `Hom_A(R M, I) = Hom_B(M, Hom_A(B, I))`. -/
theorem supportedFunctor_exact_residue_restrictScalars
    (T : (SupportedFGModuleCat (maximalIdeal A))ᵒᵖ ⥤ AddCommGrpCat.{u}) [T.Additive]
    (hex : SupportedFunctorExact (maximalIdeal A) T)
    (hres : SupportedFunctorResidueTests (maximalIdeal A) T) :
    SupportedFunctorExact (maximalIdeal B)
        ((supportedFiniteRestrictScalars _ _ finite_algebra_map_maximalIdeal_le).op ⋙ T) ∧
      SupportedFunctorResidueTests (maximalIdeal B)
        ((supportedFiniteRestrictScalars _ _ finite_algebra_map_maximalIdeal_le).op ⋙ T) := by
  obtain ⟨I, hI, hIres, ⟨e⟩⟩ :=
    (supportedFunctor_exact_residue_iff_injectiveRepresentation _ T).mp ⟨hex, hres⟩
  have := hI
  let : Field (A ⧸ maximalIdeal A) := Ideal.Quotient.field _
  have hbid : SupportedModuleBiduality (maximalIdeal A) I := fun M _ hM ↦
    moduleBidualEvaluation_isIso_of_artinian_support _ I hIres M hM
  exact (supportedFunctor_exact_residue_iff_injectiveRepresentation _ _).mpr
    ⟨_, coinduced_injective _ I, finite_local_coinduction_residueTests I hbid,
      ⟨isoWhiskerLeft _ e ≪≫ restrictScalarsHomFunctorIso _ _ _ I⟩⟩

/-- **IV.4.3**, functor form, with IV.3.1 (i): `T ∘ R` is left exact and its canonical maps
`M → (T ∘ R)(T ∘ R)(M)` are isomorphisms. -/
theorem supportedFunctor_duality_restrictScalars
    (T : (SupportedFGModuleCat (maximalIdeal A))ᵒᵖ ⥤ AddCommGrpCat.{u}) [T.Additive]
    (hex : SupportedFunctorExact (maximalIdeal A) T)
    (hres : SupportedFunctorResidueTests (maximalIdeal A) T) :
    SupportedFunctorDuality (maximalIdeal B)
      ((supportedFiniteRestrictScalars _ _ finite_algebra_map_maximalIdeal_le).op ⋙ T) := by
  let : Field (B ⧸ maximalIdeal B) := Ideal.Quotient.field _
  obtain ⟨h₁, h₂⟩ := supportedFunctor_exact_residue_restrictScalars (B := B) T hex hres
  exact supportedFunctor_duality_of_exact_residue _ _ h₁ h₂

end SGA.SGA2.ExposeIV
