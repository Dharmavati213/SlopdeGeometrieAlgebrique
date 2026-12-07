/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGAProperTorsion
import SGA.SGA1.ExposeXII.GAGACartanSerre
import SGA.Foundations.Analytic.CartanSerreZero

/-!
# SGA 1, Exposé XII, 4.4: the spaces `H^q(ℋom(E^an, 𝓕))`

Let `X` be proper over `ℂ` and `𝓕` a coherent analytic sheaf on `X^an`. For `q = 0, 1` and `E`
coherent, the complex vector space `H^q(X^an, ℋom(E^an, 𝓕))` is finite-dimensional
(`finite_poleH_zero`, `finite_poleH_one`). It is a contravariant functor of `E` (`poleH 𝓕 q`).

Let `I` be an ideal sheaf on `X` and `f` a function on the complement `U` of its support. By
`CohomologyAux.exists_countable_forall_eigenvector`, `f` has countably many eigenvalues on the limit
over `n` of the spaces for `E = I^n`. For all `c` outside a countable set
(`exists_countable_poleH`):

* a map `(I^n)^an → 𝓕` on which `f` acts as `c` is zero on some smaller power of `I`;
* a class in `H¹(ℋom((I^n)^an, 𝓕))` on which `f` acts as `c` is zero on some smaller power of `I`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry CohomologyAux
open Stacks.AlgebraicGeometry.IdealPowerColimit

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

variable {Y : LocallyRingedSpace.{0}}

/-- Maps of modules commute with multiplication by a global function. -/
lemma comp_smulEnd {M N : Y.Modules} (g : M ⟶ N) (r : Y.presheaf.obj (op ⊤)) :
    g ≫ smulEnd N r = smulEnd M r ≫ g := by
  ext V m
  exact ((g.val.app V).hom.map_smul (Y.presheaf.map (homOfLE (le_top : V.unop ≤ ⊤)).op r) m).symm

/-- Multiplication by a global function on the sheaf Hom. -/
lemma smul_homSection {M N : Y.Modules} (g : M ⟶ N) (r : Y.presheaf.obj (op ⊤)) :
    r • homSection g = homSection (g ≫ smulEnd N r) := by
  refine HomOn.ext (M := M) (N := N) (funext fun V ↦ funext fun hV ↦ LinearMap.ext fun m ↦ ?_)
  rfl

/-- The element of `H⁰(K)` attached to a global section of `K`. -/
def topClass (K : Y.Modules) (s : K.presheaf.obj (op ⊤)) : K.toAbSheaf.H' 0 ⊤ :=
  (CategoryTheory.Sheaf.H'.equiv₀ K.toAbSheaf ⊤).symm s

lemma topClass_injective (K : Y.Modules) : Function.Injective (topClass K) :=
  (CategoryTheory.Sheaf.H'.equiv₀ K.toAbSheaf ⊤).symm.injective

lemma topClass_zero (K : Y.Modules) : topClass K 0 = 0 := map_zero _

lemma map_topClass {K K' : Y.Modules} (g : K ⟶ K') (s : K.presheaf.obj (op ⊤)) :
    H'.map g 0 ⊤ (topClass K s) = topClass K' (g.val.app (op ⊤) s) := by
  apply (CategoryTheory.Sheaf.H'.equiv₀ K'.toAbSheaf ⊤).injective
  rw [H'.map_apply, CategoryTheory.Sheaf.H'.equiv₀_naturality]
  refine (congrArg _ (AddEquiv.apply_symm_apply _ _)).trans ?_
  exact (AddEquiv.apply_symm_apply _ _).symm

lemma smulHom_topClass (K : Y.Modules) (r : Y.presheaf.obj (op ⊤)) (s : K.presheaf.obj (op ⊤)) :
    CategoryTheory.Sheaf.H'.map (K.smulHom r) 0 ⊤ (topClass K s) = topClass K (r • s) := by
  apply (CategoryTheory.Sheaf.H'.equiv₀ K.toAbSheaf ⊤).injective
  rw [CategoryTheory.Sheaf.H'.equiv₀_naturality]
  refine (congrArg _ (AddEquiv.apply_symm_apply _ _)).trans ?_
  refine Eq.trans ?_ (AddEquiv.apply_symm_apply _ _).symm
  have h1 : Y.presheaf.map (homOfLE (le_top : (⊤ : Opens Y) ≤ ⊤)).op r = r :=
    congrArg (fun k ↦ k r) (congrArg CommRingCat.Hom.hom (Y.presheaf.map_id (op ⊤)))
  refine (smulHom_app_apply K r (V := ⊤) s).trans ?_
  exact congrArg (fun a : Y.presheaf.obj (op ⊤) ↦ (a • (show moduleSectionsObj K ⊤ from s))) h1

/-- `H⁰(K)` is linearly isomorphic to the global sections of `K`. -/
lemma module_finite_H'_zero {s : Y ⟶ Spec.locallyRingedSpaceObj (CommRingCat.of ℂ)} (K : Y.Modules)
    (h : letI := sectionsComplexModule s K ⊤; Module.Finite ℂ (K.toAbSheaf.obj.obj (op ⊤))) :
    letI := cohomologyModule (structureRingHom s) K 0 ⊤; Module.Finite ℂ (K.toAbSheaf.H' 0 ⊤) := by
  let i₁ := sectionsComplexModule s K ⊤
  let i₂ := cohomologyModule (structureRingHom s) K 0 ⊤
  let e : K.toAbSheaf.obj.obj (op ⊤) ≃ₗ[ℂ] K.toAbSheaf.H' 0 ⊤ :=
    { (CategoryTheory.Sheaf.H'.equiv₀ K.toAbSheaf ⊤).symm with
      map_smul' := fun c x ↦ by
        apply (CategoryTheory.Sheaf.H'.equiv₀ K.toAbSheaf ⊤).injective
        refine (AddEquiv.apply_symm_apply _ _).trans ?_
        refine Eq.trans ?_ (CategoryTheory.Sheaf.H'.equiv₀_naturality
          (K.smulHom (structureRingHom s c))
          ((CategoryTheory.Sheaf.H'.equiv₀ K.toAbSheaf ⊤).symm x)).symm
        rw [AddEquiv.apply_symm_apply]
        rfl }
  exact Module.Finite.equiv e

/-- The element of `H⁰(ℋom(M, N))` attached to a map `M → N`. -/
def homClass {M N : Y.Modules} (g : M ⟶ N) : (sheafHom M N).toAbSheaf.H' 0 ⊤ :=
  topClass (sheafHom M N) (homSection g)

lemma homClass_injective {M N : Y.Modules} : Function.Injective (homClass : (M ⟶ N) → _) :=
  (topClass_injective (sheafHom M N)).comp homSection_injective

lemma homClass_zero {M N : Y.Modules} : homClass (0 : M ⟶ N) = 0 :=
  topClass_zero (sheafHom M N)

lemma map_homClass {M M' N N' : Y.Modules} (a : M' ⟶ M) (b : N ⟶ N') (g : M ⟶ N) :
    H'.map (sheafHomMap a b) 0 ⊤ (homClass g) = homClass (a ≫ g ≫ b) :=
  map_topClass (sheafHomMap a b) (homSection g)

lemma smulHom_homClass {M N : Y.Modules} (g : M ⟶ N) (r : Y.presheaf.obj (op ⊤)) :
    CategoryTheory.Sheaf.H'.map ((sheafHom M N).smulHom r) 0 ⊤ (homClass g) =
      homClass (g ≫ smulEnd N r) :=
  (smulHom_topClass (sheafHom M N) r (homSection g)).trans
    (congrArg (topClass (sheafHom M N)) (smul_homSection g r))

end AlgebraicGeometry.LocallyRingedSpace.Modules

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

open LocallyRingedSpace Modules

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]

section Functor

variable [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] [IsSeparated (X ↘ Spec (.of ℂ))]

/-- Multiplication by the constant `c` on an `𝒪_X`-module. -/
abbrev cst (c : ℂ) (M : X.Modules) : M ⟶ M := smulEnd (X := X.toLocallyRingedSpace) M (constHom X c)

/-- `(c)^an = c`. -/
lemma analytification_map_cst (c : ℂ) (M : X.Modules) : (analytification X).map (cst c M) =
    smulEnd ((analytification X).obj M) (anConstHom X c) := by
  rw [anConstHom_apply]
  exact pullback_map_smulEnd (toScheme X) (Y := X.toLocallyRingedSpace) M (constHom X c)

/-- The functor `E ↦ H^q(X^an, ℋom(E^an, 𝓕))`. -/
def poleH (𝓕 : (analyticSpace X).Modules) (q : ℕ) : X.Modulesᵒᵖ ⥤ ModuleCat.{0} ℂ :=
  letI : ∀ E : X.Modulesᵒᵖ,
      Module ℂ ((sheafHom ((analytification X).obj E.unop) 𝓕).toAbSheaf.H' q ⊤) :=
    fun E ↦ cohomologyModule (anConstHom X) (sheafHom ((analytification X).obj E.unop) 𝓕) q ⊤
  moduleFunctor (fun E : X.Modulesᵒᵖ ↦
      (sheafHom ((analytification X).obj E.unop) 𝓕).toAbSheaf.H' q ⊤)
    (fun u ↦ H'.mapLinear (anConstHom X) (sheafHomMap ((analytification X).map u.unop) (𝟙 𝓕)) q ⊤)
    (fun E x ↦ by
      change H'.map (sheafHomMap ((analytification X).map (𝟙 E.unop)) (𝟙 𝓕)) q ⊤ x = x
      rw [CategoryTheory.Functor.map_id, sheafHomMap_id, H'.map_id_apply])
    (fun u v x ↦ by
      change H'.map (sheafHomMap ((analytification X).map (v.unop ≫ u.unop)) (𝟙 𝓕)) q ⊤ x =
        H'.map (sheafHomMap ((analytification X).map v.unop) (𝟙 𝓕)) q ⊤
          (H'.map (sheafHomMap ((analytification X).map u.unop) (𝟙 𝓕)) q ⊤ x)
      rw [← H'.map_comp_apply, ← sheafHomMap_comp, Functor.map_comp, Category.comp_id])

end Functor

variable [IsProper (X ↘ Spec (.of ℂ))]

/-- The space `H¹(X^an, ℋom(E^an, 𝓕))` is finite-dimensional. -/
lemma finite_poleH_one (𝓕 : (analyticSpace X).Modules) [𝓕.IsFinitePresentation] (E : X.Modules)
    [E.IsCoherent] : Module.Finite ℂ ((poleH 𝓕 1).obj (op E)) := by
  have : IsNoetherian X := isNoetherian_of_isProper
  have : ((analytification X).obj E).IsFinitePresentation := isFinitePresentation_analytification E
  have : (sheafHom ((analytification X).obj E) 𝓕).IsFinitePresentation :=
    isFinitePresentation_sheafHom _ _
  exact finite_H'_one_analyticSpace AnalyticGeometry.cartanSerreFinitenessOneStatement
    (sheafHom ((analytification X).obj E) 𝓕)

/-- The space `H⁰(X^an, ℋom(E^an, 𝓕))` of maps `E^an → 𝓕` is finite-dimensional. -/
lemma finite_poleH_zero (𝓕 : (analyticSpace X).Modules) [𝓕.IsFinitePresentation] (E : X.Modules)
    [E.IsCoherent] : Module.Finite ℂ ((poleH 𝓕 0).obj (op E)) := by
  have : IsNoetherian X := isNoetherian_of_isProper
  have : ((analytification X).obj E).IsFinitePresentation := isFinitePresentation_analytification E
  have : (sheafHom ((analytification X).obj E) 𝓕).IsFinitePresentation :=
    isFinitePresentation_sheafHom _ _
  exact module_finite_H'_zero (sheafHom ((analytification X).obj E) 𝓕)
    (AnalyticGeometry.module_finite_sections_top (isAnalyticSpaceOver_analyticSpace (X := X)) _)

end AnalyticGluing

end SGA.SGA1.ExposeXII
