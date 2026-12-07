/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyConstantExtensions
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LocallyConstantModules.Morphisms
import StacksFrontier.CategoryTheory.Sites.LocallyConstant.Morphisms

/-!
# SGA 4, Exposé IX, 2.1: maps of locally constant sheaves

This file records results of the Stacks Project in Lean, on any site.

* 2.1 (i): a map from a locally constant sheaf with finite values to a locally constant sheaf of sets is locally constant
  (`exists_cover_eq_constantSheaf_map_sets`).
* 2.1 (ii), first part: the same for sheaves of modules over any ring, if the source is of finite type
  (`exists_cover_eq_constantSheaf_map_modules`).
* 2.1 (ii), second part, and (iii), for a noetherian ring, if all the sheaves are of finite type: kernels, cokernels and extensions of locally constant
  sheaves are locally constant (`isFiniteTypeLocallyConstant_kernel`, `isFiniteTypeLocallyConstant_cokernel`,
  `isFiniteTypeLocallyConstant_of_shortExact`).

Missing: the second part of (ii) for any ring, and for a target which is not of finite type; (iii) for any ring, for `F'` not of finite type, and for groups.
-/

universe w v u r

open CategoryTheory Limits Stacks.ConstantSheaf

namespace SGA.SGA4.ExposeIX

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- IX.2.1 (i), on any site (Stacks 093S). -/
alias exists_cover_eq_constantSheaf_map_sets := Stacks.ConstantSheaf.exists_cover_restrict_eq_constantSheaf_map

/-- IX.2.1 (ii), first part, on a site with fibre products (Stacks 093S). -/
alias exists_cover_eq_constantSheaf_map_modules :=
  Stacks.ConstantSheaf.exists_cover_restrict_eq_constantSheaf_map_modules_of_hasPullbacks

section Modules

variable (Λ : Type r) [Ring Λ] [IsNoetherianRing Λ] {F G : Sheaf J (ModuleCat.{max u v w} Λ)}

/-- IX.2.1 (ii), second part, for a noetherian ring and sheaves of finite type: the kernel is locally constant. -/
theorem isFiniteTypeLocallyConstant_kernel (f : F ⟶ G) (hF : IsFiniteTypeLocallyConstantModuleSheaf.{v, u, w} J Λ F)
    (hG : IsFiniteTypeLocallyConstantModuleSheaf.{v, u, w} J Λ G) : IsFiniteTypeLocallyConstantModuleSheaf.{v, u, w} J Λ (kernel f) :=
  isFiniteTypeLocallyConstantModuleSheaf_kernel J Λ f hF hG

/-- IX.2.1 (ii), second part, for a noetherian ring and sheaves of finite type: the cokernel is locally constant. -/
theorem isFiniteTypeLocallyConstant_cokernel (f : F ⟶ G) (hF : IsFiniteTypeLocallyConstantModuleSheaf.{v, u, w} J Λ F)
    (hG : IsFiniteTypeLocallyConstantModuleSheaf.{v, u, w} J Λ G) : IsFiniteTypeLocallyConstantModuleSheaf.{v, u, w} J Λ (cokernel f) :=
  isFiniteTypeLocallyConstantModuleSheaf_cokernel J Λ f hF hG

/-- IX.2.1 (iii), for a noetherian ring and sheaves of finite type: an extension of locally constant sheaves is locally constant. -/
theorem isFiniteTypeLocallyConstant_of_shortExact {S : ShortComplex (Sheaf J (ModuleCat.{max u v w} Λ))} (hS : S.ShortExact)
    (h₁ : IsFiniteTypeLocallyConstantModuleSheaf.{v, u, w} J Λ S.X₁) (h₃ : IsFiniteTypeLocallyConstantModuleSheaf.{v, u, w} J Λ S.X₃) :
    IsFiniteTypeLocallyConstantModuleSheaf.{v, u, w} J Λ S.X₂ :=
  ObjectProperty.IsClosedUnderExtensions.prop_X₂_of_shortExact hS h₁ h₃

end Modules

end SGA.SGA4.ExposeIX
